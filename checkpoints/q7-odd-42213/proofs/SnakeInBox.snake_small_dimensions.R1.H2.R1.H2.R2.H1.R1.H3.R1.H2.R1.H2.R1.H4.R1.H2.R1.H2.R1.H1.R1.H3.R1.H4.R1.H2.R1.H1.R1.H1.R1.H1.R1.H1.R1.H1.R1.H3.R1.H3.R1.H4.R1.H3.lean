import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2676025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449571) (lf 57349) (lf 57349)) (lf 483363) (lf 1794243) (lf 141303419347121)) (node (node (lf 13758505101) (lf 15772336214) (lf 13758505101) (lf 13758505101)) (lf 132503030849681) (lf 14295916691) (lf 141304224719069)) (node (lf 963857191877664914) (lf 12819341499) (lf 6376087639) (lf 3293473)) (node (lf 29139809902597) (lf 141300197695665) (lf 16175145189) (lf 10201726992))) (node (node (node (lf 2483101701) (lf 116560312827956) (lf 2483101701) (lf 2483101701)) (lf 7315365933) (lf 15906611405) (lf 2023669)) (node (node (lf 2951695233922430500872) (lf 138553766936676) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 434227) (lf 47834259308566) (lf 8188051518)) (node (lf 14832378005) (lf 11658900736126696718380) (lf 9445746397716005126304) (lf 3178801)) (node (lf 125906229436549) (lf 1613893) (lf 1925347) (lf 1597592))) (node (node (node (lf 2617434119) (lf 12885778496) (lf 2617434119) (lf 2617434119)) (lf 4228243471) (lf 16040730831) (lf 16980582645)) (node (lf 7748434236364146507923) (lf 9002857885867424759972) (lf 1794139) (lf 3162371)) (node (lf 158333969637392) (lf 16980091053) (lf 9003074085041039229092) (lf 3342663)) (node (lf 127005338443943) (lf 56630687883271) (lf 132507057823917) (lf 1597598))) (node (node (node (lf 84122371432583) (lf 16644595832) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446959) (lf 14027448465) (lf 8389615675)) (node (lf 12147925125) (lf 136902151184565) (lf 12839492374438441861196) (lf 3227925)) (node (lf 15101075617) (lf 35738356162593) (lf 9076870068535266394310) (lf 3195235)) (node (lf 97318121824393) (lf 1908933) (lf 110620845065368920025317422) (lf 1597603)))) (node (node (node (node (lf 1106053) (lf 13087604776) (lf 1106053) (lf 1106053)) (lf 1925295) (lf 5436448837) (lf 9445818464107210014896)) (node (node (lf 918828891648401540) (lf 125359358771296) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766673) (lf 1744981) (lf 139104664527037)) (node (lf 10268893333) (lf 9224227824150620029082) (lf 123710025097375) (lf 3309861)) (node (lf 55528894341157) (lf 9445602264933595545760) (lf 15638241449) (lf 116557896908816))) (node (node (node (lf 4630683653) (lf 126455917625396) (lf 4630683653) (lf 4630683653)) (lf 12684992677) (lf 1695823) (lf 2007219)) (node (node (lf 7674638256168252850316) (lf 136354877866086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 417811) (lf 14430150809) (lf 141304224751857)) (node (lf 990895282853200012) (lf 12685107381) (lf 15504023779) (lf 3309885)) (node (lf 8412526040113556504708) (lf 11953868503918561476612) (lf 62129722662989) (lf 15302066276))) (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 16040714383) (lf 16980549845)) (node (lf 1243022085866012676) (lf 9002857885867424645268) (lf 4501428942933745877018) (lf 3252619)) (node (lf 10805829777) (lf 4362592303) (lf 9003074085041038983332) (lf 3260747)) (node (lf 1035923583082487970) (lf 13893165191) (lf 139104127590573) (lf 15302115428))) (node (node (node (lf 11342520455) (lf 123159530176596) (lf 11342520455) (lf 11342520455)) (lf 35737416605713) (lf 132505178579089) (lf 16980598971)) (node (lf 7822230218758660702340) (lf 106115288604825) (lf 139103322218709) (lf 3277079)) (node (lf 1335331) (lf 35738289045536) (lf 9076870068535266164902) (lf 3178861)) (node (lf 101716168319113) (lf 1044949476048404616) (lf 131407143362735) (lf 14362632278)))) (node (node (node (node (lf 1204359) (lf 126455112319016) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 7315497029) (lf 9445818463007429755056)) (node (node (lf 96217938927759) (lf 131956428636256) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607913) (lf 46734747664404) (lf 9445872513899808129212)) (node (lf 1269787) (lf 68723570860085) (lf 1843297) (lf 3309863)) (node (lf 88255274414894044026257412) (lf 565315) (lf 16712016041) (lf 136349106503696))) (node (node (node (lf 11074117765) (lf 136351522422836) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 6375989319) (lf 2023603)) (node (node (lf 1543675923) (lf 16643981419) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 1843413) (lf 141304224686273)) (node (lf 105014031999119) (lf 12953559221) (lf 55531981545509) (lf 3227973)) (node (lf 56628003282983) (lf 15369674949) (lf 62129722466349) (lf 16107372656))) (node (node (node (lf 11208417415) (lf 15033172035) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 53331750412305) (lf 16443416757)) (node (lf 12147925139) (lf 4228177943) (lf 53332555817045) (lf 3326211)) (node (lf 106113677910169) (lf 516143) (lf 56631493189671) (lf 3211601)) (node (lf 22542605918217) (lf 127008023109831) (lf 9298226494919463764140) (lf 16644292728))) (node (node (node (lf 11342520453) (lf 15772319828) (lf 11342520453) (lf 11342520453)) (lf 62125695639569) (lf 132506252353681) (lf 68726792364093)) (node (lf 1252047976952643590) (lf 864792845361676440) (lf 16980353237) (lf 3195163)) (node (lf 811043) (lf 141300197744825) (lf 15638257893) (lf 3211631)) (node (lf 8560118009301034123428) (lf 876623) (lf 1974385) (lf 15302156388)))) (node (node (node (node (lf 1597587) (lf 136350717116456) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 15906513101) (lf 811091)) (node (node (lf 927837190414786694) (lf 15301697636) (lf 927837190414786694) (lf 927837190414786694)) (lf 8855301943827497320616) (lf 52232641470487) (lf 8255168575)) (node (lf 10671579283) (lf 68723570810925) (lf 53332622934096) (lf 3244331)) (node (lf 125906229469349) (lf 1614019) (lf 876643) (lf 11275534376))) (node (node (node (lf 7231862348606289805445) (lf 117660629778496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 6375989263) (lf 1859795)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 29140413874196) (lf 2040033) (lf 141303419248833)) (node (lf 8191210140627843104910) (lf 16980123837) (lf 55531914428452) (lf 3162439)) (node (lf 6912598055) (lf 8412670172895966150788) (lf 110016824881924623630434348) (lf 1335454))) (node (node (node (lf 1122313) (lf 1597547) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 12396644407632502292496) (lf 9445854497302812360888)) (node (lf 12147957909) (lf 4161060886) (lf 68725987057749) (lf 3293449)) (node (lf 10805780625) (lf 105015844126878) (lf 56631426072614) (lf 3342685)) (node (lf 26391030841352) (lf 1712327) (lf 7584211023) (lf 12080021539))) (node (node (node (lf 11342651529) (lf 123159664394326) (lf 11342651529) (lf 11342651529)) (lf 97318524493969) (lf 5704933395) (lf 563017030879117372)) (node (lf 118208171548823) (lf 4228358203) (lf 6510338139) (lf 3178785)) (node (lf 1859747) (lf 141300197728441) (lf 16712016103) (lf 3342703)) (node (lf 8560118009301034107016) (lf 1679555) (lf 62129789829168) (lf 1925283))))) (node (node (node (node (node (lf 155653) (lf 16912769148) (lf 155653) (lf 155653)) (lf 10994736881380318609442) (lf 1925339) (lf 141303419314353)) (node (node (lf 11610988677) (lf 131955757547606) (lf 11610988677) (lf 11610988677)) (lf 106114751766697) (lf 14698602707) (lf 141304224719037)) (node (lf 963857191877664902) (lf 16845873339) (lf 6376054863) (lf 3178789)) (node (lf 55528894308389) (lf 141300197695649) (lf 132506789388457) (lf 9663963152))) (node (node (node (lf 4630585349) (lf 117659824472116) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 14832738445) (lf 2056437)) (node (node (lf 2951695242168969052172) (lf 15435915366) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3959857203) (lf 51682885550102) (lf 67077592039486)) (node (lf 846764701211852940) (lf 106115557187765) (lf 1859683) (lf 3260721)) (node (lf 6641602578041397330052) (lf 55531042086981) (lf 2056427) (lf 14228324436))) (node (node (node (lf 4764917767) (lf 15772155968) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 14966972615) (lf 16712114405)) (node (lf 1220629) (lf 9002857885867424759956) (lf 6376104027) (lf 3187075)) (node (lf 158336117121040) (lf 1564735) (lf 8707908163813707907236) (lf 3162443)) (node (lf 127004935774343) (lf 12027664488512300269574) (lf 139104396091597) (lf 14228373588))) (node (node (node (lf 9731907719) (lf 16912449603) (lf 9731907719) (lf 9731907719)) (lf 35737416605737) (lf 132505178595473) (lf 1007707)) (node (lf 14295408773) (lf 101716973658265) (lf 12839492372788973043788) (lf 3293461)) (node (lf 106113677861009) (lf 35738221944865) (lf 9076870068535266394278) (lf 3228003)) (node (lf 128104984289447) (lf 1613961) (lf 132507192058063) (lf 14227767331)))) (node (node (node (node (lf 1204357) (lf 116559507521576) (lf 1204357) (lf 1204357)) (lf 1532067) (lf 6241787981) (lf 8892402629997261095088)) (node (node (lf 1216014783430647814) (lf 126458870415456) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132504104607917) (lf 51132995510293) (lf 9445872513900345131228)) (node (lf 12416393367) (lf 1548349) (lf 122610245099679) (lf 3326245)) (node (lf 55528894275589) (lf 9445602264933595480224) (lf 16712081641) (lf 117657408552976))) (node (node (node (lf 4630814725) (lf 12080472116) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 5436465223) (lf 2056439)) (node (node (lf 7674638256168252850312) (lf 138553901154406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550840499) (lf 1843415) (lf 141304224751841)) (node (lf 990895282450497676) (lf 139100906021045) (lf 1876069) (lf 3326269)) (node (lf 1368103) (lf 11953940561512599404548) (lf 62129722662957) (lf 15436284006))) (node (node (node (lf 10134610055) (lf 14228676692) (lf 10134610055) (lf 10134610055)) (lf 16040468655) (lf 8781650092566125265038) (lf 16980549813)) (node (lf 1243039678052057092) (lf 4228276263) (lf 14967070875) (lf 3260675)) (node (lf 12953329823) (lf 532543) (lf 1892455) (lf 3293515)) (node (lf 8486285992611741450374) (lf 15503909063) (lf 139104127393965) (lf 1294443))) (node (node (node (lf 9731907717) (lf 125358553464916) (lf 9731907717) (lf 9731907717)) (lf 62126769446957) (lf 16175079633) (lf 2072701)) (node (lf 1237015) (lf 136902151184553) (lf 139103322218701) (lf 3293463)) (node (lf 303139) (lf 35738154827808) (lf 9076870067985174806694) (lf 3244397)) (node (lf 128105521160357) (lf 647245) (lf 1080995317913796814) (lf 15033172003)))) (node (node (node (node (lf 1335431) (lf 11275165736) (lf 1335431) (lf 1335431)) (lf 3288703013) (lf 5167947789) (lf 1007715)) (node (node (lf 113810124972175) (lf 136354475212896) (lf 113810124972175) (lf 113810124972175)) (lf 132503030800529) (lf 50583239688212) (lf 9335178535360133824700)) (node (lf 155035032051730) (lf 35738221977645) (lf 53332690051153) (lf 3326247)) (node (lf 99517413531813) (lf 581699) (lf 1925227) (lf 1294488))) (node (node (node (lf 13221601413) (lf 138550545711156) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 7449731143) (lf 2056419)) (node (node (lf 3422724115) (lf 16644923512) (lf 3422724115) (lf 3422724115)) (lf 33538661720085) (lf 15101239449) (lf 141304224555201)) (node (lf 7010483411371519295630) (lf 139101174472885) (lf 59930162274341) (lf 3260741)) (node (lf 2751782919) (lf 14295801989) (lf 68726792429645) (lf 16644243576))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 62128917192781) (lf 16712130791)) (node (lf 14295408787) (lf 4161159206) (lf 68725987057755) (lf 3350935)) (node (lf 123705863954585) (lf 106115691405471) (lf 61029808136231) (lf 3293521)) (node (lf 216195324652584968) (lf 127007486173319) (lf 1957999) (lf 16912728188))) (node (node (node (lf 92919001391241) (lf 131955623329876) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 1728595) (lf 68727664902236)) (node (lf 87421443301523) (lf 1116998273120764072) (lf 16980353229) (lf 3277083)) (node (lf 1351843) (lf 106115691323553) (lf 128108608659625) (lf 3244399)) (node (lf 8560081976655523119240) (lf 876635) (lf 62129856946225) (lf 876579)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020201997) (lf 14832738501) (lf 811059)) (node (node (lf 1187857) (lf 15772450916) (lf 1187857) (lf 1187857)) (lf 8855234388183685070992) (lf 52232641372183) (lf 7449862207)) (node (lf 12550660251) (lf 11658630518499585720364) (lf 53332622934048) (lf 3260715)) (node (lf 125905424130181) (lf 1630403) (lf 1007723) (lf 12080840756))) (node (node (node (lf 1105927) (lf 123158187999296) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 7449731087) (lf 1859763)) (node (node (lf 3025491222364862709779) (lf 138555109113976) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 32988905898004) (lf 1843353) (lf 1157563659344281824)) (node (lf 8191210140627843072142) (lf 12685058221) (lf 59380406452260) (lf 3211591)) (node (lf 6912532487) (lf 1630279) (lf 110016824868412175078228012) (lf 11275583528))) (node (node (node (lf 22541129293831) (lf 1925315) (lf 22541129293831) (lf 22541129293831)) (lf 26941189333009) (lf 12396716465226540220432) (lf 2056315)) (node (lf 14295441557) (lf 34088216215574) (lf 68725987057741) (lf 3211535)) (node (lf 12953329817) (lf 1581121) (lf 60480052314150) (lf 3211615)) (node (lf 26391030824968) (lf 14027382921) (lf 7584210991) (lf 12080930868))) (node (node (node (lf 9731940485) (lf 125358687682646) (lf 9731940485) (lf 9731940485)) (lf 132503030849705) (lf 6107619411) (lf 68726725247036)) (node (lf 118207768879239) (lf 4094124083) (lf 53332690001999) (lf 3211553)) (node (lf 1351717) (lf 106115557105825) (lf 136904835915945) (lf 3252619)) (node (lf 385069) (lf 1925325) (lf 62129789599792) (lf 16107044899))))) (node (node (node (node (node (lf 155655) (lf 98967321215016) (lf 155655) (lf 155655)) (lf 1532077) (lf 1053962173398220994) (lf 141303419117745)) (node (node (lf 13758472325) (lf 136353804124246) (lf 13758472325) (lf 13758472325)) (lf 97318390276241) (lf 14430134419) (lf 141304224653533)) (node (lf 963857191810515078) (lf 12819325083) (lf 12913153249393756520526) (lf 3195173)) (node (lf 55528088969221) (lf 7121298999747529801888) (lf 16712016101) (lf 10939924496))) (node (node (node (lf 1409392645) (lf 123157382692916) (lf 1409392645) (lf 1409392645)) (lf 12685025453) (lf 15906480269) (lf 2007267)) (node (node (lf 114910844559501) (lf 15772467302) (lf 114910844559501) (lf 114910844559501)) (lf 3557187603) (lf 9076798001593970114710) (lf 7382745150)) (node (lf 990879889287708812) (lf 12953559227) (lf 6913040483) (lf 3178813)) (node (lf 8412526040113757855906) (lf 46734412128261) (lf 1941613) (lf 14362542166))) (node (node (node (lf 4765048839) (lf 131954281152576) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 16040714439) (lf 16712114357)) (node (lf 46732801122323) (lf 9002839869819446395028) (lf 8255152219) (lf 3195139)) (node (lf 158336117375009) (lf 4362592315) (lf 9003056068993060733092) (lf 3195211)) (node (lf 127005338427527) (lf 12027736546106338197510) (lf 139104396091565) (lf 14362591318))) (node (node (node (lf 92919001325703) (lf 16913031292) (lf 92919001325703) (lf 92919001325703)) (lf 26941055115281) (lf 16174948557) (lf 1007675)) (node (lf 14295670933) (lf 136901614280873) (lf 14832853205) (lf 3326229)) (node (lf 123708011454617) (lf 35738289143856) (lf 8781695141208057757862) (lf 3309923)) (node (lf 101716705222821) (lf 1712265) (lf 132507192058031) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 117659019165736) (lf 1335429) (lf 1335429)) (lf 1925307) (lf 7315529805) (lf 9445818464107209818288)) (node (node (lf 87420906365063) (lf 15033262176) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833297) (lf 50583239802948) (lf 9445872513900345131196)) (node (lf 12416393365) (lf 35738222026805) (lf 122609976598687) (lf 3211559)) (node (lf 88253503491431971867082756) (lf 9445602264933327044768) (lf 136905372803241) (lf 123154966773776))) (node (node (node (lf 10000343173) (lf 15772057652) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 6376005711) (lf 2023651)) (node (node (lf 7674638256168252833928) (lf 16107044971) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 2040023) (lf 141304224751809)) (node (lf 990895282853150860) (lf 16980091067) (lf 59930162520133) (lf 3350935)) (node (lf 3154452519) (lf 14295867589) (lf 68727060930637) (lf 1245291))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 1712209) (lf 16443547861)) (node (lf 10268876947) (lf 4228276247) (lf 9224371956933029675162) (lf 3293443)) (node (lf 15100813471) (lf 4362592303) (lf 61029808365639) (lf 3342667)) (node (lf 1384489) (lf 14430036103) (lf 8855504637150434525356) (lf 1925278))) (node (node (node (lf 92919001325701) (lf 126458065109076) (lf 92919001325701) (lf 92919001325701)) (lf 35737416572945) (lf 15101206673) (lf 68727732019293)) (node (lf 5838659603) (lf 136902151184537) (lf 16980386013) (lf 3326231)) (node (lf 319523) (lf 106115691421873) (lf 132506789404901) (lf 3309933)) (node (lf 101716705222793) (lf 745549) (lf 1080995317913600174) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 15771959336) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 7315628109) (lf 1007699)) (node (node (lf 96217938911367) (lf 138553498501216) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607889) (lf 9003002017000365523092) (lf 9445872510601273245884)) (node (lf 155037179535378) (lf 68723839311925) (lf 53332690051105) (lf 3162411)) (node (lf 125905692598437) (lf 680003) (lf 893035) (lf 1245219))) (node (node (node (lf 11074183301) (lf 12885450816) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 5302181903) (lf 2056403)) (node (node (lf 5570207763) (lf 16912449643) (lf 5570207763) (lf 5570207763)) (lf 32988906012708) (lf 2040021) (lf 141303956250817)) (node (lf 8191075032088930599054) (lf 12953559213) (lf 59380406698052) (lf 3293509)) (node (lf 6912548903) (lf 15369543813) (lf 68726792429613) (lf 16912679036))) (node (node (node (lf 13356032135) (lf 15302418532) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 53331750395921) (lf 16577781975)) (node (lf 117110136283283) (lf 4161159190) (lf 68725718605909) (lf 3178761)) (node (lf 106113677910161) (lf 106115691307167) (lf 60480052543558) (lf 3178845)) (node (lf 26391030841380) (lf 8486466157489704943750) (lf 7584211047) (lf 11274616867))) (node (node (node (lf 10268844169) (lf 136353669906516) (lf 10268844169) (lf 10268844169)) (lf 91882494649641645491191824) (lf 5839167571) (lf 68727664902204)) (node (lf 118207768879251) (lf 1116994424494424216) (lf 1826911) (lf 3293467)) (node (lf 1368227) (lf 141300197744817) (lf 16175145191) (lf 3285391)) (node (lf 8560118005452542083208) (lf 12175328519692063703106) (lf 62129856716849) (lf 1925155)))) (node (node (node (node (lf 1089541) (lf 105565196386356) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 15906480325) (lf 679987)) (node (node (lf 26940249612297) (lf 131956697071716) (lf 26940249612297) (lf 26940249612297)) (lf 8855301943827497320592) (lf 51682885648454) (lf 8188182622)) (node (lf 14698143899) (lf 11658900736126696767532) (lf 53332622835744) (lf 3309867)) (node (lf 99517413499013) (lf 1728707) (lf 1941739) (lf 12886147136))) (node (node (node (lf 1543577607) (lf 125357211287616) (lf 1543577607) (lf 1543577607)) (lf 3154436111) (lf 4058707078566841466894) (lf 1728691)) (node (lf 10403094675) (lf 99517816152213) (lf 2039961) (lf 1157563659344150720)) (node (lf 1318945) (lf 139100905971885) (lf 130307497435301) (lf 3227975)) (node (lf 88859811084653856798556166) (lf 56630687948871) (lf 139104396091621) (lf 12080889908))) (node (node (node (lf 1188959098322862084) (lf 16107044931) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 62125695688745) (lf 15101206735) (lf 1024123)) (node (lf 99516071190661) (lf 106115288703145) (lf 68725718556749) (lf 3244303)) (node (lf 15100813465) (lf 35738356260913) (lf 495452590436827174) (lf 3318163)) (node (lf 97318121824421) (lf 1908935) (lf 7449927759) (lf 12885426211))) (node (node (node (lf 95117487743109) (lf 126458199326806) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783057) (lf 5839151123) (lf 141304224768189)) (node (lf 118208171532435) (lf 8254890043) (lf 6510338135) (lf 3244321)) (node (lf 29140078370853) (lf 141300197728433) (lf 15638257833) (lf 3187075)) (node (lf 368675) (lf 1695939) (lf 62129655382064) (lf 16107462768))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105564391079976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 1679437) (lf 9445818464107210014928)) (node (node (lf 13758734477) (lf 138552827412566) (lf 13758734477) (lf 13758734477)) (lf 132503030833321) (lf 8043744303020015894674) (lf 139104664527069)) (node (lf 101715094462613) (lf 12550824091) (lf 123710025195679) (lf 3227941)) (node (lf 29140078338053) (lf 9445602264933595545776) (lf 136904835899561) (lf 13087408144))) (node (node (node (lf 2483200005) (lf 125356405981236) (lf 2483200005) (lf 2483200005)) (lf 15906250925) (lf 8707854109071898083468) (lf 2007251)) (node (node (lf 7674566190327676371080) (lf 131956831289446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 483379) (lf 1761493) (lf 67077592039486)) (node (lf 990895282853200020) (lf 139101174472891) (lf 106993846205060452603936802) (lf 3244349)) (node (lf 8412490009117514285188) (lf 55531042021381) (lf 68727060930661) (lf 15033630816))) (node (node (node (lf 9597689991) (lf 136352327729216) (lf 9597689991) (lf 9597689991)) (lf 12819243183) (lf 16040845519) (lf 16980549861)) (node (lf 46732801122309) (lf 9002857884217955877012) (lf 6376087635) (lf 3227907)) (node (lf 10805829785) (lf 4362592315) (lf 9003074083391570215076) (lf 3244363)) (node (lf 783718705347707014) (lf 15503843527) (lf 139104127590605) (lf 15033679968))) (node (node (node (lf 10268778631) (lf 117661971955796) (lf 10268778631) (lf 10268778631)) (lf 62125695672361) (lf 14027432081) (lf 16980599003)) (node (lf 117110136283269) (lf 136901614280857) (lf 16980353243) (lf 3211543)) (node (lf 123708011454609) (lf 35738289143840) (lf 9076843046387410583718) (lf 3342691)) (node (lf 97318121808009) (lf 1908873) (lf 132507191861423) (lf 14362001443)))) (node (node (node (node (lf 1597573) (lf 123156577386536) (lf 1597573) (lf 1597573)) (lf 1053944579064430754) (lf 6241755205) (lf 9445818464106941382832)) (node (node (lf 113809185431687) (lf 15772418144) (lf 113809185431687) (lf 113809185431687)) (lf 106114751733905) (lf 50583239802900) (lf 9445872513900345000124)) (node (lf 6789122479188201341064) (lf 68723839311931) (lf 1008928926708973774) (lf 3227943)) (node (lf 88255274378863047984037892) (lf 9445602263833815416992) (lf 16175145129) (lf 15771762704))) (node (node (node (lf 11074084997) (lf 131953475846196) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 7449747535) (lf 2023635)) (node (node (lf 1204243) (lf 16108052592) (lf 1204243) (lf 1204243)) (lf 837768498751226002) (lf 1761433) (lf 141304224686305)) (node (lf 122606352326811) (lf 106115557138605) (lf 59930162520101) (lf 3178821)) (node (lf 25841275035655) (lf 15369609413) (lf 68727060930605) (lf 1925272))) (node (node (node (lf 13355835527) (lf 14362894422) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 62128917192783) (lf 16443547829)) (node (lf 99516071190675) (lf 3422871575) (lf 1810525) (lf 3318163)) (node (lf 88521357598865) (lf 516155) (lf 61029808365607) (lf 3178833)) (node (lf 26940786663461) (lf 15503777927) (lf 9298240007368015970476) (lf 16107421808))) (node (node (node (lf 10268778629) (lf 14227955796) (lf 10268778629) (lf 10268778629)) (lf 62126769446953) (lf 16174948497) (lf 68727731888189)) (node (lf 5838659591) (lf 136901614182553) (lf 14832804045) (lf 3162395)) (node (lf 417827) (lf 106115691389105) (lf 136904835916005) (lf 3342701)) (node (lf 6789194545579406164104) (lf 745551) (lf 1076488969238724782) (lf 15301640227)))) (node (node (node (node (lf 1335443) (lf 131952670539816) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 6241755149) (lf 1007667)) (node (node (lf 113810124955783) (lf 126459138850916) (lf 113810124955783) (lf 113810124955783)) (lf 7084346957107568115856) (lf 1761367) (lf 8255299679)) (node (lf 155037179789339) (lf 68723839311917) (lf 53332689952801) (lf 3195179)) (node (lf 99517145063557) (lf 811075) (lf 909419) (lf 1335448))) (node (node (node (lf 13221798021) (lf 116561118134336) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 7449862223) (lf 2056371)) (node (node (lf 1812127763) (lf 16913358972) (lf 1812127763) (lf 1812127763)) (lf 32988906012692) (lf 1745049) (lf 141303956119745)) (node (lf 8191210140627843104918) (lf 139101174472877) (lf 59380406698020) (lf 3342661)) (node (lf 56627600613383) (lf 125908377182341) (lf 110016382146554406048989228) (lf 1294371))) (node (node (node (lf 7305658333200028598407) (lf 1925187) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 62128917192721) (lf 2039929)) (node (lf 10268876933) (lf 3355754518) (lf 53332555767885) (lf 3211529)) (node (lf 123708011454623) (lf 105565935583406) (lf 60480052543526) (lf 3277149)) (node (lf 22542538801160) (lf 1630405) (lf 62129856897071) (lf 11275624488))) (node (node (node (lf 11342585993) (lf 138552693194836) (lf 11342585993) (lf 11342585993)) (lf 106114751783081) (lf 6107603027) (lf 68727664771132)) (node (lf 87421443301511) (lf 1116998273120665752) (lf 53332690034775) (lf 3326235)) (node (lf 1466531) (lf 106115557171377) (lf 132506789404841) (lf 3309935)) (node (lf 8560118009301034123400) (lf 1695949) (lf 62129789829200) (lf 1335403)))) (node (node (node (node (lf 1409359877) (lf 13087703092) (lf 1409359877) (lf 1409359877)) (lf 4094009357) (lf 13758931085) (lf 67076786634802)) (node (node (lf 2951623176328392572936) (lf 136354743648356) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1466419) (lf 51682885648406) (lf 8188182590)) (node (lf 14832378011) (lf 11658900734477227950124) (lf 53332488618016) (lf 3326251)) (node (lf 125906229502117) (lf 1859779) (lf 1958123) (lf 1245251))) (node (node (node (lf 4764803079) (lf 126456722931776) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 14027448519) (lf 9224480056518695862450)) (node (lf 12013756563) (lf 6936804533563976614036) (lf 1117015867253227672) (lf 1157561459784024256)) (node (lf 53330676293649) (lf 16980091061) (lf 9003074085041039229124) (lf 3293511)) (node (lf 96218610196615) (lf 56630151012359) (lf 132507057823949) (lf 12886196288))) (node (node (node (lf 1188972292462395396) (lf 16643981379) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 35737416622097) (lf 16174948559) (lf 8389615707)) (node (lf 117110136316053) (lf 106115288703129) (lf 12839366271999406669900) (lf 3178773)) (node (lf 12953329809) (lf 35738356260897) (lf 135805189808295) (lf 3162467)) (node (lf 101716705222823) (lf 1712325) (lf 7449927727) (lf 548899))) (node (node (node (lf 11611021453) (lf 14362173526) (lf 11611021453) (lf 11611021453)) (lf 132504104607919) (lf 14698586323) (lf 139105067180253)) (node (lf 118208171532423) (lf 4501284810151336230938) (lf 6510338127) (lf 3277089)) (node (lf 55528357437477) (lf 106115288670369) (lf 136905372803301) (lf 3219847)) (node (lf 483373) (lf 1925327) (lf 132507192107217) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f61de84fb0939 0xb2245fc4f10d25 0xcec15fc2bf0c52 0xafa460c0e1033a) (w 0x1a82461c0e1032e 0x11d424f48c58cba 0x8a41158122918f 0x19cc30a848c9193)) (q (w 0x233630a86a09197 0x222467c57d07d1 0x188c34848d1883e 0xb7c16146918d2a) (w 0x18942a446958662 0x6b416945438a86 0x1c640c7820306a2 0x1b1c36186c90e06))) (q (q (w 0x158a2a4c0070d82 0x1a7a469c6310c76 0x185c16a48d58baa 0x236630e849e91af) (w 0x123a46dc2a105a9 0x3dc00d48dd88ea 0x184c35348df81e6 0x211c17788068d4f)) (q (w 0x20cc2de882691c3 0x55c3e948e3905e 0x201a472c8951092 0x83a473c2e305be) (w 0x21d2474c35306aa 0x1e8a475c4bd096e 0x23ac3d988ed896a 0x23c625d889291df)))) (q (q (q (w 0x12e43d348f3897a 0x155247ac8f30f66 0xbb447046a78d4e 0x23e63bf874491ef) (w 0x238447b82e91031 0x5940a887c691c3 0xb8c173881891ef 0x12ec25b886891f7)) (q (w 0xf361e6805691fb 0x23fe3d485850f65 0x159a480c4b7106d 0xbac3d949038796) (w 0x238647087990f3a 0xae2482c65d0d39 0x185434e4907803e 0x1e72485c49d1213))) (q (q (w 0x2436473879905ba 0x20ea487c4750921 0x197434f49118976 0x201417788309227) (w 0x226c10742ef91f6 0x23ee0b981930332 0x197448ac34b0d41 0x1bc63bf86f0922f)) (q (w 0x83a48cc6310585 0x12f4418491b8506 0x247e15082b8923b 0x8f6120823d05a5) (w 0xe3a120c34b06d1 0x16f434849218522 0x1b3e36786ea9247 0x239c40e82e91009))))) (q (q (q (q (w 0x1c743ae874a8dd7 0x20c2473c20307ea 0xb0a492c64b0c82 0x24a606a8927855a) (w 0x10ee21a843b1215 0x1472485c193057d 0x1a3a495c7a509fa 0x24be325892d8666)) (q (w 0x1c7e10186d30e3d 0x1a3a498c61b0a71 0x83a499c33f0c96 0x9dc14189358cd2) (w 0x36406d8820926f 0x24ee2ea86a49273 0x83a376c6d30dd9 0x218400d493d8446))) (q (q (w 0x170c34848618ffe 0x12f4442493f89e6 0x13643da4941895e 0x251617286589287) (w 0x1f1a4a3c29103f1 0x7d24a4c15d028e 0x1a424a5c17302ea 0x198c350494d8b4a)) (q (w 0x254630b86a0929f 0x80a4a9c61d0921 0x55c3c9471d8e3a 0x15f40e181f692ab) (w 0x111622285ee92af 0x7e24acc5d30d49 0x127a4adc2830326 0x1f0400d495d919a)))) (q (q (q (w 0x3e407d80f50f72 0x213c46f87c481eb 0x1f0a07ac0f50fd2 0x3ee42587e511be) (w 0x163c0fc822d0c11 0x163c14881f68f73 0x56c19c838e8f83 0x257e1a5836691bf)) (q (w 0x19da4b0c2a1056d 0x197433a49638cba 0x259e1a582d292cb 0x143a4b4c41d0b9d) (w 0x4ec09984430996 0x25ae1d885448997 0x1dc24b6c4fd0939 0x17844b7c3f511f2))) (q (q (w 0x25ce0bd81d492e3 0x259c4bac6171229 0x52409d497789fa 0x25ee3bd86c692f3) (w 0x173a4bec0070e32 0x173e29f8545045a 0x25fe195833d041d 0xfd4003897b0e8d)) (q (w 0x260601581d692f7 0x1d1a4c1c2a10569 0x4fc28f49858ef6 0x262627384cc930f) (w 0x2622266c11d0999 0x171c29f4989823a 0x263615082d29317 0x263e1968341041d)))))) (q (q (q (q (q (w 0xd5a4c8c1830a71 0x4d609d8135060a 0x25a2368c6d30da1 0x7e42a282270c02) (w 0x1b4e17281990a82 0x25a624686190a69 0x249a4c9c47512d9 0x196c350499581a2)) (q (w 0x26660c181d4932f 0x1e8c1e589930f49 0x12724cdc3bb096a 0x1974339499d88ea) (w 0x26861a5898c933f 0x14ea4d1c14b0f25 0xf6430349a58306 0xe3419a88e8934f))) (q (q (w 0x71a4d4c14b071e 0x25124d5c175048a 0x1b1c00349458c8a 0x187424746c78d92) (w 0x9141c546c98572 0x10642e849ad849a 0x1f122e8c6090c1e 0x169430549af89fa)) (q (w 0x26ce20886729363 0x83a4dac0c30925 0xd0c34f49b78382 0x26ee08d81289373) (w 0xada4bec97d0405 0x1c6410149bd8c2e 0x123c30a86728e33 0x27063098534937f)))) (q (q (q (w 0x83a3a3c74707e9 0xca410749c38646 0x185433b433b8676 0xb1a4e3c48d138b) (w 0x272e49989c98c6e 0xaba4e6c26f1331 0x17242a040bf817e 0x273e1d08490855f)) (q (w 0x1b0636186c1000d 0x19ca361c0eb0945 0x274e32e89d18b4e 0x146a4eac1550709) (w 0xa8416b49d789fa 0xede1db854493b3 0x1bba4edc119024d 0x3ac09d46ef8efa))) (q (q (w 0x277e08c80c093bb 0x169433cc65d0cf1 0x266e25e899a93c3 0x1efa4f1c0eb021d) (w 0x1aa430749e5828e 0x27a608e812693cf 0x19d24f5c1470275 0x1d6a4f6c5af0632)) (q (w 0x2623adc3f511f2 0xcbc4e1424f849e 0x270e0a887c291f3 0xc961928335041d) (w 0x14da4f7c5a50bf1 0x27ce15c89f18c36 0xe341c4827d11f1 0x18dc11182c093eb))))) (q (q (q (q (w 0x23a24fbc2270d1a 0x24405549f9833e 0x27f62ea869c93f7 0x23e24ffc6130ce5) (w 0xb02500c333116e 0x280e10282ab034e 0x239a502c17b057d 0x1562503c5dd0bbe)) (q (w 0x17542aa4a098c32 0x28362ea85f89417 0xe241c7828b11d1 0x28462d38674941f) (w 0xe32509c0d9057d 0xcbc47c88e9048a 0xe3c14488e8942b 0x24412a4a178712))) (q (q (w 0x23e450a88e904fa 0xb0a048ca17065e 0x133c061868f0c6e 0x128212ac48d0922) (w 0x13b43474a099412 0x286608d8308942b 0xb6016802f057d 0x49a017c5d30ac1)) (q (w 0x1440e34a1b8236 0x16f43464a1d849a 0x21cc2ea886c943f 0x24f6123893c9443) (w 0xe3c16182c90556 0xdf61be89fa8593 0x288e312863b0581 0x2896312863b0589)))) (q (q (q (w 0x2aa368c6d1000d 0x14942ab4a27811a 0x2c00481049453 0x4161858a048017) (w 0x1562502c0310259 0x196c3494a2b8a4a 0x9c43d84a2d8b4a 0x9c44394a2f8f02)) (q (w 0x440804a318f12 0x23a41c640118206 0xc9c107410182ae 0xeec0174103866e) (w 0x28ce2948560805f 0x1cc251ac5d30ad5 0x26161d583f5130a 0x28de197828b071d))) (q (q (w 0x28e634586330a8d 0xb2431b859d0d19 0xb2619983890586 0x28ee018822b034d) (w 0x93a468c03311a1 0x5d450e424f809a 0x28ee0b98a3a943b 0x17ba0e4c1750391)) (q (w 0x167c2f545ef8b3e 0xf561cd83d48bd7 0xee2243c39d090d 0x5d40e343b98732) (w 0x72e0ba81ca838f 0x17322f6c59f0bd9 0x5cc0d345cd8b3a 0x68e0b981a2834f))))))) (q (q (q (q (q (q (w 0x6920d4c1730351 0x167c22241a582e6 0x2fe18380be888b 0x1a52183c1731279) (w 0x16542dd469581b2 0x16e62ca85b88b77 0x6f22dbc5950b6d 0xe441d541bd82da)) (q (w 0xf0e1c983c28757 0x6321e2c3930789 0xe441d4418d82d6 0x17862cb85e08753) (w 0x63a293c5990a4d 0x5ac0c8418f82d6 0x24f603489568323 0x25aa4abc2dd12b5))) (q (q (w 0x191c157495b8c9a 0xede32683b6855f 0x27da4b5c6471471 0xa1c3dc433d867a) (w 0x82e1058a028f73 0x10ea4fbc155142d 0x165c503443b8a06 0x2460aa80909407)) (q (w 0x952369c6450da5 0x5ac2a442558c96 0x1b3636680068a93 0x1a362c6c5000d) (w 0x1c5410140078d96 0x1c5638b82028d97 0xfd2101c71b0405 0x1d141fa47178e86)))) (q (q (q (w 0x1d0e3a483f48e37 0xfd23a2c74b07e9 0x1d8c29343f58e9a 0x1d2e3b385268e93) (w 0x149a3a6c7610a4d 0x1d7c29347618eca 0x1ce63be87388a4f 0x1c5a365c77d0d95)) (q (w 0x1df429347178efa 0x1c163bf87048a4f 0x1c52362c77f0d89 0x1dfc38d47158efe) (w 0x1d363bf874c8e37 0x1c1a370c77b0dc1 0x1dec38747078ef6 0x1cc63bd87308e1f))) (q (q (w 0x1d2239ec77b0e79 0x1dd439947498ef6 0x1c8e3ba87228e67 0x80a003c775000d) (w 0x1dd43a142038eea 0x1b663ae86d88e87 0x1bd2371c75d0dc5 0x1d7438046f58eba)) (q (w 0x1cd63ae87348e03 0x1d4a39fc75d0e7d 0x1d7436647538eba 0x1d163ae87448d9b) (w 0x1bda385c72d0e15 0x1cb438946f78e5a 0x1b9639686e48e27 0x6a395c72d0e55))))) (q (q (q (q (w 0xff400d472d90b6 0xe761ce801a87fb 0x6a1ccc3990035 0xe6c00d475d90b2) (w 0xe7e1cf801a8737 0x6a1fcc3f90035 0x202400d44018802 0x1d8e42a801a8ebf)) (q (w 0x6a3b2c84b0035 0x213c00d476790ca 0x1dee3d0801a8eeb 0x6a3bec8530035) (w 0x1e1c00d477f903e 0x6600c84048037 0x10123c3c7e10809 0x54202400f801e))) (q (q (w 0x10163fc8786802b 0x2fa396c7f90e59 0x1fdc3ae40bf82ee 0x5e60bc839e8ebb) (w 0x1d821cfc1710e95 0x5c4293474b82e2 0x1d360b8874c8a4f 0x1d7a3a4c1710e91)) (q (w 0x1fc43b1475f8fae 0x1d8e3f287648ec3 0x1dd23b2c8030ecd 0x1e5c3bd47678fd2) (w 0x1dee3f6877c8eeb 0x6a3bec7db0efd 0x192c19e401b8f0a 0x161e2c386d2867b)))) (q (q (q (w 0xad2369c18313e5 0x25f23bfc1831262 0x21823c2c2a50546 0x22cc00780150032) (w 0x1e864f882b48f0f 0x24f40fa82230351 0xb123f0c1c30afa 0xda23f6c199055a)) (q (w 0x60c15a47f984e6 0x207e1d084949013 0x212e50886171011 0x15ac427c5d30d3d) (w 0xb02429c6330cb6 0x82c1558855806a 0xcf4123820f0417 0x2166164838f0712))) (q (q (w 0x216e15f8a3b0259 0x25ea432c9ff0a6d 0x147a498c47908ee 0x5ec29c497b88a6) (w 0x12340618619057e 0x8b42e649f18926 0x1a3434782c10842 0x24d24f9c62b0c62)) (q (w 0x24d6348868f044e 0x25f24dec9bd0ced 0x21620d8c1b1036e 0x69a42cc3330c96) (w 0xb041618035045a 0x27fe348868f0c6e 0x82e155820b0585 0xa26144827d041d)))))) (q (q (q (q (q (w 0x155a503c3430709 0x284629285d5036a 0xfd24a7c4f9129d 0x132250bc44f08a6) (w 0x2dc08a4a398cc6 0x173431b8692816f 0x28ec03f8081058e 0x16a42fb4a3d825a)) (q (w 0x29060da8a28947f 0x19a4521c2ab1431 0x1b2c392831e948b 0x16542cb85f8863f) (w 0x5b40b581d4948f 0x292e268848e9493 0x199c28584831311 0x121407e80c09313))) (q (q (w 0x12160688119055a 0x1ffc45982890f21 0x1d143b685ba9167 0x293e2088492949b) (w 0x1232528c2a905a9 0x13e428d4a5389a2 0x133c4a64a5589a2 0x296621085cc94af)) (q (w 0x69a52dc05903b5 0x28b434e4a5d8446 0x297e30b82d2945b 0x176433284d711cd) (w 0x253c35286a10a32 0x298e0d982d694c3 0x1ae03d806b0159 0x123a513c063144d)))) (q (q (q (w 0x17542fb4a65899e 0x29a626c899e94cf 0x16542cd86751169 0x29a62d38a6894d7) (w 0x19ca536c7250635 0xa9c30f4a6f8b36 0x29ce330867694e3 0x289e0358a2710c1)) (q (w 0x29d611b82390d3d 0x29de1ca83910919 0x29e611b82390d49 0x29ee2cd85970d3d) (w 0x165438b87690b71 0x8d452f8a7494fb 0x1b2c3904a5f846e 0xa429d472184ea))) (q (q (w 0x1d3e38b874e94ff 0x14da2dcc2170b71 0x186c2ac4a818b32 0x8dc11a82d89507) (w 0x2a1e11b82d2950b 0x187a537c59514dd 0x85433d4a898a4a 0x16cc1d189689517)) (q (w 0x2a361878a728b67 0x14da547c0430ab1 0xe8c4984a918a4a 0x29de53b848f0926) (w 0x2a4e21884370aa9 0xea2547c041151d 0x61453f4a958812 0x103c20a853a94ff))))) (q (q (q (q (w 0x21743588834952f 0x1c7c3b7486390c6 0x1a722dcc5950b72 0x259a54cc59b0b2e) (w 0x1a8254dc16d02de 0x2a7e1a38a9d8cca 0x272a550c4150a69 0x194443b49cb8c96)) (q (w 0x2a961e585609547 0x1a72553c5a50d15 0x2aa627f851d085e 0x187a540c5951501) (w 0x19d2297c66d0a5e 0xdc1cc49c19382 0x2aae2e281a68733 0x1d82556c02703ad))) (q (q (w 0x1d860078019002a 0x2a8a545c2171515 0x200c5004aa38c96 0xd0c3504a018666) (w 0xe660b98398955f 0x25a2558c17b0a75 0x1a824b4c409081a 0x199434f4ab389fe)) (q (w 0x178c1e8844a956b 0x2ade286809308c6 0x2ae6204840d1195 0x2aee3a2876d0b6d) (w 0x1d1a55ec7790bc1 0x98c38e4abf8e7a 0x13c44434ac184b2 0x3c00a87669587)))) (q (q (q (w 0x289a562c8810032 0x11dc2464a278292 0x1a8e33286a2958f 0xb52564c6690d25) (w 0x149429c497592ea 0x2b360aa838a9597 0x1a72567c2170a6d 0x9441074ad18ba6)) (q (w 0x18cc33485670ac2 0x2b4e348868f0b8a 0x2b5622f84650f0d 0x1a32181c3030415) (w 0x17143464ad78cd2 0xe624bfc20f12fe 0x13e43a24ad9802a 0x11dc5294adb89fe))) (q (q (w 0x1aa419f893e94a7 0x27d412988f895bb 0x2460aa89f70122 0xa2e145827f041d) (w 0x5de0bb81730581 0x159a4fac15f071d 0x5da56fc4a50c72 0x3541cd4ae18662)) (q (w 0xe6e32f867281ab 0x71a4bac34b12e9 0x2b8e2b3856104a2 0x75242ac8550585) (w 0x73c2fc4ae5836a 0x4b2573c5371452 0x2aac1604ae98102 0x18ac318868d10aa)))))))) (q (q (q (q (q (q (q (w 0x14942ea8ae690ab 0x2b9e22085ec9557 0xf0a549ca930a39 0x1cd43b64aeb808a) (w 0x2bb62db876d8756 0xd24577c1b905a5 0x10bc215855495e3 0x632549ca9315e7)) (q (w 0xc5433a418d843a 0x2bde19982c295eb 0x241257cc0d90585 0x169c2fc4afb8baa) (w 0xb2632582c895fb 0x121c31f4aff8d66 0x18fe2de868a890f 0x147a580c4570bf9))) (q (q (w 0xab43af4b0388ae 0x215642a89f2960b 0xeaa583ca250a89 0x239a584c6c10e5e) (w 0x1a8421985db0cca 0x1252585c49d0d4a 0x19441614b0d88fe 0x2c463298658961f)) (q (w 0x15024cdc99b0ac1 0x14a44cd4b138a52 0x10f22b7c6530ade 0xa241c2443d8876) (w 0x131c2474b1582aa 0x5bc16944c78986 0xb744904b1782da 0xe2418283069243)))) (q (q (q (w 0xd2c16a4305871e 0x2c6e32e861e9633 0xafc16182ad0731 0xf1c2b04399892a) (w 0xb8c0cc82be963b 0xe541c9896c963f 0x2c84257884c9643 0x1954552485190a2)) (q (w 0xe541c984a09647 0x214625d8850964b 0x1fb2593c6470d15 0x8b40d147ed8c9e) (w 0x2cae19c86909653 0xafa182c305057d 0x1252596c19905ba 0x192445f4b2f8a7a))) (q (q (w 0x1e7e428879e917f 0xd92428c65b0c3d 0x2cce12b8b318696 0x43a173c2e70585) (w 0xda259ac14f00e6 0x19141734b3784da 0x2ce6150861e85cf 0x150259dc34b1275)) (q (w 0x3dc09d4b3d8b7a 0xec429f4b3f82ba 0x25de0da89769683 0xe125a1c4fd122d) (w 0x191c31f4b4591d2 0x2d1e2ea89128c7f 0x49a5a4c46b0a41 0x18425a5c1610662))))) (q (q (q (q (w 0x16f456b4b4d8522 0x2d3e294854495af 0x24b257fc2df15fd 0x191c50f492d8d66) (w 0x19541e58568943f 0x2d4e1508b1896a3 0x2b25aac26f0bf5 0x19625abc4690102)) (q (w 0x18225acc64505c2 0x18225adc6110882 0x3640934b5d8bce 0x70c0fa4b5f82b6) (w 0x2d8e1e7856096c3 0x18e42a28b290a7d 0x11342904b298c4e 0x1abc4914b6589ea))) (q (q (w 0x1904354865896cf 0x2dae267869296d3 0xb125b6c3e3021d 0x2dbe3278199019e) (w 0x1d8a5b8c8d905ad 0x21c400a800f0032 0x33406b876296e7 0x2dde12585ec96eb)) (q (w 0x2de60cc82ab0581 0x246a5bdc3bd1325 0x11d4250491b84ee 0x105426183f496fb) (w 0xd3c1a888e696ff 0x2e0e01b81a29703 0x2e1619c86b10d21 0x2b26107898f1591)))) (q (q (q (w 0x2e1e06280c70da1 0x1dd25c4c4d9138d 0x1ebc00780150032 0x9c3688b7e9717) (w 0xad433b82b70cea 0x1e163c282b696ff 0x25825c6c075021d 0x298c0c74b8f8916)) (q (w 0x1c64366870701de 0x87433d4b918e3a 0x12825c9c319056a 0x2e5607782d7008a) (w 0x25725cbc42b0789 0x1f724aec34b09fa 0x13f44634b999342 0x2e760a387b69737))) (q (q (w 0x29225cfc4cf12c5 0x189c0604ba184e2 0x2e8e2d388648c4f 0x127a5d2c73d0ee5) (w 0x57c1c249099212 0x2ea606c82c8974f 0x13ae27585cd0d19 0x2eae16f89670fb9)) (q (w 0xe225d6c19f055d 0x2eac3ca4baf82a2 0x1f725d5c16f02da 0xd0c58b4bb19536) (w 0x5a45bc891b070e 0xccc5d5864b0fea 0xe1c49b868c9767 0x2c5c29b83430b4a)))))) (q (q (q (q (q (w 0x1fd40b48bb30fde 0x2eac325817102d6 0x95c1c347ef8666 0x1f5458b8a490686) (w 0x2ec45d583330fde 0x24de2948aa48fdf 0x52c1c28a451235 0x5a619987f502d2)) (q (w 0x29243c1825713a9 0x1edc0b487d51742 0x1fec1998b170686 0x2eac54d87dd0d62) (w 0x11d430f41698fde 0x1ede0b8816f0f07 0x1fbe32e84fd13f9 0x1fd632e84fd0d39))) (q (q (w 0x2cd2522c5b70ce9 0x136446e4a9b85c6 0x2eae2578794954b 0x12dc3f1865d0f6d) (w 0x5a440087b78f2a 0x2d120b4cbab0fce 0xc8c5bc4b4582a2 0x1f8a5d8c2dd0c9e)) (q (w 0x95c52447e3896e 0x2ece2e987f49493 0x2ed632683b10929 0x2ede0e183cf0acd) (w 0x25325dcc4190a7d 0x5ac48f494d8616 0x17325ddc1690fb2 0x1e525dec4250462)))) (q (q (q (w 0x1e40874bbf8976 0x5b416b80eb1783 0xe143ee4bc382de 0x1640e9825706ba) (w 0xb5c1a180eb021e 0x5ac0b7816d162e 0x2f0c3ea82b50616 0x5a43ec816b02de)) (q (w 0x191c2de869283a7 0x4b4019841f0772 0x12241d0848d099e 0x2926524838a8fbb) (w 0x285c5d081410a39 0x198c52486b10ff6 0x1ca4395870109fa 0x2c5c1ad8343063a))) (q (q (w 0x8040fe87d505e6 0x1edc40087f30fbe 0xad418581710c3e 0x1f643f581d302d6) (w 0x1e545df847502d2 0x135c4bd416b82de 0x5ac1748b9882df 0x1f643ca816d03a6)) (q (w 0x30c5dd416982d2 0x5a63ca8b9d02d2 0x5a20b5c4fd0a31 0x1a3a0b4c795097a) (w 0x5c6185816d89e2 0x2eba0e9c6350929 0x19240b841fd85d2 0x1e540b487e282e3))))) (q (q (q (q (w 0x80613c89fa82d3 0x138a3cac6630c3d 0x18544b644e38816 0x17f23dbcaa90856) (w 0xb5a3eac4150816 0xce449f47d981d6 0x1f8e2d286068fbf 0x5a60b48bab0fcd)) (q (w 0x1d223a5c3970e95 0xe5c1cf4749872e 0x149e1cb8526873f 0x1f7a1cbc3970e99) (w 0x194c4cd474d8d62 0x1f9e3238ad68fbf 0x2d7a3f5c64b1259 0x193c5bc47f38662))) (q (q (w 0x20061718b6e8ff7 0x1f822d9c4dd0b65 0x18844f947e18012 0x25ee2ca8a4c925b) (w 0x27fa42ac62110a9 0x19441cc499b8c96 0x214e31588528733 0x15a24bfc64b12fd)) (q (w 0x20022b2c5650c5a 0x1a43f04569855a 0x200620589688fc3 0x247a4b4c4dd1571) (w 0x107c09449f38306 0x135c1fa441f8836 0x14944c849ff89a2 0x272c31a8b2e9323)))) (q (q (q (w 0xcfc278868f0d22 0x6456c4a4981ca 0xf7c30785e7149b 0x69c2e681eb03ca) (w 0xb0c1078037083a 0x199c0b9822d092a 0x168c31a86370cd2 0xcfc49989cb0d22)) (q (w 0xde32484f101ca 0x1a440f2cbbd0259 0x2c4547897c83d7 0xae415a823705f2) (w 0xa844c682d703aa 0xad24bec169036a 0xa844be81d5042a 0x1e7c1508907036a))) (q (q (w 0x14940da81d7120f 0x29042cb897d8306 0x29042cb89069553 0x241e29281b503ae) (w 0xc6a55cc39f0c3d 0x62c15c4ad7818e 0x2c260b48b0895b3 0x24ca58bc4bd0f39)) (q (w 0x2da2499c66709ce 0xf7c3034b2f8b1a 0xbe417d82d296bf 0x222c520880e85f7) (w 0x1d8644d876096d3 0x35257cc2e315f1 0x135424640d581ce 0x5a43688b0907ea))))))) (q (q (q (q (q (q (w 0x3b415482d681cf 0x13744d9848c96df 0x1b0436f80c896f3 0xb8c5e04b9982d2) (w 0x6461098190973b 0x1dea5d0c4fd1109 0x6a5d5c0f701e6 0x1e3c00a800f0032)) (q (w 0x2ebe26c85188037 0x2eee07680ef1731 0x17ea5dec4ed0d25 0x25ea5dfc235047e) (w 0x2f0e2fb85fb042e 0x3c25e2c3170ced 0x2f1e16a82d30082 0x14dc20885ab11cd))) (q (q (w 0x1a725e4c1690a72 0x1a7a5e5c6630a02 0x1d041e24bcd91ae 0x140428188e6979f) (w 0x18e424a4bd182d2 0x102c28d4bd38c4a 0x5a45014bd58a3a 0x29860b48a609407)) (q (w 0x1b020d8c1690361 0x5a400346c182d2 0x1b160b486c4800f 0x1b42498c1691261) (w 0x5a436346d182d2 0x1b360b486cc8d8f 0x1c7a38ec1690e39 0x5a438c471f82d2)))) (q (q (q (w 0x1b2e0b486ca8e33 0x80a38ac1690e29 0x5a453b420382d2 0x239e0b488e694ef) (w 0x1c82560c1691581 0x5a418f472182d2 0x16e60b485b8863f 0x2e02585c1691615)) (q (w 0x5a43c24b8182d2 0x2dfe0b48b7e8f0b 0x2e425c3c169170d 0x1c440de416982d2) (w 0x1d0c3ab4b918d9a 0x15c449b44e389c6 0x2f5e366871c926f 0xfd2134c26911cd))) (q (q (w 0x1b0436a4bd9970e 0x63c366870897b7 0x2f7e28186a497bb 0x1dea5f0c4fd0d49) (w 0x223c00c800f002a 0x2f9636883f497c7 0x2f9e27984e71715 0xb0401682ad0ee9)) (q (w 0xb5c30d855697d3 0x4ac097812c97d7 0x4be0c182b88257 0x1dd25f6c9f311c1) (w 0x8bc0964bef80e2 0x5d44db4bf18462 0x1c5c3aa84de936f 0xadc0138bdc89bf))))) (q (q (q (q (w 0x8fc4c64bdd856a 0x13545c088e71226 0x2fce18c831109ba 0x176434e842d0bed) (w 0x2fde0588b9897eb 0x2fe627d84f70e8d 0xc225fdc2390bc1 0x2ff631983098c76)) (q (w 0x15f459188dd1101 0x1b225ffc5a10b3e 0x1b265ff88150306 0x16742cf846b0c0d) (w 0x168c323868c88d7 0x1a4445b4c018b3a 0x300e2ce84cf09b2 0x167432685711681))) (q (q (w 0x13f44624b418b42 0x1a32603c343180b 0x30262ce85a30c92 0x15840ee83d70a85) (w 0x16842ce859f0ac6 0x7741eb85649817 0x302c31085410a7e 0x302e2d0859d0b3e)) (q (w 0x5ec0c185431135 0x15840d583d703aa 0x16842ce859f0ac6 0x303625d888e87af) (w 0x1a3445b87af180e 0x2c8c44083d70c42 0x16842ce859f0b46 0x8fc365872e87af)))) (q (q (q (w 0x17e4011848b152a 0x76c369853b0bfa 0xc6418888651332 0x2a560c185a71096) (w 0x2874061810f0f5d 0x1884438856b0d92 0x1a443468649099e 0x1d844578a95116e)) (q (w 0x15c42ba83dd07ce 0x167c2d1881507ae 0x164c20183ff07f6 0xb6a1ebc5a10b3a) (w 0x1ebc08782a101d6 0x158c06181ab03c2 0x133c310887117fe 0x168c348868d0c92))) (q (q (w 0x167c2d0857d0b3a 0x223c25d8b8a85b7 0x220416d88b7180e 0x95c1eb857d1646) (w 0x100c1ff83fb0b3e 0xdcc1b783430b42 0x247a16dc37506da 0x74408783d78186)) (q (w 0xa8416a898d01d6 0x301c5f146c980b2 0x12dc3d74a1d9102 0xffc2018b8a97ff) (w 0x167c5b14c0f87f6 0xc6c33a4b638b42 0x22dc248817f0a66 0x192c06187270ec2)))))) (q (q (q (q (q (w 0xb0415f86c70c9e 0xa9c154817b0042 0x7540ec86170c3a 0x6ac0f1881505a6) (w 0x100c1ff83fb04ae 0x15aa608c82d10ae 0x2d8c6088c1387ba 0xd0c2d0859f0076)) (q (w 0x304c2b14c1190e2 0x30562d0859f1827 0xafc60bc0d90f5d 0x30540e381dd1833) (w 0xd6c5ff8c110412 0xb6c416836f06da 0x1d1c39e83c49823 0x188460b82c2982b))) (q (q (w 0x20b41b6836f1822 0x6ac60942db85b6 0xd0c2d0859f05a6 0xb6e16d829f0c62) (w 0xfec25d8b9b17c5 0x21c4608c40307fe 0x3e41ac4c13896e 0x43c0758c13158a)) (q (w 0x834104802d01ba 0xd6620183ff07f6 0x168c609c64b0d19 0x153c1694c178b3a) (w 0xd0c32e861f0d3e 0x364161829f08ea 0x220416d88a506de 0xdd460b88b7095e)))) (q (q (q (w 0x12dc438454f86da 0x278a2a7c54f1837 0xafc0d38c1103ce 0x1944327887101b2) (w 0x81c25788810a9e 0xdb41b7837306b2 0xdce0da898c86b3 0x12a42598a1d116d)) (q (w 0x100c1ff83fb1812 0x253c1e08bd88a9f 0x22f43b083a31326 0x237445b8c01091a) (w 0xd0c42b8593180e 0xffc5f18c0308ea 0x2f9250ec40307f6 0x12ec50e4bd981de))) (q (q (w 0x2b122a7c54f10e2 0xffc1fd854f095e 0x22941b683750806 0x2e2c1ac882d05b6) (w 0xb6e1fd83ff0806 0x16741d8864d0a7d 0x6d40ec43598b42 0x167c5af853e86db)) (q (w 0x153e2c085a10b3a 0x180c2a0817b15c9 0x16842ce82570a9e 0x12bc3d7454f902a) (w 0x146427e8ac5143b 0x11ac2268be309b2 0xfec2cf85810c0e 0x11ae2ce840307fe))))) (q (q (q (q (w 0xacc2a183a10925 0x258c0da81d502f6 0x1ae43018be309b2 0x20b443888b708d6) (w 0x153c327864d0c8e 0x100c1ff83fb04ae 0x1c6a235c8150b3a 0x11640628751098e)) (q (w 0x10b401f861901ce 0x156c2ab869d0b5a 0x1754506865d0bf6 0x215c2c986bb0a22) (w 0x7640c088b7115e 0x6d4416887103aa 0x193c32686430c8e 0xa6c04d881504ae))) (q (q (w 0x824103889b08d6 0x15041f0854681cf 0x16842ce81d502f6 0x6d440a454f902a) (w 0x10343a784588c07 0x17ec5e584fd0a06 0x164c2ea8a0d1212 0x180c2a7445990ae)) (q (w 0x39e44d825701ce 0xc2c1c481550f99 0x153e43884d912c6 0x22dc301c3391801) (w 0xc2c5cf454f8a9e 0x1a723a7c8b70712 0x175432e85fb16ca 0xe2419c88b70e9e)))) (q (q (q (w 0x59e2a7888f02ce 0x2f2c24680291309 0x215c2c9847511ba 0x12ac562454f8baa) (w 0x10b429084cf0a9e 0x1a742d6844d09ea 0x175432e8a0d0bf6 0x22bc20183ff07f6)) (q (w 0x13e45c0454f90e2 0x1a742d685af089e 0x19745a38a0d0bf6 0x2f8c42b85930baa) (w 0x300445b854f0e9f 0x95c0b3837f06ee 0xb6c20183ff07f6 0x22bc10482070536))) (q (q (w 0x59e073889b08d6 0x180c45b84b10e9d 0xffc1fd825702ce 0x226c23588af0806) (w 0x16bc47340e781ce 0xb7c06c82c482cf 0x7540bd8183105a 0x12bc5c5437784ae)) (q (w 0xffc2018ac506ff 0x18c434a446b87f6 0x199415387828a9f 0x1b1c25b871910e2) (w 0x28a42ac85df0782 0x7540c2817f16de 0x149442b8593036a 0x11ac40a80e704ae))))))))) (q (q (q (q (q (q (q (q (w 0x16be19882c081cf 0xffc1fd80e71715 0x115c2fd40e78806 0x17ec22b8c0c8c07) (w 0xffc147801b04ae 0x22bc2ea83fb0806 0x6e3d780e70522 0x2f3a073c0510275)) (q (w 0x2a5445b474f8da2 0x1e0e45f88b68ea3 0x229254acb63038d 0x305a5afc01b1816) (w 0x280645b82091402 0x158c44d86210a81 0x76c0d5817b0306 0x16842ce859f03b2))) (q (q (w 0x15045c1853e96cb 0x16842ce82071707 0xb4427e84a2973f 0xe0435c86c917c6) (w 0x303c20183ff07f6 0x16744d38291102a 0x167c2d08b231102 0xddc1dd801b114a)) (q (w 0x1f340a88b9f0ec2 0x158c46985650c42 0x16846078b650562 0x167c1fd83ff0806) (w 0x6c4528291102a 0x188454a49a784ae 0x5ec0c1889b0a82 0x269c54ac1ab03aa)))) (q (q (q (w 0x20542ce820904ae 0x168400d88a50522 0x3ac5be8870934f 0x1f340a8810f096e) (w 0x7d41dd81a9006a 0xba415882070aca 0x1684591888100f2 0x35c39641a98b3e)) (q (w 0x544099810f017a 0xa8416b80eb0f9a 0x1f8404c81a90356 0xa3c1748b5f00f2) (w 0x229460782db0412 0x2f615883ff0036 0x20542ce82091529 0x2df460d41a98b42))) (q (q (w 0x15941dd86c905a2 0x16842b186551102 0x1a343a846c98b3e 0xad418586c90702) (w 0x1d8415083770306 0x158c4698621173e 0xa6c0b18b650352 0x269c45780bd102a)) (q (w 0x167c2d1820704ae 0x100c1ff83fb0412 0x22942d0859d0b26 0x2f61588c0f0036) (w 0x1b140d4c0c510e1 0x1b262b8889a86ef 0x1d4600d85751149 0x1d8645289990d91))))) (q (q (q (q (w 0x17425b83770dad 0x215c0e8891f003e 0xa6c3b081b30136 0x2f43a88209040e) (w 0x205412b801b181e 0xdde34c861e83a3 0x7440ed81830d91 0x205400d88a504ae)) (q (w 0x35c08741d1817a 0x1b5e076849e8d93 0x229405e857d03a1 0x277425040bd8036) (w 0x21c44ce847509ea 0x71c14784b7049e 0x158c2b08b630776 0x16843e681510412))) (q (q (w 0x6c452859f07fe 0x27aa0e8cc0f05b6 0x27aa027c053009e 0x16ba026c051009a) (w 0x82402681c703ba 0x2f441682df05b6 0x1363188621181e 0x12ec5f189931835)) (q (w 0x1f3402685650776 0x167c1fd83ff0806 0x74400d88a5181e 0x195444084bb0a1e) (w 0x100c1ff859f0ac6 0x303c00d88a50b42 0xf2c0e88880809b 0x6c452804d0abe)))) (q (q (q (w 0x18842a7404d87ba 0x2f406c882c83a3 0xdec15f42db981e 0x7540bd82db021e) (w 0x71c0288049102a 0x15ac2b081ab03c6 0x2f441682df03a2 0x95c2d082090b3e)) (q (w 0x13400d88a5181e 0x15d42be82988037 0x13600d8209040e 0x22da05ec4bb0f5d) (w 0x2c8c44041d1867e 0x1342d0859f09fa 0x23ec2a042db911e 0x167410682091136))) (q (q (w 0x2674438437b8b42 0x19541dd8881096e 0xb6c3d785630aca 0x1362d0859f009a) (w 0x6ac1eec95105a5 0xb6c1a5804d07f7 0x13605e801b1086 0x184c2aa849b08b1)) (q (w 0x22bc2ea88d50d4a 0x229412b878f0526 0xc2c57c42db809a 0xc543c144598f5e) (w 0x153e2ce85a30616 0x223a2afc4cf0919 0x17f445740bd817a 0x16be12b844d0c0a)))))) (q (q (q (q (q (w 0x181c3c7844d130d 0x210c2ce859f0526 0xd2c42147518036 0x26c16d47618036) (w 0x13b434886af053a 0xd941858315116e 0x167410482070ec2 0x1e0e00d884304ae)) (q (w 0x95c1b4813f05b5 0x1e0c447801b1086 0x1d8650e88810ec2 0x1e0e00d8b331085) (w 0xdee44d864f06f5 0x245448985df17a1 0x215c2c9865d0696 0x134452801b1086))) (q (q (w 0x235624d82d891a7 0xc5c18785b311a5 0x192c32888b710e2 0x234e416801b1086) (w 0xb8c08782bd03e9 0xb5409e80eb0f5e 0x6c421825706d2 0x1e0c4698459053e)) (q (w 0x1d84416888106f6 0x1943d742bd8696 0xaf40f6802d0e5a 0xc2c4698459055a) (w 0x6c42188810f06 0xb63b0882d06f6 0xaf610c82210a6d 0xb8c06c80f9021d)))) (q (q (q (w 0xda409e87af0f9a 0x6c42182570696 0xb60168761105a 0xd2c1b2830b1831) (w 0x20b401681ed03ce 0x6c42182570ec2 0x3e625e87ae805b 0x79e18683130e3d)) (q (w 0x7b60da8a8312cd 0x10cc1e186d10e81 0xf401082a90936 0x7b40ea82d90d3e) (w 0xd2c48b836d12ce 0x1abc45b865d036a 0x167c44784710c0e 0xa5c12b88570b3a))) (q (q (w 0x205410482070532 0x210c02688a5005a 0x11f40d8436d8036 0x215c2c9896d1456) (w 0x15c075895c88b3 0x1c62238c063011a 0x6c43638a290bbe 0x11c41e0872d015e)) (q (w 0x5fc0c284590776 0xecc44d85250a72 0xa5c42b859306b2 0x13f454f8209040e) (w 0x13445288150f9a 0x6c421836d005a 0xcfc41640af8742 0x27fc0a48b870fba))))) (q (q (q (q (w 0x243c24683c10186 0x21c423a899316f6 0x164c2d183a1015e 0x11bc30386bd10ae) (w 0x8241038299052e 0x1f34288859f0b3a 0x3e4016804d114a 0x1eba057c01b06da)) (q (w 0xa5c23783e900ea 0xb410482070532 0x2be44080af0036 0x234466834312f1) (w 0xeec1ea805312da 0x143c27e87cd015e 0xa5c20183ff1102 0x1340168209040e))) (q (q (w 0x28741b685110036 0x14e5ed805c805b 0x2be1e080ef1411 0xa5e06680f31669) (w 0xdb632f84d50ce5 0xece31086310581 0xa6450e82db1101 0x81c104829d0136)) (q (w 0x6c421834b0036 0xa742c7802c853b 0x7b446a83dc805b 0x205414ec1b50696) (w 0x210c02688a5005a 0xb650e88810036 0x72e02481e10395 0x16740f181dd0a81)))) (q (q (q (w 0x1de20f0c02d0b42 0x160414c42db8e3e 0x6c104820703c6 0xefc4c243d5805a) (w 0x184c32f8b090ab2 0x19ec01480c50822 0xc544de8b890cee 0xb40d588570b26)) (q (w 0x210c295804d114a 0x2ffc43884d90036 0x25cc2a043bf817a 0x16741bd864f102a) (w 0xb40d582570b42 0x7845cf437b8a56 0x20b41df88b70c8e 0x1d420f0c3d506f6))) (q (q (w 0x17f42d788af1806 0x2f45ff887104ae 0x175c473437b889a 0xefe42b859314fa) (w 0x95c4cc87611029 0x78444d802d0356 0x2e74028872c87ab 0x29414b80d90072)) (q (w 0x4fc3c787cd0f5e 0x7741f481df027a 0x210c05e8a2b0776 0x22940f0889b0036) (w 0xb40e581e30356 0x2961d08209009a 0xbe426884d9077d 0xdac1b4851f057a))))))) (q (q (q (q (q (q (w 0xe841f4844d014a 0x95c54885390822 0x2ffc43882090396 0xeec51484330a4a) (w 0x6c42180bd1456 0x13445281e11136 0x78c1ea882d0356 0xdec1f44297805a)) (q (w 0x8240e583a10a66 0x78444d8a2b0776 0x78c0d5804d114a 0x243c23541cb805a) (w 0xa5c5ff88710396 0xf5441682bf0186 0x72e01681df03ba 0xdac0528b8903a1))) (q (q (w 0x21c412b81cb0616 0x6c42180bd17fe 0x8240e483d5105a 0x268200dc02d009a) (w 0x13f4350402d836a 0x134c501404d8696 0x7260bd82ba814b 0x239a0e5c331071d)) (q (w 0x68a0e8c5ab0b52 0xa8c15a41dd806a 0x13fc2ee869c83c3 0x6141d3853883c7) (w 0x6dc1e08a2a852f 0xdee28183f4836f 0x156a1eac655126d 0x17642fd4459836a)))) (q (q (q (w 0x1b1a2d0c42d08e3 0x2ad22d7c7190366 0x9bc1b245d7869e 0x198418886748ea3) (w 0x239a3c1c8e70ec3 0xc2c348488189b6 0x85c2fb488f899e 0x1d5c27048d38bf6)) (q (w 0x235628187438e86 0x1d0a47dc11505fd 0x1c543864937881e 0xd1c38e4973837a) (w 0x93c09d4347869a 0x3bc01086c692f3 0xb645b781d503b2 0x1dc42f08bfb047e))) (q (q (w 0x215c2c987470e36 0x261e23a8b788043 0x2a6c08780650131 0x1ebc17183ff0412) (w 0x8243d7813501b2 0xd0c1988384934f 0x282606b87ae93bb 0x287635984ed1655)) (q (w 0x2cc445b830b1825 0x1afc2ce85a3122e 0x2f4288835b04de 0x2e5a515c5f101f2) (w 0x113c0d9896d157e 0x233449d894f08a6 0x133c1a1851907ba 0x192c1998693070a))))) (q (q (q (q (w 0x215c2ce85930b46 0x54416f84fd0036 0x2a0e3d780bd0f9a 0x3e400d86bb0395) (w 0x1ebc16f80bd0a22 0x210c3e681511506 0x13f43d785f11456 0x4fc3c741cb817a)) (q (w 0x2f4226846f0a3a 0x23408c872c9457 0x4d409b878f003a 0x1dc409e813f0d8a) (w 0x10cc01085e117aa 0x1a944a781ad12da 0x3b43e683dd119a 0x25d41a580eb01de))) (q (q (w 0x8241ad8357053a 0x14442878857041a 0x13f424b840307fe 0x8640a81cb017a) (w 0xb7c00d89dd1189 0x1ac4500420d8f5e 0x1f340a8820d116e 0x72c45780211086)) (q (w 0x2f427e87af102a 0xda4134878e8043 0x4f40a7843317aa 0x253c4d3823f12da) (w 0x1f341ee88cd0d4a 0x2a7c4ba834b01d6 0x1ebc42b859306b6 0x100c1ff85110a1e)))) (q (q (q (w 0x8405e84fd092e 0x83606c8b9c8397 0x21c446380eb02b6 0x840e58843096e) (w 0x8605e84fd0f5e 0xe42678b270349 0x1ac22683df0a32 0x2343968a0900f6)) (q (w 0x4fc3c7811900ea 0x6c2ce85a3040e 0xdaa01cc0bd0f5e 0x2f42ce851b111e) (w 0x4ec01c8136834b 0x2c2c2298a608073 0x176c2a7831310e2 0x2334352894f06ca))) (q (q (w 0x2f427e88570b26 0xe601c81a48397 0x134c4f685d91101 0x197418a87f512c6) (w 0xd0c1a68039116e 0x17c413786bf0396 0x144428788570b26 0x20b424b840307fe)) (q (w 0x3e454f835b0042 0xe640a80bd09fa 0x76c152802900a5 0xd7c1b082b50576) (w 0x69605e8857027e 0xc4c4388a5514f9 0x72e05e88570a9e 0x72c1b582630b71)))))) (q (q (q (q (q (w 0x2a7c1a681a51526 0x2a4420881b70a4a 0x160444d89910306 0x28ac3058575114a) (w 0x16742cf801b09fa 0xefa0d2c0bd115e 0x253c45e82b50626 0x69446689510d4a)) (q (w 0x60c4c88a910822 0x15d42c088a51136 0x16742cf8a2b0c16 0x2f427e8a9f0036) (w 0x51c3d741a5915e 0x3ac01c81a4836f 0x1f340db8975122e 0x20b405e84fd102a))) (q (q (w 0x184c2ab40398042 0x6de2ea89fd034b 0x1b1418981870569 0x154c0de870d0e2a) (w 0x2334352896d047e 0x26841a580ed01de 0x215c2c982a112ea 0x73405e84fd153e)) (q (w 0xe6010882d0072 0x226c0b48b410351 0xad4013818302fa 0xa8442b859312c2) (w 0x1b2c392831c830f 0x75416888c68353 0x5f445f887104ce 0x6a4185859d0b46)))) (q (q (q (w 0xc2c1c586bb0cd6 0x13f4288801b0b26 0x8441680f9017a 0xd3c1a180391086) (w 0x2dba0e5c5f106a2 0x5f44528169036a 0xad40c380270306 0xa8442b859312c2)) (q (w 0x1ebc0a881ca830f 0x61a0e5c0391086 0x15920c3c351069e 0x11bc04c824f009e) (w 0x8242cf85750c16 0x1ebc00d859d07fe 0x247c56b8870809f 0x226c0c0858106b2))) (q (q (w 0x2bc5548b6f0d9a 0x4ea04cc857036a 0x178402784330d86 0x14442878099114a) (w 0x13f424b840307fe 0x1de438e80bd0fea 0xc6436587250e3e 0x72c45786b1116e)) (q (w 0x54400d830b0716 0xe442183430f5e 0x164c010882d030e 0x2f22027c34f06a2) (w 0x15c4457889b0306 0x159442b85930aea 0x199445283bb0866 0x6ac0d6896d0c26))))) (q (q (q (q (w 0x1a944a786a106e6 0x167c027898d119a 0x8441680bd09fa 0xce435d404f902a) (w 0x144400d8385071a 0x1f3204cc0f9017a 0xba404c404f809e 0x15f40fb40998f5e)) (q (w 0x263449d81ab114a 0x6c2f880990686 0x2663d7807905d2 0x11bc1a180eb12f1) (w 0x6ac305898d05ae 0x26445787c10b1e 0x16741ff859f00f2 0x1ebc0a882e90036))) (q (q (w 0xffc288850f0542 0x2f427e84970806 0x210c0278021105a 0x1b2200dc7cd0072) (w 0x133c093402180da 0xd1438c40398a32 0x6e00d846a809f 0xd944c681cf0569)) (q (w 0x2f1c00386e88133 0x3e611085fc817b 0x1b1a0c3c13f166d 0x10cc2fd41cb818e) (w 0xfc02281d8839f 0x10c5fb4207878a 0x11d4463849d0413 0x6140ed42698f3e)))) (q (q (q (w 0x2e5c0e742a5803e 0x10c3688741040e 0x3b423a88c7093a 0x12820e7c79f118e) (w 0x130c56343578782 0xd6639b83f50756 0xd7e1d18aa10919 0x12741dfc4331209)) (q (w 0xfbc27043c18a06 0xefe21883be87bf 0x140c1ffcbfb1569 0xffc38c4403868e) (w 0x184c34f43ff8ee6 0x1de41fa8bfb06be 0x186c1af871a88d7 0x19942f082ff0ee2))) (q (q (w 0x1bdc38f8115156a 0x9bc201446b88d6 0x200428f44039582 0x164e2da86748a9f) (w 0x2f922cec3a30919 0x6d45208b6f0b2e 0x168e3cf874e8b3f 0x75a2dcc4310e2d)) (q (w 0x1acc4cd46c3808a 0x2d240f546e98666 0x1cb60b086b309da 0x14045c082bd0b25) (w 0x1d563aa84e08ee7 0x1a4c3c7c65b0d39 0x1da43308a448f5f 0x1d5426a871711ce)))))))) (q (q (q (q (q (q (q (w 0x5843e347558e2e 0x6cc3a747cd8296 0x20061a5829d05b2 0x200240ac34b0d3d) (w 0x11d42508431164a 0x75c0c881d89003 0x20b62078b088323 0x2102421c0231611)) (q (w 0x215e2ca859b15ea 0xe2a438c2150351 0x98c20148818672 0x1cb619c872c8807) (w 0xfd21bdc50106f5 0x1404281865d130e 0x11b40078088911f 0x8c42e3866708ba))) (q (q (w 0x191c3478521025a 0x1acc2768a1d0672 0xaea0b0c01b02c2 0x1e72118c3130312) (w 0x2454488446d922a 0x164a236c4c508da 0x2b3c0ea4593862e 0xb441a8871d02fe)) (q (w 0x1a745ef86130cca 0x1b3436883f50866 0x1274021879f01da 0x1d0a44dc3a708ea) (w 0x103c44d48a58f3e 0x2a241e2489b918e 0x1d1c368873d0172 0x241432e843307ea)))) (q (q (q (w 0x11b444d48af8086 0x11b623a8491091e 0x177c44dc2a70e39 0x2a44520861f02fe) (w 0x170c3d848b78a4a 0x10a421985f71716 0x1cec45b874f172e 0x169407686c50d9a)) (q (w 0x1fac348865b0cce 0x1e9c3da86b30666 0x22de021879f0f36 0x25e62a585d516d1) (w 0x1c741f7834f1615 0x1b343a78a7904ce 0x22444bc80ed039e 0x2254199899b0d62))) (q (q (w 0x10c3cf82df0976 0x14ac4638475093a 0x12ec41241cf874e 0x231c45b81cf12f3) (w 0x73e1d38475093a 0xb7c06c833110b5 0x73c26a88ae90b7 0x1274463879f08da)) (q (w 0xe9c247840f099e 0x1d3a0e7c4750922 0x166430f80b90b3e 0x73c2cd83f107e6) (w 0x1244207879f074e 0x11d424e8043091e 0x153430f41cf918e 0xfbc2628bcb078a))))) (q (q (q (q (w 0x11b60768b0887e3 0x174c2b589551359 0x83c4fe869d0f56 0x1a4449185c90f62) (w 0x18ac319865b0cd2 0xeec19987eb0d66 0x6c3cb8475093a 0x167e4ac85648ad7)) (q (w 0x1d2a457c2cf0c3d 0x13141e2861f0e7e 0xc3c3aa43ef87de 0x2c22262c4d511ce) (w 0x1d5642181b51302 0xfbc60a843317bd 0xac0eb82d1059e 0x3b43aa88431612))) (q (q (w 0x11d424e840f0086 0x1acc1c743ef918e 0x1e7c1f748b78666 0x73c23a848f0922) (w 0xe243348306839f 0x2a640e743ef8582 0x1c740bf81d6839f 0x2f7c1a8834f05a2)) (q (w 0x1b4436689ff0866 0x11d424e804301da 0x5fc0ea4955918e 0xd441a782d10e32) (w 0x10cc28e8bdf013a 0x1b4436389ff0856 0x1e7c4aa80ed00a6 0x231c23a849d0086)))) (q (q (q (w 0xb445ef4955874e 0x3054015843303ae 0x3b43aa88431612 0x1274268840f0086) (w 0x25543cf88c708ea 0x216e0ad885a8eab 0x75a4aac15b0709 0xb3c0bd8a811086)) (q (w 0xcfc14f80b9058e 0x22d430f864b01b2 0x166c2cc87ad1056 0x10c0e784d90eaa) (w 0x123c248849d081e 0x2e63cf8475118e 0x2ac20e7c6d113fd 0x1d5634889cb0b4a))) (q (q (w 0x2ab2421c9110f39 0x26061688959803e 0x264600f802703b5 0x9bc13182db17f5) (w 0x10cc11f82691322 0xa741a586a507ba 0x2a7c54c8475093a 0x187a16dc0b91086)) (q (w 0x237a4d3c59b0b32 0x1ea24d6c6b305be 0x1e9c2b586b30eaa 0x28d4445456b8666) (w 0x1acc318863b0d4a 0x15ac16f82550586 0x192c19982d1036a 0x6ac23a849d0776)))))) (q (q (q (q (q (w 0x1ed416888c484ab 0x5cc4fc456b83ae 0x239415f885b070a 0xb4446283310fa6) (w 0x95c12a856b05be 0x7c013899103ae 0x122c26780c304d2 0xb6c1ad88c70172)) (q (w 0x1c6212ac01b0562 0x19c3bd425b84b6 0x5445a2810f033a 0xafc0bb89ad0f8e) (w 0xccc16f82c3055a 0x22d22b5c01b0c96 0x8223aac595133e 0x231c246849d0052))) (q (q (w 0x2e4104c79f08ea 0x254212ac2550562 0xae415d81db06ba 0x2cc21aec0230056) (w 0x1b3438c8ac10626 0xd74248477b8d8e 0x26840d6877b018e 0x1e6c3ce8a9f01da)) (q (w 0x10c12a879f0f5a 0xd764638475093a 0x1a84219866307e9 0x60c58449dd8d4a) (w 0x127402180ed123e 0x123c248840f118e 0x28063cf89f988ea 0x2804504c181123d)))) (q (q (q (w 0x26840d6877a9403 0x10c3cf8911153e 0x2a644638475093a 0x1dee16d80c5018e) (w 0xb6e1ae82db1402 0xd7641284bb0f35 0x1e7c5fb425584aa 0x247c0c089f89457)) (q (w 0x28d62ed86a493f3 0x87c0ed80a300a5 0x1a8a051c79f042a 0x10d4051831d069e) (w 0x1c9c5cb874f0866 0xad421ac79f0d8e 0xa843358183120e 0x5f405182b48d47))) (q (q (w 0xd441a787190116 0xfac204874f06e6 0x1b745c387370756 0x1e7c06280c70d8e) (w 0x1b7623a82a1134e 0x1522483c34f1539 0x10d2522c2a102fa 0xc7410a81d5036a)) (q (w 0x241c52282b5086b 0xa840a289a70d46 0x1b1c3a086fd0e4e 0x280406380c5170e) (w 0x11d424e80430f3e 0xb6c1ad866b118e 0x60c52242db84aa 0x165c48288b48d47))))) (q (q (q (q (w 0x27e43bd87b49403 0x1dee3cf825505b6 0x231418c83510e31 0xd6c0a28434948b) (w 0x1a8c15a8a450ef6 0x1d0437e8727120e 0x27e40638b870d8e 0x95450082a101da)) (q (w 0x231c24e804305b6 0x2fea12ac79f08ea 0x1c7c3a282670eee 0x1a844ee84330cca) (w 0xb440da84d70d4a 0x75c2468a5314f2 0x7c01480271322 0x231c3cf80b904d2))) (q (q (w 0x95454c8475093a 0x199417c86a08173 0xc7410a81d484ab 0x1d3a134c34b05a2) (w 0x9a41b986a50866 0x241c35182b5148a 0x27e406386c70e4e 0x1e7c05c82a101da)) (q (w 0x11d424e80431532 0x1ccc1d540b9918e 0xb6e20784e10eae 0x149a21ac7450e95) (w 0xeac4c2872f077a 0x103c16d866f0c3e 0x19be3a5861e8a4f 0x1c9e44484bb0f51)))) (q (q (q (w 0x1cce133825d0e31 0x1d5e26e84d50e8d 0x150a12dc26504b5 0x75a132c5bd0b02) (w 0x1c6412d823500a6 0x7823bdc79f0d8e 0xfac1ef41e18622 0x6c43bd81d487bf)) (q (w 0x6b438c41b18f3e 0x20b4248477b83aa 0x31c504482d891e 0xc34560877a93f3) (w 0x1dee15082b50626 0x20ec412856b1129 0xc8417f456b8f4e 0x282616f82be9403))) (q (q (w 0x248c18581c912d5 0xfc36141c98b7a 0x10401e81d68d87 0x50a361c6c30942) (w 0xd1c1b2836704da 0x20ea1a3c17d0566 0x1d0a4b5c6af0d62 0x16862d084c30faa)) (q (w 0x124426384fd05b5 0xb6e23a89f9091e 0x1b344d383470ef5 0x31436086f90d8e) (w 0x11d41508b9505b6 0xbfa1a3c9f90f3e 0xacc2a4834f0cca 0x156a2a4c2a102fa))))))) (q (q (q (q (q (q (w 0x156e0da83730d36 0xc740fd808b0145 0x156c1cf861f05fa 0x10242a482b50117) (w 0x1404281811507ea 0xa844d381450dba 0x1c9437c8b8708ea 0x1b6c00386f30d82)) (q (w 0x28e3cf80c50d8a 0xb540da86991571 0x126c04541fb85ae 0x4542a482b503f6) (w 0x13841ef840b028a 0xd1c051848d0986 0x1be45c38759134e 0x1c37986c10e4a))) (q (q (w 0xb6c06286c50db6 0xa845ca89f90172 0x502003c79f08ea 0x13f4003408b84e2) (w 0x130c27040078172 0xe8c1bd40a3952e 0xa844d380a3091a 0x2e1c3ac818308ea)) (q (w 0x27fc2ce40a38f3e 0x1b1c05184fb17f2 0x60c48f80c5170e 0x27e44d38b95000e) (w 0x2e43cf84750542 0x28e5c3888e800f 0x1374293846d0941 0x124426382b709b2)))) (q (q (q (w 0x2e544d389f9091e 0x1e7c05184750542 0x2e544d380070172 0x2632051c4750542) (w 0x1c740d68999046e 0x31418883190d9a 0x28c0c1891f056a 0xa844fc89a7172a)) (q (w 0x1e3cf8475000e 0x19ba051c4fd0171 0x1c2208ac6970baa 0x1040c883ab0e6a) (w 0x421884a1007a 0x261211bc001130a 0x18cc29f42db8f3e 0x131c41588d4863b))) (q (q (w 0x11d42478491081e 0x15b429f43478f3e 0x11b60768a5086f7 0xac011840303b5) (w 0x1d141fa87770da2 0x11b453d8503046e 0x11b2201c34b053a 0x21121bbc2a906ee)) (q (w 0x24bc345883d0b7a 0xb3c25044e18c96 0xac01181d7078a 0x1d2c1bb861f0da2) (w 0x75a27dc50308ea 0x2dbc368802b0046 0x22444d688448a4f 0x1386270896b0f62))))) (q (q (q (q (w 0x8c0ed825704ce 0x19943688bd10056 0x1d2c27d83770cb6 0x1cec29381ad036a) (w 0x8dc3a2871b07ea 0x8e281879f08ea 0x1fac4d682df07dd 0xa7c0a986b30666)) (q (w 0x269c44687cb1082 0x192c20180230f5a 0x103c26784c7068e 0x1e7c23a848f0922) (w 0x22d446a40238036 0x1244263840f0046 0x8e3cf8475091e 0x1e7c13789911731))) (q (q (w 0xfbe014874e868f 0x6cc01fc03f0321 0x6cc01f84a08323 0xfe38286c501de) (w 0xf12201c5c90345 0x6442938739036a 0xd641d5870b0e5e 0x20021acc3ed07e6)) (q (w 0x2eec1f6c34b08da 0x1c521f9c79f0052 0x2e643b8899104c6 0x6b42cb83470bc2) (w 0xb645e682a70366 0x15261a5879f05aa 0xc7c37f814306cd 0x1d2430f86650406)))) (q (q (q (w 0x9b416789a707fe 0x26440eb825904c6 0xd1c5dd801f004e 0x11b414e854901de) (w 0x1e7c23a85030696 0x98e05c80070046 0x191c1a3c52906f5 0x209c41488e3105e)) (q (w 0x83e00d820e86f7 0x26a21ffc01b11d1 0x6c2c3455b8036 0x167600d85d08b0f) (w 0xcea2e8c01b131d 0x6c2e7433b8036 0x19be00d88f88b9f 0x283a192c01b0649))) (q (q (w 0x6c18346db8036 0x1b7600d89f6860f 0x40a080c01b0201 0x6c00741038036) (w 0x1bfe00d8858801f 0xa22382c01b1269 0x6c00a42898036 0x6600d8018802b)) (q (w 0x25fa397c01b15a5 0x6c04847358036 0xa2e00d828a8123 0xc1239cc01b1629) (w 0x6c48d43058036 0x1dee00d8ac88ee3 0x29323eac01b1689 0x6c4db48018036)))))) (q (q (q (q (w 0x21040a98afe8037 0x1fdc3d6888d0f96 0x96c109872082a7 0x81c1538707150a) (w 0xfbc5ca86c30322 0xa423a803f0e76 0x235639f83c490b3 0x238e00283770e96)) (q (w 0x11d41bd815310b2 0x140c1d080c30f3e 0x1c1c399437b8936 0x2e540c88207054e) (w 0xfc1f788598e76 0x27ba1f7c02908ea 0xd3c3a48a1d0e66 0xfbc23683770d36))) (q (q (w 0x11d4412882b103a 0x16c42fc48e98a06 0x1d2438c87330e8a 0x6b434d834f0e96) (w 0xfbc5b7846d06ee 0x11d41bd88e902a6 0x140c28080c30f3e 0x280438f437b8046)) (q (w 0x1bd41cf80b70e56 0x99c34b81150c3e 0xb7c42243ef8bee 0x18dc5b382c30f62) (w 0x15ac1f784e10e4e 0x95c0d682d1059e 0x7c013899103ae 0x2eec19f84150816)))) (q (q (q (w 0xd7432581530e86 0x98c3cf84a101d6 0x140400380230186 0x123426780b90a06) (w 0xb3e23a81cd0cd6 0x1c741cb866514e1 0x2a14133873b0e7e 0xfbe0008991078a)) (q (w 0xfbc01f88590e9d 0x187c1658bcc87df 0xe5c3bb865b0bc2 0x2a1439d873f09c2) (w 0x26441e281d704ae 0x6000801f004e 0x1c1c54282130e31 0x1b0c0c88207054e))) (q (w 0xfc3a7873b172a 0x140c3cf83ef0002 0x126c23a848d099e 0x30c1318153059e) (w 0x2e4003866b0046 0x11d428188e3039a 0xd740e680b9059e 0xc1cd000e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,626428491176583800283510374441),(3,756652571858739241),(5,117658348609669),(7,119860593524869),(8,117658348617879),(10,119860593524871),(12,119860593524883),(13,1040433780048076967),(16,6789163015433339715717),(17,2515266407878389152609444307476500),(22,56629211340841),(23,9076843046387409870919),(27,1153060608130326709),(28,56825417173626871253549136),(38,67076719566913),(39,14610298723676822290476),(41,2435051291319650533380),(53,936845490254913669),(69,10625833528402255355937),(72,77378373727310567179542673),(76,2398355985748044693545),(81,756658069551357993),(82,2535576054278599099717986134999084),(87,56630687612935),(91,155037179535383),(92,756656420283916329),(94,25994340371182922812669956),(95,12081062043),(106,7859209291242790887558),(115,67102393503549038198374535),(122,84122774044758),(124,508950742452011053),(125,954847243776589908),(128,633893309312739995191319216287),(129,1139516821281816738),(130,828761847171096613),(138,122105677245192745599516722),(149,8228238752157246062732),(151,454892702778335252),(154,67102467322050530428240014),(176,9335083949321658835092),(179,20771479616327491572077834781940203566),(180,144296340689158281091032394228289358675972),(181,53332488675408),(182,9445872513900344942780),(183,508960089911697440),(184,1153060609606721597),(187,1098981675520925859),(188,124804368744580),(195,436884902143926289),(198,10773389459995748507652),(199,10773348923201055662084),(209,810742502202318980),(210,67627347927078),(211,1026915284316102788),(212,37480611406061045989883948),(216,2150190451166217735833024469188612),(219,62129319952422),(222,10847144907794660253702),(227,95668787273862),(228,633901773564567414845756317716),(229,119989023840511190087385094),(231,2150175606465360032561454028734468),(232,2292182188181463838263381710028846),(233,9261364524271848161428),(238,810742502202318997),(240,68723436593188),(241,67077122302031),(242,72544293960510362747142292),(243,15089914069593136472110),(245,633901773527669423098173849748),(246,56629546983465),(253,123314123377393965663068182),(254,77378373754336013704224921),(256,62870599741582824055120008),(257,1806001728584532012),(260,3468402264857574277141),(261,73752887558569537844977832),(262,815244452025278614),(263,102266259734690),(280,454899300049461268),(283,1182075624255299484123335678538351556589592583),(286,3355828239),(288,4362469408),(295,113260906021007),(298,6308732987),(301,14610298719827592028177),(305,415985333590077034011120115753),(306,1139543212245418148),(308,782415583853332891993924468759),(324,869296994543485073),(325,1085473625552068770),(331,454917444138770437),(334,56630687834153),(338,454889953395122181),(343,9335097462319832473764),(350,55531914371117),(351,846777897163456660),(356,633901771793477300343650123924),(365,32040223973969267557703684),(371,9187325324955051303060),(375,833250051756556328),(381,4094124070),(385,75869098218849482701185192),(386,633883637721715640168799756436),(387,105015844151461),(388,9224394458436411547802),(398,9261364533069216522436),(399,37480611392548597437677612),(402,106115557081250),(413,103915996954786),(414,9445872477612233072813),(419,9003096605238333579460),(427,463918595878076423),(428,1115166582347694345855221097336505998946672644),(430,12080382004),(431,454917444139106381),(438,68726725238869),(441,56629010014249),(443,441404996123770899),(445,23111377425349034293767303028624692722530859253801),(446,5213094309532466471032427897823368),(447,119861197521100),(460,544758000333941088814342766726),(461,68726725247067),(462,950348591616016516),(463,224307217989731),(468,1459212463857246212),(469,1459221259950268420),(473,1112492474403037348),(475,8560320698775009263749),(476,1026937276964839556),(479,8389255239),(480,68725315878991),(481,1468220762757849094),(482,1468229558850871302),(486,7932847631706153353351),(490,130857387729111),(491,9999654948),(494,6308741158),(495,1567320846489067599),(502,28715198332157973567291396),(504,807165016497073259030002417670),(505,235234904737056147057913700373),(506,15053020595190753755202),(508,923326993851793540),(509,11207950398),(510,932334193106534532),(511,869299742987010207),(512,986377388634980484),(513,76473302878739515617616004),(514,119860593524899),(527,923346238124064922),(538,262474119626695511910847709250),(541,5839118351),(542,4058707082415199346758),(546,131407076188334),(556,60480052314153),(565,686637330242978679440524920907505727805956747522883289106),(566,5838979091),(568,62127776325680),(578,118209647992979),(579,5071211541165059919798140304507026),(610,11419230527675137635129038203120503164925473308716),(611,52232909922324),(613,554661822473859659052858130574),(614,9224371956933029675167),(623,262472305979671137239970709570),(625,2515281262251981731508037960171586),(629,42540427933790804778689814218281549996),(637,37364140798549788293349156370229122265447731109894),(659,123615875099849319499743238),(663,37782953708079925550268453),(673,1062977070777794724),(676,252563344466011000652658024466),(679,3726679202636424126496),(685,9445602261634255175839),(687,121501739794500),(690,1071984270166769830),(692,1031423831812808851),(695,1121527164602982497),(707,636377351706831180215142916232),(713,563017030409134125),(718,633901471333153050184327233708),(719,8560329690577946525758),(720,307043285808320562872864751664),(721,3763487110841554223108),(727,2150098843603384418182525842767876),(729,68726255427661),(731,13429734148748914294828),(732,117571947095157761389420610),(733,13429788191944442740780),(742,1080994217999302828),(743,623995533130310267332200071364),(744,139100905914530),(747,901179),(752,13503521126143398363182),(757,131957436235982),(758,131957436039342),(759,131407076245678),(769,508967237542346769),(787,9039706321523815121043),(799,9445872513900143747292),(823,869298644079460514),(828,68726725247036),(840,1153060608667254972),(842,1098984424098644121),(849,2150098843603642659086558461739012),(851,495452590168391742),(864,1751936540138848260),(865,391858250309730311),(866,1769950938648330244),(867,1787965337157812228),(868,6789122479188201242757),(869,1751958533056086060),(870,1823994134176776196),(871,3318039),(872,1842008532686258180),(873,486444288650321940),(875,51682885648403),(876,3318025),(877,633898145016036472503902929055),(878,77378373745326614956466321),(880,3252501),(881,3318037),(882,3350805),(884,626466576952146184164456439976),(885,833250047998459944),(886,3350807),(887,3186971),(888,3219739),(890,3318043),(891,3350811),(895,5192923325110599020957758645354656),(896,3318049),(898,633901773675207329297907171490),(899,3252517),(901,3350821),(903,3252519),(905,3350823),(906,1769972931565568044),(907,14352044320389790793794),(908,1783483730447679532),(909,14499618272979467206722),(910,1819512527466643500),(911,1842030525603495980),(912,277330607695589446404865884176),(913,3285297),(917,3350845),(918,9335079445722031464596),(919,348491185552484634634799332257669102141602),(920,3252549),(922,633901773896662832675353378978),(924,477902286077402023408285507729),(926,3252551),(927,3318087),(929,307041169819187842248950251586),(930,14942340130748496445506),(931,14610298737421724516418),(932,218259904036963),(933,222108194734179),(934,139104395829441),(935,30830486412040401280090116),(936,508942496182009897),(937,3318097),(938,16912310364),(939,119688268305299409180672066),(941,12950091770787864870978),(942,80273342496875),(943,756685010740740136),(944,68726724976693),(945,954843394345042004),(946,1134987379439861884),(947,963850593599782998),(950,1643868844672458756),(952,869296994543542434),(953,170161456337590463195949652315964871032895),(954,83572682702980),(957,76473561164703735578198178),(958,810728206269186100),(959,454900949786730537),(961,20771378196846996932004104412875571244),(962,2150098844208105591415719610859524),(963,1117012568181407864),(967,16845226078),(970,53882177339442),(975,67),(976,486444289120182308),(983,76473561164703736517214302),(987,436896998047211552),(988,77380144857937673180225672),(992,8892199939422498898056),(998,12953329760),(1002,477901681466873220910678270105),(1004,10133848102),(1006,5132068672588564803107254285541458),(1007,9187550532977523703905),(1008,8523422683936004055175),(1009,9445818464106941382765),(1011,9445872508951535780027),(1013,9335178524913699397813),(1014,8449437547607555735699),(1015,563012082741289047),(1017,990898033041555609),(1018,68726859505751),(1020,508942496181780497),(1021,8449455565305607004329),(1024,981897982156251301),(1028,454896551270432809),(1034,8188182593),(1039,9003002017000365129797),(1046,247613700556306142509884555268),(1057,12885688384),(1061,4612194980714644938793),(1063,16040017982),(1064,137995286626354),(1065,1130530513351917630),(1066,633901773785923822537653264552),(1067,105561505751093),(1069,8412706195644597207193),(1072,1116972980930379896),(1073,1157493281471881280),(1074,563009333827960868),(1080,37480611406061045989908526),(1088,9445872482560639369376),(1095,123315045764144396350693442),(1101,1819512526996881452),(1106,37480611550193828399530060),(1111,549493036112207895),(1113,9150454357554480742416),(1115,76472859994754359898800288),(1118,463924093772251215),(1119,1139548160517644476),(1120,101167217877125),(1121,846777897163497605),(1122,8389378110),(1123,51682885672982),(1124,779213455983067284),(1125,563009333223923780),(1126,6308913214),(1127,8523332619641111781512),(1128,108313439240333),(1129,62129789599789),(1130,1824013929413140486),(1131,8254898198),(1132,51682885394454),(1133,4161183766),(1134,50583374045204),(1135,9445872482560236716185),(1136,101712879157288),(1138,1134995625105686592),(1139,262470492037476332793191841836),(1141,10268639316),(1142,16711352404),(1143,983124),(1144,136349710483552),(1145,10268639328),(1146,983136),(1147,106113677860960),(1149,698235057715145910666859528210),(1150,10268442708),(1151,128103306166372),(1152,105563384610880),(1153,9076843046387410722982),(1154,8389509214),(1155,770107),(1156,60479448473622),(1157,6936804533563641110676),(1158,101716972797992),(1159,47834460618772),(1160,105563384709184),(1161,8389509182),(1162,8188051521),(1163,8389378113),(1164,9113790554088039424148),(1166,98966315139124),(1167,3557064724),(1168,77380144655277889508679840),(1169,9445872508951536042172),(1170,139104663568436),(1171,9002857885867424514195),(1172,9002970478057333629075),(1173,963853889651212320),(1174,633901773785977887723682726069),(1175,9445872513898734166197),(1176,262468981064678267941168398340),(1177,140754468692149),(1179,307041169819187842248950194242),(1180,84122639433780),(1181,62129319952446),(1182,1040432680804884615),(1183,1153060609002676412),(1184,10268639318),(1185,1134990675491397717),(1186,9445854497302006636713),(1187,72846340790327503502999688),(1188,10805780576),(1189,1044936279962443912),(1190,1153060607592603709),(1191,6510305342),(1192,6308741171),(1193,46733808001044),(1194,7121298999747529801881),(1195,8560158544446727987336),(1196,22542538678277),(1197,1044961022799683748),(1198,53332152950806),(1199,4362567712),(1200,4026966036),(1201,8389361724),(1202,8389492796),(1203,4362485798),(1204,68725181653069),(1206,53332153090118),(1207,13540387581146570522690),(1208,2271904730338006202848682145497134),(1209,262474118076930293647676858374),(1210,6308765718),(1211,463924093772111913),(1212,98966314942516),(1213,307042076661112988414421516332),(1214,477438192128532521),(1216,283749318056386565),(1217,4026966052),(1219,563017029469773901),(1220,139102919516319),(1221,76473561146694288360972484),(1222,4161183782),(1224,26391030702085),(1225,53332153114694),(1226,1098981675520925843),(1227,16845094974),(1228,454892702644117542),(1229,633901773084911518939671339176),(1230,51682885673030),(1231,8389492828),(1232,4362510374),(1233,12953329816),(1234,486444289657053225),(1235,7181320242),(1237,97318054715526),(1239,117658348167263),(1240,8892402627796626964589),(1241,563017029805252677),(1242,81919790981188),(1244,12818792558),(1245,8117414171977224282252),(1246,563000534983155732),(1247,563009333223923732),(1248,563009333827764284),(1249,954869234680406100),(1250,68725651431484),(1251,563000536661000252),(1252,9261364506677514371220),(1253,77380587498732848476881044),(1254,4169419059958408093734),(1255,108307600261140),(1256,563017031214735452),(1257,68727060865116),(1258,58337681405931764137058449),(1259,53332488675360),(1260,3557081110),(1261,8117414157133750108307),(1262,123314344733815953424924734),(1263,7748434239112925577363),(1264,130300517253180),(1265,6789122479188067024919),(1266,105563922047040),(1267,76473745654672370307825840),(1268,8117553784115428581524),(1269,8191210140077684605070),(1270,563017031214342189),(1271,130299712094256),(1272,56826302738913760392159300),(1273,55528894308372),(1274,9445602263833815416977),(1276,46732801286149),(1277,62870636662092569238446216),(1278,67077793439838),(1279,123314344747336099095494722),(1281,33551491928950896100589612),(1282,8117414159882596286597),(1283,7121289990348714803263),(1284,7121289988698641997972),(1285,62129319985222),(1286,62129655570480),(1288,62129320009769),(1289,846777897163456665),(1290,9445872513900345041084),(1291,123314603042287727034376258),(1292,9224227824150620029087),(1293,8117414171977224282260),(1294,139104060448961),(1295,9445872513900143747260),(1296,1080990368634101844),(1297,1022420481855627428),(1298,1022418282630906004),(1299,74961075454362627395952760),(1300,60480052568102),(1301,234199826416320516),(1302,76473561092628545058742366),(1303,1080947483116707881),(1304,8855391997672062066729),(1305,9076870068535266418886),(1306,62128715710511),(1307,77380144655275690485457056),(1308,423388948615282714),(1309,125355601207437),(1310,344406301646204036991230573809203959464081),(1311,508967237811044429),(1312,60480052568105),(1313,9224227824150620053663),(1314,119688268305299957325709365),(1315,7584178224),(1316,9445872510600803426485),(1317,436899197338927124),(1319,490942942623146004),(1321,53332421550148),(1322,53332421550112),(1323,1153060605445120093),(1324,1080994217999442092),(1325,75319768064036),(1326,1026918033095172228),(1327,401455),(1329,27490542338055),(1330,121501739794452),(1331,62129655570512),(1332,563012082607071317),(1333,16912310332),(1334,14314961665113761153068),(1335,8389484636),(1336,67076786634811),(1337,68725651243067),(1338,8187682863),(1339,262473817100029646078455365636),(1342,307042983687519092713074475052),(1343,486444287844851717),(1344,7181475876),(1347,27491079413798),(1349,68725651152941),(1350,68725651284027),(1351,56631425687559),(1352,59380540940324),(1355,55531578957860),(1356,876638),(1357,54710129053215347442876561),(1358,6308741179),(1359,6308765755),(1361,134702322122836),(1362,563003285574426644),(1363,9445872513900345000045),(1364,56631627259945),(1365,508966138433806377),(1367,12818792542),(1369,67076719501374),(1370,7382483003),(1371,8892371093253319286929),(1373,2271899778577775274351287710793772),(1374,15053047628335000698926),(1376,14905446628855839596585),(1377,995413179688255574),(1378,981902380337037398),(1381,56631627382820),(1382,77378373754336014173986961),(1384,16040018014),(1386,1117025213370474616),(1388,454892702778163205),(1389,14942340134597927993410),(1390,1139547611097309365),(1391,609136625549340423124380074134),(1392,1098984424299995299),(1393,74357498236005667501834374),(1394,56628070391844),(1395,131957436063918),(1396,8117490733720645304465),(1397,1468220762757849127),(1398,33853944789819434383802372),(1399,56629009989679),(1400,56629211316271),(1401,56631426162767),(1402,563017030878896181),(1403,76473560971029160861778068),(1405,68727060881502),(1406,563012083211083824),(1408,508966138030718993),(1409,508960090381090833),(1410,6678527591384127406120),(1411,604184865318294815096062640276),(1414,9003002020299101733012),(1415,7859159753297432559764),(1416,9445854496202495418552),(1417,9003074085041173471396),(1419,16711680064),(1420,4362485782),(1421,68726054076466),(1422,9076870068535266394319),(1423,8449455562006065258644),(1424,6510272579),(1425,1071984270166999255),(1428,70126147096801536703266948),(1429,1153060608667254977),(1430,8449478083853298245780),(1431,9335174032860353331369),(1432,4362567728),(1436,67076786634805),(1437,62129319952449),(1438,76473561187228334476247204),(1439,68010268563462968761761927),(1441,68725987008577),(1443,68727060881470),(1445,8302025731202339782804),(1446,77380144848956864553558185),(1447,9003056070092773687460),(1448,1071984270166909094),(1449,4362510358),(1450,508967236401635369),(1451,8892253978219376681096),(1452,9445854497302006735029),(1453,9445818463007429746864),(1454,77380144848956864486310063),(1456,70126220762165797121491079),(1461,9335178535360133562461),(1462,7268845915344198615188),(1463,5838782483),(1464,51682885287958),(1465,981901280825409620),(1466,954847243642388564),(1467,131957436039345),(1468,563017029335531597),(1471,170161456337575601869779096912309474443270),(1472,32039854985043497655459884),(1473,604186074354943536044875022504),(1474,1139543212715376833),(1475,15089819494550180372486),(1476,563003285440069692),(1477,119860593524888),(1478,6789122479188201341073),(1479,418881499220639797),(1480,252559716987521837668862312452),(1481,563000534513369133),(1482,47834259144711),(1483,1468229559052197894),(1484,2435204416456364179460),(1485,53332153114646),(1486,6678482550991082406036),(1488,1117010363385913439),(1489,563012082607030308),(1490,3006791),(1491,7121298999747529801873),(1492,633901771793477300343650123929),(1493,8264857501485405077600),(1494,9335097462319832539309),(1495,563003286044188752),(1496,1031430430090764457),(1497,131400028921943),(1498,1031445275242807444),(1499,9076843046387410346119),(1500,73753035317191154398240964),(1501,3210030734989714432004),(1502,9335178535360133865660),(1503,62127776063527),(1504,6789163015433339715732),(1505,2515298598550835422096582739853378),(1506,563017029805154349),(1507,1252047979570151442),(1508,18777495625973433720823837405930176548),(1509,7382720599),(1510,7382482966),(1512,262472003526792244406432153644),(1513,1022438075987951764),(1514,53332622811168),(1515,262463237744553761983627837444),(1516,2150158273491163044391430826115076),(1518,2028404386586195586886435954900998),(1519,60478978646078),(1520,60479649800254),(1522,262470492037476332790507159556),(1523,139103053660312),(1524,604171565474004522549808013446),(1525,60480052051990),(1526,6825835794757451161620),(1527,761191909708341382),(1528,1067474069577007252),(1529,309517049787042102961597030453),(1530,67077793480783),(1533,13503521126143398363185),(1534,1022421581635739802),(1538,68725987008574),(1546,262474119257666047147430658054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676025,get4 s2676025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa41bd8bbb0941 0x8c3cf84750002 0x2e43358263000e 0x25645cc4001839a) (w 0x40da8b6f015e 0x1e7c00380b90046 0x322000c1cd0cd6 0x201fcb6f12b2)) (q (w 0x60e680b909fa 0x28a0a9c79f1731 0x10c460a40a3839a 0x8dc1ac84a08323) (w 0x1c05c847501de 0x223a103c1cd0f3e 0x8845c042cf8da2 0x11b42808963133e))) (q (q (w 0x128421882071732 0x1c05c84751776 0xa424581cd0f3e 0x81e24580010eaa) (w 0x1d1c368874906ed 0x1404281823707ea 0x1c23a8207116a 0x40e680b90f3e)) (q (w 0x12ec44a42078052 0x10444cf83598f6a 0x122c0518001040e 0x1a7c1338bfa840f) (w 0xa9c165899117a2 0x1ddc1bb861f1732 0x1d143a481b3035a 0x13743ab86e5007e)))) (q (q (q (w 0x1c23a888f0cba 0x73405c84c30f3e 0x123426188a4807f 0x99e0e680b908ea) (w 0x8ac04482890fa9 0x4b415f811b0062 0x193c1988ae10fe6 0x99c203883305be)) (q (w 0x228442487d311ca 0x734003803f0f6a 0x133c05180c30002 0x140c23a8207091a) (w 0x29c2103c1cd0172 0x193c34a42678cc2 0x2264420829f0597 0xdde3d6882b134e))) (q (q (w 0x7340038475040e 0x1ae419886da840f 0x2bc4ac82ce86f7 0x1e7c05c81b516de) (w 0x11d41bb8207039a 0x28c1ac81cd000e 0x6d427d40af8002 0x1d14103c5270e7a)) (q (w 0x140c32e888f0eae 0x124426384dd046e 0x11d44208849091e 0x7343cf80070172) (w 0xe121acc0af0002 0x8dc103437784ae 0x11d444787570e8a 0x140c280879f000e))))) (q (q (q (q (w 0x137432e81cd0172 0xa7c165882a840f 0x81c3d689a71132 0x1c23a88dd0922) (w 0x8c0e68359015e 0x1c05c80af09fa 0x165c01f4023839a 0xfcc14e869f091a)) (q (w 0x11d4281865d0696 0x8c0e680070172 0x123c1038490807f 0x2cfa057c03f08ea) (w 0x83c3ae80951372 0x464163819f0342 0x3640ae81270236 0x1f2c14f864f0616))) (q (q (w 0x269c44c888d14d6 0x166c2cb87ad1056 0x2a9426780af0fee 0x1c23a803f091e) (w 0x73400080b909ea 0x427e82628003 0x60e680b90046 0x8e0ec803d0941)) (q (w 0xfe43281050cf5 0x14b406480b30c3d 0x1974447899f0dca 0x2e423a848d074e) (w 0x40e6879f000e 0x216c41d40af91ba 0x244a059c7a7104a 0x29b2082c23f0476)))) (q (q (q (w 0x5ec540415d8d96 0x81e06c8331057e 0x2b0421881af0045 0x1b7c37187170d96) (w 0x8e3cf80c91732 0x6420d7c5011829 0x3b45b784a1036a 0x16cc3cf8475000a)) (q (w 0x73405c84c30002 0x11d436182ce8323 0x6440e680b90f3e 0x8de00083a7015e) (w 0x73405c879f059d 0x41d380af0322 0xb64218877284c7 0x2e540d984a10c2e))) (q (q (w 0x8dc298826301de 0x42d9879f08ea 0x11aa11bc1cd0172 0x16cc3cf84751702) (w 0x51404f42638002 0x1c743908701013f 0x1be404f8274828b 0x2dc37986ef0e46)) (q (w 0x1284168814505fe 0x98c218842d0872 0x941528959035a 0x186c2928b99003e) (w 0x19b42da85a70ce2 0x1c29d85390d86 0x2e426184d90f3e 0x12440578191039a)))))) (q (q (q (q (q (w 0x960008475046e 0x32425085b90dbd 0x124401280271776 0x2bc2618191046e) (w 0x1e7c00380b908ea 0x9600085b3039a 0x20ac42082df040d 0x73400380250f5a)) (q (w 0x23ec38a40258002 0xd9c0a186fb0de2 0x98c21884a105a2 0xa944ac825904da) (w 0x1b0c30d85251732 0x943cf80070a72 0x73405c84c309b2 0x11d411b84910322))) (q (q (w 0x42d385b50cda 0x8a04fc0af0ce2 0x27c013852f054e 0x942d980070b6a) (w 0x6440e680b90986 0x11d411b8491015e 0xc5c011409f8002 0x27c4e08a7f061e)) (q (w 0x130c0c882370922 0x1c05c8475015e 0x9400085b3039a 0x9625d888c8047) (w 0x8c3d68a6f09b2 0x6d421881ae8047 0x140768b6f0942 0x2f4204fc79f08ea)))) (q (q (q (w 0xa9c16c817f06a2 0x3bc5ca81b30d86 0x140428187470d8e 0x12341d383a3013e) (w 0x7343cf80b908ea 0x216c3da409f8002 0x27c26780230a56 0x2ca057c1cd0002)) (q (w 0x27c267852b000e 0x2ce0e680a30002 0x199c20c845d1715 0x1fac16f85210d22) (w 0xccc05986e90d66 0x429584f5015e 0x2e43e6809f099e 0x1c1ae81cd0146))) (q (q (w 0x28c42181cd0146 0x10945f885cc813f 0x643b240af8d26 0x2be057812c8167) (w 0xe9c1d18bd907d9 0x140c28080010f3e 0x27c1a5846d0172 0x9c54b4145839a)) (q (w 0x12442a487431776 0xa742368145091a 0x28c28085030696 0x1c05c8475013e) (w 0x8c00081cd0f3e 0x1eb427e80248003 0x60e680b90002 0x169c01f40078f32))))) (q (q (q (q (w 0x961508b948047 0x28dc080403f970e 0xe1204fc6b90522 0x7e2051c3ff0ee2) (w 0x2e617487d5032a 0x1c145d8866909d5 0x248413b833d0ee2 0x5163258333116e)) (q (w 0xfa0c8c6211231 0x185c15a403f88ea 0x81e2c48b06835f 0x2ca11bc573169d) (w 0xd92059c00f002a 0x98e15a8bdd0426 0x1c7213ac5510379 0x19da152c30d0626))) (q (q (w 0x172434642cf835e 0xe5e0a38bc086b3 0x14ea1f6cb9d101d 0x66411b43ef8b4e) (w 0xa1c10742378c9e 0x163c0f983f384f6 0x11760ad89e48873 0x49c03f811b041d)) (q (w 0x282235c5d1025a 0x187a10dc21b0426 0x18a450c427584ea 0x146c09e8bc0898f) (w 0x231c07588dd0186 0x13ae22b814089c3 0x1d1a106c45d0419 0x1f843638829117a)))) (q (q (q (w 0x13ee23a852b074e 0x14860df809500ad 0x2b409682790ba1 0x231a293c4670102) (w 0x664103452f81d6 0x3440708774840f 0x132632f84c88a63 0xad22a4c06907d1)) (q (w 0x1c722b5c3130312 0x50a2d8cbdd061a 0x286c10741438142 0x136410445b98ba2) (w 0x206c3258af68413 0x19c3af82ad0412 0x1eec0a8810f00de 0x1c27e88c701d6))) (q (q (w 0x8260618001100a 0x8242fbc4bb101d 0x2c12104c001000e 0x43c34a806f00ce) (w 0x3ac32580d902b6 0x13f455288c71036 0x8242fb8001000e 0x8260008805000e)) (q (w 0x11b430dc23b0379 0x1bac104465f96de 0x8260008007100e 0x125c2448511097d) (w 0x122c1f744bf8cae 0xafc3d4817b13a2 0x1ec419880c3165a 0x1e5c3c987cd013e))))))) (q (q (q (q (q (q (w 0x824336c65d0f4e 0x4da33dc79d097e 0x28a025c1390096 0xafc0c980a38236) (w 0x12a361c3311696 0x1eaa025c0a307fe 0xa0c5c08b47127a 0x3443ba804b0422)) (q (w 0xcc43d888c30d86 0x1e9c3cb8793013e 0x13d425f82090f9a 0x19744c385030a02) (w 0x123c26784910722 0x12e3ce84750cf6 0x1e6a108c0a3024d 0x4486404b8096))) (q (q (w 0x12e025867b8f36 0xe14211828f0111 0x28c1ff82110246 0x51635981448147) (w 0x1f343d387970f6a 0x82425f804b0423 0x9d2025c79b0f3a 0xb5416b869906a2)) (q (w 0x12e33d804a84eb 0x12fc10882dd0cd9 0x3052336c20905ba 0x10cc166861f0a9a) (w 0x127434e83910086 0x231c26e84d50922 0x11d432e88c511ba 0xb743368211059b)))) (q (q (q (w 0x1e7402584bf0412 0x2eac3e3404b8f36 0xafc0cb84bb07da 0x13f419888f70002) (w 0x16243b881f88423 0x8421f6c1991762 0x12c375820901b2 0x3dc08742118002)) (q (w 0x13f448844bf80ca 0x12a108c04b0422 0x84610884fd12f2 0x7f41c7828307fd) (w 0xc9c3b8810083fb 0x40635981fd066e 0x82446380eb0419 0x2072106c2110096))) (q (q (w 0x14bc5e044dd82b6 0x40608087bc8a5f 0x137400086eb0a5d 0x834104804b0422) (w 0x17f42d2877a8a5f 0x2e422682570506 0x191c2c4882f07d2 0x7f429088270d62)) (q (w 0xeec07687bd09f6 0x25b401d80650742 0xce4066877d0922 0x135c26880eb01ae) (w 0x209427088c7099e 0x1e7c00086eb08ea 0x12c26e881d0fb6 0x30c16688330412))))) (q (q (q (q (w 0x40410682110a5e 0x14bc06182cd1066 0x8343ed881d09ba 0x82402586eb0422) (w 0x8fc0de404b8002 0x123413585a08173 0x1de444783a50bc2 0x1c4c38d86c50e2a)) (q (w 0xa9c02281bd0e1a 0xb5416c8553047e 0x40623a84a1179a 0x13f440784bb000d) (w 0x235438842098002 0x10cc2a9823f037a 0x41a586a507ba 0x231c23a849d0086))) (q (q (w 0x8460258209041b 0x632135c4fd0f4d 0x149429c8535004e 0x4020c6c7a90f56) (w 0x140c28084fd0002 0x4061a5846d0f3e 0x152c3388bfb1661 0x1ea40c6853b07de)) (q (w 0x19d410b8b30831b 0x1312166c65d062e 0xb1a1d2cb470bbe 0x2f4414f82330676) (w 0xe943a582670c3e 0x634295864f0332 0x11d40148027091a 0x1e5c27e82110002)))) (q (q (q (w 0x223c368870b1226 0x404077834b08da 0x19744c387450eee 0xb343cf85030a02) (w 0x14a43d5418d8096 0x193c0cc85890a8a 0xe841d387a9074a 0xb340c688dd0922)) (q (w 0x261c489888f0da2 0x13f410884750cba 0xd2c236879f0a06 0x636025810101de) (w 0x14a43d88a670f55 0x6642c4854504ca 0xe8c20484110f52 0xe8401486d107ea))) (q (q (w 0x148409a42cd8c96 0x1dd404b83c900d2 0x49c08e81191716 0x53419f8407003a) (w 0x123426787431776 0x8441ad8475059a 0x140c28084fd09ea 0xd2c236879f04d6)) (q (w 0x1ed43c980ef01d6 0x9ae0258101031a 0x14a43d88a0b0f55 0x16242a282650a46) (w 0x1b441d387a90332 0x12441d0840f07ea 0x1ed4325826b11ba 0x40424d80ef031a)))))) (q (q (q (q (q (w 0x11d41a5879f08da 0x140c28082110096 0x156434b88ae831b 0x148c29487ab0aaa) (w 0x162432781990a8a 0x3bc36883a70f52 0xd2c080846d0936 0xe841c8840f07ea)) (q (w 0x63406188dd0922 0x1404108804b08ea 0x25245ce418d8a06 0x40410884fd01d6) (w 0x63406c818d0096 0x636292835e8203 0x40602581010419 0x40410684fd06b9))) (q (q (w 0x2524087404b8096 0x2fec1b241018186 0x140449b42118d3e 0x9ae27e83910a06) (w 0x1d5a166c5db0bf1 0x123406280c70d8e 0x14245c5435d8922 0x117c2f7435f8a0e)) (q (w 0x187c2a883c48723 0xb5438886990e7e 0x140c24d827505ae 0x8f40a1836884eb) (w 0x16c20a1c34b14be 0x63411ec2630626 0x1c3402f8143037a 0x102c20b86fd0daa)))) (q (q (q (w 0x1b1c36086c50d9a 0x12441ae80c70e86 0xa841a589a10f3e 0x9ac5f98b8e831b) (w 0x140c280879f031a 0x9413a84a101da 0x11d402580010542 0x19745f98b7e831b)) (q (w 0x2f92135c79f0542 0x124415c840f0056 0x263405c86a4874b 0x1c641a889dc8173) (w 0xac10c86d10d8e 0x2e3c15c840b84aa 0x1cb220bc48b081e 0xe940b0c0c302c2))) (q (q (w 0x3b43ce826b0f6a 0x140c13a84a1031a 0xa8400084f50a02 0x12c3cf8475004a) (w 0x10cc1ae426b8a22 0x101c1af435d920a 0xf7c3da874302c2 0x1d043ac83f106ba)) (q (w 0x941508491007e 0x2674288879f08ea 0x1e7407684170f26 0x9ac4ce820d118e) (w 0x11d401282a10976 0xe92135c04b0f3e 0x20ec03c82e90202 0x6343d380eb01da))))) (q (q (q (q (w 0x140428182750942 0x94150800109fa 0x9ac025879f08ea 0xadc207840a8203) (w 0x1e7c15084910572 0x25241748bc0831b 0x854050435d9076 0x86c15a40a1843e)) (q (w 0x147438c81410142 0x10ac21d8351069e 0xa8426b89ff13ba 0x28637e899d0f3e) (w 0x17c050835d0f4d 0xfc36386c10daa 0x3b40c680c3018e 0x267410688c701d6))) (q (q (w 0x94000826b0202 0x406025879f08ea 0xa841a581430479 0x12ec1ae41438f3e) (w 0x1e740b087b48437 0x3ac0a1821b0f4e 0xe8c20984090942 0x223c1fa827500be)) (q (w 0x13d427e85010a06 0x30c24682a10002 0x1b1c37e86cd007e 0x9406386c10daa) (w 0x40424780c50f3e 0x29120a1c04b08ea 0x87e4628963069e 0x141c09584251715)))) (q (q (q (w 0x13b450e83390a12 0x1e4c3ce87b502c2 0x4ae061821b0f4e 0xeac1fa85250f29) (w 0x14642158409172e 0x3ac10f812b02c3 0x50c4ce820d118e 0xfc36387370e82)) (q (w 0x123424780c5018e 0x11d401282a10202 0x824080c04b0f3e 0x17c05085f68257) (w 0xfc36386c10daa 0x11d4012818d018e 0x83446380ed133a 0x4025879f0256))) (q (q (w 0x203a02fc101000e 0x1cdc3a084bb02c2 0x123424780c7007e 0x1c095899d00be) (w 0x9415080010202 0x1e025879f08ea 0x291a012c28b0715 0x29ac456830b06ee)) (q (w 0xb740ab8145013e 0xd0c1a5888d1082 0x1a7434f87cb09fa 0x204c2cb859b0fee) (w 0x1c4158001000e 0x166423a8b388003 0x6003859b0002 0x572003c3a107d1)))))))) (q (q (q (q (q (q (q (w 0x12e121803f8442 0xaba02fc57b1621 0x3dc430409f832a 0x107c1dc40a181e6) (w 0x425d87b28203 0x230c48580a28257 0x4ac44940a38662 0x50e00080eb1736)) (q (w 0xe5a0a2c5e50ac5 0x43e887b301b2 0x9ec0fc41438286 0x189c16141618b1e) (w 0x63615680d10232 0x82613d81bf03ed 0x1f42106c0c3091d 0xcfc509421b8002))) (q (q (w 0x8f6123813a843f 0x2d82135c2af041d 0x288c13542758afa 0x7e4122833f0ff6) (w 0x1e42c4826b83ea 0xcec15f42af8332 0x12f40a1433b81b2 0x6644a5826a86bb)) (q (w 0xd7e53a82cc84d7 0x1ec21bbc4b90285 0x2d0c3ce86b513a2 0x197432287ab00be) (w 0xf944ab439789b2 0x1ad4148859d0c1e 0x17543d889170f3a 0x13f43fa85d3072e)))) (q (q (q (w 0x1ed43d481430b22 0xe5e1bb835d0f4e 0x83a13ac06904e9 0xee446743a58466) (w 0x92c5bb8ae707ee 0x70c49e83cf0aca 0x14c449343ab80d2 0xcfc46183ab0eea)) (q (w 0x19142448653165e 0x24ec3d843ab8b22 0xf2422f854887bf 0x6441dc8b8b0a62) (w 0x1aa45978add1266 0xf7c19f88c30b22 0x1eac27e84890696 0x4f428d41918756))) (q (q (w 0x24841e4c4cf0757 0x2d64315892d0d1e 0x6443ce83330d5a 0xe5c2c8864509fa) (w 0xddc0a1835d0f4e 0xaac0c9820e8323 0x12421bbc2c3057e 0x13642474397874e)) (q (w 0x28941f1858687bf 0x25143228199040e 0x16b40b342078b22 0x1ed45a187a682cf) (w 0x18c410343f18972 0x81e0cc8645058a 0x1a403880d10ee9 0x81c3cb879d07da))))) (q (q (q (q (w 0x6440a1835d07e2 0x1dd429887ec840f 0x81c135806900e2 0xd740a185910322) (w 0x50c000891c8287 0x20720a1c1430f36 0x8fc34f41918672 0x9ae23a848c840f)) (q (w 0x50c17782e50f65 0xbbc3cd81cd0002 0x50e0e680010286 0xb961de85030939) (w 0xffa177c1990765 0xd7634683890b92 0xb321d9c51111e5 0x174c2b2426184c2))) (q (q (w 0x4ae25c812a87db 0x25821f8c11910c1 0xd6c35e43f7862a 0xc544b144098256) (w 0x1ed425e84088817 0x104e00088f28813 0x2d0c095c12b0f4e 0x17ea204c409082f)) (q (w 0x43d9441f84ae 0x124224dc4130877 0x1adc3ce44a18056 0x104c3d384090876) (w 0x10ee0758b9a8827 0x8345e044c58826 0x22ec26c815b08ea 0x104c0e688e10f66)))) (q (q (q (w 0x13140008409108e 0x13162048b17041b 0x275a26ec4bd0f61 0x146426c84570282) (w 0x2e6c07786c50df6 0x13f455280c5018e 0x10240a184d909ba 0x83426286b50826)) (q (w 0x12f410644098f3e 0x1ed2106c4090f6a 0x13642054409897a 0x445d88470936) (w 0x156c3e8440b8286 0xd6c0e688e10ffe 0x126e00082910827 0x2eba262c8f10f65))) (q (q (w 0x104c147879108ae 0x126c45c84c509fa 0x102c00088bb041a 0x1641dd83e88817) (w 0x126e25e87a68827 0x105e20b8b170815 0x105c270c4090815 0x18945d987de882f)) (q (w 0x164425e87ab00be 0xf943dc44fb85d6 0xa445d9860f0b3a 0xbac09585910a56) (w 0x141e205820d082e 0x12f428387ef0f61 0x105c106812b09f6 0x5d40f844fb8816)))))) (q (q (q (q (q (w 0x12f43d4417582e6 0x14be2ad87928a0f 0xbac2c68175097a 0x102c20b820d0522) (w 0x12f457d87aa82eb 0x141c321805f09ba 0x105c175820d09fa 0x4ac0ba84fb0816)) (q (w 0x6ec5eb417589c2 0xfb61dd83ec841b 0x402205c0010765 0xfcc02a83e90236) (w 0x7e40fa85d10c0a 0xae202ac58f02c2 0x334430805502f6 0x51c5e080210186))) (q (q (w 0xa845cd80eb0fa2 0x50c244835b0d7e 0x14ac03c87ff02ea 0x156000840b1126) (w 0x28a2080c4fd1275 0x17545cd810105a2 0x33443087e11152 0x40a182b10042)) (q (w 0x56c5e0843b0a56 0x211c35888b90876 0x4205889300aa 0x10ec449402182ea) (w 0x20b202ac0010766 0x30c0b0c2b90942 0x1f440a3840b9782 0xa845cd80ef01da)))) (q (q (q (w 0xecc449885f08ea 0x40a1802100aa 0x15609f87f88043 0x134408b86ef0e05) (w 0x2ec189830d031e 0xae4247800301da 0x11d41508161056e 0x401087b28177)) (q (w 0x45e04980aa8043 0x1b14386834b0171 0x105e27e812a8767 0x27fc172c2e50171) (w 0xd2c0e6847504d6 0x3bc362870d170e 0x50c06280c71736 0x11d417283f484d7))) (q (q (w 0x253c172c143039a 0x2e2135c26b0746 0x26844c986a50aa6 0x1c340e688c701de) (w 0x31c46380ef0d8a 0x50c1a580c510be 0x401081cd11c2 0xb9205cc4170256)) (q (w 0x1c3436883a30696 0x3bc48783a70d8a 0x2e6c076800110be 0x2ec172c4751496) (w 0x4ac42f8b9b01de 0x73401088e10286 0x8605c84170002 0x211c35984fd1125))))) (q (q (q (q (w 0xce40fe87d08173 0x23843ff80bb82b6 0x105c463443b908e 0x2e1c1a5826a8943) (w 0x31406386cd0e22 0x7341d9426b8286 0x138627985268767 0x442f80ef04d5)) (q (w 0x27fc2ec8bde89f7 0x149e24786d10696 0x2ea172c4fb05c9 0x1284172884711c2) (w 0x5d40e684170256 0x43d980210ffe 0xb9613b87048177 0xa8442f84750815))) (q (q (w 0x196c48a440b828e 0x98a27dc63f0943 0x2ec42f81cd0616 0x2e6c07680ef0542) (w 0x41a581430256 0x83c23082008a63 0x19a433385c90f0e 0x1384298868f0d22)) (q (w 0x51c32387ff0186 0x1543c880730fa2 0x2ec44f84fb1172 0x4ac20b81750042) (w 0x58400087b30696 0xa8423a80bb10be 0x2e6c07680ef0002 0x2d72270c12b0286)))) (q (q (q (w 0xcb619685d107e6 0xcb43f383f316b5 0x22a2196c5830b7a 0x111c22185651276) (w 0x804055813503be 0x51c1ad858908c2 0x3ac07780ed0816 0x24c3d980731736)) (q (w 0xcb445c80550f22 0x1ffc01080bb113e 0x139c3c3834b082e 0x1f440ba84e109e6) (w 0x10ec000812b0286 0x40ba81cd0f66 0xc7434540218042 0x2ee32385c7075e))) (q (q (w 0xbe40efc2190351 0x5d4355849a8403 0xfce27e831d8042 0x12f4010440b918e) (w 0x3bc06383b28877 0xfcc20580ed0f3e 0xd2c1f9893b0286 0x84354843b0f62)) (q (w 0xe5c29343f382ea 0x10ec3d883f308ea 0x3b40ba80210d52 0xc743cf840b01de) (w 0x110e3cf8160863b 0xa8423a83f3063a 0x102c07680ef0286 0x5d401086ad162e))))))) (q (q (q (q (q (q (w 0xfce27e88f4863b 0x141c1968be709f5 0x1ec45cd80ef04d6 0x840ba843b0f2e) (w 0x4ac20b879f063a 0x2e6c07783b282eb 0x105c062879f018e 0xd2c49d81430256)) (q (w 0x1eaa0bac41702ea 0x13f44ee426b897a 0x243c1d1896d0da2 0xa8423a8443072e) (w 0x2e6c07680ef0696 0x5d40a1879f0256 0x2fc08c84868287 0x52c1ff8388817f))) (q (q (w 0x5d63cb83390f26 0x2fba04fc62d013e 0x111406083e900d2 0x44129811f0242) (w 0x156c1c3838f0c1e 0x463cb829108be 0x442e682830a5d 0x2f9c279848d0742)) (q (w 0xce4347868d099e 0x18ac3178631013e 0x1e5c3ce85910cb2 0x17c23a8497097a) (w 0xc7432b81cd11c2 0x12f43cc40118c82 0x27e0c086a280bf 0x47e07680ef02c1)))) (q (q (q (w 0x4864f982a108ea 0x1964315835902e9 0x190432b87a911fe 0x1640ec41758672) (w 0x237c0ad810f04ae 0x4840618aa902ea 0x17c0da849f01d6 0x4863cf847509fa)) (q (w 0x23d20bac0ef06ad 0x48600886570242 0xe2418ec2470e09 0xd5e32b88f4865b) (w 0x2c421acc25703b5 0x48425e87ab0af2 0x60441641218c82 0x3b40778bed0572))) (q (q (w 0x2384150879f08ea 0x13f446386570242 0x7aa1cbc65711ea 0x1d3c2148be70e5e) (w 0x1eac3cb879f0776 0x3bc19c852b093a 0x4da1d9c7930296 0x172422380bf07fe)) (q (w 0x1a3c3468be709ce 0x21440a583390f2e 0x1ea41cf856f0a52 0x3bc3c98b870766) (w 0x11d424b848901d6 0x23d427e82a10f3e 0x1eac32986410af2 0x31406380c30cae))))) (q (q (q (q (w 0xf1c2b340bf8562 0xe5c05f88c68767 0xbb432b88f509fa 0x9a415a40bf8242) (w 0xa841b9834f013e 0x19ac27e849f04d3 0x1e7c06386c10e4a 0x23d4062847502ea)) (q (w 0xa8422142ed8cae 0xfcc24f439793e6 0x195c176839701da 0x238405f847502ea) (w 0x4d205fc6570242 0x4862f484470892 0x266a05fc0bf162d 0x161427e86ff0792))) (q (q (w 0x190432b865911ea 0xbb619982e10f2e 0xd743c0813d1605 0x23d43d887930122) (w 0x21544978a1f099e 0xb8419982ed0c56 0x190432b87970f36 0x4605f8011097a)) (q (w 0x22dc1c4833d07fd 0xbb62678704817f 0x2c5a008c011162d 0xaea008c0110d5a) (w 0x464464435d8616 0xaec4a686d28793 0x4425e87ac87e7 0x102e2f185648023)))) (q (q (q (w 0xa2c20bc5e30c1d 0x199c334878715aa 0x46c184443b8ffe 0xf1c2f1828b0ac2) (w 0x139c1ff87870716 0x10ec346868f0b8a 0xce40ad874d0fa2 0x43d980010ffe)) (q (w 0x2b542f186068613 0x10ee27386870f0e 0x110e1c58a190515 0x10ec5c285c507fe) (w 0xce40ad874d0fa2 0xc2431486230ffe 0x442ba80010f66 0x1e7c3a7899c8613))) (q (q (w 0x31c56c443b89fa 0x3bc076843a888b 0x1e1c2148b9b0877 0xa8427384f3088a) (w 0x43d982df1062 0x4340f544878022 0x14ac19c815b090e 0x23d400880010f66)) (q (w 0x4400088a90612 0xc2621d88c6821b 0x13cc22287870852 0x10ee00882a109ce) (w 0xae4184c0c70611 0x83a222c1830542 0x2141fc89eb012a 0x4743c3850f010e)))))) (q (q (q (q (q (w 0x49c096811b0232 0x30c15c40858ffe 0x3ac2228429010a 0x1ecc24b843b118e) (w 0x60c15088930fa2 0x4400080211032 0xe0c1bc80b9010f 0x20c408686b306e2)) (q (w 0x4400087b305be 0x10a4184848e812b 0x133c27384f30f0e 0x4400084fd08ea) (w 0xe2c12283b2821b 0x19a41ff820f0f0e 0x1a4434785c90cce 0x1ffc19c810d0176))) (q (q (w 0x15c429486471062 0x25444f87d102a2 0x43d988a905be 0x1a1409640bb8022) (w 0xece2a2853f0062 0x191c0508107076a 0xc242148084820f 0x14443d984970186)) (q (w 0x584042c0010fa2 0x3bc076810d0613 0x1e7c23a8107093e 0x2e429482a10f66) (w 0x22a444f85710fa2 0xe0c1bc80110002 0xb7c41880bb06e2 0x25400880010f66)))) (q (q (q (w 0x142408589ea8177 0x83c3c3838b0492 0x1724333866907fe 0x13b450e868f0b8e) (w 0x1acc32387ff0672 0x224c3e8810b82ca 0x1ecc04a889f0176 0x10ea04ac0110002)) (q (w 0x188419c868f09fa 0xb7c41880950c56 0x2ee00880010f66 0x2ec44983391429) (w 0x404a862b0c42 0x43434740bb8022 0x25431586210672 0x43d982df1062))) (q (q (w 0x42c44944878022 0x1f4405d889f090e 0x2ee00880010f66 0x582085c0ef093d) (w 0x43404288c701da 0x22a43d98571020e 0x42c3cf889f0fa2 0x4400082a10172)) (q (w 0x2e4449808708ea 0x2ec359837106f2 0x25431687d102a2 0x43d982df1062) (w 0x10ec34840858022 0x13f43e883ff044e 0x56c1c488df0ffe 0x400883390f66))))) (q (q (q (q (w 0x5443e84095810a 0x25441886ff0177 0x43ff87b30042 0x4ac29580850022) (w 0xce419688de812b 0x1ffc3d9810d08ba 0x25444f8647010a 0x2ea204ac0110002)) (q (w 0x254418810782b6 0x4404287ff0f66 0x1ffc08340958002 0x404a88f4820f) (w 0x21c1a18bde812b 0x22e422285d90672 0x2e435988930d62 0x8440c87d102a2))) (q (q (w 0x4400087b3012a 0x3ac0768308810f 0x11d4150810b118e 0x1e7c3d987d102a2) (w 0x265c34942278002 0x89c1a183ff0b92 0x227c08686470672 0x2e43ff87d1010e)) (q (w 0x4404a86b31126 0x1bc36440878002 0x1d3c1f589dc821b 0xeca113c0c7170e) (w 0x35e32383b501ae 0x1462184c4cf10b5 0x4459832d88ae 0xece033810e86f3)))) (q (q (q (w 0x23041f5c8610142 0x1ffc3ea80d9132a 0x58c00083330fa2 0xc241bc832d0f22) (w 0x224c010852b0416 0x15920b1c3330002 0x7142b34309848a 0xaac430820f079e)) (q (w 0x56c4ca80d70c62 0x14a42b88bad0596 0x20c41998163113e 0x1ffc3d98087124a) (w 0x22e405c80851152 0x4404a86b30d62 0x100c2a240858002 0x1e42043c6470a7e))) (q (q (w 0x19c4304095971a 0x43c0d082ad01af 0x15120b1c2bf0586 0x159a196c3b50342) (w 0x2d6c400405180a2 0x14fc333828b075e 0x191c59e43798a82 0x1f9c31983788807)) (q (w 0xde62de8647143e 0x4404280011161 0xd0c05d8388810b 0x1c9413440bb86e6) (w 0x3b41cb80c70d82 0x23d427e8269893e 0x8440c879f0cd6 0xb7c41881751162))))))))) (q (q (q (q (q (q (q (q (w 0x1eca0bac4750f66 0x22c401088190176 0x41c3d940bb82ea 0x21405d883102ea) (w 0x42c13440bb8022 0x1e7c23a82df1062 0x22c401088190f66 0x218431d89de820f)) (q (w 0x1bc03380871652 0x30c0878b6d07ce 0x227c07580ed072e 0x2844085849f0fa2) (w 0x8440c87b308ea 0x1ecc0ad82b11162 0x19ac35888b9020e 0x3ac06c816282eb))) (q (q (w 0x1f4444f8151093e 0x8440c84751422 0x5d449288311162 0x22e43d9866b020e) (w 0x4405d80b90d62 0x21619c8001010a 0x2e62478a570da5 0x2ee0e682b105e9)) (q (w 0x2043c38461144d 0x49c096811d0232 0x58e1a98a42820f 0x920bac58106f1) (w 0xb941c5426987fe 0x18242f2810285cb 0xde63f3828a86a7 0x262a1cbc3c70815)))) (q (q (q (w 0x117c20b43e7875e 0x21400088468817 0xbc458840118022 0x11d405c4085897a) (w 0x2e340c387908173 0x1f440a380b90186 0x21441887b305e6 0xd2c47a8b9b01d6)) (q (w 0x1a3a20bc01106b6 0xd6c042443b89ce 0x171410744458022 0x123c113896c890f) (w 0x11d427e810b0696 0x227a113cb9b01da 0xd6c20b8085810a 0x111220bc5750022))) (q (q (w 0xa044fd44458aea 0x13860c189828503 0x21418584451062 0x15d4008835b082e) (w 0x46403780d6810b 0x247c0618127021e 0x3ac26780d7828e 0xbcc46382270fa2)) (q (w 0x217c458854b06b6 0x224c3d984fd0306 0x44418889f0d5e 0x260a20bc0850d52) (w 0x227c0c184170616 0x21604286a91062 0x27a220bc5e31639 0x51c48f87870186))))) (q (q (q (q (w 0x23d411384cf127e 0x22c42a587d10f66 0x24940c1801110be 0x18843128641082e) (w 0x91430444458aea 0x1a242e885e5028a 0x18943108575088a 0x35a0a2c6410ffe)) (q (w 0xbcc5cd87d101d6 0x1a0434188930f66 0x227c0c181450d5e 0xd6c0428641124a) (w 0x12f417840858022 0x51601687aa81af 0x89e3cf88a3044d 0x1e6a06bc0d70cb1))) (q (q (w 0x179c30342f1923a 0x4425e8144888b 0x1720a2c2f1010a 0xb4454405d827e) (w 0x4404281451062 0x5161118610810b 0x287c5c182290a81 0x16f4323862b0c5a)) (q (w 0x35a111c57f0d52 0x1aa4111801106b6 0x88e042857f0c8e 0x2b545c181450a81) (w 0x1a4434684e70c66 0x5162c085bd0c8e 0x139c56a84450f0d 0x2e0c319863f09e6)))) (q (q (q (w 0x191c0a283410ba2 0x2142c087ff0b7a 0x139c34941458446 0x6ac1f642f18cce) (w 0x21841e481a287db 0x2db4037806704ca 0x5840618147021e 0x1f443d980eb01da)) (q (w 0xbcc1508b9b0216 0x514357889309fa 0x14ac111885f1062 0x441ad8475010a) (w 0x1bc02f881880df 0x2162b68b1280df 0x26620a2c4bd1715 0x9bc4b6874f008a))) (q (q (w 0x137424d81618f3e 0x3140a284290a0e 0x152c0088475018e 0x89a111c475091e) (w 0xb44454227805a 0x44113c2270793 0x13b623080a6888b 0x139c27982230889)) (q (w 0x35a111c06f099e 0x194c320835b0af2 0xd7405c40d78022 0x1e3c34740b98306) (w 0x9bc4f7868a86bb 0x1e3c44e80110baa 0x222444b84fd0baa 0x1bc06b80b9113a)))))) (q (q (q (q (q (w 0x58206bc2230c82 0x11d427e835d0bb2 0x111600880c5018e 0x9bc0b0844f08e1) (w 0x152c28384dd0936 0x314063801108ea 0x11c601688a682c3 0x13f422285d506b9)) (q (w 0xd74185877e86bb 0x89c24584710792 0x58428380110c82 0x12e4037822301ae) (w 0x114428e40d780be 0x88e4f9850682c3 0x2732113c6cd0549 0xa9415a435d835a))) (q (q (w 0x60c23a810b0d9a 0x2a641e4c35d0542 0x1e7c06280c709fa 0x443cf83c8888b) (w 0x1dfa1e4c6ab111a 0x1b341fa82a50746 0x1e7c06280c7170e 0x11c40778b5288e3)) (q (w 0xf24281850106ba 0x4426e8445111a 0x141c06280c70d56 0x17c06b806f0446) (w 0x17542b787aa81af 0x18cc5c142238ba6 0x47c5cd43c98d16 0x47e3cf84750542)))) (q (q (q (w 0x12f4111c2230d49 0x137400884fd0696 0x11c604f82b4888b 0x35c037844511e9) (w 0x111625e879a81af 0x20421340d781ae 0x171c1d784f308ce 0x122e0be82b4884f)) (q (w 0x13f44c9802f0d49 0xf1c2308006805f 0x1afc05c811e800f 0x2e6008835b0a22) (w 0x2e447980d70f65 0x35c03788311032 0x15407580948173 0x51c179834b1736))) (q (q (w 0xd6c3d980c30fa2 0x4403788b90172 0x2dd2037c8f501ae 0x15d41cb409581b6) (w 0x47e3278a488173 0x105a179c64f0659 0xe54498432d8aea 0x105e32a8ade872f)) (q (w 0xaba029c79f00a5 0x5dc1bb42af85c6 0x7f60a881fc86ef 0x59a051c2dd0145) (w 0x16540e841678b2a 0x126e002865e83a3 0x41a27dc39313b9 0x2a045e441078292))))) (q (q (q (q (w 0x192c19f89948a0f 0xf8410485cc8a13 0xaac107841d07c6 0x2411681a702ee) (w 0x18f424a853d0732 0x13c416186370d26 0xcfc07282bf0c96 0xde08f803682ef)) (q (w 0x28a08fc2e903f9 0x2a6427d40a38296 0x181c125820e834f 0x24cc0a241fd8c22) (w 0x1a920a2c6a915ba 0x5143d8824b8bb2 0xe9c36889ff0852 0x1eb423a848f0922))) (q (q (w 0x14a4017414589fa 0x3bc07681450f52 0x12e425e87a71736 0xd2c3cf86530af2) (w 0xbf4350402f8022 0x6140bf86cd0e3a 0x95c2d283650a6e 0x174c2ef89e70c0e)) (q (w 0x2e6c07780ed1482 0x1aa4008834b09fa 0x2e2c22f87a70a4a 0x12f43d587ad0f52) (w 0x162c3548add1266 0x35c017879f0972 0x117c5d681fc828b 0x1a343f38b8b0c66)))) (q (q (q (w 0x190419f8add1266 0x1aa42c584bd0f2e 0x35c0a281fd8b7a 0x1ec408088f4828b) (w 0x441a584bd0f56 0x17c06b802f028a 0x17e21f8560805f 0x1a3c3488669090d)) (q (w 0x1eb40a141018ba2 0xbc00884bd0287 0x22c4010806e805f 0x18cc3494145805e) (w 0x17642ea85a285fb 0xf8611085f88733 0x73a1f1c02f0f65 0x1e1c0448429003a))) (q (q (w 0x18042e285c3020e 0xb1c4e586370d26 0x4b40938a3b023a 0x192c42f88b1099e) (w 0x2e942f04107867e 0x51c08388dc839f 0x3b407787d101b2 0x14ac1f181451736)) (q (w 0xf8c478802f1172 0x824430443f805e 0xcfc461899506ee 0xb8c2c7807901b2) (w 0x51432588b9087e 0x2372104c3e3005e 0x36419f81eb099e 0xf8c0a286bf028e))))))) (q (q (q (q (q (q (w 0xd6c3e885f10a56 0x82601780110412 0x82610484bb07c5 0x11d429489cf0a7d) (w 0xddc4bb88a886ef 0xf8c3ff82af1032 0x16f432580110b02 0xbc0a28209113e)) (q (w 0x1c24842af91ea 0x24cc21385710f0e 0x1afc23a893b1152 0x13f402a879100ea) (w 0x82444f82af1172 0x441a5835b028a 0x12ec1f1802f1126 0x47409b400787c6))) (q (q (w 0x2e44d5840a805f 0x2400781458aea 0x51402483e88413 0x8241dc83c70172) (w 0x2b2c3d5414588be 0x2e2c1d38185028a 0x122456e893302a6 0x1e642c586a90562)) (q (w 0x2e6c07780b10f52 0x157a0a2c7a703fa 0xcfc0a48a3d074e 0x30c23a87a902a6) (w 0x2e6c07780b10562 0xd2c02a87810f26 0x1ec20c2c7b10022 0x6141a584fd0446)))) (q (q (q (w 0x1e9c00881450c82 0x35e25e800701ae 0x28ac08383a70919 0xac40618475028e) (w 0x3bc00380b100de 0x227c3e884fd118e 0x41e06b88930f66 0x22e413789911455)) (q (w 0x3bc1588007020e 0x206403784fd118e 0x41e06b88930022 0x1e1c196862b0fb9) (w 0x11d429483e70a7e 0xbc42c080070186 0x6d40eb41458b7a 0x9c00f81451152))) (q (q (w 0x1c19f81471456 0x231c077864b0562 0xfc200fc7d109fa 0x914265813300ae) (w 0x2ac03f8299048e 0x1e1c0498461014e 0x1e440a38075084e 0x22e435f80551266)) (q (w 0x41c515801d003e 0x231c07580ef0fa2 0x1ecc03782b10696 0x224c27e801106b6) (w 0x1c24b80d71032 0x192c195820a800f 0x15e04984ec803f 0x23d2037c23d0269))))) (q (q (q (q (w 0x50c003c0070a22 0x1a008c4bd0022 0x1e00888b10042 0x25b41ee83ed0d49) (w 0x4003401189fa 0x861a58010800f 0x5400c800f02f1 0x18cc312868e81af)) (q (w 0x4ce0c183f2820f 0x8c415d818b0f09 0x5162788b2a8287 0x256c04380351409) (w 0x14a427885710762 0x40413f838a810f 0x1edc28e41018672 0x128c1cc890882f3))) (q (q (w 0x7f6049813a830b 0x826294857112b5 0x88e1c4831d071d 0xe92118c247041d) (w 0x4b4152811b0106 0x7407186cd024e 0x14a40cd83b68107 0x8a6114820e81c7)) (q (w 0x28e20a1c2a50285 0xada11ec50108f6 0xfb448442a38546 0xc7606989da855f) (w 0x8fc5c5840711cd 0x1a7c1e985010a06 0x196c3338853122a 0x6ac1a587ad0f3e)))) (q (q (q (w 0x1ec413089728657 0x1a3c5de86af0b4a 0x20c04f87750656 0x2d4c4d080ef01da) (w 0x1e7c2a5814d063a 0x1e4c32487ad0f2e 0x13c4189830d0616 0x132041c0070f46)) (q (w 0x15dc010404d8cb6 0xd2c27e86bf119a 0x1e9c026868f0043 0x1924185879d09e2) (w 0x1ea20a6c0070f46 0x1e644f982618412 0x5ec4b08083029a 0x1e7400387a3123e))) (q (q (w 0x2b645c840838f36 0x1724020823f0f52 0x263416a846d0d3e 0x734172834307fe) (w 0x1a3c34882f50cb6 0x1e4c3e6830b0446 0xa843cb879f12c2 0x1e6c00387a30c92)) (q (w 0x152c28886b309d2 0x20e04180070f46 0xf1c00d85cb1715 0x1a742e985610ac6) (w 0x18ac32d86690cce 0x15f43478691020e 0x1c3d1864909e2 0x42083c7a709fa)))))) (q (q (q (q (q (w 0x128a008c4fd119a 0x11607782d7008a 0x1c64366870f0935 0x15f400883510e3a) (w 0x2b6402289f30f32 0x13f412a82090f52 0x247c0bd89610432 0x1e7c2a580830f4e)) (q (w 0xa8400387a30f5a 0x1c47640838f36 0x60c3d040838106 0xe4c1ca849c829b) (w 0x60c0be81688447 0x12520b4c79f0542 0x118422542e5875a 0x127a195c093078e))) (q (q (w 0x12c43d3437788f6 0xe5600387a30727 0x1e7c36086df0195 0xe9401382b4874b) (w 0x1340228171075b 0x1afc150834b08da 0x1c3d1808306b6 0xe5427e85110f36)) (q (w 0x5ec0c1826082e3 0xee623e86d684c3 0x24242dc80eb0a41 0x15940f985d30456) (w 0x15f43b881c300d2 0xce4093811b025a 0x1eba115c3cf0296 0x1ea40f28a7f0be6)))) (q (q (q (w 0x8ac3cc80871322 0xc741d2801d0eea 0x30c278814b0672 0x1e8c32487970106) (w 0x1141dc87b1000e 0x13f40b8879d0542 0x20e3c9879b072a 0x10e2043c14908d5)) (q (w 0x5ec307856507b6 0x40c15a801b0bca 0x41c1858337064e 0x1ac42ba87970522) (w 0x9fc176851a8037 0xc2c1c48387027a 0x1e6417a8261056a 0xd2c3ce86b10036))) (q (q (w 0xa842ba80110686 0xe5428884fd0106 0x1c3d186490f2e 0x2c41d2401b8f36) (w 0x41e32b88ee8107 0x263200dc0070036 0x29a0b8c351035a 0x8ec38f40a7811a)) (q (w 0x2dbc23683b903f6 0x27cc04f847d01da 0x247c4b082190542 0x7ee0778a6281db) (w 0x452076c2a101da 0x11b40d984990d9a 0xbec55a825505aa 0x27cc0c080ed069e))))) (q (q (q (q (w 0x23f208ac2a1123e 0xba425f422b800e 0x8ae115801a85db 0x1a2c44485a50299) (w 0x30c40f42f58c7e 0x1924099877f064f 0xf4e38f8abc872b 0x9a21d6c3ad12c1)) (q (w 0x1a3c34886690b8a 0x216323808484d3 0xf6e15081b505ad 0x1924278814b04d1) (w 0xf8e30c849c84d3 0x9a2193c3271349 0x37c16442698672 0x5b2164c15105be))) (q (q (w 0xbd20b6c6490672 0xbd632483950c6a 0x169424a83a11349 0xc2c34786910c6a) (w 0x192409980c305ea 0x125406181c885eb 0x77424a41c98c92 0xb7417741dd8a8e)) (q (w 0x10141ce42ef8666 0xfc613f810287db 0x26421f9c34f0e39 0xee4202c3a510e2) (w 0x7ec27e817104aa 0x9a43e444398542 0xbd221fc83d0fe2 0x1ef2225c80f09e2)))) (q (q (q (w 0x1f6c134446b806e 0x124601b8824890f 0x1eea24cc25906d1 0x126e40387d704d2) (w 0xa844f984391011 0x13f454c80070cd6 0x13a601b881c8997 0x132c2358037090d)) (q (w 0x126c26584e90936 0x112c444443f887e 0x10fe21f8491087e 0x8fc21981cf0789) (w 0x2544169896d0aa6 0xd2c07788cd0d4a 0x73e2f884fd12ba 0xdc1e2c4b70f35))) (q (q (w 0x10fe0e7843e8897 0x222440782f50921 0x15d420542f5887e 0x10fe1a684988817) (w 0x11c217ac4f105e9 0xa840fd83b9069e 0x18d41d881c888d7 0x16041e441c98c7e)) (q (w 0x16f43248333066e 0xcfc40e43c99246 0xf2649181c90792 0xad40fd8a9d013d) (w 0x2a6415083b908d6 0xbd427883c888d7 0x13c4026863e8793 0xbd2026c2f50792)))))))) (q (q (q (q (q (q (w 0x13c402684910392 0x72619c8806809b 0x4ce32483270265 0x1a3a17ac4b70f31) (w 0xcfc0c843278942 0xf261dc83a48323 0xc2c27e883508d5 0x6460c881c90672)) (q (w 0x4520e4c4b70f61 0x2a64590846b0872 0x10e4076411589fa 0x19ac27e846b04aa) (w 0x205c456885d000e 0x1f3c164882e81db 0x3b63d887fd01da 0x1a3c32d89fd0f55))) (q (q (w 0x13f4324801b09e2 0x10e60da81b68593 0xb2202cc05906b1 0x13407684b7006e) (w 0x45427440ed8322 0x201c42280070cd6 0x2faa076c04d01da 0x11ac4174115836a)) (q (w 0x217440b84fd006e 0x2cc20c8c30b009a 0xc2c0c882f504de 0x13f4193419181da) (w 0x3b40c884f10c92 0x18d41d881dc81db 0x28342d2868b0c66 0x18d455341918c92)))) (q (q (q (w 0x5363248395029a 0x222411581911115 0xdc1a08825029a 0xce441d826f0616) (w 0x3b4407804d1122 0x776115888a829b 0x1f1a0a6c4f10299 0x9c41a1878d159a)) (q (w 0x17540c8869f04ae 0x172432d822b1116 0x203c32486910d1e 0x53402680ed1122) (w 0x4562ea81148323 0x18d409981911111 0xdc0b685a5104a 0x203c41d84f1028a))) (q (q (w 0x28340ee413381da 0x2244099826f0b4a 0x13407682b1101e 0x13c401b8691104a) (w 0x22fa026c14d01da 0x4b40f28a3b1392 0x3b60bb80e50706 0x1ac4099c4b70f39)) (q (w 0x43a0a2c511009a 0x79445f406180c2 0x5140e4414d89e2 0x13c432480ec82db) (w 0x28b455540ed8672 0x3b400d87ab0baa 0x5b432484f10672 0x144402682f5096e))))) (q (q (q (q (w 0x13432b86bf028a 0x12dc3d481450a22 0x1afc0e780ed89fa 0xd6c288804d0cae) (w 0xb4448440ed81da 0xfa40bd8058828b 0xec42c082650c16 0x2f2c24e85d30776)) (q (w 0x147422684e308f6 0x210427e81790a36 0x17c435885bd10c6 0x144402680070cd6) (w 0xfa202cc2f501da 0x8242b8817b14b6 0x17d425b87ab0762 0x12741dd81c913fa))) (q (q (w 0x138c23d86631796 0x14742268a9902f2 0x1c33582230a36 0x13f407682f500b2) (w 0x16427e8bd480b3 0x5b627e843880b3 0x144402686b10f61 0x71431785668323)) (q (w 0x1dd42dc8495079e 0x6c0d0819f01ca 0xc7429482090ae2 0x19243cb87930f56) (w 0x1e6419c816d0762 0x12dc0768191027a 0x12dc3ce84f100b2 0x195c0e786be80b3)))) (q (q (q (w 0x1641ad8511009a 0x1663588b4c809b 0x45a076c3450e29 0x24340bb411788c2) (w 0x1ac4134416d8f36 0x51449d41918f2e 0x6443d881b70baa 0x1e4c158801b0f56)) (q (w 0x7340b684b709fa 0x51625b879d009a 0xda0b6c0e50145 0x154c3d5801b0042) (w 0xf7446686a5093a 0x144432b84fd0696 0x12dc0a2835b009a 0xde25b87a68043))) (q (q (w 0x2832010c4b10042 0xa3c4ea404d8426 0x18bc2be8bb6828b 0x107434941918c72) (w 0x1c5418682b4838b 0x6f45c8870d0316 0x11b416a80ef0ad6 0x28ca077c2a1131a)) (q (w 0x6b42d7418b8bc6 0x73e20885b6837b 0x776579842d07c5 0x131a0dcc1b91451) (w 0x18c450c41e58c46 0xc8c14542238c56 0x171419b86908457 0x2b140038b7284cb)))))) (q (q (q (w 0x92e27f824a84d3 0xa36237828d0159 0x122a164c33707fd 0x8640ea43238632) (w 0x140428184de8433 0xcde0008838864f 0xd921a0c453147d 0x844344359862a)) (q (w 0xc5415a4383800e 0xeee2c68946872b 0x5fc548821703a9 0x1e5c25e87fe87c7) (w 0x2162de8084883b 0x1d9a235c75b0a09 0x12dc3b14471895e 0x5c00984878002))) (w 0x107620e8797001a 0x4c006801708e1 0x6c797083a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(3,16979255381),(5,117658348609669),(6,163),(7,119860593524869),(8,1044962113653235774),(10,119860593524871),(12,119860593524883),(13,1139537711398584407),(15,9335079424828760301736),(16,139102516093015),(17,55617266090229096805867612),(18,633898145016045481903791554720),(22,56629211340841),(23,8191340761509778415766),(27,15034130528),(28,56825417173626871253549136),(31,32947139582506186584784942),(34,51682885386247),(37,274855635860936928313903366196),(38,508966138433347621),(39,14610298723676822290476),(40,74357498236005667501695111),(41,81073589989720068),(42,508960088569397265),(43,7637672709877039988872),(44,76473450484245892672528553),(46,79792683055667943508590596),(47,74357719601440902302277839),(48,55616491349509745386070151),(53,936845490254913669),(55,67102467335561329310351502),(65,378315014492176388),(66,1139543212379906212),(67,76472675441733133778714769),(69,10625833528402255355937),(72,77378373727310567179542673),(74,84122639843412),(76,2398355985748044693545),(79,262463237744585285533027155974),(80,9150301217023463555192),(81,7121258456904046469268),(82,2535576054278599099717986134999084),(83,62870046294216368882516103),(87,5132068673496845767985538316632212),(89,1135026966690889852),(91,155037179535383),(92,132506654990502),(93,1116994422614433833),(94,25994340371182922812669956),(95,42540427871878387091561147708734701727),(106,7859209291242790887558),(107,124809201172684),(113,8560329707623531487365),(115,67102393503549038198374535),(118,14499618259234564980780),(119,17614340000019892293845105676376195112),(122,84122774044758),(124,508950742452011053),(125,954847243776589908),(128,5192923329948073348983536592634016),(129,1139516821281816738),(130,8388993063),(131,2039892),(133,51682885648391),(134,828750302635278469),(138,62129319518230),(139,7637744768021773295752),(143,77378373745318368619258009),(144,72241841050086833722220694),(149,6443163733),(151,454892702778335252),(153,14295760960),(154,67102467322050530428240014),(161,8194355953691415560143200380420102),(162,58337681405931763667296401),(166,626473226597592426628607377556),(169,234198726703366148),(174,32038895677780574549164076),(176,436900846203306001),(177,9224241334949502165151),(179,309519165997544756919495245870),(180,2150150837085292667578302660231172),(181,53332488675408),(182,7859182269645496533151),(183,508960089911697440),(184,3557154857),(186,77380587593330981445533858),(187,139102516609205),(188,436900846740561952),(194,34155622783824394998300676),(195,436884902143926289),(197,74357830281905344760897734),(198,6936804533562701430931),(199,10773348923201055662084),(200,127007754363015),(209,810742502202318980),(210,67627347927078),(211,1837520330114523198),(212,37480611406061045989883948),(215,67623992074276),(216,2150190451166217735833024469188612),(219,62129319952422),(220,60480052568111),(222,262463237744544753136515039236),(226,76473782561661419192361148),(227,95668787273862),(228,16107872368),(229,119989023840511190087385094),(231,13429734148748914237484),(232,279807395833728110513388732462),(233,9261364524271848161428),(238,463918595811434566),(239,37480611406061045989883941),(240,68723436593188),(241,67077122302031),(242,1103486374928408735),(243,15089914069593136472110),(245,633901773527669423098173849748),(246,56629546983465),(253,47832111587335),(254,67103020796430335752716433),(256,37480611406062145702838309),(257,1806001728584532012),(259,67074370428967),(260,127008962683044),(261,73752887558569537844977832),(262,2150190453584585906418744278794244),(263,102266259734690),(264,906208985126926689974234890300),(268,274745968568901670),(269,136350045757525),(271,1139511872942538905),(273,1112493574183149727),(275,2150098845719558045365482201071620),(276,851282595832701090),(277,8892199942172083364002),(280,860289795288826018),(283,1040457421158785193),(286,50583642497050),(288,4362469408),(293,62128917176382),(295,113260906021007),(298,6308732987),(301,14610298719827592028177),(304,8523355112340883578917),(305,16616688747296235092697038377055305734),(306,9445872508950931841197),(307,68726054076475),(308,9335034403677772824780),(309,16711991398),(314,1040432680335081607),(320,72845455265533977341075592),(324,869296994543485073),(325,1085473625552068770),(326,8892109854234201129096),(331,454917444138770437),(334,56630687834153),(337,32989308690452),(338,14905446628856040955950),(343,70126220356796744439488534),(350,55531914371117),(351,846777897163456660),(356,9334921801041160978591),(357,1031430429688086681),(358,62129655119919),(359,563000534983155748),(365,32040223973969267557703684),(370,9003002017000365596820),(371,9187325324955051303060),(374,58336906516566133330575495),(375,9335165016312028504233),(376,1139544861982810300),(377,1044961022799421573),(378,14295564328),(381,4094124070),(382,9335151509363719110844),(385,75869098218849482701185192),(386,633883637721715640168799756436),(387,105015844151461),(388,8781695141206178537647),(398,8117526762517664358547),(399,37480611392548597437677612),(401,562979093835259945),(402,106115557081250),(403,262472306053471625983361122370),(405,8781690632659352674449),(406,1108018014988288207),(411,963875881494421568),(413,6789217066326187851929),(414,9445872477612233072813),(416,508967237811183693),(419,9003096605238333579460),(425,42540427911505465924779328036943560866),(427,2039904),(428,562985691710398512),(430,4169419059958408142889),(431,67077793480751),(438,68726725238869),(441,56629010014249),(443,51683154124822),(444,633901773564567400001813487778),(445,596755108134178589692453453983),(446,5213094309532466471032427897823368),(447,119861197521100),(449,1139533859148005463),(456,1085498917272559790),(457,14295433312),(458,562985691106394148),(459,32039670540121858879045636),(460,4169464099250867585028),(461,68726725247067),(462,950348591616016516),(463,224307217989731),(466,378313914779222020),(468,1459212463857246212),(469,88517196365916),(470,3099323249501260627974),(473,6789122479188201341063),(475,8560320698775009263749),(476,6308945939),(477,75264524470950088624341128),(479,8389255239),(480,68725315878991),(481,1468220762757849094),(482,14295662644),(484,3468379745205874638852),(486,7932847631706153353351),(489,277332120402588641210264829996),(490,130857387729111),(491,9999654948),(493,56628405936150),(494,6308741158),(495,563003285440184340),(496,508967235126427693),(497,463926289976598566),(499,9335151507164830122189),(501,5030493192002970823412804469424248),(502,65894242622850078675615876),(503,563012082606833700),(504,9335137974922786513058),(505,1819512527802187820),(506,15053020595190753755202),(507,68723839246356),(508,923326993851793540),(509,11207950398),(510,932334193106534532),(511,869299742987010207),(512,986377388634980484),(513,9335137996365948010660),(514,168797667967610509483177403640231422476294),(516,16913473660),(517,1153054011261837488),(521,1044949475913162761),(523,70126220933327874010955926),(527,97314363261008),(531,139103590523025),(538,262474119626695511910847709250),(540,62129319952425),(541,9445872513900344991932),(542,4058707082415199346758),(543,35737282355232),(545,42540367064263657467487033707833065631),(546,16711581748),(549,140754468642868),(556,60480052314153),(558,10805780544),(565,262472306053458114634320543810),(566,5838979091),(578,118209647992979),(579,5645361285776857309271),(607,55616823422433217687486599),(610,16643981408),(612,4612109407376003186714),(614,9224371956933029675167),(622,16712073328),(624,55529364168745),(629,10625833546546344886305),(643,2292162378722577750530310229311524),(644,139100570427539),(673,1062977070777794724),(679,3726679202636424126496),(685,9445602261634255175839),(690,1071984270166769830),(692,1031423831812808851),(695,1121527164602982497),(713,563017030409134125),(719,8560329690577946525758),(729,68726255427661),(731,13429734148748914294828),(733,13429788191944442740780),(743,623995533130310267332200071364),(747,901179),(757,131957436235982),(758,131957436039342),(769,508967237542346769),(781,10847144917140509089798),(823,869298644079460514),(828,68726725247036),(842,1098984424098644121),(851,495452590168391742),(866,1769950938648330244),(867,1787965337157812228),(869,1751958533056086060),(870,1823994134176776196),(871,3318039),(873,486444288650321940),(876,3318025),(877,633898145016036472503902929055),(878,77378373745326614956466321),(880,3252501),(881,3318037),(882,3350805),(886,3350807),(890,3318043),(891,3350811),(896,3318049),(899,3252517),(906,1769972931565568044),(908,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(912,277330607695589446404865884176),(917,3350845),(920,3252549),(922,633901773896662832675353378978),(924,477902286077402023408285507729),(930,14942340130748496445506),(932,218259904036963),(934,139104395829441),(936,508942496182009897),(937,3318097),(938,16912310364),(944,68726724976693),(945,954843394345042004),(947,963850593599782998),(950,1643868844672458756),(954,83572682702980),(961,20771378196846996932004104412875571244),(975,67),(992,8892199939422498898056),(1002,477901681466873220910678270105),(1004,10133848102),(1009,9445818464106941382765),(1015,563012082741289047),(1017,990898033041555609),(1018,68726859505751),(1028,454896551270432809),(1034,8188182593),(1061,4612194980714644938793),(1063,16040017982),(1065,1130530513351917630),(1067,105561505751093),(1069,8412706195644597207193),(1072,1116972980930379896),(1088,9445872482560639369376),(1101,1819512526996881452),(1119,1139548160517644476),(1121,846777897163497605),(1122,8389378110),(1125,563009333223923780),(1126,6308913214),(1128,108313439240333),(1129,62129789599789),(1131,8254898198),(1132,51682885394454),(1133,4161183766),(1135,9445872482560236716185),(1139,262470492037476332793191841836),(1141,10268639316),(1143,983124),(1150,10268442708),(1152,105563384610880),(1153,9076843046387410722982),(1154,8389509214),(1155,770107),(1156,60479448473622),(1158,101716972797992),(1161,8389509182),(1162,8188051521),(1163,8389378113),(1167,3557064724),(1172,9002970478057333629075),(1173,963853889651212320),(1174,633901773785977887723682726069),(1177,140754468692149),(1180,84122639433780),(1181,62129319952446),(1184,10268639318),(1185,1134990675491397717),(1186,9445854497302006636713),(1191,6510305342),(1192,6308741171),(1193,46733808001044),(1194,7121298999747529801881),(1196,22542538678277),(1197,1044961022799683748),(1199,4362567712),(1200,4026966036),(1201,8389361724),(1202,8389492796),(1203,4362485798),(1204,68725181653069),(1206,53332153090118),(1207,13540387581146570522690),(1208,2271904730338006202848682145497134),(1209,262474118076930293647676858374),(1210,6308765718),(1213,307042076661112988414421516332),(1214,477438192128532521),(1216,283749318056386565),(1217,4026966052),(1219,563017029469773901),(1220,139102919516319),(1222,4161183782),(1224,26391030702085),(1225,53332153114694),(1228,454892702644117542),(1231,8389492828),(1232,4362510374),(1233,12953329816),(1235,7181320242),(1239,117658348167263),(1240,8892402627796626964589),(1241,563017029805252677),(1242,81919790981188),(1245,8117414171977224282252),(1246,563000534983155732),(1247,563009333223923732),(1249,954869234680406100),(1250,68725651431484),(1251,563000536661000252),(1256,563017031214735452),(1257,68727060865116),(1260,3557081110),(1264,130300517253180),(1265,6789122479188067024919),(1268,8117553784115428581524),(1270,563017031214342189),(1272,56826302738913760392159300),(1273,55528894308372),(1274,9445602263833815416977),(1276,46732801286149),(1279,123314344747336099095494722),(1281,33551491928950896100589612),(1282,8117414159882596286597),(1283,7121289990348714803263),(1284,7121289988698641997972),(1286,62129655570480),(1291,123314603042287727034376258),(1296,1080990368634101844),(1297,1022420481855627428),(1300,60480052568102),(1301,234199826416320516),(1303,1080947483116707881),(1304,8855391997672062066729),(1306,62128715710511),(1307,77380144655275690485457056),(1309,125355601207437),(1319,490942942623146004),(1321,53332421550148),(1322,53332421550112),(1324,1080994217999442092),(1326,1026918033095172228),(1327,401455),(1330,121501739794452),(1331,62129655570512),(1332,563012082607071317),(1333,16912310332),(1335,8389484636),(1337,68725651243067),(1338,8187682863),(1339,262473817100029646078455365636),(1342,307042983687519092713074475052),(1343,486444287844851717),(1347,27491079413798),(1349,68725651152941),(1350,68725651284027),(1351,56631425687559),(1352,59380540940324),(1356,876638),(1357,54710129053215347442876561),(1359,6308765755),(1361,134702322122836),(1362,563003285574426644),(1364,56631627259945),(1367,12818792542),(1369,67076719501374),(1370,7382483003),(1371,8892371093253319286929),(1373,2271899778577775274351287710793772),(1377,995413179688255574),(1378,981902380337037398),(1381,56631627382820),(1384,16040018014),(1388,454892702778163205),(1389,14942340134597927993410),(1392,1098984424299995299),(1393,74357498236005667501834374),(1394,56628070391844),(1396,8117490733720645304465),(1397,1468220762757849127),(1398,33853944789819434383802372),(1399,56629009989679),(1400,56629211316271),(1402,563017030878896181),(1405,68727060881502),(1406,563012083211083824),(1408,508966138030718993),(1414,9003002020299101733012),(1415,7859159753297432559764),(1419,16711680064),(1420,4362485782),(1421,68726054076466),(1423,8449455562006065258644),(1425,1071984270166999255),(1432,4362567728),(1436,67076786634805),(1437,62129319952449),(1441,68725987008577),(1443,68727060881470),(1448,1071984270166909094),(1449,4362510358),(1450,508967236401635369),(1451,8892253978219376681096),(1452,9445854497302006735029),(1461,9335178535360133562461),(1463,5838782483),(1464,51682885287958),(1468,563017029335531597),(1472,32039854985043497655459884),(1475,15089819494550180372486),(1476,563003285440069692),(1477,119860593524888),(1478,6789122479188201341073),(1481,563000534513369133),(1483,1468229559052197894),(1488,1117010363385913439),(1489,563012082607030308),(1491,7121298999747529801873),(1494,9335097462319832539309),(1498,1031445275242807444),(1500,73753035317191154398240964),(1503,62127776063527),(1504,6789163015433339715732),(1505,2515298598550835422096582739853378),(1506,563017029805154349),(1507,1252047979570151442),(1513,1022438075987951764),(1520,60479649800254),(1523,139103053660312),(1524,604171565474004522549808013446),(1530,67077793480783),(1534,1022421581635739802),(1538,68725987008574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8406280c70179 0x5e06281ca8027 0x2f60628479091d 0x72e2ab8aeb0aa9) (w 0xdfa1cdc4d30735 0x3420083fd07f2 0x158412885ec86ff 0xc1c1c7441d8ace)) (q (w 0x12f43ba44718712 0x115c13885fc8917 0x122c24388608923 0xfe41fe837f158a) (w 0xdfe3ba800d0802 0x173a1fcc6511619 0x106c0e243fd9772 0x1d9a0e2c6250c66))) (q (q (w 0x2c3a200c0cf01ba 0x1b43b340df81be 0x18c053441b80ca 0x18dc33e82c2814f) (w 0xf440c544878c96 0xd6613783588317 0x2b8a1d4c7310751 0x85c1b5405180a2)) (q (w 0xc440de42178442 0xe56150839487a3 0x147c28d842d08b5 0x13644b4851e88b7) (w 0x1266129820e8917 0x126e352851506d1 0x1844307822f0931 0x84c548422f8602)))) (q (q (q (w 0x6f224cc5ab141a 0xd440ae449d854e 0x47409c415d869e 0x1b6c13f83248943) (w 0x19ca263c55b0296 0x40c1bc44cb89b2 0x46c091410384fe 0xde6228851884ff)) (q (w 0xd1a0c5c6550315 0x34c24a44df8b7e 0x138e257879a81a7 0xd1a0aec34b02b9) (w 0x1ac408144e98b82 0x15c412885668207 0x17b432a83cb0a52 0xd2c0c342518bd6))) (q (q (w 0x62e2b6818a830f 0xbe4339804b1209 0x12e32e88c512c6 0x19341d8848101a5) (w 0x133627284cc81a7 0x26ea276c21506d1 0x9f613e8289064a 0x13ee17481511781)) (q (w 0x5e20eec42b03b9 0x894118417989fa 0x86c3e142258602 0x220c00088b88437) (w 0x344070837e8463 0x1e8c00387a481a3 0x202c003880c8857 0x20c400088228a03))))) (q (q (q (q (w 0x1c44245059042 0x1354264450f90ea 0x130c4b844c988ee 0x1a7c11c85f3086e) (w 0x19ac53583650d42 0x258c32e8af5082a 0xec42744239862a 0xbe401f44d58c9a)) (q (w 0xccc35980be807f 0x185c4b340bf82ae 0x84420a896e89d3 0x130c32e89630cea) (w 0x231421b865d0cee 0x6343b142119226 0x36446184bf01f6 0x18207dc2e3028e))) (q (q (w 0xab41bf406181ee 0xafc32781a10586 0xb5430d82d6897f 0x231412189048a3f) (w 0x4e608d81388a43 0x24a2071c57301c5 0x191c1f345278ca2 0xbb60a882ec87cf)) (q (w 0xc0a1ddc2eb0775 0x11fc26643038c46 0x5d63588174899b 0xfa112c225045d) (w 0x165c1e9403f8b2a 0x57e0af827c845f 0x4a080c6b10201 0x2cc441c40138f3e)))) (q (q (q (w 0xf4e1d784de84fb 0x8f226fc00f06fd 0x10d430f423d8226 0x8744c14435934e) (w 0x19da297c31912ca 0xcdc41b453189b2 0x75229ac847066f 0xed42a24539950e)) (q (w 0x15c448143b58ae2 0x282229dc6550a52 0x84436453d81ba 0x10b44824549800e) (w 0xb740a2442d885e 0xbe0a3802e828b 0x22ea03fc07f0519 0x17ea146c4090002))) (q (q (w 0x2e1c097408b8116 0x4be15084750216 0x200c06a84e507f1 0x14425240d58762) (w 0x14624186550a16 0x2cc1d7846507d1 0x2b8c02487d300a2 0x14a429d818b0caa)) (q (w 0xebe25b87b480a3 0x144443828d10ee 0x10262728bb480a3 0x11fc06a81a3006a) (w 0x82426a83d30166 0x221c14688770c9a 0x1441e583c7079e 0x1860a7806080a3)))))) (q (q (q (q (q (w 0x21dc14684af110d 0x91c14d40b3896e 0x2e043768bc681ab 0x187423b847907ea) (w 0x16d415e8964848f 0x13f4269804a8537 0x10be27e8520857b 0x19da23bc4cf133d)) (q (w 0xfe32e899f007e 0x136c28c840d0ce5 0x963588024881b 0x111622284e30a09) (w 0xf8a241c3490d95 0xf8e5c08971036a 0xfa1e2c3c50889 0x1f8c4cf444586a2))) (q (q (w 0x33c3b344e38ba6 0x4c4046807d171a 0xdd41ff80ab015a 0x19ba03ec7e90122) (w 0x1364011413186fa 0x51443d801f0166 0xb7c3f484bf0e72 0x374004887910ce)) (q (w 0xffa00fc4b70976 0xcc429e801f033a 0xe1200fc7e91106 0xa54237807d0262) (w 0x1d43f482df0122 0x3645c6402382a2 0x544011801f01ea 0x8ac1c6401f85be)))) (q (q (q (w 0xa2a011c6b50712 0xccc32581030416 0x1ac446f807d8522 0x14e2048c2df0fd2) (w 0x12ec3d24131835a 0x8ae2188554828b 0x1a7a14ac40f1365 0xdd61a581b509d2)) (q (w 0x202415286d900b9 0x6cc0ed835d0542 0x1760c1826f03aa 0x1b3c02e8003178d) (w 0xd2c1508809054a 0x9bc1b4835d10fe 0x174c195405d8696 0xa9c1a782fe8657))) (q (q (w 0x443542ff8cca 0xd24027435d8042 0x1c1c37180cb08da 0x13e013818f0e12) (w 0x27a21bec0450791 0x245c450443189ca 0x1276154849c89d3 0xf12079c0f306fd)) (q (w 0xa3443b45058662 0x26bc462850b910e 0x1f41c745218f8e 0xd0c290407d8666) (w 0x1f451b802307fe 0x12b425a82e10d6a 0x19141708ae10972 0x8e25e83c50f62))))) (q (q (q (q (w 0x1f041dd824d0451 0xe3c180822507ca 0xbac148800d071a 0x110a112c58b0d6a) (w 0xe42114c6290c46 0xdbc304861104a6 0x50422a85b684a7 0x1c7c365876f0df2)) (q (w 0x42c00b8aa485c3 0x261c2db401788ea 0xc8c00b876b0ce6 0xa843cf865d09fa) (w 0x1e94215850b09b2 0x8c3cc8489095a 0x23bc26e84bd044a 0xd3c0d842eb8cae))) (q (q (w 0x27cc3508b6f018e 0x5aa0d8c183036a 0x1d040d88993172e 0xa8409783230216) (w 0x197426c84750f3e 0x1e94215850b09fa 0xbac0838489095a 0x12f43d682250f32)) (q (w 0x8e1ab84dd0046 0x8a085ca03045d 0x2e02011c4bd1346 0x14bc097c8c5081a) (w 0x11e430f41b18cba 0xbae1a88aee844b 0xc06010800710e5 0xf22199c31114e5)))) (q (q (q (w 0x1144c182b7004e 0x14cc2088aec86df 0x12345c982cf0cf2 0x14c44de8615018e) (w 0x2bb2167c2a109b2 0x26fc249802b0a66 0x8ec1064391923e 0x83615088db05ae)) (q (w 0x8ee17581e311cd 0xbb627d82ed01e5 0x8c21ddca09032e 0x72443942318046) (w 0x12bc3d841c98462 0x43d241c98392 0x1cd41e242318f46 0x259410e82ba87cb))) (q (q (w 0x2cc3da42bb8632 0x6760ce853c8887 0x11563e280070f85 0x21f223ac84f0c19) (w 0xe0c43c44798a92 0x13761ae887a8707 0x142a052c4db0149 0x12b43d24521895a)) (q (w 0x154600388788a73 0x15ba1bbc4f706ed 0x13f42d387a915a2 0x132c3d144f78cba) (w 0x132e27b865d096a 0x3ea077c23501dd 0x12f43d140fb867e 0x15564f6878289ef))))))) (q (q (q (q (q (q (w 0x4a265c4cb0045 0x268415c80138082 0x157e150834b16a6 0xa8416a801305a5) (w 0x3ac0d584168027 0x158e5a989a1082f 0xb622a8c55110d1 0x12763cf82d5093a)) (q (w 0xf4204cc2a10131 0x6a1e8c79f0632 0x159e32986ad16b2 0xf4606280c707a1) (w 0x15e43ce85670a71 0x132c3ce4567897a 0xd5c25e85670f6a 0xd5a265c4bd0a72))) (q (q (w 0x12f43d284cb1686 0xb9e17383c486af 0xd5a06cc0d90789 0xc2c5c44357895a) (w 0x10aa265c4d913e2 0xd5c2904539895a 0x12f429c4357896a 0xfb21abc4b506ae)) (q (w 0x5426f400f801e 0x10dc23540198032 0x20dc003883887db 0x3e00a800e88d7) (w 0x203200ac5d902cd 0x13fc28c44df895a 0x139c27980188a43 0x159e14789f48a73)))) (q (q (q (w 0x8a241c3450905 0x1fbc26f456b8be2 0x12e440783571022 0x202a2b5c56b102e) (w 0x206c26f84b5000e 0xcc40b144df8ad6 0x74e31181d282c7 0x2ce2198c0011015)) (q (w 0x149415e856b88f6 0x10342da822f11ce 0x10bc3fa865d133e 0x954170896304aa) (w 0x8840b5851b085e 0x203212ac963133e 0x15d45a842bd8002 0xe341f8838885c3))) (q (q (w 0xfc648683c4871b 0xc6c4628adb0e51 0x2e04462431b82ba 0x148621685208adf) (w 0x202a2bcc2bb0add 0xcc440c42bd857a 0xf12198c4b90962 0xab41e240e581ca)) (q (w 0x137c5a18806855b 0x137e256880d1036 0x15ee2ed8a750bf5 0x15fe45a802110dd) (w 0xf12132c6b104c9 0x154c4b642df85be 0x3ea2a9cbe1119a 0xbac43640fb800e))))) (q (q (q (q (w 0x247c0bd81df04ea 0xf1448382a112c2 0x19ac2bf80950186 0x154427e835b000e) (w 0x9d624b802105d2 0x242423e80450731 0x74251849f11b2 0x13f427d82ed01d6)) (q (w 0x1acc2a880fb04ea 0x1c3e184970042 0x84c0d740fb8042 0xc4c10b836b15ea) (w 0x64e0c983c4835f 0xf1210bc6950789 0xb141e242758582 0xb0e16183c48583))) (q (q (w 0xf12162c32f0789 0xafc1e242c7858e 0x3a615880e8857f 0xf12070c0e10789) (w 0x3741e240cf819e 0xbb632583c481bb 0xf12197c6510789 0xb741e2436b8c9e)) (q (w 0xb8e17183c485bb 0xf120cbc1970789 0xca41e242ab8556 0x6660cc83c48653) (w 0xf120cfc19f0789 0xac40d141a18342 0xcfe19f83c48347 0xf121ccc9450789)))) (q (q (q (w 0x288c1e2433d867a 0x121624283c488fb 0xf12105c20b0789 0x27c41e2449f925a) (w 0x154655183c489f7 0xf122c2cb1f0789 0x1fcc1e24305860a 0x15a62b483c48b0f)) (q (w 0xf122c5ca9b0789 0x2fa41e2458d9266 0x167642d83c48b33 0xf12165c2cb0789) (w 0x6341e24237846e 0x28e05183c4831b 0xf1219dc33b0789 0x5dc1e2421f843e))) (q (q (w 0x16865d683c482ef 0xf12284c5090789 0xbbc1e242f385e6 0xdee1bd83c485df) (w 0xf1200dc2b10035 0x37c1e242b19412 0x121e24383c481bf 0xf12293c5270789)) (q (w 0xc0c1e243f987f2 0x2fe05f83c48607 0xf12068c0d10789 0x14f41e244bf897e) (w 0x5b60b683c48a7b 0xf121ddc3bb0789 0x2441e2407d80fa 0x100620083c48123)))))) (q (q (q (q (q (w 0xf1200fc01f0789 0x132c1e2419d833a 0x58e0b183c48997 0xf161d3895315b1) (w 0x64624081910739 0xe7643a835710d9 0x15521dac5290769 0x169c5fa836d06be)) (q (w 0x23121afc5b30cba 0xdb632e869f07da 0xf4648f83d103ad 0xe761ce800710f9) (w 0xca61558329058d 0x128a0dbc4fd036d 0x127a157cb71055e 0x1ab42c8839905de))) (q (q (w 0x47a177c33905ba 0x21d43e187a301f6 0xce43f2887305de 0x270c3d140fb90ce) (w 0x1f9407d86b100fa 0x270c03e40fb85ba 0x1f9435887a305be 0x11400e8184823f)) (q (w 0x2e3414f876301d6 0x24e410b850900c2 0x219c1dc815105be 0x1a4a030c7c305da) (w 0x24e42d284cf090e 0x28c422b8b010a32 0x21cc16f80610f12 0x3ec405833905da)))) (q (q (q (w 0xcf406a4061895e 0x18436e838f0712 0xb7c3f2833901f6 0x1863e184af02a2) (w 0xd5c35d85050711 0x231448283431442 0xb7c030851110ee 0x13f447e87c302a2)) (q (w 0x1f943e180bf10d2 0x12bc433406185be 0xce40ba406180c2 0x356003828c817f) (w 0xe4207dc25107a9 0x197426c8493052a 0x26fc5278390830b 0x124c208824684a3))) (q (q (w 0xc54561428d891e 0x16240cc8542852b 0xe460a2887885df 0xb2436d439989b2) (w 0x2052164c6b1071a 0x90c4c6438d8baa 0xab416143ed847e 0x121e06c85848823)) (q (w 0x19c087813d0481 0x68415680f50ece 0xdac06c82bf0586 0x68407a42418616) (w 0x100415f810f093f 0x53c03a80ab011a 0x9b4441878b08de 0xc2c120825704de))))) (q (q (q (q (w 0x121c40642418f8a 0x220a120c30b0482 0x95c13981f90b06 0x6ac3ec858a84e7) (w 0x95c13981ef0f16 0xb0414f85690836 0x9ce0cc836b01b2 0x9cc120835b04f9)) (q (w 0x2407a42738f8a 0xa7c0758b188013 0xdac00484010582 0x9044af4009893e) (w 0x2409e8b8c8803 0x9f2004c40101b2 0xd6c004878b04da 0x26139880d0482))) (q (q (w 0x19c120c0f5021d 0xab415881a10ece 0xdac06c82170a0a 0x20e40ad80091072) (w 0x55c1bd40098012 0x55e14a883880cf 0x1022139c16b0f49 0x12dc5c5847f01ca)) (q (w 0x129c25b827284fb 0x19740f1857884e7 0x134c23f8bb50186 0x1eb45c587ab09b6) (w 0x14543cf827d0f6a 0x117c13984cf096e 0x1134495844d08ca 0x1e92139c4b7094e)))) (q (q (q (w 0x12dc13982958042 0xd40d14273894e 0x267c2678bb504fa 0x17fc02885610c5e) (w 0xd1c26a85a50b7a 0x193413985290412 0x117c23285810762 0xf5c5da403587b2)) (q (w 0x1460bd899f099e 0x16f40c887b50412 0x8dc1a380e30b4a 0x12dc1d8864d001a) (w 0x1440cc4191806a 0xaea028c5a5006a 0x13940528bd30186 0x1e943d5816b0fea))) (q (q (w 0x14429f80d703c2 0x129c2c084b70c9a 0xec422f8465089a 0x6640bd879f0322) (w 0x3945da4035806a 0xa8411d405188ee 0x2a643d5865d0576 0x26ba11bc4db0a2a)) (q (w 0x1472139c4f5099a 0x30c4cf8273046e 0x1443b084e5176a 0x18cc06b85a50982) (w 0x1e7c01a895b0a86 0x11942268581096e 0x129c0c883b108be 0xd414a87b4806b)))))))) (q (q (q (q (q (q (q (w 0x3a01ac4b7094e 0xda007c48108fe 0x119422f800f006a 0x12c401b400f8962) (w 0x280c10a8218806b 0x1c8201bc79f036a 0x75c0ea809d042a 0xabc0bc817b05a2)) (q (w 0xdc3d589710412 0x1eb43cf85810be2 0x1fd427e8907096e 0x134c4b2842f118a) (w 0x1e645a1899f09b6 0x169401a84fd0f6a 0x12dc3d284b70b7a 0x1d8411d4037894e))) (q (q (w 0x19743cf82a10a5e 0x1464cf84d309b6 0x27625384b70f49 0x1dd406bc3cf07d1) (w 0xc7410480e303d2 0x14418587ab070a 0x5b41ff814b12ca 0x1eb43c9879d0522)) (q (w 0xec4006899f099e 0x16940078581096e 0x2745a180370b82 0x12dc2de87b5006a) (w 0x221c02c8156806f 0x14401087b480a3 0x11ec0f1812e80a3 0x187c3d287ab09fa)))) (q (q (q (w 0x14432e852f14de 0x30c5da82b5099e 0x12dc17782a1123e 0xd43cf800f094e) (w 0x14fc2918639068e 0xdc2a1817b0c9a 0x1ed2028c5810762 0x5ac14e81dd04aa)) (q (w 0x1e643d5802109fa 0x133c3cf87a50f5a 0x17c448f80c3176a 0x18e41a38035094e) (w 0x150c0bd864d0a7e 0x1442c083b1006e 0x104c2ac4059896e 0x203443e81b503ae))) (q (q (w 0x133c0728bd2813b 0x1ed43d68b430096 0x16404e802109fa 0x150c291817b00a2) (w 0x193401b853f068e 0x129c2c084b70762 0x150a007c035001e 0xdc4129403593c2)) (q (w 0x122400788ee806f 0x12e2ea8908801f 0x12a028c4b70f65 0xc34151404b89fa) (w 0x2761a68a3480b3 0x38e03d80e10259 0x692097c2131305 0x55e2ea857b177e))))) (q (q (q (q (w 0x72a0b6c4ed06cd 0x1a7c38a86130e76 0x10446d4179956a 0x2d0c06a4191931a) (w 0x7764da82c68397 0x58a0f4c4af0f31 0x31c1e242098cd2 0x7a4198880c8427)) (q (w 0x137c15e88188433 0x7a42808219101e 0x12c421541e985ea 0x7a210cc4ab0976) (w 0x110402f423785d2 0x1c341a480ec80bf 0x14058851f11b6 0x296434740058542))) (q (q (w 0x81c4c640ed8d1a 0x140c21e420786a2 0x1e8a11dc42d0bba 0x28bc30142538002) (w 0x2c8a12ac7b10f02 0xd2c11c42738ba6 0xd4429783f284fb 0x1e24003878a852b)) (q (w 0xaf64a087a48577 0x53c0fe42e98cae 0xbd627f837885df 0xbd412382670635) (w 0x884296801f0f16 0x1e7c4b1899f0f8a 0x132c2d9839910fe 0xb7c004887b06b6)))) (q (q (q (w 0xc6e25b886685eb 0x7c3c542f585ea 0x1674267851908ae 0x243f480d90146) (w 0x221c048888305be 0xbfa198c7c505ea 0x2c040e885ab0642 0x7c394878b04e2)) (q (w 0x13ec08883a315b6 0x5ec09884cf0246 0xa7c0f4859d1476 0x85c051821f10ce) (w 0x13fc4d7817701b2 0x220c0ad833109f2 0x221c17683390122 0x1fa443f879f05ea))) (q (q (w 0xd6c16f800910f6 0x7e40f4401f8722 0x28e28282be8123 0x44617683390585) (w 0x7a098c19903d1 0x1414158401f895e 0xab4160419981b2 0xb140ce41f9819e)) (q (w 0x1e7c2908246833b 0x1f6358807c842f 0xb7c06782ad0221 0x91e0d0853c8223) (w 0xe3c1c482ab060d 0xb7c0ad81990596 0x33e06784108333 0xb7c24b81770a1d)))))) (q (q (q (q (q (w 0x5441f54271803e 0x3dc1d942c185be 0xb7c0a8837f058b 0x4602886885eb) (w 0xdac52e83850686 0x149c08880cf0166 0xac400f815105ea 0xa2a067c3bb05be)) (q (w 0xe2417686bb03ca 0x182088c15105be 0x82c14586bb000e 0xe2400f84b70222) (w 0xffc3ea815105be 0xb7c067819d048e 0x18615881730776 0x1aec145830302c5))) (q (q (w 0x91c1ff87d50712 0xeec16f8151033a 0x18413882b102e6 0xb04050818c819f) (w 0x18616f8061019e 0x28631186370585 0x28ec21185670111 0x8142c381230062)) (q (w 0xb7c0cc8471060a 0x1aea067c15b0562 0x1f0a088c0cf097a 0xb7c088800702ee) (w 0x86c00f4007803e 0x33c35b84b30223 0x37c0884007800e 0x182067c2df05ce)))) (q (q (q (w 0x1e00384bb097a 0x23141a183ab0709 0xa4425b87c309b2 0x7c24b89af05be) (w 0x1c25e80610f8e 0x2974005810c81bf 0xb7c14582ab0596 0x2e0b9801f092e)) (q (w 0x56c0058aaf0709 0xac406f865d05be 0x12f403087c7135e 0x2e00f8497000e) (w 0x2cc06a84b7023d 0x2e003801f0016 0x19c23882ab019d 0x1c00581650d72))) (q (q (w 0x141416f82b102e6 0x1940f4400781b2 0x7e0fa81e88017 0x2c6a030c7c103d1) (w 0x60c15087190e92 0x19e077898c80cb 0x8ba059c2f91569 0x254440a80cf886e)) (q (w 0x16b453340df8c2e 0x20e013808281df 0x47e46d81118322 0x7a2091c13f0f4d) (w 0x3542bf41638b1e 0x5ce23c839c82cb 0x5d2091c1230f01 0x29a406a4175801a))))) (q (q (q (q (w 0x6662ef81b8831b 0x2aea0cec59712e1 0x176c00a41b98b2a 0x7960a58228802b) (w 0x5a20fac3bd0475 0xa0c0f441698302 0x81614281e88303 0x7a2105c28703d1)) (q (w 0x9dc0f441938326 0x8a614781e88437 0x7a211dc29103d1 0x15cc0f442478b06) (w 0x9de2c481e884e3 0x7a2141c57703d1 0xb740f442858afa 0xa3e14981e8850f))) (q (q (w 0x7a213dc27b03d1 0x1cc0f4427984f2 0x1de03b81e880e7 0x7a203cc07903d1) (w 0x1a40f4406d80da 0x65e0cb81e880d3 0x7a20dfc1bf03d1 0x70c0f441c18382)) (q (w 0x6560ca81e88387 0x7a20cdc19b03d1 0xb8c0f4407180e2 0x7c60f881e88523) (w 0x7a20f7c1ef03d1 0x7cc0f441f783ee 0x71e0e681c683d3 0xbda0d1c1cd0345)))) (q (q (q (w 0x73414c41f3839a 0xa4e54c856e839b 0x68a14cc3ff03c9 0x68e2a2853f045a) (w 0xe92116c34312a9 0x8fc06f40b5816a 0x164c16a82d9054e 0x37e32e834b102a)) (q (w 0x10ea153c25d0599 0xe1a158c6670672 0xd5c13542c1850e 0x1c0c001818e84d7) (w 0xc4c36786cb01e2 0xadc15c82a5061a 0xb4c00982d50376 0x11c05440038542))) (q (q (w 0xc42a34047815a 0x39405140a9884a 0x1ed401087a28147 0xb2e005837e815b) (w 0x3ca0c7c027031d 0x70c2b240f781ee 0x66c1db42cd879e 0xafa0cdc2710a52)) (q (w 0x24206ec0dd032e 0x447e420b8416 0x98a16ec4bd1126 0xd942368af100ce) (w 0xd2415080990322 0x2bf411f899880cf 0xa448f426384ba 0xc440b4402b8056))))))) (q (q (q (q (q (q (w 0xa8a16fc91f12c2 0x8dc46f42a38622 0x64c04842e38476 0x1260df8049041e) (w 0x15b42de835302e9 0x1240f841758206 0x17240ca85408093 0x1b41bf41958c8e)) (q (w 0x21e2005c00b03e3 0x85407c42dd85ba 0xa7c0cb82c681f3 0x3fc16a80d106fe) (w 0x242173c48501d6 0xca413d804903e2 0x7e412380d90676 0x126098829106d6))) (q (q (w 0x62004c2910011 0x11c0558081011e 0x23e0498018808f 0x7c61508b9304a1) (w 0xdf40d785151725 0xe5401382a1009e 0x64c105404f87ee 0xe8431d81dc835f)) (q (w 0x7761b585430a82 0x27141ef41f98b4a 0xe8401a420b89b2 0x8a45d34035938e) (w 0x7e618581f88453 0x232a128c2dd0f4d 0x15042a285a50742 0x9c4294813106d6)))) (q (q (q (w 0x9ec0e081f684e3 0x120c36f427b8506 0x1401380cb023e 0x2544f140058312) (w 0x2560d581c313b2 0x14c2065c15915d1 0x1c6208fc3110cc2 0x1e7c05e86c70666)) (q (w 0x7540bd832882b3 0x9360d5824d041e 0x25ec2dd876d14a5 0x17ec2fc844f0442) (w 0x38450282c685eb 0xbde06884be81c3 0x192112c2a90449 0x20c033834507b6))) (q (q (w 0xc541ac8027016a 0xc8c0fd83f7072a 0x73c33c40278542 0xb5a032c4d91712) (w 0x2e22033c2a90162 0xc8a05ac20b0052 0x88433941cf8542 0x36416342d78cee)) (q (w 0x75414f817b0f4a 0x1ea214fc1b505a6 0x122c22d42c7800e 0x1d4c3b4806506c6) (w 0x1364546871d0d96 0x1364545826d04b2 0x324058849c80cb 0xd841b1820b016a))))) (q (q (q (q (w 0x16cc370875308b6 0x19454687190e3a 0x19ac3aa826d04b2 0x20f2032c4d91516) (w 0x1ac417140b5858e 0x247c0ef89608417 0x2d5c04780aa84b3 0x544164408f8292)) (q (w 0x62055c00d046e 0x2d5c047826d88c6 0x165c40a428f851e 0xfb435242c78b36) (w 0xac36242c986a2 0x2f1c00986e70926 0x2f4150879f0322 0x56c11b83848057))) (q (q (w 0x2ce05981a885a7 0x89a171c3970869 0x5c41a580990322 0xadc10082b8844f) (w 0xbe625787b28403 0xf9a147c149051d 0x6217ec5c705fa 0xc0e2de83d305e2)) (q (w 0x402074c11901d1 0x34132814b07fe 0xc164a187a28203 0xc1e0a583550715) (w 0x99419c82990201 0x139400c4265801a 0xc6438c429989de 0x3410743238622)))) (q (q (q (w 0xcc600683fe841f 0xc92199c00d0ab5 0x341444325801a 0xd1600683e48513) (w 0xcea145c00d0515 0x34043433b801a 0x57e006815e810f 0x92081c00d0205)) (q (w 0x3403e4025801a 0xd1e00684c680fb 0x2fa0f2c00d03c9 0x3402440bf801a) (w 0x5d600681748093 0xe22006c00d0499 0x9fc107424d8662 0x52c0c0824c84ff))) (q (q (w 0x12b417c424d8666 0x2b6c50b80ee85f3 0x140c48240ef89f2 0x14428743498bb2) (w 0xc921a6c2f91176 0x936199824d0436 0x1254092833511a1 0x49608c8481063a)) (q (w 0x43a192c2f91741 0x172404443338016 0x136447540898b8e 0xd3432e86770f66) (w 0x3e607c81a8866b 0x66c01981d30299 0x5c4754033825a 0x22c442f842f0e32)))))) (q (q (q (q (q (w 0x1ecc19282f9110a 0xcd41a683190622 0x5362788086802f 0x24ea00bc0170989) (w 0x12e02581b705a2 0x5a0dbc97b054d 0x12d400b42a78972 0xcd62308018864b)) (q (w 0x35443b88eb0855 0xc9400b82f905d2 0x1c4034837e864b 0x4e609c820e80e3) (w 0xaf400b87ef04d5 0xc9619282f904a2 0x1ec41a6c4bd002d 0xeb2153c2a7064a))) (q (q (w 0x3c3d443258542 0x94426c896286a7 0x17c4011879d062a 0x23bc06a8017054e) (w 0x5c25c82f9057a 0x6444b94017869a 0x13610e804c854f 0x2bea10ec21507c1)) (q (w 0x13fc34e40ef81de 0x11e445542f98bb2 0x6de0db88e6869b 0x221a1aac21910ed) (w 0xa243c042198432 0xd6600080ac86af 0xd8618c85b512c9 0xd8e2cb87f51119)))) (q (q (q (w 0x2cc21b2c34b0025 0xb52097c313025e 0xa841a781e10222 0x6441b280828223) (w 0xd2c5a983f71306 0x4144cc4365862a 0x1e4a082c65d14ea 0x63c4b04347868e)) (q (w 0x86443c418f9306 0xd561aa88688433 0xa9e1a582a71341 0x66e0cd80d306fd) (w 0x58203bc077051d 0x58615288e715b6 0x158c0d584f50b3d 0x4e2147c34b1342))) (q (q (w 0x10740e08449088e 0x1954294853b07aa 0x9ca09cc3cb050a 0x260c29b821d0a46) (w 0x7f20c4c5ab0312 0x119c19a41c18a1a 0x1124286813a83fb 0xc0a139c3d501f6)) (q (w 0x3a2152c6470316 0x4b40af812900d6 0x70429c80190102 0x52c4c4833903fa) (w 0x55c22982f481d3 0x4a62ea80b304ba 0x8aa0abc16510fd 0x20540bc86a50c26))))) (q (q (q (q (w 0x11a0afc34b058e 0x11e035837f00c6 0xea2035c1fd0512 0x7f40234165881e) (w 0x5e625387a2808f 0x70625587a7059e 0x42a0fec4a70f49 0x2414264814108a2)) (q (w 0x1e7c56d851b0a32 0x42e36586f90e3a 0x14ec12784a10031 0x10c2ae418b8316) (w 0x62c3d5820d0376 0x50427a869b0136 0x122c20687a90c32 0x42c20385b316f2))) (q (q (w 0xd0c37c86f30226 0xac0ac86cb0406 0x7c406380c5040e 0x1eb43cf87930296) (w 0x1e7418883190cba 0x19ac18287a3062a 0x1e9c3d881c103fa 0x257a04dc7a50956)) (q (w 0x1e4c4c480770246 0x1ec404d84ab0f6a 0x171401b41418f4a 0x641c5840b0662) (w 0xce44c4814b049a 0x8ec0b187a50e9a 0x1ed40a0879d0d62 0xde3c987b10136)))) (q (q (q (w 0xda426b825f02c1 0x48c52a834b0056 0x1eb43cf8313061a 0x1dc3c087a3006e) (w 0x1e9c3da84a71312 0x1e943d8809b0956 0x133c1a1802a8283 0x1ac40a582650716)) (q (w 0xc2c0a0879d0476 0x1ed425387a3006e 0x1e4c3d287b10136 0x50625587a4806f) (w 0x1bcc56d81130991 0x80c2d6871d02ce 0x267c10382f9017a 0x197426c811f0a5e))) (q (q (w 0x4e20b0c7ad0f3e 0xa1429481950662 0x1c41f441398296 0x1a4c252841901fa) (w 0x18cc3128639038a 0x26245f38019083a 0x3f61e58655050a 0x62e34d834115b5)) (q (w 0x62c28c84eb0a35 0x1c7438f86f913fe 0x1e7c1a783510d96 0x263420b88da8317) (w 0x1eb407e84290316 0x4e43d481890672 0x1ed41e5828f0f3a 0x1e9c25387a302c2))))))))) (q (q (q (q (q (q (q (q (w 0x1e9401b85f10282 0x30c05740fd850a 0x107412c86330c4a 0x143448382c917ce) (w 0xce409c80fd09ea 0xf2c147879d0296 0x1ed43d682850caa 0x17c425387a302c2)) (q (w 0x1e9401b81410f4e 0x3f6097815e815f 0x126451482d10419 0x4e62ea87ad0f3e) (w 0x191c5f382fd0031 0x1b2c381818e82bf 0xad2059c5d70166 0x4e4059821d009a))) (q (q (w 0x96406380c50026 0x175417585d701fa 0xa840b080af0f56 0xdc25387a30f5a) (w 0x1e4c0a087a70f4a 0x1362588230806f 0x1e9c01b8497002e 0x1e4c0a5831c815f)) (q (w 0x1e8c19284cf0616 0x744c9816b06fe 0x8bc36683bf085a 0x11448382950f3a) (w 0xa845a183b90a5e 0x1fd435085d3059a 0x197405784fd085e 0x58c2f887ad0f3e)))) (q (q (q (w 0xdc00d87b50a96 0x14942b581b08037 0x2b41a9865d03ea 0x1e7c27e80010f46) (w 0x2bc00d87ab0f5a 0x13200dc017006e 0x1a406b4045892e 0x173c1fe84210336)) (q (w 0x14a41d8864d0a7e 0x2b6142866b0036 0x1e7c27e83490361 0x1ea42d3839b0f5a) (w 0x2bc00d87b1015a 0x5843d140ad806e 0x6c3d880ad0167 0x1fbc3d540ad815e))) (q (q (w 0x1ec405780ad01af 0xdc1ac80370036 0x12ac3d3401b802e 0x1e9c00b804d006f) (w 0x16cc089810a809b 0x129c3d18305018a 0x1c7437a891f06ca 0x19ac08281e106c2)) (q (w 0x1ea40c1804d0f5a 0xd1a056c7a50036 0x314113879d0d62 0x1e8c10980bb123e) (w 0x60c05687b5094e 0x1eb43cf86570f52 0x5c3d287b10036 0x1eac18582a4815b))))) (q (q (q (q (w 0x6c1a5802d0132 0x2fe05f879c815f 0x2b404d87b5015e 0xf2204dc7b10f4a) (w 0x13f460282af1302 0x27cc3d585750002 0x1eb415081fb12fa 0x26c02683590f62)) (q (w 0x94a056c0170036 0x1ec404d80ad06a6 0x129c059409b802e 0x14a056c09b009a) (w 0x115c0ea81db0366 0xe1407c825700a7 0x4c0a58343069e 0x195c05d80ad0f26))) (q (q (w 0x1384185818302e2 0x314113879d009a 0x1e7c3d6821313e6 0x6c00b809b0f4a) (w 0x9ca057c1fd0f46 0x26340aa80ff0686 0x6ac3ce8255038e 0xa3c3c985d30bd2)) (q (w 0x15c41ea853b01f6 0x1341e580af0f52 0x6c04d87a50be2 0x1e7425380e8815f) (w 0x1e4c075834304aa 0xf6c1b985d5005a 0x2b43da80af0f56 0x26c2f8804d0f4a)))) (q (q (q (w 0x29fc0b240ad8036 0x98c5d183230da6 0x1eb442585a707de 0x26c056800106b2) (w 0x4b2057c01b002e 0x14fc0d184210152 0xec4326814b0b9e 0xc2c3d485710a52)) (q (w 0x247c4c180af0186 0x1e8c33585f104c2 0xd643c980270f3a 0x1eb43cf801b0002) (w 0x35c00b809b015a 0x13404d80ad06b2 0x12ec16e401b802e 0x6a026c01b004f))) (q (q (w 0x136026809b895e 0x13a054c4bb0035 0x1341ca83f7000a 0xad404182b6800b) (w 0x1e2c06d814c809f 0x12a444389af0036 0x8fc1b486a5027e 0xc341538233046a)) (q (w 0x259c0c882c7009e 0x13400d88db025e 0xd2c15084890a96 0xd2c2a5879f0472) (w 0x134142834b0022 0x20e150836e809f 0x2b624489010035 0xe141c4823b0d75)))))) (q (q (q (q (q (w 0x20c0ad83430616 0x13f42888657118a 0x2be00d8237002e 0xa0c11d8a070021) (w 0x20c126830b0d76 0x8dc27e85110cae 0x122405787d302a2 0x6c00b8021009a)) (q (w 0x20e2041c04f015a 0x20c027801b095e 0x178c02f89b0809f 0x4942678299133e) (w 0x30431886290c76 0x120425487c50232 0x1b4005807301ea 0x36c11d82830106))) (q (q (w 0x2540fb400b8036 0x6c11b84890016 0x56c027823b0506 0x1f12005c01b009e) (w 0x6c11b824d0952 0x5c32b800b0d76 0x19ac041804d0a22 0x12a4443400b809e)) (q (w 0x2c041801b0416 0x464199405f809e 0x49c00d87c501ea 0x221c27883390066) (w 0x36c11b800b0106 0x12a4027801b02b6 0xcda005c05f0036 0xce00b879f04fa)))) (q (q (q (w 0xa9c12b823f0935 0xac0bd805903d2 0x6ac433855f0026 0xd2c09789670022) (w 0xcc285815708d6 0x13400d8079050a 0x5c150800b0a96 0x2ba019c01b095e)) (q (w 0x5c026804f8002 0x1f1202fc66b0066 0x19ac35d805f049a 0x8b202fc2370cae) (w 0x6ac4c1898d0616 0x8ec04881f702f6 0xa1402f801b046e 0x5c288801b00f2))) (q (q (w 0x80202fc04d0066 0x3ac0a8810f0186 0x4415787c306a2 0xd6c15080d509fa) (w 0x6c03c8285046e 0x55c0058033009a 0x7a036c01700be 0xae41bf817b0386)) (q (w 0x43c08680c3019a 0x1e414282370542 0x9fa039c0330036 0x7c10d81810062) (w 0x27641a181ab05a6 0x3ac08480f511b6 0x1e411b833900e6 0x11540a8806d050a))))) (q (q (q (q (w 0x6c005805f0a16 0x2e00d84af0066 0x22ac41f88a30009 0x105419340058016) (w 0x25944b188c50b2a 0xc61a583150f3e 0x29414986f50479 0xee4483829503c6)) (q (w 0x1fd43cf80050a5e 0x1627e865d0d42 0xdb2019c4b70035 0x231420a84c30a2a) (w 0x1e7c1b3896512c6 0x17e1a5831510fe 0x215c20680010009 0x1974335801709fa))) (q (q (w 0x40188534800b 0x5c0198657000a 0xc62a983dc800b 0xe0a036c34b09fa) (w 0x11ac00b806d0152 0x2c002850b069a 0x13a002c033002e 0x13400280170cd6)) (q (w 0x2ac0258872809b 0x3541aa84fd08aa 0x14026850b069a 0xcc00580170036) (w 0x281a025c05f000b 0x93435d802b0476 0x56c29887c50616 0x20e416e82370732)))) (q (q (q (w 0x6c32b804b028a 0x1432e866b10ce 0x1a9a025c0170066 0x79c5018adb034e) (w 0x258402c814309ae 0x253c00980030056 0x4bc43f88670f3e 0x64443e82a105d6)) (q (w 0x2c01980050696 0x234a001c01b004e 0x8a410682bb08ae 0x4c087834301d6) (w 0xce406180c5018e 0x21fc433879f04b2 0xa8417582370432 0x17542eb815100f2))) (q (q (w 0x6c22a80ab1106 0x21f4025850b08d6 0xcc00280030016 0x2aa445040038136) (w 0x1372002c0031156 0xc002834d1552 0x247a002c09b002e 0xee40b48983080a)) (q (w 0x55c0fd84fd120e 0x5c415080170136 0x444151400b8006 0x128c1df81b0804f) (w 0x1b1c4ac82d106ee 0x9c1dc871905be 0x5c460284fd06c6 0x7ec28881cf0f3e))))))) (q (q (q (q (q (q (w 0x212013c0030542 0xb42af817302f6 0x12e04d88670006 0xd341b983431101) (w 0x544358810302ea 0xc00d804b08d6 0x26c2858455002e 0x2b145fe832c8097)) (q (w 0x94158811b0446 0x56c3a686b103ca 0xc2c009846b0686 0x60c27089f30abe) (w 0x220c025800509ba 0x5c001801b10ce 0xcc04d850b08aa 0x8bc219896c800b))) (q (q (w 0xd2c48386a5119a 0x2c27e812f005a 0xc0b880050002 0x5c04d801b05ba) (w 0xf441598184800b 0x6f40ac89d9007a 0x27e40b88963017a 0x21fc43384d9023e)) (q (w 0xb7400281cf0f3e 0xc04d80330036 0xb40008026805b 0x26c00d82dd000a) (w 0x6da002c0a9002e 0x92c015830d09ae 0xd2c02e8099129e 0x14001879f025e)))) (q (q (q (w 0x219c43f801b05ba 0x14a016c09b0066 0x77c0d480f9042a 0xe2025c0050006) (w 0xdfc5298119142e 0xed438f803b0742 0x5ec0be809f0a8a 0x14a42b8804b1306)) (q (w 0x9640b980c3018a 0x143cf89070872 0x219c4fc887f05ba 0x6c0a8800302e2) (w 0x11ac19c864708aa 0xcc04d850b005a 0x964062804a8073 0x27e443f801b05ba))) (q (q (w 0x26c019817110ce 0xb8a01dc02d0006 0x4a40c8802b09ae 0xec0ff834f0cca) (w 0x21fc00282a10f3e 0xb4001886713f2 0x137401c84f909fe 0xb7400b80330a16)) (q (w 0x5ba015c01b0136 0x2e043808a170116 0xd3c34d871d0e3e 0x25844c1801302fa) (w 0xe427f84f90056 0x6c16e80050f3e 0xc0b8886710fe 0x26c28584dd005a))))) (q (q (q (q (w 0x12a015c0170066 0x27cc0628013069e 0xb74016802b09c2 0x219c4fc887f0036) (w 0xc04d803302e2 0x16b410b8b388027 0x1c7c4cf80ef073e 0x136408f835f0e3a)) (q (w 0x5c400981cf0cba 0xc3cf887f10ce 0xcc00d82dd000a 0x264448f40138136) (w 0x2c0b4826f044e 0x13f401389070772 0x4c000886f02e2 0xc00d879f05ba))) (q (q (w 0x1400b809b0066 0x1afc22540018152 0x22fa001c0010a22 0xa002c001067e) (w 0xa1c05140038cae 0x18f407080888017 0x2ed40968005008e 0x52c1fc81d30702)) (q (w 0x5dc072844b01a6 0xce41d8836b09e2 0x3c3e280030002 0xe1d78021094e) (w 0x129c00184b110f1 0x112a001c3af0042 0xc02840058002 0x243d24003896a)))) (q (q (q (w 0x402440098002 0x5e5a1879c8027 0xc2c2d2847d0a81 0x7f45a183928037) (w 0x9e00184b70f3a 0xae000800703f9 0x95c08d8b0106ad 0x134c1c5812702ce)) (q (w 0x394282814b099e 0x1aec4838343007e 0x13f4602842f05f2 0x19743cf866b0a22) (w 0x1c3d8879306b6 0x3c1c9802d8002 0xc01380070056 0x6b444d40038002))) (q (q (w 0x2a007c2d905aa 0x12d4001400b8002 0xdac5b581dc8007 0x100c319833f0002) (w 0x267a013c0010b7a 0x110c182803503f2 0xc14887a3004e 0xae00082470262)) (q (w 0x4c4201833f08f9 0xd2019c001048e 0x1e8c182899f0036 0x4c4001836b0026) (w 0xac0198443048e 0x9e409a401b8002 0x57c023850d0126 0x2624242814905ce)))))) (q (q (q (q (q (w 0x413b836b067e 0x1eaa015c34b06b6 0x110c1828271168e 0x1e4c02a87810056) (w 0xae3d187b10696 0x6c01584af0011 0x2600080030012 0xf0c07886ed0e81)) (q (w 0x17742a682a9151e 0xdd40f6896705b2 0xa0200dc34b036a 0x53c04380cb04da) (w 0xae000833f01b2 0x244a019c001043d 0x110c35e84d909c6 0xfec05c40358a22))) (q (q (w 0x2b94037834d09ea 0x95c03d817b01ea 0x23c02b80930652 0x1fc1788ac5041e) (w 0x19ac1b580d9084e 0x11bc140833f0b7a 0x43e2814f00ea 0xd2c2c0846f006a)) (q (w 0xd6c00481870f16 0x12bc442800310ce 0x45c286806e8073 0x57c07f808d00c6) (w 0x26240a4833f06fe 0x9c0d080010a12 0xd6c2c0846f006a 0xc3d187930696)))) (q (q (q (w 0x7cc0c387810002 0xd6c00480390f4a 0xc3c27c8014804f 0x258c4cf88c51226) (w 0x12bc3d883050696 0xd6001879f0886 0x92407f80630799 0xbdc19e81cd048a)) (q (w 0x14244c4833f008e 0xda43c9813d0246 0x7cc3d8826f0696 0x1afc0048035095e) (w 0x4288835b004e 0x244c5468014806b 0x73200ac4d9133e 0x45c1e381210612))) (q (q (w 0x163421385a104d2 0xbcc07a80150a16 0xa7c43e85290ae2 0x2cc44a780750616) (w 0x1f1409e813f0f16 0x220c137834b06d2 0xdac01a87a510ce 0xc35f80090f3e)) (q (w 0x4288835b004e 0xe340da81a48013 0x25c00c40278baa 0x4dc09d8407023a) (w 0x253c07f84f50372 0x5741bf88c51566 0x88432e814b090a 0x67c0d083310002))))) (q (q (q (q (w 0x1e4c18585a503ba 0xc143ce8531133e 0x197425787a30f5a 0x17c4001852b0886) (w 0x2fa01ac0010b02 0xd63cf8035095e 0x43d280071071 0xee00484af0073)) (q (w 0x144435d824d0f25 0x83c0df801e8093 0x654179807106fe 0x9d423e82ad0556) (w 0xdac13b80490672 0xd41f880010262 0xec004879d0072 0x11144a7401f8002))) (q (q (w 0x85c246802905b6 0xbe416b85ad051a 0x110c182865d133e 0xc3d187ad0a56) (w 0x144c5e140298002 0x1262ea843909fe 0xcc40e3814b01cd 0x111c2f484490f26)) (q (w 0x14ec07d83d50b42 0x1243d585290ae2 0x1e7c29584d109ae 0x19ac3d880030f46) (w 0x19c36240498002 0xf0c247873b12b2 0x155c27f80430c32 0x6d421c811508b2)))) (q (q (q (w 0x55407340438baa 0x1e4c1988255038e 0x174c22385e90892 0x14ec07d83d50b42) (w 0x10c3d585290ae2 0x1e743cf80290092 0x1e8c01c80350f62 0xec00f80010006)) (q (w 0x1c42340098012 0x442a4401f8f66 0x1604014c34b053a 0xc24b8b430a16) (w 0x142a009c0090026 0x4c424b8003043e 0xd65a180010522 0x2cec2a485710051))) (q (q (w 0xc5a1850b0602 0x4c01a84fd092e 0x2d0c1ac40138012 0x4e0048013006b) (w 0xc00981cb10e9 0x1c19b40138012 0x94c0008003092e 0x7c00980090006)) (q (w 0x822004c0010026 0x121402340138002 0x4c14480011312 0xc27b401f82aa) (w 0x12f40e5879c8077 0x2432b84ad057a 0x10e004803b0046 0x35201dc03b0011)))))))) (q (q (q (q (q (q (q (w 0x195c25682bd0fde 0x10c004803b04d6 0xee06a82e88013 0x23f2021c0010a09) (w 0xe00187a30012 0xafa024c0010585 0x4072404b8002 0x13e00080c8809b)) (q (w 0xbb2029c0010641 0x419740578002 0x17600082aa80b3 0xfc202fc001067d) (w 0x419e40638002 0x1b6000848480cf 0xd12037c0010aa1 0x418f40738002))) (q (q (w 0x20e000815280f7 0x28aa042c0010b31 0x419d40898002 0x23600085088117) (w 0xfa048c0010a4d 0x403e403f8002 0x24e000817680fb 0x34204ac00101b1)) (q (w 0x407140978002 0x1e00080068133 0xa1a04dc0010521 0x4050409f8002) (w 0x28e00081968143 0x372054c0010325 0x416040ab8002 0x2be00081ae815b)))) (q (q (q (w 0xa7a059c0010169 0x400640b58002 0x60008064801b 0x12ec00484af04a1) (w 0xde004803700cb 0x19401b812b0f49 0x33a001c0030012 0x2314489830f062e)) (q (w 0x10c02440098422 0x1a3c0448a64806f 0x17c32d861511ae 0x19625787a28093) (w 0x19205dc2cb021d 0xc6c3d24065894e 0x14221406580ca 0x2f62578792800b))) (q (q (w 0x13a05fc19d0bad 0x37c37283a70162 0x85c50183f5091a 0x244c2d98ab3051a) (w 0x19745e28673151a 0x253c2448443060a 0xc16387a90696 0x2a441d18a7c809f)) (q (w 0x7a43d5817b1596 0x2acc0d585d305c2 0x1ec33282fb0bae 0xd9c0b6825714be) (w 0x1c403b812306d2 0x1ec41a5894f02c6 0x262400187a900da 0x1e7c257804f0cd6))))) (q (q (q (q (w 0x13e03280bd058e 0xb640ec803d0111 0x2acc14681ad1322 0x2f1433980010012) (w 0xd2c163865d09b2 0x29c1bf40018036 0x2f9c23480810132 0x26240a48ab70032)) (q (w 0x1e043d5806d00be 0x422184af0f62 0x2f43cf81870036 0x1e9a004c04f00ca) (w 0x260048019895e 0x9e40768669041d 0x11c0018057040a 0x262402f814900da))) (q (q (w 0x914429403d8f26 0xf2c03380ed039a 0xc02f8057008e 0xf401381f30f56) (w 0x1b40a484431312 0x12bc3c98781002a 0x1afc1a58055129e 0x1943cf80090be2)) (q (w 0x135c2a740098032 0x28405480ec802b 0x17c04a809b0066 0x12bc3ce40198006) (w 0xac35f81ea804f 0xae001805f012a 0x2ea004c009004d 0x17c04680ab01ea)))) (q (q (q (w 0x902013c0950136 0x14c418580790156 0x51c013850b0cba 0x26c3e28489012a) (w 0x474134402790f2 0x133c05c81270196 0x12443e848f0d7e 0x6ac0da82970112)) (q (w 0x25d41ee86130082 0x21ec1a586a1119a 0x9c0c3878b029e 0x21e441c87c50912) (w 0x243d2809500ca 0xce001805f00ae 0x9bc03d801b017d 0xda421f816d002a))) (q (q (w 0x253c43f884d06ce 0x56001887b0696 0xbbc13484f30055 0x9a200dc14f005e) (w 0x21c05c84f309ce 0x11bc03f8281001a 0xcac29c400d80ae 0x1afc44181eb16aa)) (q (w 0x20e405a887d001a 0x36001805f00ae 0xa0404784e7010d 0x95c137888308de) (w 0x6cc0418a768057 0x2c6416c801d0552 0x761a580eb01ee 0x1d4015800d0035)))))) (q (q (q (q (q (w 0x7404a814f1072 0x13fc00a85150a2e 0xd2c221803309ea 0x9c0c3878b10f6) (w 0x21e441c87c50912 0x243d2887f00ca 0x274c000400d8006 0x1e94013800d09b2)) (q (w 0x19441c887b109a 0x6001800910f2 0x10c0a583310709 0x3604f80608013) (w 0x27c0c080a903dd 0x8ec35880ac802b 0x28c025401b8672 0x6fc006401d86fe))) (q (q (w 0x25c00e402780d2 0x76048801c8057 0xbe02c804d006d 0xce000800702f1) (w 0x8ec0b180af0011 0x1b412680710d76 0x70c0064037813e 0x54004400d80d2)) (q (w 0x17ec51482570356 0x1ec43c085d508ae 0x4c03e807100d6 0x1c0a5806d1312) (w 0xc1ad80b3013e 0x2600387930f56 0xcc40548085015d 0x27c003801b001a)))) (q (q (q (w 0x36142833900ae 0x70c2e9841f03ed 0x115c0158285059a 0x1b400f80710f02) (w 0x343d88339013e 0x1c3c98009000e 0x40038793006e 0x3600387a68013)) (q (w 0x1b1a004c0090002 0x297c390825b00b6 0x99c0de81d503ae 0xe9c299852d044a) (w 0x274416b8217091a 0xc1432e85b3133e 0x1eb43cf84890886 0xc1ad80b3000e))) (q (q (w 0x19fc22f8474802b 0x1cc5c583430cb6 0x4041458025060e 0x15c00386b10e9a) (w 0x6e009814b0672 0x3c02980b705fd 0xfd43a286f70e56 0x16a40c5894f03a2)) (q (w 0x12442ed85d90b56 0x1ec4035878104aa 0x2cc3d6879f0036 0x4c0a5866b06b6) (w 0x262400180070f26 0x54003879300da 0xcc0048001001a 0x6000835b0072))))) (q (q (q (q (w 0x2a402e8027041d 0x2c021802f003a 0x20f2004c09f009a 0x2005c00309d2) (w 0xba4000400d895a 0x2d0c2214001801a 0xc44f883d06ba 0x18c01a87b2801b)) (q (w 0x4049800f8136 0x11ac1a580308027 0x5600084fd092e 0x200dc4430026) (w 0x29401f401d9686 0x24140cc834f0536 0x1e7c00084fd118a 0x3400d801d0a4a))) (q (q (w 0xa0c008400d8002 0x125c235886d0696 0x110c00680130002 0x22e2008c00101aa) (w 0x422180110602 0x43c05180f28023 0x25422e808b058a 0x1e413d87bf00f2)) (q (w 0x4e0008b43107e 0x5c0098b431089 0x34000800f0022 0x1e8a007c4b5001b) (w 0x458b84bd0396 0x36006800f0023 0x4221802100a1 0xa42ba834c801f)))) (q (q (q (w 0x125c2858873002a 0x3c41b8875001a 0x4ca006c00101aa 0x4e006800f803a) (w 0x34009801d0a69 0x12d4006c001092e 0x125c01d84f68027 0x4c0068001003a)) (q (w 0x1eca006c00d162e 0x34009c00706b2 0x240e440158002 0x1e7c1f14009801a) (w 0x11cc17240178486 0x5c21483c11716 0x103421884cf09a6 0x52c021804d007e))) (q (q (w 0x231448287930486 0xd6c27e80b30f5a 0x164000800d000e 0xc00480150cba) (w 0x1c12987b28013 0x8c00680010012 0x1afc0024009801a 0x1d42002c0090be2)) (q (w 0x141c00c817f00f6 0x2a7c48a894f0c26 0xd2c1ac809d0496 0x21d4285886b10de) (w 0x125c3cf8005106e 0x242f886bf09fa 0xc00080d500de 0x20da006c00f000b))))))) (q (q (w 0x634005400f9686 0x3433584fd001e 0x160048001000a 0x44002400b896a) (w 0x400980058016 0xb2005c489020e 0x24002800b0be2 0x1e8a005c4b50002)) (q (w 0x1c1ad80b3031a 0x24002800b0006 0x125c12840038002 0x12ac000c0010006) (w 0xe00085110722 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,224),(1,86),(34,123705259663447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (w 0x2002c0450001 0xc00280078976 0xc00387b28007 0x10972) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h27 h28 h44 h52 h58 h59 h63 h64 h78 h91 h100 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2676025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4013,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1053 21),(R u101 Z1898 101),Z2900⟩,⟨⟨(R u78 Z288 78),Z4128,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1218,(R u121 Z2100 121),Z3196⟩,⟨(R Z561 u91 91),(R u85 Z1475 85),(R u63 Z2394 63),Z3473⟩,⟨Z897,Z1650,(R u100 Z2685 100),(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4039,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1085 21),(R u101 Z1939 101),(R u121 Z2930 121)⟩,⟨⟨(R Z376 u136 136),Z4146,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z710 78),(R Z1526 u14 14),Z2485,Z3545⟩,⟨Z929,Z1712,(R u101 (R u85 Z2745 85) 101),(R Z3927 u12 12)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4073,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1143 21),(R u101 Z1987 101),(R u121 Z2973 121)⟩,⟨Z455,Z1336,Z2276,Z3317⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R u78 Z1546 78),Z2589,Z3651⟩,⟨Z969,Z1785,Z2792,(R Z3968 u15 15)⟩⟩,⟨⟨⟨Z172,Z4098,Z172,Z172⟩,Z1191,(R u100 Z2044 100),(R u57 Z3112 57)⟩,⟨(R u78 Z502 78),Z1433,(R Z2353 u14 14),Z3415⟩,⟨(R u78 Z819 78),Z1614,Z2641,Z3767⟩,⟨Z1021,(R u108 (R u100 Z1858 100) 108),Z2829,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4021,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1068 85),(R u37 Z1906 37),Z2907⟩,⟨⟨(R Z296 u69 69),Z4133,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1222,Z2117,Z3202⟩,⟨(R u108 Z595 108),Z1496,Z2417,Z3495⟩,⟨Z901,Z1655,(R u100 Z2689 100),Z3907⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4043,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1107 85),Z1958,(R u121 Z2934 121)⟩,⟨⟨Z403,Z4151,Z403,Z403⟩,(R u57 (R u27 Z1251 27) 57),(R u108 Z2253 108),Z3301⟩,⟨(R u78 Z721 78),(R u78 Z1532 78),(R u121 Z2516 121),Z3603⟩,⟨Z934,(R Z1734 u36 36),Z2765,(R Z3932 u12 12)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4077,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),(R u101 Z2000 101),(R u121 Z2978 121)⟩,⟨(R (R Z480 u12 12) u14 14),Z1340,(R Z2299 u173 173),Z3322⟩,⟨(R u78 Z805 78),(R u27 Z1558 27),Z2593,Z3666⟩,⟨(R Z984 u91 91),(R u100 Z1798 100),Z2797,(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4115,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1196,Z2053,(R u121 Z3138 121)⟩,⟨Z509,Z1437,Z2367,Z3427⟩,⟨Z830,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2645,Z3810⟩,⟨Z1029,(R u100 Z1867 100),Z2851,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u37 Z1911 37),Z2911⟩,⟨⟨Z334,Z4137,Z334,Z334⟩,Z1226,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3208⟩,⟨Z618,Z1507,Z2435,Z3505⟩,⟨Z908,(R u37 (R u1 Z1666 1) 37),(R u100 Z2693 100),Z3915⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4047,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z408 1),Z4156,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1288,(R u108 (R u100 Z2260 100) 108),Z3305⟩,⟨Z767,(R u78 Z1538 78),Z2551,Z3635⟩,⟨Z943,(R u100 Z1752 100),Z2769,(R Z3936 u12 12)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4085,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),Z2020,(R u121 Z2982 121)⟩,⟨(R u78 Z491 78),(R u27 Z1358 27),Z2330,Z3327⟩,⟨Z809,(R u63 (R u27 Z1571 27) 63),Z2610,Z3690⟩,⟨Z992,Z1808,Z2804,(R Z3978 u15 15)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4119,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1201,Z2057,Z3178⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1441 u91 91),(R u78 Z2374 78),Z3443⟩,⟨(R u21 (R u1 Z849 1) 21),Z1639,(R u100 Z2676 100),Z3820⟩,⟨Z1037,(R u37 Z1880 37),Z2859,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨⟨(R Z349 u69 69),Z4142,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1230,Z2183,(R u63 Z3227 63)⟩,⟨(R u78 Z645 78),Z1518,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3521⟩,⟨Z924,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),(R Z3922 u12 12)⟩⟩,⟨⟨⟨Z87,Z4069,Z87,Z87⟩,(R u21 Z1133 21),(R u37 Z1973 37),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z420 1),Z4162,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 (R u100 Z2266 100) 108),Z3310⟩,⟨Z774,(R u78 Z1542 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3642⟩,⟨(R u27 Z954 27),Z1763,Z2777,(R Z3962 u15 15)⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,Z1187,(R Z2033 u36 36),Z3100⟩,⟨(R u78 Z497 78),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2341,Z3357⟩,⟨(R u78 Z814 78),(R (R Z1605 u91 91) u127 127),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3749⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u108 (R u100 Z1849 100) 108),(R u63 Z2814 63),Z3983⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4124,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1214,(R u57 Z2074 57),(R (R Z3182 u64 64) u190 190)⟩,⟨Z545,(R u21 Z1449 21),(R u63 Z2385 63),Z3469⟩,⟨(R u85 (R u65 Z875 65) 85),Z1645,(R u100 Z2681 100),Z3825⟩,⟨Z1041,(R u101 Z1890 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4014,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),Z2903⟩,⟨⟨(R u78 Z290 78),Z4129,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1219,(R u121 Z2102 121),Z3197⟩,⟨(R Z563 u91 91),(R u85 Z1482 85),(R u63 Z2399 63),Z3488⟩,⟨Z898,Z1651,Z2686,Z3898⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4040,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u121 Z2931 121)⟩,⟨⟨(R Z377 u136 136),Z4148,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u63 Z3235 63) u64 64) u191 191)⟩,⟨(R u78 Z718 78),Z1527,Z2488,Z3548⟩,⟨Z930,Z1729,(R u101 (R u85 Z2746 85) 101),(R Z3929 u12 12)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4074,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R u121 Z2974 121)⟩,⟨Z459,Z1337,(R u37 Z2278 37),Z3318⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1553,Z2590,Z3661⟩,⟨Z972,(R Z1787 u36 36),Z2793,(R Z3970 u15 15)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4099,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1193,Z2047,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u78 Z503 78),Z1434,(R Z2354 u14 14),Z3418⟩,⟨Z820,Z1620,Z2642,Z3769⟩,⟨Z1022,(R u108 (R u100 Z1859 100) 108),Z2838,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4023,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1069 85),(R u37 Z1907 37),Z2908⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4134,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1223,Z2135,Z3205⟩,⟨(R u108 Z601 108),Z1500,Z2421,Z3496⟩,⟨Z903,Z1656,(R u100 Z2690 100),Z3908⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4044,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R u121 Z2935 121)⟩,⟨⟨Z404,Z4152,Z404,Z404⟩,(R u121 Z1268 121),(R u108 (R u100 Z2254 100) 108),Z3302⟩,⟨(R u78 Z722 78),Z1533,Z2541,Z3604⟩,⟨Z936,(R Z1735 u36 36),Z2766,(R Z3933 u12 12)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1159 85),Z2009,(R u121 Z2979 121)⟩,⟨(R (R Z481 u12 12) u14 14),(R u27 Z1352 27),(R u101 Z2317 101),Z3323⟩,⟨(R u78 Z806 78),(R u63 (R u27 Z1560 27) 63),Z2594,Z3668⟩,⟨Z985,(R u100 Z1799 100),Z2799,(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4116,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1197,(R u100 Z2054 100),Z3158⟩,⟨Z512,Z1438,Z2369,Z3428⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2646,Z3813⟩,⟨Z1030,(R u37 Z1873 37),(R Z2853 u127 127),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1077 21),(R u37 Z1912 37),(R u57 Z2923 57)⟩,⟨⟨Z335,Z4138,Z335,Z335⟩,Z1227,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3209⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1511,Z2437,Z3506⟩,⟨Z920,(R u37 (R u1 Z1672 1) 37),Z2700,(R (R Z3919 u12 12) u15 15)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4048,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z414 1),Z4157,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1305,(R u108 Z2262 108),Z3306⟩,⟨Z771,Z1539,Z2560,Z3637⟩,⟨(R u27 Z944 27),(R u100 Z1753 100),Z2770,(R Z3937 u12 12)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4086,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),Z2025,(R u121 Z3027 121)⟩,⟨(R u78 Z492 78),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2332,Z3328⟩,⟨Z810,Z1582,Z2613,Z3694⟩,⟨(R (R Z1010 u28 28) u148 148),Z1810,Z2806,(R Z3979 u15 15)⟩⟩,⟨⟨⟨Z184,Z4120,Z184,Z184⟩,Z1202,Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z539,(R Z1442 u91 91),(R u78 Z2375 78),Z3446⟩,⟨(R u85 (R u65 Z862 65) 85),Z1640,Z2677,Z3821⟩,⟨Z1038,(R u37 Z1885 37),Z2863,Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4032,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1082 21),(R u101 Z1936 101),(R u57 Z2927 57)⟩,⟨⟨Z353,Z4143,Z353,Z353⟩,Z1231,Z2188,(R u63 Z3231 63)⟩,⟨(R u78 Z647 78),(R Z1521 u14 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3522⟩,⟨Z925,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),(R Z3923 u12 12)⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,(R u21 Z1140 21),(R u37 Z1974 37),(R u121 Z2943 121)⟩,⟨⟨(R Z429 u137 137),Z4165,(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 (R u100 Z2267 100) 108),(R Z3311 u127 127)⟩,⟨Z775,(R u78 Z1543 78),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3644⟩,⟨(R u27 Z956 27),Z1765,Z2778,(R Z3963 u15 15)⟩⟩,⟨⟨⟨Z147,Z4094,Z147,Z147⟩,Z1188,(R Z2034 u36 36),Z3105⟩,⟨(R u78 Z498 78),(R (R (R u27 Z1367 27) u59 59) u155 155),Z2343,Z3384⟩,⟨(R u78 Z815 78),Z1606,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3752⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z1851 100),(R u63 Z2815 63),Z3984⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4125,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1215,(R u57 Z2076 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z547,(R u21 Z1452 21),Z2387,Z3470⟩,⟨Z883,Z1646,Z2682,Z3854⟩,⟨(R u21 Z1044 21),(R u101 Z1892 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4017,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),Z2905⟩,⟨⟨(R u78 Z291 78),Z4130,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1220,(R u121 Z2106 121),Z3198⟩,⟨(R Z564 u91 91),(R u85 Z1487 85),(R Z2404 u15 15),Z3489⟩,⟨Z899,Z1653,(R u100 Z2687 100),Z3899⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4041,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u121 Z2932 121)⟩,⟨⟨Z395,Z4149,Z395,Z395⟩,(R u57 Z1245 57),Z2222,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z719 78),(R u78 Z1529 78),(R u57 Z2490 57),Z3598⟩,⟨Z931,Z1730,Z2753,(R Z3930 u12 12)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4075,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u121 Z2976 121)⟩,⟨Z469,Z1338,(R u37 Z2284 37),Z3319⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),(R u27 Z1554 27),Z2591,Z3663⟩,⟨Z981,(R Z1788 u36 36),Z2794,(R Z3971 u15 15)⟩⟩,⟨⟨⟨Z175,Z4100,Z175,Z175⟩,Z1194,(R u100 Z2049 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u78 Z504 78),Z1435,(R u78 Z2362 78),Z3420⟩,⟨Z822,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2643,Z3773⟩,⟨Z1026,(R u108 (R u100 Z1862 100) 108),Z2839,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4024,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1073 85),(R u37 Z1908 37),Z2909⟩,⟨⟨Z331,Z4135,Z331,Z331⟩,Z1224,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3206⟩,⟨(R u108 Z607 108),Z1501,Z2426,Z3500⟩,⟨Z904,Z1657,Z2691,Z3909⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),(R u37 Z1960 37),(R u121 Z2936 121)⟩,⟨⟨Z405,Z4154,Z405,Z405⟩,(R u121 Z1271 121),(R u108 (R u100 Z2257 100) 108),Z3303⟩,⟨(R u78 Z723 78),(R u78 Z1536 78),Z2547,Z3613⟩,⟨(R u27 Z941 27),(R u100 Z1749 100),Z2767,(R Z3934 u12 12)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4083,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),Z2011,(R u121 Z2980 121)⟩,⟨(R u78 Z486 78),(R u27 Z1353 27),Z2325,Z3325⟩,⟨(R u78 Z807 78),(R u63 Z1562 63),Z2606,Z3670⟩,⟨Z989,(R u100 Z1800 100),Z2802,(R Z3976 u15 15)⟩⟩,⟨⟨⟨Z181,Z4117,Z181,Z181⟩,Z1199,(R u100 Z2055 100),Z3166⟩,⟨(R u27 Z528 27),Z1439,(R u78 Z2371 78),Z3430⟩,⟨(R u21 (R u1 Z842 1) 21),Z1634,Z2674,Z3816⟩,⟨Z1032,(R u37 Z1875 37),(R Z2856 u127 127),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1078 21),(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨⟨Z343,Z4139,Z343,Z343⟩,Z1228,Z2168,Z3210⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1513,Z2439,Z3517⟩,⟨Z922,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),(R Z3920 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4065,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R u37 Z1971 37),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z415 1),Z4158,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 (R u100 Z2263 100) 108),Z3308⟩,⟨Z772,(R u78 Z1540 78),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3639⟩,⟨(R u27 Z945 27),(R u100 Z1754 100),Z2771,(R Z3938 u12 12)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4088,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,Z2026,(R u121 Z3039 121)⟩,⟨Z495,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2335,Z3351⟩,⟨Z811,Z1587,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3742⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1817,(R u63 Z2811 63),Z3981⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4121,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1206,(R u57 Z2067 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z542,(R Z1444 u91 91),Z2382,Z3447⟩,⟨(R u85 (R u65 Z868 65) 85),Z1641,(R u100 Z2679 100),Z3823⟩,⟨Z1039,(R u37 (R Z1888 u5 5) 37),Z2869,Z4006⟩⟩⟩,⟨⟨⟨⟨Z35,Z4035,Z35,Z35⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨Z370,Z4144,Z370,Z370⟩,Z1232,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z648 78),(R Z1524 u14 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩,⟨Z926,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),(R Z3925 u12 12)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4071,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1141 21),(R Z1983 u167 167),(R u121 Z2944 121)⟩,⟨(R u65 Z437 65),Z1322,(R u108 (R u100 Z2269 100) 108),(R Z3313 u127 127)⟩,⟨Z777,Z1544,Z2586,Z3645⟩,⟨Z959,Z1782,Z2790,(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4095,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1189,(R u100 Z2042 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z499,Z1431,Z2346,Z3385⟩,⟨(R u78 Z816 78),Z1608,(R (R Z2620 u59 59) u179 179),Z3756⟩,⟨Z1016,(R u108 (R u100 Z1852 100) 108),(R u63 Z2823 63),Z3987⟩⟩,⟨⟨⟨Z285,Z4126,Z285,Z285⟩,Z1216,(R u57 Z2080 57),Z3188⟩,⟨Z551,(R u21 Z1456 21),(R u63 Z2388 63),Z3471⟩,⟨Z894,Z1647,(R u100 Z2683 100),Z3866⟩,⟨(R u21 Z1045 21),(R u101 Z1894 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4019,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),Z1905,Z2906⟩,⟨⟨(R u78 Z293 78),Z4131,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1221,Z2112,Z3201⟩,⟨Z594,(R u85 Z1490 85),Z2412,Z3491⟩,⟨Z900,Z1654,Z2688,Z3905⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1106 85),Z1957,(R u121 Z2933 121)⟩,⟨⟨Z401,Z4150,Z401,Z401⟩,(R u57 (R u27 Z1248 27) 57),(R u108 (R u100 Z2251 100) 108),(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨(R u78 Z720 78),Z1530,Z2511,Z3601⟩,⟨Z932,Z1732,Z2764,(R Z3931 u12 12)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4076,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R u121 Z2977 121)⟩,⟨Z479,Z1339,(R u37 Z2287 37),Z3321⟩,⟨(R u78 Z804 78),(R u63 Z1557 63),Z2592,Z3665⟩,⟨(R Z983 u91 91),(R u100 Z1797 100),Z2796,(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4114,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1195,(R u100 Z2050 100),(R u121 Z3137 121)⟩,⟨Z505,Z1436,(R u78 Z2365 78),Z3424⟩,⟨Z823,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2644,Z3774⟩,⟨Z1027,(R u108 (R u100 Z1864 100) 108),Z2842,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4025,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1910 37),Z2910⟩,⟨⟨Z333,Z4136,Z333,Z333⟩,Z1225,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3207⟩,⟨Z612,Z1504,(R Z2429 u127 127),Z3501⟩,⟨Z906,Z1658,(R u100 Z2692 100),Z3913⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),(R u37 Z1961 37),(R u121 Z2937 121)⟩,⟨⟨Z406,Z4155,Z406,Z406⟩,(R Z1282 u91 91),(R u108 (R u100 Z2258 100) 108),Z3304⟩,⟨Z754,Z1537,Z2548,Z3632⟩,⟨Z942,(R u100 Z1750 100),Z2768,(R Z3935 u12 12)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),Z2019,(R u121 Z2981 121)⟩,⟨Z488,(R u27 Z1355 27),Z2329,Z3326⟩,⟨Z808,(R u63 (R u27 Z1566 27) 63),Z2607,Z3689⟩,⟨Z990,(R u100 Z1801 100),Z2803,(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4118,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1200,(R u100 Z2056 100),Z3168⟩,⟨(R u27 Z532 27),Z1440,(R u78 Z2373 78),Z3441⟩,⟨(R u21 (R u1 Z847 1) 21),Z1637,Z2675,Z3817⟩,⟨Z1036,(R u37 Z1879 37),(R Z2858 u127 127),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1080 21),(R u37 Z1914 37),(R u57 Z2925 57)⟩,⟨⟨Z344,Z4141,Z344,Z344⟩,Z1229,Z2170,(R u63 Z3225 63)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1515,Z2444,Z3519⟩,⟨Z923,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),(R Z3921 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z417 1),Z4159,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u108 (R u100 Z2264 100) 108),Z3309⟩,⟨Z773,Z1541,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3641⟩,⟨Z946,Z1758,Z2776,(R Z3961 u15 15)⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,Z1182,Z2031,Z3052⟩,⟨(R u78 Z496 78),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2340,Z3352⟩,⟨Z813,(R (R Z1601 u91 91) u127 127),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3746⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u108 (R u100 Z1846 100) 108),Z2813,Z3982⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4122,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1213,(R u57 Z2070 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z543,(R Z1445 u91 91),Z2383,Z3449⟩,⟨(R u85 (R u65 Z873 65) 85),Z1643,Z2680,Z3824⟩,⟨Z1040,(R u101 Z1889 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4037,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1084 21),(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z375 u136 136),Z4145,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1235,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z701 78),(R Z1525 u14 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3525⟩,⟨Z927,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),(R Z3926 u12 12)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4072,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R u121 Z2945 121)⟩,⟨(R u65 Z449 65),Z1335,(R u108 Z2272 108),(R Z3315 u127 127)⟩,⟨Z797,(R u78 Z1545 78),Z2588,Z3649⟩,⟨Z968,Z1784,Z2791,(R Z3966 u15 15)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4097,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z1190,(R u100 Z2043 100),(R u57 Z3111 57)⟩,⟨Z501,Z1432,(R Z2351 u14 14),Z3412⟩,⟨(R u78 Z817 78),Z1609,Z2640,Z3765⟩,⟨Z1020,(R u108 (R u100 Z1855 100) 108),(R u63 Z2824 63),Z3989⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4127,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1217,(R u121 Z2096 121),Z3192⟩,⟨Z556,(R Z1470 u157 157),(R u63 Z2390 63),Z3472⟩,⟨Z896,Z1649,Z2684,Z3868⟩,⟨(R u21 Z1046 21),(R u101 Z1896 101),Z2888,Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

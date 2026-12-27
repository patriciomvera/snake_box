import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2637238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966515908636) (lf 57349) (lf 57349)) (lf 1335331) (lf 963883583311200390) (lf 909361)) (node (node (lf 684626317392527492) (lf 12080472116) (lf 684626317392527492) (lf 684626317392527492)) (lf 1053944579064430754) (lf 6510223377) (lf 140204578824383)) (node (node (lf 46732801122309) (lf 16913301628) (lf 46732801122309) (lf 46732801122309)) (lf 101716973740197) (lf 53332555817045) (lf 3326251)) (node (lf 1270046982634954770) (lf 8389107765) (lf 123710025179345) (lf 3457393))) (node (node (node (lf 1597587) (lf 12080021539) (lf 1597587) (lf 1597587)) (lf 125905424130181) (lf 1794255) (lf 141303956054201)) (node (node (lf 113809185431687) (lf 139650191573046) (lf 113809185431687) (lf 113809185431687)) (lf 12684992653) (lf 14698569875) (lf 3195139)) (node (lf 47830433718291) (lf 101717107957911) (lf 105181121531399715726917660) (lf 3408193)) (node (lf 103914654638235) (lf 1135011022429847708) (lf 1859683) (lf 3441021))) (node (node (node (lf 11074117765) (lf 1884323) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 15906480325) (lf 17114816699)) (node (node (lf 7674638256168252850316) (lf 16912449603) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452263) (lf 122610110882003) (lf 3178773)) (node (lf 118207768879239) (lf 136901614297257) (lf 53332690001999) (lf 3342667)) (node (lf 12819112087) (lf 17114325167) (lf 127008761233574) (lf 9664225296))) (node (node (node (lf 13355835527) (lf 15033761888) (lf 13355835527) (lf 13355835527)) (lf 828759099802173604) (lf 16040730831) (lf 1153060609606910140)) (node (node (lf 1220629) (lf 14362173526) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 136354476007638) (lf 3440925)) (node (lf 1261025489527685128) (lf 12685107379) (lf 17114603743) (lf 3490139)) (node (lf 6509830173) (lf 1630403) (lf 130307497500845) (lf 100065759117336)))) (node (node (node (node (lf 286727) (lf 10469670940) (lf 286727) (lf 286727)) (lf 811043) (lf 581641) (lf 1657385143260282928)) (node (node (lf 86321394720901) (lf 139650057355316) (lf 86321394720901) (lf 86321394720901)) (lf 7315267629) (lf 123709085556881) (lf 1153061708313116862)) (node (node (lf 86321931657363) (lf 16913318012) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163571348) (lf 51133398294557) (lf 3473717)) (node (lf 14698127515) (lf 68723570810925) (lf 123709890961617) (lf 3359091))) (node (node (node (lf 1409359877) (lf 548899) (lf 1409359877) (lf 1409359877)) (lf 125906229436549) (lf 1679437) (lf 16711876792)) (node (node (lf 13892706439) (lf 14362894422) (lf 13892706439) (lf 13892706439)) (lf 1433647) (lf 1531274456545771588) (lf 3293443)) (node (lf 47832446984211) (lf 105015642841255) (lf 139103053766813) (lf 3522881)) (node (lf 121508719730843) (lf 4228309039) (lf 130307497435301) (lf 3383707))) (node (node (node (lf 13221798021) (lf 2031651) (lf 13221798021) (lf 13221798021)) (lf 127005875298439) (lf 15906480269) (lf 1711436586065690716)) (node (node (lf 1543675923) (lf 14362001492) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 119311441649815) (lf 3227927)) (node (lf 118209782145171) (lf 136901614280857) (lf 69825364418639) (lf 3391829)) (node (lf 12819062927) (lf 4094042145) (lf 909419) (lf 123154966773776))) (node (node (node (lf 7305658333200028598407) (lf 1925288) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 828759099802157192) (lf 13893165199) (lf 2089087)) (node (node (lf 29139004465171) (lf 139652339056726) (lf 29139004465171) (lf 29139004465171)) (lf 12148170899) (lf 6376104027) (lf 3178789)) (node (lf 119309428007063) (lf 12819325083) (lf 140202699579599) (lf 3318163)) (node (lf 6509830161) (lf 5704884293) (lf 1957999) (lf 117657945423896)))) (node (node (node (node (lf 1106053) (lf 15436316700) (lf 1106053) (lf 1106053)) (lf 1859747) (lf 647235) (lf 1666398938913718322)) (node (node (lf 112710479126669) (lf 117659958689846) (lf 112710479126669) (lf 112710479126669)) (lf 7315234829) (lf 1728595) (lf 141304358969569)) (node (node (lf 99516339658901) (lf 16912449643) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 53332555767837) (lf 3408183)) (node (lf 14698111123) (lf 139100906021045) (lf 141302345441489) (lf 3539315))) (node (node (node (lf 2483200005) (lf 1335380) (lf 2483200005) (lf 2483200005)) (lf 8412526040113556504708) (lf 7315628109) (lf 8389615707)) (node (node (lf 82209907429036952849072136) (lf 1867971) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228243495) (lf 1531274456545656852) (lf 3416479)) (node (lf 10256777044238822162438) (lf 855785096552530070) (lf 139103053652125) (lf 3424585)) (node (lf 8117414157133615939732) (lf 69823216672815) (lf 1062975421309026468) (lf 3539327))) (node (node (node (lf 2617319431) (lf 17046683683) (lf 2617319431) (lf 2617319431)) (lf 101716168335525) (lf 6375989319) (lf 141304224768237)) (node (node (lf 12013707411) (lf 876628) (lf 12013707411) (lf 12013707411)) (lf 97318524493969) (lf 999917878962176150) (lf 3408153)) (node (lf 118209782145159) (lf 1116994424628740248) (lf 123710025195735) (lf 3539285)) (node (lf 999903581619568790) (lf 175926021586976) (lf 1958123) (lf 16644177936))) (node (node (node (lf 1677860873) (lf 100067638165556) (lf 1677860873) (lf 1677860873)) (lf 10994736881380318609442) (lf 1712209) (lf 1720444884026638398)) (node (node (lf 29139004497941) (lf 15772418144) (lf 29139004497941) (lf 29139004497941)) (lf 6863008549520194945170) (lf 14832853147) (lf 3227943)) (node (lf 119309428072601) (lf 9224227824150620029082) (lf 9371954918371161194702) (lf 3473761)) (node (lf 15100813469) (lf 112163408068740) (lf 140203773452495) (lf 10201423896)))) (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 95119098552453) (lf 1679555) (lf 1859795)) (node (node (lf 112711552966797) (lf 12214689846) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 6107619411) (lf 141304291852512)) (node (node (lf 810731505810817156) (lf 16913465468) (lf 810731505810817156) (lf 810731505810817156)) (lf 1396146124410372118) (lf 68725718556749) (lf 3277117)) (node (lf 51129505521685) (lf 139100905971869) (lf 9445746397716005191840) (lf 3219847))) (node (node (node (lf 10000343173) (lf 15033720928) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 14832771277) (lf 17114833147)) (node (node (lf 97316510998665) (lf 1925187) (lf 97316510998665) (lf 97316510998665)) (lf 12819243183) (lf 1540282755446358038) (lf 3547567)) (node (lf 10268893319) (lf 101717107974313) (lf 1135030266232406172) (lf 3195211)) (node (lf 10805797015) (lf 17114325179) (lf 127008828350631) (lf 10939924496))) (node (node (node (lf 10134560903) (lf 1376323) (lf 10134560903) (lf 10134560903)) (lf 101716705222821) (lf 7449731087) (lf 139105067180221)) (node (node (lf 14161207443) (lf 17046683732) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 136904298930391) (lf 3522841)) (node (lf 18143619768329) (lf 4094124083) (lf 140202833862871) (lf 3473751)) (node (lf 1318945) (lf 581699) (lf 8389501005) (lf 10200834072))) (node (node (node (lf 84122371432581) (lf 117659824472116) (lf 84122371432581) (lf 84122371432581)) (lf 1433763) (lf 6510223437) (lf 141304358887647)) (node (node (lf 46732801155093) (lf 1884388) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674136125460) (lf 14698569883) (lf 3195179)) (node (lf 7969822186296669536392) (lf 8389107771) (lf 1585320401457348640) (lf 3228003)) (node (lf 88521223381137) (lf 12027664488512300269574) (lf 1076488969238724782) (lf 139648178307096))))) (node (node (node (node (node (lf 155653) (lf 100066027552796) (lf 155653) (lf 155653)) (lf 303139) (lf 1035941177349128326) (lf 7449747505)) (node (node (lf 756688309476966532) (lf 15772057652) (lf 756688309476966532) (lf 756688309476966532)) (lf 1417261) (lf 663569) (lf 1153061709118554334)) (node (node (lf 83417800140907063963435012) (lf 17047519358) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103916265447589) (lf 68725987057755) (lf 3375413)) (node (lf 1270064576834265106) (lf 4094009373) (lf 141302345490649) (lf 3482023))) (node (node (node (lf 873787397950718084) (lf 12080930868) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413499013) (lf 1925327) (lf 17181909208)) (node (node (lf 11745239183) (lf 688195) (lf 11745239183) (lf 11745239183)) (lf 15906349229) (lf 981902380672499858) (lf 3227907)) (node (lf 30238247673863) (lf 105015777091751) (lf 105181121517887267174711324) (lf 3440961)) (node (lf 86322065875085) (lf 1564735) (lf 1594332548849745954) (lf 3506557))) (node (node (node (lf 13221601413) (lf 876579) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 13758931085) (lf 16846119099)) (node (node (lf 7674638256168252850312) (lf 16913031292) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226767) (lf 119311441748167) (lf 3227925)) (node (lf 118209782161559) (lf 136901614297241) (lf 69825498701911) (lf 3457357)) (node (lf 10403111055) (lf 1144019321196298414) (lf 130857387475110) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 1867944) (lf 11208417415) (lf 11208417415)) (lf 792726454291169416) (lf 14027448463) (lf 1153060609606779068)) (node (node (lf 15944596496403) (lf 15772336214) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 123159866687640) (lf 3490077)) (node (lf 1261025489527668744) (lf 12685107355) (lf 140202699612375) (lf 3178845)) (node (lf 2214797329) (lf 1728707) (lf 139104127393965) (lf 10201096216)))) (node (node (node (node (lf 548871) (lf 117658213859356) (lf 548871) (lf 548871)) (lf 1351843) (lf 5436383241) (lf 1007699)) (node (node (lf 95117487743109) (lf 12214362166) (lf 95117487743109) (lf 95117487743109)) (lf 4094009381) (lf 123159329751244) (lf 1148555359906676926)) (node (node (lf 99516071190675) (lf 17047535742) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 68725718605853) (lf 3506485)) (node (lf 102814874558611) (lf 68723570810909) (lf 141302345474265) (lf 3391859))) (node (node (node (lf 2483101701) (lf 1597475) (lf 2483101701) (lf 2483101701)) (lf 6641602578041397330052) (lf 5436448837) (lf 140754200232120)) (node (node (lf 13892968591) (lf 15033172035) (lf 13892968591) (lf 13892968591)) (lf 3288719399) (lf 1531274456545771540) (lf 3318163)) (node (lf 47832446984199) (lf 100617327796375) (lf 139103322218701) (lf 3547567)) (node (lf 103914386137229) (lf 8523341879) (lf 129757741859012) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 2031779) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 1711436586065690684)) (node (node (lf 5570224147) (lf 15033172052) (lf 5570224147) (lf 5570224147)) (lf 401455) (lf 118211661586583) (lf 3277079)) (node (lf 12282159239) (lf 136901614182553) (lf 12913153249393756520526) (lf 3424597)) (node (lf 12819030159) (lf 175926021685296) (lf 876643) (lf 15302000656))) (node (node (node (lf 1122313) (lf 2031784) (lf 1122313) (lf 1122313)) (lf 385069) (lf 16040845519) (lf 1720444884832075870)) (node (node (lf 46731190509587) (lf 15302656096) (lf 46731190509587) (lf 46731190509587)) (lf 12550856883) (lf 8255135771) (lf 3227941)) (node (lf 119307817394325) (lf 16845889723) (lf 14967038159) (lf 3375457)) (node (lf 10625756950164750401552) (lf 5704818693) (lf 8523735119) (lf 123155503644696)))) (node (node (node (node (lf 1204357) (lf 10469859356) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 745539) (lf 2056419)) (node (node (lf 112711552868493) (lf 123157516910646) (lf 112711552868493) (lf 112711552868493)) (lf 11879686309) (lf 5839167571) (lf 141304224751841)) (node (node (lf 99516071190661) (lf 16913358972) (lf 99516071190661) (lf 99516071190661)) (lf 34638307680279) (lf 68725987057741) (lf 3424567)) (node (lf 981886983818403986) (lf 139100906021021) (lf 141302345441441) (lf 3252619))) (node (node (node (lf 4630683653) (lf 14362001443) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 7315496973) (lf 8389615675)) (node (node (lf 88520417992841) (lf 1884227) (lf 88520417992841) (lf 88520417992841)) (lf 7449468967) (lf 1761367) (lf 3449251)) (node (lf 10268893331) (lf 828762948696850582) (lf 1135030266232520908) (lf 3457353)) (node (lf 8117414157133615939724) (lf 11732696719070832541742) (lf 129757741613220) (lf 83572547584016))) (node (node (node (lf 4764803079) (lf 17046986878) (lf 4764803079) (lf 4764803079)) (lf 92919941079177) (lf 7449731143) (lf 141304224768221)) (node (node (lf 14161191059) (lf 1925204) (lf 14161191059) (lf 14161191059)) (lf 97318390276241) (lf 972895731106496662) (lf 3424537)) (node (lf 7896026202252887867526) (lf 1116994424494424216) (lf 140202833862875) (lf 3359063)) (node (lf 999903581619568782) (lf 175925887369248) (lf 1925347) (lf 138548129792016))) (node (node (node (lf 84122371432583) (lf 12080144436) (lf 84122371432583) (lf 84122371432583)) (lf 1433773) (lf 6510223439) (lf 141304358985967)) (node (node (lf 46731190542357) (lf 16644833376) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 14967070931) (lf 3309863)) (node (lf 6789122479188201341064) (lf 1548349) (lf 1843297) (lf 3490145)) (node (lf 10805780625) (lf 1630279) (lf 140203773452463) (lf 15771828248)))) (node (node (node (node (lf 1335431) (lf 139648446742556) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 1794253) (lf 1859763)) (node (node (lf 918828891648401540) (lf 15772074038) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992677) (lf 5839151123) (lf 141304157634784)) (node (node (lf 810733705035423876) (lf 17047683198) (lf 810733705035423876) (lf 810733705035423876)) (lf 1396149973036613654) (lf 51132995575837) (lf 3277119)) (node (lf 85837127663781805736280084) (lf 139100905906333) (lf 9445746397716005126304) (lf 3375485))) (node (node (node (lf 11074084997) (lf 1867811) (lf 11074084997) (lf 11074084997)) (lf 96218610196615) (lf 15906513101) (lf 16980599003)) (node (node (lf 6493974569610265067656) (lf 1597547) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040468655) (lf 1540278906820018198) (lf 3383707)) (node (lf 12282175639) (lf 101717107974297) (lf 1826911) (lf 3244363)) (node (lf 12819112091) (lf 12819292335) (lf 131407143297191) (lf 11275468816))) (node (node (node (lf 11208302727) (lf 1597608) (lf 11208302727) (lf 11208302727)) (lf 97318121808009) (lf 100949364644900102929432590) (lf 141304224653533)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 3691421747) (lf 123709622509721) (lf 3244315)) (node (lf 18143619751945) (lf 4228341787) (lf 15101321431) (lf 3490135)) (node (lf 2214830105) (lf 680003) (lf 8389500973) (lf 10939990040))) (node (node (node (lf 92918464454789) (lf 123157382692916) (lf 92918464454789) (lf 92918464454789)) (lf 1532079) (lf 5436448785) (lf 141304358887615)) (node (node (lf 29139004465157) (lf 1867883) (lf 29139004465157) (lf 29139004465157)) (lf 1387137825643986964) (lf 16846119067) (lf 3244331)) (node (lf 7969822190145161576584) (lf 68723570860085) (lf 1585320401457250336) (lf 3309923)) (node (lf 123705863938201) (lf 127008023109831) (lf 1144045712696787118) (lf 10469269532))))) (node (node (node (node (node (lf 286725) (lf 10469531676) (lf 286725) (lf 286725)) (lf 319523) (lf 581701) (lf 893009)) (node (node (lf 9887652997286160605188) (lf 16644472884) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 3288703013) (lf 6510223377) (lf 1153061709118554302)) (node (node (lf 83418980732527781374738436) (lf 1884267) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101716973625493) (lf 53332555816989) (lf 3391797)) (node (lf 10537361555) (lf 8389107757) (lf 123710025179297) (lf 3506545))) (node (node (node (lf 1089541) (lf 12214255651) (lf 1089541) (lf 1089541)) (lf 125906229502117) (lf 1794243) (lf 17181909176)) (node (node (lf 13892722831) (lf 1597524) (lf 13892722831) (lf 13892722831)) (lf 15906218125) (lf 51132995624981) (lf 3252619)) (node (lf 47830433718279) (lf 105015777091735) (lf 139103322218715) (lf 3473729)) (node (lf 103914386186389) (lf 4228341815) (lf 15504023779) (lf 3539325))) (node (node (node (lf 11074183301) (lf 1925155) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 15906611405) (lf 9372081034554964132026)) (node (node (lf 7674638256168252833928) (lf 17046683715) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 119311441748119) (lf 3277077)) (node (lf 12282159251) (lf 101716973658265) (lf 69825498701903) (lf 3359055)) (node (lf 12819062935) (lf 4228358177) (lf 1071983720075411622) (lf 9664364560))) (node (node (node (lf 13355901063) (lf 1884328) (lf 13355901063) (lf 13355901063)) (lf 828755251310133384) (lf 14966972615) (lf 1139548160517701820)) (node (node (lf 29138736029715) (lf 16644751446) (lf 29138736029715) (lf 29138736029715)) (lf 12282405043) (lf 136354006220952) (lf 3522845)) (node (lf 119307280507029) (lf 16845873339) (lf 14967070935) (lf 3277149)) (node (lf 53328528744465) (lf 1859779) (lf 1067481769849749676) (lf 13087473688)))) (node (node (node (node (lf 286739) (lf 123155772080156) (lf 286739) (lf 286739)) (lf 1368227) (lf 565257) (lf 1007667)) (node (node (lf 112709673787525) (lf 13087719478) (lf 112709673787525) (lf 112709673787525)) (lf 7315234853) (lf 114912791199888) (lf 141304359002361)) (node (node (lf 99516339626131) (lf 2031723) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 53332555767885) (lf 3522869)) (node (lf 120407060603027) (lf 95509714816837451367415836) (lf 123709890961569) (lf 3424627))) (node (node (node (lf 4630585349) (lf 1335363) (lf 4630585349) (lf 4630585349)) (lf 8412526040113757855906) (lf 6241755205) (lf 2056315)) (node (node (lf 927837190414786694) (lf 15033983072) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228259887) (lf 1531270608053633044) (lf 3326211)) (node (lf 10256632912558071889926) (lf 105015642742935) (lf 123709890863261) (lf 3227975)) (node (lf 6936696433977169445004) (lf 8523341871) (lf 129757741858980) (lf 3441023))) (node (node (node (lf 1105927) (lf 16912449571) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 1695823) (lf 1711436586065559612)) (node (node (lf 10134659219) (lf 1867860) (lf 10134659219) (lf 10134659219)) (lf 401453) (lf 122609976533143) (lf 3326231)) (node (lf 14429642887) (lf 833265998702641304) (lf 12913288357932669026382) (lf 3473749)) (node (lf 855771900466610318) (lf 175926021685280) (lf 1007723) (lf 15436218384))) (node (node (node (lf 1677795335) (lf 16912810108) (lf 1677795335) (lf 1677795335)) (lf 483375) (lf 14966972559) (lf 1720444884832075838)) (node (node (lf 46732801122323) (lf 15436873824) (lf 46732801122323) (lf 46732801122323)) (lf 12282388627) (lf 104576584825608357357961242) (lf 3309861)) (node (lf 119307280490633) (lf 12550824091) (lf 17114587351) (lf 3408225)) (node (lf 10805813401) (lf 125907840311429) (lf 8523735087) (lf 15302066200)))) (node (node (node (node (lf 1335429) (lf 15771861020) (lf 1335429) (lf 1335429)) (lf 1315075282931302404) (lf 12175328519692063703106) (lf 2056403)) (node (node (lf 95118293049477) (lf 15302311990) (lf 95118293049477) (lf 95118293049477)) (lf 12685025453) (lf 6107603027) (lf 141304291885304)) (node (node (lf 99516339626117) (lf 17046683755) (lf 99516339626117) (lf 99516339626117)) (lf 1396149973036711974) (lf 53332555702301) (lf 3506487)) (node (lf 1286173) (lf 103915996946589) (lf 9445746397716005191888) (lf 3449251))) (node (node (node (lf 4630814725) (lf 14362632278) (lf 4630814725) (lf 4630814725)) (lf 30239724199943) (lf 100344827939109294114897932) (lf 8523833435)) (node (node (lf 97317584773263) (lf 1884355) (lf 97317584773263) (lf 97317584773263)) (lf 7449600047) (lf 52232641372183) (lf 3482023)) (node (lf 100615582834835) (lf 855785096552431766) (lf 1008927827197264028) (lf 3539273)) (node (lf 8117414155484147122316) (lf 12819325111) (lf 131407143526599) (lf 85771570872336))) (node (node (node (lf 2617434119) (lf 12080971828) (lf 2617434119) (lf 2617434119)) (lf 101716705222823) (lf 5302181903) (lf 141304224768189)) (node (node (lf 10403111059) (lf 2031700) (lf 10403111059) (lf 10403111059)) (lf 97318457409704) (lf 999917878962077846) (lf 3473689)) (node (lf 1253401) (lf 1531963) (lf 15101321435) (lf 3408215)) (node (lf 999903581619536014) (lf 1597507) (lf 2056427) (lf 139647641436176))) (node (node (node (lf 92918464454791) (lf 13087703092) (lf 92918464454791) (lf 92918464454791)) (lf 1417379) (lf 663631) (lf 141304358985951)) (node (node (lf 29138736029701) (lf 138553498501216) (lf 29138736029701) (lf 29138736029701)) (lf 33538661834773) (lf 16846151899) (lf 3326247)) (node (lf 7969714099905612644488) (lf 4094124085) (lf 53332690051105) (lf 3514795)) (node (lf 15100813465) (lf 5839118407) (lf 131407143362735) (lf 16644243480)))) (node (node (node (node (lf 1597575) (lf 1376291) (lf 1597575) (lf 1597575)) (lf 99517145063557) (lf 1925325) (lf 1728691)) (node (node (lf 1171471) (lf 16644489270) (lf 1171471) (lf 1171471)) (lf 11611185293) (lf 14698602707) (lf 3162371)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 105015777091763) (lf 68725718556701) (lf 3350935)) (node (lf 85837127663781805736230924) (lf 851282596235411612) (lf 9445746397715736690848) (lf 3391869))) (node (node (node (lf 13221568645) (lf 1867939) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 14027432077) (lf 16980598971)) (node (node (lf 7674566190327676371080) (lf 2031683) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 1540282755446259734) (lf 3293453)) (node (lf 14429659287) (lf 136901614297269) (lf 53332690034775) (lf 3260747)) (node (lf 14966595739) (lf 140200551833775) (lf 130857387704518) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 1376340) (lf 13355786375) (lf 13355786375)) (lf 101716168319113) (lf 14027448519) (lf 141304224653501)) (node (node (lf 14161240211) (lf 15302574166) (lf 14161240211) (lf 14161240211)) (lf 3959857203) (lf 136903762043033) (lf 3277083)) (node (lf 1261025489527685140) (lf 8254873627) (lf 140202833862863) (lf 3539287)) (node (lf 53328528777241) (lf 811075) (lf 139104127590605) (lf 11275534360))) (node (node (node (lf 92919001325701) (lf 15302295604) (lf 92919001325701) (lf 92919001325701)) (lf 1925295) (lf 6510223437) (lf 141304358756543)) (node (node (lf 46731190509573) (lf 1925348) (lf 46731190509573) (lf 46731190509573)) (lf 11363464594523139899412) (lf 9224371956933029675162) (lf 3260715)) (node (lf 7969822190145161560200) (lf 4094074925) (lf 1585320401323032608) (lf 3342691)) (node (lf 123705863938193) (lf 127007486173319) (lf 7449976881) (lf 10940022812))))) (node (node (node (node (node (lf 155655) (lf 13087506460) (lf 155655) (lf 155655)) (lf 417827) (lf 4765294601) (lf 892977)) (node (node (lf 9887797121270329483268) (lf 138550545711156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094042157) (lf 123709085573265) (lf 1153061709118423230)) (node (node (lf 83418980840616371454885892) (lf 2031846) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 846777897163571364) (lf 68725718605909) (lf 3424565)) (node (lf 12550643867) (lf 8389107741) (lf 141302345490593) (lf 3539313))) (node (node (node (lf 872488965) (lf 12215148598) (lf 872488965) (lf 872488965)) (lf 125905692565637) (lf 1053962173398220994) (lf 140754200232120)) (node (node (lf 11745222791) (lf 14362001475) (lf 11745222791) (lf 11745222791)) (lf 8707709976289488437388) (lf 51132995510293) (lf 3260675)) (node (lf 47832447000599) (lf 101717107859607) (lf 123709890977949) (lf 3506497)) (node (lf 103914386186381) (lf 8523341883) (lf 8634112179769926238370) (lf 3359103))) (node (node (node (lf 13221666949) (lf 1335403) (lf 13221666949) (lf 13221666949)) (lf 127005338427527) (lf 14832738445) (lf 2072701)) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (lf 16040452239) (lf 122610110881991) (lf 3211543)) (node (lf 14429642899) (lf 136901614280873) (lf 69825364451415) (lf 3375445)) (node (lf 14966546583) (lf 4228259873) (lf 893035) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 1376363) (lf 13356032135) (lf 13356032135)) (lf 828759099802173576) (lf 16040714439) (lf 1153060608667254972)) (node (node (lf 46730922074131) (lf 138552827412566) (lf 46730922074131) (lf 46730922074131)) (lf 12550840499) (lf 136354476007576) (lf 3244321)) (node (lf 119307280507017) (lf 12819325107) (lf 17114587355) (lf 3211615)) (node (lf 6509830169) (lf 1613893) (lf 1135037413930401964) (lf 10201235480)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302098972) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1466531) (lf 1477224662940811272) (lf 679987)) (node (node (lf 95118293082253) (lf 12214501430) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 123159329751184) (lf 141304359002337)) (node (node (lf 86321931657349) (lf 2031851) (lf 86321931657349) (lf 86321931657349)) (lf 846777897163456660) (lf 68725987057749) (lf 3359031)) (node (lf 120409073885339) (lf 103916399665309) (lf 141302345474257) (lf 3506547))) (node (node (node (lf 2483134469) (lf 688163) (lf 2483134469) (lf 2483134469)) (lf 8412490009117514285188) (lf 7315497029) (lf 8523849851)) (node (node (lf 26940249612297) (lf 1867843) (lf 26940249612297) (lf 26940249612297)) (lf 7449485359) (lf 12544200348022960848916) (lf 3350935)) (node (lf 10256777027746147745798) (lf 855785096552530086) (lf 139103322218653) (lf 3408201)) (node (lf 8117288054694580748428) (lf 69823216705591) (lf 125909249589412) (lf 3506559))) (node (node (node (lf 1543577607) (lf 16912769148) (lf 1543577607) (lf 1543577607)) (lf 8486322024707295297670) (lf 6376005711) (lf 1711436585126035516)) (node (node (lf 10403094675) (lf 1884244) (lf 10403094675) (lf 10403094675)) (lf 401425) (lf 999917878962176198) (lf 3375385)) (node (lf 14429905047) (lf 1116994424628740264) (lf 12913288357382577635406) (lf 3490133)) (node (lf 999887088542466190) (lf 1441185969645944864) (lf 1941739) (lf 15771762704))) (node (node (node (lf 1677795333) (lf 17047027838) (lf 1677795333) (lf 1677795333)) (lf 876591) (lf 16040714383) (lf 1720444884831944766)) (node (node (lf 15944596496389) (lf 15033262176) (lf 15944596496389) (lf 15944596496389)) (lf 12550824083) (lf 14832853203) (lf 3211559)) (node (lf 119309428007061) (lf 16845856923) (lf 17114587343) (lf 3440993)) (node (lf 10805813393) (lf 125358017388738) (lf 69826438094895) (lf 15436283928)))) (node (node (node (node (lf 1597573) (lf 16644276252) (lf 1597573) (lf 1597573)) (lf 99517413531813) (lf 1695949) (lf 2056371)) (node (node (lf 112710479093893) (lf 15436529718) (lf 112710479093893) (lf 112710479093893)) (lf 11879686285) (lf 5704933395) (lf 141304291885280)) (node (node (lf 810733705035423890) (lf 17047576702) (lf 810733705035423890) (lf 810733705035423890)) (lf 1396149973036711958) (lf 68725987057693) (lf 3522871)) (node (lf 33537051025429) (lf 139100905971885) (lf 8302034753247350751392) (lf 3187075))) (node (node (node (lf 9463472261) (lf 15033172003) (lf 9463472261) (lf 9463472261)) (lf 1324083581831888902) (lf 14027432133) (lf 8523833403)) (node (node (lf 114910844559503) (lf 876611) (lf 114910844559503) (lf 114910844559503)) (lf 11879702695) (lf 1540282755446358086) (lf 3514795)) (node (lf 118207768879251) (lf 855784546461073558) (lf 1135030266232520860) (lf 3162443)) (node (lf 8117414157133615890572) (lf 140200551866551) (lf 131407143526567) (lf 9663963152))) (node (node (node (lf 4765048839) (lf 12215189558) (lf 4765048839) (lf 4765048839)) (lf 101716168335497) (lf 7449862223) (lf 139105067180253)) (node (node (lf 12013723795) (lf 16912449620) (lf 12013723795) (lf 12013723795)) (lf 97318457409680) (lf 999917328870719638) (lf 3490073)) (node (lf 13745439023113) (lf 4228358203) (lf 123710025162959) (lf 3424599)) (node (lf 999903581216882830) (lf 565315) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 92919001325703) (lf 12080283700) (lf 92919001325703) (lf 92919001325703)) (lf 1532077) (lf 6510223439) (lf 141304358985919)) (node (node (lf 46730922074117) (lf 139653010145376) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136125476) (lf 14967070875) (lf 3162411)) (node (lf 7969822190145161576596) (lf 4094124061) (lf 1585320401457348688) (lf 3539297)) (node (lf 15100813457) (lf 5839052807) (lf 140203773255855) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 1376419) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 1695939) (lf 137454121795762)) (node (node (lf 9731956871) (lf 138550679928886) (lf 9731956871) (lf 9731956871)) (lf 15906218149) (lf 14430134419) (lf 3187075)) (node (lf 30238247673875) (lf 101717107957927) (lf 68725718491165) (lf 3375425)) (node (lf 88521223397525) (lf 1135011022429913260) (lf 9445746396616225063072) (lf 3416479))) (node (node (node (lf 10000375941) (lf 1884195) (lf 10000375941) (lf 10000375941)) (lf 100616656707719) (lf 14832738501) (lf 17114816731)) (node (node (lf 7674638247921714299016) (lf 2031811) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745419407) (lf 12617996332616565440534) (lf 3457297)) (node (lf 100615582834823) (lf 101717107875993) (lf 69825498701915) (lf 3293515)) (node (lf 10805764239) (lf 17114325175) (lf 130857387704486) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 14362673238) (lf 11208351879) (lf 11208351879)) (lf 6789194545579406164104) (lf 14966989007) (lf 1153060609606910172)) (node (node (lf 7748434236364146507923) (lf 15436791894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 136904298930329) (lf 3293467)) (node (lf 1261021641035644936) (lf 12819341499) (lf 15101321423) (lf 3440987)) (node (lf 2214830097) (lf 1614019) (lf 139104127590573) (lf 98966247473176))) (node (node (node (lf 92919001391241) (lf 15436513332) (lf 92919001391241) (lf 92919001391241)) (lf 1925307) (lf 794705) (lf 140204578824415)) (node (node (lf 46732801187861) (lf 2031844) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136010772) (lf 1810525) (lf 3309867)) (node (lf 1269787) (lf 4094074909) (lf 123710025212121) (lf 3285391)) (node (lf 1008894837687255184) (lf 127008023044231) (lf 909393) (lf 11275567132))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e423e853d0829 0x1e543b7491f8afa 0xb9419849218da6 0x249610e830e9247) (w 0x18bc3374927822a 0x24ae24984b89253 0x24b6324860b0951 0x12f2497c60b0cdd)) (q (w 0x58436786bb0ea6 0xb6c07c82f89263 0x24d63d487529267 0x1b3c49bc7a90e1d) (w 0xb6c0ae83171273 0x1e7c3ce493b81f2 0x2b249fc76d127b 0x186c2df4941858e))) (q (q (w 0x2516093815c9287 0xc5a4a3c9350d9d 0x1c544a4c66f0c1a 0x1d6c35986b70f5a) (w 0x1554213494b8eae 0x183c25c494d8abe 0x254631c865e929f 0x13424a9c4930955)) (q (w 0x44c0114955827a 0x1ea43d349578216 0x8a4adc79b12b3 0x2244aec1330272) (w 0x258607882f892bf 0x258e15e8323049d 0x22244a8c68d12a1 0x18a24b2c885110e)))) (q (q (q (w 0x87c1324967868e 0x1d4c3d4874692d3 0x1c1c3ca86e092d7 0x25b63cf87208dc3) (w 0x198a4b7c7990e71 0x1ea43b549718c72 0x15ec4bac7a712e7 0x25e64b584ac92ef)) (q (w 0x1e2635d87890c21 0x25ee1a2834910d5 0x1c1a4bec68d0c45 0x24dc381497f8f2a) (w 0x260e1df83349303 0x1d224c2c3bf0661 0x26263b689878f3e 0x12dc4b9c9730ea5))) (q (q (w 0x26363ba87729317 0x26462bd898f8e4e 0x60a4c9c96d0e09 0x1d2a1aec4eb06ba) (w 0x156c26844eb8f2a 0x265e305866a932b 0xd2c4424999896e 0x19824cdc97b10aa)) (q (w 0xeac337499d8c72 0x26863d4871e933f 0x4b24d1c68f12e1 0x24dc38f46c78d8e) (w 0x269e1e88315134b 0x5ca4d4c2170501 0x7b40e749ab83da 0x26be2248664935b))))) (q (q (q (q (w 0xbea4d8c70f0629 0x145420a49b385b6 0x1adc37149b58a0a 0x1bfc3b4873e8dc7) (w 0xc224dbc271082a 0x11644cc49b985d2 0x1abc380445588aa 0x1c063a0845984e2)) (q (w 0x198a4ccc92f096d 0x15b44aa49bb8732 0x1b263c986c8937b 0xa02366c6af0d99) (w 0x1e7c38249bf8526 0x212c45f80229383 0xcfc1a5889c917f 0x27163ba870a9387))) (q (q (w 0x272617d89c78e9e 0x273616d89cb895a 0x170a4e7c9890af9 0xe6418449d18482) (w 0x27561db828093a7 0xf4a4ebc9a10f4d 0x273c25849d99326 0x27763ba874e93b7)) (q (w 0x18924efc9c70959 0xd1c31249e18d1a 0x82c106826493c7 0x279e2ad84d493cb) (w 0xcca4f4c6350cdd 0x18ec27e49eb8c3a 0x27be294842693db 0x9c24f8c60f0959)))) (q (q (q (w 0xd2c47949f38dfe 0x90c13349f590c2 0x27e629789ba93ef 0x27ee250818d09f9) (w 0x25724fec92f0971 0x27fe09e88351152 0x2572500c5170339 0x274a501c8a51062)) (q (w 0x4d401149d385ca 0x26941e64a05827e 0x25fe4bf87a0940f 0x145c1c5864d05f2) (w 0x25fc3264a0981e2 0xbe2506c2ff1417 0x16b446e4a0f9326 0x13d433a86449423))) (q (q (w 0x233227ac27d04f6 0x1a2c34b46758b5a 0x285649b879a9427 0x15b44de86150d15) (w 0x193450a8314942f 0x1f8250ac62f0756 0x21c250cc7df067a 0x286650c83430692)) (q (w 0x1834268853b133d 0x1e9c18d8315023a 0xf4438f86bb0e1e 0xeac18a4a1b8756) (w 0x43c0848022943b 0xeac5038314943f 0x288e2d687ec9443 0x25b43ce4a258bae)))))) (q (q (q (q (q (w 0xf4a514c3cd144f 0x28b63e28a2b859e 0x179a517c10f02f9 0x13dc2b84a318882) (w 0x28ce0ea81cd08ca 0x1e9251ac6430c3d 0x282c17b4a378d72 0x28ee30782f89473)) (q (w 0xd3251ec3410fb9 0x1d6c4cc4a3f863e 0x1c5435986b70f5a 0xeac2a183150e26) (w 0x29061a387dc9333 0x1eb4521c7950ead 0x183c4cf84b7148b 0x26662a189990c1a))) (q (q (w 0x1cc2523c37f07a5 0x1f82524c76f0f2a 0x192a51ec999147a 0x1a0a51bc717146e) (w 0x1e543894a4b8c72 0xc54526c7ad0e27 0x1e4c3514a4f8cde 0x294e00786fb14a3)) (q (w 0x16ac2d7829f0bcd 0xa6414f826894ab 0x62c0da4a578bce 0xe441cb82808317) (w 0x1cea52dc30914b3 0x294620a800f14a2 0x187c198836b0c89 0x185c3454a5d85da)))) (q (q (q (w 0x187c33b833094bf 0x1e743264a6185da 0x24fc3264a638d62 0x192a533c57d14cb) (w 0x26a41854a698f36 0x1f8412087dc9353 0x29b616d82f694d7 0x12da537c2e50615)) (q (w 0x7a42be4a718a86 0x1ac405f876d0f66 0x16b43a485e70532 0x10c01e80490952) (w 0x1fcc52a83e707e2 0x29ce3f387f70a1e 0x29d63a4879f0e5d 0xf8423f8a730fd9))) (q (q (w 0x1fe2539c7e70926 0x18a4539868d147a 0x138c20b846908ba 0xfcc1f084b30802) (w 0x16e403382330ae6 0x15f44c484a8947b 0xdb41b381d694e7 0x26c635d89b094ef)) (q (w 0x1f5a4d3c3ab134d 0x13fc28884fd0312 0x14a427e4a798afa 0x7843eb8a7b8312) (w 0x26c43b54a7d8c76 0x1f841d58a7d14f2 0x187c16c87dd0482 0xf84213849d0c76))))) (q (q (q (q (w 0x1f9c3f985b90466 0x1fe451e87e907f6 0xf424d8c47f0d1a 0x17742d64a798756) (w 0x1f7412887ed14fb 0x29fe2dc84c30c52 0xbbc540c63d0c3d 0x86c01182811507)) (q (w 0x17742d585ad07da 0x2a1e16d8314950b 0xf8411e8a850fd9 0x16e43f98067041a) (w 0x1fa44d88a7f0fba 0x7bc0ea49b1947a 0x10ec2d587ec94ff 0xa02544c48b086e))) (q (q (w 0x6dc545c3930736 0x27be29889ee951b 0x8c2f180470895 0x61c06784270502) (w 0x2a2c0db81b30312 0x18ec4fd4a8f93de 0x24404484270046 0x7bc4fdc9ef151e)) (q (w 0x8c02282a69523 0x6cc31e80cf0502 0x10f405b8665036e 0x2a2c4fd848b0876) (w 0x27bc10682bf015a 0x73c1b483c2816f 0x2a4e08e89fb83aa 0x37a356c6af0d59)))) (q (q (q (w 0xa6451846af85d2 0x87c2d682690b5e 0x18fc30f4a95868e 0x179c13b869705e2) (w 0x295424e83f10026 0x1a5a54bca95084e 0x130c177861f0c82 0x8843148a998046)) (q (w 0x110414085af04a2 0x15cc1f08a970bc2 0xa0254dc067041a 0x86c11086291532) (w 0x16b454ec2511533 0x8342b983e11536 0x2a6e3f687f300ce 0x12a43058a250c91))) (q (q (w 0x1cbc35887490f3a 0x2a6c0358253081e 0x1f9c3fb850f07e6 0x1fb454e85ae84a7) (w 0x15cc1f0825307ce 0x11fc3f98067041a 0xfec2dc8241047a 0xa6c14042538fd2)) (q (w 0x248c1858309076a 0x4340114a2585ca 0x2a76175861e9537 0x26c4129c2530fb9) (w 0xf9c2d549b1947a 0x1e6a54fc4a9147b 0x1d6a550c4b7126a 0x2a9638a8aa38eea))))))) (q (q (q (q (q (q (w 0x26e251fc301147d 0x249c01189b9821a 0x2aa608689d2954f 0x274a555c2eb0501) (w 0xf144944aad822a 0x1e6c3d685790c9a 0x1d5c35d86b30ed6 0x18bc24984b70ea6)) (q (w 0x12cc12947578a1e 0x19c23283e10802 0xeac54342539362 0xd1c3f087df155f) (w 0x1a343fc87dd0482 0x1aec387862904a6 0x10042bb84c70ed6 0x19c11983e108fe))) (q (q (w 0x94e4d884650a76 0x1f7a558c5af0fd9 0x2442134a419482 0x2a243d980c50aca) (w 0x1dac2bd81d903d2 0x95412b870f0d76 0xc441d5834d150e 0x16e4119857307c2)) (q (w 0x11fc232853b0fe6 0x18a45208a6b05e6 0x1fe428887d7098e 0x94c28787f70d1a) (w 0x119420087e71362 0x94e03383e11362 0x12aa4d8c63b0c3d 0xa02544c51101fe)))) (q (q (q (w 0x18ec31e84270bc6 0x27bc54586670cc6 0x2ad627186229567 0x2ade25982530ae6) (w 0x2ac625483e71561 0x29061298a410c49 0xdfc3fb8ab30fad 0x285255cc7f30702)) (q (w 0x1f5c55987f70a1e 0x8f455c8a2103c2 0x1fcc119820d069a 0x2ae616d831105e6) (w 0x2ae255dc47f0af5 0x2adc3f483fb07c2 0x1fe452082530c4a 0x24fc2be4a418fce))) (q (q (w 0x29065208a6a927f 0x1aec1c0879b0c99 0xc541a3870f0fbe 0xaf419187e10496) (w 0x189426386890746 0x183c24987e90c46 0x19c119820d0c16 0x1d2c5584a6b8a1e)) (q (w 0x18b432687a10d66 0xe0427184c70d06 0x15cc1a382510fbe 0x2904535850f0b72) (w 0x189431185bb0fce 0x2a843264ab184a6 0x14ec263862d0fd2 0xd3419186890d0a))))) (q (q (q (q (w 0x2a8617983f30702 0x1a2423284c70801 0x8341f0824b057a 0x2a8450c4ab780ce) (w 0x143c5588ab70622 0x16ec3f38a4114d6 0x29ae12986250c46 0x1d6c35b8715150d)) (q (w 0xf32550c3a3096e 0xd1c3ef4ab1931e 0x1f8412584931542 0xc8c29d82bd0fd2) (w 0x18943418685098e 0x8341f986390c46 0x1fda550c0670466 0x94c5208aa114d6))) (q (q (w 0x15e2129c5bb0fce 0xe04499498b9316 0xbe2535c70b1483 0x124c25b4aa18702) (w 0x188c26384e2956f 0x193255ec5731573 0x79c1c08a299452 0x2b064c983cc957f)) (q (w 0x79c1c08ac385f2 0x2b1643e80f905b6 0x79c563c47f0af9 0x1ac4565c76d1593) (w 0x16b45624acd8f3a 0x143c56686490bae 0x2b1455f8870958b 0x12cc2714abf8a1e)))) (q (q (q (w 0xd1c1288abe959f 0xe8c15e86250496 0x2af434186890c5a 0x16e42dd8067041a) (w 0xe0443e4abd84a6 0x192432685d70b56 0xc8c55c8688957f 0x25cc2bc4ab98ae6)) (q (w 0x2af455c862495a3 0x131c3414ab98b76 0x1a242638622957b 0x192c2eb867495a7) (w 0x1a0c358862d0f3a 0x79c1e6856d0e42 0xd1c12888770702 0xe8c15e83230496))) (q (q (w 0x19c106862515a6 0x192c2eb8a1095ab 0xf3439086b10f3a 0x9440f388790702) (w 0xaf4191824b068e 0x1a0c344862d0746 0x2b54312840108ca 0x2846033820d07c2)) (q (w 0x175c2d68a871129 0x1ac4387879d0c96 0xf3438f87210d76 0x23c05f4ad58702) (w 0x1c41c387bd1002 0x1b3c38f8161079a 0x49c18d870f0d76 0x79c56acad510e2)))))) (q (q (q (q (q (w 0xd1c128825504ae 0xaf419182810496 0x1a2431686410746 0x11a422e84650d06) (w 0x8341f084010846 0x284425980670466 0x28462dd85b90c4a 0x92a56bc4650801)) (q (w 0x1a2256cc2b704aa 0x19041404adb95ae 0x94c55c8a1095bb 0x2ae6513864a9423) (w 0xb5256fc38107a6 0xe045104ae184aa 0x217a571c2db03ce 0x2a9418c4ae58482))) (q (q (w 0x49c16d84bd15cf 0x2bae4cc885695d3 0xe04576c5db0c95 0x2bc62fe864a95df) (w 0xd1c4478ae310ed 0x742571c2330482 0x1ae436c4af383de 0x2364571885c8db3)) (q (w 0x2bd62b284d095c7 0x2b8e5088ae304a5 0x15ea57bc11d02c1 0x2b8c3124af9890a) (w 0x2bee079880095c7 0x189412883ab1589 0x16e443888890c5e 0x13ac3d04ac58482)))) (q (q (q (w 0xf9c32484b115fb 0x2bfe2d685af0bae 0x2c06326860b0955 0x1acc35b87a10e9e) (w 0x24cc581c7070e16 0x2b1407c850f0702 0x2bfc44a4b0593c6 0x94458288a10c5e)) (q (w 0x90428785b90c4a 0x2b164f18ac501f2 0x2bfe35286a3001d 0x183c359874b0955) (w 0x2c0c32682f90f42 0x12c453a840e8e97 0x2844562886e94eb 0x29c2582cae304a6))) (q (q (w 0x25ae24984ab12d6 0x143c583c3810e95 0x18bc571825301f2 0x13ec06f4b05960a) (w 0x8a430f80230c8a 0x9f413d8301060a 0x191c106824b069a 0x28c42d74b098c4a)) (q (w 0x2c24139827d0b5a 0x19c10683e10496 0x61c0e84a318c8e 0x215419e8a309613) (w 0x188c27184c30992 0x2c1443185b90ae6 0x94c5088ae3158a 0x150c3ab4a118c4a))))) (q (q (q (q (w 0x28c624e8a348eaf 0x2c1a562c0490455 0x16bc43e4ae381f2 0x10bc3244b0587ce) (w 0x2c1e16483d0885f 0x8341228aab0661 0x225412088629617 0x106c20e8a5c961b)) (q (w 0x16b4024802307e2 0xb941834a5d8b56 0xbac1b5861e961f 0x91410682811616) (w 0x1c5e35c87169623 0x29262be8a49081d 0xa02589c2e90045 0x15cc34b4b15847a))) (q (q (w 0x130c52e4b178c8e 0x29761f086290992 0xc624d9c0f91365 0x1ae4386415782ae) (w 0x1c3623f8a748d73 0xfc2529ca5304e1 0x16b42d7803d0882 0x297253ac21f152a)) (q (w 0x191413d824b067a 0x127c174841b0c3e 0x16b4024802307e2 0x19c10683e10b56) (w 0x2c6619e8a6e94bb 0x1eec23f80711491 0xafc15b80bf03ce 0x187c52e86410502)))) (q (q (q (w 0xba420e84370886 0x8c1f88083093e 0xf9c024821f044a 0xfcc1f085ab0b5a) (w 0x1922524c067041a 0xba430f862d159a 0xf841148023093e 0x29762eb8067041a)) (q (w 0x2c6412582730bcd 0x16bc22083f1008e 0x29242e78a7514ba 0x191c033820d07c2) (w 0x29761f385ae9493 0x1834566cb0305f1 0x2b8c1c080f91637 0x2c7e2878855163b))) (q (q (w 0x2c8632082ef0c3d 0x86c0118281093e 0x143c58e4b238442 0xf9c3058abe964b) (w 0x1e743a489db0956 0x143c2be876d0d62 0x8c1b9818a964f 0x1114224864f0502)) (q (w 0x29542eb829f0442 0x62e32385ab0b5e 0x12a4207860f02ad 0x3cc400818b07ce) (w 0x1e743988b2701c2 0x1ac4359870f0e92 0x1dac3b6876f0d76 0x21c40f3847f0afa)))))))) (q (q (q (q (q (q (q (w 0x8341f08b251106 0x8cc58f850f00ce 0x2c7c120823d07e6 0x143c12985b91492) (w 0x143c58e825282af 0x1bee37d82708317 0xc5435183a90d4a 0x8cc0368b0d001e)) (q (w 0x23ec41d83eb07ae 0x1934147837902c6 0x182c30784970c92 0x1d243ce86d30956) (w 0x1aec35886b30e1e 0x15f43b5876d0ede 0x79c287847f13b6 0x1a9657e84aa8d47))) (q (q (w 0x94a398c73b0829 0xa02351c1570d46 0x2c4a1c7c395071e 0x1cee1878309043a) (w 0x203a513ca270c9d 0x26a2524c8fd071e 0x26a62ea861706ca 0x8f41a38a490e75)) (q (w 0x2926033820d07c2 0x12a4589c60b0c99 0x2c7e35887490f3a 0x1a2a3c0c7830f01) (w 0x29244314b278a76 0x1a8c43e80f301c2 0x55e12981570316 0x1a8e480868d1205)))) (q (q (q (w 0x292631c8abd0c45 0x2af635189031202 0x159c594c18909f9 0xd1c39d4b2b8c7e) (w 0x2cb607080f91112 0x16b255ec5bb1579 0x109c1408b2f8bc2 0x92c31f864104a2)) (q (w 0x131c15e83230d06 0xf84311862515a6 0x2a5a598c067041a 0x95c2d685af0882) (w 0x2a5a599c20d04a2 0x16bc22083f1007a 0x2c841404a978b5a 0x2a5c110821b0046))) (q (q (w 0x8f459986290986 0x2474598886d0482 0x8342b983e11226 0xfec2dc85bb00ce) (w 0xa0424f8a829643 0x2a0e110821b0046 0x206c59ac51113b5 0x10c30f836d036a)) (q (w 0x109c1f8849d008e 0x17741f38b2d0502 0x197432d86510bbe 0x8f454185ad0b5e) (w 0x79c48b847f10de 0x19c10683e10d1a 0x2af459083fb0b72 0x144423f89da965b))))) (q (q (q (q (w 0x16bc40d80f907ce 0x278c1288ab31112 0x245c312820d047a 0x1e7c3684b3783ce) (w 0x2cdc4374b398e0a 0x2af45908b2d1492 0xfec2dc85bb07c2 0xc0c14d822a957b)) (q (w 0x1241f8843f0cce 0x94451f4b218b56 0x218c2ee8b20947f 0x187c31d85d5084e) (w 0x94410683e1147e 0x16e431184c30c4a 0x27c417d4b2187f6 0x1ac4596c7050e92))) (q (q (w 0x11fc07c857b0eda 0x7bc0624b3790aa 0x16ac1f38b369677 0xc9c268853b10c6) (w 0x9440f385b9067a 0x2fa59bc2530426 0x12421b84430106 0x2cfe2d58862967b)) (q (w 0x286c16787bb167a 0x92c15f82b710ae 0x175431d8427166e 0x19c10683e10c3e) (w 0x55c55e83fb0b72 0x9440f38a3f0c42 0x2cde12982331642 0x127c0118049167d)))) (q (q (q (w 0x19c10683e1166e 0x218a59bc2510b72 0x187c24e84270bba 0x28fc59b85cf0ca2) (w 0xfec2dc83e104a2 0x6140ff4a3f9642 0x7fe0248b3d0046 0x8bc11680450611)) (q (w 0x7540eb81ff0b56 0x194432a863b084e 0x7fe43485730c3e 0x14443dd8a7f0ffd) (w 0x1dac1e8857d059e 0xc5438786bb0e3e 0xadc1d581ff05b2 0x215c13982bf057a))) (q (q (w 0x7fe119820d0496 0x218a041c03b0105 0x3cc386422d844e 0x112c3ff83e70a22) (w 0x194c31d8427151e 0x8b401182ed0c3e 0x2ec24787bb00e2 0x21a42b983f307c2)) (q (w 0x1c3614f829d0526 0x46e08d822510c5 0xf9c1e8896d1659 0x1eec42a844b059e) (w 0x46c0f78aa9091e 0x6ec21380df01c2 0xcc4329863b0746 0xf8401182ed0c3e)))))) (q (q (q (q (q (w 0xa7443482130ae6 0x46c06f448f853e 0x1c3419880b70392 0x8b4011848f05da) (w 0x21a40ff82451622 0x131c106857303ce 0x1324261847f0106 0x2af45908a3f0c52)) (q (w 0x16e412983fb02ae 0xc22041c3e100ce 0x2a04140411b8536 0x28720e4c21705d2) (w 0x2c3416d89b31302 0x16aa0ffc23310fa 0x2a0c20e85cf07e2 0x7242ea861e845b))) (q (q (w 0x8c11681ff05d2 0x16e4033820d07c2 0x7fa116c23d0426 0x20c116821d0442) (w 0x84c51f86290986 0x20e1298157157a 0x187a0ffc0f905f5 0xa02116c3070caa)) (q (w 0xdcc1cb8a211136 0x2252247c233041a 0x1cec02385af134e 0x8cc10683e1091e) (w 0xe4134470d80ce 0x123c386873b0592 0x79c033820d07c2 0xb6417482e70046)))) (q (q (q (w 0x19c10683e1045a 0x2de05b89fa891f 0x2da386c7830e65 0x2cc13440b783de) (w 0x16bc40740b3816a 0x15f4207851107ce 0x1b4c359876f08fe 0x2d636a86b50e66)) (q (w 0x58a359c0f915f5 0x74205ac6b3016a 0x18f430f836d06ce 0x1ac13482d30502) (w 0x2b405b80b3016a 0x19c33481e70ae6 0x2ce1f9820d07c2 0x1ad631e8a770c3d))) (q (q (w 0xa9a399c0db05e1 0x109c3e582d30126 0x194432a863b0b5a 0xa040eb87330c3e) (w 0x19a405986b50786 0x24e106848f07c2 0x13f430f836d0501 0x109c32d86510bbe)) (q (w 0x24a059ca850b5a 0x24e2dc8241047a 0xdfc3998af31029 0xf0c30f82db1442) (w 0x175444d88830f9e 0x79c119809304fe 0x90411e848f0cd2 0x269a049c20d0b72))))) (q (q (q (q (w 0x9fe44d888305b6 0x19564d382db10f9 0xb3c13f80b3112a 0x130c24781e70126) (w 0xf8431484c70992 0x16e40338233041a 0x24e11e824107f6 0x22541d5893b10f9)) (q (w 0x173c059427f83ce 0x134408e827f0b5a 0xf9c4ed40b387c2 0x1a7c374821484ff) (w 0x80c1eb800f0d3a 0x1c0c3a381ff095a 0x48c38782cd0d76 0x24ec54389a7023e))) (q (q (w 0x123e1d580f905b6 0x15cc02580b7022d 0x19c10680230cd2 0x21f208bc88307c2) (w 0x8c046811707da 0x2361f08067041a 0x1ef41678a7d0ca9 0x123c4418427011a)) (q (w 0x8c01281e70466 0x2361f08067041a 0x226c2138a7d1129 0x127c24e84cb011a) (w 0x8341f080b30922 0x9041fd85b900ce 0x18344cf408d847a 0x1aec38787a7143a)))) (q (q (q (w 0x79c2bd876b0167 0x8cc44a847f022f 0x159421346558a76 0x19542d68a7d0b9e) (w 0x95c1a38621011a 0xfec2dc83e10126 0x55c55e82410106 0x204c529408d84a6)) (q (w 0xb341ba837f0ff6 0x288408f83db0596 0xb6c49d848f134e 0x2cd440040938756) (w 0x1bc049448f960a 0x1acc24780b500da 0x144413f409388fe 0x24c44a88030b5e))) (q (q (w 0x2882049c47f0d66 0x220c33082db06e6 0x2acc2e785d51136 0x2344f181e70126) (w 0xfcc1f08241047a 0xfec2dc8233041a 0x20c1298157157a 0x7540f787ba811b)) (q (w 0x24ec4d3811d059e 0x269a049c3ab05b6 0x1eec18682cf05b2 0x7540eb81ef033e) (w 0x7bc04481b6816b 0x8c16781150f76 0x132426581471436 0x24c42a8399016a))))))) (q (q (q (q (q (q (w 0xf844f783e103ce 0x1ac43a484b08127 0x15f42d7876d07ce 0x1ffc28880f310c6) (w 0x2c3a05ac47f03ce 0x2ca4213427f867a 0x21a44f786650bc6 0x1c8c1e8448f87c2)) (q (w 0x19442d688628cab 0x130c588848f0d6b 0x2acc31484c70992 0x91454583e107f6) (w 0x83443485b9016a 0x1f3e0c38370891f 0x199421385e30502 0xf844f78615093a))) (q (q (w 0x187a40ac8691516 0xc8c18f88150d6a 0xf84122848f1566 0x16e405a83fb041a) (w 0x14ec049448f90d2 0x215c15f82bd022e 0x2d4434848f0496 0x16e40338233041a)) (q (w 0x55c55e847f07f6 0x20e046808304a6 0x15f2046c0710f75 0x248a049c1631242) (w 0x177c2d640b5867a 0x1ad61f384ac891f 0x3e4543893902c5 0x21a6306866e902b)))) (q (q (q (w 0x226e18d893902c1 0x12a249cc9870da1 0x1a7400749ef8a1a 0xd1c553469d8d3e) (w 0x28fe120886c9437 0xdf41ba82cb14a5 0x269c036806f023e 0xb6c40a893b1442)) (q (w 0x21b41a38887102b 0x1a5c0f383ab0c4a 0x244433482330ae6 0x2af444f88c1109a) (w 0x94c0ab8083147e 0x1ac43a484aa8107 0xe3c11e886c82af 0x38407983091032))) (q (q (w 0x244c10681e702ba 0x244c1a3886c9227 0x1b3c38a831905b2 0x1d4c3ad86bb0d6e) (w 0xfcc44f81270976 0x2a6a489c4930466 0xe3c13f8309008a 0x187a53bc2e5067a)) (q (w 0x138c3144a7f81b2 0x15cc541c33d1503 0x239c12989130106 0x24d438149138106) (w 0x2a3e51f889e950b 0x49c4a289470975 0x79c5478a9b8926 0x244c44380f907e6))))) (q (q (q (q (w 0x244e129808311ce 0x12ea547c5110af1 0x2af616d8aa795ce 0x47425e4af3824e) (w 0x2c161df868a95f7 0x19342e3828f136d 0x183417083a90c92 0x150429e842b040e)) (q (w 0x15f418c831b07ae 0x1e6c38a84a90af2 0x1aec35b87470ed6 0x49c25d87530eb6) (w 0x10ae0f384930a1e 0x1db4586c6050af9 0xf9c25487490d62 0x143c2eb88950b56))) (q (q (w 0x1ac43b68ac69623 0x14ec4c54b218f3a 0x286c12582bd0d16 0xdcc1c3862d1006) (w 0x2c44590864f0c92 0x19c10683e110e2 0x124c28785b90b76 0xfcc119842b03ce)) (q (w 0x34c0668a609623 0x9fc18480450046 0x2d213fc2e5067a 0x5741e6811d0746) (w 0x1d2435886d10e42 0xcf44c240b58956 0x175456e4a6185ca 0x36427984a295bb)))) (q (q (q (w 0xcb456e861f0d16 0x38458c829b14c2 0xb9413f8373016a 0x18b4593432d841a) (w 0x1e743b9864d0af2 0x1c8439386b10d6e 0xf9c55f4a6187a6 0x124c287898a957f)) (q (w 0x1e7455f84a89643 0xcb442a4abf8e92 0xf845888241048a 0x124c2dc85bb00ce) (w 0x2d2196c1e70a1e 0x29dc40d80f3070e 0x245c44488a1048a 0xf840f3842b065a))) (q (q (w 0x19c119820d07e6 0x57205ac4930a1e 0x474196c4ab1272 0xfcc3ab80b48857) (w 0x80c10381fe816b 0x2d659280b49623 0x15cc593c3471501 0x2d40c588791653)) (q (w 0x94c04189131422 0x244c50880b510be 0x29da05ac2530106 0x12a20c5c20d048a) (w 0x182c54f491387ce 0x193c32688dd0bae 0x21ba53bc79d0e92 0x2cb64508a9f8482)))))) (q (q (q (q (q (w 0x3e40f38a9b0d1a 0x102c2bd4b3587e6 0x1d1c3b58163095a 0x29c43a986bb0d9e) (w 0xfcc2498b350a86 0x205259ac0f903ce 0x62421348158756 0x1b4e3ca86d2966f)) (q (w 0xf440ae8b3d8e46 0x20545728890967f 0x229c41988e111d2 0x79c3468233166a) (w 0x21c41208854902b 0x21e459ac8891332 0x8a5a0c23307e6 0xcf43ff8aa9155a))) (q (q (w 0x19c10683e10482 0x200c4cc881a9553 0x28cc0358af6955b 0x12143df81ef0186) (w 0x1b3c3b5857b08e2 0x266453887530d76 0x79c2b983f30a86 0xafc15e82b710de)) (q (w 0x2ab41cc8a1b0496 0x8341f983e11552 0x20545a080670466 0x94c04180b50d1a) (w 0x2b445384aa98926 0x2a6c5968ad18a86 0x124c554851101e6 0x2d434681e707e6)))) (q (q (q (w 0x20c5728aa984a6 0xf44301857c95cb 0x1d2435887210eda 0x287430684ab0cda) (w 0x8cc57288910756 0x2aa434688e903ce 0x3cc28880b50106 0x1e9e3d3870f04a6)) (q (w 0x183c50e8a831121 0x2d0411985730f4e 0x1a344748253102a 0x1c3c05a80831552) (w 0x12c4205857c8f4f 0x1d1c3b5840b82c6 0x3cc3d386bb0d9e 0x1e9e12981e70a22))) (q (q (w 0x202c1cc8a1b10bd 0x20545a08aa90f4e 0x19c10683e10d1a 0x2d61298083016a) (w 0x2b623d3c6390d09 0x124c5384815841a 0x25b64b687489507 0x15cc04180b51569)) (q (w 0x2d61f084008107 0x2aa611e808310b9 0x58a56cc2a30739 0x26843a94ae580de) (w 0x12cc2b984e29343 0x28841bf880895ef 0x292416d8ab311b2 0x138c43b81e707f6))))) (q (q (q (q (w 0x15cc1f088d3111e 0x94c2dd8233041a 0x90404186231552 0x20c42e8625068e) (w 0x2a44214848a9493 0x14ec29f87630a46 0x1bdc08b857d0d3e 0x9c43e2847f0ed6)) (q (w 0xb3c16586bb1012 0x1c3c1be837f06ea 0xc5451089a707f6 0xeac16d823d1192) (w 0xf84447834d1332 0x8cc106857307e6 0x2344417864700ce 0x79c34688d911a6))) (q (q (w 0x20c43b8a4904a6 0x2a46120885c8d3f 0x217234fc0830d3e 0x1a7e041869f068e) (w 0x20244da83770e01 0xb3416583731436 0x1dac1e883cd0afa 0x2344451882f0e3e)) (q (w 0x72410e80228e03 0x1c3c50e82d9045a 0x8f42a287010d76 0x130c23f885d022e) (w 0xf844cc83ab1192 0x19c119820d07e6 0x1a3446c88d30b72 0x94c0418a4903ce)))) (q (q (q (w 0x223a08bc69f0c52 0x20c08b81c99522 0x8b60418a90822f 0x21743e2823d016d) (w 0x13241bf82cf1012 0x28844d383fb098e 0x223c4cc82db1192 0x18a408b8877045a)) (q (w 0x234c46c81e70d3e 0x8cc2b983f307c2 0x1a34041825300ce 0x194454e40b79492) (w 0x296439d41178502 0x8b6106823d068e 0x83412582e514b5 0x12ec30783188d3f))) (q (q (w 0x26d630b8a128e03 0x1c02509c60f0975 0xc22380c70f0ea6 0x582524c625136a) (w 0x28a252dc3d3167a 0x2b1a514c62f0756 0x1ade39386b70ee6 0x15f42bc844f123d)) (q (w 0x49c38086bb0ed6 0x11fc3168a66889f 0x113c46484c70d16 0x9c437f86ab0e7e) (w 0xb3416583a3074a 0x236435b83d3079a 0xd1c44786291452 0x145c1c3885d0482))))))))) (q (q (q (q (q (q (q (q (w 0x20bc2dd823307e6 0x20c46b88d11146 0x113e12981e7016e 0x83411e838f1435) (w 0x113c404885d0d57 0x20c469806707c2 0x175c1098674889f 0x1c0c3cd864b05ee)) (q (w 0x182c38086bb0702 0x72416d8af3024e 0x2dc46b844f10ee 0xfcc11985b904a6) (w 0xe0432541c98106 0x113e07a816284a7 0xf8454b8b331531 0x234c033820d0ae6))) (q (q (w 0x1ade5038a868ceb 0x90411e86751199 0x72446483fb10ba 0x20c2dc88d71422) (w 0x4745194083816e 0x2de18a83190746 0x3020e4c1850361 0x18343264675811e)) (q (w 0x1c143ce86bb85f2 0xe0435b46b18d62 0x1b5c4e282f88d6f 0x25cc2bd46ff82ba) (w 0x240a48fc4bd0e0b 0x150c43749c58b5e 0x61406f4a1190be 0x2a461dc868a9437)))) (q (q (q (w 0x1aea54ccadd0502 0x15f235dc7a30e16 0x266c041498f931e 0x21e43468b349553) (w 0x13741f98233110e 0x2ace0418aa90c52 0x137442f8aeb10dd 0x8b434f82450d1a)) (q (w 0x100421183f30466 0x8344ab862909ba 0x8b61f0808300ce 0xf844368a751201) (w 0x108c559822d0b72 0x2aa431484dd0802 0x8b6041806707c2 0x119452589991111))) (q (q (w 0xd24200888710f2 0x188c31284dd1432 0xf841f98233045a 0x20c0aa85bb00ce) (w 0x1a7e06e84a2845b 0x2866541847f0e09 0x25aa559c543111e 0x20644b5c0ff0a22)) (q (w 0x239c299891d0362 0xd94320836f11ae 0x21ba575c5730c7a 0x217442f8a111432) (w 0x2cb626e86289433 0x2cd60418b338686 0x45a5a0c0790179 0x4c2d6848f0946))))) (q (q (q (q (w 0x45e1f783f10092 0x4c1f7c4a30c3d 0x177c140822b05d6 0x2d0e2d585af0ca2) (w 0x1a8c46e896b101d 0x1a340ec8a18968b 0x90459a83f3147e 0xa0404a8b449433)) (q (w 0x5cc195861f15d6 0xd0c1068037007e 0xca41958a3295d7 0x287c0db86530c3e) (w 0x19c1f0820d1516 0x128c50c8aeb168a 0x1a3423485730026 0x28fc20b81171686))) (q (q (w 0x19c200842107e6 0x9041228083166a 0xf842dc822d05e6 0x6144d64653841a) (w 0x194c5028023168a 0x83451f81171686 0x108420b824505e6 0xf84200846908ca)) (q (w 0x9042dc8b3500ce 0x217404183f3045a 0x20c1a186250482 0x108c5968400822f) (w 0x19c1f08343022e 0x2b142d541178106 0x16ba329c5dd14fa 0xbc4009822b07e2)))) (q (q (q (w 0x194c213863b0c3e 0x2ec21e848a940b 0x12742134a198186 0x9f44318653140a) (w 0xd2c125827304f6 0x83426e83fb0c52 0x20c2dc806707c2 0x9f608b822d05e6)) (q (w 0x194e42b899910bd 0x27ec03f895f0179 0x7a455687bf12bf 0x266455981d903c2) (w 0xf841f9820d0466 0x257c3e34a058cd2 0x257e0f081e91016 0xb3c3e3807f0185))) (q (q (w 0x257e4af83d10592 0xb3c40581f90f8d 0x76451083d106fe 0x1c3c3d4871f12be) (w 0x224416d83ab155e 0x1174232820d140a 0x19c1f0840108d2 0x20c11e82330cd2)) (q (w 0x194c13e8117045a 0x9f408b83f30466 0x2de16d80b68ca7 0x1dd43ad8a930975) (w 0x22841f980b70e2a 0x2ab205bc8e90926 0x124c3a78a8903da 0x2ab41678a468e1f)))))) (q (q (q (q (q (w 0x1c9c0f981ed0faa 0x2dc0ec870f0eea 0xfcc119823d11b2 0x45c11680830ae6) (w 0x1194346886f11d2 0x19c1f0840108d2 0x1c3e1a5886e816f 0x194c05b86251496)) (q (w 0xf8413e840108ca 0x2de04185bb00ce 0x1374314834b10d9 0x8cc4cc88e704fb) (w 0x20a329c89f07e6 0xfba13ec0b704fa 0x61c39981850cee 0x2a9c08e89ad03aa))) (q (q (w 0x124c210846508d2 0x83411988d70802 0xbcc03383e107e6 0x20c329891d05b6) (w 0x8b408b889f0b72 0x7b405b827d11ce 0x273c54443ef8106 0x11fc329c4930a22)) (q (w 0x78413e88e711ae 0x2dc11683ef1032 0xaf423281d4816f 0x5a41258401057e) (w 0x188c1a584dd02e2 0xf8410680b70c4a 0x2de08b808300ce 0x45e1c580ff1599)))) (q (q (q (w 0x8b61f982331331 0xbf213ecac105ed 0x1a7c30f43ef9606 0x73c1b487330c8a) (w 0x2da33bc3e11466 0xdb430f469f962e 0x133456b475b86de 0x7b433b44cd87c2)) (q (w 0x2a9c08b811d1036 0x191c1f9820d0466 0x23a4249891705e6 0x19de45082db11b2) (w 0x3fc3a787750d75 0x25bc3b3495f9512 0x143c563496f882a 0x273e0448b409333))) (q (q (w 0x11a446e8a5507e2 0x1f1c200841708ba 0x7640f081e91016 0x29dc3cf876d1332) (w 0x19c1f088e30702 0xe7a4ccc50f0c8e 0x6bc14a8a0586c6 0x29fa51fc0c1036e)) (q (w 0xa0456e817305de 0x83415b80b915c2 0x92c1db868a8173 0xede106827b0c82) (w 0x1fc1db839f0391 0x28fc04780b90186 0x83450f89cf0046 0x1ffa05cc2f30c8e))))) (q (q (q (q (w 0xa5c54c41c980fe 0x72406180bd056e 0x76410680b90393 0x190454840b983c2) (w 0x28fe03e8022852f 0x73c523c173030a 0xd2c16d8aa7023a 0xaf41df824b0f7e)) (q (w 0x19c50f83f30466 0x1efa53bc20d07c2 0x75408e813b157a 0x14cc05c87b514ee) (w 0x1084232845d08d2 0x8cc2008423082e 0x15cc03383e107e6 0x7644cc84930c8e))) (q (q (w 0x2b205cc1e903c2 0x6140e740ad857e 0x11a44e7802312ba 0x2e24aec46508ba) (w 0x16e4041869f0b76 0xf844ae40b9816e 0x257a53bc40112bb 0x257e1c084930a1e)) (q (w 0x724033820d12b9 0x117423481f312be 0x834200842308ca 0x26642dd806707c2) (w 0x2dc2dc80830d3e 0x1f2c16783ce8393 0xf9c34585ab0746 0x193425485d70c5a)))) (q (q (q (w 0x1c9c3d187490c9e 0x1dcc3b687750f3e 0x16e4287847f0afa 0x119405b83810b76) (w 0x72403383e10802 0x1a7c4cc84930172 0x2e62dc8083016e 0x291a0e4caa50975)) (q (w 0x11a42004749943e 0x1f124afc06707c2 0x7840f4880912ba 0x145c530499983b2) (w 0x7b43e28809059e 0x1c7c5164a1f83e6 0x1c040c987a912ba 0x7540e9811d0266))) (q (q (w 0x266435b83a3143e 0x83411984010842 0xe0403383e107e6 0x20c2dd895f052e) (w 0x257605b80b90d3e 0x4ec1df8a5f1309 0x266604185bb111e 0x26641a1834b10ad)) (q (w 0x2e434f808312ba 0xf8456b80b91192 0xaf450b40b980ce 0x18a41a1834b0496) (w 0x19c4aec4dd041a 0x20c2dd869f0172 0x1a7e1a486288173 0x16ec033895d162d))))))) (q (q (q (q (q (q (w 0x2afa4aec0b70106 0x14ec3cf868b0c5a 0x7a42be8b210eda 0x2666249850f090a) (w 0x215250bc0b91551 0x1ef250fc0b9047a 0x7840f4880114ee 0x19c1f0820d03b2)) (q (w 0xf841068a76945b 0x4cc0c94a4780ce 0x11a414b81d503a6 0x291c200842108ca) (w 0x291e0f9806707c2 0x222452389990f79 0x21e41f988770eae 0x26b40f687489333))) (q (q (w 0xe1c08e88010e93 0x1c9c3a983cf0976 0x1dcc3b587750f52 0x1d4e16784850afa) (w 0x1fc134829d0175 0x1d4c3de81f305a6 0xefc140824b12be 0x14ec4cc82970746)) (q (w 0x222450f8a2d1642 0xf841f9820d0eae 0x220c2dd85b900ce 0x21dc24980b70a1e) (w 0x257443c8083142e 0xa6c1d040b98172 0x90458c827f076e 0x19c1f0820d0316)))) (q (q (q (w 0x28fa0c5c5bb0b72 0x9fe185826905d2 0x23321dbc23d10b9 0x1a5c0c5824b14ea) (w 0x11944ab85730b72 0x108c05b8647076e 0x19c4ae83e10802 0x62e041820d0172)) (q (w 0xb9412582bd1491 0xede106873b0612 0x26aa39dc6471369 0x237424984bb023a) (w 0x19343ce879f0eaa 0x187c01d82290c5a 0xc2c28780230946 0x2954117475392ae))) (q (q (w 0xc2c3a9801307e2 0xaf411e83a10e76 0x16e41f9827304f6 0xedc0c583730842) (w 0x1004211841708ca 0x20c106895712ba 0x15cc3238a170172 0x2dc1f080670b76)) (q (w 0x2c2c06c84a28317 0xa041b2835f0c3e 0x8341728b190536 0x9fa1d0c5b907c2) (w 0xd7c140829b052a 0x92c4d486970d16 0x11941db818b0742 0x255c20084230842))))) (q (q (q (q (w 0x8344ae8a170172 0x15cc2dd806707c2 0x2e605b86470106 0x92c0c5c34b0c49) (w 0x2e40418067041a 0xe8609d833084ff 0x20c1dbc3430c49 0x18bc4cf44238172)) (q (w 0x223a3a9c5430e77 0x1374311422d845a 0x8b611688c90ee7 0xf843cecad315b5) (w 0x8b611688d89107 0xfcc26e875710bd 0xaf4441822d0c46 0x108c13f823d00ce))) (q (q (w 0x2dc2dd80830172 0xd2433b888892af 0x100421084650c4a 0x143c4ab862309ba) (w 0xafc15e8883045a 0x2dc05c842304fe 0x19c1f085730106 0x188a041c5bb0b72)) (q (w 0x2e647b80b789be 0x18941a1834b0495 0x83405c8883057a 0xaf43ce40b980ce) (w 0x19c1f0820d0496 0x175c2d688ea845b 0x1c043d4879b0c96 0x236c43d81270702)))) (q (q (q (w 0x2bca13fc7eb1126 0x225443e84238926 0x19de3f688dd119a 0x13fc3e28ae30f79) (w 0x7640f1859b0186 0x28dc543488395aa 0x255e44187df0702 0x1adc27f81d90b35)) (q (w 0x1fa4464887915c6 0x220c448495792ae 0x16b42eb89570fc2 0x11a434483a30cee) (w 0x9fc200846508ba 0x235a33bc3e107e6 0x227c4738af30926 0x2b7433b87f7110e))) (q (q (w 0x834119862d0c72 0xc6a33bc06707e6 0x1a0a441c3d1134a 0x95c12886770ac2) (w 0x205411689e3047a 0x19c2dd85b90106 0x236c574887a92af 0x14ec4ab87eb1126)) (q (w 0xfcc11986770d06 0x8f44f18067102a 0x20c116825104ae 0x23aa116c5b90b76) (w 0x2cc4311867789b2 0x1a0e2b686830baa 0x1a0a4abc4d90c45 0x16ec2dc822d07f6)))))) (q (q (q (q (q (w 0xc8c3ce422d8106 0x16ec03383e1045a 0x108c46c422d8c4a 0x188c211c4d911d2) (w 0x278c437468387e6 0x23dc45086831112 0x2e411682330ff2 0x1892341c5bb0106)) (q (w 0x2a7c341479d867a 0x20c2dd80b9045a 0x7442348b368173 0x8b61f0894d03aa) (w 0x1a0e2eb85ad1205 0x24741c0893311b1 0x2e404188f70d26 0x253643782411142))) (q (q (w 0x3e425683e71389 0x1d3c325860b11b2 0x1a0c3ca87750f42 0x253412887070e16) (w 0x90445084230c52 0x16e41f9823310de 0x23dc349891d0702 0x16b2211c0b90106)) (q (w 0x1c1e2d786838882 0x1fe426f870f0c51 0x108e04188f70846 0x165a387c4df0d3d) (w 0xd1c437474f88ba 0x253621188890c52 0x257607981db1535 0x90435588a11036)))) (q (q (q (w 0x136447488d910de 0x222438787f9129a 0x19c1f083f30846 0x108e04188f7122e) (w 0x1aae1c381db07a5 0x203408bc51d022d 0xb6c553811d0e92 0x1d26249820d0466)) (q (w 0x1d2443d8a7511d5 0x16e41f989f51196 0x224c34688f511e2 0x11a423288610482) (w 0x108c34888db0802 0x19c1f080830172 0x182c109827e8803 0xe0416d8af305ee))) (q (q (w 0x1c043d4870310f6 0x224c46d87eb024e 0xfcc1198401164e 0x90434688f50b72) (w 0x2e4211869110c2 0x2c8c54b427f8106 0x1a4434688f111d6 0x16e403383e1041a)) (q (w 0xfec4308241047a 0x2e4211869104fe 0xd0c1d040b98106 0xe2c28e874a84ff) (w 0x254c57e864c8743 0x10061c580ff0a3a 0x200a211c3fb09c5 0xa4c18345b981e6))))) (q (q (q (q (w 0x1c0614c86610c2e 0x12aa3a4c0a30185 0x16942e0494d8a3a 0x26662ab84ce92bf) (w 0x26a624e8551099d 0x19324d5c5610d0d 0x26d628e86a58d4a 0xcca4e2c0f30c5e)) (q (w 0x17ea4fac06500ce 0x16942df4a1788ce 0x17a41f985c4943f 0x28fe4e384ae945b) (w 0x291e0bd803902ed 0x38433186170611 0x292625484ad09fe 0x297e11983f30b81))) (q (q (w 0x237a530c1870361 0x26fa53ac8cf0926 0x1742e049bf8572 0x29fe01e85ae94ef) (w 0xc2a548c61b060d 0x1ab40074a938c36 0x2a5e2ac84d48d5b 0x275254cc0a303a9)) (q (w 0x8a418549d5877a 0x2a96160832e953f 0xb9449182bd0665 0x2aa64eb8670857b) (w 0x134208dc11b0615 0x1cac3944aad8ab2 0x2ace02081b68e53 0x289255ec29305a9)))) (q (q (q (w 0x18bc32642bd857a 0x271624989c4944b 0x16f255fc0ff1299 0xa642d64ac18b4a) (w 0x2b36317866c958b 0x18b418b83a30d0d 0x184c2d84ad38c1a 0xee43434ad58cbe)) (q (w 0x8ba56bcadd0502 0x2502117c041053a 0x17c056494188de 0x8be105822e815b) (w 0x1912178c20f05e1 0x17442fc45d58baa 0x100e1f084028bf3 0x128a2d3c3e50b4d))) (q (q (w 0xf7c1f844a387c6 0x92e106824a87e3 0x932127c20d049d 0x17442fd424d841a) (w 0x17962e785e48bf7 0x8aa2f3c5cf0bcd 0x82c118422b8416 0x191610689628463)) (q (w 0x26fa399c36d0e65 0x174450b49638416 0x8de1028236937f 0x168a1fcc3d907f1) (w 0x80c10a45a38b96 0x273e0fc89ce842b 0x295a1cbc3970e01 0x3fc1d047018b9e)))))))) (q (q (q (q (q (q (q (w 0x8b60f8822c8743 0x3a22ac54908a9 0x1a8400746a98d52 0x3e353800e8d43) (w 0x9c2353c6f704e1 0x1bf413846f78df2 0x1be639b841484e3 0x105237ec7390829)) (q (w 0x1cfc20a47378e7a 0x10563a084148e73 0x116a21ac7430869 0x1d84276445b8e8a) (w 0x13b63af84ec8e7b 0x168a39fc7790b45 0x1dec2d147418efa 0x1d0e3c586108b47))) (q (q (w 0x18423a2c78d0c21 0x1e3c308475f8f22 0x116e3d4845a8c23 0x1afa3a1c79f0e85) (w 0x1e0c21a46bf8f06 0x1d163ca8744886b 0x1cf236bc7750dad 0x1cac372473d8eea)) (q (w 0x1a9e3cb86a68dcb 0x1a8237cc7970df1 0x1e6437b46a18f32 0x1bf63cc86fc8def) (w 0x1baa361c7930d85 0x1e4c37846eb8f26 0x1cae3c9872c8de3 0x3a396c7930e7d)))) (q (q (q (w 0x1dfc138400f8efe 0x1cde3bf873684e3 0x1b7a35ec7690d79 0x1da435446df8ed2) (w 0x1ce63b487388d53 0x8a37ac71d0de9 0xf8c011441f883e 0xf7e1ef802287c7)) (q (w 0x8a38ec82b0045 0xf54011473f9176 0xf861f0802287ab 0x8a1f2c3e50045) (w 0x109401144198832 0x1d8642d8022884b 0x8a3b4c8b10045 0x230c0114775914a))) (q (q (w 0x1dee46380228ef3 0x8a3bec8a90045 0x22d4011477f911a 0x1e2e3f280228f07) (w 0x8a3c6c8ad0045 0x1f0c011478f90ea 0x8e40380228f23 0x109a010c021084d)) (q (w 0x742134017802e 0x109e10885a6803b 0x1c722d3c20f0e65 0x211c39f471d8402) (w 0xf5641683d48e67 0x1d021f2c21107c9 0x8242d1473f8412 0x1cb6104872c8b47))))) (q (q (q (q (w 0x1da23a0c81f0ec1 0x20c43ba4761907a 0x1dd642787788ed3 0x1df23bcc8530ef5) (w 0x209c3bf477b906a 0x1dfe42087828efb 0x1e323c1c7db0f15 0x208c3c7478b9072)) (q (w 0x1e3e3dc87908f1b 0xcd2011c7fd0045 0xe0440c47919616 0xb74529479386fe) (w 0x8445f479585be 0x1e5e4878017003a 0x1e6609f813507bd 0xc5a3cfc2410b81))) (q (q (w 0x1ee63d887a98e2e 0x1f0e2a9855d0039 0x1f962f282a30cc5 0x1ff610f82e90615) (w 0x2bfa403c9d50661 0x12e425e849b07ee 0xe041c388009057 0x1f963f2865e908f)) (q (w 0x16fa42dc94b1255 0x276417b48758482 0xae416180ba911b 0x22a60228306914b) (w 0x22b624b849514a1 0x22c628880f313b5 0x58c45ac9390961 0x230e28880f31177)))) (q (q (q (w 0x27044c389f105f1 0x1d2e58d874a918f 0x2bfa487c6390d0d 0x14fc4f44a17823e) (w 0x11dc23e841493d3 0x294e30a84d294a3 0x29ea52bc2e70f9d 0x29ee31d8565093a)) (q (w 0xba424f814701bd 0x105206fc10d030a 0x15f42bd850d0a8a 0x27a44ba857895b7) (w 0xc5a4bac5010a7e 0x2b8608f89e985c6 0x1404571c53f0af1 0x2bae2b6890e95d3))) (q (q (w 0x198a585c5630f2d 0x9c438c4b178c7a 0x3c362438d871a 0x14162828ae28e33) (w 0x1e5a571c4450cc5 0x2c66268856b0aca 0x31258dc0e30d51 0x183418a4b218112)) (q (w 0x5c00e87789647 0x23c05d4b27922e 0x11f42be4b31813e 0x285e0918a1688fb) (w 0x15f24a4c9591291 0x192c4884b358a1e 0x192259bc5c70b9a 0x15ac26a4b418b9a)))))) (q (q (q (q (q (w 0x2d16319864c9687 0x2d1e0a3814d117d 0xabe15682af0cd9 0x2d261ed83d70951) (w 0x2d2e2e685c90cd9 0xab41558b23055d 0xab61df890e8557 0x2962366c6cd0829)) (q (w 0x174610685d10582 0x193a591c5c71681 0xde45a24b41850e 0x1c6638c8106968b) (w 0x1a1a5a6c0f702c5 0x15b448e4b4f8ada 0x39c071852296a3 0x1cc439b8aff0eca))) (q (q (w 0xc3430b866281c7 0x17342e4866a8a47 0x2d5602483de96a7 0x32e07380cb0955) (w 0x5c010801d0ec1 0xa261448b4096af 0x2d525a0c69b0d0d 0x53c19b4b558416)) (q (w 0x2d6e364813096b3 0x1dea5aec6370cd9 0x238c0108017003a 0x2d7e0f78a9891c7) (w 0xf321d9c71b0765 0x58a38dc6d30e46 0x25643384b3d967a 0x2aa655483d096c3)))) (q (q (q (w 0x2d8e29885290f2d 0x25225b2c63d0cc9 0xec44f94949926e 0x3140df80be96cf) (w 0x2dae59e83d096d3 0x1ce255ccab90799 0x1cc25b6c5450a7e 0x2c9a5b7c5450a7e)) (q (w 0x1daa48bc9170042 0x15b446c4b2796c2 0x25642f4867096e3 0x2dd62b688c496e7) (w 0x26724c2c14f1309 0x11742454b778d1a 0x2dee287857896f3 0x2df6107820b060d))) (q (q (w 0x2dfe0b189210af5 0x2e0626b86190b81 0x2e0e38f8937062d 0xe142ed8a2707a5) (w 0x2e16173830c944f 0x17042de82c10495 0x19563698654970f 0x15e45c4c9890955)) (q (w 0x22a645483089717 0x17e25c6c9590cd9 0x2e3e4878a4b058a 0xf8a571cae316ed) (w 0x18bc3354b91893e 0x2e56372819a9727 0x2ea5cbc0a30181 0x11842fd4b99813e))))) (q (q (q (q (w 0x2e765a488a29737 0x133a322c64504c5 0x2e42df4b9f8ac6 0x2e8e33485bd1743) (w 0x189a266c0650999 0x106c29b4ba589ba 0x78454745378a72 0x2a3e1d583cc8a73)) (q (w 0x189a5d3c1110611 0x128c30f4ba98d26 0x2eb626f8ba89757 0x26525d7c9dd095d) (w 0x12325d8c4db027a 0x16c53b4bb380f2 0x2ed630584b894ef 0x2ede2bc89730971))) (q (q (w 0x1eaa5dcc14309a1 0xe2c494862f14c6 0x16ec1264a638a2e 0x134a126c0670582) (w 0x100a5ddc14313d6 0x127c26984d108ca 0x24fe49f864e977b 0x194a5dfc9871511)) (q (w 0x20c2df4bc183c2 0xf043434bc38b7a 0x2f1e2d285ac978b 0x2f26087807902e5) (w 0x2a925e5c5a50b55 0x9244af4aa5858a 0x2f3e2d28bc2979b 0x116a5e8c5eb0cd5)))) (q (q (q (w 0x24d42f583f508aa 0x5fc0cd445592b2 0x2f4e08a8a9e88b7 0x140c29e8499176d) (w 0xe1414483d28933 0x2f5609384ba8513 0xbe25ebc5a50c3d 0x76c37f4bd985b6)) (q (w 0x624402837f01e2 0x47444582db0fc6 0x4f427c84f709a2 0x2f6e27b84f909a2) (w 0xdcc1c086631181 0x12b43a886b91266 0x18843f188a301f2 0x2f6c1eb83db09ba))) (q (q (w 0x2f6e27884fb1116 0x21625eec1891009 0x2f864398bdf868e 0x7744614bdb97b6) (w 0x22d645a815c9187 0x2f8e07981dd0a22 0x2f9628e81db1451 0x1a4446088c5070e)) (q (w 0x2f8c4558ba90b32 0xf5c0dc8189100a 0x228c08e8bdb1116 0x13e427884f709a2) (w 0x28be03e8a2e9753 0x13dc27c84dd12a9 0x4745f18bdc92ab 0x2c1a5f3c7e307ae))))))) (q (q (q (q (w 0x1ac3a882670e52 0x3cc28888c30962 0x100c0418bdd03ce 0x1f8c4518be709ae) (w 0x13e421083d712aa 0xeac42c8bdb09ee 0x13645d449559116 0x1f8a583c9551156)) (q (w 0x25544558b071762 0x2f6c596495589f2 0x2c1c5d487e2960f 0x169c5eb88ae9753) (w 0x2d225d8c4f909f6 0x2f6e2878ac91312 0x2ec44f1868d1182 0x231442c84210806))) (q (q (w 0x22ac58387e312aa 0x25565d488a309b2 0x228c4aa8be709ad 0x2c1c5d484d91156) (w 0x2d224aac4f709f2 0xd1c4924b078a1e 0x21cc42c83d50732 0x201407080f9031a)) (q (w 0x23040f38be3128a 0x1b6409383d7160e 0x2f543aa89870eba 0x63645383d907b6) (w 0x228a492c1e702b9 0x17fc336418d831a 0x2314460862f0756 0x11c42cd86910d26)))) (q (q (q (w 0x17fe1eb83d9081e 0x7642ff815b0959 0x1c343aa898707ae 0x2f5455187af0eb2) (w 0x2f720adc3d907b6 0x56c451815d01e6 0x49c27884f71146 0xf6c5ea875d0db2)) (q (w 0x229c0c688ab07b2 0x12fe4a584be831b 0x17fe07985110961 0x2ea62a183ab1295) (w 0xd8c1a481890739 0x198c32f82a30c4a 0x228a27dc4fb09e2 0xb6c0c48805022e))) (q (q (w 0x2304312834910e6 0x25540c687e309f6 0x78456344fb9116 0x261c3b68189100a) (w 0x23025d8cb070a1e 0x25ac5d888c50d1a 0x1aea5f1c8a307b2 0x2304423851d175e)) (q (w 0xf6c5f188ab0d26 0x228c439880507ae 0x384089810f09f6 0x25540c687e3114e) (w 0xbaf9116 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(7,14794586003383372529668),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(65,1121523314164293729),(70,92368640614409),(73,29319845686869884097691656),(86,113260906021007),(89,1860056471401062438),(90,117661570228358),(91,140754200305817),(92,1121523314164293758),(101,12544200348019135275027),(111,118209647976595),(113,1382790497486574173689316830798016512346079236),(139,562996686222671901),(141,828761849185280148),(171,1878051627853299732),(173,41376785460678199742880341173704335385),(197,140754199847065),(198,616560336148647873008785350681),(228,1400667318371532822),(255,11363577184513824161817),(266,160531650748420),(277,810742502202318980),(278,70730462401132714161053846),(279,125355601207437),(280,1026919682631049348),(283,161631296610310),(293,819750800968704134),(294,131404995559591),(295,1035927981531652230),(297,1711436586065690677),(312,14794766160564486242338),(318,2287666510258040504352),(319,1121500773102272665),(324,14020966716625668907040),(331,140203706269883),(341,14094708658021262041135),(342,1153061709319749815),(343,1720444884831576111),(350,70728949673533180319285396),(376,837769598330101906),(406,27808430166941764950343700),(430,155039394127890),(454,2515281252579394438835855339831324),(455,8633927506343123763357),(459,9445872477612233072813),(464,563017029335293981),(473,14757962747159199006766),(475,140754199961753),(490,80273342496835),(495,887298196832829572),(496,896305396087570564),(497,950348591616016516),(498,124804368744580),(503,309512818251412942844479176724),(504,13691822212),(508,1468220762757849094),(512,4612235505416387600413),(513,126457663250566),(517,7140250064340488503568602849550356),(522,15053020595190753755202),(524,923326993851793540),(527,932334193106534532),(529,8523404687681248616600),(530,986377388634980484),(531,128658297356515),(533,45640344274212864353574932),(535,14020088513049064480837),(538,128452353245149422426816524),(551,10330415389651463372805),(554,15237582613719651319887),(556,15089914065743839068194),(557,85839452097665674579779604),(574,1585320401323008032),(583,1139536614974136484),(588,4612122917624860639254),(593,119861130453138),(607,314465182945350336091957682198),(614,14966907031),(629,3449173),(630,126941712488478997090025498),(634,1157563659545469103),(637,77380439920273358893137987),(642,12987079838376621506589),(657,77380587498732848476881044),(667,138553499295900),(668,1585320401457291293),(721,27112792130),(723,100067639189659),(732,6715317451105014849557),(744,1139542110049312935),(746,1144052860663316666),(754,130307430383788),(755,138554371571884),(764,131407076245678),(765,139654017433774),(767,12544222866020157857817),(776,1927607717301207090),(802,569510151105249558723380183174),(809,29319661241973535297241117),(810,154485544845344),(826,62870636653085369849487502),(827,1121521666105204832),(833,1031448573240713380),(846,14351864145614343290884),(847,136903694655641),(848,14499438098204019703812),(849,1157562008733728892),(850,37783433282889047305846804),(851,14352044302795457003554),(852,14942159955973048942596),(853,1441220603456757785),(854,15089733908562725355524),(855,7748447747163028619411),(856,15385147558008749203476),(857,810733700538114069),(858,1531332180906229780),(859,4611965271844411719712),(860,3547445),(861,15790975927630359339028),(862,3318029),(863,3481873),(865,3252501),(867,14462490561363849658374),(868,3252503),(870,10293760624173689438274),(873,3449113),(875,3514649),(876,3547417),(879,3318043),(880,2531613),(881,3514653),(882,3547421),(885,3252517),(888,3252519),(890,3350823),(891,14499618255385133416482),(892,14352044320389790793794),(893,14610298719827390726178),(894,14499618272979467206722),(895,18135842874288826065534996),(896,9298226478423836270728),(898,1544788004810915872),(899,125909249663140),(902,3481929),(903,136904298635417),(905,3449143),(907,3547447),(908,1703885830509216145507382959587332),(909,154485544943648),(910,80273342496803),(916,3547457),(917,3252551),(918,26643030082),(920,14610298737421724516418),(921,80273342496875),(923,14794766178158820032578),(924,14942340130748496445506),(925,1720444885033271351),(926,129661795582611912733114394),(927,27381227586),(928,92368775725188),(929,1878068121400131634),(930,1896082519909613618),(932,7674638264415596716168),(933,4612100396326377136148),(935,68010268698602297288614048),(937,14093884498192760496183),(939,4686035998007800537158),(941,124258908332187),(943,1945622115810689074),(944,125354124558468),(948,80273342496852),(953,140754200223897),(954,1134987379439861884),(956,1143994578694602878),(957,963850593599782998),(958,819735405523927094),(959,126453636186244),(960,3481969),(961,684627416702812184),(964,1860053722890649650),(965,1008886589873487968),(966,810728206269186100),(967,657604719426961424),(968,70730683699002957085638806),(969,138548934582325),(970,2150098842092411620113824656441348),(971,136354073264332),(972,7268841412844082880644),(974,140754199961781),(975,1040455772025577641),(979,1153061709319880894),(980,1950092727203282966),(988,1724912745834758166),(993,9408893443614701092999),(999,9224227824150620029085),(1010,9445872513899271258316),(1022,8449437547607555735699),(1027,631420148985217471730276384918),(1034,833265998501306502),(1045,983027757818548724375484547076),(1059,98966516506685),(1069,38386863152510234679238678),(1076,1720444882952634419),(1082,1071983720075288745),(1089,2287643989510319243286),(1094,2213848007116409045024),(1101,18740379517029239962648584),(1106,7047444454062500708488),(1108,846777897163571333),(1110,2150145892881844370974053398265860),(1112,29319587432472643843104793),(1114,27808430103891370167156756),(1117,27808430103891370167140360),(1119,136349240836228),(1121,3579051193653321211912),(1123,15384967400829514850324),(1137,981902380337037398),(1159,1153061709319749822),(1161,1531332181376016466),(1163,1144034165945630846),(1167,29319919505397767626555414),(1168,2892057),(1169,855785096552554646),(1170,1261061223655587860),(1171,6936804533563372576901),(1172,1720444885033271358),(1173,1540282755446382614),(1174,114860497212369227316109380),(1175,1720444882952806462),(1176,28412966809682178847457288),(1177,11363577188362450542617),(1178,3383639),(1179,3383607),(1180,2793753),(1181,25691961310803128658108438),(1182,3416445),(1183,37782916796576829731733536),(1184,131401304367238),(1185,130857387319462),(1186,10330568524683647590420),(1187,2810137),(1188,15237582613717973393430),(1189,12655038443398636167190),(1190,12544348966810663755796),(1191,1540282755446104086),(1192,1148557009912430812),(1193,1531274456680013844),(1194,75263712913288936754823235),(1195,140754200305879),(1196,3383679),(1197,3137917),(1198,3210116313280386670617),(1199,127008962560166),(1200,11363464594523139842073),(1201,1053947328648847525),(1202,8707854093673433104436),(1203,136903694655657),(1204,8449437547607555883144),(1205,38386973832974677473402909),(1206,2793793),(1207,12950091770787864870978),(1208,1153061709319733436),(1209,2892119),(1210,4685909893919564873760),(1211,1724931989905735712),(1212,1544781406935744532),(1213,12416622745),(1214,140204713124056),(1215,3121461),(1216,2548021),(1217,1148519072331514006),(1218,1148536114828992690),(1219,3416405),(1220,2892117),(1221,29319919527919614859722784),(1222,3514721),(1223,1445708812874547232),(1224,1445708813008764960),(1225,2629941),(1226,1013428677844287638),(1227,1720444884026638419),(1228,8302007728900404797638),(1229,12416393268),(1230,1153061709319864508),(1231,1720444884831944759),(1232,2810177),(1233,1148557008301686972),(1234,2629943),(1235,4685720720192743718944),(1236,1013430327178879174),(1237,1153061709118447806),(1238,8191061518541202309262),(1239,9335178522163913654413),(1240,1139534965237235890),(1241,11363577185613537116185),(1242,37783433251362199170162708),(1243,2150158270771006118241827568320546),(1244,846777897163399315),(1245,9445872513898734067869),(1246,1148536666665402521),(1247,139654017376430),(1248,3416373),(1249,101716168220726),(1250,38388006850642804537008153),(1251,2793781),(1252,1535756613347213332),(1253,25692699239112873404039188),(1254,25692699239113973116993556),(1255,7674552683927042113669),(1256,1071983718196240553),(1257,9334881264245931221140),(1258,9408893424920318804130),(1259,3137857),(1260,169878573416480),(1261,29319845709414273399390228),(1262,3514709),(1263,1391659019605147668),(1264,140204713124024),(1265,140754199945385),(1266,101166412488840),(1267,1013428677844189334),(1268,1396149973036482579),(1269,950360688727212182),(1270,9335052421375286984858),(1271,12544222866021097775172),(1272,1531270607113969684),(1273,14905446625006743552034),(1274,896317493198864519),(1275,8523224521153614774407),(1276,9445872513899069612189),(1277,76774980719648480066453646),(1278,115465033918152339079282710),(1279,84122774044758),(1280,703187724824897537175839735820),(1281,84122774044756),(1282,1135011022027194523),(1283,170978219360288),(1284,37783433305389451108917273),(1285,1391681012522254396),(1286,37783433282875301464145940),(1287,1445688469291941908),(1288,1144031964371361887),(1289,1540278906014556182),(1290,38388006873147058443141158),(1291,119988322814686348131360772),(1292,67707446749699107198189704),(1293,7748434238013413949587),(1294,1396185707164614694),(1295,130857387729062),(1296,4685743240939793858592),(1297,1062973767880474648),(1298,1711437685778513980),(1299,563000534177783840),(1300,4686035995257209282592),(1301,175925887238161),(1302,1040455769877504071),(1303,65288783422205409042309253),(1304,1017933926738911410),(1305,628941247698974383220416757902),(1306,1017933926403367090),(1307,1400688211777126460),(1308,37783433282875301464260644),(1309,1387154318989631508),(1310,129757741858885),(1311,11400502215452968648724),(1312,11363757346091440709657),(1313,3449175),(1314,3137879),(1315,7969822190145161576581),(1316,6896653167013176954001666823831620),(1317,1153061709319880926),(1318,3137847),(1319,38387896201690914952200230),(1320,15053020599039849799746),(1321,1130522268155822230),(1322,9298212981371668365508),(1323,9224227824150620053661),(1324,9335106447525834768546),(1325,2213825479221123923976),(1326,125909249327173),(1327,127008760193063),(1328,8117414171977224265876),(1329,38388006895683748747452445),(1330,1589839396126556220),(1331,37783433305410893599178784),(1332,1855551774141546556),(1333,15790975923781733097497),(1334,1387141674270367780),(1335,828762948898160788),(1336,12618144956902162448454),(1337,29319845709415373716619296),(1338,15436791891),(1339,127008760733831),(1340,1441221703438303264),(1341,139102919516317),(1342,1139536614974398628),(1343,1031448570488758405),(1344,1121519466880368792),(1345,12618144956902162473030),(1346,2810165),(1347,1396149973036736550),(1348,12544222866021097578525),(1349,9335106447525364908189),(1350,5132029052159598450640673999847564),(1351,1441221703773904928),(1352,1022420481855627428),(1353,1022418282630906004),(1354,623997044066210344282984095880),(1355,9408852906269715513494),(1356,8191210148874247389329),(1357,26297272838392927807021076),(1358,1126024165750956215),(1359,8449437547608159715461),(1360,1387177408264028180),(1361,3514711),(1362,1076461478293684399),(1363,26297162157928486757777430),(1364,4685968442362444513312),(1365,8633900483645847994530),(1366,9408852906269715611798),(1367,1396185707164639270),(1368,194067963543584),(1369,66497856797758229383905413),(1370,1153058408838643864),(1371,1540282755446382662),(1372,4612235516959716245536),(1373,193520556818464),(1374,97318457376933),(1375,12544348966810663952413),(1376,130857387729094),(1377,2287666510258040471572),(1378,1031448571361468580),(1379,193520556802080),(1380,193520556802073),(1381,228704928890905),(1382,1720444885033402430),(1383,123159866179671),(1384,38386973855493775927328800),(1385,93701196901639459355156502),(1386,77380587570812985120686244),(1387,77380661348778229326250146),(1388,1067457028019355804),(1389,67797767507680004997863488004987306016),(1390,1148555905367113890),(1391,4612235516959112167456),(1392,1396149973036507155),(1393,77380661434362020442513596),(1394,1261025489527668741),(1395,1544764912113598486),(1396,12987079838376621940768),(1397,1153061709319692478),(1398,1711436586065297453),(1399,1711436586065240109),(1400,14020088513050339409969),(1401,26297162157928486959104025),(1402,986407080080064662),(1403,119307212955735),(1404,1585320401456857105),(1405,1540314091997552710),(1406,3121493),(1407,14647012050793696116740),(1408,114860497212360430753120276),(1409,11400650838089163833364),(1410,1148555359906676919),(1411,1531292599292960835),(1412,8191210155471317213334),(1413,9408956492909435797708),(1414,1585326998728441888),(1415,846777897297813668),(1416,1387155418031349785),(1417,1711436584052219964),(1418,70730683680981960566825122),(1419,1153060607593251003),(1420,9150557956291044147350),(1421,1002751380351690879196421210116),(1422,563000536660877337),(1423,15385147558010427047996),(1424,62870636594536924620849285),(1425,208915598762076),(1426,563003285439946777),(1427,1589840494832894014),(1428,9187442418544758947937),(1429,1148538865957093533),(1430,136903627571353),(1431,1031448573240516772),(1432,53199119357155448965890183),(1433,136903627563161),(1434,12987070831176964505632),(1435,208924121587772),(1436,2531609),(1437,7674638254518985392264),(1438,1445673074249859080),(1439,2287612455515962130452),(1440,77078319285482020820205758),(1441,972895730905170070),(1442,208915598639163),(1443,136353871487108),(1444,186923151433795),(1445,210015244607550),(1446,10330559504839539228677),(1447,1153061709118365886),(1448,1135029716073300092),(1449,210015244607582),(1450,108312969494662),(1451,1053967671761682636),(1452,968378385771675814),(1453,14647102133781695447046),(1454,1720444884026376251),(1455,8191210148874046062737),(1456,1860056472475123774),(1457,1139547059999326365),(1458,1139540462862303419),(1459,1000293939048353528887267131426),(1460,7674638251220450508936),(1461,2287612455515962114056),(1462,122408425186410819356295234),(1463,119688342092277903713206338),(1464,122609975935060),(1465,1860118046267129918),(1466,122609975935043),(1467,1148557009912430780),(1468,123159329734855),(1469,12987070831177568526368),(1470,103366442524835),(1471,29319919473846178935898120),(1472,8523395679381877997718),(1473,1445689568937787414),(1474,846779546430898324),(1475,8523413684433464918150),(1476,1589821251701587988),(1477,29319919527918515347783700),(1478,1860056473280561214),(1479,9445881522747927675086),(1480,968389929234120836),(1481,1720444885033402462),(1482,130869614444426742494085140),(1483,7674638264415596716172),(1484,6493974569610130817159),(1485,139654017458350),(1486,22817767491),(1487,9408825884671951388870),(1488,9187550532427432124542),(1489,1148554810150936802),(1490,1153058408234418329),(1491,6936804533563976556697),(1492,12655038445049581330454),(1493,9224389970231691722898),(1494,1139547610023395481),(1495,616560334968056260542208188483),(1496,8080372030953013026883),(1497,7711666876494285709445),(1498,1540298698834763798),(1499,29319919527919614859411478),(1500,8191327264458147291289),(1501,65289927250955564112724121),(1502,8486475169633473290374),(1503,15385021453372368527389),(1504,3579060210201847570461),(1505,1121527164602957921),(1506,1153061709118423215),(1507,129757876101284),(1508,55616491367525793297211525),(1509,129757876101316),(1510,1040457421293019271),(1511,1121527164602982497),(1512,1720444884831944783),(1513,8449437547608159789189),(1514,12617964804669589348377),(1515,1126026915805282482),(1516,1387141674270367764),(1517,563003285440061465),(1518,120406925664284),(1519,136901614280771),(1520,136901613346868),(1522,38388006841621861051375641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2637238,get4 s2637238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2637238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19b25f1c1f50b31 0x1eac3cd83cb15e2 0xe043a187890e42 0x18bc1ee83db05b6) (w 0x2ecc0be4af18756 0x21cc1a481f50b2e 0x1a4c46288c115e2 0x14445ee4bb38d22)) (q (w 0x29c43aa89870952 0x2ec4460868d118a 0x2ebc27d8bb31156 0x10841eb83db07b2) (w 0x229c27884f70836 0x25540c687e31146 0x17a45e744f79116 0x2ece33888af175f))) (q (q (w 0x2f7655187af1166 0x231453885430756 0x13ec5d888c10d1a 0xf6c1ec84df1156) (w 0x6343f188a3114e 0xf520c6c88b12aa 0x6360c684f70322 0x2f520c8c4eb0951)) (q (w 0x2f8a27bc3db07b2 0x14e227dc69309be 0x14745a445398a86 0x2d264e382f892ab) (w 0x2ec634482c703a9 0x22f25f1cbd5114d 0x28c546418d831a 0x2a3645c882d0112)))) (q (q (q (w 0xc3a5f3c0ab03a9 0x1d3a5f4c345043e 0xf6425d474f8aae 0x15743444beb87b6) (w 0x28fe51f82f897db 0x8aa5f7c0ff05f1 0x6144024bf1853e 0x2f9e2af8be697e7)) (q (w 0x1d725fac5610d11 0x15bc00b47a98f52 0x9ec1b18ad715c6 0x22e4416819304ee) (w 0x12fa5fbc6390d1a 0x12fe1ed83d9023a 0xdfc257896d0799 0x25b61eb83db01fe))) (q (q (w 0x21cc454cbdf1151 0xeac5fdc96d17f3 0x14440f08363118a 0x2ff6402819317ee) (w 0x8da5ffc3991151 0xdf415586f70dde 0xf341e88a870c6e 0x1ca438b89590f12)) (q (w 0xf6c25487510e8e 0xf5c00588b71052 0xaae16d83ab07ba 0x229c3a389351505) (w 0xf6c1ec84dd0952 0x150c25f4c0187ae 0x30040ba813d114e 0x1f8c3e0810f00f2))))) (q (q (q (q (w 0xaac0ec81e703d2 0x2ff41d58bff10e6 0x30061a58858897f 0x30163468c038c4a) (w 0x2b8c11482230bc9 0xe6408a830d16ee 0x1bda111c6390d1a 0xe8c3b383d10596)) (q (w 0x243c1be83750a9e 0x1db45ba89330af2 0x261c45387290d72 0x3e42548a9b0ea2) (w 0x1f8c0f3822310e6 0x12fc462868d180a 0x20a41ed841107b2 0x2ff420983d7116e))) (q (q (w 0xf6c31687888447 0x98c42c441187ba 0x2abc1e882330592 0x198c34688c50756) (w 0x24cc03583730822 0x1c5c36c86b902c6 0x1d443a382130e52 0x79c07c84ad139a)) (q (w 0x104616d83d707b6 0x43c0db803702e9 0xf5426e81ed0827 0x222c45e84110fc6) (w 0x15ec3018670897f 0x1ca43b587af07a2 0x150c3ae89351546 0x4f425f454f9506)))) (q (q (q (w 0x1f8c1ec854f114e 0x1a3446283ab0822 0x1f0225fc88b117a 0x7640f481b70112) (w 0xd2c5d288a6980b 0x1d0c3aa88591506 0x198c3168639118a 0xf6c1ec8c05097e)) (q (w 0x1f8c08782db07ba 0xf5444588bd0822 0x2a0c4d083cc897f 0x177400b49a18756) (w 0x1e9c2f985f7084e 0x18e41e0865f0c3e 0x229c25189a1118a 0x1f8c45c83d90ee6))) (q (q (w 0x5da213c8a30822 0x229c26e813d1802 0x109c34688c51342 0x10443f1810f07b2) (w 0x5d2213c8a309fe 0x2a0c08e88a709ba 0xf2c38f89351292 0x1e9a3b9c3d90756)) (q (w 0xaec3b988c50d1a 0x2a3445280bb0592 0x7a42ba87c100f2 0x2a2c0d381a1084e) (w 0x1f8c08784bf06e6 0x13fc5ff88730822 0x22e44168bfd0446 0x63445e88a307aa)))))) (q (q (q (q (q (w 0xf044d541a19116 0x5a0d3c6930c72 0x88e2cf855f0876 0x109e34984df09f6) (w 0xf6c07c89df1265 0x2b5445744bf87ae 0x5c0ba84370076 0x109c2cf855f038e)) (q (w 0x12fc3f184df09f6 0x14bc1cc81a510e6 0xdcc1b1819303e2 0x16620e3c6931172) (w 0x2acc18642238446 0xb6c256887301c2 0x1d5438b8987062e 0x229c09384f70eba))) (q (q (w 0x109c3f1822309b2 0x199c46283ab03e2 0xf6c45c852f1346 0x88e0e3869307ae) (w 0x49c0ed80f31169 0x136426f88a70fc6 0x77c5fd442787ae 0xeac2ce84870f82)) (q (w 0x12fe27f84270abe 0x1f0407980711175 0x7640fa81f70fc6 0x13fc2958017097e) (w 0x2fdc1b788c50cc6 0x71c11188050326 0x228c0d088ab0d26 0x63444583d71172)))) (q (q (q (w 0x27e20d0c3d5117a 0x278c42c41c78d26 0xdbe1a486248447 0xe645ef892710b1) (w 0x6842d3836d0326 0x6861ea88bd031a 0x134a1b6c4870b39 0x21ca25fc4d108ca)) (q (w 0xaac46244fb8612 0x22ac0f386211496 0x135c26c84671146 0x22aa3b9c56b09a2) (w 0x198c34988a30822 0x2f843b984ff116b 0x13640c285348ee7 0x35406e856b09a2))) (q (q (w 0x21cc45a88b90042 0x37406787730612 0x22e401080db01aa 0x1f8c26e84be8ee7) (w 0x37445c80210ee6 0x177445744bf81aa 0xd2443947738cca 0xeac0de896d02ee)) (q (w 0x20145bb81e1118a 0x14c422288ab1146 0x13443b984ff0a56 0x35406e80cf09ba) (w 0x15e44c485fe916b 0x22ac451880503ce 0xf5c27f852b0a62 0xaac31084fa9177))))) (q (q (q (q (w 0x14ec0f388c509a2 0x22ac4518b770cc2 0x13fc29584451176 0x12fc45a87e30ee6) (w 0x36c06a80dd019e 0x78456888c4897f 0x1114455880516ee 0xf6427f852b0a62)) (q (w 0xc2227dc77307b6 0x15bc34347738692 0xe8c1d588c50d1a 0x2b444be88c4916b) (w 0x2fca45dc3db07b2 0x13fc45d894983c2 0x1f042af836c9177 0x2a6a1b6c1d903be))) (q (q (w 0x1b840cd47c181e6 0xb6c1bf80ff05f2 0x1f043f1877310e6 0x14bc40288a306da) (w 0x13fc45d88ab0d26 0x33c06d817f07b2 0x23144a4854e86db 0x1a4c34688a31156)) (q (w 0x22d41ec836d0cc6 0x21cc5ef830886db 0x1c5c18b82db0a9f 0x228c54488728dc3) (w 0x1b8409387e30ee6 0xf6c3ae8755130e 0x198a370c8051156 0x29c4462868d0a6a)))) (q (q (q (w 0xf6445581850dc2 0x13ec01088b507b6 0x14d645c80cf01b6 0x13fc29784271009) (w 0x14d434986631146 0x229c27d802106da 0xbe21b6c8b9097e 0x3fc213c7890e06)) (q (w 0xf741ed82db06fe 0x2014451854f097f 0x36e06d80cf030a 0x36a27dc4d91329) (w 0x5ca06dc36d0c5a 0x2b421b6c1f300fe 0x231229ac3db07b2 0x2524288853513c2))) (q (q (w 0x201426f88ab1146 0x1a34487454f830a 0x228c28885348dc3 0x6ec45586e1118a) (w 0x5dc0ec81f5037a 0x201406a80cf0a9e 0x13fc25741bb830a 0x1a4c385865f13ba)) (q (w 0x12fc45582f90c5a 0xf64451896b01fe 0xb6c1b983d707b6 0x28fa25fc34910e6) (w 0x228c1eb83db01fe 0x1a3431c865f09fe 0xb6c15184bf118a 0x6ec1a48873073a))))))) (q (q (q (q (q (q (w 0xd8c1b98185100a 0xd244b688728377 0x5dc1d589490a22 0x13ec0de8b751156) (w 0x137426880cf100a 0x61445180d501ba 0x6ee06d81bb114e 0xf3439089870bfd)) (q (w 0x13ec5ba88ab0756 0x6141eb880503b6 0x35406e84d11146 0x104443941bd86e6) (w 0x1d420d4c3990352 0x3cc2ff8511172a 0x228c4a481a9100a 0xf5c0de84d91156))) (q (q (w 0x20120d4c37302fe 0x24cc439839912ba 0xf6427b875d0d72 0x6a445388a306e6) (w 0x68406d81bb0fc6 0x36e45e818d1116 0x8cc10982c904c5 0xe0457982f707a6)) (q (w 0x21645ef887305b6 0x1ac35c87290c52 0x2f543ae86d902c2 0x49c0f383d907b6) (w 0x1f8c4c38aca8343 0x6ee26e81a9960e 0x135c0dec3fb1165 0xdcc5fc44bf8ad6)))) (q (q (q (w 0x193416c82db09f7 0xf741ed862f0f12 0x153e56487e28a6b 0x261c3b6850f09ba) (w 0x230445588bd160e 0x153a3b9c8a301b6 0x261c3b6850f137a 0x36c46088ab160e)) (q (w 0x14d446248b59146 0x27743d18773116a 0x3541ea8b070e8e 0x22ac287888b097e) (w 0x22f406d88c11146 0x228c28781a881ab 0x22ac06d88c10353 0x14d65c183cc897f))) (q (q (w 0x4f425f47738702 0x6f40dd84d4897f 0x22a20ddc50f0ad2 0x13ec32641bd86e6) (w 0x27743c487a305b6 0x23143178b070e8e 0x127c1f184bf0376 0xf6c41680d50c3a)) (q (w 0x143c45e888b07ba 0x36c46088a31156 0xe1c40240d5914e 0x21cc0de83d5030a) (w 0x1e2432682d905b6 0x23041ee83db0c5e 0x6ee4ee87a30e8e 0x13743f181dd158d))))) (q (q (q (q (w 0x3740c284d1100a 0x784586864e837b 0x1db42878805070e 0x2c1c4ee87a3130e) (w 0x12fe45188c11156 0x114114839f1809 0x16ac2d784450bc2 0x13ee1f684d10c32)) (q (w 0x13ec26e81e70fc5 0x143c23f857d115e 0x230458389870eda 0x228c45584bf030e) (w 0x22e40de83d5002e 0x2c1c4c3876d0a1e 0x6f645188c11156 0x143c0de813d0a9d))) (q (q (w 0x2c1c4c3876d114e 0x6f645188c11156 0x2c1c0de81bb16e9 0x230445188ab0a1e) (w 0x63444580d5114e 0x2f5a06ac0db117a 0x33c2d381bb8946 0x18940b98a950ce6)) (q (w 0x1ac2d28bcf0696 0x103c457885903b2 0x22e4459847f0afa 0x12cc287818d07ae) (w 0x261c3b6874d0e1a 0x2a0c4628beb023a 0x13dc3f188bd07b2 0x22ac5838747126a)))) (q (q (q (w 0x35445180db1182 0x2bc443940cf9116 0x188a0c6c34901ab 0x12fe46281bd8d22) (w 0x18a20c6c4df031a 0x33c0c684fb89be 0x222c06d88c1117a 0x153e1d5866c831b)) (q (w 0xf6c1ec84d917c5 0xf6c16d86108e9b 0x2f84454c62f07ba 0x87442c48b59546) (w 0x3840c2830b07aa 0x228c4aa84ad100a 0xf6c3a182d9116a 0x261c31783dd07ae))) (q (q (w 0x2a8c45488730eaa 0x18a45ef88bc9153 0x2304454874d116b 0x33c0c687e301b6) (w 0x222c06a888b117a 0x12fc06ac0db1182 0x25e206dc8bd019e 0x229c45184f701f2)) (q (w 0x12fe1eb83db09b2 0x1f8c445887301b6 0x36e45e80cf031a 0x231406d86910445) (w 0x33e45e80cf01aa 0x356267806509a1 0x10440f384ff0555 0x21cc45580db8fc6)))))) (q (q (q (q (q (w 0x188c4f184d909ba 0xaae26e80da831b 0xaac314834b01b5 0x36e0c686931156) (w 0x16f4123846b0bf5 0x90c4af418d8b82 0xffc42c88af0557 0x2a5c0c684d48e9b)) (q (w 0xffc2e0806309b2 0x22a61f885ae831b 0x1d36067874d1165 0x187c27cc4f90945) (w 0x6843f1869f0b4e 0x22bc2d28bcf0ce6 0x229c06780191116 0x23040de88ab0e9a))) (q (q (w 0x2eca0d0c6230d1a 0x150c55187af0756 0xf6c1ec88bb94e2 0x2bc445a88729293) (w 0x252445586931182 0x7c42cc48b5918a 0x68445a86229293 0x6863a688a71116)) (q (w 0x22ac26f84bf0fc5 0x29223abc3d90eae 0x3cc402839917be 0xf6c25f8873095a) (w 0x1d544c388c107ae 0x22ac26f87e309ee 0xb6c1d58316897f 0xf6c07c84ac916b)))) (q (q (q (w 0xa0c56b495d87ae 0xe9448f86f70a76 0x11fc11b86ef03ce 0x20a445c882d0be6) (w 0xc5c158800b116e 0xf6c5ea875d0e2e 0x228a005c12707b2 0x2f543aa898712ba)) (q (w 0x88c4398c030fc6 0x88e45383db07b2 0x2f3c33984f917ad 0x22de1118019115e) (w 0x169c45b88bb1189 0x229c1ed83d905e6 0x22de44580cf0e9a 0x22bc42c824312d1))) (q (q (w 0x11fc45dc40f00d6 0xf6453887590e1a 0x228a4b4c3d707b6 0x1d544b5c987160e) (w 0xf6c1ec84b712db 0xf5c1ec88ba92f3 0x22ec4b5872e9177 0x231434688c108fe)) (q (w 0x229c45b887312d2 0x33c3a682230c42 0xf4245bc1a11116 0x56c45d866d0c06) (w 0x21cc394870d0f5e 0xeac3ae87591546 0x230427b862f0eae 0x162c45187e3118a))))) (q (q (q (q (w 0x137c2c186910d26 0x88c31088b71156 0x1d3445380cf0342 0x1c40b040cf9116) (w 0x88e38b8a1c8343 0x19c2067c0cf1165 0x2740ea44f78756 0x33c45e409d8746)) (q (w 0x1d3630a8662819f 0x1d0a3abc61501a9 0xffc15548b785b6 0x22ee27f8b9c8557) (w 0x16ba4b4c2a50bcd 0x76c0ae496b8b4a 0x26865a484ac932b 0x1a224fcc3d707b6))) (q (q (w 0x230222fc45f08c2 0x1a4434988c515e2 0x29261c28aec947f 0x2a3629681f10b2d) (w 0x179a54bc1271169 0x127406a4ab38546 0x2b4634986229597 0x21ca56ac6231179)) (q (w 0x222c56a8a3f12ce 0x2a3a51fc859117a 0x1a442c188c502b6 0xf6c5ea875d0e52) (w 0x228c26c88a707b2 0x2f7c31284df0fc6 0x261c45d895d10e6 0xf641ed8bd50eaa)))) (q (q (q (w 0x137c3f184d9114e 0x7c40d883731146 0x201425688bb01c2 0x33c1eb88c112aa) (w 0xf6c5ea8755130e 0x222c26c88a707b2 0x28fc45184df0fc6 0x1a4c25f415b917a)) (q (w 0x229c451815b0c8e 0x15cc45e8a3f09b2 0xd2c5d2415b9116 0x247c2a188c4897f) (w 0x2bcc09381e70016 0xd2c43987e305b6 0x22cc5e7862513c6 0xf6c1ec847f115e))) (q (q (w 0x21640ad88ab1116 0x13fc20888c08017 0x79c4fc89db0702 0x278c43982db01f2) (w 0x13743f1847f10b2 0x2c45386231146 0x56c455888b07ae 0x10461c0864e8017)) (q (w 0xf6c1ec8bdd096d 0x22ac1d588058a86 0xbda45dc88b02b6 0x25e445549558702) (w 0x231434688c102b6 0x18a24bcc00b1176 0x19ec5e749f99802 0x15f40ec88b303a2)))))))) (q (q (q (q (q (q (q (w 0x2c1c45789870eda 0x1a3446080cf0a1e 0x14ec00588bb118a 0x56c455847f12f2) (w 0x25b45f5811d1146 0x22ec462868d1182 0x33e005815b1156 0x228a0d4c4dd0351)) (q (w 0x22ee0ad88ab17b6 0x6a445d89f90fc5 0x33c453815b1156 0x1974023830e82b7) (w 0x16bc2d68a7d07e2 0x19c20d4c347043e 0x36c45148bb92ee 0x22bc2d281a910e6))) (q (q (w 0x1a3446288b310b2 0x2c445815b1182 0x15ea005c0cf114e 0x2c45e40cf8a76) (w 0x36e10985b28017 0x9920adc1e10799 0x784561488b8486 0x25de24e8af492db)) (q (w 0x13424bcc3430c51 0x2fc42d54a3f893a 0x22f2547c6190b5e 0x2bb60058ad58686) (w 0x22f2578c24104c9 0xcda576caed0c52 0x4ec0054af3877e 0x20b44ea879095eb)))) (q (q (q (w 0x16ba583c00b1172 0xd0c5e58b07053e 0x169457a800b117a 0x1e441d18804960f) (w 0x16bc45588a7053e 0xd0c26f84dd1796 0x2c57a8aed1172 0x22f458388c50b4a)) (q (w 0x1a3431348059166 0x201640288ae8c4f 0xcca453c0670805 0x7d40bb48c58482) (w 0x16c02e8bba95db 0x124578885895eb 0xa02583c00b007a 0xccc19a82eb058a))) (q (q (w 0x22e441682410436 0x11042d688590016 0x1694583879907e2 0x22ac45988af179e) (w 0x2c41689f909be 0x42c1854799900a 0x1e6445e4805843e 0xa7614e822a8f33)) (q (w 0x1e660058ad50f31 0x20b619c821f14dd 0x251242cc3810799 0x253c18c48ab81f2) (w 0x5c01087689173 0x295a469c8d3003a 0xffc5c849f98772 0x6ba52bc4d509a2))))) (q (q (q (q (w 0x15d45274ad58122 0xeac3178a21142a 0x2c1e15d85fa949f 0x2c3610f82e7060d) (w 0x2d2621884e90829 0x1e7a5bac0490455 0x2a2c5b24b918b4a 0x1a345a74b658502)) (q (w 0x2c7a5a7c6390782 0x843c14b1f8a1e 0x1fce3f98017003a 0xc5a1b4c3690325) (w 0x24d449b8127129e 0x2e761af8280972b 0x2e96331865f0546 0xbe25d9c7170ea1))) (q (q (w 0x12745cf47958f2a 0xda61b481ce973f 0x8525ddc4e102ed 0x193a5edc6fb0dd6) (w 0x11bc2fc4bdd851a 0x2f7417b4bdf858e 0x2f7649e89c10712 0xe7e139827b073d)) (q (w 0x19c42f48bcf1075 0x20fc38b87b10756 0x25540814be18a86 0x15040f086f90d82) (w 0x15dc2be863107d2 0x11fc3af84ab0952 0x2144346884d0a1e 0x27044c3898d17c2)))) (q (q (q (w 0x81c38887150e2e 0x824101800d000a 0x1624988431052 0x2556101820712a9) (w 0x150c3088aa31255 0x2f8610482070926 0x140409685eb0d99 0x15dc4cf866b0a1a)) (q (w 0x1d145f0876b0f5a 0x3400482070f12 0x150c42188290412 0x1014254412d8926) (w 0x143437e86c68d9b 0x2874541892b0d9a 0x1c5c4c3893508aa 0x8143bb876d0ed6))) (q (q (w 0x20a40068009040e 0x18d424985431086 0x2072096c47f025a 0x15ec0f487b706da) (w 0x20bc23f8543025a 0x55431084dd1066 0xd2c40e412d81c2 0x4b609686290d8f)) (q (w 0x20841c089d912a9 0x7a403f87b68d9b 0x1c2c4c6857d103a 0x1f43fe871c8e8b) (w 0x2554410881d00ee 0x11fc287883b0e8a 0x213407086c7105e 0x1d1609688510d1a)))))) (q (q (q (q (q (w 0xdcc4108be91039 0x1ca435c83d312aa 0x143c2be87771076 0x5cc41781d908fe) (w 0xd2436647fd8c42 0x1ff40ba817903b2 0x208410f883a82f3 0x9a441787fb01fe)) (q (w 0x20741a5817303f2 0x5e416482cf0f6e 0x2144346884d0e8a 0x2bb2096c0e1025a) (w 0x4b441b84df0d8e 0x1f440e412d81c2 0x5e602c81330e3a 0xc640aa8005105d))) (q (q (w 0x2082002c207040a 0x21340be89550692 0x20dc26f869303ea 0xc6438889c1000a) (w 0x4ec09e88251066 0x5e408e8207040a 0x572002c0e1025a 0xeec19a41798e36)) (q (w 0x91450f46cd8472 0x1c764cb84b88e37 0x20723a2c22907e1 0xc623dbc625068e) (w 0x89424747fb824e 0x265e0ec857c8ffb 0x135a3dbc7b71091 0x29f24ecc61f0b6a)))) (q (q (q (w 0x16940d44a1f8452 0x20fc3db883b15db 0x19b23dbc849103a 0xfc25f0c3ab149a) (w 0x16bc01e8be38882 0x87c2d28a950b5a 0x211441d881d107e 0x185426b47b78f6e)) (q (w 0x13643144be98d16 0x2fce348862497d7 0x1fee10382050ff5 0xdb25fbc50f12a5) (w 0x1edc4244bf9868a 0x2fee240857c8f6f 0x16fc5fec4670169 0x4fc03b817297ff))) (q (q (w 0x20844e089549803 0x25544104c038f6e 0x1b1c4244c058f6e 0x4b43124c078fb2) (w 0x1edc410850f0e96 0x20dc34889aa825b 0x4743c4862d025a 0x21441d183190e06)) (q (w 0xe045578a8712aa 0x20841048207040a 0x1b1c41784930f6e 0x300c388412d9092) (w 0x81c1f7412d825a 0xfbe3db88210406 0x2092315c4df0c55 0xede424812d076e))))) (q (q (q (q (w 0x20dc287800507dd 0x1edc410838109be 0x18a442483b7105e 0x4b441288490686) (w 0xede1a08628825b 0x80c4d989810ff5 0x20bc1f7c7b71042 0x2fca363c12d0fb2)) (q (w 0x143c41b881d0682 0x124c38589dd0956 0x30143db882101f2 0x1c0c60247fb8fb2) (w 0x18bc3fd885092ab 0x82410389550f12 0x2094417812d0926 0x2ffa096c8490d8e))) (q (q (w 0x8261208b910b4a 0x1b1e41f8b911075 0x301a23ec50d08f9 0xfbe424862507de) (w 0x20743fdc3410c49 0xfbe42483ef104a 0x2c4417d80050fb1 0x1edc4108203040e)) (q (w 0x80e27183b6800b 0x2a0c41283f30d8d 0x1c0c49b8935155e 0x1edc4108205000a) (w 0x1a3441b8851103a 0x213442483ef0d26 0xd0c5d6412d825a 0xfbe2978662840f)))) (q (q (q (w 0x1d22096c12d105d 0xbac3e746c785a2 0x1f3e1f38bca8e93 0x1d2a41dc9c70955) (w 0x213441b83810a1e 0x3e4428868d0d22 0xd2c41287d9155e 0x8143118629076e)) (q (w 0x24dc41787b71042 0x2e9241fc81d0e06 0x21445758b4f0c72 0x18941a08825155e) (w 0x20844228201040a 0x80609688330f6e 0x21445578b5b16dd 0x143442682010d1a))) (q (q (w 0x5742bd84ff0a1e 0x79c07c847f1592 0x136426e88370fb2 0x340048205107e) (w 0x1edc41088431052 0x24dc417812d1066 0x1c2c4c686d70e06 0x144174009903a)) (q (w 0x2c4441040058012 0x26004882f0f6e 0x1f6426e80050c45 0x212409688330012) (w 0x2602483f0800b 0x169c0c485d50c3d 0x1e643f1400d8eb6 0x4b61ee85a28093))))))) (q (q (q (q (q (q (w 0x1cfa100c3dd0e59 0x11244b4420587ba 0x168e4ae804887bb 0x2012396c5c71691) (w 0xcfc600473f868a 0x1ede00c8bbc8f33 0x22c23ecc63915c5 0xb3451347e383ba)) (q (w 0x11562a48454900b 0x1f6239fc2e90e7d 0x11d422a47d98d1a 0x10fc22181b288ab) (w 0x1404286841488eb 0x140778b1a903b 0x208610086fa81df 0x19ac14782b506ae))) (q (q (w 0x1ebc59186491252 0x1d54551893d0e86 0x124c17181291256 0xd5c37d4825800a) (w 0x24a4335828f056a 0x24f43d78b230c92 0x4ac25d87551546 0x1b04361869d07ee)) (q (w 0xad600283110016 0x24a4147835716cd 0x24f43d78b230c92 0x1b0e00287551546) (w 0x2d4c324828f0df5 0x1d0c3c487ab0f36 0x1418983570762 0x40c0cb873c9053)))) (q (q (q (w 0x1d0c59182f5082a 0x19bc3d587af127a 0x12dc1fa82051052 0x2bfc35486ad0d86) (w 0xc44005812b024e 0x60215ac005056a 0x17ac39c84ed032e 0x2c8c494866b06ae)) (q (w 0x1b0c49e87af0dbe 0x24ac3aa8aa31486 0xc440058825056a 0x6061f483eb0926) (w 0xc4c35682050f11 0x12e449483f70252 0x2c49a8959096e 0x12aa0cbc0050622))) (q (q (w 0x1e6c3a3864d0302 0x60624983eb032e 0xec414788210c21 0x1924326831306ae) (w 0x1e8c25c892916a6 0x1d1c4ee893512b2 0x1424981810952 0x65e3478a4a8303)) (q (w 0x6da147c9c705fd 0x26ea117c22f03e2 0x22e215ac63b0a52 0x166217ac937126a) (w 0x251c495431389ca 0x2bf44a643b182ba 0x13b6306860f0c9a 0x1b0e1ab83590629))))) (q (q (q (q (w 0x187a39ec8fd16ad 0xd145d348218c72 0x1dc11f8264904b 0x1bf43b3854c9053) (w 0x1bf624e84d68a9b 0x7540eb81ed0325 0x4a417183188327 0x146421784a88ecf)) (q (w 0x40a217c93d130e 0x40e002869d0d82 0x187a417c5f30b85 0x17cc34548338ce6) (w 0xb6c1c08a4e906f 0x210e3468a4a907f 0x49c094812b0205 0x211629786648207))) (q (q (w 0xf2a424c60b17a1 0x21361d582db1706 0x6c416182a11739 0xa860e889ad035e) (w 0xc5c18a8055025d 0x16402e84d4825f 0x156c0a38a568587 0x19aa428c01f0026)) (q (w 0x73a458c6350a8e 0x15244db48b983ee 0x5a4a3c0050a8e 0xab24a6c489090e) (w 0x177c32f42ad8d1e 0x1434e49558fca 0x3e002800e8d3b 0x22b2350c0050d41)))) (q (q (q (w 0x1435648ad800a 0x25760028afe8d5b 0x27ca354c0050d51 0x1422c4969800a) (w 0x1bee00286fa88b3 0x1bda353c0050d4d 0x1413846f7800a 0x20ae002882a84e3)) (q (w 0xe324c0c005136d 0x14071438d800a 0x1c66002871881c7 0x1e524dbc005142d) (w 0x145ed4795800a 0x1dc11f8266800b 0x1fbc03f87cc9377 0x232426e87e693e7))) (q (q (w 0x42408788be942f 0x1aa43798236944f 0x2b8e3548968949f 0x2b0a57fc9430665) (w 0x169443a4b1181f2 0x85435486ec90eb 0x7e403f817a9637 0x2284421889e9693)) (q (w 0x14f42808b8a969f 0x2d6e09383b096af 0x8400b801d0f15 0x1ab420a478b91e2) (w 0x99c01d826091e3 0x2e0e078880896cf 0x2e76200860d022d 0xa9615282a3036d)))))) (q (q (q (q (q (w 0x170c58ac20d1629 0x5041618174974f 0x295c20184d48587 0xbe40188b1a977b) (w 0x9ec1ce4bd185ee 0x9c41d94bdb84e6 0x2c3e19c8b0e8767 0x300612183ff0b81)) (q (w 0x300e2a0853d0e61 0xcc4555c2391555 0x201a602c341066a 0x2a7a403c3351556) (w 0x1a2a54fc1130676 0x10ec2cb4aab93aa 0xdfc5f74c07888a 0x30261f488f097df))) (q (q (w 0x302e16d8127062d 0x16ac004c0090b59 0x10762e985cf083a 0x2d22e7c2330b7d) (w 0x19c2de45d380ba 0x150c0c04c0d8b7e 0x3340be41818c5e 0x1b640af4c0f82f6)) (q (w 0x304e2ed89809823 0x2bea17ac12705e9 0xfc257dc33707e6 0x84c2d64c15808e) (w 0xc643078bd4982f 0x16b45ba85aa9833 0x306e087817296eb 0x64a60ec1290971)))) (q (q (q (w 0x307e00c806500c2 0x64031805f0325 0x12a401981028327 0x40e26c80b48067) (w 0x1162610c9eb09a1 0xf2a611c37506fa 0x79c1e84c259326 0x424099836c984f)) (q (w 0x73433e89ac9853 0x4e405e81730346 0xefc4d541a3813e 0x53c4f584d68cfb) (w 0x30b609e84d49857 0x2602503ca071815 0x8cc5574c2f859a 0x30ce1a586289863))) (q (q (w 0x15da20ec41d11f9 0x12a247ec47f0a86 0xb6418a4c358926 0x2cf659e83d2986f) (w 0x1cec4a5894f0f71 0x295a3dcc3ab024e 0x252e0fa813d148e 0xbe24a7c0610805)) (q (w 0x47c0ae4c3986e6 0x30f623f85769877 0x15e42bd850314a1 0x48409286ac987f) (w 0x310e03280b49883 0x31161c282cd0795 0x2162623c50d1301 0x14460c4c4983ce))))) (q (q (q (q (w 0x1bba60cc12700a6 0x8dc1708c4b8dee 0x312e6258236989b 0x313e1d683a712d1) (w 0x10ba628c0ad03a9 0x4c1f84c538926 0x315e27f865e98ab 0x306a62cc2330635)) (q (w 0x4ac4ae4c1b80fa 0xf1423e898098b7 0x3c3654c5d8752 0xf41f846cb825e) (w 0x31861768a1a98bf 0x318e5f7860f1511 0x318a632c4ff0af9 0x2572631c6b9130e))) (q (q (w 0x15841564c678202 0x31a6347890e855b 0x1cde39b87650a41 0x57a3b2c3e90829) (w 0x124c25684bb080e 0x31b60ed816298d7 0x1e9e2f983c10f4d 0xcee088833b13a5)) (q (w 0x31be1f583f511e1 0x23c2638c2490b81 0x142607e85090a36 0x146e2e685cb0f11) (w 0x19bc22986350829 0x17b433844538ce2 0x23c604f80688f13 0x14843b183f50df1)))) (q (q (q (w 0x141c3984521885a 0x14bc40746f98a32 0x1d94254476391d6 0xfa41fb8c6e8ecb) (w 0x106020829c98df 0x142214ec13f0ee9 0x17cc0cb450981d6 0x27a609489e898e7)) (q (w 0xa0263ac5df0455 0x10743c84281883a 0xaf620e82bc8f23 0x2a2a54ac41d1529) (w 0x10741c74a8b883a 0x295620e8a54871f 0x258a116c41d0459 0x10744ea4963883a))) (q (q (w 0x296620e8a5893ab 0x5a56bc41d15ad 0x107400e4017883a 0x8620e8020803b) (w 0x2e923e1c41d0f85 0x10745b24ba5883a 0x253620e894c96cb 0x3012150c41d0541)) (q (w 0x10745554c05883a 0x2e9e20e8ba69557 0x201a58ac41d1629 0x5c3c6441d883a) (w 0x31de1d48968900f 0x31e600b80210ef9 0x201a63dc0210ee9 0xc2a403c021003a))))))))) (q (q (q (q (q (q (q (q (w 0x107263ec20f0416 0x843a0441d877e 0xf041404c7f802e 0x21c407c87e09903) (w 0x3216044804a9907 0xbda643c0530975 0x11641024c898c1a 0x5c00e8c7a9917)) (q (w 0x2f4414283ca98f7 0xdf44b44c8d85ee 0x3e443d4c8f86ea 0x32243264c918fd6) (w 0x2e9429587f29913 0x65c48785f30be2 0x324e34786390fb6 0x325609583f70975))) (q (q (w 0x325e52c83c1121d 0x2ec264ccbdf03a9 0x3fc3ef4bb18782 0x1fb264dc6b30fae) (w 0x179264ec87d01f2 0x6dc332808f0122 0x20de1e08836993f 0x328600f80150ef9)) (q (w 0x61414080950ef9 0x32840db81b1030e 0x328e5d88ad69943 0x32960f681f51019) (w 0x329e0f681f30f69 0x25aa654c1ed0ffd 0x7c464d4cab843e 0x2a2c16880ba995b)))) (q (q (q (w 0x2240d781b70386 0x32c605180ba995f 0x25c63478a8b12e1 0x32864138a8b1941) (w 0x6c404781870501 0x852659ca8b036e 0xab442b4cb58dd2 0x87c5874cb790da)) (q (w 0xeec1da8280961f 0x185c10f8c9e876b 0x327e1cc8309061e 0x215c3ff833b10a9) (w 0x8400e80228677 0x7a457c4023802e 0x32e614d866695f3 0xa822dcc5b90fc1))) (q (q (w 0x29643314cbb830a 0x43408a8782997b 0xa7444f4cbf8fae 0x330617688c4853b) (w 0x2a2a661cc7312e1 0x16944d185c1047a 0x14bc6614cc58a5e 0x31fe00e8c7e9987)) (q (w 0x2c6a63cc01d18f1 0xa0201ac03506fa 0x8da530ca8b14c2 0x1d9c4f48b1b8562) (w 0x26c30b89ae8ecf 0x6dc1848c9f042e 0xa024d7c927061e 0x1ab43b24c9f86e2))))) (q (q (q (q (w 0x4e40b945098a12 0x4cc65d476580ee 0x3f407585089977 0x3f6159823681d7) (w 0x1ab2159c3eb1811 0x12b2284c0e701ee 0xf5c1594c098566 0x33262f6866c998f)) (q (w 0x21d265dc01f1975 0x3282665cb91137e 0xa02650c23d0486 0xf2a666c3b51612) (w 0x257437c42af855e 0x33462808c6e999f 0xbe4669c28b0429 0x3f43384cd585f6))) (q (q (w 0x152415940fd950e 0x33664ac854e99af 0x16fa5ffcbff0b81 0x3cc3fa4cdb937e) (w 0x3cc3f54cdd902e 0xb144df4cdf901a 0x2e22671c33519c3 0x2e2624985390a22)) (q (w 0x26d631783871369 0x138a5efcbdf03a5 0x7b43cc4ce58d26 0xfbe34983ee99cf) (w 0xcd44a18ce10f3d 0x21fa670c3330c36 0x123a5d7c66b175e 0x1c43e84ce98436)))) (q (q (q (w 0x4cc09c88be99d7 0x33be293879699db 0x33c624384890f2d 0x27e61408add13f1) (w 0x124c25689391289 0x2fee0f48bfa9273 0xcb2679c55f0f2d 0x159c3cb4cf583b6)) (q (w 0x150c5d4892a99ef 0x33ee5518c6a99f3 0x1c4438a89870dae 0x2cc603a8b3099fb) (w 0xa0267fc5df0501 0x29645868a91091e 0x2c361328269056e 0x60264bcc97061d))) (q (q (w 0x17cc5d141818a1e 0x27e61c789f89a03 0x340e03e80770ee9 0xe3c14082e71049) (w 0x341e5f185ac9a0b 0x31f464b4d098b5e 0x342e3948786992f 0x99a445c88b11f1)) (q (w 0x16fc5ff82bb00ee 0x3414412823d0c36 0x17945bb4d058732 0x82c6824d0d8fb2) (w 0x17a42df4d05842e 0x262447e4d0f8cda 0x12cc68288f89a23 0x23f44b98a709a0b)))))) (q (q (q (q (q (w 0x14ec1e086e092e7 0x784686898b14b2 0x12c24b9c9731206 0x4a44c382b301d6) (w 0x7845db876d12ea 0x1a8c2a188fd0756 0x25cc1fa83f70c4a 0x3ae32384930a22)) (q (w 0x23ac0758d05101d 0x3ae10b820b175a 0xc3c549865d0b59 0x87c4f28b0c8567) (w 0x23f628484148d47 0x19b403785ed149d 0x24d44ac815f192a 0x49c3a887470db2))) (q (q (w 0x262e608875c92e7 0xc5c18d860d12e5 0x1c5c09383ab15c2 0x11c5f149738ea2) (w 0x9824f2c5af0b5a 0x2f0c52c85d10576 0x278a586ca93061e 0x85c1404be38d1a)) (q (w 0xe3c184830f05ce 0x2cc61698b30842f 0x33e2608cc1902c1 0x17646094d05824e) (w 0x3436099878c9827 0x344e293852d0041 0x2d411e85fb0b79 0x34144384d1597fe)))) (q (q (q (w 0x124c4b984ac9a2f 0x26e243809a9a33 0x2a6a68dc1890f2d 0x58268ec93918de) (w 0x347e03882cf0caa 0x152439b842d1a31 0x76c2cc868f1236 0x13fc479891903b2)) (q (w 0x2b8468e84e90a76 0x13943fa812719fa 0xf4268cc4e90966 0x17dc3454d1d8596) (w 0x348e1f88a549a43 0x21fa692c6391355 0x2f5411983f312be 0x1d1c38b89350636))) (q (q (w 0x347a693c1270ea2 0x14bc4a44d1f83c6 0x34ae6808ad69a53 0x33ba696c5f1032d) (w 0xb9c1404cef8a5a 0x33de2b78cf69a5f 0x34c6292852b100d 0xfd439d8a45156d)) (q (w 0xeb41574a458a92 0x34ce036815e855f 0x94a69ac24119c1 0x33f46054d378bfa) (w 0x34ee2f880b49a73 0x2b1610d8ac504c5 0x323269ec185117d 0x31aa69fc7290d72))))) (q (q (q (q (w 0x1c2c49a86d713ba 0x35064998c6b8e06 0x8226a1c24117fd 0x13ea6a2cb9100ca) (w 0xed46024d478696 0x35060938d40980b 0x19ec4a14d4981f2 0x352e12088c5066a)) (q (w 0x2e226a6c9f507c1 0x271c5f74d4f81fe 0x354e16d8a891aa3 0xbe260dc1ed1835) (w 0xadc1274d5598d6 0x355e14c85e6849f 0x10426acc2330631 0x356e28e8bef12fe))) (q (q (w 0x26026aec5eb1301 0x2afa6afc5190a0e 0xee45844abf9aa2 0x28944ad87529613) (w 0x1c41678b3c92b7 0xeec19b4b3d83c6 0x35861df889c9aa3 0x262625589890aed)) (q (w 0x350a6b1c5530f2d 0xe046a04d438296 0x34e26b2c0f91a83 0x13fc0ab4d398756) (w 0x27045f741578e22 0x25262b089489acf 0x311a13fc3bf04fd 0x14f41be83750752)))) (q (q (q (w 0x352449d832d08a2 0x311e0938a9b16b6 0x205a6b4c6f11805 0x24ac5178755177e) (w 0x28be249811d19da 0x24dc4ac86ef01f9 0xbec1f587030d42 0x2efe1d582db139a)) (q (w 0xf426b3cd670e21 0x15ea6b5c1e9059e 0x1dac18b82f9078a 0x1d7449a87170d72) (w 0x12ea6b6c2db1256 0x2fbc25684ab0a42 0x1c544e089871546 0xb6c24983170e22))) (q (q (w 0x1db462e83168a43 0x261c1be83750e2e 0xb6c25689a10ea2 0xb4c168828098bb) (w 0x1ea63d4892a9adf 0x12140f489911ad5 0x1c5c4ac80fc9323 0x57a07ec7770ed6)) (q (w 0x4943688755190e 0xbe401a81fe990f 0x79c1d8403581f2 0x1db455d4d7181f2) (w 0x29443824d73930e 0xb42038c41096e 0x24d463784b6880f 0x124c20381630d9e))))))) (q (q (q (q (q (q (w 0x35cc2568121117a 0x124c07c81e716ae 0x2d42e244079ae2 0x353c0f688168e0b) (w 0xe9463b4c419236 0x151c1d5852098ef 0x25c629789708a43 0x10c4d08373036d)) (q (w 0x2fba6b8c3f107ce 0x14bc40b80ff1076 0x2f14545483b89fe 0x2f1631c884b0cc6) (w 0x33da4cec5df1339 0x18e45e2865f0bba 0x14ec2728d28978b 0x34a647981550966))) (q (q (w 0xf143ae86b91265 0x3e45ad892b0f52 0x22aa6b9c12705b6 0xb6c0ed8bef1672) (w 0x205c6948d729157 0xdf44994d299156 0xe941d489c108b2 0x24ec19686d1103a)) (q (w 0xcb60f389250a82 0x22d269ac3411a69 0x9926bac75d0e2e 0x1d4410987171862) (w 0x3022618c4ad139a 0x1dac4c384550b46 0x2d5c23f857b0eda 0xf9c4b545a38926)))) (q (q (q (w 0x32540958d7496af 0x225c10388ec9813 0xfac3568204840f 0x198a102c9a1084e) (w 0x9ec116863b073a 0x26fc1628065003a 0x257c2df8bff07fa 0x16bc2ef85dd04a2)) (q (w 0x12ac1f384ff1796 0x189424984b3095a 0x4942d14d758b4a 0xec60f383b10242) (w 0x31e26bbc34b1759 0x31cc5d285250a56 0x225c31c890f0be2 0x22844138893169e))) (q (q (w 0x228444985610c8e 0x35dc3fc4b4f8ff6 0x14945d24d7991ee 0x18e44878c9318e6) (w 0x1fbc3f585610fb6 0x206a649cd790316 0x62c3fc4d7b81fe 0x169c0c28baa9afb)) (q (w 0x16bc1f389389757 0x198c10983c50c26 0x33f41b989b31816 0x14bc6a4890318d6) (w 0x49c455881b01f2 0x2c249832c878b 0x49c6b980f90622 0xcb41e288f6865b))))) (q (q (q (q (w 0x2ffc00883f0878b 0x84c119896b14fa 0x35fe4d983191273 0x55e60581571749) (w 0x2182573cae70971 0x12b26c0c7dd175a 0x277453884ab19a2 0x124c381870b126a)) (q (w 0x27264e484aa99a3 0x360e232845d0b35 0x17d4235846f13f5 0xb1c519895e93f7) (w 0x28ce2fd82c1058a 0x34462498d110955 0x18e4342846b121d 0x186c30c8a1a8d0b))) (q (q (w 0x27ec5194a1b87ca 0x36165fe8b869467 0x177c2478b550b55 0x11ac4d68ccd030a) (w 0x4ec2d285f508de 0x2d4160895e935b 0x26b64d68d878bf6 0x26b41248ce31799)) (q (w 0x262c49549ad8276 0x338e2928c7e9317 0x2f0a6c4c2c10669 0x267456b4d8b8bd2) (w 0x267648783c114b2 0x13fc32d87cf0951 0x36362fa82808f9f 0x35fa6c7cb3902bd)))) (q (q (q (w 0x16942598cfd18d6 0xa02635c2db01f2 0x31d42d74d7f814e 0x18c2e04c758b56) (w 0x364e2f985be9b23 0x17026cac2bb0e35 0x352443e4cdb99b6 0x366608e81d69b2f)) (q (w 0x364e1408b151b25 0x1e5a6cdc5290cc5 0x6c40db81890132 0x1d263a482809b3b) (w 0x367e47683ef1021 0x1894311834309c5 0x368e4eb88689b43 0x32026d2c0110455))) (q (q (w 0x8cc2e14c818772 0x19c41f98a1d0bd2 0x24d44ac8a7110d2 0x150c3a887470e2e) (w 0x14bc4d148698756 0x81e10387ee9b4f 0x12ec25b812519ad 0x1cda092cc6f0926)) (q (w 0x69c4b847378a92 0x191c4558cb699af 0x36a61da8790996f 0x33fa6aec5ed1ab9) (w 0xed43a44cff8c7a 0x197a3a4c6650bbe 0x35526d5c5dd0a62 0x2f3a090c2df0242)))))) (q (q (q (q (q (w 0x1fbc0ec8d559466 0x17a45e788969b5b 0x36c60f38b5a9b5f 0x36126d9c1550699) (w 0x2a2c6cd4db58022 0x36ac2f885f318fe 0x18e440f8863179e 0x219423f8bc10ffe)) (q (w 0x10ec3f24db790de 0x2f5c1f88a8e8fcb 0x199a547c20f002a 0x33fe545866319fe) (w 0x335a6dcc35f0739 0x32dc3ff4cd7903e 0x1f7265bc86119ae 0x36dc4308cb7016e))) (q (q (w 0x1f9432f4cb790de 0x5a40b88d548fcb 0x5c631186251b42 0x257c6c380650459) (w 0x178c3334cd78bea 0x35426d0ca8b0502 0x335c38d4d51848a 0x255454583b5048a)) (q (w 0x14bc6d58663151e 0x17d40a58d8692ab 0x9141dd871b066e 0x335e1f88c74951f) (w 0x92405a4d878022 0x36de2fd85bf0b7a 0x128c6ddc01319ad 0xe7454e8db70842)))) (q (q (q (w 0x198c2ef85dd17b6 0x123a1cec5a50cbe 0x2fba65cc5df1972 0x12cc55a4db785b6) (w 0x2a3c30b89549b7b 0x218c67f8625069a 0x207c33484b30a5e 0x73a4aaccb71b7a)) (q (w 0x1d4405286e508b6 0x14ac2bf895318fe 0x116e0fb84ff0a4a 0x185c31e8a8f0501) (w 0xe762d2839d1972 0xe7427f842b08b5 0x215c3dd88630c46 0xdfc0ed88ab167a))) (q (q (w 0x1f746de89550ffe 0x207c33484930966 0x5c4431439d996e 0x5c633484b310c2) (w 0x219465b839d016e 0x3e40b887dc873b 0x219407c87dd016e 0x26b205bccb7073a)) (q (w 0x33e20b8c34303da 0x150c1d8439d823a 0x215c1ce8d548763 0x207c2598ca902e2) (w 0x21845e787ff10de 0xe761658c8e82e3 0x5c6431817110c9 0x21841d887dd1a9e))))) (q (q (q (q (w 0x219c346886f0d26 0x5c43ee442b816e 0x21846a7842b01f2 0x2dc349868d10de) (w 0x5c63e180b4816f 0x2152215c52f19fd 0x17cc38d40b7816e 0x33dc2f88b0488b7)) (q (w 0x18e429485310f2e 0x4ec64c8b048f87 0x368c5614953877e 0x1a1c3428d6292ab) (w 0x197c5ed85dd174a 0x1a3c31c884b1346 0x37606e84f8935b 0xdc61758a9d06e2))) (q (q (w 0xbe227cc3e7118d 0x2a3e16d83ab184a 0x22fa582c0b710d5 0xb1c3824bdb80e6) (w 0x1bf2382c0ab014e 0xb9454f46fd8ac6 0x20a619f8828953f 0x22b24ddc33f1375)) (q (w 0xd046a548ad87b6 0x85e63e8216984b 0x13b215ecc7d0579 0x156c4a544ed8a3a) (w 0x31be1ec8c6e9297 0x304a4fdc5f113f5 0xafc3824c138b8e 0xa860f682a08e0b)))) (q (q (q (w 0x1d9a4d7c399135d 0x7bc0d14767800e 0x114e1ec84528347 0x2c3263ec2411941) (w 0x546574b0d868e 0x32861cc89b89933 0x252a598c1ef1661 0x42465d494b89b6)) (q (w 0x68e03981a29953 0x1d22229cb5308a5 0x7bc64c47499516 0x32660938cf496a7) (w 0x32be4878c731749 0x29644d187d919c5 0xd242f885f309c6 0x169431189e11746))) (q (q (w 0x21bc40f868d10c6 0x309a40fc0b70966 0x14ec5ad4cb78746 0x26762b0899c9977) (w 0x2e2a40fc81f10c9 0x18aa5c5c1e10a22 0x114c55b4ce38692 0x4a449a89590d5a)) (q (w 0xf2c42d871f0256 0x12cc54044538756 0x33d45c5833a99eb 0xcee24988610a86) (w 0xcec5c5c6930c49 0xcee42b833d05e6 0x1eec0f98d5510c5 0x36c408e87dd1322)))))))) (q (q (q (q (q (q (q (w 0x12cc430854319f2 0xcec1d583110cd2 0x17742438c7e99eb 0x14bc15a86670b36) (w 0x24dc62c4d638732 0x25141f986cf12be 0x358c3ff81db0f82 0x218c29d87bb03ee)) (q (w 0xeac093885b1a3e 0xcee19d8cf50d26 0xcec3ee83491b01 0x207c4328cf50ae6) (w 0x146c196433b816e 0xf1444447c185b6 0xcb447b43c5922a 0x207e34689151112))) (q (q (w 0x21fc3e0c4930f81 0x251609389250d9e 0x243c1d183c102ad 0x20e46b986390a76) (w 0x124c4a2887b11ee 0x33a41404157903e 0x1d263a486130c7a 0x1c5c2e685cb0ebd)) (q (w 0xb6c6b98c0b0a42 0xc4400583ab0926 0x2d3a2e5c12719f2 0x1a3431184e30ae6) (w 0x1d7e0aa84b31142 0xedc40fcb8b09c5 0x12cc3af890f8682 0x1a34444475f82aa)))) (q (q (q (w 0x138c36786230f82 0x5542598573124a 0x1d8c4d147c1824e 0x21f46cb88ab06e6) (w 0x55a3b1c8eb1206 0x1f04093887b18d6 0x31ac1b98d9e82af 0x22ae0938d491156)) (q (w 0x2e940ed8cbb0dc1 0x17c44b88d311002 0x21fc2d28ba31a02 0xf1431c88ab1046) (w 0x1f043b181570d26 0xd043f041578ebe 0x4fc10443c58696 0x1fe448582099a6a))) (q (q (w 0x1d7e25988a11206 0x324a3b1c3c513c2 0x1fe43468ab50ae6 0x31723e0c4b30696) (w 0x150429e822116ae 0x4e40998d6d0ef2 0x206c0f68d55023a 0x2eb46bc8d5308fe)) (q (w 0x222448187f91216 0x124c25987c113c2 0x55c3b183110092 0xd2c4f047638676) (w 0x1d8c3f889151157 0x58a0abc33b02ae 0x18a23b1c1e300e2 0x16040ea481f903e))))) (q (q (q (q (w 0x29dc03282c50d8e 0x28c5ff895f0b7e 0x16060fb85a5047a 0x1bc1d682cd0f29) (w 0xdfc0b183cd07a6 0x1604215880303b6 0x1ae464387630f7e 0x1d444c387290db2)) (q (w 0x1a4c44b86231aea 0x209c44a83b11126 0x12cc1a0800b10e2 0x12cc40f86690926) (w 0x243c44c43b182aa 0xec60aa84b30762 0x349c3498d7510fd 0xeac68b887d10f6))) (q (q (w 0x191c1d883110b96 0x34d21d8c6690926 0x19a444a88f90276 0x30141398748903f) (w 0x344440884ff0276 0x19a410488411a9e 0x82443f82070966 0x12cc31484e3103e)) (q (w 0x81e33483b1078a 0x243e08e8ca71aa9 0x24d43b6892b15f2 0x19a42598747130e) (w 0x19c24a2c8930a86 0x1ebc304857b078e 0x24d455187810ed6 0x2f2c54185d70eb2)))) (q (q (q (w 0x251425683e7080a 0x36bc2a1847f112e 0x81c43888931a9e 0x124c25984e3103e) (w 0x81e1d883c50c52 0x1a4c26f87fb0fc1 0xec41e28629040e 0x4a46d685a2840f)) (q (w 0x150c67c811d0256 0x1f7c3f887ed0fd6 0xec433484b30696 0xcec0ab82070622) (w 0x168e4458760878f 0x2efc614807f0426 0x4ac09487cb1836 0x1ea44c8880f023a))) (q (q (w 0x124c43e82db1a9e 0x25aa3acc5430756 0x1d8624988690d6a 0xfac34e86e919a9) (w 0x24144f98cd11862 0x4a45df82130ec2 0xb6c3d489910256 0x150c1d580490926)) (q (w 0x2be429c890e8dd3 0x1ebc521898d1256 0x2f3c2f486710f5a 0x1d64374887f0a73) (w 0x12433484b30a86 0x30c2374c3ab0622 0x29f41f383f1007a 0x331a3acc5a512d6)))))) (q (q (q (q (q (w 0x27a464a8ab70a8e 0x1c0c49b893508aa 0x84c4e682fb080a 0x21ec47682db0eb2) (w 0x2a0437488eb11de 0xec424984b3078e 0xcec0ab82070756 0x2abc49c82fa878f)) (q (w 0x35d43a887170d72 0x1fb43f782db0b4a 0x19a4259818b0fbe 0xd2c31546e98d26) (w 0x81c37483c68c57 0x55e19d81570762 0xacc314816d19c9 0xd1c351821f13c6))) (q (q (w 0x18a440f84e2840f 0x5b42d142b38966 0x3ac58681130216 0x23ec1a388f90c52) (w 0xacc54088af107a 0x12cc103890311d6 0x278a075cbe3068e 0x55c075c0eb0d26)) (q (w 0x6245d541578676 0x8cc51985be840f 0x19a445a8aaf023a 0x10fc32f433b8b4a) (w 0xf1e30b83368763 0x346a2d1c55519e5 0x168c0ea81d10156 0xeec1e388450bba)))) (q (q (q (w 0x14bc0f887490472 0x212c1b9837f102e 0x205c3e187488157 0x11fc47f8bc108b6) (w 0x221448d89071096 0x150c20346e991e6 0x2c1444288f30dd2 0x101e0ab890d0fea)) (q (w 0xbe431a8a850249 0x48416c82051342 0x1340a580ab066e 0x119c67480b5076a) (w 0x9045c888750b4a 0x212c45e84930966 0x23fc156891b121a 0x2214203890702ae))) (q (q (w 0x2ae0ab87f5160a 0x34a448d868f11e5 0x243432385cb065a 0x2ac44e412182ae) (w 0x55c44287f50242 0x16946748da88157 0xcfc09d88ff120e 0x55c58280ab1096)) (q (w 0x21604284348243 0xbec1098761120d 0x22f467c812919a2 0x55c47f82db121a) (w 0x177423a85aa824b 0x43c5b181b0855b 0x2c2414b8ced0be2 0x364c1c982ad19ee))))) (q (q (q (q (w 0x212c2d28ce9040e 0x241c103c63903da 0x205c47f81251236 0x124c25988f31aa6) (w 0x227458280ab110a 0x216a092c1570242 0x35c214bc3ab0a42 0x16944b58a7d13ca)) (q (w 0xfa42a38736855b 0x84c4e689c9177e 0xb6c2498195055a 0x191c14b812b0252) (w 0x18dc22a8980855b 0xfa416682cb0c6a 0x268454782050e06 0xab440b837f17de))) (q (q (w 0xa5c094812b120e 0x243445e86471236 0xb6c41d88ff0ae6 0x124c4428121113a) (w 0x55c09280ab03ea 0x1a3c5e289ac8157 0x49441d88ff0156 0x124c090889d05b6)) (q (w 0x310a055c157110a 0x19420e412188ce 0x2e4467485f1016a 0x241c47f85a510ea) (w 0x496425889d1386 0x8161da8a991999 0x21ac10f89e51059 0x2ac44e89070b4a)))) (q (q (q (w 0x216a14bc15711fe 0x1fd448d81270756 0x2f6a156c157052e 0x6c42098175030a) (w 0x205c27f81110732 0x13840558b891a22 0x7cc67c811d0966 0xab41d589910fa2)) (q (w 0x246c47982970a86 0x29f462f432d82ae 0x169410f8cab0d46 0x34644b984b0880f) (w 0x1a8c4bd87f5055a 0x29f41f383f1007a 0x87c48385a51956 0x124c32388ff10d6))) (q (q (w 0xeac05588bd121a 0x15cc0ab891b052e 0x55c4354297865a 0x364c1c88b84855b) (w 0x87c2d2848f13ca 0x212c15688ff120e 0x2ae14b80ab02ae 0x241a0abc2e71b25)) (q (w 0x74214bc8ff080e 0x25541e642ad8312 0x101e07987fe865b 0x2eda209c0e113a6) (w 0x1fe43eb85430a22 0x3844e984930826 0x7840f387d68827 0x47466f8413086b))))))) (q (q (q (q (q (w 0x38419e89d3057a 0x49c67c886e8827 0x218420987dd10ae 0xaf2209c0ab016e) (w 0x2ac07080b70276 0x1eea15ec4130686 0x21944c88d5503e6 0x215c67c83ab023a)) (q (w 0x12cc437854310c6 0x21ac20982bd10c2 0xaf43468dbc857b 0xaf43468b0506de) (w 0x17142668aaa857b 0xa0412285f3066e 0xdbe4ea85a506e2 0x35aa15ec2bd10d5))) (q (q (w 0x104e0f48485131e 0x2e8a22ac07902e9 0x148a23ac5a50be2 0x1a4c2978399045e) (w 0x12161a48bac845f 0x1214203c4070fb9 0x2ac070822f090b 0x215a117c0b7057a)) (q (w 0xe6430b8309067a 0x1e742dc44cd838e 0x133634980e1099a 0x157c0db809b0b35) (w 0x358a04dc7f303e2 0x216c3dd853b03ee 0x49c43783ab1a3e 0x89411485dd0136)))) (q (q (q (w 0xe6415a85230cce 0x133420386930a5e 0x2dc15e80ab01c2 0xaf43498ce3045e) (w 0x71c242409b816e 0x2ac05b809b0c72 0x3fc401409b857a 0x35ec44440b790e2)) (q (w 0x21fc07f8810838f 0xaf62438796845f 0x304204dc09b10d5 0x101e49b89350da6) (w 0x345a242c71f0e46 0x327405544cd81f2 0x99c1758d6e8a43 0x1334444455f865e))) (q (q (w 0x7bc6aa44cd81f2 0x4744c887ef0f66 0x1fe42a183ab19f2 0xedc641897d099a) (w 0x26c259852109c6 0x13360558c911936 0x1ef20d3c1a71111 0x21fc68f86230b02)) (q (w 0x148421581a70756 0x208c3fd8c83024e 0x1a4c04d84b301f2 0x69e0558c9b099a) (w 0x26c3fc87c113c1 0x10a42294521834e 0x8b4167853b191e 0x1943d981d50d52))))) (q (w 0x1c142c082c5009a 0x8f42df8bff0b82 0x7c43f785a50c46 0x1fb421582a90a42) (w 0x3b408087fb1906 0x1243ed87f10fbe 0x12cc2668693034e 0x69e0558c9b0136))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,3910970977696532963332),(4,1062975421309092037),(5,1491011),(6,628949710622483078592865738907),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,981897982155915292),(25,462799306899207946952516221462738133770261),(26,6247192628587798602510838890905606),(32,98967322140813),(36,548888),(65,1121523314164293729),(66,578524555094182224912445523076310490021892),(70,92368640614409),(73,29319845686869884097691656),(77,139099495915605),(78,999887088273317903),(85,139094060081172),(86,113260906021007),(89,1860056471401062438),(90,117661570228358),(91,6715425576530815139861),(92,1121523314164293758),(101,12544200348019135275027),(103,1585389670891126816),(106,999917878962176135),(109,129757741613093),(110,14363025563),(111,118209647976595),(113,168797668150216573936684183442075429158916),(117,9335173997121392795733),(119,14942159953224739758086),(126,874074528469116516498873425926),(129,9187491977934352736390),(139,562996686222671901),(141,828761849185280148),(144,131406002446487),(146,77078356169944273595342902),(150,3309667),(151,767606847874518221259964350482),(171,631419243840370256300498821282),(173,1441205211233746973),(184,77077323039686157659635911),(188,2287666498711490576404),(192,4686035998007800537143),(197,140754199847065),(198,9187519004481194483847),(200,1896066026362781764),(201,67103426624814251550908551),(203,1148557009174143198),(208,1261025489527685137),(209,636378256888360177224578637959),(211,9335173996570496131157),(212,77682819084263437972709545),(221,75566387153120553030008978),(222,140204444491992),(227,9371756723147742289941),(228,1400667318371532822),(255,11363577184513824161817),(256,3252323),(257,9187487472683914174616),(258,549700692145365843807141281937),(259,347130056125333509919785992459774166540441),(260,628948804112671394343387734169),(266,160531650748420),(267,6789217066326523355284),(273,1950128461331185702),(277,810742502202318980),(279,1035926880811393045),(280,1026919682631049348),(283,161631296610310),(293,819750800968704134),(294,131404995559591),(295,1035927981732978822),(297,1711436586065690677),(312,1806001728584532012),(318,2287666510258040504352),(319,1148554806459515033),(320,102266259734690),(324,14020966716625668907040),(327,1535760461839237140),(331,1139547057516093609),(334,76167972019532010070442038),(336,549711874340239876355876110484),(338,8744747577974843482260),(341,1040457422433755271),(342,8191340761509778399382),(343,14094753694022032130095),(345,616563056600807511033293496374),(346,1153060607526084765),(350,9150598490336890814609),(353,67103352950413652806238343),(376,837769598330101906),(378,15237433991081509568537),(393,633900261816965561004399526040),(406,38386863039906499495460884),(413,51512270640328179345519247187815882805),(430,155039394127890),(436,549711270947254737214635131022),(438,6789163011584847675537),(439,42374213540042623415486702277799280802),(440,75566202618110426616389815),(454,307041168527758110209454997532),(455,851279847053607069),(459,9445872477612233072813),(462,1819512527668027441),(463,138551150149807),(464,563017029335293981),(472,9445872513899808006341),(473,38085074311363111413989420),(474,105015642783906),(475,136903694672041),(482,1121498023382663192),(483,1130507972356915350),(490,80273342496835),(494,16913375373),(495,887298196832829572),(496,896305396087570564),(497,950348591616016516),(498,124804368744580),(503,9335178538108174434461),(504,13691822212),(508,1468220762757849094),(512,4612235505416387600413),(513,126457663250566),(515,1042470337879146586326182313991),(517,7140250064340488503568602849550356),(520,1711436585126035509),(521,53332488470545),(522,15053020595190753755202),(524,923326993851793540),(526,77075810226505036154028182),(527,932334193106534532),(529,8523404687681248616600),(530,986377388634980484),(531,36875853429412795251048468),(535,15385147574503101579341),(538,85772108308513),(551,10330415389651463372805),(554,65287897906426778783719557),(556,1842030525603495980),(557,1148544913941913775),(559,1153061706366836926),(570,1148554809681158351),(574,1585320400853245984),(578,97019507005258390101475335),(583,1139536614974136484),(588,4612122917624860639254),(593,119861130453138),(607,1153058408234295449),(629,3449173),(630,4612068857384486019092),(634,1157563659545469103),(635,1720444884026638391),(636,15385471813333629181972),(637,136904298659993),(642,12987079838376621506589),(644,15089819494548301324294),(653,227056332455986),(657,77380587498732848476881044),(666,2287666511357552099350),(667,138553499295900),(668,190088112126888031184328670739450530091898962226880574),(678,311992929976338370547801489474),(679,1720444884832075831),(687,470472832268416307988763123848),(704,571997517455030856471574552721),(721,136354543165644),(723,100067639189659),(743,130857387704359),(744,1139542110049312935),(745,117661570228361),(746,1144052860663316666),(754,130307430383788),(755,138554371571884),(764,131407076245678),(765,139654017433774),(767,12544222866020157857817),(776,1927607717301207090),(787,1148557009912266936),(789,1153058408905384089),(802,569510151105249558723380183174),(809,29319661241973535297241117),(810,154485544845344),(826,62870636653085369849487502),(827,1121521666105204832),(830,1153061709118447799),(833,1031448573240713380),(834,1153061709319626942),(846,1751936540138848260),(847,136903694655641),(848,1769950938648330244),(849,9335083926778918805640),(850,37783433282889047305846804),(851,1751958533056086060),(852,1823994134176776196),(853,1441220603456757785),(854,1842008532686258180),(855,7748447747163028619411),(856,15385147558008749203476),(857,810733700538114069),(858,1531332180906229780),(859,4611965271844411719712),(860,3547445),(861,15790975927630359339028),(862,3318029),(863,3481873),(865,1396149423549374502),(867,7674633757517434462344),(868,3252503),(869,51509329287318229683920247373133037572),(870,828762948495548566),(873,3449113),(875,3514649),(876,3547417),(879,3318043),(880,1148557009912316094),(881,3514653),(882,3547421),(885,3252517),(888,3252519),(890,3350823),(891,1769972931565568044),(892,119688268305299409180672066),(893,1783483730447679532),(894,1148538315932745878),(895,18135842874288826065534996),(896,9298226478423836270728),(899,125909249663140),(902,3481929),(903,136904298635417),(905,3449143),(907,3547447),(908,207993875794555023565875363844),(909,1071983720276615343),(910,115465033918161135642271766),(916,3547457),(917,3252551),(918,15053034108739421585474),(920,14610298737421724516418),(921,80273342496875),(924,14942340130748496445506),(925,1720444885033271351),(926,125358956986572),(927,1031423831812808851),(928,92368775725188),(929,1878068121400131634),(930,1031436478075805861),(933,4612100396326377136148),(934,1153060607593439420),(935,68010194893611054185111712),(937,14093884498192760496183),(939,1130525566757953671),(941,124258908332187),(943,76775976785255272047624216),(945,153933305774097),(946,6789163015433339699335),(947,1396277518533058579),(948,80273342496852),(953,37781219506949421613187094),(954,1134987379439861884),(956,1143994578694602878),(957,963850593599782998),(958,819735405523927094),(959,126453636186244),(960,3481969),(961,684627416702812184),(964,1720444882952634415),(965,1008926177124515936),(966,810728206269186100),(967,657604719426961424),(968,8523251547150365327510),(969,138548934582325),(970,51177427936563469212387987540404125700),(971,136354073264332),(972,6752269527285920596103),(974,140754199961781),(975,1040455772025577641),(979,1153061709319823535),(987,1035946675980648595),(988,4686035996358532849689),(999,841876909533061785575748182098),(1004,1148557009912176828),(1009,3579051200253008257049),(1010,9445872513899271258321),(1017,981897982155882520),(1021,140754199961769),(1022,1139536614974202029),(1026,68725651120160),(1027,981897982156111924),(1034,833265998501306502),(1038,123314344747336099095494722),(1040,1148557008368713906),(1042,6936791021115223023769),(1044,824251651548455047),(1045,119998505593084561080893444),(1046,1031424932129874068),(1047,1148544911861473446),(1049,9482775003198496850098),(1051,1148555359436914863),(1055,4686035998005652791334),(1057,1148557009912447198),(1058,9335178530961348853917),(1059,98966516506685),(1060,1720444882952806479),(1062,4685743240939995267094),(1064,1040455223477985427),(1068,1441220604396478496),(1069,38386863152510234679238678),(1082,1071983720276615337),(1089,2287643989510319243286),(1094,2213848007116409045024),(1101,18740379517029239962648584),(1106,7047444454062500708488),(1107,126457663250599),(1108,1031448573173334148),(1109,1148557009911881881),(1110,32039670540121858879045636),(1112,1720444884026613847),(1114,1396185707164639254),(1115,15385134050509878386741),(1116,8302034716959037333646),(1117,38387453493361538668937248),(1119,136349240836228),(1121,3579051193653321211912),(1122,8523224525002509721750),(1123,15384967400829514850324),(1129,119860593524820),(1137,981902380337037398),(1144,7305658333200229924999),(1150,2150158272886700134584116373004294),(1161,1531332181376016466),(1163,1144034165945630846),(1167,29319919505397767626555414),(1168,2892057),(1169,855785096552554646),(1170,1261061223655587860),(1171,6936804533563372576901),(1172,1720444885033271358),(1174,114860497212369227316109380),(1175,1720444882952806462),(1176,28412966809682178847457288),(1177,11363577188362450542617),(1178,3383639),(1179,3383607),(1181,25691961310803128658108438),(1182,3416445),(1183,37782916796576829731733536),(1184,131401304367238),(1185,130857387319462),(1186,3802616015973028105082280919138580788563853340),(1187,2576128491667288936085707345477676),(1188,9445881507354093748381),(1189,8523409190179820552345),(1190,1013429776952729733),(1191,126457663250575),(1192,1148557009912430812),(1193,77078245408419437031456921),(1195,140754200305879),(1196,3383679),(1197,38388006895682650913603639),(1198,1787965337157812228),(1199,127008962560166),(1200,11363464594523139842073),(1201,105015844151461),(1202,8707854093673433104436),(1203,136903694655657),(1204,1819512527466643500),(1205,127008962543780),(1206,29318738792165015527071764),(1207,12950091770787864870978),(1210,4685909893919564873760),(1211,120411020517526),(1212,136903694672025),(1213,12416622745),(1214,140204713124056),(1215,3121461),(1216,262470492037476332793191841836),(1217,1148519072331514006),(1218,1148536114828992690),(1219,3416405),(1220,29319919527918515348176916),(1221,28412966877232324765974536),(1222,3514721),(1223,1445708812874547232),(1224,53332622688273),(1225,2629941),(1226,1261023840260243476),(1227,1585355586030764112),(1228,8302007728900404797638),(1229,12416393268),(1230,77380661434350473959612578),(1231,1720444884831944759),(1234,2629943),(1235,4685720720192743718944),(1236,1013430327178879174),(1237,1153061709118447806),(1239,626464157587698287280706003092),(1240,1139534965237235890),(1241,11363577185613537116185),(1242,4686035991410394767380),(1243,14647012062339038109700),(1244,846777897163399315),(1245,824255500174696583),(1246,1148536666665402521),(1247,139654017376430),(1248,3416373),(1249,101716168220726),(1250,38388006850642804537008153),(1251,2793781),(1253,25692699239112873404039188),(1254,25692699239113973116993556),(1255,7674552683927042113669),(1256,1071983718196240553),(1258,1148522920622260386),(1259,3137857),(1260,619042261483807790925434208406),(1261,29319845709414273399390228),(1262,3514709),(1263,1391659019605147668),(1264,140204713124024),(1265,140754199945385),(1266,125909249327253),(1267,1013428677844189334),(1268,1396163717401862163),(1269,950360688727212182),(1270,9335052421375286984858),(1271,12544222866021097775172),(1272,1531270607113969684),(1273,1035920832221872144),(1274,896317493198864519),(1275,8523224521153614774407),(1276,9408654724793481052317),(1277,8818584112558756855958),(1278,115465033918152339079282710),(1279,84122774044758),(1280,703187724824897537175839735820),(1281,84122774044756),(1282,1135011022027194523),(1283,26296424243129542303285273),(1284,37783433305389451108917273),(1285,1391681012522254396),(1286,37783433282875301464145940),(1287,1445688469291941908),(1288,1144031964371361887),(1289,1540278906014556182),(1290,38388006873147058443141158),(1291,1121515609998917656),(1292,67707446749699107198189704),(1293,8375528957078938894468),(1294,1396185707164614694),(1295,9335083949870273699973),(1296,4685743240939793858592),(1297,1062973767880474648),(1298,1711437685778513980),(1299,1116979029519540358),(1300,4686035995257209282592),(1301,175925887238161),(1302,1040455769877504071),(1303,2765586439158488986846003185833985987068993589),(1304,1017933926738911410),(1306,1017933926403367090),(1307,1400688211777126460),(1308,37783433282875301464260644),(1309,1387154318989631508),(1310,129757741858885),(1311,999919528296767638),(1312,11363757346091440709657),(1313,3449175),(1314,4686035992510108131383),(1315,7969822190145161576581),(1316,208915598884909),(1317,1153061709319880926),(1318,3137847),(1319,2435177404754204606468),(1320,15053020599039849799746),(1321,1130522268155822230),(1322,1135033015347019972),(1323,69823657410009289765077124),(1324,1139514621721690274),(1325,2213825479221123923976),(1326,125909249327173),(1327,127008760193063),(1328,626464157218722869561577939092),(1329,38388006895683748747452445),(1330,1589839396126556220),(1331,37783433305410893599178784),(1332,1855551774141546556),(1333,15790975923781733097497),(1334,1387141674270367780),(1335,828762948898160788),(1336,12618144956902162448454),(1337,29319845709415373716619296),(1338,15436791891),(1339,127008760733831),(1340,1441221703438303264),(1341,139102919516317),(1342,1139536614974398628),(1343,1031448570488758405),(1346,2810165),(1347,1396149973036736550),(1348,12544222866021097578525),(1349,1139514621251829917),(1350,8302034751047790600349),(1351,4685743240939995267092),(1352,1022420481855627428),(1353,1022418282630906004),(1354,76171514145718916993065096),(1355,11437553330685045284889),(1357,26297272838392927807021076),(1358,1126024165750956215),(1359,1031424932129742981),(1360,1387177408264028180),(1361,3514711),(1362,1076461478293684399),(1363,26297162157928486757777430),(1364,4685968442362444513312),(1365,77078245444448234050519202),(1366,9408852906269715611798),(1367,1396185707164639270),(1368,194067963543584),(1369,138554371571901),(1371,1540282755446382662),(1372,4612235516959716245536),(1373,193520556818464),(1374,97318457376933),(1375,4612068869479248314397),(1376,130857387729094),(1377,2287666510258040471572),(1378,8449626694393858932872),(1379,193520556802080),(1380,193520556802073),(1381,999919528296767623),(1382,1720444885033402430),(1383,123159866179671),(1384,139104932864216),(1385,93701196901639459355156502),(1386,66498483964537087903039633),(1387,9445881505701738938530),(1388,1067457028019355804),(1389,67797767507680004997863488004987306016),(1390,1148555905367113890),(1391,4612235516959112167456),(1392,1396149973036507155),(1393,262463237744553761983627837444),(1394,1261025489527668741),(1395,28412966863738020437475350),(1396,12987079838376621940768),(1397,1153061709319692478),(1398,77682819084264537685663913),(1399,1711436586065240109),(1400,8523224525001905701000),(1401,1148518522240155798),(1402,65289927187904617560219783),(1403,119307212955735),(1404,193520556818449),(1405,846811137941312940441556729943),(1406,3121493),(1407,8781690611767021191318),(1408,114860497212360430753120276),(1409,11400650838089163833364),(1411,139654017433777),(1412,9408839379524223475862),(1413,9408956492909435797708),(1415,1031427681043259561),(1416,25691961333321128002977817),(1417,1711436584052219964),(1418,1040433780048076967),(1419,1153060607593251003),(1420,9150557956291044147350),(1421,161632437460998),(1422,563000536660877337),(1423,15385147560759206117436),(1424,62870636594536924620849285),(1425,208915598762076),(1426,563003285439946777),(1427,1589840494832894014),(1428,9187442418544758947937),(1429,1148538865957093533),(1430,136903627571353),(1431,1031448573240516772),(1432,779215654804922503),(1433,136903627563161),(1434,12987070831176964505632),(1435,208924121587772),(1436,2531609),(1437,7674638254518985392264),(1438,32987026718737),(1439,2287612455515962130452),(1440,77078319285482020820205758),(1441,972895730905170070),(1442,208915598639163),(1443,136353871487108),(1444,65288783422203759506407569),(1445,210015244607550),(1446,10330559504839539228677),(1448,1135029716073300092),(1449,5131994374424067021061754945863813),(1450,108312969494662),(1452,968378385771675814),(1453,28412966877248818111520788),(1454,1720444884026376251),(1455,8191210148874046062737),(1456,1860056472475123774),(1458,76473265944715673285705885),(1459,828759099802173573),(1460,7674638251220450508936),(1461,2287612455515962114056),(1462,122408425186410819356295234),(1463,119688342092277903713206338),(1464,122609975935060),(1465,1860118046267129918),(1466,8707894651362471149736),(1467,1148557009912430780),(1468,123159329734855),(1469,12987070831177568526368),(1470,103366442524835),(1471,29319919473846178935898120),(1472,8523395679381877997718),(1473,702607724915138581),(1475,8523413684433464918150),(1478,1860056473280561214),(1479,9445881522747927675086),(1480,1040457421293019305),(1481,1720444885033402462),(1482,15237433991081979469849),(1483,7674638264415596716172),(1484,6493974569610130817159),(1485,139654017458350),(1486,562997787881807901),(1487,1148538315999994054),(1488,9187550532427432124542),(1489,1148554810150936802),(1490,77380587633858430155210914),(1491,8781690619463803961513),(1492,12655038445049581330454),(1494,1139547610023395481),(1495,7748497031952146794153034841309236),(1496,9445881505701805949078),(1497,2793783),(1498,1540298698834763798),(1500,8191327264458147291289),(1501,614085967227482249434072531092),(1502,549710667369995814319500083332),(1504,3579060210201847570461),(1505,1121527164602957921),(1507,129757876101284),(1508,55616491367525793297211525),(1509,129757876101316),(1510,1040457421293019271),(1511,1121527164602982497),(1512,762591013689665897835383635974),(1513,8449437547608159789189),(1514,12617964804669589348377),(1515,1126026915805282482),(1516,1387141674270367764),(1518,15385147558008279416877),(1519,8818579617206003564698),(1520,1400689311288770615),(1521,1148557009911980201),(1522,38388006841621861051375641),(1523,8301967182757513920662),(1524,77077802650529023699435670),(1525,136904298913976),(1526,9445881514501254799550),(1527,1387155418031472669),(1528,1067452079008948356),(1529,140204444491960),(1530,1153061708313141438),(1531,12544348973408069525524),(1532,6678482547142590365841),(1533,193520556802065),(1534,131406002446470),(1535,1040455773099180166),(1536,1040455773166313607),(1537,119687567288493311217205314),(1538,9187302802008508219542),(1539,8744770122914773704864),(1540,4685864852973475504135),(1541,11437373172956055117849),(1542,130857387704455),(1543,7969822190145161552008),(1545,37782953658532082238308398),(1546,13691822229),(1547,129757741858853),(1548,103374594950219900188172295),(1549,6789163013784072274053),(1550,12617996332616565317651),(1551,67103426665348848495566983),(1552,67103352950426848959185046),(1553,1842030525804879918),(1554,77682892871240829436764310),(1555,1441205211233648665),(1556,6789163013784072249489),(1557,8191322751510926254246),(1558,999917878962077849),(1559,262470492037476332793191866414),(1561,136903694557337),(1562,1531274456680013892),(1563,1396214294936739878),(1564,1387212592636117012),(1565,10330424396850718212115),(1566,193520556818524),(1567,1010265462141159845005571407904),(1568,628948499298329982467203309621),(1569,117661570228375),(1570,175930249560109),(1571,144295842228706910723218153786565787328532),(1572,11806479210458009477145),(1573,3910970977696532979718),(1574,32038563591344653896835078),(1575,1819524075560099884),(1576,67102983902946036691419280),(1577,15385147574503235821645),(1578,13691822227),(1579,1153060609606910045),(1581,119989097627488584571437060),(1584,7748456756011550802067),(1585,15976758422209103831069),(1586,1585388571379499040),(1587,119989023840511190087385094),(1588,1148557008301703358),(1590,1261023840260227080),(1591,32039855025580842439712786),(1592,1040455772025577607),(1593,9408979015306290380975),(1594,76473007717332334281031812),(1595,1819512527802261548),(1596,981897982156128310),(1597,1135026966690889852),(1598,5132021624519178293436285646438454),(1599,119860593524904),(1600,140200551743650),(1601,6715425574331791884309),(1602,59243416400319521383055493),(1604,114859316620739711664037924),(1605,477435990219538476),(1606,6491133664182298020064097695055878),(1607,1819512527668027438),(1610,1540278906819895303),(1611,633902378470167534939766292628),(1612,227807264501402406704572997652),(1613,810733705034899477),(1615,619027450555899340452879679642),(1616,1139511872942481555),(1617,77380661294707545201705110),(1618,88520954478620),(1619,88520953921552),(1620,8191345248616529993875),(1621,1040457421158785193),(1622,8301845569623112196117),(1623,5192928284428645675588068839227554),(1624,6494042131851214160008),(1625,626464157218677832465591206033),(1626,213308208881668),(1627,1441256890628964377),(1628,9445872502354264948909),(1630,77380587633858429484122274),(1631,6678405983748827086872),(1632,8523224525001905586323),(1633,77078356093389130800840861),(1634,5172640916414970065475021000949917),(1635,32039855016569794759639046),(1636,1720444884831682607),(1637,9371986446864738533545),(1638,549700692219197857197966205078),(1639,2535563671855448907461399987404804),(1641,160532791599108),(1642,11364509429636689723396),(1643,76473007717336732327542916),(1644,1860056473280561207),(1645,1144041314113142950),(1646,1116978479696093205),(1648,76775312770053954499559574),(1651,6752269525636653154439),(1652,1139536614974136489),(1653,136349105725449),(1654,136349710737540),(1655,1117016417478754461),(1656,1117016417277452433),(1660,4685909891720541560854),(1661,1062255322732092060519150829588),(1662,11474266673745844420628),(1663,77380587539282836839481501),(1664,1148554809681133743),(1665,9297920205609078169724),(1666,4685909891720541560857),(1667,1031448572703572100),(1668,125909249327236),(1669,3023169),(1670,6641517000300547833908),(1671,115460939186863923771949118),(1673,1013431426018943123),(1674,76775312959222183762403462),(1678,175926021578784),(1679,34086538362897),(1680,9408965499558397722799),(1681,1135033015347019908),(1682,1153061709319774398),(1685,633902378322634137839231926434),(1686,9408979015306290381007),(1687,815249950523097250),(1689,1261021641035644935),(1690,9372067512757542789270),(1691,14020088513050339352625),(1692,314463067251257427657792602132),(1693,9408915964910768808070),(1694,1116979029653635204),(1695,1072076023584829469702064586758),(1696,37782141979262195624779796),(1697,8523413693229625057431),(1698,8523427204028507168919),(1699,136904298537113),(1701,77682892790150197620842646),(1702,60150848751903525773131908),(1704,1040432131183337622),(1706,42208039758159905648755276961551663201),(1707,138554371571889),(1708,1396207697397170198),(1709,4612172453919945277469),(1710,314470321581096005162735452204),(1711,2535563671855448907461402672087084),(1712,140204377104438),(1714,4612077878327904739353),(1715,1400666216913584157),(1716,89162190343223924555874370),(1717,175928370511889),(1719,837766848812695697),(1723,1139547610023272601),(1726,9445877016945182621720),(1727,837764099563708551),(1729,9445746396615621009568),(1730,72241841135667322746634374),(1731,76473007717336732327542919),(1732,8818399452329718177942),(1733,1121523315975774305),(1734,8818584112559025389730),(1735,1391626030229389320),(1736,1040455772025315463),(1737,77077544414110445611589794),(1738,1040457420286337199),(1740,999903581216817175),(1741,9445872513898667016349),(1742,614084758006532751171349880980),(1744,633901772789696058665725083805),(1746,810742502202318983),(1747,1148557008301424797),(1748,8523224525002107011222),(1749,9445872513899338244253),(1753,833265998702641177),(1754,72241841135667322746634373),(1755,1387155418165714973),(1756,860291444757594268),(1757,76473007717336732327542931)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2637238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5540c5868d0ebd 0x27840aa8d7c845b 0xb5c134442b8696 0x17d42308221139e) (w 0x3454674846f0ef2 0x2f3c31481670266 0x242c6aa87650b4a 0x23dc0e3890303da)) (q (w 0x8b4188842b0d1a 0xd2c05580e10966 0x26a0e3c09b034e 0x2ffa116c1a70316) (w 0x1f3c0f68c7d0eca 0x8242d280b7128a 0xd2c07084930966 0x2ac07f809b034e))) (q (q (w 0x2de11681c70cd2 0x301460d8a1b19d1 0x225c420813b19ce 0x2ac07080b7045e) (w 0xacc04d81a70696 0x71c0d3809b0696 0x120407e857a816f 0x35543e540fd83d2)) (q (w 0x329c0b9807f13e6 0x150c67c8991023a 0x19a41a581550966 0x6c2117c3ab0622) (w 0x261c54581870f9e 0x2ffc388823d162a 0x169419d876519d2 0x3294476880d11d6)))) (q (q (q (w 0x124c259822f1072 0x26c1a5831101fe 0x8b405b80ab01c2 0x21f205bc1a7038e) (w 0xd2c4f0887f0412 0x21fc29c887c838f 0x150c0e388710756 0x2dc43d89e11112)) (q (w 0x26c0d3834b0966 0x3ac04d81a71aee 0xb2c22c40b78136 0x3f43e840eb859a) (w 0x5d4354807f0de6 0x33e41d5811d0256 0x2eea07ec8bd0a86 0x246c2a18c41145e))) (q (q (w 0x12cc27088f301c2 0x246a0d3c0f90fea 0x270c0f6820701fa 0x138447980e1067e) (w 0x26c48388ff0966 0x3fc40b810101da 0x2ac44280f90fea 0xbac1b740fd816e)) (q (w 0x18e46c98393040e 0x205c3fa80fd034e 0x12cc44280ff01f2 0x1694674884b0156) (w 0x2dc04d88ff120e 0x246c0ab830c81fb 0x1fd466e8d050732 0x87c416897b113a))))) (q (q (q (q (w 0x169467480fd052e 0x38447988ff120e 0x2dc04d884b0156 0x270438f8c8c81fb) (w 0x323c5578711126e 0x1aa41d582db149e 0x55e53082a91812 0x332c0d3c5f50169)) (q (w 0x4943cc8b9110ea 0x49648388ff113a 0x212c45e849302ad 0x33a4297810101da) (w 0x49447f89070b4a 0x1fd407f881703f6 0x26c48680fd01f2 0x221425980ab01c2))) (q (q (w 0x15740b84125816e 0x1a3c6618cc51b56 0x241c092891b0c72 0x221407f881711fe) (w 0x26c42580ab0966 0xaf2092c0fd016e 0x347c2cb87d1087a 0x6c40db818909ca)) (q (w 0xeac42d853b03e2 0x14bc0938da71236 0x1fd466e889d0732 0x384259897b0672) (w 0x3f405b809b0156 0x26c0928297024a 0x8342df409b816e 0x2de19f841c8157)))) (q (q (q (w 0x17a419b83a30ce1 0x4742e085c30c36 0x256453884b907e6 0x85a07ec543126a) (w 0x2c5c14041258222 0x184c331415794b2 0x186c1758d9282e3 0x71e12089d5065e)) (q (w 0x2172103c1391a19 0x24840ae42098136 0x83c1068332845b 0xf341ce83d0845f) (w 0x36a2159cc4f052f 0x253405e422f845e 0x235215ec1890386 0xb5e04d84b30406))) (q (q (w 0x9041a08c2519c1 0x1b5c3938c268677 0xae4140436f82ba 0xb5e16b82088573) (w 0x223a1cec53b1575 0xb5e16b842b8136 0x2354229c6930ff5 0x26c16b888f0136)) (q (w 0xb3462742d78412 0x133603d8b528903 0x17a42e1894315f5 0x182c497866b0746) (w 0x256449a854301fa 0x1486297880881fb 0x14e61f283e10f3d 0xed42dcc21915e1)))))) (q (q (q (q (q (w 0x52c0a28539064a 0x2240f882bc864b 0xddc1c18968857b 0xf3424083d286ef) (w 0x1a3c2b08cae8707 0x9ac64744818c72 0xcda135c2b30706 0xbe2159c9d505d6)) (q (w 0x186c197438385ba 0xfcc2f483a30b8a 0x12e425e871d125e 0x234a2e5c93512b2) (w 0x251c2cd8429090e 0x18ec4cf8cc90a76 0xdd414583ef0c5a 0x2c17c82fb06e6))) (q (q (w 0x26c46882db0622 0x27043d883ab0d26 0x1c4438b85211012 0x23543e288b5132a) (w 0x57c0ae807103b2 0xa2e16b809b024e 0x18d636789371169 0xa2e16b81270516)) (q (w 0x26c0ae81e71195 0xa2c31a8637824e 0x2362145c2d7024e 0x265429088310902) (w 0x1a4c69244818136 0x302c1d188d511b2 0x49c24086cf126e 0x30e43ec44818136)))) (q (q (q (w 0x1b8434285670f16 0x103a31ac8f70d1a 0x8dc2be83f7085a 0x1bec4c086f108f2) (w 0xf4a216c53d0a82 0x19ae1be82ff050a 0x460c842d1055 0x2c37d86f1046e)) (q (w 0x1b82216c1270622 0x19ac2168915073a 0xb6c093831903ce 0x302c1d483a50746) (w 0x302c1d182db0c6a 0x1c34393877711aa 0x1b644e08937126a 0x1b4436786d50dae))) (q (q (w 0xa2c240809b0c6e 0xa2e04d887705ae 0xb5e1be82cd151d 0xa2c1cec09b0fcd) (w 0x184c3168d0e8517 0x12060a28538885b 0xf661ec83db096d 0x23520d3c1a70b81)) (q (w 0x6143b443db8136 0x6c60d881b70112 0x32da19dc33b0ff5 0x1f14133855f0592) (w 0x1dac0b08af900d6 0x150c0f3871f0d9e 0xcec46580fd023a 0x20c41a084530482))))) (q (q (q (q (w 0x3f61ed809b111e 0x822229cbcf10c5 0x29344fe40fd81fa 0x150c1d588b51752) (w 0x160421687e48413 0x14ec659859b047a 0x2a8c3d881fd13fa 0x347c38a87170f8a)) (q (w 0x12cc31183ab116a 0x26c3498831024e 0xc441a686248abf 0x232c34985210abe) (w 0x202407e83db01c2 0x82404d828b01e2 0x234a07ec0fd024e 0x26c43b45219b36))) (q (q (w 0x293a07ec0fd0abf 0x15bc421458180da 0x8445ff46358be2 0x148231bc01b041a) (w 0x1e9c31a8a8b0fb2 0x202434686391062 0x3c407e809b11b2 0x21f207ec3db0516)) (q (w 0x21da145c8070bba 0x4121edc09b01fa 0x416024869d0d82 0x32ca24dc49b1839) (w 0xf6c1ce452183de 0xf6e51684b6873b 0x330231ac2cf0f75 0x2b6234ec33f026a)))) (q (q (q (w 0xcdc331865f05d6 0xf6c33846c1878e 0x137c56843db925e 0xbe01782148dd3) (w 0x1bc60ae8b3917b1 0x2b8a379cd590b81 0x1574696470585c2 0x31d420b83f08e3b)) (q (w 0x11e428a857c8e6f 0xd8e1b181cc88f3 0x31da28acb7d1045 0x1d261e983cd059a) (w 0x3472039c07302e5 0x1d663a483770752 0x4a462d475f8e72 0x1e661bb87488ec3))) (q (q (w 0x1e9e1f984b50de5 0x1ea639c8c8f0e91 0x16aa3d9c4790ebd 0x1f06245843b086e) (w 0x1e620a5c14b066d 0x1e660ed899501de 0x3be0778ae50d51 0x4120a5c2490295)) (q (w 0xcfc0e347c38192 0x1f3e15d8262838f 0x1ed60f081e90f69 0x1f9643783ab10ad) (w 0x16ec40fc4670bf1 0x18541e384d70582 0x14ca416c6870d12 0x10e42c4883b89e2))))))) (q (q (q (q (q (q (w 0x216e06281b7035a 0x21a61a08c250c49 0x250c19a867b0c49 0x226443488669117) (w 0x13640de48af922a 0x22640a788ae91df 0x22be482890d11c2 0x2342313c4dd0c4d)) (q (w 0x28ec255490f8a22 0x1b3466589049243 0x19a447d88670682 0x572366c90d029e) (w 0x1b34457492b81f2 0x412366c89911c2 0x257439886f90a16 0x34dc33641058092))) (q (q (w 0x1c0c35c89590f4a 0x18bc16d82f9151e 0x9f42d28c168a17 0x94c0cc85d710c6) (w 0x293a0ccc62f144a 0x22d45578cc900aa 0x1e943cd871712b2 0x142c07480fb0332)) (q (w 0x1a44437862f10ca 0x12443687ff10c2 0xb6c3c9834b02aa 0x6f443040fb9336) (w 0x18841a580fb0fca 0xd0c1a588570686 0x21e219808681f7 0x16fc2de80670495)))) (q (q (q (w 0x1b5c4ee8cfa8333 0x1e4e3478b8e8867 0x165420d84210919 0x1656292859903ee) (w 0x22d2457cd0b0c11 0x24be44e82db1ace 0xc4a49cc04f02c5 0x84430f431383ee)) (q (w 0x26c43c4945841e 0x1c43e2495590ee 0x2d9c040826692e3 0x238c04d88d28103) (w 0x16562a8859492e7 0x25ee2a285eb0ce1 0x3dc0b1802d0961 0x1db44c387770db2))) (q (q (w 0x17c41fd85bc9343 0x584014815c9347 0xe141bc89468053 0x2b8401486ac928f) (w 0x1c7c39189370da6 0xa245a286fa935b 0x270e2ac8c688513 0x199c33286390d31)) (q (w 0x16bc01e82629393 0xb445649cf8442 0x58c25884ab009e 0xf8c26748ad82ba) (w 0x10ac44849d387c2 0x59c2dc87688857 0xcec34e81c7027e 0x25e446c83431062))))) (q (q (q (q (w 0xb1457f416790ba 0x71e13982450f22 0x21722dccd8b1725 0x4ec0b386691a6a) (w 0x18cc3188c1282cf 0x1a761c083ca8c67 0x2bc20b3c167119d 0xf438047918682)) (q (w 0x83410885c08e03 0x15a42b1880693e7 0x2cb41a5874093fb 0x286e00f80150036) (w 0x1540648031149d 0x286c31b8840945b 0x2a323edc7db1096 0x25bc2a54a1b8912))) (q (q (w 0x25be2ac81968a97 0x1b2a2d8c5dd0b61 0x1b2e16d80ed0202 0x754234846f17d1) (w 0x28ce0768c66945f 0x100a526c4970955 0xe0428a445d88ba 0x82c383451586e6)) (q (w 0x263406747078422 0x16b438385e6819f 0x7c00a88be94c3 0x18dc3bf4a718036) (w 0x6c00a801f0966 0x5400f877e9503 0x8440554a838036 0x25f426189448157)))) (q (q (q (w 0x2ac4f989bf0c72 0x7c540877b1506 0x212c13c801b002a 0x7c1a387408157) (w 0xf324a2c01b002a 0x312441189450a2a 0x1f6c0f387770e52 0x1456055884f1096)) (q (w 0x1454563850f0ed1 0x5400f80ab109e 0x2ae3ed81e70036 0x7c1d58b590ef9) (w 0x83400d8015041e 0x298441e420f8746 0x83c429856d0dc2 0xe8c108820b04ea))) (q (q (w 0x210431b80ab14e2 0x83e1d78b5c8157 0x9d61f485d91259 0xebe18b89a5184d) (w 0x26fa28aca8517a9 0x257c2df883d837a 0x16fc41e85c09083 0x136413c8211041a)) (q (w 0x8445ff80ab1072 0x7c3bf801b041a 0x5445f801b002a 0x2bca00dc01b003e) (w 0x78c1e940ab829e 0x360c05a4211859e 0x20f60a7820484f3 0x1dfa425c4d9099d)))))) (q (q (q (q (q (w 0x22fa4a2c2330b8a 0xf8c1f0855b1096 0x4f44f34a618036 0x137445f49e789b6) (w 0xf8c1f084d314e3 0x79c3f989ff0036 0x107c2128a610f16 0x2986259801b0832)) (q (w 0x1932538ca710fe5 0xe1463b4a818a0e 0xd2c3134a838e92 0xbc41b38aea8c4f) (w 0x1a344f1861f0ff6 0xf8c1f287410f2e 0x6c2128419083e 0xb6c3b94a858c72))) (q (q (w 0xf9452a873c8ee7 0x109420c841f151b 0x2a1454cc01b07be 0x2ad63468aea950b) (w 0x1d0400d85390efd 0x2cc2f489448a73 0x6c1f083e51552 0x2ce1d583d10e3e)) (q (w 0xc6c0b080290b01 0x24dc4ac86d31992 0x1c7c391860d05c6 0xb8e1d583d1075e) (w 0x2b8418b806d0e09 0x1b4c38981610052 0x1c5436b8924875f 0xb844d7831701c2)))) (q (q (q (w 0x8c1c684ff03de 0x1dbc1e687b31592 0xb3416583af0e46 0xd1c54c864705c6) (w 0x347c49d878f0f1a 0x47429f85450ed2 0x14ec42584d70f16 0xf8421283d50e66)) (q (w 0x6c1f18419083e 0x2a143bc83ab14c2 0x8e3a085390efa 0x19c42f485bd0efd) (w 0x160600d83e107ca 0x1e2a382c11d075d 0x1c1426984d91576 0x16043d687af131a))) (q (q (w 0x8c05982cd0596 0x1ccc29c877d0756 0x107c1f0842507aa 0x298400d83e30832) (w 0x9d2011ca850ef2 0x8c45f40b38a32 0x107c20c8a710047 0x134a13ac01b084a)) (q (w 0x1fcc1f183e1027a 0x109420f84190046 0x1aa2011c2750036 0x17ea13ac0e701ee) (w 0xf562e085bd0582 0x25221f1c50f0aed 0xf7c54644d38d22 0x107c01188e30136))))) (q (q (q (q (w 0x1da400d84250832 0x10962a880d48833 0x1e6229cc60b0975 0x1dea2c0c7290db2) (w 0x27c2382c07700fa 0x261c4e08bef01fe 0x1d0607286a08e67 0x145624985151265)) (q (w 0x1ae43bcc93d1911 0x1a923bfc7770eda 0x2c0c17e860d0c1e 0x1a964e0877885fb) (w 0x1de62438489122d 0x126e3b38d690935 0x1d9e04d850f1239 0x27da3c6c4dd0d3d))) (q (q (w 0x144c2be478f80ea 0x31423180ba8f33 0x1dfe3bf8ac68f5b 0x49c5368b3902c1) (w 0x212e1098a6c8f67 0x247a48bc38104f9 0x133a48fc54108e6 0x13524a2c5bd08d6)) (q (w 0x5824a4c46708d6 0x2e1a4d7c06d00aa 0xfec4cc49f19b22 0x27de05f87d49333) (w 0x6da530c1ed1951 0xf4a502c1af140a 0x28fa538c38703be 0x318c3b645518aa2)))) (q (q (q (w 0x2e845604a858eee 0x3c45614a8d8b4a 0x19b254cc2db03b6 0x2564082873b08ae) (w 0x1c7c01880e900aa 0x245c56185350a3e 0xb6c5108a29079a 0xe1c1d58a990c5e)) (q (w 0x4162ad8bbc81d3 0x12f228fc6790d2d 0x49c49a82f514be 0x137c4cd862885eb) (w 0x245e0878174897b 0x31252fc0b5170d 0x17ac6af403f807e 0x2b6621f85b29577))) (q (q (w 0x188c31284dd0699 0x1ac008864495c7 0xf9c21f88c307e2 0x33a42d987df0b4a) (w 0xa5442a86270c4a 0x65443b868d1b72 0x25545bb866912ca 0x2b644034627910e)) (q (w 0x189c37086850ac6 0x19a44b289550d1a 0x17dc4214627910e 0x2a2c29488070ad2) (w 0x2ddc31388011b56 0x18e4334882312ca 0x17de44389550d1a 0x1b8442182c515ad)))))))) (q (q (q (q (q (q (q (w 0x208c2ee85df13fa 0x189e44389550d1a 0x210c1af82c50501 0x36e455a46458dc2) (w 0xa6c32289fd0a62 0x25544118b770bee 0x189c3348965110e 0x17dc477887a8bef)) (q (w 0x17de43e888712aa 0x2d222afc55f110d 0x1ef426e834b027a 0x79c0f488010fbe) (w 0x17a45c6462783c2 0x18b45638bc30ed6 0x199c33084ff0c26 0x10b462b857c8c8b))) (q (q (w 0x1c7c3938959131a 0xe6c1c983cd162a 0xe6e23f864506e6 0x1822322cbcf10f9) (w 0x19142f48b5d185e 0x1e044c6897b08fa 0x1c7c392872712b2 0xdcc54583cd0552)) (q (w 0x11fc44088731046 0xe6c2eb887712ea 0x189c3fd88710756 0x222443f855f10f2) (w 0xa2a330c8870bee 0x14c40b8428b8bea 0x1a165e78bc30bca 0x17ec4af84170bc9)))) (q (q (q (w 0x17dc443828b137e 0x10c05f87bc8517 0x13fc4b5841307e2 0x105c23786630bca) (w 0x2c541ea8b9b0c7a 0x8f412b825504a2 0x1a1414585b70106 0xeac1cd862514f6)) (q (w 0x21e431387fb10e2 0x17dc444887f0abe 0x21f2145c661110e 0x189c1cd828b0bbe) (w 0x221c3fd88710756 0x22242af887910fe 0x48c663428b8bee 0x2b844ca85ff12f6))) (q (q (w 0x1c5c36c898712b2 0x2b1c3bb876d0ed6 0xa2c4008c9b0a22 0x1f7c43883ab12ea) (w 0x220425f87fb10ee 0x21e431385f71112 0x10342ff428b8abe 0x1db436c898702c6)) (q (w 0x326c2888ac70eee 0x20042af88790c4e 0x30ca1cdc87702aa 0xe6c3ef44bf89ba) (w 0xe6e2af8879097e 0x13240e389bf15fd 0x186c0a788c48bcb 0x17fe12085e50f3e))))) (q (q (q (q (w 0x21fc330c95f10f9 0x11f44bd80e28d0b 0x26343d889250afa 0x1c5c036806f0dae) (w 0x11fc18d889b0e2a 0x2dba392c3ab12ea 0xe32421c57b08fa 0xf3436182cd0596)) (q (w 0x226e3948717184e 0x331c1fc806f081d 0x210c4bd872b136e 0x226c39a87770f62) (w 0x21cc3928123023e 0xeac4ba847f1102 0xb1c2d381d687f3 0x10b44df89d9058a))) (q (q (w 0x157c43c87b10c8a 0x222443f88710756 0x1bc5a647258bee 0x2b844d782cb149e) (w 0x1ca438b86d9184e 0x131c26484c30e4a 0xeac1fc82330d0a 0x188443b85ff10e2)) (q (w 0x189c2fb888910e6 0x21e443f84bf0fbe 0xe6c0ca828b0abe 0x58c07b88768517) (w 0x26bc1658a4f00de 0x1b6444d8c2715c2 0x220443987290e2e 0x65425f87df0c4e)))) (q (q (q (w 0xeac2af88790736 0x222414583b710e2 0x51c4e943f98bee 0x14d22ffca57029a) (w 0x2d74336860d071a 0x17a432246858756 0xb8c16682cb0d0a 0x210c2ff8025136e)) (q (w 0x1ec42bd853b10ee 0xedc43883f90eee 0x208c1cd81950516 0x17dc444888110e6) (w 0x21fc25f87df0c4e 0x215423f855f10f2 0xb8e2ad85988517 0xe741cdc95710f1))) (q (q (w 0x21ec25e869310fe 0x1c02145c8870516 0x8842d685af0882 0x1dac4ac8bae87f3) (w 0x18bc287857710fa 0x15da2afc47f0516 0x157c43b45f794ca 0x16fc03382788abf)) (q (w 0x205213cc5a51582 0x19e2de85bf00ce 0x6b2313c3f70a11 0x8b42be4645830e) (w 0x2e7c5658402845b 0x1bc036895c8d0b 0x1c9621c848a8e03 0x28fa395c2210bfd)))))) (q (q (q (q (q (w 0x2f7c3454735827a 0x16242c786229087 0x1c922c4c87b110a 0x1cd2392c5890ae6) (w 0xedc42a473589ba 0x1c9421085329137 0x221414586470872 0x153a299c5890ae6)) (q (w 0xcac26b45898c16 0x15643c947258c3a 0x25562b688888f27 0x27ba04bc0970895) (w 0x7bc41e495787d2 0x15142398576907b 0x259603d8b2092bb 0x14ce2ce85330b31))) (q (q (w 0xcca4f7c20f1301 0xf0a4fec2ed0292 0x73c0ea8187114a 0x7940d043c383de) (w 0x79604f80c08343 0x1a1c5d282c51495 0x28ec54448a58c72 0x261c3bb86b901fe)) (q (w 0x131c3454a3b8eda 0x2a2616285fa94cb 0xfc255ac5a519d1 0x1fda565c0430886) (w 0x98a56cc86d0696 0x10c439c4ae59aae 0x192c3268549189e 0x1e944588b930cda)))) (q (q (q (w 0x18bc38186b912b2 0x1d0607a87408863 0xae61af82950571 0x21e43f480f11015) (w 0x12862508a349163 0xb9418483270d5d 0x1c6c16283368d5f 0x2ff42e04a35848a)) (q (w 0x2bae24f80190b4a 0xb941af83230611 0x248c1818d0886bf 0x185400985a506e2) (w 0x16fa06cc0d9093e 0x34c06c835f15d6 0x52405a40d98b4a 0x17042df833708ce))) (q (q (w 0x36430f836b0032 0x27921afc5a505ca 0x3344918371860a 0xd941b5835f0d5e) (w 0x169406c861f0eb6 0x279418640d985ca 0xd7e11285ad0546 0xb942d282450502)) (q (w 0x2a221b2c0d9003e 0x34c19b861f0d02 0x170423382e5019a 0xd962d283650b7e) (w 0x8942d682a30619 0xa040a28a3486d7 0x7c06c836506d6 0x17ea00fc2e50b4a))))) (q (q (q (q (w 0x16fc03283fd146a 0x169417282490b82 0x1da404d877a81b3 0x1c6a06cc01f01b2) (w 0xc3452c8245034e 0x364008822913ca 0xa0206cc2e50b4a 0xdac18685e70722)) (q (w 0x16bc2d689e507da 0x83412483e10452 0x16942df85bd0e36 0x327a0d3c01f05ca) (w 0x17cc4ea80dd14b2 0x1ff406c88210c72 0x3660d382e50b4a 0x179c52a87450b59))) (q (q (w 0x2b7430f84a30836 0x36400f82e50b4a 0xb942d2835e841b 0x9244df85c086bf) (w 0xf521b2c1a70b4a 0x16941b283e1083e 0x8361af820d003e 0x16bc2d683ed0bcd)) (q (w 0x3642d2820d0452 0x310c2e040d986be 0x36412285f5146a 0x6c0d382e50b4a) (w 0x69e1ff8c7081b3 0xc342d683910bcd 0xf7c0238b5507da 0x8a4011420d8b4a)))) (q (q (q (w 0xd7c140820d0b5e 0xb942e089f3048a 0x169406c81a7003e 0x187c32c85e68047) (w 0xfb41868017093a 0x8a42d785ad13ca 0x7c172835f07c2 0x8c1fd85a5034e)) (q (w 0x1c1c454401f81b2 0x169400f80150416 0x7e24e89b0802b 0x8a400b83ed0b61) (w 0x3660a283e08047 0x82e2ea84210bf5 0x83608681150831 0xd7e3f3809b0fd1))) (q (q (w 0xd9642e809b10bd 0xe4630f8681066d 0xf8608b80ff09d9 0xa0220fcbcd0831) (w 0x25ac22d821b0566 0x13b61ff84e48567 0x21e447381171015 0xc744d545b19192)) (q (w 0x128c31283910c2e 0x169427686911746 0x107c03283ff0492 0x2fc45e5431d8832) (w 0xc7427144ed92d6 0xc7620c841f07fe 0x9241a1888b13e9 0x1abe435865980ca))))))) (q (q (q (q (q (q (w 0x1c1e20c841f063a 0x2de05b821b1051 0x107c032831d0e0e 0x1aba18ec4190036) (w 0x106400d8065016e 0x235404d88e4816f 0x13b600a84ec883f 0x21544e580f90fb9)) (q (w 0x236a357c85d0926 0x21e43f488e7164a 0xb6410986af1192 0x6f434688330b5a) (w 0x16941a986231746 0x11041f380150946 0x7412484ed1306 0x106403283ff063a))) (q (q (w 0x86c6c940b7816e 0xe4422082eb0b5a 0x128c43a85a50566 0x6c1ff8065016e) (w 0x2de20c801d0492 0xace22484431795 0xc764df827b0ba9 0x1ebc1e58cc9128d)) (q (w 0x1d54551872918a6 0x258a1a9c62f0eba 0x26e43b4444385d6 0x7b408889270eca) (w 0x4e40394345868a 0xc5c3078c9480e7 0xc5c58d83188893 0x1abe34788a489db)))) (q (q (q (w 0xc6a147c28f0959 0x72624981270392 0x1cd2043c291010d 0x127421242918aca) (w 0x15962988da0884b 0x25122b7c56f145d 0xe2c1f0470787f6 0x1c6e00d8ca287c3)) (q (w 0x2102102c1ef0409 0xfd448f47358b4a 0xf661ec882a87eb 0xd20d8c1ef0361) (w 0x2c8c144403587ae 0xf5e02486ca8513 0x1b2e3fb80f9110d 0x104435285d701b5))) (q (q (w 0xe0449e83e7094e 0x281414d81b681b7 0xa9450244a78082 0x6c4ea42a587ba) (w 0x1d760088d228e8b 0x6143b2c0170831 0x87c68348218312 0x1932415c5a51956)) (q (w 0x1422274c63109d2 0x21060b181610246 0x15145b784150e02 0x26dc071892490eb) (w 0x1054420806f00da 0x140428781e70e62 0x142461d40e38a1a 0x2104037806d0d5a))))) (q (q (q (q (w 0x6dc14d804a8a13 0x1ab621c8437140a 0xc5a445c38b12c1 0x6ca1abc35906ae) (w 0x1740824359811e 0x136c0fa8a4702f6 0x1bea02ec13d13ce 0x61445c41058e02)) (q (w 0x237c04d88ce9153 0x14bc0f882e29173 0x241c45c84d90d26 0x159c0f682ac85c7) (w 0x5cc1a58918923f 0x248e0e881851a06 0x2b64132829304cd 0x17c68181551232))) (q (q (w 0x43c3ba80a70502 0x213c0ea81851246 0x21b2491c1d1030e 0xcec48449279a8e) (w 0x249c3fb8127113e 0x34e24a2c8e710da 0x26ca4a3c8870d96 0x20ac4a349618426)) (q (w 0x247448085a507f2 0x242419d8bf3113e 0x235c49387f710da 0x227a493c8e7128a) (w 0xfe46a1882b128e 0x235c48489010b4a 0x249c08e886d02aa 0x239c3128691123a)))) (q (q (q (w 0x249c6a387f6924f 0x4f40bd492790da 0x249e5f58926928b 0x31ec03384470189) (w 0xfec2cb86c70bf6 0x134426a894d0c32 0x17fc03d81f70aa2 0x25ac4804067909e)) (q (w 0x84c1b981ad008e 0x26cc49982bd0112 0x1c440ed89c11032 0x19c08e83171276) (w 0x7dc48485ff00f6 0x136416d884f11ae 0x2b641a388870ab6 0x227c477891d0756))) (q (q (w 0x19e43689270682 0x78c16786cb16d5 0x19c3e988d700e2 0x2b64477891d0756) (w 0xd0444f83470696 0x29e2033c86d124e 0x33f215ec1e3059e 0xd2c54b88d70d96)) (q (w 0x2b640938347110e 0xd0444f806711ce 0x322a223c86d124e 0xe941d4861106fa) (w 0x1c2c6058ad31266 0x1b2c2b084330e2a 0xb6c1a589110926 0x2b640938347110e)))))) (q (q (q (q (q (w 0xd0444f806711ce 0x2474348886d124e 0x153a033c8d7088e 0x2b72223c5bf0bd2) (w 0x2d41ea46118be6 0x62429384fc8d8f 0x221e03389188d97 0x20a44dd82930839)) (q (w 0xc444278775053a 0x107634b8624853b 0xf545c384170eb9 0x624421475d8b4a) (w 0x159c34348298c7e 0x2b6431248438c7e 0x2b2c10d8a04924f 0x16941528bcb0b5a))) (q (q (w 0x84c4e6889e928f 0x38408489e5053a 0x251c27f8a72853b 0xfe43fb82f3053a) (w 0x248a14ec5a515b2 0x17842228a0502ca 0xf9c52a8bcb0566 0x19ec33c81ed053a)) (q (w 0x24045e785a50c52 0x2b6417984931212 0x1a5c47a86531032 0x24644368927110e) (w 0x221c47a847f0fee 0x221c47a81e1053b 0x1dd43e081a28ca7 0x30a423a85a507f2)))) (q (q (q (w 0x1f4c34b89091202 0x1fdc56c81e9124e 0x221c47a891910da 0xa7614e86531032) (w 0x33f454d87a716b5 0x3e42498c468ca7 0x80c44f477583ce 0x12cc46089110eea)) (q (w 0x21b448c888711ea 0x20aa101c29d02aa 0x240414ec5a507f2 0x80c14583471212) (w 0x23d2101c91910da 0x1e3448c4775910e 0x221e46b820311ce 0x12ac24a8497198d))) (q (q (w 0x156c2ff48c18962 0x4dc24f8aac9247 0x29443cc492789b6 0x30fc2a0853d082a) (w 0x25361678a708f33 0x14d24b1c50f10ed 0x1e624d5c37905c2 0x8d44d8c98d135a)) (q (w 0xb2c61388830e4e 0x1c9a11ac1e7024e 0x1dba4d8c1271362 0x311422c8799075e) (w 0x8d409381e71356 0x2204439828b10e2 0x1c8c20389b0846b 0x22040f382350e3e))))) (q (q (q (q (w 0x21c4093828b10e6 0x101e0938484846b 0x14402981c9020d 0x1c093816102ba) (w 0x24d422440018002 0x1b1400086cf126e 0xf34165838704e2 0x26ac2038c4507a2)) (q (w 0xb2c6254001824e 0xc6c622800787a2 0x1b3c36b89370e4e 0x14e14589ab1102) (w 0x4029840902c1 0xa2c43881271102 0x24d45098316820f 0x1c7c0034271926e))) (q (q (w 0x44d5810704e2 0xe1443881271102 0x9d443b40078516 0x1c44182cb12d2) (w 0x5744d58873070a 0xa2c440800100a6 0x1052003c871024e 0x24f42ec845109d2)) (q (w 0x26b455c8b9504e2 0xf34306871f0e42 0x220400080070a6a 0x21c4093828b10e6) (w 0xc6c6648c4a8003 0x1e317893712b2 0xfcc43f82430cc1 0x124c1a984bb00a7)))) (q (q (q (w 0x21cc44087b910ee 0xa2c42a8871024e 0x1ee41a984ba820f 0x57a1a9c1270926) (w 0x2cc20484150c4e 0x15242a3887706a6 0x49c43988810f72 0x41e4828b10e2)) (q (w 0xd4e3a386cf0f36 0x2ffc4f2825710b5 0xb4c0478b310436 0x21fc2d28d0115ae) (w 0x1584299862510fa 0xa2c32388230d22 0x124c64a43c98966 0xd4c49a800710ee))) (q (q (w 0xde41c283c91112 0x21c4093888106e6 0x8d443d828b10aa 0x20040f187bd03b2) (w 0x23f2003c00103b6 0x1c4467e83f718a6 0x2ffc119831b0392 0x12cc439887f0b4a)) (q (w 0x2204093887d0c5e 0xa2c3dc85470a92 0x9c453441c990e2 0x72408380530c0e) (w 0x1c43881270c5e 0x2f1a003c28b10aa 0x21f443f821b0546 0x15841e4839f15ae))))))))) (q (q (q (q (q (q (q (q (w 0x208c00388890d22 0x21ec14588550c8e 0x78c3de81d9046a 0x21dc00081db1002) (w 0xcec6a2887c8003 0x442a887f000f 0x625984bd0fbe 0x210c403821b165d)) (q (w 0x1584348847515ae 0xeac2d288891a02 0x21fc003887110fa 0x41d184b31046) (w 0x1e1cd800190aa 0x343d084910321 0x2acc27f81ad0c92 0xf9c56583ed0bae))) (q (q (w 0x27944b585ad128e 0x191c0f885ff0442 0x21fc2d284d9076e 0xa2c31788230ab6) (w 0x1c348888910ee 0x36000887910aa 0x2f92029c51d1451 0x21c40068801108e)) (q (w 0x12f43ef8855076e 0x1a44444887709b2 0xa2c0008879000e 0x1a5c311400190fa) (w 0xa2c3348647000f 0x4f460d400d8002 0x7843ef88010696 0x41e000887b03ce)))) (q (q (q (w 0x261c1108a5d0951 0x1864563876d10fa 0x443d84d10922 0x2a0c68e4191820e) (w 0x1b438086a90512 0x24f4492816101ce 0x1ddc3b687290db2 0x64408e81c9958e)) (q (w 0x15b461987df10ee 0x21ec14588731102 0x3444480250002 0x258c145400d820e) (w 0x21c2083c00110f6 0x36083800d076e 0x72408e8a5710fd 0x22044118ac71342))) (q (q (w 0x21c4006810710e6 0xd2c3ef81e7076e 0xa2c43b800110f6 0x1cec4aa400d8c52) (w 0x14ec2bc876b12b2 0xd2c3ef81e7001a 0x21ec083828b0c52 0x21541db88710002)) (q (w 0x143c1f581c8801b 0x21c4093887703ce 0x21ec14588731102 0xedc00688790002) (w 0xe14042419190aa 0x2a0c32786bd0e72 0x1dc43948581127a 0x11fc56387770eda))))) (q (q (q (q (w 0x6841d483a51826 0x79c0b0806d0052 0x143c24d8718810b 0x1b404285130a2e) (w 0x1c4c49281610052 0x21cc4408a430da6 0xa2c093849907ea 0xa6000887b03ce)) (q (w 0x2a0c56485130e71 0xa40f387230ede 0x8d409383f50932 0x21cc440889b10e2) (w 0x443d81e70516 0x360c8800d10f2 0x36006899b0fbd 0x18a2014c50f1869))) (q (q (w 0x150c2af400d801a 0x137443c800110f6 0x350c4344085801a 0x2ada0c8c88910e2) (w 0x261c49a84a9080a 0x124c2bb876d0ed6 0x3742d3861e8343 0x2b403085c0846b)) (q (w 0x7440eb81f31282 0x6441888207046a 0xfe428f867b0ce6 0x21fc23a85a5179e) (w 0x21544cd862510fa 0x191c26e80851112 0x34145800110f6 0x3400084e2810b)))) (q (q (q (w 0x81e6a1833a8323 0x2dec3b589590b71 0x21dc000887b03ce 0x142420a42718516) (w 0x2b8423e88748513 0x1ebc38b86d9131a 0x21c41d5854f0f62 0x18bc0f388731102)) (q (w 0x443d853f0516 0x1a5c3fd88548677 0x21f45e785e90676 0x21ec323888904e2) (w 0x21dc3ef828b0002 0x21a42648b9084e3 0xb2c1d48c268677 0x26840e489b70df6))) (q (q (w 0x2d143bb8729100a 0x79c563876d127a 0x215419d88710393 0x41c43b827110fa) (w 0xa2c43988810322 0x443d87df001a 0x42d2887c8003 0x2a72000c87f010a)) (q (w 0x1a2a006c28115ba 0x1a6a042c4d70b76 0x43c22a41078c72 0x9c61d486a68323) (w 0x34ca145c5e31391 0x444243538246 0xd3c03e89168003 0xde64a5813d0bfe)))))) (q (q (q (q (q (w 0x238a1c2c469129d 0x238a1cdc5250a56 0x1a1a1cfc5530aba 0x1fc1a743c98c7e) (w 0x21a7c17502ee 0xd2c61443f5964a 0x79c5588ac8880f 0x11262b48b0a8813)) (q (w 0x239c22ac20311ad 0x126628784aa890b 0x28fa24dc5550d95 0x147450544bd8ac6) (w 0x11b40e644d18716 0x52420c446d83a2 0x1acc5c1414982a2 0x16419a41518002))) (q (q (w 0x221c3fb405b80b6 0x143c28b880889d3 0x14ce2d289e48a27 0xf9c4478493051d) (w 0x40a2aac38101c2 0xf5408c855d8032 0x143c4498bf309be 0x1694070888f05fa)) (q (w 0x295420b80010c52 0x169444f83810aaa 0x402282131122 0xbf62158533043e) (w 0x94408c801917fd 0x5bc2d289e5008a 0x646c281988a67 0x114115811904e6)))) (q (q (q (w 0x169429989e50b4a 0x1694259837102de 0x224c18283f486e3 0xdc444884d913ca) (w 0x16940b787e1111e 0xe841528802860b 0x3142c7888f13ca 0x1ca410887bf03ee)) (q (w 0x1cd412982570f4a 0x188c45086970c5e 0x175c1ee8273078a 0xe0410d85ad0532) (w 0x42d28ce9113e 0x223a0fbc629068e 0x6f44498371964a 0x1694674889f03ee))) (q (q (w 0x18a41a38001078a 0x224c1b8889e83ef 0x41e281bd12fa 0xbfa1b8c629068e) (w 0x25221d0c25312fe 0x169c00f8c790372 0x1f8c40181b5036e 0xfc4023804308fe)) (q (w 0x197432d88931786 0x11042f386930856 0x16944b585ad07ce 0x223c0fb83c50c46) (w 0x1c2a023c629068e 0x169c17d89ed019e 0x196c63c861f05b2 0x33e00085dd0ca2))))) (q (q (q (q (w 0x1c46478b6d16fd 0x10a405f87bf167a 0x33c2d583f11596 0x10643e0849f08fe) (w 0x10ac4498c0103ce 0x188c44c800b0d26 0xd2c64188a1078a 0x84c1a38001111e)) (q (w 0x119c12c825d0442 0x257c4df82c70552 0x11c12885bf06e2 0x2242038c5a50c52) (w 0x1e9452484311246 0xe0431782ff0d72 0x17a4038889f0d2e 0x84c11082510b7e))) (q (q (w 0x22844478c83008e 0x209c00585a506e2 0x41a586231132 0x19d2023c629068e) (w 0x9cc5cd85fb08de 0x6e66d9862880e3 0x7a023c04710ad 0x31e413d81f785e2)) (q (w 0x445c38423137e 0x10ac2d28cd70026 0x17ec1398b7486e3 0xdc420b85dd0863) (w 0xf9c3f143718b4a 0x33fc128880312d6 0x209c1fd85f50b82 0x1f8444785a51786)))) (q (q (q (w 0x1894023842b09ba 0x27b4263895e8a67 0x12741b085a7162a 0x197c2ee8c79003e) (w 0x2ad402385a50cc6 0xdcc59e87be8aab 0x177412e8667017e 0x31e416382b314fa)) (q (w 0x18e431d85fb160e 0x15cc29987c10aaa 0x1f8464185a51786 0x1894447804709ba) (w 0x14ce2158ae308fe 0x14a4298844d18f1 0x1b644c38803115a 0x1ddc3b68a8507d2))) (q (q (w 0x14cc27f8ac713b6 0x320c0f3889908fe 0x11c21584dd0fc2 0x276a299c88f0002) (w 0x155627f865b147a 0x187c06782ef1b19 0x84c110877d093e 0x209c5e5896b0ca2)) (q (w 0x223c3f08c8303ce 0xdc46008ab508fe 0x2f0c26e85330d1a 0x10ac2d280470ae6) (w 0x9940c38b14819f 0xfc460a81b5007a 0x2ad42ee865d0b52 0x7bc060455f9596))))))) (q (q (q (q (q (q (w 0xaec16380810f82 0x157c5b2823d0bea 0xf9c56587e31006 0x2ad46008555019e) (w 0x1884346837108fe 0x15cc4138c830a66 0x79c44785a51786 0x11c21584dd0fc2)) (q (w 0x16940d488568103 0x278c42b40c18102 0x10aa040c0810182 0x11c040889309b2) (w 0x16b41148b748103 0x105c52a85e707e2 0x16f41398247016a 0x3062d281990b7e))) (q (q (w 0xb1c067c06503a9 0x119c4df8a890206 0x251c1f08802848f 0xfe417e882b0002) (w 0x169431085930b16 0x223c26c8081113e 0xdc642b80471126 0x13fc40181fd128d)) (q (w 0x2cf43a583e10f7e 0xc140008c830702 0x227c1b8862513c6 0x137c3f0888f0102) (w 0xc1642b80471126 0x18944f183f50789 0xdc61828081113e 0x10fc3b68997128d)))) (q (q (q (w 0x143c1f383f1163e 0x7644a343c59056 0x29542eb8445127e 0xe0440183c51796) (w 0x20ac23f80011782 0x143c25f889105fa 0x18841fc8305113e 0x1694040804706e2)) (q (w 0x2c943f042fd911e 0x4182889f05fa 0x169431083f91056 0x11c040888f06e2) (w 0x20645783d2808f 0x1212023c04710ad 0x8217ec97909ba 0x11145e543058942))) (q (q (w 0x2c941db885c86e3 0x21721f0c0150002 0xf8443643f5964a 0xedc4bc87dd076e) (w 0xd0c32c841c87c3 0xf842b98bcd09c6 0xcc433d86968857 0x15cc1a181350c4a)) (q (w 0x138c17685a51786 0xf842b9842b0832 0x159c31083c8826b 0x138a215c3bf1306) (w 0x179c5ba444582aa 0x19fc04184d68943 0x348c20b85fb0722 0xbb424f8a350c3e))))) (q (q (q (q (w 0x4d40d381490832 0x1a1a09ac5a51786 0x131426083310c42 0x3456e89d50c3a) (w 0x23620a4c5a508b6 0x79c5928adf0c5e 0x2fc3ee863510da 0x5242fd8b07058e)) (q (w 0xf8400d8bc309ba 0x15cc20b87c10566 0x2f2c2f085d70b4a 0xfb44b582210076) (w 0xace00a8001026a 0x17841ea84a30019 0x170412283ed1796 0x16940088417016a))) (q (q (w 0x4c159841b0036 0x127404242b3826a 0x7cc0df84e30856 0xefc2b380c50c7e) (w 0x11bc3e080170bf6 0x2162d28bc30ae6 0x2fa0dfc4610915 0x16945e181bf010a)) (q (w 0xfd443640858ae6 0x2d5401e87910fba 0x4c2d282b314aa 0x5400081350022) (w 0x12a4249885e837f 0x143c20887a109d6 0x6fc26e82fd02ce 0xf42d687910bae)))) (q (q (q (w 0xacc52a83e716aa 0xf842d280150002 0x4d609a80110026 0x17920dfc45b0019) (w 0xedc5c882070676 0xace2d283410482 0x8ba17ec24d0bc9 0xcee3288bd7098a)) (q (w 0x18945aa85ad091e 0x15cc31484e3034e 0xacc00a8cd70026 0xcea1c8c5a5026a) (w 0x1c941c88bcb0bbe 0x17041ea841708d6 0x18a431284e305fa 0x4d42d28bc30ae6))) (q (q (w 0x319433142fd8566 0x1e144c6808106e6 0x333421a433b8c12 0x18d423f833b03b2) (w 0xec55e8085810a 0x25ac2eb85df0082 0x6c5e185e91796 0x4d4159801519ae)) (q (w 0xb5404240418b4a 0x10c2d6848f0bae 0x127c0208b55007a 0x135c66b86210c2a) (w 0xc9c20b894908d6 0x17a42e083d5048a 0xacc09a801b1786 0x16940d382fd002a)))))) (q (q (q (q (q (w 0x29ec27886c08083 0x25dc31084c703ae 0x335c00b801f0642 0x9cc1638b750bba) (w 0xfec12689bf1512 0x4d42d28bc30082 0x10617e80150566 0x123c2ef829b16ed)) (q (w 0xd94020897d0292 0x4d400d85a50566 0x21619389488083 0x1cda020c041008d) (w 0x71c24785fb044e 0x2784159813b045e 0x2f0c00a80410686 0x10602381350b4a))) (q (q (w 0x2d54176849f17ad 0xab209ac5a5034e 0x4436341c78ace 0x295414f822b082e) (w 0x89e2d28bcb12d6 0x18a431284d90d2d 0x93626c8860845f 0xe0407c862f0741)) (q (w 0x19c3ee885d10de 0x2ccc12686230d2e 0x2f2c10985d70002 0x165214dc96b002a) (w 0x5c430869309b2 0x2f2c14f822b0bba 0xab61fd896b002a 0x2e430e84cb066d)))) (q (q (q (w 0x19a422d800d13aa 0x6c2d282ad0536 0x365e5896b053e 0x18a433c832709a9) (w 0x16f42e081490c46 0x21431441498b4a 0x16f40a483d5049a 0x25ac14f800d0b82)) (q (w 0x3600d85a51796 0x21600f85510d2d 0x21820a4c3ed002d 0x2dd413b85d50d26) (w 0xfc424f84410c3e 0xc7c04281490832 0x540d386230c52 0x2e8c2df814f001a))) (q (q (w 0x9342d285bd07f6 0x294c33989be810b 0x16b45ba813504e6 0x4d631180150b4a) (w 0x26fa14dc9770f15 0x6f425083d504e6 0x4d4220829b0d26 0x21412686231292)) (q (w 0x542d2800d029e 0x75a006c0470082 0x11ac237861f01ba 0x17ec105831f0646) (w 0x21613982770e6a 0x18a42d286930942 0x1a5a06ec623002a 0x37209ac8db073a))))) (q (q (q (q (w 0x2145ba40dd8882 0x169409a869301ba 0x544bc86290c46 0x3763068252810b) (w 0x1e8c2d682f90bae 0x1d444ee82130d72 0x3e424984ad051e 0x1a44430424d8702)) (q (w 0x257a042c623010a 0x18a404283270242 0x128c0df8226810b 0x6c2d28a550836) (w 0x2f2c14f822b0026 0x236a090c96b002a 0x348a0dfc39d0d26 0x175430f84a30026))) (q (q (w 0x105c21084a104ee 0x2e8c124831f016a 0x48404285bf0b7a 0x25e43118629037e) (w 0x752042c0150b4a 0xcac19486250b26 0x175430f8121863e 0x128400982770946)) (q (w 0x1084234846507e2 0x540818227082e 0x16942df82490b7a 0x23d2124c08509c6) (w 0x119c081428f80ce 0x128c0908bd68537 0x348c13b80130416 0x1084235846f0942)))) (q (q (q (w 0x17041ea8245082e 0x1282090c0150b4a 0x26fc1398b750882 0x542d282270242) (w 0x128422082268243 0x16944df827316ea 0xf9c12688ca8417 0x82c1ea841714aa)) (q (w 0x169412481210fd6 0x54000828f010a 0x348c20d80b68243 0x11d414d80190022) (w 0xf22105c5a51746 0x5c69142278aa6 0x4126885c848b 0x17842d583e70fba))) (q (q (w 0x1a4400d868715ba 0xc8c11382450ac2 0x2fcc348820b0b82 0x48423a845b10c2) (w 0xa3c00680850b4a 0x217c02380150082 0x137c4304121801a 0x10400680850242)) (q (w 0x26c46d4121808e 0x217a0b3c4df02ce 0x2140908167073a 0x11c0208015001a) (w 0x1060f88a04801b 0x21632184ef17ad 0x3602382b30019 0x186c3cf84c9040d)))))))) (q (q (q (q (q (q (w 0x352c33d832f008f 0x1fec1db82410682 0xcbc02383348243 0x11e1db82410682) (w 0x2a2423582411855 0x48402382c5137e 0xa4c1da41678682 0x186c00d82b9060e)) (q (w 0x48416289bf0f3e 0x1f2a103c341008e 0x203c0e283b506b2 0x1fb448189c51a3e) (w 0xe8c1c088dd119a 0xd0430d88c5023a 0x19c023801b0572 0x1fec2c585930d26))) (q (q (w 0x81c105c001076e 0x26fc3cf83b709c6 0x340908047058a 0x164240416782ce) (w 0x6c0b38b6704ce 0x1e7c30d88c50482 0x48402382c5137e 0x186c462813b0682)) (q (w 0x48416289bf0f3e 0xdba090c0470682 0xe743da87e91162 0x6b41058697026a) (w 0xe403d80370236 0x70419283b51a9a 0xb2415c8145038a 0x4741d187fb0036)))) (q (q (q (w 0xedc02384c90276 0x2d9c06c40378682 0x9041a0801b006e 0x2bfc4a183bf00ca) (w 0x11c09089d10b7e 0xde00683410482 0xde01b800d1129 0x9aa01cc23d105d)) (q (w 0x12242cf404796da 0x135430c89f081b3 0x4861fd85571332 0x3601b800d10c5) (w 0x202a01bc0dd05f1 0x1a5a06ec8090136 0x13e43d54135930a 0x14a429888d282cf))) (q (q (w 0x26c14e89028383 0x29aa0e2c34711d2 0x82e07c82078866 0x80c26f8d650ff1) (w 0x36c48142278136 0x13b2124c381163e 0x1f54377836d023a 0x1db464a8bfb0d42)) (q (w 0x40412487110eaa 0xe043a580e101da 0x26c10183110016 0xd2c3b382db0926) (w 0x411388f709c6 0x716474800d038a 0x1fe412684050a29 0xe0448185a51866))))) (q (q (q (q (w 0x404d8203001a 0x7144b381c511d2 0xb6c55041c590de 0x92641d81ac844f) (w 0x361a0fbc01303ed 0x26fc2fd8b87082e 0xd2c4a5424d8b4a 0xa4e43781c510a6)) (q (w 0x251c4f2855b0e55 0x206c3ea85a503fa 0x45c59e890309fe 0x2b440338381163a) (w 0x136414987f901f2 0xb6c17981c510a6 0x1fe2149c86f001a 0x247400384dd164a))) (q (q (w 0xa6e14988f7038a 0x1d8c03583c30fa9 0x131c38686d7081e 0x1c2438583f30992) (w 0x8f416389b312be 0x2d941f38acb0426 0xc444298bcb0b5a 0x12fc3fc80f9001a)) (q (w 0x2ad454685a5038a 0x47c08242ad90de 0xf4449281630752 0xdd41be87290db2) (w 0x2c30480810f0e 0x4160f3847f0622 0x1f8c27f82ad1035 0x175c5e583e713b6)))) (q (q (q (w 0x240c54685e9020a 0x3e4006847f122a 0x71425f87f903ce 0x21bc14d829311ee) (w 0xb1c3b189f68537 0x1c2c21b89bf0dae 0x9744d983f112be 0x84c110825904a2)) (q (w 0x16945e585ad1596 0x12fc3fc80f9001a 0x240c12cc86f038a 0x240a14dc29b0c52) (w 0x23dc14d82ad979e 0x17a4156429b8526 0x3e414d85d7020a 0xa4c47b84bf0ff2))) (q (q (w 0x21bc0e28915001a 0x2a245af85fa8527 0x15ec08e844d0a76 0x1b5c4c6892501c6) (w 0x79c48a83110016 0xfc214dc5111036 0x25ac53e80b9139e 0x26cc226821307aa)) (q (w 0xa6c393870b0f52 0xc44005850d0a02 0x1f5416582c910de 0x79c23f8293059e) (w 0x240c2d28b25123a 0x3448a80f9055a 0x1ae44b0896a8173 0x2b244ed877707ce)))))) (q (q (w 0x11fc00689030172 0x1fe205cc1e701f2 0x21bc0e280b9097e 0x179c2ad8c068173) (w 0x8bc0fe807104b2 0x45c481881b151a 0x23dc26c8ad100ce 0x71416787d50172)) (q (w 0xa4c164800d05b6 0x6a401e8a9480cf 0x16944f1882b1956 0x19c000886f00e3) (w 0x679206 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(2,3910970977696532963332),(3,1144052860529148120),(4,1062975421309092037),(5,1491011),(6,16711999542),(7,1805979735667294212),(10,127008962437301),(11,119860593524869),(13,163),(14,119860593524871),(15,1139534965237276850),(16,119860593524883),(17,76473007717344430653874309),(20,12544348973408069525572),(23,160531650748429),(25,462799306899207946952516221462738133770261),(26,762596756419350460649460350982),(27,114859316620748507757060116),(28,1148544911861473449),(31,62870636594532526574338181),(32,623989789994563116373902524556),(35,6490685541978626338274668043477024),(36,548888),(41,38388006841621861051400221),(45,855785096552194183),(46,8302003220351229903001),(51,1144051210052943957),(56,1121523316177674409),(57,6789122479188067098759),(64,4058770128960349405216),(65,1121523314164293729),(66,8523427207879213932722),(67,1207024624592855044),(70,92368640614409),(73,29319845686869884097691656),(75,71334740861516989099909253),(77,16979255381),(78,999887088273317903),(85,1148536114761842854),(86,113260906021007),(89,1711554783766814797),(90,117661570228358),(91,5172586446448372684998147017162884),(96,76171108326358146119811240),(101,12544200348019135275027),(103,8191250689517230866567),(106,999917878962176135),(108,77379554481080115515359377),(109,126038965866607537734197269),(110,139102583488540),(111,118209647976595),(113,5679337161630678822224830147256345),(116,38388006936194704312893469),(117,224857241894961),(119,1002816059063645395572853194758),(125,77682782190751096599945312),(126,76473081297118850762317849),(129,9187491977934352736390),(130,2231332483490282524638668419964948),(131,1157565308813115616),(139,562996686222671901),(141,828761849185280148),(144,69823768090473735042547880),(146,6789217066326523355289),(150,3309667),(151,767606847874518221259964350482),(154,77682782078177600469393586),(164,1031444175261311109),(165,1040435979809603719),(168,98966515687445),(171,77380587498728999716487330),(173,1441205211233746973),(179,14131093216321379672084),(184,1153060608063275196),(188,2287666498711490576404),(192,4686035998007800537143),(197,140754199847065),(198,9187519004481194483847),(200,65287897924442826694860933),(201,67103426624814251550908551),(203,1148557009174143198),(204,8781690634856698331304),(208,3579091739247999885392),(209,636378256888360177224578637959),(211,1040455773166428295),(216,66497856761722834489753684),(220,9187451426294507831321),(221,75566387153120553030008978),(222,140204444491992),(223,636377653938295084474554318944),(224,1139532215585316948),(227,9408825870374608806038),(228,309517049934647584596955684889),(242,7674638256168252833927),(251,626465972267852926118792691845),(255,11363577184513824161817),(256,3252323),(257,138546787311701),(258,67102135271651103778979985),(259,309511307094115906558196105236),(260,4685909891718528278550),(261,37782141979262195624779798),(262,99516339626118),(263,1720444884026351671),(264,175925887180817),(266,160531650748420),(267,6789217066326523355284),(273,1950128461331185702),(275,1387177408398270484),(277,810742502202318980),(278,29319845686869884097708052),(280,1026919682631049348),(282,9224389968030521000091),(283,161631296610310),(290,9298190461723727216844),(291,628948804407801289524559536288),(292,5111721884058499449252898944483468),(293,819750800968704134),(294,5152358509229243839262230092038312),(295,1035927981732978822),(297,1711436586065690677),(309,14906410433264178602016),(312,14352044305545041469484),(314,14942245541958624911366),(316,633897239723808981262551138464),(318,2287666510258040504352),(319,1148554806459515033),(320,102266259734690),(324,46525130010744942251767831228198420505),(325,76473708684613131806671021),(327,138555176222816),(328,136903896260761),(331,14906410421716353720352),(334,9298199470569967493289),(336,549711874340239876355876110484),(338,76171071383303461140668564),(341,1040457422433755271),(343,14094753694022032130095),(346,1153060607526084765),(348,105016045478050),(350,1441221703438114833),(353,67103352950413652806238343),(363,571987392802955284),(369,139103657795741),(376,837769598330101906),(378,124830114288837714772418585),(386,8338856175002692501651),(393,633900261816965561004399460497),(398,9372081034555299676359),(406,38386863039906499495460884),(418,6936791016166615359572),(423,5030572426815351890409900714655889),(425,1261038133911388167),(427,1396149423549374486),(430,155039394127890),(431,139102583455768),(433,7010614031154278482062),(434,16980295848),(436,549711270947254737214635131022),(437,8449626698792509481108),(439,29318738738110273448755220),(440,1040457422836703428),(443,1819512527667970077),(444,2765606862913872827928522269713498549685297305),(449,1387141674538803220),(450,15436669071),(454,307041168527758110209454997532),(455,851279847053607069),(459,9445872477612233072813),(461,9335065932723589333078),(462,1139537711398584407),(463,9408852910117939150934),(471,69952773377026010453851045877095014422),(472,9445872513899808006341),(473,38085074311363111413989420),(474,105015642783906),(482,23021226835763535015772700501157085335121981734972),(483,1130507972356915350),(484,1153061707239350462),(490,1144041314113405126),(491,6287759928510736227634058669236230),(492,14648255077280829849604),(493,7748727289405614060789395989651518),(494,16913375373),(495,887298196832829572),(497,12987070831177568526416),(498,124804368744580),(503,9335178538108174434461),(504,13691822212),(508,9298190461721445212293),(512,4612235505416387600413),(513,126457663250566),(515,9187239743366313959569),(516,436899745551056921),(517,7140250064340488503568602849550356),(520,1711436585126035509),(521,53332488470545),(522,15053020595190753755202),(524,9798992004),(526,1144052860529148088),(527,16980574422),(529,8523404687681248616600),(530,1013430327178879111),(531,36875853429412795251048468),(534,14094443002825301549118),(535,15385147574503101579341),(536,628945781982589805106159845544),(537,15827698275141298602004),(545,860288146155643045),(546,123159866687513),(547,115460939186863923771949111),(548,1148554259388358860),(551,10330415389651463372805),(553,1121527164602482785),(554,16912449623),(556,1842030525603495980),(558,126457864577158),(559,1153061706366836926),(566,932349587209011350),(570,1148554809681158351),(572,1585320400316006429),(574,1585320400853245984),(578,16913186940),(588,12544348973407935283220),(589,1126023616599310493),(593,119861130453138),(595,623988277361495025147052269716),(606,1148538315999994006),(607,136903627448473),(614,626464157034187868781952508037),(616,11400650854581838192669),(617,9408960997608910422173),(628,138550612819992),(629,3449173),(630,11438305414230294315014),(634,1157563659545469103),(635,1720444884026638391),(637,136904298659993),(642,12987079838376621506589),(644,123622995615119366364069913),(645,38388006738039069622050836),(649,85770296369245),(650,26297272838395678129823769),(653,227056332455986),(655,1157563658740170975),(656,76472675441733133644497041),(657,77380587498732848476881044),(666,2287666511357552099350),(667,138553499295900),(668,1540298698364862486),(677,262472306053458114634320543810),(678,311992929976338370547801489474),(679,1720444884832075831),(680,1013430327178879126),(686,9187491977934352736403),(690,77380587431177754084917405),(695,9408807865323961450646),(708,1720444884026548279),(721,136354543165644),(723,100067639189659),(728,9298122882436387487794),(741,8377207150223629689048501349703702),(743,130857387704359),(744,1139542110049312935),(745,117661570228361),(746,1144052860663316666),(755,138554371571884),(763,37783433305411993916276796),(764,131407076245678),(765,139654017433774),(767,8523395679932774629508),(776,9408970012505484394658),(789,1153058408905384089),(793,4612240021110173220910),(794,11275468849),(795,15503900835),(802,6936818032816577216652),(809,38386042418287129646303265330078859284),(810,154485544845344),(821,11807303344999421444116),(827,1121521666105204832),(830,1153061709118447799),(833,1031448573240713380),(834,77077507502626044578029774),(846,1441220604396478512),(847,136903694655641),(849,9335083926778918805640),(850,15385147558008749203492),(852,1823994134176776196),(853,1441220603456757785),(854,41874921398441836868142348497662836869),(855,9408979012007554154658),(856,15385147558008749203476),(858,1531332180906229780),(859,4611965271844411719712),(860,3547445),(861,15790975927630359339028),(862,3318029),(863,3481873),(865,1396149423549374502),(868,3252503),(870,7181353014),(873,3449113),(875,3514649),(876,3547417),(879,3318043),(880,1148557009912316094),(881,3514653),(882,3547421),(884,139104932864153),(885,3252517),(888,18135916674775919785852948),(889,93700274433818185980854294),(890,3350823),(891,1769972931565568044),(892,119688268305299409180672066),(893,1783483730447679532),(894,1148538315932745878),(895,18135842874288826065534996),(896,1787965337627672585),(898,7895967656007152246870),(899,8523413694331284504783),(902,3481929),(903,136904298635417),(907,3547447),(909,9445881505701604622486),(910,1148557008704381135),(914,8191322751510859112615),(916,3547457),(918,15053034108739421585474),(920,14610298737421724516418),(921,1878047778421514269),(922,75264155698220744161214630),(924,14942340130748496445506),(925,1720444885033271351),(926,125358956986572),(927,1031423831812808851),(928,14499438108649850052614),(929,1878068121400131634),(930,140200551833772),(932,14906410421716219519008),(933,4612100396326377136148),(934,1153060607593439420),(935,68010194893611054185111712),(937,14093884498192760496183),(939,1130525566757953671),(940,14906410421715883786269),(941,124258908332187),(942,76776087744999523500867752),(943,6490633543660572011995913401925661),(944,14647106643980540108804),(945,153933305774097),(946,981897982155833478),(948,80273342496852),(953,4611965271844411670550),(954,16912449632),(956,9371959419221404950654),(957,963850593599782998),(959,37782510945671615986565152),(960,3481969),(961,684627416702812184),(964,1720444882952634415),(965,1008926177124515936),(966,136903627546777),(967,8523224521153614848135),(969,9408979014756534509774),(970,51177427936563469212387987540404125700),(971,136354073264332),(972,1010265462141159845005101645856),(974,140754199961781),(979,767592648161374726387134816306),(982,7637744768020833730696),(985,215419702752330945951726510088),(987,1035946675980648595),(988,4686035996358532849689),(992,1031448574515880142),(993,25388475337674377253666820),(999,8818331890087829471368),(1004,1148557009912176828),(1005,1335320),(1010,139650191917119),(1017,981897982155882520),(1022,1139536614974202029),(1026,68725651120160),(1034,833265998501306502),(1038,123314344747336099095494722),(1039,131407076188334),(1040,927853683961716870),(1042,6936791021115223023769),(1044,77077507502626042832748701),(1046,77380661294731186580938902),(1049,9482775003198496850098),(1051,1148555359436914863),(1054,67103315912816914985099409),(1055,4686035998005652791334),(1056,1012719580079057849254460727304),(1058,9335178530961348853917),(1060,1720444882952806479),(1061,1387199398966386741),(1062,4685743240939995267094),(1064,1040455223477985427),(1068,1441220604396478496),(1082,25577694894906750154112539950532986128968722882578),(1093,11363757328498918924313),(1094,2213848007116409045024),(1106,9445881522747390787746),(1107,126457663250599),(1108,68010268414839232853581966),(1109,1148557009911881881),(1110,56497869158019043824780075127055523860),(1114,1396185707164639254),(1115,15385134050509878386741),(1116,16980426966),(1117,38387453493361538668937248),(1119,136349240836228),(1120,102762605791365006471888902),(1121,3579051193653321211912),(1123,15384967400829514850324),(1143,140204444491991),(1144,7305658333200229924999),(1159,58830382407709),(1161,1531332181376016466),(1167,9408825870374407446678),(1168,102770058275970783923052564),(1170,1261061223655587860),(1171,1148541614467260563),(1172,1720444885033271358),(1173,10330559516384881221654),(1174,114860497212369227316109380),(1175,74960116002953724585811990),(1176,28412966809682178847457288),(1177,11363577188362450542617),(1178,3383639),(1179,3383607),(1180,10330320810210863775751),(1181,25691961310803128658108438),(1182,3416445),(1183,37782916796576829731733536),(1184,131401304367238),(1186,7969961814928219381896),(1187,5111739217637491343592515572048020),(1188,1076479072627450006),(1189,8523409190179820552345),(1190,175930249289745),(1192,1148557009912430812),(1193,77078245408419437031456921),(1195,1531277205324841037),(1196,3383679),(1197,38388006895682650913603639),(1198,1585336894333091919),(1199,127008962560166),(1202,62870636635070971340005509),(1203,136903694655657),(1204,1819512527466643500),(1205,127008962543780),(1206,29318738792165015527071764),(1207,1148557009174143191),(1208,79170474549257),(1209,1139530566855147724),(1210,4685909893919564873760),(1213,1720444883154100286),(1214,140204713124056),(1215,3121461),(1216,262470492037476332793191841836),(1217,1148519072331514006),(1219,3416405),(1220,29319919527918515348176916),(1221,28412966877232324765974536),(1222,3514721),(1223,1445708812874547232),(1224,53332622688273),(1225,2629941),(1226,1261023840260243476),(1229,12416393268),(1230,77380661434350473959612578),(1231,1720444884831944759),(1233,1148544913740849359),(1234,2629943),(1235,4685720720192743718944),(1236,1013430327178879174),(1239,1261029338288168967),(1241,11363577185613537116185),(1242,4686035991410394767380),(1243,14647012062339038109700),(1246,1148536666665402521),(1247,139654017376430),(1248,3416373),(1249,1148557008301646014),(1250,38388006850642804537008153),(1251,2793781),(1252,9335169523762027266236),(1253,25692699239112873404039188),(1255,8449626696043126374533),(1257,67103352950414751847989380),(1259,3137857),(1260,619042261483807790925434208406),(1261,29319845709414273399390228),(1262,3514709),(1263,1391659019605147668),(1264,140204713124024),(1265,140754199945385),(1266,125909249327253),(1267,123709488152729),(1268,1396163717401862163),(1269,950360688727212182),(1270,9335052421375286984858),(1271,519972560380954584605239971059814409551916),(1272,8523413684433464918167),(1276,9408654724793481052317),(1277,8818584112558756855958),(1278,968375087236694163),(1279,84122774044758),(1280,703187724824897537175839735820),(1281,84122774044756),(1282,623988277361513036796581281932),(1283,26296424243129542303285273),(1284,37783433305389451108917273),(1286,37783433282875301464145940),(1287,1445688469291941908),(1288,1144031964371361887),(1290,38388006873147058443141158),(1291,1121515609998917656),(1292,67707446749699107198189704),(1293,8302034751047588880529),(1294,1396185707164614694),(1295,9335083949870273699973),(1296,4685743240939793858592),(1297,1062973767880474648),(1298,1711437685778513980),(1299,1116979029519540358),(1301,175925887238161),(1302,2435177404755479814165),(1304,1017933926738911410),(1305,14647097636781151133702),(1306,8523427186985741443222),(1307,1400688211777126460),(1308,37783433282875301464260644),(1309,13023838211936069525533),(1311,999919528296767638),(1312,11363757346091440709657),(1314,4686035992510108131383),(1315,7969822190145161576581),(1316,208915598884909),(1317,1153061709319880926),(1318,1531274456545263635),(1319,2435177404754204606468),(1323,69823657410009289765077124),(1324,1139514621721690274),(1325,2213825479221123923976),(1327,69823804974949733726748806),(1328,999920074092650643),(1329,38388006895683748747452445),(1330,77078245444445487419154622),(1331,37783433305410893599178784),(1334,1387141674270367780),(1335,828762948898160788),(1338,15436791891),(1339,127008760733831),(1340,1441221703438303264),(1341,139102919516317),(1342,1139536614974398628),(1343,1031448570488758405),(1344,14020088513048997437500),(1347,1396149973036736550),(1348,139654017433791),(1349,1139514621251829917),(1350,1121527164602982526),(1351,4685743240939995267092),(1352,1022420481855627428),(1353,1022418282630906004),(1355,11437553330685045284889),(1356,2287666511357753401369),(1359,1031424932129742981),(1361,3514711),(1362,1076461478293684399),(1363,26297162157928486757777430),(1364,4685968442362444513312),(1365,77078245444448234050519202),(1367,1396185707164639270),(1369,138554371571901),(1370,1139537714687090857),(1373,21104030009140724628202379155176013868),(1375,4612068869479248314397),(1376,130857387729094),(1377,2287666510258040471572),(1378,8449626694393858932872),(1379,193520556802080),(1380,193520556802073),(1381,1613965),(1382,1720444885033402430),(1383,123159866179671),(1384,139104932864216),(1386,66498483964537087903039633),(1387,9445881505701738938530),(1388,1135044007711178776),(1389,67797767507680004997863488004987306016),(1392,1396149973036507155),(1393,9445854480256220954792),(1394,76171071311239820191498376),(1395,28412966863738020437475350),(1396,12987079838376621940768),(1398,77682819084264537685663913),(1399,1711436586065240109),(1401,1148518522240155798),(1402,65289927187904617560219783),(1403,119307212955735),(1404,193520556818449),(1406,3121493),(1408,114860497212360430753120276),(1411,139654017433777),(1412,9408839379524223475862),(1415,1031427681043259561),(1416,25691961333321128002977817),(1417,1711436584052219964),(1418,1040433780048076967),(1420,9150557956291044147350),(1422,563000536660877337),(1423,15385147560759206117436),(1425,208915598762076),(1426,563003285439946777),(1427,1589840494832894014),(1428,9187442418544758947937),(1429,1148538865957093533),(1431,1031448573240516772),(1432,779215654804922503),(1433,136903627563161),(1434,12987070831176964505632),(1435,208924121587772),(1437,7674638254518985392264),(1438,32987026718737),(1439,2287612455515962130452),(1440,77078319285482020820205758),(1441,972895730905170070),(1442,208915598639163),(1443,136353871487108),(1445,210015244607550),(1448,1135029716073300092),(1450,108312969494662),(1456,1860056472475123774),(1458,76473265944715673285705885),(1459,828759099802173573),(1460,7674638251220450508936),(1462,122408425186410819356295234),(1463,119688342092277903713206338),(1464,122609975935060),(1465,1860118046267129918),(1466,8707894651362471149736),(1468,123159329734855),(1471,29319919473846178935898120),(1472,8523395679381877997718),(1483,7674638264415596716172),(1484,6493974569610130817159),(1486,562997787881807901),(1487,1148538315999994054),(1489,1148554810150936802),(1491,8781690619463803961513),(1494,1139547610023395481),(1496,9445881505701805949078),(1497,2793783),(1498,1540298698834763798),(1500,8191327264458147291289),(1502,549710667369995814319500083332),(1505,1121527164602957921),(1507,129757876101284),(1508,55616491367525793297211525),(1509,129757876101316),(1511,1121527164602982497),(1512,762591013689665897835383635974),(1513,8449437547608159789189),(1515,1126026915805282482),(1516,1387141674270367764),(1518,15385147558008279416877),(1520,1400689311288770615),(1521,1148557009911980201),(1523,8301967182757513920662),(1526,9445881514501254799550),(1527,1387155418031472669),(1529,140204444491960),(1530,1153061708313141438),(1531,12544348973408069525524),(1532,6678482547142590365841),(1533,193520556802065),(1535,1040455773099180166),(1536,1040455773166313607),(1537,119687567288493311217205314),(1539,8744770122914773704864),(1541,11437373172956055117849),(1542,130857387704455),(1543,7969822190145161552008),(1545,37782953658532082238308398),(1549,6789163013784072274053),(1551,67103426665348848495566983),(1552,67103352950426848959185046),(1553,1842030525804879918),(1558,999917878962077849),(1561,136903694557337),(1563,1396214294936739878),(1566,193520556818524),(1570,175930249560109),(1573,3910970977696532979718),(1574,32038563591344653896835078),(1575,1819524075560099884),(1576,67102983902946036691419280),(1577,15385147574503235821645),(1578,13691822227),(1584,7748456756011550802067),(1590,1261023840260227080),(1591,32039855025580842439712786),(1593,9408979015306290380975),(1594,76473007717332334281031812),(1595,1819512527802261548),(1597,1135026966690889852),(1599,119860593524904),(1600,140200551743650),(1602,59243416400319521383055493),(1604,114859316620739711664037924),(1606,6491133664182298020064097695055878),(1610,1540278906819895303),(1611,633902378470167534939766292628),(1612,227807264501402406704572997652),(1616,1139511872942481555),(1618,88520954478620),(1619,88520953921552),(1622,8301845569623112196117),(1624,6494042131851214160008),(1626,213308208881668),(1628,9445872502354264948909),(1630,77380587633858429484122274),(1631,6678405983748827086872),(1635,32039855016569794759639046),(1636,1720444884831682607),(1639,2535563671855448907461399987404804),(1641,160532791599108),(1642,11364509429636689723396),(1643,76473007717336732327542916),(1644,1860056473280561207),(1645,1144041314113142950),(1646,1116978479696093205),(1653,136349105725449),(1654,136349710737540),(1655,1117016417478754461),(1656,1117016417277452433),(1660,4685909891720541560854),(1662,11474266673745844420628),(1663,77380587539282836839481501),(1664,1148554809681133743),(1666,4685909891720541560857),(1673,1013431426018943123),(1679,34086538362897),(1680,9408965499558397722799),(1681,1135033015347019908),(1685,633902378322634137839231926434),(1687,815249950523097250),(1693,9408915964910768808070),(1694,1116979029653635204),(1695,1072076023584829469702064586758),(1696,37782141979262195624779796),(1699,136904298537113),(1704,1040432131183337622),(1709,4612172453919945277469),(1710,314470321581096005162735452204),(1711,2535563671855448907461402672087084),(1712,140204377104438),(1717,175928370511889),(1719,837766848812695697),(1727,837764099563708551),(1730,72241841135667322746634374),(1732,8818399452329718177942),(1735,1391626030229389320),(1737,77077544414110445611589794),(1738,1040457420286337199),(1740,999903581216817175),(1742,614084758006532751171349880980),(1746,810742502202318983),(1749,9445872513899338244253),(1754,72241841135667322746634373),(1755,1387155418165714973),(1757,76473007717336732327542931)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2637238 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236205cc3110371 0x11643cc406780ce 0xbdc59b83d3050a 0x270449e898d0e3e) (w 0x79c3888715126e 0x1cb432641a98702 0x2cdc29c845904a6 0xa142a0893d126a)) (q (w 0x296c49886d10d9e 0x14402b81610f66 0xe940d48319149e 0x2c1c08a070752) (w 0xb6c0f381270622 0x3422a80f501ca 0x1460aa82f301fa 0x55417980fd08a9))) (q (q (w 0x249436889c1044e 0x146006812700a2 0x340202bc15515ed 0x15c4b341a98c36) (w 0x17da02bc0510002 0x17fa0dcc5030c62 0x256422341c58ada 0x289450a879b0466)) (q (w 0xd2c3f3422f8c5e 0x1a5c26f862904b3 0x189433487e70c8e 0x964312428584b2) (w 0x7440f980ac8527 0x19cc501823503ae 0xfe423a851f0cf6 0xc4446685a5179e)))) (q (q (q (w 0x232c32384dd05e6 0xa1403382930d22 0x2b612c87e7001a 0x280c030823503ad) (w 0x2ffc28f867b0ce6 0x16945e783f912be 0x1a44465800d0622 0xbcc05688cd09ba)) (q (w 0xa1403382930c8e 0x96431482590fce 0x96414e88cc815b 0x2b605680010c8e) (w 0x22ec2f48bcf1199 0x150c00683ab08fe 0xa4e1cc8344850b 0xff45838bcf0461))) (q (q (w 0x23c43c78b3104ca 0x306c3b482318486 0x101c0008209023a 0x3743e2829300fe) (w 0x285c14281e103d2 0x30cc25f80671196 0x1f9c46b88ab175a 0x2b612c800d015a)) (q (w 0x10620c5c18b0fd5 0x32940e881390266 0x411a82db022e 0xa7433d86790ce6) (w 0x23ac2d283f9151a 0xd2c056800d0622 0x62c34b86690fd6 0x351c3eb41398c8e))))) (q (q (q (q (w 0x96665689468317 0x1fb42d2822f09fe 0xb6c3238c33045f 0x3840338381001a) (w 0x2b400080ff0316 0xa1426f822e850b 0xe0400682db0c8e 0x3fc0c580e100ce)) (q (w 0x142a117c0ad0002 0x34033822f0756 0x2792117c0010702 0xa164a38ad70436) (w 0x1d2c27f81f10ac2 0xe0405686470fb6 0x1a442d28d010002 0x149c29682448527))) (q (q (w 0x62c14980e104b2 0x1fb42d28475022e 0xb6c11786910c56 0x191c056800d0002) (w 0xa743f6418b8272 0x191c0c583470e1e 0x351c46d41398272 0x4e4147809b06be)) (q (w 0x300c0d04139815a 0x2c35282150dd6 0xe043a581010622 0x1504609418b8a1e) (w 0x1db434e85770752 0x181c302818b0e42 0x193c31885db0bb2 0x2c591864d168a)))) (q (q (q (w 0x62e1c0850f0622 0x32540d08a331805 0x146c275847f12ae 0x62c3cd87a1126a) (w 0x2c16d83810e96 0x124c006850f0622 0xb9c6b7418b815a 0x106410e830b04d2)) (q (w 0x7cc5fc80730266 0x3845fd87cb00fe 0x1e8c275898d17ee 0xf3a039c50f0f42) (w 0xea440781e1131e 0x150441b8633024a 0x181c30281a10a76 0x1cc326864f0c5a))) (q (q (w 0x2c4ad8067053a 0x191c1a587db0622 0x4056850f001a 0x2092039c1390316) (w 0xa7440781250352 0xd2c006818100ce 0xdcc1c380ad0c8e 0x4e40c5800100e6)) (q (w 0x1ddc3948a2a80e7 0x4961c081e917f6 0x191c46e85a507f1 0x251c1e283708267) (w 0x4cc46e85a51a46 0x38432382db0b62 0x41c0800d0e96 0x1f1c0fc847f0a1e)))))) (q (q (q (q (q (w 0x416d85b1024a 0x143c323834b001a 0xd2c14e88dc824b 0x2b403981250c8e) (w 0x1cfc38240738272 0x49604d88dd0d46 0x4ce07f837f12d9 0xbec0d0c05507ad)) (q (w 0x1c5c35c88b5155e 0x27fa0d4c2db0756 0x7e40b981ad0112 0x2304026877a835b) (w 0x25740d680e1021e 0x61c0d487510eee 0x99c1098d6f0726 0x26c03f88e104ca))) (q (q (w 0x70c6b780ba842b 0x22460d81ad030e 0x90c545877b021e 0x7e42038215047a) (w 0x37420987c700fe 0x49400082db0266 0x3403383ab0fb6 0x4e404d834b1156)) (q (w 0x6b60568073090a 0x1fc0b984cd13fd 0x594118877a8387 0x101c03f81c3021e) (w 0x70e0f6834b1156 0x4bc00180ed19a9 0x24dc4e086ed0d92 0x1c7c3908b6d16de)))) (q (q (q (w 0x70c3e38d6b1322 0xb6c09980dd11c2 0x2c61981250002 0x3403383ab0622) (w 0x121404d834b1156 0x6b428684ff00e6 0x3572039c139015a 0xcc5fb40dd86fa)) (q (w 0x1eac1c0898719f2 0xc44005875312b6 0x4e2019c50f0926 0x2092c0731652) (w 0x1fdc3f481250316 0x1ce09c807306be 0x1cc3c680710fd9 0x4be2ba8670824b))) (q (q (w 0x2a2a099c1a90f61 0x229433184c70072 0xe6346863912fa 0x9f209cca7b0fe5) (w 0x29f40e6821303b2 0x1e0c3f98147030a 0xb1c2fa89cf14f6 0x2a2c11e82bb058a)) (q (w 0xaac2d287db06e6 0x84c099842c828f 0xeac2ee8a7d0cca 0x17ec11e81390b4a) (w 0xb6c1d581470966 0x1ec4097826a8267 0x2abc49b87170e3e 0xfec39c895f0466))))) (q (q (q (q (w 0x2f3c2f48133089a 0xe403383ab0fda 0x143428087f70fae 0xc44005850f0a22) (w 0x43ed8073015a 0x13fc3f8800d024a 0xa942d08a228073 0x288438881d9116e)) (q (w 0xb6c1198251155e 0xeac28580e10c5e 0x14d2097c0010702 0x7642c38bbd023a) (w 0xaec2fa8947139e 0x169415587350b7e 0xeac568800105b6 0x1fb426c8623001a))) (q (q (w 0x142c07084a5025e 0x13fc3ed80ad0c52 0xe0403984d915a2 0x1f5c00683ab0002) (w 0x1364568828f022e 0x2b401c87eb00e6 0x34092800105b6 0x4bc2698066825f)) (q (w 0x2b4414781170fae 0x2b401c87eb09b2 0x49400082db00e6 0x22d201cc4ff001a) (w 0x28943d287170342 0x45e1c083ab107e 0xb6c18b81a10629 0x1e94099c717025f)))) (q (q (q (w 0x401c83810e96 0x2b403984b3024a 0x2f2c3f64139801a 0x1d440a3c4a907ce) (w 0x19342eb860b0266 0xe043a581390822 0x12cc09280010072 0x4ce00680ad00e6)) (q (w 0x19342eb860b028d 0xe043a887a50822 0x179c14180048273 0x16944b585ad0882) (w 0x1ae417b82130fda 0x4cc1d483a50272 0x191c1c0874b0202 0x49400080ad05b6))) (q (q (w 0x1601c87f1001a 0x158c00f83670dc1 0x254421f8bca8267 0x364c09987f30bba) (w 0x2ad42d2807308ea 0x18f41778bd68273 0x1ec42c484a8828f 0x17a40d487510317)) (q (w 0x127c0a38b150b7e 0x2f2c10983e716aa 0x12cc00685dd14fa 0xe405681250002) (w 0x2ad403982ab0b4a 0x143fb813900ce 0x14ec0eb41a18fb6 0x7c33885a701ae))))))) (q (q (q (q (q (q (w 0x17a40d487f30f62 0x16fc16282c70bea 0x127c0a38b150502 0xc4410982210f06) (w 0x169400084b3015a 0xeac55a80730556 0x343ed813900ce 0xa043e785be8353)) (q (w 0x2f3c3f541ad962a 0x2a2c2a783ef0bd2 0x1ec425487d70c16 0x1c4438b89870e66) (w 0x18f466d8233155e 0x1e0c01e81ad04f6 0x6a44b583e718aa 0x2ad409c80670342))) (q (q (w 0x1f6c03985a50556 0x340928001015a 0x1600287f70072 0x1c4438b89870315) (w 0x8cc5c04039955e 0x2b645a8aaf023a 0x1cc25f80050fd9 0x1ce0a08418800b)) (q (w 0x662092c0050fb9 0x62e13981398bf6 0x68600683ab00cd 0x6f20d4c5f117d9) (w 0x68443081ad89be 0x257a0d0c005024a 0x25020c9cc1f0326 0x7140ea80110322)))) (q (q (q (w 0x1443041c3827a 0x23345f7880e839b 0x8be0de8066842b 0x732039c07314ad) (w 0x129a118c12509f6 0x188c2d680fb03f6 0x175c27f88630b4a 0x18bc26f82530c9a)) (q (w 0xa3c1a480010702 0xbdc6648a2c81f7 0x1ae44ac88b5155e 0x3ec3d2879b0e2e) (w 0xb6c1c0850b01c2 0x18bc11883490002 0xa3c00683110016 0x4940d081cd0dd2))) (q (q (w 0x6b403340fb800a 0x3ee09281cd01f6 0x1ce039813714ad 0x9320d0c13d1685) (w 0x3418884750bea 0x5e00b8cd6835b 0x7362d286471a45 0x8c62f98d2f1065)) (q (w 0xd2431284a30d2e 0x1f6c2b980050456 0x106c07d8bcf0b4a 0x1a0433f81928457) (w 0xbc42518bd70baa 0xc441158277044a 0x6407d8bcf001a 0x1a0c4b541938836))))) (q (q (q (q (w 0x36140e681930457 0x191c002800d0622 0x3ec5e785a5024a 0xc442d28bcf1b6a) (w 0x64e07d8005001a 0x341888d851745 0x140c98862839b 0x91600288628327)) (q (w 0x1c842d689c11095 0x11fc30483d30bae 0x714003424d8c6a 0x191c3ed80fb0ae6) (w 0x1ffa129c19309ba 0x7840ec80050322 0x1eec0c984dd01f6 0x64c002813d04a6))) (q (q (w 0x143ee80fb03d2 0xa4e3c6819284b3 0xf4c39089c10429 0xe040f981ed0c6a) (w 0x1b8c0cd87fe842b 0x1e40ba80e10d76 0x7444a0851302fe 0x19ec10a81d50386)) (q (w 0x3ec00287db1746 0xe0400682db027a 0x26f430c856d0022 0x4311819309ba) (w 0x9320bfc19309ba 0x5d438481f30f02 0x84c022803b05ee 0x2f3c0a485e912d6)))) (q (q (q (w 0x186426a83fb02fe 0x3ec00289bd0ada 0x64c09e829109ba 0x41c0800d05b6) (w 0x15cc1498253000e 0x64c26e80fb0c8e 0x1e00287dd04b2 0x1374314897d15b1)) (q (w 0x17741d8403b800e 0x27841a48cd718ea 0x121400886390d1a 0x1c00285a5039a) (w 0xee002803b10c6 0x1f6417380850fe5 0x1ff452c8cbd0502 0x1a344f085f3069a))) (q (q (w 0x16945e784750c72 0xc4401d87ed0fee 0x1f6c07d8005001a 0x13740d0403b800e) (w 0x7cc31a8aa91422 0x19c1d589fb03b2 0x17a409280fb0076 0x3418885a513e2)) (q (w 0x114c002886308ce 0x1212022c0fb000a 0x216002800706ca 0x5fe2d2869f0861) (w 0x2a241ea827b183d 0xc442b88a5f0bf6 0x3401d80050ae6 0x2f3c2d28045024a)))))) (q (q (q (q (q (w 0x5fa0c9c0fb048a 0x15cc00286970bba 0x188c07d8bcf0076 0x31ea0bfc12509ba) (w 0x64c3c6817f002e 0x1402282450b4a 0xbc2003c125000e 0x7c2fd827b1b76)) (q (w 0x1c20d84210076 0xc4407d8bcf0b4a 0x2143c68005001a 0x188c34b8245024a) (w 0xec092808509ba 0x2292002c0fb0ae6 0x15b445240078d1a 0xee0c281d6802f))) (q (q (w 0x1b3a022c3871389 0x259c431408599b2 0x4962f9869681f7 0x1d920bfc3ff0b85) (w 0x344c2938193803a 0x840c941a18a5a 0x3660fe80d88043 0x16940608db51a45)) (q (w 0x1eec50d88630327 0x11468f853b0ffe 0x6f403387e50f72 0x21b400281270622) (w 0xd94006885d10be 0x70e28781c8837b 0xd9443681bd10c2 0x14005886710ba)))) (q (q (q (w 0x44b3800d0622 0x7264f884d4837b 0x736114814912d5 0x7ce23a84bd14ae) (w 0x1b54386847f081d 0x23443081e702c2 0xf9c01e8b69011b 0x25ac4e983dd0532)) (q (w 0x20cc11282e90b5a 0xffc08e84cb0462 0x19e40e481f307e6 0x1a4423a8ba30f82) (w 0xc444b380050036 0x7ce2d28623001a 0x2f5c27a831d0331 0x10645de82e9093e))) (q (q (w 0x188c00d8551039a 0x259c00683110242 0x66210ac5a5031a 0x2f5c18e85d504f6) (w 0x106469182e90836 0x34188875d0b4a 0x106c0c585e68463 0x8c411481cd0b5a)) (q (w 0x4840c682150996 0x16940f986970eba 0x188c4b3800d0622 0x6bc044848c8243) (w 0x218a0c5c0111042 0x6f400089670242 0x7362f588ba8243 0x20f9cb6f0e62))))) (q (q (q (q (w 0x11cc45d40fb81f6 0x2c2848875082a 0x23210ac9750622 0xf451f80bf023a) (w 0x2c1c16383e71596 0x26fc4b58b790046 0x8a450f83f307f6 0x22ec29d85ff0392)) (q (w 0x11fc5e781e70bd2 0x1400d83ab10c2 0x16940de800d0622 0x1a4c4be806701f6) (w 0x44b386230242 0x23622b854a8047 0x1d7207dc5a50455 0xc045eb8611063a))) (q (q (w 0x106c25180fb044a 0x361400c86370326 0x3418885a5068e 0x14ac18186668243) (w 0x25ca0c9ca7d0bba 0x55c33185f50c76 0x149432b81ba82af 0x2f2c180830302ae)) (q (w 0x1ff40c983f112d6 0x361400c80110242 0x18dc2d2800d0622 0xd940604019868e) (w 0xc441a386210032 0x5542718001001a 0x30200cc023000a 0x160c14e875d048e)))) (q (q (q (w 0x18945f986930b26 0x3418884e30032 0x8c000800502aa 0x403888608033) (w 0x6600c802309b2 0x1c600c86770045 0x1c401184450009 0x39e0738cce8183)) (q (w 0xc5c64a8cc91899 0x1d543d58c450636 0xeac31787210e22 0x1ebc07084328243) (w 0x11641548cc9042e 0x1054096874305c2 0x24f42178a490e72 0x29142a3880f0242))) (q (q (w 0x18bc1d587b9008a 0x2c1a38bf300ce 0x49c47d80010622 0x26c101800d000a) (w 0x30446e88630926 0x6446680710032 0x17c42b48a4a8033 0x151429f841480e3)) (q (w 0x256428480b30e76 0x1dac36c8987127a 0x2c59a87770eda 0x2b3a059c47f0622) (w 0x15cc011800502aa 0x83c1c640c18032 0x29e416582cd0c02 0x2b1c20487770e52)))))))) (q (q (q (q (q (q (q (w 0x79c188800b01c6 0x8da071c3ab12f6 0x1bd41ab86c30246 0xb2c16684151302) (w 0x1ddc53c83cd08fa 0x38c36b86d90e4e 0x2c49b895912f6 0x79c1d589750622)) (q (w 0x1dac2848ada81c7 0x25d423f80e30d9e 0xc44005886710ba 0x3400283ab03ce) (w 0x65432380e38032 0x21b4059885c8243 0x6409081e710ce 0x70a059c00d000a))) (q (q (w 0x31fa090c3110016 0x1c41cc82b50fb2 0x2174090886d0d1a 0x64000885f10ce) (w 0x304096c00d000a 0x5fa059c0b300ce 0x55e5e183e50486 0x2e04367853b16c1)) (q (w 0x99c035805902c6 0x138a02cc24307fe 0x1a5a0bfc20d1802 0x328420c41938732) (w 0x99c2e9869707fe 0x17d42f98b670b82 0x5fc10b823d0576 0xc242f9819282ff)))) (q (q (q (w 0x5344ec4193842e 0x15cc34b86790377 0x11bc08e8068837b 0xb2412d8b07167e) (w 0x19c18383ab00b2 0x138c0de868d0732 0x16d40c980e1041a 0x184c30d86190b6e)) (q (w 0x55400685e902fe 0x278c1a385730046 0x640f380b30002 0x55c2714059800a) (w 0x140aa8115021a 0x642b980230002 0x1a5c53288dc82af 0xc2413d8ba70732))) (q (q (w 0x186c0ab82170236 0x8c02c8bc30c26 0xd1c06080190ae6 0x166059800113c6) (w 0x5542d2817f179d 0x642b98023000a 0x2cc00089e3068e 0x11ac0dd405980b2)) (q (w 0x64c33d85fb041a 0x186430d8613058a 0x1a5a059c17f09c6 0x85c18483990782) (w 0x2cc5e181570c36 0x140aa834713c6 0x642b980230002 0x38c033405980b2))))) (q (q (q (q (w 0x219c42e812d0242 0x8c0aa84e30966 0x1640ca80190ae6 0x12c2011c00d000a) (w 0x261c0b18059881a 0x2b1c3bb876d0db2 0x6428881e70167 0x1401187ff01e6)) (q (w 0x15143af40c190ba 0x1dac23c857b0a0a 0x38e188800b0e3e 0x1dac071890f1591) (w 0x144446640e388fe 0x48c077411b9592 0xc4400583af06ee 0x56c16682cb1696))) (q (q (w 0x1dbc39486d914f2 0x2564570811b0eee 0x203c1d580e3126e 0x64011806703ce) (w 0x1a5c576800d000a 0x44f180190ae6 0xd1c14e40238182 0x48446640e38002)) (q (w 0x38c00688fb1202 0x3040118be3000a 0x19a00cc0190002 0xd5410782810be6) (w 0x27ba011c5e9001a 0x25ec16682cb0c06 0x2ba423e857d14f2 0xc4400581e70756)))) (q (q (q (w 0x3063d5876d0e42 0x335a071cb270af1 0xe8c6cc40ef83ee 0x46e16d8a870632) (w 0x2372096c37f1531 0x55400c82f301fa 0x17741cf4157800a 0x1a4c41a8951114a)) (q (w 0xd842ae82f082b7 0x13cc3318bd707aa 0x9e423589730c76 0x169400683110b0a) (w 0x55c271815b0d26 0x55400c82f301fa 0x2a240eb417f800a 0x40c0328c0d00c2))) (q (q (w 0x25cc31d823507aa 0x56c2d2800d0622 0xbcc07e815709c6 0x5fc00281550032) (w 0x119c2e7811a80c3 0x11bc08d406588d2 0x1944af85bd0466 0xdcc4998703126e)) (q (w 0x3418882350cc6 0xbcc07e88c90b4a 0x40e00281550032 0x17d42df823d0699) (w 0x184081863d0502 0x20d4006831102fe 0x16943498cb90c4a 0xbcc07e815709c6)))))) (q (q (q (q (q (w 0x18600281550032 0x231c1d587ab0859 0x197c12883e706e6 0x3ec5ba8bcb0cce) (w 0x56c03380610bba 0x3e42d2800d1972 0x6417980fd1192 0x55427186930c4a)) (q (w 0x2f2a030c157000a 0x6b2004c5a50012 0x1944af85bd04a2 0x84c4d98703126e) (w 0x3f446485a5001a 0x140aa801905e6 0xbc41b3846c80cb 0x44251815317ae))) (q (q (w 0x1944b583f10026 0x15fc0048657046a 0x1494295858d0736 0x138c349862500c2) (w 0xbcc07e800d0622 0x169400281550032 0x3694125406182ae 0x119c2fa895f04a2)) (q (w 0x64179800d0622 0x177c58a895e80cb 0x27b40048cd7098e 0x18742d280610836) (w 0xbcc17880130b4e 0x4e00683110032 0xf5416384c703ad 0x17744a885fb1512)))) (q (q (q (w 0xbc406b80130042 0x6417983110b4e 0x2f3c2d28061001a 0x26bc4688c4a8027) (w 0x28740ff828706ea 0x1c5c35c8a79079a 0xeac2a787b10e52 0x18b404281e705b6)) (q (w 0xf5415484c317ae 0x254410980670bf6 0x7c01085dd01f6 0x64002800d0026) (w 0x1842d28bcf0bd2 0x3044c388c08027 0x14c4010401f9026 0x48c00f40c18a52))) (q (q (w 0xeac0f3893b025a 0x20241bf8408803f 0xeac0718545003e 0x2ad46c9806703ce) (w 0x17a400d85a5001a 0x3040a884ff179e 0x6417980050026 0x278432d8430803f)) (q (w 0x34188834d15c6 0x64179800502aa 0x184009801f0b4a 0xec4064013979e) (w 0x1324263812d0832 0xf5416383ab139e 0x16fc0338b071512 0xaac6c98b150502))))) (q (q (q (q (w 0x1694002800d156a 0x18426c80130036 0x3bc01040138032 0x9cc4a88138803f) (w 0x17745e58b75087e 0x341888013003e 0x1694030801905e6 0x17ec09980208027)) (q (w 0xc445ba81990bba 0x169400c82f3001a 0x203200fc27b04ee 0x13f406083ab025a) (w 0xf542fd84c7179e 0x1274099875b00ce 0x136400c8005001a 0x4c31e827b0b4a))) (q (q (w 0x127c0a3403b80c2 0x3ec5e5822107be 0xaac01d80210bba 0x6c0308013003e) (w 0x7e5d984ac8027 0xee46580f9155e 0xb24331862104d1 0x79c51089a706e6)) (q (w 0xb04140863d05b6 0x105c00485df0036 0x25ac1f3803b007a 0xaac24f84190442) (w 0x19c4af82330922 0x108c2de81ad001a 0x1694002815509b2 0x11d400c82f300c2)))) (q (q (q (w 0xb3c3e240d78026 0x2fc0f38039134e 0x13fc32d8625102a 0x2b2c01e803b01ae) (w 0x1064110896b07ce 0xb6c1888491093e 0x19c20b8009001a 0x17a44af823308ea)) (q (w 0x6b4155846f08c2 0x55426c84230b7a 0x6417985a5000a 0x25c201dc0610026) (w 0x58407c815103de 0x1c540ec86d702ba 0xd9c08e831903a6 0xec3ad8bd709ae))) (q (q (w 0x11ac23782810c7a 0x16f42ef82330582 0x105c211800912be 0x5542d2801b0026) (w 0x3400c82db05e6 0x2603084d9000a 0x17bc45d4013919a 0x2dbc39886fb08e6)) (q (w 0x1b5c39380468077 0x26dc380844f16fe 0x79c188800b0076 0xee23f811f0756) (w 0xec28683e913b5 0xdd41be88fb08fe 0xeac561893b12ea 0x35e07c82db03ce))))))) (q (q (q (q (q (q (w 0x24002800d0032 0x18426c88eb0026 0x2433b40138012 0x263456440e380c2) (w 0xdcc49980ef8e16 0xe8c096410389fe 0x14a42b1880f0dc2 0x5c08187d90e7a)) (q (w 0x14006801901c6 0x1a34038801b0012 0x26030801300ce 0x20241bf80ef05f1) (w 0xbcc27f81c102a2 0x1c4002800d05b6 0x232c00980670d1a 0x64030800909b2))) (q (q (w 0x5c5b888a4802f 0x19c00d868d0012 0x188c004c0610026 0x5e1ba8ac28027) (w 0x11fc45d853b0bfd 0xf545838083139e 0x169407e88c90036 0x641798311069a)) (q (w 0x140f381550c52 0x25f4033800d0756 0x2b444658bcf0bd2 0x582030c8cd0012) (w 0x10c36b80bf12e2 0x95c12a87150832 0x2b424f811d12d6 0x1184237806512be)))) (q (q (q (w 0xfec383894908d6 0x79c55a82ab00c2 0x232c033834d179e 0x16943148ad112fa) (w 0x3418888c9119a 0x55400c82f301fa 0x7a021c009000a 0x25ac119831907ce)) (q (w 0x1944af8491023a 0xb6c1fd87071292 0x2ad42d2804301f2 0xbcc0068311069a) (w 0x55400486290032 0x3364381401f800a 0x84c4e589b30c16 0xb6c1f38c5501f6))) (q (q (w 0x106403385e901f2 0xf540418b07139e 0x25f40218bcf003e 0xc441a682ab0b4a) (w 0x18a400c82f3001a 0x186004800502aa 0x13f44ac853b09ed 0x2f5c4d985a70e06)) (q (w 0x196c32882130042 0x1845e5896b0bba 0x20c4e78419093e 0xaac00f83d5160e) (w 0x2f3c2f485a50086 0x188c1a6897d00ce 0x64179800d0622 0x140aa80090c52))))) (q (q (q (q (w 0x24dc6258aae80c3 0x26cc2fd87030552 0x19c021821300ca 0xc441a68ab512fa) (w 0x18a400c82f3001a 0x19600281550012 0x8cc62582a919b5 0xe4286803a8107)) (q (w 0x1944b583e70106 0x2c4449d83750246 0x79c1d582d712ea 0x17a4033806111c2) (w 0xb6c2d28bcf12fa 0x55417980fd001a 0x10c00c80f90012 0x35c0334061800a))) (q (q (w 0x6400680130d1a 0x18603080050086 0x2e2032c68d0025 0x14006801905e6) (w 0x14ec5b940ad8012 0x26cc2ff85bf0e06 0x1694109822104a2 0xfec00f8ac08173)) (q (w 0x6c05c80fb0f16 0xbcc0aa81bf14f6 0x19c1d5812d101a 0x1400c804300ca) (w 0x4c3498061001a 0x23ac00480ad0c52 0x2603080130d26 0x19a009c2ef0609)))) (q (q (q (w 0x2f8445a401f9066 0x1e9c17a40438c5e 0x14544998703126e 0xd74504406185b6) (w 0x48c013800f0dba 0x574500819b023e 0x1c2c36b86e302c6 0x2c445838b0a2e)) (q (w 0x3c400682db0622 0x3e00281dd0032 0x1b5c4ee898d0815 0x1c2c5f74065800a) (w 0x3c46b851100ca 0x2400682db03ba 0x3e00c800501e2 0x1c2c36b80f118d9))) (q (q (w 0x24007828f1116 0x14006801905b6 0xd6c5278a8680cb 0x66c36d818304da) (w 0x2c0918159136e 0x24dc1c580f10622 0x222c38586e30e06 0x125c016899505b6)) (q (w 0x147455f84b1092a 0x1c2c4ee86d701e2 0x3400c82db1116 0x3a411740ad800a) (w 0x234446484d903b6 0xa3c03280ad1196 0x3400c8009001e 0xeac10a400f800a)))))) (q (q (q (q (q (w 0x20cc3168067010a 0x4c177842917ae 0x2f3c2f485a5001a 0x4e063800503ce) (w 0xe2032c0091201 0x20c01d8cc70a1a 0x47c09183750a8a 0x24ec4ba8b111176)) (q (w 0xb6c03383ab05ae 0x79c00c80f9001a 0xa0201cc47f000a 0x86c24f8ad70026) (w 0xaac5e585ad16aa 0x4e2d28d0108ea 0x259414085e11a45 0xb3c3e981ef1612))) (q (q (w 0x4c2eb81050592 0x3e4427811d16a2 0x1f044368d010cd2 0x3400c803908ea) (w 0x235c5e785e9000a 0x19400485a51222 0x20840da40138ae6 0x27944b580fb1596)) (q (w 0x2b24109837309fe 0x27043bb89b31266 0x4c0ae86d10db2 0x21b4155803908ea) (w 0x16945e785e903ce 0x206446b80f900ca 0x1400680191222 0x2c9400240138012)))) (q (q (q (w 0x364a01cc0130032 0x1a5c2f0883305de 0x7a01dc5a51a46 0x9f414083ab05de) (w 0xec2d682130436 0x6416d8769093e 0x49441882ab001a 0x52200fc0090b4a)) (q (w 0x1a5c2dd8475173e 0x3ec2d6803d15ca 0x188c00f822112d6 0x1f1201dc5a50012) (w 0x24fc16784ff0362 0x17a4559847f0102 0x279407d85ad0bae 0xe040f380090442))) (q (q (w 0x145e785a50032 0x97459d87c480cb 0x3ec21d82c9059e 0x348c1ee847f0102) (w 0x140f380090bae 0x2065e785e90b4a 0xeac2638d2b00cd 0x86c128827d12be)) (q (w 0x189404085ad0426 0x202401d8065003e 0x3416d82ab1062 0x140f380390ae6) (w 0x169400980190702 0x3c01c885d179e 0x4e0078039119a 0xeac1c080f90a15))))) (q (q (q (q (w 0x1400688cd003f 0x8bc00c8009051e 0x279201cc8eb09b2 0x6417989470442) (w 0x2b5a01dc5a50012 0x34c068821b1066 0x251c01d841913ca 0x7bc2b688610556)) (q (w 0x2cf43a587c909fe 0x2e8c2f988cb01f2 0xe42d2800505e6 0x641c0880d1072) (w 0x232a032c009051e 0x340328067003e 0x64004828f000a 0x634428841880cb))) (q (q (w 0x1e92040c4d90b4a 0x2b9432582330446 0x3ec2d6803d0bae 0xe04040822112d6) (w 0x64004800d05b6 0x23bc033862f0b4a 0x19426c8629069a 0xc44009828f0072)) (q (w 0xbcc0028155001a 0x4e00780090032 0x1a442b0821b0e35 0x19c4f28119019a) (w 0x13fc00f803b128e 0x7f41798155163a 0x1c2c36b87630f8e 0x2447383811266)))) (q (q (q (w 0x1400c80f9001a 0x169442f800f1016 0x4c46e80131192 0x239c59288c8801f) (w 0x236c00280190012 0x2f62007c013001e 0x62009c64b12fe 0x26bc52740398702)) (q (w 0x39438b86d90632 0xe459b80130f4a 0xc4400585cd04de 0x34093800905b6) (w 0xee002800f0032 0x217400780570009 0x15e0028019164a 0x169442e80f90ca5))) (q (q (w 0x49c00c82db10c6 0x1960068005001e 0x2f6401183890ded 0x1b4436789c112b2) (w 0x2b14377874102ba 0x16fc0268a7709da 0xc6411982b117fe 0xb6c188800b1816)) (q (w 0x3c09384b30032 0x8e2d2800d000a 0x84c07d85e70b59 0xe45e88a6d0506) (w 0x5840ae806d01ca 0x1c4438a89c10dae 0xb6c188800b0046 0x6c00681270012))))))))) (q (q (q (q (q (q (q (q (w 0x640328005001e 0x3d400940238b4a 0x171c2e6803b0072 0x4e0028019001a) (w 0x6437880f91199 0x34002800f024e 0x6400980230702 0x10c2fe8a368027)) (q (w 0x49c1c0884d152e 0x82c46640238c5e 0x3c00c800d024e 0x6841424039800a) (w 0xbcc34888090ac2 0x169400d80090032 0x17cc42e88cb08ea 0x8c0308067151a))) (q (q (w 0xe42d2838103b6 0x76400c800d00ae 0x36002800f0026 0x1400780510031) (w 0x16004800d051e 0x2b0a004c3470001 0x9c2006c2db0756 0x14432400f874a)) (q (w 0x6629680d88027 0x8e0f7813b1791 0xe623b85410aed 0x2c7a009c01310d5) (w 0x444000403b81b6 0x1461c0874a8087 0x15e0eb819f03a9 0x18621085630d09)))) (q (q (q (w 0x1aa2032c2e90001 0x674091811f004e 0x1b943a4815d02c6 0x9e0ed87290db2) (w 0x19e3a887a51601 0xf34165835b0765 0x1ca440280270d56 0xe1c0ed86e50336)) (q (w 0x2061ca8000804f 0x2041c3070001 0xcf400040858616 0x2e61868000815b) (w 0x205fc30f0001 0x43400040c7822a 0x3460858000819b 0x2069c1130001))) (q (q (w 0xce400040d7843a 0x36e172800081b3 0x2071c2e70001 0x89400040e9843e) (w 0x3ee179835081df 0x207ec3990001 0x1e740004103871e 0x42e1cb8000820b)) (q (w 0x2086ca590001 0x2a4c00041119522 0x37e06f80008227 0x208ac5230001) (w 0x2f4c00041198ba2 0x49653780008237 0x2096ca9f0001 0x27e40004133997e))))) (q (q (q (q (w 0x51e58780008273 0x20a8cc970001 0xbcc1ce4153933a 0x5661798a0482af) (w 0x1ab20adc36b0001 0x834000415d85e6 0x5600a800082c3 0x20bfc2f30549)) (q (w 0xbcc1bc400189d2 0x636179834e8307 0x7fa020c2f30081 0xb401584ad0c1e) (w 0xb600288ce8057 0x234494419391aa 0x3212046c62f0cda 0x41c3444199821e))) (q (q (w 0x2a942fc41078d16 0x6b608985ae833f 0xf420d8c56d1859 0xda04ec0b1013a) (w 0x235201bc9c1127a 0x80a058c60d1ab6 0x156c0c141b58136 0x24820c1c4db000a)) (q (w 0x237a0ddc9c1130e 0x6fe47281bd800a 0x45e287811700a1 0xea007c00f1969) (w 0xee28780510702 0x27920e0c04302f9 0x53c44e41c38222 0x3be07780b88393)))) (q (q (q (w 0x576048807902b9 0x74e34785591149 0x126a0ebc0f90ec5 0x1e220eec63f093a) (w 0x11fc1f141f7875a 0x12740c789ec83ff 0x4be07c812e831f 0x13644d484250805)) (q (w 0x82e5ce81b48407 0x80e00284210405 0x752013c02700cd 0x10fc1244067870a) (w 0x6d2106c5371596 0x3844ed40338066 0x124c0798c98841f 0x2fba079c1b50a3a))) (q (q (w 0x12bc307860b09a2 0x82109c6bb13ba 0x298445f4215889a 0x133c0b484d6842f) (w 0x51e0a3801282d3 0x64a10ec6311501 0x88e48c821f8a1e 0x34ec2e04225800a)) (q (w 0x8340db42298b7e 0x261c49e892c836f 0x8741008730841b 0x18bc49e8c53116e) (w 0x103a115c4930702 0x331c0f5847b015e 0x151c25a86e70e62 0x22d464a899f0ec2)))))) (q (q (q (q (q (w 0x1d543d583cd0796 0x8ac39087110e5e 0x124c1c0810101da 0x29140c0862f0802) (w 0x84a057c3810a16 0x9a4009418181fe 0x3a607480128427 0x19606880650109)) (q (w 0x21609b8141117d 0x4a014c0290369 0x4dc3db407780ee 0x4a068c4dd000a) (w 0x31c05c413784ca 0x27e04f8d3c8457 0x12a018c0310f85 0x124c4da422f886e))) (q (q (w 0x205c0ed87f48463 0x8d6002881083b7 0x2b606c80ad10d5 0x318206cc1f90321) (w 0x1e40cc4145828a 0x64620081b480f3 0x1ca0ccc9c50369 0x1140da40738036)) (q (w 0x7e60028b40808b 0x41a0a9c68f02a5 0xe0401b4107800a 0x8de2b38828806f) (w 0xdba122c62f055d 0x3dc015424783ce 0x3de1c581808057 0x4a0c0c34b0025)))) (q (q (q (w 0x864009424985a6 0x92e1a080128433 0x4a126c2d10025 0x1f4009407f80fe) (w 0x1ee03d801280fb 0x4a03ac0750025 0xcfc00940d781ae 0x8e611c801284a3)) (q (w 0x4a11dc23b0025 0x90c009423d847a 0x90612080128487 0x4a10dc21b0025) (w 0x8fc00942218442 0x260048012847f 0x4a129c2610025 0x99c009425584be))) (q (q (w 0x4e131801284af 0x18a212cc0e90b5d 0x97626e825b8302 0x106212fc2410b81) (w 0x986128807d13fa 0x2bcc1df856f18a1 0x1ec0624263829e 0x9a045c08b0492)) (q (w 0x17cc0834027870e 0x293435441078782 0x1954420426584ea 0x1448242678752) (w 0x283c3a44269921a 0x1ae43d18c8884db 0x2e5a137c75113ba 0x4fc20c4271849a))))) (q (q (q (q (w 0xf6a09fcc0f02f6 0xcd419983a30c36 0x24d412085cb023a 0x42420c427592b2) (w 0x50c0bd817715ea 0x29f410d8b6484ef 0xb7c17d42798bba 0x15b413140e581ca)) (q (w 0x9ee00288ec84c7 0xb2412a427d91e6 0x19e03384d484ab 0x2fa029c38700a5) (w 0x982142c0d301ae 0x93c09b42618482 0x110c12b424f8426 0xa0212bc3350666))) (q (q (w 0x277c11342878472 0xeac05781b48523 0x61c6bf8418815f 0xa4e0e881d5030a) (w 0xe0a092c0e90249 0x114425c429b86f6 0x9044af429d8976 0xaae03a8b98854b)) (q (w 0x94a12bc257026d 0xbfa156c32f0572 0x149401042af9b1e 0x1c4158c8a50a56) (w 0x2cba038c5590036 0x842f982810436 0x1a1c1e486890c82 0x16b2159c5a50036)))) (q (q (q (w 0x106215ac5df0436 0x84a160c07700fa 0x20b214cc299053e 0xa7e2b683bf029e) (w 0x2e2075c0eb0829 0x58420c82d901ae 0x37c08e814d062e 0x22403d80bc81af)) (q (w 0x15bc0e38020817b 0xdcc07081b682c3 0xf9c5658b1f0962 0x4fa0dbc50f130e) (w 0x8e03f82510046 0x25bc29784610b35 0x4fe2ac868f0f26 0x30c04880a10041))) (q (q (w 0x121c01040a183ca 0xa7a050c0a10912 0x176432741c78d36 0x79637c821d0e62) (w 0x12620e0c1fb0381 0x143c4c3893d1626 0x9561198254843b 0x1eb4153843b0915)) (q (w 0x95a14fc08f018a 0x9040a1825104c2 0x1c212bc5a5034e 0x159401040718d1e) (w 0x197405f42a78772 0x110455980be858b 0x3a42d685af13ca 0x38c04142d18b4a))))))) (q (q (q (q (q (q (w 0x23c12480c48107 0xf9c10642d383de 0x1a3c158420d8bae 0x53447842b18ab2) (w 0x5361ff824300ea 0x9cc1de8d891555 0x1a2c40f872485ab 0x185c16a83350662)) (q (w 0x106427380d485ab 0x20604080ee81ab 0xac2077c0e31461 0x28e216bc96f1292) (w 0x1ec20c42e18702 0x33c201407580ea 0xb54198407b870a 0x334c07240cf8036))) (q (q (w 0xac5b786eb0e02 0xb56087841881cb 0xb96128814302e5 0x17342e4854f0d99) (w 0x7440c282c085cf 0xbbe11085b285d3 0xe1419b861d02d1 0x50c1dd81d5057e)) (q (w 0x92c12887f4857f 0x5e16e801685e3 0xcd414182eb050d 0x15140e642878662) (w 0x1f3426e8022839b 0x852179c0050fde 0xa0c33289810bc6 0xbac11c82811516)))) (q (q (q (w 0xeb419883350c2e 0x85600d83a3074e 0x22ec554847701d5 0x37600b832d01ba) (w 0x8560a78a7b0429 0x1fc26e81811289 0xbae3ea87f903da 0x1e00d856d000d)) (q (w 0x2240478c810525 0x261c01542f58036 0x99c39089b71382 0x3ac4c08297048e) (w 0x140440e87390e62 0xdf407c80170a1a 0x5e16d81e71622 0x140400b854501b9))) (q (q (w 0xeac0f380f90a1a 0x1ca435c866a802f 0xf344d2812e8057 0x1b4c49c412f8756) (w 0x5e416f87230262 0x32098cac3079a 0x9e43cb412f825e 0x18e42b68a7b106e)) (q (w 0x246c00d85a51346 0x5e648388ff09fe 0x1e5c0a783c71b55 0x4bc123ca7b113a) (w 0x12cc0e6881d1846 0x1a6423f88bd121a 0x91a097c5730cd2 0xfec544812f0756))))) (q (q (q (q (w 0x33fc11e85c10b7e 0x13fc0bc86690d32 0x241c47f85a50ae6 0x63c010412f8036) (w 0xa0434c84491346 0x169415a8cff04f2 0x1fc50c41798036 0xaec16387d10fea)) (q (w 0x7640f481e707f6 0x8f409785c10b7e 0x241c2d281790552 0x4be2b984ff11fe) (w 0x5e600280071215 0x241400b825d0fdd 0x13fc0bc8017800a 0x5e600288970016))) (q (q (w 0x261c36980e502c5 0x4c439087231382 0x7cc06e86c9008e 0x11fc366850d0a02) (w 0x22cc3f7821501f2 0x1b34286850109fe 0x278448584b30622 0x140bc824b1666)) (q (w 0xbcc44b40dd825e 0xbac0248005002e 0x7640f481e7000e 0x64c27f812f01ba) (w 0x205c28888d4800f 0x14444084017800e 0x5c0038193000a 0x242200bc223000f)))) (q (q (q (w 0x1c00b821f000a 0xe8c1438c4e800f 0x15b408340178036 0x1417188ec81bb) (w 0x28c02b40e5800e 0x2c240ac82811902 0x9ea083c01b03de 0x1d3c453412f800e)) (q (w 0x92c0a78c2109aa 0x4c626c855b000a 0x4c43f7801f112d 0x1de20bcc00503e2) (w 0x1c8410887d50406 0x165c45089331382 0x156c0f887f90262 0x5e426c838109a6))) (q (q (w 0x5f40a082d48263 0x60406882c102f6 0x4bc26c813103f6 0x13fc0c980e5051e) (w 0x92c31440d1800e 0x1364568828e81cb 0x1474408412f84f6 0x140038193025e)) (q (w 0x4be46a80d181a2 0x1c9c15e81c90139 0x27636a86d70d7e 0x36541108a7f0025) (w 0x16940d38cdb0832 0x22a420c41318482 0x106205ec0bd168e 0x7f43d680a10112)))))) (q (q (q (q (q (w 0x24401040a180ea 0x7f467880a1018a 0x34448340a180ea 0x7c42ad80bc818b) (w 0x1d41698280817b 0x2440d98185030e 0x28c0528a8b0042 0x7c40a68cf1017a)) (q (w 0x272051c01b14f6 0x78c16781d70906 0x7c405187d119d6 0x13fc062809d8ab6) (w 0x1fd4097800711e6 0x27940d740a381a2 0x624047821b0c26 0x33c441e849d0936))) (q (q (w 0x23fc00f87d1113a 0x156c0f8859b167a 0x3e400388f309fe 0x24641c087f5025e) (w 0x19a406880a30d2a 0x31cc153401f8036 0x4fc4e1868f0e3a 0x6c0f881dd0ab2)) (q (w 0xbb404580b68147 0x904055883d04be 0x22e00d85a51346 0x169408e84c90de5) (w 0x7441d18a86814b 0x28412981850466 0x29408382490436 0xb6c5208703126e)))) (q (q (q (w 0x244045889d01f6 0x33c44d185970042 0x241c59e87d10b4a 0x7c447f838101f2) (w 0x15640ee80a31232 0x246c09784ff0fea 0x1c06888f3003e 0x2a2c6a882be803f)) (q (w 0x187413186950cca 0x6c09e8bb90c2a 0x89c4c9869c8117 0x3840d288451232) (w 0xb0c3ab81cf0746 0x227422e838500f6 0x301c167808b0306 0x33c4010805d0fa2))) (q (q (w 0x16642cb874f0aa2 0x136c2ad89e7027a 0x9da03dc01b03f6 0x50c523815505e2) (w 0x7a045c15505e2 0x34447984ff00f6 0x28d466d401f800e 0x90409885a505da)) (q (w 0x53c33488ff120e 0x205c1bf800d113a 0x205c3fa80f103b6 0x1aba048c0d1003e) (w 0x147446a40a58036 0x246c05280ab9232 0x23cc27f855b0122 0x34400f8817000e))))) (q (q (q (q (w 0x4740a1892e8123 0x2f607f88d4816f 0x7d43a7825100b9 0x3444e801b09b6) (w 0x17626d84d506fe 0x165c3e8855119e1 0x2dc02e81d903be 0x13fc05e855b11aa)) (q (w 0x24426d801f102e 0x17600380d111e6 0x246c055801b03a5 0x23cc00f881700ba) (w 0x1e27f800701a2 0x233a00fc24d1961 0x2aea02ec9090a1e 0x1f404240918bda))) (q (q (w 0xfac03788c28157 0x1aa463b8296817b 0x58c1a9811f00de 0x11fc0f3822d0056) (w 0x2b243bb86d90e52 0x32c30780348057 0x24ac2558163009e 0x261c46a80f913b6)) (q (w 0x1ddc3b686d90d72 0x79c003847f1592 0xa0201ac7f511e6 0x6c545404f8036) (w 0x32e00d8102818b 0x2b5a068c01b0219 0x6c15040fb8036 0x41e00d894a8207)))) (q (q (q (w 0x4e2086c01b0769 0x6c0a9412f8036 0x4e600d82048263 0x320209fc01b0a41) (w 0x6c15c41418036 0x53e00d81c48287 0xab20a9c01b0525 0x6c15841798036)) (q (w 0x6e00d82d682fb 0x1fd41d58b1111a9 0xb6c40b837f03b6 0x48c4ee88c08307) (w 0x11346db86ff0e16 0x60c48d817d11aa 0xd4486800705b6 0xdfc3fa80f103b6))) (q (q (w 0x271c1324123902e 0xf4c16682cb0f2a 0x60e0dd872104d6 0x11842c682490185) (w 0x29400d846f0e8a 0x15640cb89c302fa 0x1bc0c18ceb1236 0x58c08e806b00da)) (q (w 0x23540dd86d1132a 0x24340038123113a 0x3c40ed8035117a 0x1ae40b837f0fea) (w 0x2c4043800306b9 0x1b7c375802f141a 0xd6c4b486fb0d7a 0x253435583cd0596)))))))) (q (q (q (q (q (w 0x1b8c390819b033a 0x246435d86b1100a 0x76c486800700d6 0x205c1bf87f501e2) (w 0x1fd404e89068007 0x235401a80030a5e 0xbc051891a805f 0x2352001c003006a)) (q (w 0xc48c802f963a 0x15f2001c7f5000e 0x78400388d51476 0x23cc23f881706fe) (w 0x227412b88fe806b 0x15b41df80ce80d7 0x33c401f8072810f 0x1f442ad807f031a))) (q (q (w 0x15440ec81df0592 0x3fc05b800d151e 0xdfc00184db11aa 0xbbc47f400d913a) (w 0x3dc6ad83e70bae 0x1c4039891911aa 0x1c006891b0ab2 0x227416d800309b6)) (q (w 0x341288106801b 0x205c01a8003120e 0x5dc08482c0801b 0x257c47f403582f6) (w 0x171201fc3ff0486 0x30406285fb02e2 0x90c03480a9014e 0x1c60b68a2707fe)))) (q (q (q (w 0x7c0628645009d 0x92410c829e80e7 0x22400f8073018a 0x30456a8796803f) (w 0xfec2b5816880e7 0x22fc24f818500e6 0x104c3e8814d003e 0xb940b9889d0756)) (q (w 0x104a00fca7b11e6 0x9843e8889d0756 0xc003807700fe 0x1c400f4073920e) (w 0x340f68699120e 0x246c03980070006 0x45c035401f91e6 0x12cc46a801f1232))) (q (q (w 0x23cc483800302aa 0x5343e8401f9236 0x227451383ab0826 0x7b4039808b02ea) (w 0xc003891b003e 0x7e4798907001a 0x13c060828b0039 0x15b458480a9018a)) (q (w 0x1a41ff86fd01ba 0x289c0b583ff0486 0x7b4001401d82da 0x118c0604069801a) (w 0x4fc16982490176 0x1ae584804f05ea 0x5842b785311b39 0x1f4403f806a80e3))))) (q (q (q (w 0x13c03883a30826 0x3742b68b09018a 0x241c0068003000e 0x241c006801d11e6) (w 0x760348003003e 0x122c0ae8439042d 0x92417a82d30f5a 0x3c446406b944e)) (q (w 0xe040f482cf0826 0x1fc035407185b6 0x14408080710fa2 0x71c07d889d0506) (w 0x243400380dd0ada 0x1a6c034801f001a 0x235400e8919007e 0x7648388f30006))) (q (q (w 0x53c087807d02e9 0xc00f801d03da 0xc09e8907001a 0x279c1fd8cee803b) (w 0x241c006800300f6 0x11c4244003803a 0xb9c3f784ab115a 0x1ca436c898712b2)) (q (w 0xfa43bb876d0ed6 0x11fc45989db0afa 0x1fbc006c0f903ce 0x1c0c980050966) (w 0x136400288ed0006 0xc002890b0006 0x3b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,138546787024920),(1,16644759605),(2,2040039),(3,14429167669),(4,16711622708),(5,1491011),(6,4665330580998800808604663502250009),(7,3910993500642472140804),(9,96768164659336),(10,127008962437172),(11,122108297007137875464896575),(12,9445746394416463192209),(13,9408979012007151460502),(14,1144033616793370677),(16,14631420108),(17,7969817686545802666129),(19,2555893127109860622025568286875668),(20,1531277205459083332),(21,262472608174124450414191648788),(22,2039892),(23,1116961433239068697),(24,25388807397082652425232390),(25,4685909891720541560860),(26,7969822190145430036630),(27,1878069771338424340),(28,1585320401323089999),(29,15385615950514420883509),(32,623989789994527079329942306869),(33,86321931657268),(34,572004987136352281),(36,548888),(39,12483674284),(40,563000536660877332),(41,4686035991408582852637),(43,8191210138977971642510),(44,1531274456545263625),(45,855785096552194183),(46,138553900933213),(48,1148544363515281623),(50,828752501658509364),(51,69521425955105634350530710),(53,190836675186307981229779366290361209145351007835832373),(58,9799082121),(59,10268778631),(60,7231862353554964619397),(62,10268778629),(63,10268844169),(64,8449410521610939695156),(65,846779546632224820),(66,1117010915356762244),(67,9408875423716016054422),(70,63473212974266446591045718230008610878),(72,2576175538225186111841110736715820),(73,29319845686869884097691656),(75,71334740861516989099909253),(77,16979255381),(79,9150292210923317878916),(80,74961702832821664457310353),(85,1117010915356762249),(86,12416639028),(87,314468809722822688578870878232),(89,3579082728196762968084),(90,117661570228358),(92,846774597487591476),(94,436895895045480453),(95,846777896022474804),(99,86321663090740),(101,103915527053364),(102,86321663205428),(104,139100905914420),(105,84122639835188),(106,614085967522769793689597395076),(107,767587811056422976629175148596),(108,7969700589106730508421),(109,12282388532),(111,118208037281844),(113,12550823988),(114,16711876791),(115,20771337599839837449923792546117500932),(116,15369281588),(117,32039854985043497655418929),(119,1017933926738911284),(121,391859900516638745),(126,139100905775156),(129,67103500263154165560295572),(130,140754199961652),(133,9445872477611964604468),(134,12819292332),(136,1022420481855488052),(137,1022418281489924148),(138,77380587498732847335899188),(140,1139542110049198132),(141,8449437545957482864692),(144,4612163453319907827737),(146,1031425482019733556),(150,1031424930250530868),(151,1148513574035103796),(152,1148557008570163252),(153,5608481308422950846488),(154,77682782078177600469393586),(155,101166211170440),(156,8191178622027387027601),(160,17114325164),(161,12819341489),(162,945856537599049875),(163,125906699345972),(164,1031444175261311109),(165,1040435979809603719),(168,633902378470167534938625310772),(169,67102393526067036201074820),(171,1139537709519003701),(172,623988277066311086771828523061),(173,8449626697142906290228),(179,14131093216321379672084),(188,6973698022810907361444),(191,76171071383292465822990389),(192,16711622809),(197,544756791260619565993779429509),(200,549486988999696413),(201,84),(204,4685864854623078293529),(207,8818579608409508077746),(208,123709890871453),(209,636378256888360177224578637959),(212,9445881510652964102334),(214,8449491592452016078900),(216,1148536666665304217),(218,8322211925),(219,8458388794209661034691088723222613),(220,4612122919274396909628),(222,16711860310),(223,1753174),(224,68010047175511386971242548),(225,8449455563654997123124),(237,136349912072225),(238,1148541614736203933),(242,980563363679048014214071861308),(251,210015244501039),(252,77078319285472674971369662),(255,1585335794821480533),(256,3252323),(259,309511307094115906558196105236),(260,4685909891718528278550),(261,47834460495901),(262,15385652018895737552981),(263,45036065863373136742350880),(265,101166882259080),(269,15369347237),(270,15385147560759206051860),(272,15369281669),(274,138553968042077),(275,1387177408398270484),(276,9408879933364970504326),(277,6936777502618954014772),(278,29319845686869884097708052),(279,63173937978606307440132229),(280,4686035992510107721748),(282,16711385116),(283,9408875425915441774749),(284,12282355879),(285,11745419399),(286,15503581351),(287,12282290311),(288,15503646887),(290,14094753694022233456687),(292,11879686289),(293,16711622839),(295,8486331036304395010182),(296,12416639129),(297,101166882275492),(298,828752500516855847),(300,125909249589300),(301,16711876761),(302,16711868569),(308,107),(310,1000287590490664065756687499284),(311,12581242458804897357860),(312,936844940499099788),(314,124830114099735461374967895),(317,16711942240),(318,1835104),(319,1148554806459515033),(322,846777895284154420),(324,46525130010744942251767831228198420505),(327,138555176222816),(328,37782068178782248864489492),(332,130304477339784),(333,1387177408666705940),(334,1540278906820091926),(338,127008962560183),(341,792721505079361671),(343,18135842811234582790307848),(345,77380661335271281956339902),(346,139103590695085),(352,10268852361),(354,77682819030195499271618612),(360,1135034115059810356),(361,936843840786145416),(368,4612235508163019161636),(371,210015244607574),(372,67102393472022191136751753),(393,633900261816965561004399460497),(433,7010614031154278482062),(436,549711270947254737214635131022),(450,15436669071),(492,14648255077280829849604),(504,13691822212),(516,436899745551056921),(524,9798992004),(526,1144052860529148088),(527,16980574422),(531,36875853429412795251048468),(537,15827698275141298602004),(556,1842030525603495980),(559,1153061706366836926),(574,1585320400853245984),(578,16913186940),(678,311992929976338370547801489474),(721,136354543165644),(755,138554371571884),(764,131407076245678),(830,1153061709118447799),(846,1441220604396478512),(852,1823994134176776196),(856,15385147558008749203476),(858,1531332180906229780),(859,4611965271844411719712),(860,3547445),(873,3449113),(875,3514649),(892,119688268305299409180672066),(893,1783483730447679532),(896,1787965337627672585),(907,3547447),(909,9445881505701604622486),(916,3547457),(918,15053034108739421585474),(924,14942340130748496445506),(933,4612100396326377136148),(934,1153060607593439420),(937,14093884498192760496183),(940,14906410421715883786269),(944,14647106643980540108804),(953,4611965271844411670550),(954,16912449632),(959,37782510945671615986565152),(960,3481969),(970,51177427936563469212387987540404125700),(971,136354073264332),(988,4686035996358532849689),(1026,68725651120160),(1040,927853683961716870),(1068,1441220604396478496),(1116,16980426966),(1119,136349240836228),(1161,1531332181376016466),(1167,9408825870374407446678),(1171,1148541614467260563),(1178,3383639),(1179,3383607),(1182,3416445),(1193,77078245408419437031456921),(1196,3383679),(1213,1720444883154100286),(1214,140204713124056),(1217,1148519072331514006),(1219,3416405),(1220,29319919527918515348176916),(1221,28412966877232324765974536),(1222,3514721),(1229,12416393268),(1233,1148544913740849359),(1248,3416373),(1252,9335169523762027266236),(1259,3137857),(1262,3514709),(1264,140204713124024),(1266,125909249327253),(1268,1396163717401862163),(1269,950360688727212182),(1294,1396185707164614694),(1299,1116979029519540358),(1305,14647097636781151133702),(1328,999920074092650643),(1329,38388006895683748747452445),(1331,37783433305410893599178784),(1338,15436791891),(1341,139102919516317),(1342,1139536614974398628),(1347,1396149973036736550),(1361,3514711),(1363,26297162157928486757777430),(1369,138554371571901),(1380,193520556802073),(1381,1613965),(1382,1720444885033402430),(1384,139104932864216),(1395,28412966863738020437475350),(1396,12987079838376621940768),(1399,1711436586065240109),(1404,193520556818449),(1406,3121493),(1412,9408839379524223475862),(1420,9150557956291044147350),(1422,563000536660877337),(1423,15385147560759206117436),(1426,563003285439946777),(1429,1148538865957093533),(1438,32987026718737),(1496,9445881505701805949078),(1498,1540298698834763798),(1507,129757876101284),(1512,762591013689665897835383635974),(1518,15385147558008279416877),(1523,8301967182757513920662),(1529,140204444491960),(1530,1153061708313141438),(1563,1396214294936739878),(1566,193520556818524),(1591,32039855025580842439712786),(1595,1819512527802261548),(1606,6491133664182298020064097695055878),(1610,1540278906819895303),(1619,88520953921552),(1635,32039855016569794759639046),(1645,1144041314113142950),(1646,1116978479696093205),(1654,136349710737540),(1656,1117016417277452433),(1662,11474266673745844420628),(1666,4685909891720541560857),(1679,34086538362897),(1680,9408965499558397722799),(1695,1072076023584829469702064586758),(1696,37782141979262195624779796),(1711,2535563671855448907461402672087084),(1712,140204377104438),(1749,9445872513899338244253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2637238 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x228c125802b111d 0x21c447401f91a2 0x14116811d0056 0x7c23f88d11146) (w 0xc00380b303ce 0xb200ec01d03ce 0x76001801d01f2 0x1fba00fc00f05c1)) (q (w 0x760018005003a 0xc00e84d904f5 0x242c00688ce803b 0xc00380050966) (w 0x3600180050fde 0x3400e897d0005 0x1024007877e801b 0xac1c0880501ea))) (q (q (w 0x241444b890903ce 0x14314824b0016 0x34001801d000e 0xae00288f8801b) (w 0xc002800d0fdd 0x1456888ec801b 0x76001801d001a 0xa3c0028b1d119d)) (q (w 0x7400280070fde 0xa003c003001a 0x19a001c00704ba 0x1e09e855b03ea) (w 0x364678b251211 0x239448c8157120d 0x642d1401d8006 0x23cc40b87d10626)))) (q (q (q (w 0x2c940c884e5167a 0x18bc27f88d501f2 0x246c1c086470d2a 0x743fa800311ca) (w 0x663fa801d005e 0x7604c85e10895 0x55c48c8b2511a9 0x241c3fa800311ca)) (q (w 0xb3c05087d0805f 0x2d4152403f8592 0x3e4103889c808f 0x19e00188e5036a) (w 0x19c1df814b008d 0x742023c00311fe 0x1a608e81271ac2 0x19c02383bf046d))) (q (q (w 0x2cac0c4861d00d2 0x165c3e88cf1090e 0xe0407c84e5167a 0x7c400c856109fe) (w 0x1fd458e851d102e 0xc47288d5036a 0x116200cc02f11e6 0xa6c396828d048a)) (q (w 0x1ac401b89590e4e 0x1b4436786d71382 0xbe1c0815f055e 0x193201bc61712a5) (w 0x1dac49e8935176a 0xa2023cc3d0eda 0x19e66381e515fa 0x1db43d1803903c9))))) (q (q (q (q (w 0x143c0148b1f13ba 0x74406c809e8053 0x107c48c406983aa 0x4ac01840718006) (w 0x1ae4104822705ee 0x1d4c53187b10066 0xb6c1d580710702 0x246c2a1801902aa)) (q (w 0x9d2018c00311ca 0x15ec3b5803384a2 0x1c623f854303c2 0x1f4465384e10045) (w 0x150c019876b15f2 0x205c47289070ae6 0x246c00c890700e2 0xc4728031113a))) (q (q (w 0xc610588d48047 0x241a019c00311ca 0x9444c180718482 0xc20f40738276) (w 0x18b41128a6680f7 0x11fc011890703f2 0x24641c085730a76 0x4a44e08bd0810f)) (q (w 0x1dcc141872100aa 0xe8c0a088590d6e 0x1ec48c8381010e 0x227416d8023117a) (w 0x28ca02ac00311ca 0x6dc0148755192a 0x33b4110807907ce 0x124c028806911fe)))) (q (q (q (w 0x243445e88d509c2 0x107c48c838103da 0x15cc019881711ca 0x1aa014c0030032) (w 0x92415580bb0396 0x107c0148141011e 0x7a42ba87d100fe 0x8c2b9853b00aa)) (q (w 0x205c001889d03da 0x2f42014c0190066 0x2f7407686b90256 0x1443bb876d008e) (w 0xe0446a81ff0a1e 0xb6c014841f1232 0xc47288bd113a 0x8e011801900e6))) (q (q (w 0xc4728031102d 0x1bec3b0829c8053 0x124c1d483a51abe 0x95434e4031836a) (w 0x12b41f58031150e 0x24dc49a89dd0e42 0x1c2c4e082830436 0x89c028871b0e06)) (q (w 0x124c070816502de 0x32545e84031836a 0x24dc49a89c113d2 0xb6c34e871f0e42) (w 0xacc2fc40558702 0x1541d18bf508be 0x40c1418189007e 0x29842498bb10e36)))))) (q (q (q (q (q (w 0x2bc48d85610b36 0x6d448688bd02aa 0x235444e800311ca 0x8c479802903f6) (w 0x3b464640698032 0x2a8c38f82f9192a 0x1c4438a89371382 0xe0424982db062e)) (q (w 0x10f4117406b836a 0x1ac1d1845f0316 0x1a408e8ced0442 0xb040fd859b0062) (w 0x2bc48d856114c2 0x8c47988bd02aa 0x227400188e5121a 0x23fc00c802911aa))) (q (q (w 0x34fc3d281e48063 0xb6c035812b0ec2 0x241a034c1b50702 0x40403483a30352) (w 0x6843a5844d01da 0x246c014803109fe 0x22f400c8155015e 0xe04486802311e6)) (q (w 0x227400188e5036a 0xb3c34e403191aa 0x68c4e087d10e42 0x384513816f044e) (w 0x8c47985910032 0x25c008882080e7 0x13c565815317ce 0x15414180410282)))) (q (q (q (w 0x5fc0818189007e 0x1ac08e8b0900e6 0x1644249841f03f6 0x1584018858b14c2) (w 0x640aa80af1236 0x243401188f3117a 0x227400188e5036a 0x7201fc02911aa)) (q (w 0x1c2c3cb89dd0d6a 0x89c0a9891f0152 0x43c513816500ae 0x124c00c81fb01c2) (w 0x158400188e5036a 0x244a020c02311e6 0x3c0258d5f04de 0x9411080950506))) (q (q (w 0x2a45f38419009e 0xea41d18381089a 0x740a9400f874a 0x28cc148401d812e) (w 0x22fc141804d0df6 0xf9c565814902b2 0x7540078797003a 0xb042498b09123e)) (q (w 0xe941d4856114c2 0xfc1d1804102fe 0x554057891b0b22 0x23940da890d117a) (w 0x640fd889d11aa 0x8c47980310b16 0x3e001841f0052 0x1be449a854d07b1))))) (q (q (q (q (w 0x14438185190a0e 0x241a00ec1b5044e 0x24d414e404b978e 0x124c113801d0e06) (w 0x8845e3401d836a 0x3c02acced120e 0xfc1d1804102fe 0x162c2c8841f03f6)) (q (w 0x554057891b0062 0x243401188f3117a 0x235444e800311ca 0x31da007c0190052) (w 0xb3c304869d0bb6 0x9b425b81eb08ae 0x1aa46638c6f0dce 0xfac00e81290ec2))) (q (q (w 0x1e044ee8721095a 0x1c2c4e08507126a 0x14402687030e12 0x8c0708a27044e) (w 0xe04249819505b6 0x640aa80af036a 0x22f4486800311ca 0x5fc02a8174803b)) (q (w 0x165c1608471003a 0x107c01481fb14c2 0x554057891b0ac2 0x8c47988bd0032) (w 0x23fc00788e5121a 0x7644e800311aa 0x7a018c2e902e9 0x179c34582830c5a)))) (q (q (q (w 0x884483804b0be2 0x1a41d1803119da 0x113407080ed0202 0x13fc0d0852d0e96) (w 0x158447f800f003a 0x6d41c080af1236 0x243445e88d5083e 0x227416d815511ca)) (q (w 0x23cc01481fb0006 0x4da007c0190046 0xcd408688ff0436 0x9440b98a27047e) (w 0x4ec01188f303f6 0x27aa00ec00f0032 0xb040b6814500e2 0x94409d8035003a))) (q (q (w 0x8c47981fb001e 0x3e01988170032 0x661e589d71599 0x3a00ec0051171) (w 0xc0df401f846a 0x3c105802c8047 0x11448540298046 0xa400f4031919e)) (q (w 0x6d400e88d6803f 0x76001800f037a 0x23b2014c03704fd 0x3c0028647001a) (w 0x19a420e400d803a 0x28cc29e80668067 0x1db464a8c3d0072 0x14401d80ed0eaa))))))) (q (q (q (q (q (q (w 0x7b401440358702 0x12da014c0050a76 0x32458f893518de 0x6e44c4876d0ed6) (w 0x225c01481ff008e 0x23e4019890b006a 0x29d43f7818108fe 0x14482805d119e)) (q (w 0xe04323801f001e 0x6fc13e8049003a 0x67a001c003001a 0x166c344861708be) (w 0x1a442b0867d077e 0xb4007400d800a 0x3e46a088968053 0xa0c0488018805b))) (q (q (w 0xbc08e8139002e 0xb7416f80eb0e02 0x1be439c8201084e 0x3e424983810a92) (w 0x18bc58e85070a32 0x2bbc0fb8794802f 0x1ebc385806d00de 0xe04219898b0f46)) (q (w 0x16ca00cc62f01f2 0xe8c151866f02ce 0x1d40c281d10366 0x4e410d808f05a6) (w 0x18bc00b8019023a 0x189448585830b22 0xb412580e5001a 0x2cf447c87cd03e2)))) (q (q (q (w 0xe0400288b3120a 0xa458e84ff01f2 0x74001801f001e 0x137c12d400d8046) (w 0x3400287ef002f 0x232001c00f0006 0x363d885190a0e 0x3e027800301dd)) (q (w 0x6600180090c51 0x7600180090c49 0x16a00fc1110b59 0x2b412981370286) (w 0x93a011c003047e 0x1fd2014c41900fa 0x13a016c0031336 0x42c11d80d10106))) (q (q (w 0xc03b8213026e 0x4dc11e80d0805f 0x1064014807d050a 0xbe0018065005e) (w 0xce00182d1120d 0x2f1c4f282c5005d 0x3a401989070b4a 0xb63fa8003005a)) (q (w 0x84c14a8299003d 0x35200fc00301d2 0x177406380210ad6 0x3f44e4874d022a) (w 0xbe00180df14f6 0x2462019cae90511 0x55427f850f005e 0x23942b986690d32))))) (q (q (q (q (w 0x352017c8d51a0a 0x37c30d86190456 0x348401040358006 0x18e453d8141025e) (w 0x29f415a80378006 0x239407e856d006a 0x3a446a81b51232 0x8342d640358006)) (q (w 0x15b401b40398b5e 0x272448d85df0bba 0x23942b984ff005e 0x246407e88d5036a) (w 0x164049402f8006 0x261c0f388d508fe 0x2c6201bcac90eda 0x1a641d58dab01ae))) (q (q (w 0x23540da88e51236 0xd4001891901fa 0x38405c86170c3a 0x2b243bb8717006e) (w 0x139c44e80fd005e 0x24642b9802d02aa 0x1d62017c00301d2 0x47c3bb86a90e52)) (q (w 0x24c1168ac900da 0x205c66e8511017a 0x55400581e7005e 0x227448688d5005a) (w 0x243444e812108fe 0x30da016c02d11aa 0xc01c80b90e22 0x70c05f402f93ca)))) (q (q (q (w 0x263423e8032806b 0x79c39187270da6 0xd600180348067 0x44c1f38511041d) (w 0x3f42d685b30fae 0x7423f80350cba 0x4074800904ba 0x64c00181b5037e)) (q (w 0x3840894001805a 0x15f43b68039043a 0x2401a837308fe 0xc287802d01d2) (w 0xd2000c1930002 0xd600180e90012 0x17c0318363009d 0x7c09b8143056e))) (q (q (w 0x19401480770426 0x76400280e9006a 0x4001802d1336 0x601680050fde) (w 0xb400fc005112d 0xde0da81bc8053 0x2564173897b0065 0x79c1d583cd0e3e)) (q (w 0xd44f0890b06e6 0x48448481b50012 0xc00288cf04d2 0xa4000802d0016) (w 0xa600180b88003 0x36a016c00301a5 0xc07140338006 0xfe00180ca8077)))))) (q (q (q (q (q (w 0x342020c0030209 0xc08c40458006 0x126001811a808f 0x4ca025c0030259) (w 0xc0a8404d8006 0x156001813080a3 0x5202bc00302b5 0xc06640158006)) (q (w 0x10e001804280b3 0x96202dc0030359 0xc004405d8006 0x17e00180e88013) (w 0x2b2031c0031335 0xc03240678006 0x1a6001814680cb 0x702035c0030249))) (q (q (w 0xc168406d8006 0xe001808080df 0x14a037c06300dd 0x62029c81703b6) (w 0x413e407189b2 0x1d6271801880e7 0x1cc03bc071120d 0x13c01d802880f3)) (q (w 0x8f400780208053 0x3e2de85bf07f6 0xa6023823d0051 0xa466d82bb0025) (w 0x1c448c82b5001e 0x11041f8803d13ca 0x1cc334805f0b5a 0x3e03c85a500ba)))) (q (q (q (w 0x287401787170019 0x8cc46a890d0756 0x9cc02b8cdb05b2 0x3c32385e71566) (w 0x27942d6805d0882 0x17c03880790b4a 0x1cc33480010016 0xdc20f400d8966)) (q (w 0x1bc483400f890a 0x3420f87f50027 0x1f4424381a08053 0x7c429d859d0b32) (w 0x14c3dc86951a3e 0x55427286690756 0x235420f8485024e 0x34039802911ca))) (q (q (w 0x2b2c0d5805a8053 0x20443e6803f04e2 0x49c02f83ab1a3e 0x1fbc0de81930332) (w 0x6400b85930b22 0x2401a8373003a 0x340398029000a 0x1b40558176801b)) (q (w 0x18c26d804303f6 0x1440168084802f 0x136c2ac868f0036 0x7d41c283688033) (w 0x1840d88007027a 0x1bc49384db0ab2 0x1fd403180170032 0x239400088f300be))))) (q (q (q (q (w 0x82003c00d1236 0x16bc4d1844103ba 0x17c48385a50b5a 0x34479891b11ca) (w 0x147401340178002 0x400580550eea 0x337440b891b121a 0x5c0aa800d11aa)) (q (w 0x1e00088f3000e 0x2354003809b0025 0xfdc07380388027 0x2a9c3888cfd08a2) (w 0xb64119831915ce 0x4401280030452 0x16bc22083f10bce 0x241c2d285ad13ca))) (q (q (w 0x17c00580f3102e 0x243404d81b50926 0x1fd409384b31236 0x1c00688d50026) (w 0x6000827b0007 0x240008bf31215 0x60068003000a 0x6000801f1139)) (q (w 0x17c02580650831 0x1062001c00100ce 0x1ac019804900b2 0x4d2002c00100ce) (w 0x1040bc8239008a 0x400a8906800f 0x17c01980070013 0x1dc000806700d2)))) (q (q (q (w 0x3c003c001002a 0x1c03a400b8326 0x1a402f80230006 0x1fe2006c0010012) (w 0x3840df804d0462 0x2c0c9800700d6 0x17c03480230006 0x19c004800d17e6)) (q (w 0xc440840038002 0x345f98003037e 0x1c0048023000a 0x19c034805f002a) (w 0xe47f80018002 0x180010055 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h28 h32 h36 h44 h52 h56 h58 h59 h64 h79 h100 h106 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u36 Z2653 36) 52) 56)
  have u50 := (R u56 (R u52 (R u36 Z2659 36) 52) 56)
  have u60 := (R u56 (R u52 (R u36 Z2664 36) 52) 56)
  have u20 := (R u56 (R u52 (R u36 Z2666 36) 52) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2637238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3944,(R u1 Z3 1),(R u1 Z3 1)⟩,Z830,(R Z1813 u100 100),(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨(R Z189 u100 100),Z4044,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2029 36),Z3252⟩,⟨⟨Z479,(R Z4146 u50 50),Z479,Z479⟩,Z1316,Z2330,Z3525⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1513 32),Z2466,Z3829⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3983,(R u65 Z32 65),(R u65 Z32 65)⟩,Z925,(R u101 Z1895 101),Z3097⟩,⟨⟨Z333,Z4064,Z333,Z333⟩,(R u85 Z1110 85),(R u121 Z2109 121),Z3319⟩,⟨Z516,Z1370,Z2353,Z3615⟩,⟨Z700,(R Z1550 u96 96),Z2488,Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4004 u51 51),(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R u101 Z1937 101),(R u121 Z3144 121)⟩,⟨⟨Z403,Z4099,Z403,Z403⟩,(R u85 Z1168 85),Z2197,Z3412⟩,⟨Z547,Z1429,Z2387,Z3670⟩,⟨(R u79 Z756 79),(R u79 Z1599 79),(R (R Z2644 u116 116) u123 123),Z3904⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4025 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1037 u116 116),(R u101 Z1987 101),(R Z3206 u122 122)⟩,⟨⟨Z459,Z4127,Z459,Z459⟩,(R u57 Z1248 57),(R (R Z2270 u100 100) u106 106),Z3454⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1478 85),(R u79 Z2418 79),Z3739⟩,⟨(R u32 Z793 32),(R u101 (R u65 Z1698 65) 101),Z2798,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3950 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R u1 Z849 1) 21),(R u52 (R u36 Z1828 36) 52),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z284,Z4049,Z284,Z284⟩,(R u21 Z1080 21),Z2052,(R Z3262 u123 123)⟩,⟨⟨Z486,(R Z4152 u51 51),Z486,Z486⟩,(R Z1337 u122 122),Z2336,Z3568⟩,⟨(R u79 Z648 79),Z1518,Z2472,Z3833⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3989,(R u1 Z37 1),(R u1 Z37 1)⟩,Z929,Z1905,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u79 Z344 79),Z4084,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1129,(R (R Z2138 u44 44) u58 58),Z3325⟩,⟨Z528,Z1378,Z2365,Z3619⟩,⟨Z707,(R u32 Z1558 32),Z2586,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4011 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,(R u101 Z1941 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4114 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,Z2205,Z3425⟩,⟨Z554,Z1436,Z2399,Z3708⟩,⟨(R u79 Z764 79),(R u32 Z1620 32),(R u37 (R u21 Z2716 21) 37),Z3909⟩⟩,⟨⟨⟨Z139,(R Z4029 u20 20),Z139,Z139⟩,(R Z1041 u116 116),(R u101 Z1997 101),Z3211⟩,⟨⟨Z465,Z4132,Z465,Z465⟩,(R u121 Z1271 121),(R u37 Z2278 37),Z3488⟩,⟨Z601,(R u85 Z1487 85),Z2425,Z3756⟩,⟨(R u32 Z797 32),(R u36 Z1723 36),Z2806,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3954 u51 51),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z875 65) 85),(R u37 Z1878 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z288,Z4055,Z288,Z288⟩,(R u21 Z1086 21),Z2064,Z3296⟩,⟨⟨Z497,Z4158,Z497,Z497⟩,Z1341,Z2342,Z3574⟩,⟨(R u79 Z657 79),Z1533,Z2478,Z3841⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3996 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z934,(R u37 Z1913 37),(R u57 Z3111 57)⟩,⟨⟨Z378,(R Z4088 u50 50),Z378,Z378⟩,(R u21 Z1140 21),(R (R Z2143 u44 44) u58 58),Z3331⟩,⟨(R Z538 u15 15),(R Z1390 u123 123),Z2375,Z3654⟩,⟨Z720,Z1571,(R Z2592 u122 122),Z3886⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4015,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1017,(R u37 Z1969 37),Z3186⟩,⟨⟨(R u65 Z440 65),(R Z4118 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1214,(R Z2219 u123 123),Z3433⟩,⟨Z558,(R Z1443 u96 96),Z2409,Z3715⟩,⟨(R u79 Z773 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u101 (R u85 Z2742 85) 101),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4034,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 (R Z1059 u5 5) 21),Z2011,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z471,Z4136,Z471,Z471⟩,Z1282,(R u101 Z2311 101),Z3501⟩,⟨Z610,Z1496,Z2429,Z3761⟩,⟨(R u79 Z807 79),(R (R Z1760 u100 100) u106 106),Z2849,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,Z921,(R u101 Z1890 101),(R u121 Z2942 121)⟩,⟨⟨Z293,Z4059,Z293,Z293⟩,(R u85 Z1106 85),(R u57 Z2076 57),(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R Z509 u106 106),(R Z4165 u60 60),(R Z509 u106 106),(R Z509 u106 106)⟩,(R (R Z1365 u28 28) u59 59),Z2346,Z3602⟩,⟨Z684,Z1545,Z2484,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4000,(R u65 Z63 65),(R u65 Z63 65)⟩,Z967,(R u101 Z1933 101),(R u121 Z3132 121)⟩,⟨⟨Z391,Z4092,Z391,Z391⟩,(R u85 Z1157 85),(R (R Z2193 u44 44) u59 59),Z3339⟩,⟨(R u79 Z543 79),Z1422,(R Z2381 u106 106),Z3663⟩,⟨(R u79 Z751 79),(R u79 Z1595 79),Z2636,Z3899⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4020 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1026,(R u37 Z1974 37),Z3193⟩,⟨⟨(R u65 Z447 65),(R Z4123 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,Z2255,Z3439⟩,⟨Z570,(R u21 Z1452 21),Z2414,Z3721⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R u56 Z2767 56),Z3920⟩⟩,⟨⟨⟨Z178,Z4040,Z178,Z178⟩,(R u85 Z1065 85),(R u36 Z2022 36),Z3245⟩,⟨⟨Z475,(R (R Z4141 u50 50) u51 51),Z475,Z475⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2320 101),Z3519⟩,⟨Z615,(R u32 Z1504 32),(R (R Z2458 u44 44) u64 64),Z3769⟩,⟨Z814,(R Z1791 u51 51),(R Z2855 u120 120),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3945,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),(R u56 Z2869 56)⟩,⟨⟨(R Z191 u100 100),Z4045,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1076,(R u56 (R u36 Z2030 36) 56),(R Z3258 u123 123)⟩,⟨⟨Z480,(R Z4147 u50 50),Z480,Z480⟩,Z1325,Z2332,Z3563⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1514 32),Z2467,Z3830⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3984,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z926,(R u101 Z1896 101),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u79 Z334 79),(R Z4081 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1111 85),(R Z2112 u106 106),Z3321⟩,⟨Z520,Z1372,Z2354,Z3616⟩,⟨Z702,Z1553,(R (R Z2511 u50 50) u51 51),Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4005,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,(R u101 Z1938 101),(R u121 Z3150 121)⟩,⟨⟨Z404,Z4100,Z404,Z404⟩,(R u85 Z1169 85),Z2198,Z3415⟩,⟨Z548,Z1430,Z2388,Z3675⟩,⟨(R u79 Z761 79),(R Z1601 u96 96),(R (R Z2645 u116 116) u123 123),Z3905⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4026 u20 20) u50 50),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1038 u116 116),(R u101 Z1988 101),(R Z3207 u122 122)⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,(R u57 Z1251 57),(R (R Z2271 u100 100) u106 106),Z3456⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1481 85),Z2420,Z3742⟩,⟨(R u32 Z794 32),(R u101 (R u65 Z1703 65) 101),Z2799,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3951,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 (R u65 Z862 65) 85),(R u36 Z1831 36),(R u57 Z2924 57)⟩,⟨⟨Z285,Z4051,Z285,Z285⟩,(R u21 Z1081 21),(R (R Z2058 u100 100) u120 120),(R Z3263 u123 123)⟩,⟨⟨Z488,(R Z4153 u51 51),Z488,Z488⟩,(R Z1338 u122 122),Z2339,Z3569⟩,⟨Z650,Z1519,Z2473,Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3990,(R u1 Z38 1),(R u1 Z38 1)⟩,Z930,(R u37 Z1906 37),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u79 Z346 79),Z4085,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1130 21),(R (R Z2140 u44 44) u58 58),Z3326⟩,⟨Z532,Z1381,Z2369,Z3620⟩,⟨Z714,(R u32 Z1560 32),(R (R Z2588 u116 116) u122 122),Z3882⟩⟩,⟨⟨⟨Z87,(R Z4012 u60 60),Z87,Z87⟩,Z983,Z1957,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z421 1),(R Z4115 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u56 (R u32 Z1191 32) 56),Z2211,Z3427⟩,⟨(R u79 Z555 79),Z1440,(R Z2404 u15 15),Z3710⟩,⟨(R u79 Z767 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u37 (R u21 Z2719 21) 37),(R Z3910 u50 50)⟩⟩,⟨⟨⟨Z141,(R (R Z4031 u20 20) u60 60),Z141,Z141⟩,(R u21 Z1044 21),(R u101 Z1998 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z466,(R Z4133 u50 50),Z466,Z466⟩,(R u121 Z1274 121),(R u37 Z2296 37),Z3491⟩,⟨Z604,(R u85 Z1488 85),(R u79 Z2426 79),Z3758⟩,⟨(R Z799 u15 15),(R u36 Z1727 36),(R u56 Z2814 56),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,(R u37 Z1882 37),(R u121 Z2939 121)⟩,⟨⟨Z289,Z4056,Z289,Z289⟩,(R u85 Z1103 85),(R u57 Z2067 57),Z3302⟩,⟨⟨Z499,Z4159,Z499,Z499⟩,Z1353,Z2343,Z3575⟩,⟨(R Z669 u69 69),Z1536,Z2480,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3997,(R u1 Z44 1),(R u1 Z44 1)⟩,Z936,(R u37 Z1915 37),(R u57 Z3112 57)⟩,⟨⟨Z384,(R Z4089 u51 51),Z384,Z384⟩,(R u21 Z1142 21),Z2170,Z3333⟩,⟨(R u79 Z539 79),(R Z1391 u123 123),(R Z2376 u106 106),Z3656⟩,⟨Z721,(R Z1579 u15 15),(R (R Z2593 u116 116) u122 122),Z3895⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4016,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1018,(R u37 Z1970 37),Z3187⟩,⟨⟨(R u65 Z441 65),(R Z4119 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1220,(R Z2220 u123 123),Z3434⟩,⟨Z562,(R Z1446 u96 96),Z2411,Z3716⟩,⟨(R u79 Z774 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u101 (R u85 Z2745 85) 101),Z3916⟩⟩,⟨⟨⟨Z172,Z4036,Z172,Z172⟩,(R u85 Z1060 85),(R u36 Z2016 36),Z3239⟩,⟨⟨Z472,(R Z4138 u60 60),Z472,Z472⟩,Z1288,(R u101 Z2313 101),Z3505⟩,⟨Z612,Z1500,Z2435,Z3762⟩,⟨(R u79 Z808 79),Z1765,Z2850,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3960,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R u101 Z1891 101),(R u121 Z2943 121)⟩,⟨⟨(R Z296 u69 69),Z4060,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1107 85),(R u57 Z2080 57),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R Z511 u106 106),(R Z4166 u60 60),(R Z511 u106 106),(R Z511 u106 106)⟩,(R (R Z1366 u28 28) u59 59),Z2347,Z3610⟩,⟨Z694,Z1546,Z2485,Z3873⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4001 u50 50),(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,(R u101 Z1934 101),(R u121 Z3137 121)⟩,⟨⟨Z400,Z4093,Z400,Z400⟩,(R u85 Z1159 85),(R (R Z2194 u44 44) u59 59),Z3341⟩,⟨(R u79 Z544 79),Z1423,Z2382,Z3665⟩,⟨(R u79 Z753 79),(R u79 Z1596 79),Z2639,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4021 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,Z1983,Z3198⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1239 57),Z2256,Z3445⟩,⟨Z576,(R u21 Z1461 21),(R u79 Z2415 79),Z3722⟩,⟨(R u32 Z789 32),(R u37 (R u1 Z1677 1) 37),(R u56 Z2768 56),Z3921⟩⟩,⟨⟨⟨Z179,Z4041,Z179,Z179⟩,(R u85 Z1066 85),(R u36 Z2024 36),Z3246⟩,⟨⟨Z476,(R Z4142 u50 50),Z476,Z476⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2322 101),Z3521⟩,⟨Z616,Z1507,(R (R Z2460 u44 44) u64 64),Z3773⟩,⟨Z816,Z1808,(R Z2856 u120 120),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R u1 Z842 1) 21),(R u52 (R u36 Z1821 36) 52),(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R Z268 u5 5),(R Z4047 u60 60),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u21 Z1077 21),(R u56 Z2031 56),(R Z3259 u123 123)⟩,⟨⟨Z481,(R Z4148 u51 51),Z481,Z481⟩,Z1328,Z2333,Z3564⟩,⟨(R u79 Z645 79),(R u32 Z1515 32),Z2468,Z3831⟩⟩,⟨⟨⟨Z35,Z3985,Z35,Z35⟩,Z927,(R u101 Z1898 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u79 Z335 79),(R Z4082 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1112 85),Z2124,Z3322⟩,⟨Z521,Z1373,Z2358,Z3617⟩,⟨Z703,(R u32 Z1554 32),(R u121 Z2516 121),Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4006,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,(R u101 Z1939 101),Z3155⟩,⟨⟨Z405,Z4101,Z405,Z405⟩,(R u85 Z1170 85),Z2200,Z3417⟩,⟨(R u79 Z550 79),Z1434,Z2390,Z3680⟩,⟨(R u79 Z762 79),(R u32 Z1609 32),(R Z2646 u123 123),(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4027 u20 20) u51 51),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1039 u116 116),(R u101 Z1995 101),(R Z3209 u122 122)⟩,⟨⟨Z462,(R Z4130 u60 60),Z462,Z462⟩,(R u121 Z1265 121),(R (R Z2273 u100 100) u106 106),Z3458⟩,⟨Z595,(R u85 Z1482 85),(R u79 Z2421 79),Z3746⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),(R Z2802 u120 120),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3952,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 (R u65 Z868 65) 85),(R u52 (R u36 Z1834 36) 52),(R u57 Z2925 57)⟩,⟨⟨Z286,Z4052,Z286,Z286⟩,(R u21 Z1083 21),(R (R Z2060 u100 100) u120 120),Z3291⟩,⟨⟨Z491,(R Z4156 u60 60),Z491,Z491⟩,(R Z1339 u122 122),Z2340,Z3570⟩,⟨Z651,Z1525,Z2474,Z3837⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,Z931,(R u37 Z1910 37),Z3105⟩,⟨⟨(R Z349 u69 69),Z4086,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1131 21),(R (R Z2141 u44 44) u58 58),Z3327⟩,⟨(R Z533 u15 15),Z1384,Z2370,Z3645⟩,⟨Z718,(R u32 Z1562 32),(R (R Z2589 u116 116) u122 122),Z3883⟩⟩,⟨⟨⟨Z88,Z4013,Z88,Z88⟩,Z985,Z1958,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z4116 u50 50) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u56 (R u32 Z1197 32) 56),Z2214,Z3430⟩,⟨(R u79 Z556 79),(R Z1441 u96 96),(R Z2406 u15 15),Z3712⟩,⟨(R u79 Z771 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u37 (R u21 Z2720 21) 37),(R Z3911 u51 51)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4032 u20 20),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1050 21),(R u101 Z1999 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z469,(R Z4134 u51 51),Z469,Z469⟩,(R u121 Z1277 121),Z2299,Z3495⟩,⟨Z606,(R u85 Z1490 85),(R u79 Z2427 79),Z3759⟩,⟨(R u79 Z804 79),Z1757,(R u56 Z2815 56),(R Z3932 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3956,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z906 u20 20) u50 50),(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121)⟩,⟨⟨Z290,(R Z4057 u50 50),Z290,Z290⟩,(R u85 Z1104 85),(R u57 Z2070 57),(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z502,Z4160,Z502,Z502⟩,(R (R Z1363 u28 28) u59 59),Z2344,Z3578⟩,⟨Z671,Z1543,Z2482,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,(R u1 Z45 1),(R u1 Z45 1)⟩,Z953,Z1931,(R u57 Z3117 57)⟩,⟨⟨Z387,(R Z4090 u51 51),Z387,Z387⟩,(R u21 Z1144 21),Z2188,Z3335⟩,⟨Z541,(R Z1392 u123 123),(R Z2377 u106 106),Z3660⟩,⟨Z722,(R u79 Z1591 79),Z2632,Z3896⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4017 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1020,(R u37 Z1971 37),Z3188⟩,⟨⟨(R u65 Z443 65),(R (R Z4121 u60 60) u106 106),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1230 u96 96) u120 120),(R Z2221 u123 123),Z3436⟩,⟨Z565,Z1447,(R u79 Z2412 79),Z3718⟩,⟨(R u79 Z775 79),Z1659,(R u101 (R u85 Z2746 85) 101),Z3917⟩⟩,⟨⟨⟨Z173,Z4037,Z173,Z173⟩,(R u85 Z1061 85),(R u56 (R u36 Z2017 36) 56),Z3240⟩,⟨⟨Z473,Z4139,Z473,Z473⟩,Z1294,(R u101 Z2316 101),Z3506⟩,⟨Z613,(R u32 Z1501 32),Z2439,Z3763⟩,⟨(R u79 Z810 79),(R u36 Z1770 36),Z2851,(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3981 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,Z923,(R u101 Z1892 101),(R u121 Z2944 121)⟩,⟨⟨Z300,(R Z4062 u60 60),Z300,Z300⟩,(R u85 Z1108 85),(R u121 Z2102 121),Z3317⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,Z1368,Z2348,Z3613⟩,⟨Z697,(R Z1547 u96 96),Z2486,Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4002 u50 50),(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R u101 Z1935 101),(R u121 Z3138 121)⟩,⟨⟨Z401,(R Z4097 u60 60),Z401,Z401⟩,(R u85 Z1166 85),(R (R Z2195 u44 44) u59 59),Z3378⟩,⟨(R u79 Z545 79),Z1424,Z2383,Z3666⟩,⟨(R u79 Z754 79),Z1597,(R (R Z2641 u116 116) u123 123),Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4023 u20 20) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1029,(R u101 Z1985 101),Z3199⟩,⟨⟨(R u65 Z450 65),(R Z4125 u50 50),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1242 57),Z2259,Z3446⟩,⟨(R (R Z588 u28 28) u44 44),(R u21 Z1467 21),Z2416,Z3724⟩,⟨Z790,(R u37 (R u1 Z1678 1) 37),Z2796,(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z181,(R Z4042 u50 50),Z181,Z181⟩,(R u85 Z1068 85),(R u56 Z2025 56),Z3247⟩,⟨⟨Z477,(R Z4143 u50 50),Z477,Z477⟩,(R Z1313 u58 58),Z2325,Z3522⟩,⟨Z617,(R u32 Z1511 32),(R (R Z2461 u44 44) u64 64),Z3774⟩,⟨Z818,Z1810,(R u56 Z2863 56),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3948,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z847 1) 21),(R u36 Z1822 36),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨(R Z270 u5 5),Z4048,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1078 21),Z2046,(R Z3260 u123 123)⟩,⟨⟨Z484,(R (R Z4151 u51 51) u60 60),Z484,Z484⟩,(R Z1336 u122 122),Z2335,Z3566⟩,⟨(R u79 Z647 79),(R u32 Z1516 32),Z2471,Z3832⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3986,(R u1 Z36 1),(R u1 Z36 1)⟩,Z928,(R u101 (R Z1904 u69 69) 101),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u79 Z343 79),Z4083,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1128,Z2135,Z3323⟩,⟨Z522,Z1375,Z2359,Z3618⟩,⟨Z705,(R u32 Z1557 32),Z2537,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4007,(R u65 Z70 65),(R u65 Z70 65)⟩,Z981,(R u101 Z1940 101),Z3158⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,(R u85 Z1171 85),Z2201,Z3424⟩,⟨(R u79 Z551 79),Z1435,Z2394,Z3707⟩,⟨(R u79 Z763 79),(R u32 Z1614 32),(R u37 (R u21 Z2710 21) 37),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4028 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1040 u116 116),(R u101 Z1996 101),(R Z3210 u122 122)⟩,⟨⟨Z463,Z4131,Z463,Z463⟩,(R u121 Z1268 121),(R (R Z2275 u100 100) u106 106),Z3471⟩,⟨Z600,(R u85 Z1484 85),(R u79 Z2424 79),Z3752⟩,⟨(R u32 Z796 32),Z1712,(R Z2803 u120 120),(R Z3929 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3953 u50 50),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z873 65) 85),(R (R u36 Z1840 36) u44 44),(R u57 Z2928 57)⟩,⟨⟨Z287,(R Z4054 u106 106),Z287,Z287⟩,(R u21 Z1085 21),(R (R Z2062 u100 100) u120 120),Z3293⟩,⟨⟨Z496,(R Z4157 u60 60),Z496,Z496⟩,(R Z1340 u122 122),Z2341,Z3572⟩,⟨Z654,Z1532,Z2475,Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3995 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,Z932,(R u37 Z1911 37),(R u57 Z3106 57)⟩,⟨⟨Z370,(R Z4087 u50 50),Z370,Z370⟩,(R u21 Z1133 21),(R Z2142 u58 58),Z3328⟩,⟨(R Z534 u15 15),(R Z1389 u123 123),Z2371,Z3653⟩,⟨Z719,Z1566,(R (R Z2591 u116 116) u122 122),Z3885⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4014,(R u1 Z90 1),(R u1 Z90 1)⟩,Z988,(R u37 Z1960 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),(R (R Z4117 u51 51) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u56 (R u32 Z1202 32) 56),(R Z2217 u123 123),Z3432⟩,⟨(R u79 Z557 79),(R Z1442 u96 96),(R Z2408 u15 15),Z3713⟩,⟨(R u79 Z772 79),(R (R u32 Z1630 32) u64 64),(R u101 (R u85 Z2736 85) 101),Z3913⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4033 u20 20),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1052 21),(R u101 Z2000 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z470,Z4135,Z470,Z470⟩,(R u121 Z1280 121),(R u101 Z2307 101),Z3500⟩,⟨Z607,(R u85 Z1493 85),(R u79 Z2428 79),Z3760⟩,⟨(R u79 Z805 79),(R (R Z1759 u100 100) u106 106),Z2826,(R Z3933 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3958 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z920,(R u101 Z1889 101),(R u121 Z2941 121)⟩,⟨⟨Z291,(R Z4058 u51 51),Z291,Z291⟩,(R u85 Z1105 85),(R u57 Z2074 57),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R Z508 u106 106),Z4161,(R Z508 u106 106),(R Z508 u106 106)⟩,(R (R Z1364 u28 28) u59 59),Z2345,Z3579⟩,⟨Z677,Z1544,Z2483,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3999,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z959 u20 20) u51 51),(R u101 Z1932 101),(R u57 Z3118 57)⟩,⟨⟨Z389,Z4091,Z389,Z389⟩,(R u85 Z1156 85),(R (R Z2191 u44 44) u59 59),Z3337⟩,⟨Z542,(R Z1393 u123 123),(R Z2378 u106 106),Z3661⟩,⟨Z723,Z1592,Z2633,Z3898⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4018 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,(R u37 Z1972 37),Z3192⟩,⟨⟨(R u65 Z446 65),(R Z4122 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1232 u96 96) u120 120),(R Z2222 u123 123),Z3437⟩,⟨Z567,(R u21 Z1449 21),Z2413,Z3719⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1666 1) 37),Z2753,Z3918⟩⟩,⟨⟨⟨Z175,(R Z4039 u106 106),Z175,Z175⟩,(R u85 Z1062 85),(R u56 Z2019 56),Z3241⟩,⟨⟨Z474,Z4140,Z474,Z474⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2317 101),Z3517⟩,⟨Z614,(R u32 Z1503 32),(R (R Z2456 u44 44) u64 64),Z3764⟩,⟨(R u79 Z812 79),(R u36 Z1774 36),Z2852,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3982 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,(R u101 Z1894 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u79 Z331 79),Z4063,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1109 85),(R u121 Z2106 121),Z3318⟩,⟨Z515,Z1369,Z2349,Z3614⟩,⟨Z698,(R Z1548 u96 96),Z2487,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4003 u51 51),(R u65 Z66 65),(R u65 Z66 65)⟩,Z970,(R u101 Z1936 101),(R u121 Z3143 121)⟩,⟨⟨Z402,(R Z4098 u60 60),Z402,Z402⟩,(R u85 Z1167 85),(R Z2196 u59 59),Z3395⟩,⟨Z546,Z1428,Z2385,Z3668⟩,⟨(R u79 Z755 79),(R u79 Z1598 79),(R (R Z2642 u116 116) u123 123),Z3902⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4024 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1036,(R u101 Z1986 101),(R Z3205 u122 122)⟩,⟨⟨Z455,(R Z4126 u51 51),Z455,Z455⟩,(R u57 Z1245 57),Z2268,Z3447⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1475 85),(R u79 Z2417 79),Z3737⟩,⟨(R u32 Z791 32),(R u101 (R u65 Z1692 65) 101),Z2797,Z3923⟩⟩,⟨⟨⟨Z184,(R Z4043 u51 51),Z184,Z184⟩,(R u85 Z1073 85),(R u56 (R u36 Z2028 36) 56),Z3251⟩,⟨⟨Z478,(R (R Z4145 u50 50) u60 60),Z478,Z478⟩,(R (R Z1314 u28 28) u58 58),Z2329,Z3524⟩,⟨Z618,(R u32 Z1512 32),Z2462,Z3823⟩,⟨(R Z829 u96 96),Z1811,(R u56 (R u52 Z2865 52) 56),(R Z3943 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

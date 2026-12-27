import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2080894) (lf 57349) (lf 57349)) (lf 3288719399) (lf 16175079633) (lf 2007251)) (node (lf 1215997189231337478) (lf 1098981675520901284) (lf 9224371956933029675162) (lf 9445881521099733975230)) (node (lf 2214797321) (lf 140200686117039) (lf 9445746396616225063072) (lf 3178789)) (node (lf 30239724199943) (lf 972891882010476680) (lf 139104396091597) (lf 3277149))) (node (node (node (lf 9463472261) (lf 139650191573046) (lf 9463472261) (lf 9463472261)) (lf 1450033) (lf 14430134419) (lf 16443547861)) (node (lf 7674638256168252850316) (lf 9076653869361651925158) (lf 139103322218709) (lf 1157564759124213952)) (node (lf 14966595735) (lf 106115691389105) (lf 9003074085041039229124) (lf 3309867)) (node (lf 1035923583082487942) (lf 7315529805) (lf 69826438291503) (lf 3260781))) (node (node (node (lf 11208302727) (lf 123159664394326) (lf 11208302727) (lf 11208302727)) (lf 91882494582086001678942224) (lf 51682885648406) (lf 17114833147)) (node (lf 151738241925124) (lf 1531963) (lf 12913288357382577635406) (lf 3293449)) (node (lf 10805780625) (lf 14295867589) (lf 131407143297191) (lf 3277117)) (node (lf 8560118009301034123428) (lf 6375989319) (lf 1144046262788341966) (lf 100065222246416))) (node (node (node (lf 9731907719) (lf 138553901154406) (lf 9731907719) (lf 9731907719)) (lf 132504104607889) (lf 123709622493337) (lf 139104127525053)) (node (lf 12282175639) (lf 1423205656265465900) (lf 1843297) (lf 3211543)) (node (lf 125905692598437) (lf 15503843527) (lf 16175145129) (lf 3162443)) (node (lf 7315267629) (lf 62128917192783) (lf 9445818464107210014928) (lf 123155503644696)))) (node (node (node (node (lf 1106053) (lf 123156577386536) (lf 1106053) (lf 1106053)) (lf 495422350444249102) (lf 8855446076609906966672) (lf 2023635)) (node (lf 13892722831) (lf 134153036562596) (lf 68725718605909) (lf 141304359002353)) (node (lf 972865490711134344) (lf 17114325179) (lf 15504023779) (lf 3309861)) (node (lf 10847144907794660253702) (lf 1044953874766004360) (lf 139104127590573) (lf 3277151))) (node (node (node (lf 13221798021) (lf 125357211287616) (lf 13221798021) (lf 13221798021)) (lf 62126769446959) (lf 6241820741) (lf 17114783959)) (node (lf 188435) (lf 9076653868811560468630) (lf 1135030266232520908) (lf 3187075)) (node (lf 999903581619568782) (lf 7121298999747529801888) (lf 9003074083391570215076) (lf 3244337)) (node (lf 22542605918217) (lf 6241755149) (lf 13503584177088541343790) (lf 3211631))) (node (node (node (lf 13355901063) (lf 138552827412566) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 8191327264458147414166) (lf 17114816699)) (node (lf 30238247673863) (lf 549472143847866394) (lf 140202833862871) (lf 3260685)) (node (lf 15100813457) (lf 14295801989) (lf 9076843046387410583718) (lf 3178821)) (node (lf 8560118009301034107016) (lf 6375989263) (lf 1974385) (lf 123154966773776))) (node (node (node (lf 84122371432581) (lf 139654889193596) (lf 84122371432581) (lf 84122371432581)) (lf 3959873587) (lf 1794139) (lf 9445872513899808129212)) (node (lf 118209782161559) (lf 12953559213) (lf 53332555735073) (lf 3326231)) (node (lf 11611185285) (lf 15503777927) (lf 62129722662989) (lf 3293515)) (node (lf 7315365933) (lf 62128917192721) (lf 9445818464106941382832) (lf 138548666662936)))) (node (node (node (node (lf 1089541) (lf 105565330604086) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 5704933395) (lf 2056371)) (node (lf 44532435656713) (lf 3691397142) (lf 68725718556749) (lf 141304358904001)) (node (lf 972878685320454280) (lf 17114325167) (lf 59930162520101) (lf 3227943)) (node (lf 127005338443943) (lf 181425459019852) (lf 1135037413527748780) (lf 3162467))) (node (node (node (lf 2617319431) (lf 139650862661696) (lf 2617319431) (lf 2617319431)) (lf 62125695672361) (lf 1098999269854716114) (lf 16577650871)) (node (lf 3422740499) (lf 106115288719529) (lf 69825498701915) (lf 3260675)) (node (lf 35736342700049) (lf 9445602264933327044768) (lf 61029808365607) (lf 3162419)) (node (lf 22542538801160) (lf 14832738501) (lf 132507192058031) (lf 3342703))) (node (node (node (lf 13745036271623) (lf 131956428636256) (lf 13745036271623) (lf 13745036271623)) (lf 106114751766697) (lf 9076798001593970114710) (lf 68727731888189)) (node (lf 47832446984199) (lf 12550824091) (lf 17114603743) (lf 3326223)) (node (lf 1008911880453030032) (lf 1026937276964839556) (lf 15638257893) (lf 3293509)) (node (lf 163831125229612) (lf 14966989007) (lf 62129722499121) (lf 138548129792016))) (node (node (lf 11342520453) (lf 1499315) (lf 6376087635) (lf 69827243663455)) (node (lf 12282159239) (lf 1135012671898730668) (lf 53332622835744) (lf 3293467)) (node (lf 1026915284316102788) (lf 127008023044231) (lf 68726792429645) (lf 3244369)) (node (lf 15906250925) (lf 16174948559) (lf 1007667) (lf 1572928)))) (node (node (node (node (lf 106501) (lf 125356540198966) (lf 106501) (lf 106501)) (lf 12819226767) (lf 14430150867) (lf 9224480056518695862450)) (node (lf 2951695242168969052172) (lf 105015777091735) (lf 123709890978005) (lf 141304224555201)) (node (lf 14698111123) (lf 4362567712) (lf 59380406698020) (lf 3162411)) (node (lf 127005875364007) (lf 14631420108) (lf 62129856897071) (lf 3342691))) (node (node (node (lf 2617434119) (lf 126458065109076) (lf 2617434119) (lf 2617434119)) (lf 62126769446953) (lf 1761367) (lf 8389615675)) (node (lf 945853788618670227) (lf 12953526425) (lf 69825364451415) (lf 3350935)) (node (lf 1297071879269580816) (lf 46734412128261) (lf 60480052543526) (lf 3309875)) (node (lf 128104447402149) (lf 1695823) (lf 140203773452495) (lf 3309947))) (node (node (node (lf 22541666230281) (lf 131956697071716) (lf 22541666230281) (lf 22541666230281)) (lf 132504104607917) (lf 15101272279) (lf 68727664771132)) (node (lf 10268893331) (lf 68723839311931) (lf 140202699579599) (lf 3277077)) (node (lf 1315075283132653572) (lf 1468220762757849094) (lf 15638257833) (lf 3227975)) (node (lf 12483674284) (lf 16040845519) (lf 62129655382064) (lf 100065759117336))) (node (node (lf 11342651529) (lf 12282388627) (lf 16846135515) (lf 8523726942)) (node (lf 1253401) (lf 106115691372719) (lf 8302034753247350751392) (lf 3244321)) (node (lf 56628003282983) (lf 15638077639) (lf 13429788191944442740780) (lf 3162451)) (node (lf 12684992653) (lf 15101206733) (lf 67076786634802) (lf 1867876))))) (node (node (node (node (node (lf 155653) (lf 100066832859176) (lf 155653) (lf 155653)) (lf 3288719375) (lf 15101206673) (lf 2007219)) (node (lf 1216014783430647814) (lf 134153036562610) (lf 1810525) (lf 9445881521099197104318)) (node (lf 17593863946248) (lf 17114341567) (lf 1859683) (lf 3195173)) (node (lf 56628540203047) (lf 1044949476048404616) (lf 139104396091565) (lf 3293533))) (node (node (node (lf 11074084997) (lf 116561118134336) (lf 11074084997) (lf 11074084997)) (lf 35737416622121) (lf 14698569875) (lf 2007269)) (node (lf 7674638256168252850312) (lf 9076653869361651925142) (lf 139103322218701) (lf 1157564758318907584)) (node (lf 855771900466610318) (lf 106115557105825) (lf 9003074085041039229092) (lf 3326251)) (node (lf 1035927981531652230) (lf 6241755205) (lf 13503584177088541540430) (lf 3309933))) (node (node (node (lf 13355786375) (lf 125358687682646) (lf 13355786375) (lf 13355786375)) (lf 91882494649641645491191824) (lf 47834259308566) (lf 16980599003)) (node (lf 1237015) (lf 4094124083) (lf 123710025195735) (lf 3326217)) (node (lf 12953329817) (lf 15369609413) (lf 9076870068535266394310) (lf 3309885)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 1080995317645164718) (lf 105562780467216))) (node (node (node (lf 92919001325703) (lf 139653412798566) (lf 92919001325703) (lf 92919001325703)) (lf 8855301943827497320616) (lf 14564368537) (lf 9445872513900345131228)) (node (lf 14429659287) (lf 12953559227) (lf 53332690051153) (lf 3227927)) (node (lf 11342749829) (lf 13893165191) (lf 1080992019110461608) (lf 3195211)) (node (lf 4094009381) (lf 53331750412305) (lf 9445818464107210014896) (lf 125354526933016)))) (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 1728595) (lf 2023603)) (node (lf 11745222791) (lf 1499191) (lf 53332555767885) (lf 141304359002337)) (node (lf 972878685320454294) (lf 12819292335) (lf 15436906723) (lf 3326245)) (node (lf 10847144912193109417990) (lf 647245) (lf 139104127393965) (lf 3293535))) (node (node (node (lf 882795696314450053) (lf 126456722931776) (lf 882795696314450053) (lf 882795696314450053)) (lf 62125695688721) (lf 50583239802948) (lf 17114783927)) (node (lf 221203) (lf 12953526455) (lf 1135028616763703500) (lf 3195139)) (node (lf 999903581619536014) (lf 9445602264933595545776) (lf 9003074085041038983332) (lf 3260721)) (node (lf 26940786663433) (lf 14027432133) (lf 13503584176538181550126) (lf 3244399))) (node (node (node (lf 13356032135) (lf 139652339056726) (lf 13356032135) (lf 13356032135)) (lf 106114751783057) (lf 9076798002144061571222) (lf 16846119099)) (node (lf 47830433718279) (lf 12819341499) (lf 15101321431) (lf 3162383)) (node (lf 15101075617) (lf 15369543813) (lf 9076870068535266164902) (lf 3195205)) (node (lf 385069) (lf 7449731087) (lf 62129856946257) (lf 125353990062096))) (node (node (lf 9731907717) (lf 3691405331) (lf 6376104027) (lf 9335178535360133824700)) (node (lf 12282159251) (lf 16980123837) (lf 53332622934096) (lf 3162395)) (node (lf 15369347237) (lf 127008023109831) (lf 62129722662957) (lf 3342667)) (node (lf 11879686309) (lf 12396644407632502292496) (lf 9445818463007429755056) (lf 139648178307096)))) (node (node (node (node (lf 73733) (lf 116560447045686) (lf 73733) (lf 73733)) (lf 12819226791) (lf 6107619411) (lf 1859795)) (node (lf 44533509398537) (lf 30239925518358) (lf 12839366271999406669900) (lf 141304358772929)) (node (lf 155035032051730) (lf 1581121) (lf 55531981545509) (lf 3260711)) (node (lf 100616656707719) (lf 1695949) (lf 1957999) (lf 3195235))) (node (node (node (lf 4764803079) (lf 117661971955796) (lf 4764803079) (lf 4764803079)) (lf 35737416605713) (lf 1098997070630109380) (lf 2056315)) (node (lf 10403111059) (lf 106115288719513) (lf 53332690001999) (lf 3293443)) (node (lf 53328528744465) (lf 9445602263833815416992) (lf 56631493189671) (lf 3195187)) (node (lf 26391030841352) (lf 15906480325) (lf 140203907735759) (lf 3252619))) (node (node (node (lf 22541666164743) (lf 138553498501216) (lf 22541666164743) (lf 22541666164743)) (lf 97318390276241) (lf 123709622509781) (lf 68726792364093)) (node (lf 10256632912558071889926) (lf 16845856923) (lf 140202699612375) (lf 3178773)) (node (lf 1351717) (lf 1630279) (lf 128108608659625) (lf 3342661)) (node (lf 1433773) (lf 16040730831) (lf 62129789829200) (lf 139647641436176))) (node (node (lf 92919001391241) (lf 1532083) (lf 8255168603) (lf 69827176546398)) (node (lf 14429642887) (lf 106115691405495) (lf 53332488618016) (lf 3326235)) (node (lf 1368103) (lf 1035945575865442438) (lf 68726792429613) (lf 3260753)) (node (lf 12684992677) (lf 14027448465) (lf 811091) (lf 1736788)))) (node (node (node (node (lf 303109) (lf 126456051843126) (lf 303109) (lf 303109)) (lf 16040583343) (lf 14698586323) (lf 16980549861)) (node (lf 114910844690577) (lf 101717107859607) (lf 139103322218715) (lf 141303419248833)) (node (lf 119859250946194) (lf 35738154827808) (lf 55531914428452) (lf 3195179)) (node (lf 127005338427527) (lf 1679437) (lf 69826572574799) (lf 3178861))) (node (node (node (lf 4764917767) (lf 131955623329876) (lf 4764917767) (lf 4764917767)) (lf 62125695639569) (lf 52232641470487) (lf 8523833435)) (node (lf 5704458259) (lf 12416524441) (lf 69825364418639) (lf 3178761)) (node (lf 1297089471455625232) (lf 55531042021381) (lf 56631426072614) (lf 3178813)) (node (lf 97318121808009) (lf 5436465223) (lf 140203773452463) (lf 83572547584016))) (node (node (node (lf 9739988966106397196292) (lf 138553766936676) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 132503030833297) (lf 123709622509721) (lf 563017030879117372)) (node (lf 100615582834835) (lf 68723839311917) (lf 14967038159) (lf 3293461)) (node (lf 1315106069726666756) (lf 1468229558850871302) (lf 16175145189) (lf 3260743)) (node (lf 1417261) (lf 16040714383) (lf 141303419363565) (lf 105563317338136))) (node (node (lf 1207006484530044932) (lf 12550824083) (lf 14832853147) (lf 140203773386943)) (node (lf 2214797335) (lf 12953575607) (lf 9445746397716005191840) (lf 3277089)) (node (lf 30239321546759) (lf 14027382921) (lf 139104396091621) (lf 3277139)) (node (lf 15906349229) (lf 16174948557) (lf 2023669) (lf 1884262))))) (node (node (node (node (node (lf 155655) (lf 105564391079976) (lf 155655) (lf 155655)) (lf 7449485359) (lf 16174948497) (lf 2056439)) (node (lf 9731956871) (lf 134152768077988) (lf 53332555817045) (lf 9445881518900173848766)) (node (lf 101715631349911) (lf 12819325111) (lf 6913040483) (lf 3227941)) (node (lf 56628540137479) (lf 1044953874094915720) (lf 132507057627309) (lf 3162463))) (node (node (node (lf 13221568645) (lf 117660629778496) (lf 13221568645) (lf 13221568645)) (lf 26941189333009) (lf 981902380739747986) (lf 2007253)) (node (lf 7674638256168252833928) (lf 9076626847213796245654) (lf 139103053717709) (lf 1157563658807279808)) (node (lf 999887088542466190) (lf 141300197728417) (lf 8707908163813707907236) (lf 3178801)) (node (lf 1384489) (lf 7315497029) (lf 13503584177088541540398) (lf 3342701))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 106114751783081) (lf 51682885550102) (lf 16980598971)) (node (lf 30238247673875) (lf 8254890043) (lf 15101321435) (lf 3178765)) (node (lf 15100813465) (lf 13758931077) (lf 9076870068535266394278) (lf 3326269)) (node (lf 8560118005452542083208) (lf 5302181903) (lf 1144046262788145326) (lf 116557896908816))) (node (node (node (lf 10268778631) (lf 138554572243056) (lf 10268778631) (lf 10268778631)) (lf 8855234388183685070992) (lf 15101272217) (lf 9445872513900345131196)) (node (lf 100615582834823) (lf 139101174472891) (lf 53332690051105) (lf 3277079)) (node (lf 15369314469) (lf 15503909063) (lf 1941613) (lf 3244363)) (node (lf 7315234853) (lf 62128917192781) (lf 8892402629997261095088) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 138549740404776) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 5839167571) (lf 2056419)) (node (lf 13892968591) (lf 30239992635415) (lf 68725987057749) (lf 141304359002305)) (node (lf 972878684850667656) (lf 140200551833775) (lf 1876069) (lf 3162407)) (node (lf 100617059377319) (lf 745549) (lf 1080994217999302828) (lf 3318163))) (node (node (node (lf 1105927) (lf 131954281152576) (lf 1105927) (lf 1105927)) (lf 35737416605737) (lf 9003002018649834406084) (lf 16577781975)) (node (lf 417811) (lf 12416639145) (lf 1826911) (lf 3227907)) (node (lf 999903581216882830) (lf 9445602264933595545760) (lf 1892455) (lf 3309873)) (node (lf 26940786647049) (lf 14832771277) (lf 140203907735783) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 125359358771296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607919) (lf 9076770979996205891734) (lf 2072701)) (node (lf 47832447000599) (lf 16845873339) (lf 140202833862863) (lf 3211535)) (node (lf 123708011454617) (lf 125907840311429) (lf 9076870067985174806694) (lf 3227973)) (node (lf 483373) (lf 4058707078566841466894) (lf 62129856946225) (lf 126453501706256))) (node (node (lf 92919001325701) (lf 3959840787) (lf 8255152219) (lf 9445872510601273245884)) (node (lf 14429642899) (lf 139101174472877) (lf 53332622934048) (lf 3195163)) (node (lf 125905692565637) (lf 118211393151111) (lf 68727060930637) (lf 3178833)) (node (lf 12685025453) (lf 12396716465226540220432) (lf 1007715) (lf 1376296)))) (node (node (node (node (lf 2483101701) (lf 117659958689846) (lf 2483101701) (lf 2483101701)) (lf 11745419407) (lf 5839151123) (lf 1859763)) (node (lf 1771031555610981269512) (lf 3691298838) (lf 12839492374438441861196) (lf 141304224686305)) (node (lf 155037179535378) (lf 35738221944865) (lf 59930162274341) (lf 3309863)) (node (lf 127005875314855) (lf 1794253) (lf 69826572574823) (lf 3228003))) (node (node (node (lf 1543626759) (lf 123159530176596) (lf 1543626759) (lf 1543626759)) (lf 62126769446957) (lf 1098999269653364932) (lf 8523849851)) (node (lf 14161207443) (lf 101717107875993) (lf 69825498701911) (lf 3318163)) (node (lf 53330676293657) (lf 1613893) (lf 61029808136231) (lf 3227955)) (node (lf 26391030824968) (lf 15906611405) (lf 140203907735727) (lf 3187075))) (node (node (node (lf 13745036271621) (lf 139653010145376) (lf 13745036271621) (lf 13745036271621)) (lf 132503030833321) (lf 14564384981) (lf 68727664902236)) (node (lf 10256777027746147745798) (lf 9224227824150620029082) (lf 14967070935) (lf 3195157)) (node (lf 55528357437477) (lf 56630687948871) (lf 16175145191) (lf 3162439)) (node (lf 1532077) (lf 16040714439) (lf 62129789829168) (lf 1245208))) (node (node (lf 10268844169) (lf 1466515) (lf 4501428942933745877018) (lf 8523825262)) (node (lf 14429905047) (lf 12953575611) (lf 141302345474257) (lf 3178785)) (node (lf 30239724216359) (lf 14027382981) (lf 13429734148748914294828) (lf 3293521)) (node (lf 11611185293) (lf 132506252353743) (lf 811059) (lf 1753174)))) (node (node (node (node (lf 565253) (lf 131953610063926) (lf 565253) (lf 565253)) (lf 16040452239) (lf 14295916691) (lf 16980549845)) (node (lf 7674566190327676371080) (lf 105015642742935) (lf 139103053766869) (lf 1157564759124345056)) (node (lf 10805797015) (lf 4362469408) (lf 59380406452260) (lf 3244331)) (node (lf 127005875298439) (lf 5436448837) (lf 69826572574767) (lf 3195245))) (node (node (node (lf 4765048839) (lf 138552693194836) (lf 4765048839) (lf 4765048839)) (lf 62126769446929) (lf 52232641372183) (lf 8523833403)) (node (lf 5704458245) (lf 106115288604825) (lf 12913153249393756520526) (lf 3211529)) (node (lf 1297089473536073752) (lf 1459212463857246212) (lf 60480052314150) (lf 3195197)) (node (lf 128104447385737) (lf 6376005711) (lf 131407143362735) (lf 1179664))) (node (node (node (lf 9740061023700435124228) (lf 139653278580836) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 106114751733905) (lf 14564384921) (lf 68726725247036)) (node (lf 118207768879251) (lf 1423172670715281452) (lf 17114587351) (lf 3326229)) (node (lf 11611218085) (lf 1468229559387742214) (lf 132506789388457) (lf 3293511)) (node (lf 3288703013) (lf 8781650092566125265038) (lf 132507192107217) (lf 116558433779736))) (node (node (lf 112711552868493) (lf 12685090981) (lf 14967070875) (lf 9445881521099734106334)) (node (lf 1677910025) (lf 140200686117047) (lf 9445746397716005126304) (lf 3293473)) (node (lf 56628540153895) (lf 14564237449) (lf 132507057823949) (lf 3342675)) (node (lf 15906218125) (lf 14027432081) (lf 2056437) (lf 1966192))))) (node (node (node (node (node (lf 141838207991812) (lf 117659019165736) (lf 141838207991812) (lf 141838207991812)) (lf 7449468967) (lf 132506252353681) (lf 2023651)) (node (lf 11745239183) (lf 134153036513444) (lf 68725987057755) (lf 9408965512754617893054)) (node (lf 828750302635278472) (lf 140200551866551) (lf 194620404039779) (lf 3260709)) (node (lf 10846928735012546469894) (lf 1044953874766020744) (lf 139104127590605) (lf 3211615))) (node (node (node (lf 11074117765) (lf 123158187999296) (lf 11074117765) (lf 11074117765)) (lf 62125695688745) (lf 1744981) (lf 17114783975)) (node (lf 1204243) (lf 9076653869361651826838) (lf 1008927827197329612) (lf 3162371)) (node (lf 999903581619568790) (lf 141300197695665) (lf 9003056068993060733092) (lf 3211569)) (node (lf 26940786663461) (lf 7315628109) (lf 13503521126143398363182) (lf 3162479))) (node (node (node (lf 11208417415) (lf 131955757547606) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 9076798002144061571270) (lf 17114816731)) (node (lf 47830433718291) (lf 3959840795) (lf 123710025162959) (lf 3244301)) (node (lf 12953329809) (lf 15369674949) (lf 8781695141208057757862) (lf 3350935)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 1144045712428351662) (lf 117657408552976))) (node (node (node (lf 11342520455) (lf 139654083887216) (lf 11342520455) (lf 11342520455)) (lf 1466419) (lf 1008925627905638552) (lf 9445872513900345000124)) (node (lf 118207768879239) (lf 16980091067) (lf 53332689952801) (lf 3293463)) (node (lf 125905424130181) (lf 14430036103) (lf 68727060930661) (lf 3260747)) (node (lf 4094009357) (lf 53331750395921) (lf 9445818464107209818288) (lf 131951596797976)))) (node (node (node (node (lf 9798992004) (lf 139649252048936) (lf 9798992004) (lf 9798992004)) (lf 11879702671) (lf 6107603027) (lf 2056403)) (node (lf 927837190414786694) (lf 3691397158) (lf 68725987057741) (lf 141304358904033)) (node (lf 7969822190145161576584) (lf 17114325175) (lf 59930162520133) (lf 3211559)) (node (lf 96218610196615) (lf 745551) (lf 1135039063399170220) (lf 3342687))) (node (node (node (lf 1543577607) (lf 138551351017536) (lf 1543577607) (lf 1543577607)) (lf 26941055115281) (lf 990910679573217476) (lf 16577781943)) (node (lf 1812127763) (lf 12416639129) (lf 53332690034775) (lf 3252619)) (node (lf 1318945) (lf 9445602264933595480224) (lf 61029808365639) (lf 3326257)) (node (lf 26391030841380) (lf 15906513101) (lf 132507192058063) (lf 3309935))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 132503030849681) (lf 9076798002144061472918) (lf 68727732019293)) (node (lf 47832446984211) (lf 12819325083) (lf 15101321423) (lf 3244303)) (node (lf 123708011454609) (lf 125908377182341) (lf 132506789404901) (lf 3260741)) (node (lf 483375) (lf 14027448519) (lf 62129856716849) (lf 131951059927056))) (node (node (lf 10268778629) (lf 1378133375436873746) (lf 6241869851) (lf 2089087)) (node (lf 118209782145171) (lf 16980091053) (lf 436900847076114464) (lf 3277083)) (node (lf 15369281669) (lf 127007486173319) (lf 68727060930605) (lf 3211601)) (node (lf 11879686285) (lf 15101206735) (lf 1007699) (lf 1490998)))) (node (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 12470404365078758055954) (lf 1728691)) (node (lf 2951623176328392572936) (lf 105015777091751) (lf 12839492372788973043788) (lf 141304224686273)) (node (lf 12550627475) (lf 4362567728) (lf 59380406698052) (lf 3326247)) (node (lf 127004935774343) (lf 1794255) (lf 62129856897103) (lf 3309923))) (node (node (node (lf 4764852231) (lf 125358553464916) (lf 4764852231) (lf 4764852231)) (lf 35737416572945) (lf 1098999269854716100) (lf 8389615707)) (node (lf 14161240211) (lf 12953526441) (lf 69825498701903) (lf 3326211)) (node (lf 53330676293649) (lf 55531042086981) (lf 60480052543558) (lf 3277107)) (node (lf 92919941079177) (lf 14832738445) (lf 132507191861423) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 126459138850916) (lf 22541666164741) (lf 22541666164741)) (lf 106114751766673) (lf 119311441764505) (lf 68727664902204)) (node (lf 10256777044238822162438) (lf 1548349) (lf 17114587355) (lf 3227925)) (node (lf 55528088969221) (lf 56630687883271) (lf 132506789404841) (lf 3211591)) (node (lf 1532079) (lf 13893165199) (lf 62129789599792) (lf 92369177608216))) (node (node (lf 11342585993) (lf 12550856883) (lf 14967087323) (lf 8523825246)) (node (lf 118209782145159) (lf 140200686117051) (lf 9445746397716005191888) (lf 3211553)) (node (lf 25841275035655) (lf 14564253893) (lf 13429788193594314162220) (lf 3342673)) (node (lf 15906218149) (lf 132505178595473) (lf 679987) (lf 1835104)))) (node (node (node (node (lf 4630814725) (lf 138550679928886) (lf 4630814725) (lf 4630814725)) (lf 8781505959783715618958) (lf 14698602707) (lf 2072821)) (node (lf 7674638247921714299016) (lf 7010591510958326464662) (lf 123709890928845) (lf 1157564759124345024)) (node (lf 12819112087) (lf 35738154827808) (lf 128108474179749) (lf 3260715)) (node (lf 819750800968704134) (lf 6241787981) (lf 69826438291535) (lf 3244397))) (node (node (node (lf 10134560903) (lf 139652204838996) (lf 10134560903) (lf 10134560903)) (lf 91880723694654925561987088) (lf 51682885648454) (lf 13946306041455445753914)) (node (lf 151734215393284) (lf 864792845495894168) (lf 12913288357932669026382) (lf 3227913)) (node (lf 1297089473536073744) (lf 1459221259950268420) (lf 131407277777063) (lf 3244349)) (node (lf 6789194545579406164104) (lf 7449747535) (lf 140203773255855) (lf 92368640737296))) (node (node (node (lf 92918464454791) (lf 131956831289446) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607913) (lf 15101272277) (lf 141304224522429)) (node (lf 10268893319) (lf 1423205656064114732) (lf 17114587343) (lf 3162391)) (node (lf 95119098552453) (lf 14430101703) (lf 15638241449) (lf 3342663)) (node (lf 4094042157) (lf 1712209) (lf 132507192107185) (lf 117657945423896))) (node (node (lf 112161729912964) (lf 103366442500260) (lf 14698569883) (lf 9445881521099734106302)) (node (lf 18143619768329) (lf 12953575599) (lf 9445746397715736690848) (lf 3326241)) (node (lf 56627600613383) (lf 1044953874766020804) (lf 132507057823917) (lf 3178845)) (node (lf 1433647) (lf 132506252353741) (lf 2007267) (lf 2064508))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ae1aa84b3087d 0xa7e14f860b054d 0x9fe13f86030511 0x19da153c2710545) (w 0x1034220486d8c6a 0x19542f7842a90df 0xbdc18081d890e3 0x21ce2f7867685ef)) (q (w 0x19a243ac5590705 0xa0a334c66d0bfa 0x1364223466d8572 0x17fc29548778c52) (w 0x5d414745258a4a 0x21e62ca86748a57 0x21ee304860f0cf9 0x106c43ec61d0861))) (q (q (w 0x22062f8829090ff 0x133c441c4c50731 0x221e2fb8440910b 0x10be21b8601085d) (w 0x1874331860f0861 0x18743208662886f 0x222e314844a9113 0x18d432c488d81c6)) (q (w 0x36406f800e911f 0x1124304844e9123 0x224e263835f0893 0x1c4a44ac3490865) (w 0x52c41747138f5a 0xae4402489790a6 0xbfc0ec48998576 0x141429b42f585ea)))) (q (q (q (w 0x190434686669137 0x227e3db8762913b 0x1e863c087ad0f41 0x199a091c3030245) (w 0x187c44e48a18c82 0x1a4c27d48a385d6 0xbbc33348a589a2 0x762453c68b0c82)) (q (w 0x118c41a48a98622 0x117442048ab88ca 0xc3c15148ad88ca 0x157c41448af8c56) (w 0xad440848b1900a 0xaf440148b3900a 0x1f6a159c8b30566 0xacc3ec87d70562))) (q (q (w 0x22ce1b285488567 0x19ca45ac3650899 0x132c22548b78c6a 0x22ee2f786729173) (w 0x50c09148bd887e 0x1f5c15b87da8247 0xd0421648bf9132 0x230e23288269183)) (q (w 0x1992462c6350ce9 0xd9c22748c78c82 0x10c2227c62909ba 0xd9c22448c98c4a) (w 0x233634588a09197 0x762376c7b70dd9 0x182c14148cf82ba 0x234e37080d491a3))))) (q (q (q (q (w 0x10ba46ac25103b1 0x97c19948d78682 0x236e200850091b3 0x19aa46ec4650fed) (w 0x13ba46fc4830aca 0x15ec33444ef895a 0x1ad635a86e691c3 0xe44390878d0ed1)) (q (w 0x16d40ec46e783a2 0x239617282ed11c7 0x22f2473c2750505 0xcaa1e2c3c50796) (w 0xd9c00743cb84be 0x23a61758666917b 0xc0c19848eb8c3e 0x1c8a477c14311db))) (q (q (w 0xa7a391c1d10d72 0x4aa478c2fb0326 0xbdc19548f38606 0x76247ac2eb02ba) (w 0x137444648f78c8a 0x1b8e3d986e2911b 0x23e615d82af1005 0x23ee1c283ab070d)) (q (w 0x762374c6b90dd1 0x160433448fd83d6 0x24060c6829e91ff 0x1fa2183c30703b1) (w 0xbec1514903891a 0x241e282851a920b 0x232a484c5650cd1 0x132c224490b8986)))) (q (q (q (w 0x243e31d8676921b 0xa92488c57b0bc1 0x1202489c6090c2e 0x50c08349158c86) (w 0x246625184f6922f 0x74248dc62b0549 0x134427f47218e42 0x165433c491d828a)) (q (w 0x14142ca8536923f 0x52c26888f29243 0x248e2fe868091e7 0xa92492c8730881) (w 0x36c00749278c62 0x11e430c492981ca 0x24ae03a810888f3 0xc7a496c4830cb1))) (q (q (w 0xd1c293492f847a 0x24ce32586189263 0x24d61c8889f0f51 0x19f249bc5f10ced) (w 0x1ecc35649398c82 0x24f6003871d1277 0x148429381f70b1d 0xb9c17781d8927f)) (q (w 0x1c49d87649283 0x1ecc3b2493b8722 0x25162f685189287 0x14824a3c4b5087d) (w 0x191430c49498b0e 0x1ae435b427b84f6 0x1ae613a80b88d6f 0xe4436287b50ec1)))))) (q (q (q (q (q (w 0x17cc28b494b80f6 0x7cc0ec494d8856 0xa9c1428283060a 0x9dc30c494f84e2) (w 0x254e13b81d892a3 0x1952055c0ab0225 0x17dc21541138c6a 0x20642b3881c92ab)) (q (w 0xf3c2c2839892af 0x17824acc5e90bc6 0x17842c885e903e2 0x257632481d892b7) (w 0x195a4afc0cd0889 0x88418f49618ade 0x2596061810292c7 0x13ca4b3c3e909e1))) (q (q (w 0x1ab4003496987be 0x82c19746ad8d5e 0xebc2c846af8426 0x40a2c8c5e30bd2) (w 0x107c499496b80b2 0x25b639187b09267 0xa8a4b7c3a50ca9 0x9c4140495392a6)) (q (w 0x24f649e81d092e3 0xa3a38ec71d03a1 0x17b428b49738bea 0x1d963b2839092eb) (w 0x19624bbc2e303b1 0x25ee21589798bde 0xa1a4bec1f30505 0x4d43f8497f84ce)))) (q (q (q (w 0x1aa435380069303 0x1aa626b86868d4f 0x40a4c1c4ad09d9 0x190433f49858192) (w 0x26260a387c6930f 0x10c24c5c04f0205 0x17dc149498d8906 0xd3c293498f8886)) (q (w 0x264e2fb84429323 0x1a1a4cac5670ca9 0x1ed43754997861e 0x107413c86188dd7) (w 0x266e18486869333 0x267640881951009 0x112a4cfc2390ff9 0xb4430c49a18832))) (q (q (w 0x227c3c342d185a6 0x227e26082d38722 0x23a4cdc6491335 0x1e408849a3842a) (w 0x269e0618442934b 0xbc24bbc2e912ed 0x132c27c49a983e6 0x26b609783189357)) (q (w 0x178a4d7c5f50a31 0xa022f1c5e9075e 0x7c4332861103d6 0x26ce2ca86729363) (w 0xcb410881ed04c9 0x131c22349b58662 0x107c2618446936f 0xccc0f5827e9373))))) (q (q (q (q (w 0x26f628285389377 0x1dbc3a5c7b70e95 0x12402582a4937f 0x270e0a9827e9383) (w 0x1b9a4e2c3d50b89 0x14ea4e3c59f0b42 0x14242a249c98be6 0xa8c10981a09397)) (q (w 0x46a4e6c6171226 0x934198447b88f6 0x27462f68536939f 0x128c4e9c3f90a01) (w 0xccc12c82f493ab 0x132c27f49d7865a 0x276e2b3865693b3 0xa1414182cb1351))) (q (q (w 0x277610583309353 0xcb4199825705e9 0x2786043821e93bf 0x199c4f1c6110505) (w 0x279e215848313cb 0xbcc17c825903b1 0x14da4f4c32d0666 0x272422149eb8b26)) (q (w 0x18ac17e82a09393 0x268622989a093db 0x84c14e8047033d 0x27c62bd866493df) (w 0x152247ec20d11f9 0x9cc47e49f38086 0xa2619982830512 0x22da4fac4ad10d9)))) (q (q (q (w 0x270c28e49f78b2a 0x17fc30a828093f3 0x27f6313854893f7 0x27fe2ff86150509) (w 0x112235bc6b7000d 0x18b42a44a018992 0x281612689769407 0x277617c89dd0541)) (q (w 0xccc19882f912ed 0xc1e1868306940f 0xa12504c1d705e1 0xa82505c62302de) (w 0xc3433f8a0d842e 0xa92507c62b0c82 0x284613882a70426 0x284e302864503b2))) (q (q (w 0xe1a50ac62f054d 0x25f41424a1786d2 0x2866264888a92fb 0x270a50dc5950ba9) (w 0x164c3434a1d85ae 0x288618382a6943f 0x1992511c5050a75 0x253a512c5650c66)) (q (w 0x18ac510494f9422 0xbf431582a69443 0x28a604483dc944f 0x283e1388a0f1281) (w 0x5c2515c95d0cfd 0x8ec4324a2d868e 0x8ec3e64a2f8fa2 0xbd41984a3190be))))))) (q (q (q (q (q (q (w 0x12842184a338296 0x15f41a18520946b 0x28e6108895c946f 0x76251dc4ad09f5) (w 0x150a51ec2ed05ca 0x164c2a64a3f8a12 0x290e17d829e9483 0x1a1434085b512b9)) (q (w 0xe444a1874c948b 0x15b4523c33f1287 0x3844574a498ace 0x22a45224a4b84e2) (w 0x293631385ad1336 0x27a65038a0513d1 0x293e17482590665 0x25740ec83090d01))) (q (q (w 0xbac144832c94a3 0x1a0c30286848513 0x9c0fa81708d07 0x1a1602289a2804f) (w 0x289a449c4591125 0xabc52549a38556 0x229e30f88a6944f 0x113a478c0f111e1)) (q (w 0x1884498444f81e6 0x264631089909263 0x26c2525c6250865 0x51c4ef49b185de) (w 0x273630489cc93bf 0x279a1e2c4bb0789 0x1acc00349e78c3e 0x1aae35580068d67)))) (q (q (q (w 0x742003c6b1000d 0x1c6c0e846b18e32 0x74638f81d08e33 0x9ba38dc73504dd) (w 0x1ccc137471f8e6e 0x1cd639c826e8e67 0xe42137c73104dd 0x1d8c1c847318ec2)) (q (w 0x1ce63b383908e6f 0xe423b0c7690721 0x1dec20b43918ed6 0x1d9e3be84168ec7) (w 0x141a20bc779082d 0x1e6428347698f2a 0x1de63c985068ed7 0x141a3bdc7970a0d))) (q (q (w 0x1ee431f45078f22 0x1b2e3da86ca8c7f 0x1c3236fc7b50dbd 0x1ed43aa470d8f6a) (w 0x1df63da87848eab 0x1ac23c2c7b50f4d 0x1ed413746b18f6a 0x1cc63da873084df)) (q (w 0x141a20bc7b5082d 0x1edc36a45078f6a 0x1c0e3db87028dab 0x1e7239ec7b70e79) (w 0x1edc35547918f6e 0x1c663db87188d57 0x1cda399c7b70e65 0x1edc3bc47378f6e))))) (q (q (q (q (w 0x1afe3d986be8ef3 0x1c1236bc7b30dad 0x1ecc38847058f66 0x1d363d9874c8e23) (w 0x1c6a3acc7b30eb1 0x1ecc3b4471b8f66 0x1c1e3d687068ed3 0x1b223a7c7ad0e9d)) (q (w 0x1eb439546c98f5a 0x1d6e3d6875a8e57 0x1a3b9c7ad0ee5 0x1eb40e840078f5a) (w 0x1ce63d6873883a3 0x1b6a360c78d0d81 0x1e3437846db8f1a 0x1bf63c686fc8de3))) (q (q (w 0x1d723a8c78d0ea1 0x1e343ba475d8f1a 0x1e0e3c687828eeb 0x1aca3c5c78d0f15) (w 0x1e343b046b38f1a 0x1b463a386d08ec3 0x1bca385c7470e15 0x1d1c38b46f38e8e)) (q (w 0x1b0e3a386c28e2f 0x1d1236ec7470db9 0x1d1c37f47458e8e 0x1cbe3a3872e8dff) (w 0x26c23a3c2b111e1 0xadc47a478d8c3e 0x19742b285288f27 0x1e5e1a4800e8f2b)))) (q (q (q (w 0x1284218842f083a 0x8c0b847998c3a 0xe223cec28512fa 0x1e9e2ad84010696) (w 0x6543d6c62f0a91 0x16340fd86668f67 0x10bc1d9860f0f6b 0x128421b861d0862)) (q (w 0x25f41788282886f 0xe1a3dbc6110c92 0x1b9a3dcc4010ac2 0x146428d81e1074a) (w 0x23d611e831c91e3 0x9c44d8c1630509 0x17f43db4a538c3e 0x1ed63da86628f6f))) (q (q (w 0x3a52ac3f509ed 0x6d252bc8c9083a 0x7b451c4a5980b2 0xcc419686810d06) (w 0x28e631484dd0606 0x10d252cc23b14b1 0x164c33a4a5b866a 0x1834319854d14bb)) (q (w 0x2986133829094bf 0x1952531c7490679 0x24ea532c5190bda 0xa42208c411081e) (w 0xf9427949af935e 0x29a60fb858c94cf 0x199c1408a6b876a 0x29b6302860b0cca)))))) (q (q (q (q (q (w 0x19a433381f111ed 0x29be320868091ef 0x261c2b285930ba9 0x187c1444a71918e) (w 0x54c0b981ae8513 0x29ce13889710542 0x29d6358873b05bd 0x76253bc2730505)) (q (w 0x29253cc2570496 0x54c01381b5009e 0x3143564027834a 0x17d413488f0814b) (w 0x16540be853894f7 0x9a43914a7d8a0a 0x2a061b2854c94ff 0xe42487c4b1121d))) (q (q (w 0xa1a541c3e107ca 0x3ec0da815314c2 0x2bc08a4a618202 0x139c2e78678815f) (w 0x19d431e8722950b 0x2a1e48785cf1506 0x35a544c17d1379 0x1762545c0070dca)) (q (w 0x24ea46fc4f311be 0x12b433e4a8d818a 0x120c2ea84ed0b26 0x190446386670aca) (w 0x18a45384a8f8c52 0x2a46319866694e3 0x13ac549c6770906 0x14642818a80952b)))) (q (q (q (w 0x24f2540c173034e 0xa3c0ab8a9784d2 0x17345404a998362 0x289433a4a818b26) (w 0x18b45404a258ba6 0x2a6e41b817d1072 0x17d454c81ad0a31 0xa5414780c9018a)) (q (w 0x89c41b85cd1536 0x8e418f4a998462 0x18ec05584749537 0x1c8c3778a83081e) (w 0x187c53040ab83a2 0xc9c53b8a7894c3 0x2ec01c8a8a864f 0x2a7608181b3017a))) (q (q (w 0x29ca54fc68d1001 0xa42539c6310556 0x2a8e2f88aa181f6 0x15e63b087a30af1) (w 0x1ada552c4110855 0x40c05e80bb0192 0x15c02986b6954f 0x2aae05d8aa71553)) (q (w 0x13c424584b70721 0x2aac556ca8309e6 0x3141484aaf921e 0x5d439186b704d2) (w 0x6cc0ab815502f6 0x9ac1484ab1836a 0x2ac255ac0c51567 0x2aba554cab51552))))) (q (q (q (q (w 0x55419f4ab194c2 0x16743a680ab017a 0x1d940da863d0856 0x40433b88730cf2) (w 0x13a427383e107ca 0x255416440ab921e 0x1433b811509ca 0x1c8c0c582e10c7a)) (q (w 0xe4437987170e8a 0x79448785690a2a 0x29ce17d8a7292ab 0x25540d94ab79032) (w 0x2adc0808955836a 0x175c2ca859b0b3a 0x187c32680ab0bb2 0x3d44824ab78626))) (q (q (w 0x241631882710556 0x1ada55cc50f0bf1 0x2a7402b80530176 0x2ac455b890f155a) (w 0x4541644aad8fe6 0x2aee0ba871c956f 0xa0a55ecaad153d 0x205455fc2710556)) (q (w 0x2af44258ab19562 0x2af634687f30c3e 0x13b2560c4850855 0x6ba561c4850962) (w 0x2ec3564ac58316 0x1d9454e805700a6 0x2b1e56183e507c2 0x1fcc30f8aad1561)))) (q (q (q (w 0x2ac626e8a6e955b 0x18a45374ac98c52 0x13b425688011597 0x2422566ca83090a) (w 0x242627985d90906 0x2002566caab1599 0x17e2538c61f14e2 0x6d40d9828d0a26)) (q (w 0x15ac3904acf8206 0x9a40ba81a90a32 0x1acc14882950bea 0xcfc567805301fa) (w 0x13b42158473017a 0x1d4c5418485081e 0x29844848aab07ca 0xc0c4104acf956a))) (q (q (w 0x19044004ad185f6 0x29c256ac66715a7 0x25c2538cacf15a2 0x7dc56788150556) (w 0x231c33383b50b1a 0x2ab4538884b0c82 0x2af43f9861f0b92 0x2ab61da858c94e3)) (q (w 0x17dc1484abd8cca 0x2b5e08081b2959f 0x3d418782a902e6 0x18a4530881104e2) (w 0x1fc256cc135104a 0x29c456c8adb863a 0x1c5c029818a95b3 0x16742b4839112aa)))))))) (q (q (q (q (q (q (q (w 0x28942ec84b70b2a 0x2b5c48780ab152a 0x4d4414883114c2 0x2002055c61f0c9a) (w 0x25565558a831586 0x25544008ac71211 0x2b6435180ab1212 0x29c43f985c909c2)) (q (w 0x54c02781b48157 0x255632286669213 0x3a512c48b14cd 0x2a560798a7181da) (w 0x187c5308a730fdd 0x2b1e1818aca94c3 0x2b663468ad789ba 0x1fd4530ca611301))) (q (q (w 0x12c4554839095bb 0x13cc53384ed07c2 0x1fe422a84310906 0x299e20c861f1002) (w 0x9d422580f3001d 0x29e40134aa98c16 0x1fbc1558a7712e2 0x55c19e4adf8f7a)) (q (w 0x2b7a570c5170a32 0x2b7453383df07d2 0x125a56fc61f0156 0x11ac571c7310efe) (w 0x17642eb83a7078e 0x109c32684f309e2 0x51c53987c095cb 0x299c57283e915be)))) (q (q (q (w 0x2ae30f80ab15ba 0x187c055868d151d 0x2b7456d40ab95ba 0x5f429d40ab8156) (w 0x1fd2539c50514cf 0xed433340ab8156 0x2b761af8876951f 0xe6256fc4a51181)) (q (w 0xc7c3f84ae589a6 0xbac4c08ae785ae 0x17c414740ab8156 0x19e433b8a8115d3) (w 0xa440d38a7a9503 0x12dc22880c3052a 0x122c3734a7b895a 0x19dc275859b0c7a))) (q (q (w 0x1fea575c90f0cf2 0x89c53d8aed86ca 0x1fea53dc90f14fa 0x2a145758a7b0c5a) (w 0x2bbe53e8231044e 0xa54578c17b0d6d 0xcdc19d80fb0722 0x2bac27284b70856)) (q (w 0x2a142058ab5121e 0x2bae118822715de 0xa4405e817b152d 0x1fe2577cab5052a) (w 0x1a341974aeb95d6 0x2bd63468a6e95e7 0x2bde431882b0c52 0x4bc4c08af31001))))) (q (q (q (q (w 0x218c26e8af695f3 0x2bde1a9836514e6 0x2be257dc5650ba5 0x2be64c088010606) (w 0xc0c1974afd8442 0x2bf2580c68d15ff 0xaac1944aeb95d6 0x2c0e15582a295fb)) (q (w 0x2604582c9050fdd 0x212a575caeb160f 0x2bac3fa4b019602 0x2602575c7f30156) (w 0x2bf2575caeb05d6 0x8843f78afd85f6 0x2c2e11c87f11613 0x2bf45688af31041))) (q (q (w 0x51c48287c095e7 0x2002587c23b161b 0x2c4e2418b11913a 0x2c2c58782390fe1) (w 0x187c58984f29617 0x1a341818acc961f 0x1fc45578b0f1002 0x1fcc0558b0b0472)) (q (w 0x2bf440a4acd95d6 0x2abc5804b0b8442 0x8e441282211616 0x2b3441287c7028e) (w 0x1fcc05582390476 0xbac3f84acd95d6 0x2ac11c8acd15d7 0x2a1453d84ea959b)))) (q (q (q (w 0x2be453e87fb0c5a 0x3240524a7b8442 0x302542c293014b 0x6c40ab8a8504d6) (w 0x13945404a858dae 0x29f43fd862d14f6 0x106457e87ef15f2 0x4bc4c087f90fea)) (q (w 0x29ee56680ab0442 0x2a0620c84550895 0x2a0257eca8709e1 0x2bf42568b0181ea) (w 0x2bf63188231044e 0x18c407a84dd1501 0x2c3e22a84309617 0x13cc2418b138832))) (q (q (w 0x89c5438b158c3e 0x120c5874b178462 0xd941818862961f 0x106422a844715ee) (w 0x170a58cca8915ef 0xc042238add06ca 0x1a3449c8a6f08aa 0x2c6620c8b1910ba)) (q (w 0x2c642568b0f09d9 0x218a587c4190c3e 0x18a4316885d1512 0x2c542e78b0f961e) (w 0x8e45848b17162b 0x2c2c4184b098b92 0x2bf611c881115fa 0x263620c898d09e5)))))) (q (q (q (q (q (w 0x20ac1b28ae5088d 0x2b744c685cf1512 0x2bf458b88310c52 0x20a456ec45515be) (w 0x187c20c82391612 0x29ec56680ab0fea 0x8ec5868afc95cb 0x8e42e48b1495fb)) (q (w 0x111c1b2882a9613 0x26342e784dd1512 0x20a441884550c52 0x106458b8afd1612) (w 0x20924c6c2390c3e 0x29ec572898d1312 0x2b3405582390476 0x260420c8adc9313))) (q (q (w 0x26241758829104a 0x2ac11c861f159a 0x232e07988ca8157 0x255c4c4c48d0225) (w 0x2bba4c6c813103e 0x29ee118822701f6 0x2312566c5670a2d 0x263453d883d1532)) (q (w 0x88409783330556 0x13842e4866f0d3a 0xaac586833295bb 0x2b9611085c9131a) (w 0x2a1c54cca990ba5 0x2abc41e88370ace 0x89c11d8add15ca 0x1724337869d0462)))) (q (q (q (w 0x12342794a8789c2 0xaac1108a0695bb 0x276a503c23b161a 0x20f441b8ae58c6a) (w 0x1724503898c95fb 0x263453d8aae931b 0x1a7454382d715fa 0x263627085c90cde)) (q (w 0x20a441185671311 0x262611c898d105e 0x1ac44c6c73b05b9 0x197432a82c5140f) (w 0x2a1e2b3848d14f7 0xca4155881f1032 0x2a0a557c12f15a2 0x13cc31b82c50e46))) (q (q (w 0x123457ec65d0caa 0x2c2640f88190ace 0xccc19482fd0d39 0x159c2468a649617) (w 0xaac5868b0a962b 0x8ec2e484e11612 0x8e41138231155e 0x26243f980ab0442)) (q (w 0x174432e49898156 0xb5c3ff848d09e6 0x2ac4c487f3160e 0x17c407d82929313) (w 0x2c542b381a70caa 0x2abe3ff87f9091a 0x174432a86371505 0x2aac3ff848d09e6))))) (q (q (q (q (w 0x2a1438e4aaf955e 0x299416281ad034e 0x2a62584c65d0caa 0x8c41138b0909d2) (w 0x1ab2584c8370ace 0x69c0bd851d003a 0x1c8c1348ab5051e 0x2a641f08a830eca)) (q (w 0x2c2457e848f090e 0x2abc41e88370ace 0x2ac11882271312 0x20a454388229313) (w 0x89c1188989105e 0x26324c4c0ab0472 0xf9431b82c50e62 0x176432e865507c2))) (q (q (w 0x123458a856702aa 0xc4c3ff87f9150f 0x175c1e384f09533 0x2a62557ca830722) (w 0x2b8254cc9890156 0x250e2f686371286 0x73c57ec86d0b55 0x5cc0d7815505ba)) (q (w 0x20e431683650a9a 0x1ea457085030a0a 0x1cc439b87450e92 0x195424384e31506) (w 0xf942c9894313b6 0x159c2ec85d507c2 0xc4c54c883d106e 0x20a254cc9890156)))) (q (q (q (w 0x2a1a584c135150e 0x1ffc58487f9063a 0x2c2609a831c950f 0x262454c8a871046) (w 0x106446449898156 0x29ec2418a8788aa 0x8e411382310ace 0x18dc44f4a998ffe)) (q (w 0x227a585c88f0cb2 0x2a643fc4b178cea 0xcf254cc9890156 0x2c660da851d00ae) (w 0x2bf40e7831d05b9 0x2b842828b1902aa 0x1cdc3a287490f52 0x13a42718aaf0e62))) (q (q (w 0x250c4ed8655090e 0x17642ea83e107ca 0x9a42fc49438ace 0x2bf626d8448955f) (w 0x1c2258cc6390cb1 0x18a43434b1b8d66 0x1ffc4a187f8963b 0x2ac4c484271532)) (q (w 0x189444a40ab8fea 0x250e23b84a8912b 0x19d24c4c1e115dd 0x81433c4a99840a) (w 0x2c7e34688c695df 0x2be452ec63314b9 0xbac20286650bce 0x1ff44c087bd0d2e))))))) (q (q (q (q (q (q (w 0x187c2b282210266 0x6c401c86a69643 0x2f405d85150206 0x103c1f6842b00b2) (w 0x1e6c3d187310eea 0x13b41d083bd0aee 0x2c843ff4b2389e6 0x179a590c1e11646)) (q (w 0x160c591c6750b26 0xcbc57c82f51546 0x1ef434b82eb080a 0x4cc3fe8981160e) (w 0xbdc5654aa3825e 0x1a5c592cb1f0b06 0xa1c13882be964f 0xe40d84b2984fe))) (q (q (w 0x2c12595c0530206 0x2cb656183911556 0x1a5c5968b251001 0x12b430f82eb0ffa) (w 0x1cdc3b74b25877a 0x8dc3f84b2d87da 0x2b2a598cb2d165f 0x1ff43f78689061e)) (q (w 0x2aac5988ac31002 0x2c9459783ed0eee 0x13cc27684ad077a 0x253419b82211546) (w 0x2a8e3ff80ab1642 0x90c2bb87910e4d 0x2c960f083a11643 0x2cc6398879b0aed)))) (q (q (q (w 0x6c2599c1e10742 0x29742f34b3580ae 0x1a5c2028a5d8cca 0x4cc57c87fd0f7a) (w 0xcba57cc2eb0c3e 0x1a5c59bc58305ea 0x4bc1758af90ffa 0x2ce63ff8af99302)) (q (w 0x2a6259dc1e11661 0x2bfa59ec20115d2 0x169c3394b3f8d22 0x2d0e2f685051683) (w 0x90c0e681dd11e2 0x2d1639b87270f52 0x90c5a3c6b10e49 0x2d2e00e851c9693))) (q (q (w 0x2ce611080ab1671 0xcbc17a858314b9 0xa3a52ec81d0d2e 0x14742fa8b4d834e) (w 0x2cb41ce8b4f8a2e 0x2d4e59e8b2516a3 0xc4c1ef822114ba 0x2d545a98b0c96ab)) (q (w 0xbac189861f120a 0x18b41b2844696a7 0xef42588b5296ab 0x15de0f0857696a7) (w 0x2c3e1898b0f1075 0x20fc431862d15ed 0x14142d18b0f167e 0x1e443c2857715c2))))) (q (q (q (q (w 0xfb43b7876d0e96 0x8841758af30626 0xe741d08b4e95ef 0x12b41108af315ee) (w 0x2b1a579c2eb077a 0x51c3e787d30d2e 0x1f3e5a984ad15e6 0x1274563c35f0731)) (q (w 0x115456f84310892 0x2bce30f88130832 0x7419e86b70ea5 0x14740ab893a95ef) (w 0x2a40648b3115ee 0x2c7c4004b0f8962 0x2cfe175861f0aca 0x2d4e35386d30181))) (q (q (w 0x2cfc57b851d02ae 0x2afc57980c9161e 0xf9c08180c30152 0xbac3e78059045e) (w 0x13cc27683bd095a 0xc2c4f047cf8c3e 0x20e40ec85b10332 0x18c454087c51076)) (q (w 0x1f145a78af28f8b 0x30c59482ef05ce 0x14140a981ad0206 0xe741d085170a3a) (w 0x8840d280f9165a 0x18c457947c58c3e 0x208c0618b0f1502 0x8dc11783e70206)))) (q (q (q (w 0x12b425887c500b2 0x1a2449c47c5877a 0x208431685ad13c3 0x29ba579c81d1036) (w 0x2d5e3448b3f861e 0x3d4540883b107e 0x14145798b598c62 0x1e442bb8ae116b7)) (q (w 0x12b41f6876f0e96 0x2d6c28b4b5d877a 0x12b45ae839d0742 0x40c0d5829296b7) (w 0x2d2e0ab8b4a96bb 0x2d7406280c90d56 0x1e442bb8ae10bea 0x2d7e1f6876f0e96))) (q (q (w 0x32435587870981 0x17d40ab8b5d018a 0xe741d085170a3a 0xef45ad8b5f071a) (w 0x2d863148a8096b7 0x40c41188310186 0x1f145ad8059046e 0x13cc55180ab0f9e)) (q (w 0x1f1659c84ed095a 0xbac30f8b0d14b9 0x2084593881c8f9f 0x25fe0a9897e94bb) (w 0x1adc3af4b278bf2 0x35c374839096b7 0x1a245654b639656 0x2d9e10b894096cb)))))) (q (q (q (q (q (w 0x164c2d68a891055 0x20c434486291272 0x2c3c0814b69905a 0x2d4402c822f07ce) (w 0x241440f84b1077a 0x2c3e1de84b11666 0x2c025a8c5a70ce9 0x2d7a5b5c81f0c62)) (q (w 0x8dc5b58b4f073a 0x12c45998b0f105e 0x2c3e41e83bd095a 0xbf419582e91489) (w 0x14ea599c6910556 0x21840d58b4f8bea 0xd4c1b2810316ba 0x115454084470186))) (q (q (w 0x3bc0074b6b8832 0x2c0440f4b6d81ee 0x2dac25688690c52 0x20f458788690c52) (w 0x13cc27684ad0f8a 0x1f160558aa31672 0x15c4121872f0721 0x12dc32a8a9903be)) (q (w 0x1cbe31a888f0962 0x17e2551c2010529 0xb0c5504b0f8586 0x2d3259cc1e11692) (w 0x2d3632a8a650be2 0x2d2431c8b390cb1 0x1ab439f4b3983c2 0x6c432c815705ba)))) (q (q (q (w 0xa3c07f80c90be2 0x73c1008ab5052a 0x2c1c5a681e11672 0x1b9a07fc1350266) (w 0x2a643978b3985b2 0x13cc1de888f03be 0x18d432a85710962 0x144429d85a6969b)) (q (w 0x2cac01c803b162e 0x16408180bb01ae 0x1ce43728a99169a 0x15c425887610f5e) (w 0x13cc1de86350caa 0x13cc1de83911556 0x18d432a85710962 0x35c00080c096d7))) (q (q (w 0x1cc439c86d30dca 0x2d3402c81030152 0x15c425884f3077a 0x2d365b586350caa) (w 0x77c31a8a991671 0x169c28285f89673 0x1ebc3738b1704d2 0x2a439c87630ec2)) (q (w 0x2ce439780590206 0x77c2b88b6b169a 0x223c25886551532 0x13cc1de80ab0c6a) (w 0x19542b883ec8e5f 0x2d2439686390eea 0x197258bc3bd0486 0x2d362b98b3983be))))) (q (q (q (q (w 0xb743a0877307d9 0x1dce27983bd1616 0x2dae2b883371299 0x2d3458b81cf0ee5) (w 0x2c5e5b5877389e6 0x2dbe390877507d9 0x2dc61de8b0b05b2 0x13ca58cc2d91631)) (q (w 0x2d3458b822316e2 0xa342fc4b1796d6 0x143c59581b11516 0x18dc207842b0a2a) (w 0x2f405d889f14f6 0x16411b82250206 0xef45a68b6b162e 0x2a044094b1789e6))) (q (q (w 0xe744ba865496e3 0x13cc3b98b738ae2 0xef45b7477381fe 0x2dbe58c84f316e6) (w 0x2dba4dfc9bf07d9 0x3fc5a687730446 0x218c3168a808ee7 0x227a540c7f316c2)) (q (w 0x2a0428285f908e2 0x12b431c86590586 0xb745854b618186 0x40c5b086b10e76) (w 0x1dcc02c8237044a 0xef43978b1716e6 0x2d3405580ff09e6 0x1374418472f8f8a)))) (q (q (q (w 0x2c2e0a98b288ee7 0x1f1439780ff09d9 0x2bcc40f40ff8156 0x1f1601d853a8e5f) (w 0x2bce10282011379 0x20ba58bc5ad10c1 0x141428c4b4d96d2 0xaac4bb827e96c3)) (q (w 0x2dbe1e3853696d3 0x2a435b4b758782 0x2dde0d681570206 0x2afa5bcc2eb0ffd) (w 0x2df630f8b7b85d6 0x1a023e2c0390f89 0x1904187862909ba 0x2dfe41788311022))) (q (q (w 0x2de419783031001 0x7840ee89ae9703 0x26be55187290486 0x2e060978b811301) (w 0x6b42fa8b250a31 0x2e0e0818b5d1546 0x15da5c2c39d0679 0x2e1428e8b878742)) (q (w 0x1ab435b879f0ea6 0x2e2e26e88689713 0x218c2aa83651405 0x141428b4a0390ce) (w 0x1a9c5bb8b34971b 0xa1a59ac79b0f4a 0x2da4417861f1282 0xbac4b84b6984e2))))))))) (q (q (q (q (q (q (q (q (w 0x21a25c7c2ab0c3e 0x261a5c8cb8f1346 0x20b441885b5061a 0xc365b48b91105e) (w 0x11dc1da84d90731 0xbac44e88c714ba 0x207c40888210c3e 0x204434b881c9723)) (q (w 0x122c0604b93903e 0x90c39386d50e6e 0x2da408181ff0152 0x54c0ee81ad02ae) (w 0x7341d38b30972b 0x14720e6c8f10a32 0x125a598c3a3074e 0x1ab43c08b978176))) (q (q (w 0x2d425ccc7650e72 0x1d842f687af1532 0x2cc459d8b610a32 0x12dc23584e5172a) (w 0x25c1d4894a972b 0x2a40ab8a8b006a 0x252c5988b629297 0x16411781030152)) (q (w 0x138c23584b7172a 0x784590494b89ca 0x18c407a82a89643 0x2e5631e867696c7) (w 0x2e6e57781dd1692 0x1ea4242874b1709 0x19cc1df85a7168a 0x146428e85ed003a)))) (q (q (q (w 0x2bbc5928b9b16c2 0x2cba5a2c4f1073e 0x18c45b48a110556 0x2cbe02c81030186) (w 0x243c33b85ed0399 0x2d141f18b2f02a6 0x252c5778b0709e2 0x73605580ff1726)) (q (w 0x2da606480c50d55 0x55c12181030e4e 0x2d725cdc1dd035a 0x14742fa801d151a) (w 0x2cac5988b3b0a32 0x25c1d4807a951b 0x1a9c36686c50106 0x40c06480c50d56))) (q (q (w 0x7740d681571736 0x138c23584b7151a 0x262428b43a989ca 0xa4c54285f50852) (w 0x90c39481a7035a 0x90c3938b6903ba 0xcf24c4c1dd02ae 0x2a162d387a90e96)) (q (w 0x125c3c0874f0679 0x10a4542838f173b 0x14742f686731696 0x2cc45908b610a32) (w 0x262659e81331312 0x19cc3d583bf0b4d 0x3142f6801d0d5a 0x2d8428c851d1656))))) (q (q (q (q (w 0x2cf45928b9b1706 0x2b842148516950b 0x1ec45c38b4315c3 0x69c5bb8b350ea6) (w 0x243c5464b21873e 0x3240628b219642 0x2a1402c83e30206 0x2cf41d4898909e2)) (q (w 0x73607f80ab039a 0x13940558989160d 0x160c17a498981fe 0x2c3459b8668950b) (w 0x207c408881d05d6 0x2c3624182211296 0x2caa1d4cb3d0751 0x2d2c1438a8b02a6))) (q (q (w 0x199c05485650c22 0x187c17581030cd2 0x2c3440f881100b2 0xea624183a91296) (w 0x252e14386110ccd 0x2044586c61f05d6 0x2e22592cb2f103e 0x2cbe5a5851d0852)) (q (w 0x2e1c3cd86df01ad 0x2c940a98b2b165e 0x16408180a90906 0x1b7c0648b208dbf) (w 0x1641f181030152 0xea457784f1168a 0x26240e680ff0156 0xea61d38b3a839b)))) (q (q (q (w 0x2ca436fc2d70631 0x69407c81531313 0x187c590c1350626 0x1cdc3d48b50964b) (w 0x2cc428c8b610bda 0x12dc1d48b25165f 0x88c07f80ab08d6 0x1c8c3d24b25839a)) (q (w 0x12140604b378aee 0x2d162f686729687 0x19da5bbc90f0751 0x2ddc28c8b838bda) (w 0x2ddc1df867896ef 0x2c942788b2116ef 0x4d407f80ab0c3e 0x14145704b25839a))) (q (q (w 0x1d3431e86750b4e 0x1cdc3b286e70f52 0x2a1e543883c95c3 0x12dc1d48ae10916) (w 0x8b4111848308d6 0x145c1df8b4495c3 0x10a45ca8b370dce 0x2c84312883d1586)) (q (w 0x2b84278839f16ee 0x4d407f80ab164a 0x7360e6822d0446 0x2b86344868d1059) (w 0x2b84418869710cd 0x2c86235889e95c3 0xb2257bc42915ed 0x2da41494b2585c2)))))) (q (q (q (q (q (w 0x2d2412182690e4e 0x20bc3488868968b 0x2e04570cae110ca 0x2da605581cd0442) (w 0xaac5bbcb7904fd 0x2e444828b7e9703 0x18c41864b8795c2 0x145a186cae11722)) (q (w 0x122c5a94b89874e 0x1c36c8b430722 0x40c06280c90d6e 0xc364b2830c9737) (w 0x1a0a4a5c61f1295 0x21845c589658b5a 0x2d325cfc86510d2 0x164c5444b4d8ee6))) (q (q (w 0x2e2c1818b9f0d06 0x2d345868ba190d2 0x120c0a981ad061a 0x189441e430d95c2) (w 0x2e762148b9c969b 0x17d41358af70a35 0x2bde5988b2b16ba 0x1e94164874505c1)) (q (w 0x11b40f08577166e 0x2e6c5468b4b08de 0x6c414682011662 0x10a45a9446f95ee) (w 0x1ab43cf85770a3a 0x3145988b2b151b 0x1e8424b4b5d95ee 0x2d7405e8b4b0aee)))) (q (q (q (w 0x11be598846f071e 0x2cd42bb89730a31 0x2bdc062846f0356 0xc345c38b2b1662) (w 0x2ac07f81cd16d2 0x11be34487fc861b 0x10142f247a19002 0x1f4443085ad0aaa)) (q (w 0x15943d0886510d2 0xd942a14b5d8442 0x2e6e2d6855516d3 0x219443488610a06) (w 0x1e8621487a10a2e 0x2d743d08b59150d 0x1e86241872f0c62 0x2e7a543c5050f89))) (q (q (w 0x1cda5acc869061e 0xfb43b786d51686 0xc4c30f89888dab 0x208426e872e9313) (w 0x2d6436f894a8e5f 0x1cbe5458a870e5e 0x2a1c4c48b8b0f41 0x3e439780a91516)) (q (w 0x3fc24180ab034a 0x55c0a98237039a 0x4d40d681030152 0x2cc4590472f861a) (w 0xcf42bb851c8f43 0x2ec3b7874b0f22 0x1e8427886d507da 0x1b5608180571662))))) (q (q (q (q (w 0x1e8c59a8783172d 0xe3c5ce851d0aee 0x40c02b81ab0daa 0x62a36acb311656) (w 0x1e94387857716c2 0x6c405486b70d56 0x1e8620283828e97 0x2cc459580fd0e95)) (q (w 0x4d411b82230daa 0x1e6c386818a8e97 0x147428d85770a0a 0x1d2c02b801d0362) (w 0x2ac3978b2b1662 0x88c09a81cd01fe 0x1a24558472f861a 0x1b7c13f474b8c52))) (q (q (w 0x2cc4546498982a6 0x11ac5af84f09517 0x1e8c3c18497071e 0x2f400e851d0aee) (w 0x2cc436a80c51516 0xa2c15f89891656 0x2ac0d280f90e5e 0x4d418981cd01fe)) (q (w 0x21b20e6c30d046e 0xf8c5a0430d89ca 0x1ec121809709c6 0x1b643c286c90e56) (w 0x30401a8a870da6 0xc3408180a916a6 0x12340ee81ad02ae 0x1b5631a8a99091e)))) (q (q (q (w 0x62c38a86b501ad 0x7406bc51b0a0a 0x6c408180a916a6 0x1cbe59586351532) (w 0x12dc27883bf0ce5 0x15cc0ef86568f07 0x1cbc0be8b509313 0x1ea412180590362)) (q (w 0x1e0c39887370e4a 0x123c24686d5061a 0x18d44c48a99090e 0x30439886d2861b) (w 0x6b40ab81030152 0x2cbc32983188dab 0xc3409a87830daa 0x2a64243848f091a))) (q (q (w 0xd741e6430d8c6a 0x1adc3af839106bb 0x2a8c5798ab50192 0x2c1c5a282050406) (w 0x123c09984e909ca 0x55c0d381dd090e 0x25c1f187308407 0x193c28885f88dab)) (q (w 0x2a2e4ba86568e5f 0x2a2a546c2711605 0x9bc16e833d0e5e 0x1ec36a8243039e) (w 0x1d3c364872b0e7e 0x1b5c0648035082e 0x3045a986d30db2 0x123c10181030152))))))) (q (q (q (q (q (q (w 0x6b40ee848d090e 0xb6418c403582ae 0x30436986b10407 0x4d411181030152) (w 0x7740d68157006a 0x2a45a94035891a 0x1b56014800e8183 0x1d3e18c86530a39)) (q (w 0x2ac63588749067a 0x15c00e80d70361 0x2cac24680c10006 0x80c55840d7826a) (w 0x40c02b848d091e 0x1d3a06bc13501ae 0x35c57b80c1003a 0x4d4111822d1656))) (q (q (w 0x3fc0e68035091a 0x2c143f840d78156 0x1c9c37681148e9f 0x194c5a482430592) (w 0x80414685ed03c2 0x740d8851b0a3a 0x2ac606280c100ae 0x140c50184dd1501)) (q (w 0x5f4060801d0a36 0x2ac402c81b102e6 0x121c5958af70186 0x25144c44a03891a) (w 0x16941ae49898ae6 0x1e140bd817d0102 0x1c9414987370d96 0x90c3ac82690e4e)))) (q (q (q (w 0x3ec55189af1692 0x4cc27484e51312 0xd406b874f1406 0x7342478487061a) (w 0xd63fc80ab01fe 0x6c2040c0531309 0x78459c40d78036 0x1a1c2d686a481ff)) (q (w 0x15c0da41cd8d02 0x2c0441e430d82ae 0xd418e435d8c62 0x40c01c80c08b4b) (w 0x187c5a640c18366 0x1c9e2d2874e8d97 0x120c3a7cb130fe5 0x261631287f28f0b))) (q (q (w 0x2a443c147858f0a 0x6d24c4c6970eca 0x252c40f49af9616 0x280e5bc8b811726) (w 0x22743fe89891001 0x2043568b790ffe 0x1ffa4c4c0bd0176 0x1c9c3f889890c3e)) (q (w 0x1e14246848b090a 0x169624180ab0b4a 0x2002393c9850e9d 0x1a5c33386330cee) (w 0x2de43ff889d0ffa 0x12344c087ff0c3e 0x120c2d284e50f0a 0x12b422445a58156))))) (q (q (q (q (w 0x69407c89ae8e9f 0x20843148b708f0b 0x1cdc35584b1018a 0x14724c2c0c3095a) (w 0x185c225498982a6 0x2ec3568770935f 0x2a06029805907da 0x2a461ce83a11299)) (q (w 0x2f45408ae70f09 0x13cc27683bd1522 0xd4c3a747858156 0x169401a87848e9f) (w 0x145432a47858e4e 0x10443b2842b08e6 0x6cc05d80390d5a 0x2f45408103036a))) (q (q (w 0xc744174ab1877a 0x13cc2768a911562 0xd405587850c3e 0x2523c2c7270b4a) (w 0x5d403d83ed0106 0x280c36386cf0ee2 0x54c0aa80390d5a 0x40c0da81b30176)) (q (w 0x2ac454080bd0626 0x13cc2768a91077a 0x169401a80ab017a 0x19da367c7850e4e) (w 0x17dc5504771896e 0x29ec28a842b0f0b 0x6d40aa81b302ea 0x2a860808b071407)))) (q (q (q (w 0x29843ff4ab1826a 0x1c9c4c08ab116f2 0x1b3e2d280350d9e 0x26fa393c03515b5) (w 0x13024dfcb85073a 0x130644786590c6e 0x1aac0e78ab50315 0x146c2b9850505ba)) (q (w 0x1cf418681af14ca 0x261414a87ee94c3 0xc4c1868a610352 0x1df4260890500a6) (w 0xfb43b7876d0e1a 0xef41868059137e 0x3042798b7309da 0xa445c844c1861a))) (q (q (w 0x26142588ae1015a 0xfb43b786ab0e6e 0x3f4149470d877a 0x145c28e85f50352) (w 0x26fc029870d0742 0x6a618683bd00b2 0x1f0452e82610f9d 0xf7c0d4881f103a)) (q (w 0x1643658313095a 0x6a440f46cb920a 0x12b436582eb06ba 0x18f433a41a98626) (w 0x6a418680c086bb 0x1c9c27984ed0982 0x3062d280350156 0x6a621983b10951)))))) (q (q (q (q (q (w 0x231a260c5b31271 0x1b2e30f82ef0b06 0x252386c2670505 0x5540ba808300f6) (w 0x1b1402c81b50366 0x1aac35383ed0d9a 0x2aac04080bb0eee 0x2a0454e4095817a)) (q (w 0x13b454883bd012a 0xd405580bd09e6 0x260404ac0c10b4a 0x22542278a708183) (w 0x200426e84551116 0x169455087f30832 0x113e01a8095026a 0x2e1c5d08ad71001))) (q (q (w 0x4d4055844f15c2 0x2aa2227c0c1012a 0x10cc14383b11286 0x225401384190c4a) (w 0x1ef41938455080a 0x9e20c86250d3a 0x1ef420282611645 0x19542b280270ffa)) (q (w 0x9e337864d0c6a 0x1ff43de826115f1 0x138401383278ffe 0x2de2013c133025e) (w 0x280a34ec2d7111e 0x4d458387f30202 0x1a740998027064e 0x1b3c04a80c1089e)))) (q (q (q (w 0x9e01a80ab0b4a 0x187c01ac6891141 0x9e01387f8812b 0x2ae1ce83a110e1) (w 0x3063b087a30ae9 0x1ec42d343278742 0x169624684ec889f 0x1a761978a850bd5)) (q (w 0x146a362c6370cb1 0x8b439046cd82ae 0x6642a246cf8446 0x9c3fa47278b62) (w 0x1df634486ca804f 0xbf459982591489 0xcaa3e7c6910c56 0x150a450c2ab05f6))) (q (q (w 0xd942d684510c26 0x183434349438aaa 0xd9c07b844c930b 0xc1c34049bf8c62) (w 0x2976207842a9407 0xa42530c30503b1 0xbdc5224a81926e 0xbdc5154a9d8d22)) (q (w 0x28ae3488259049a 0x98420281470d39 0xf0c29d469d8d2e 0x2a860be85051512) (w 0x2aa622a841916a9 0x1992558c3970951 0x86c5284ad78c8a 0x2b6e3658acb1272))))) (q (q (q (q (w 0x7644a085830cc9 0x2bde1888a4495cf 0x2be625b84b10ec1 0x2c0625b84b10ec9) (w 0x22ba560c40f1581 0xf9c2794b0381ea 0x96412681d8960f 0x1b2e36582f684b3)) (q (w 0x1142585c6110509 0x1522590c0c306a6 0x207a591c4510c26 0x159c4a64b2b891a) (w 0x106444a494d891a 0x2cce31b8654965f 0x112259ac2db063d 0xd441c24b3986ca))) (q (q (w 0x941bf4b4191f6 0xd441bf4025870e 0x2d0e0be81ae86a3 0x24e45a2c21b0b85) (w 0x30c14a4acb9596 0xe025a8c449169b 0xff6035834507fa 0x2d561b380f70891)) (q (w 0x2c0a5acc421001d 0x16cc4ad4b0384e2 0x1604252888892b7 0x16d4188867e96bb) (w 0x2dc6551831c96bf 0x7625c3caf30639 0x266c5c5c2550492 0x2dd42784b918bca)))) (q (q (q (w 0x2e462d68b9096eb 0x1e8a5c9c03d06b1 0x2e5e2ba833f0ea2 0x2e761df83bb0a6d) (w 0x155c5c84b7596ea 0x2e7e0a982849723 0x2e8605180210141 0xa82119c233063d)) (q (w 0x134c2234ba3831a 0x2e9e0f28158974b 0x14e25cdc6291735 0x18cc2f686870b26) (w 0x12641cc4ba98cb2 0x1ac43cd85749757 0x1c37280d2975b 0x28c010807e800f))) (q (q (w 0xfbc27f40218142 0x8640474baf899e 0x3a10cc127024a 0x1bc0884bb180ca) (w 0xbdc17489ba9767 0x1a6414449bb8d26 0x2ede2568676976b 0x231a5dcc6950cc5)) (q (w 0x12842174bbb83ee 0x2efe2bd8662977b 0x28ae31385ad1455 0x22e2496c2d71259) (w 0x27ca45cc45b01c6 0x15f429249f38082 0xa94020810c9783 0x2f16074844a9787)))))))) (q (q (q (q (q (q (q (w 0x2c7a5e3c0c30881 0x16d451e832b0bbe 0x1a344c345df930e 0x2f2e1f485d89793) (w 0x3a5e6c3e909e5 0x8441324bcf81b2 0x293c17b832c97a3 0x260e097898297a7)) (q (w 0x147e014851f02e1 0x2f56085803f0221 0x149a516c3491459 0x1d2419f4bd793fe) (w 0x25f40b84bd98d4e 0x2f6e09784ec82e3 0xa0a047c08f0255 0xb5c4474bdd8c4a))) (q (q (w 0x15fc0b5852297bf 0x2f8e284852297c3 0x3a506c21b1419 0x11325f2c0eb01e2) (w 0x28b42174be78832 0x177e36585de97d3 0x19ca5f5c2210ba9 0x32c35b4bed8b36)) (q (w 0xf141e64bef818e 0x1a04506895c878b 0xe0a1e6c3070d06 0x29e4194496992d2) (w 0xd1c2164bf1828e 0x117c5f44bf388be 0x19a25fac28517d3 0x10042f54bf78942)))) (q (q (q (w 0x2fee4a0866497f3 0x2ff616d80ff063d 0xa4455a8183152d 0x100427f4a97852a) (w 0x110a600c45917ff 0xadc46c4c03819a 0xa0c13a86d491b3 0x301e21a8c0584fe)) (q (w 0x4aa604c5b50d05 0x2322605c683043a 0x116427b48c988c2 0x101c27e4c0d8802) (w 0x30460b78286981f 0x16e4609c3610a85 0x16b433e4c158c4e 0xb145574c178c4e))) (q (q (w 0x306e1ef84f89833 0x2e4260ec62d16d1 0x13343414b918c4e 0x1a3c48e4c1f8b66) (w 0x308e12f88ee9843 0x22d2612c1430221 0xadc13f48b58c5a 0xd1c2194c2782ca)) (q (w 0x30ae26886829853 0x16cc616c4df0d05 0xd460128350985f 0x186c32082ed0cc9) (w 0x14244984c318b12 0x28d630e8a349867 0x24aa61ac13509d9 0xec4219492b8282))))) (q (q (q (q (w 0x6a42184c378862 0x30e611b831c8353 0x112a61dc14909fd 0x163261ec4470092) (w 0xdb42244c3f8766 0x15ec291436d81e6 0x1136023844c9883 0x2d1633e8b450d01)) (q (w 0x21b2621c0cd0205 0x18846144c45896a 0x2b7e30e8ade9853 0xa52623c41908aa) (w 0xbd41944c4982e6 0x313615c82889897 0x2efa5edc48317b5 0x132c4654bbf8c36))) (q (q (w 0xfe41a18380989f 0x314e2ca88c498a3 0x10ba62ac4d109f9 0x5142804c57868e) (w 0x224c485839898b3 0x2b5e2bd8ad69217 0x1e9a62dc20d0bcd 0x314448547a780de)) (q (w 0x242e03280e706ce 0x2452628c41d1851 0x1a6447449158986 0x27c630d89f091d3) (w 0xebc216860f0cc5 0x152a62ec61d0756 0x258262fc62d06ca 0x134461d496185b6)))) (q (q (q (w 0x31860fd858e9877 0x22d2631c2390bad 0x1e43ce4c658842 0x31a61f885e898cf) (w 0xe1a56dc68915b5 0x118c62b4c6b86c2 0x31be246842a98db 0x23d2638c41f0895)) (q (w 0x13542254c73826e 0x184c29044d5883e 0x31de200838898eb 0xaa2072c0e51785) (w 0x1a544704bc3861e 0x15ec344866298f3 0x265a63dc61b0c82 0x1a2c44449978c56))) (q (q (w 0x6541524c7d8942 0x3206312828498ff 0x320e13886230509 0x432642c079021d) (w 0x13342604c6798ce 0x321e388818a8983 0xa0a5e1c62b1785 0x5946414c89855a)) (q (w 0x1ac1c04c8b855a 0xe4c1fa895a80d7 0x221c149495b8d1e 0x112c1b88b58991b) (w 0xa025acc62d0892 0x2352647c16504e6 0x18bc15048d5848a 0x324e20684429923)))))) (q (q (q (q (q (w 0xe4264ac6270a85 0x254264bc3a708d6 0x189c2a549518c5e 0x81c0c34c998b5a) (w 0x28a264dc5370a76 0x52c51c4a2987e6 0x12344bd4a398d26 0x7c40fe80a0993b)) (q (w 0x126c20f8914993f 0xb3e167811a922b 0x32861f783f90731 0x328e06688870521) (w 0x198c0fd82cb03b1 0x38414f4ca58cce 0x18a420f8ba4994f 0x1e42318110974b))) (q (q (w 0x32ae03a81069953 0x32b6074845b0891 0x170a460c49f1181 0x110a10ec21d07b6) (w 0x32be0688293007a 0x1792492c4b51249 0x18944d84cb18756 0x2cbe22a8b2e9967)) (q (w 0x225265ac30b053d 0x12b42204cb788c6 0x6644e54cb98d0e 0x32ee3ac87aa9397) (w 0xa1265ec8bb0881 0x16343324cbf8c2e 0x11546144cc18946 0x189c4c34cc38832)))) (q (q (q (w 0xb5c3354cc58b5a 0x120c664c565198f 0x332e27985d9063e 0x333611e83e9026e) (w 0x11425b4c50916d1 0x195a667c6870c1e 0x50c6254cd18aea 0x188c1718c8e9897)) (q (w 0xbdc4e74c8f856e 0x273e5e98a4f12ee 0x10d25e9c5930ba5 0x33563108cd3868e) (w 0x1522634c5b318d1 0x148266bc19706d2 0x119446d4cd9875e 0x269623289a491b7))) (q (q (w 0x41a66dc0e1020d 0x134427d4cdd80f2 0x45c05c4cdf828a 0x33861e88500822f) (w 0x17e2671c4b509d9 0xe7c24b4ce58c76 0x30d625a8c34892f 0x339e200845f0a01)) (q (w 0x1e0c1dd85ef128d 0x272e31789ca99d3 0x17aa632c0dd18c9 0x22d2675c58107fe) (w 0x116462748b588ba 0x30c63468c30989f 0x3142662c6891989 0x11746324c5188c6))))) (q (q (q (q (w 0x294e1568a5298cb 0x31725f9c62117e5 0x186c56b4c5d875a 0x1e9e23287a695af) (w 0x21fa474c61f11d1 0x117c3cc487f893a 0x1ede32087b68f33 0x2daa4a1c6291285)) (q (w 0x11744854b6b8922 0x1e4e34687929217 0x29b24f4c2ab13d1 0x18ac5ab4a6d8bf6) (w 0x2b2e3148aca96af 0x2792468c5fb11a1 0x1a444e749e58c3e 0x1b2e34886ca939f))) (q (q (w 0x297a603c625180d 0x187c5734a5f8c0a 0x2ac61c98ab095cf 0xf32676c2351669) (w 0x189c0e643cd8c56 0x177e34885de839b 0x152a5fac97d17e9 0x2a422a3c5470c0e)) (q (w 0xe7c5b9454b873e 0x2ae24880aa9523 0x177a56dc62915b5 0x18945fa45df8c3e) (w 0x2fd60ae8b8e96e7 0x33be242848b0721 0x6ba678c0f51021 0x14c0d84cf395e6)))) (q (q (q (w 0x1a2c49c4cf582fe 0x303e3478c0e99ef 0x19a212dc25b0bd5 0x31c2214cf98766) (w 0x100427e4cfb882a 0x2cfe3158b3e99fb 0x14e267fc2c3051d 0x3406102897392e6)) (q (w 0x19a2546c2fb1519 0xe62681c58305de 0x13da682c49b0946 0x21a2683c40108be) (w 0x34263f4881f144e 0x24ea685c0c70881 0x10fc0638d0d86aa 0x1e1c25f4d0f90de))) (q (q (w 0xddc2184d118e6e 0x12242154d13886a 0x345635b8bd90722 0x33c68bc26b0525) (w 0x12444b7842a9a33 0x347610385aa9a37 0x347e35386d3017d 0x56a690c2bb19b9)) (q (w 0x3346464d2383ba 0x18940b88c809a4b 0x349e26b839882e3 0x185c65b4d2989be) (w 0x245a695c2b91966 0x16ec34349178572 0x34be06f81069a5b 0x276a698c18f037d))))))) (q (q (q (q (q (q (w 0x6ec0884945928a 0x1e40e34d338646 0x34ce15c84631a66 0x18c46a8d3103b1) (w 0xba41718275001e 0xae4312827f050a 0x6dc6124d319a56 0x34d669884630572)) (q (w 0x9d4007814317a9 0x34ac15c86250506 0x6f46124d2b88c6 0x34c469a8d2b1a66) (w 0x13ea612c2b908c6 0x34468f4ce199c2 0x1142695c0cd019e 0x175a698c6290992))) (q (q (w 0x2fb2699c201040e 0x6544f64bed8bde 0x7842bc42b18562 0x1d8a69ac5d30bae) (w 0x9c4644447188e2 0x322616d86588ec7 0x112269bc1310465 0x2d6269cc0470096)) (q (w 0x2e00584cb01da 0x26e631683651371 0x19ca035c34900d5 0x19d269dc63b0972) (w 0x1d7c1ad4d3d9102 0x12e425d86e69a7f 0x350e3458b3e9a83 0x35162ff86130869)))) (q (q (q (w 0x351e278839f09d9 0x125e24b87390f01 0x30ce4218c331089 0x1aea5b4c55116d1) (w 0x1c440c34d498d4e 0x22fc1e54d4b8e3a 0x14e26a6c3130fae 0x5f46a7c2930bea)) (q (w 0x18c4077844a9aa3 0xec467c4d538842 0x19a432184a699f3 0x23945e44d558cca) (w 0x355e1578a1091cb 0x356605b847f0235 0x356e398877f0925 0x35760fd81f1065d))) (q (q (w 0x174a5d9c2b91765 0x357e2cd8673077a 0x1d926b0c0a91a3d 0x169a6b1c4b3095e) (w 0xabc5054d65840a 0x35a618386869acf 0x10ba63fc62f18fd 0x32ca6b5c34908c6)) (q (w 0x189421a4d6d855a 0x35c62a785449adf 0x30146b9c6171495 0x35d63128bd50506) (w 0x35de2a2804b0a85 0x35e63b2875906b5 0x24ea6bdc17d0365 0x4cc5e64d7d81a2))))) (q (q (q (q (w 0x35fe09984f2979b 0x34926c0c56f0dcd 0x1640d94d8382fa 0x2f2e2b38bca9b0b) (w 0x4aa6c3c6270cfd 0x151a6c4c045008e 0x10545a94d8b86a6 0x363e35b8d3e9b1b)) (q (w 0x364614985f71805 0x1da42fc4d93819a 0x365e06784409b2b 0x2a026ccc6271791) (w 0x5c2540c4b5019a 0xa3a0b8c271055e 0x2b3c6014d9b926e 0xad46534acf819a))) (q (q (w 0x367613882a0994f 0x288c6cfc43d0529 0x368e00d81589b43 0x36960f181e90a31) (w 0xa3a6d3c075070d 0x1b9a5a7c17d169e 0x369a6d4c2d905b6 0x1aac4694da788ba)) (q (w 0x352402d48d384d6 0xd5c06889c89a93 0x36ae0f1831e9393 0x5646d6c7050e39) (w 0x18dc24486549b5f 0x5f46d08d829b63 0x36d607184489b67 0x36de2fd860b0501)))) (q (q (q (w 0x366a6dcc4ad1b35 0x36ee0be8b4f1b3e 0x1b9a226c04b0899 0x18d432b4dbd8b32) (w 0x3706071810a9b7f 0x12d44af4dc3828a 0x3716134828e92bf 0x326a6e3c48914b9)) (q (w 0x1414543843d019a 0x55c19d851a9937 0x372e1ab8a229b93 0x18745894dcd82fe) (w 0x26ae22c89aa9627 0x2fb61dd8bed087d 0x19526e7c5cb1189 0x100c27c4dd18922))) (q (q (w 0x1c740bd86ac9ba7 0x375e11c83169bab 0x19526ecc0cd10dd 0x21ba6edc63708d6) (w 0x121c5414ddd81f6 0xa9a6efc4ed09e2 0x77c3734de1855a 0xb6c11a83169bc7)) (q (w 0x1ce43c084949bcb 0xcc0188d908f03 0x1c643874d91819a 0x37a61cf85d89bcf) (w 0x6224d0c0f51341 0x18c44d04de79bce 0x16544e888789343 0x37ae5438c9293a3)))))) (q (q (q (q (q (w 0x23ba6f6c40d1a35 0x17b429c4def8d26 0x37ce2ca89b31be3 0x1b9a6fac17d1a31) (w 0x123c5834df7895e 0x37e60c289c8960f 0x30e26fdc1e90bb1 0x186c2914c39826e)) (q (w 0x37fe01e81b29bfb 0x175a700c35b0066 0x23d2701c3c7077a 0xec6b048f58262) (w 0x1034437843f1c0b 0x38040548c929c0f 0x1d9436e8759017e 0x55c0da4e098722))) (q (q (w 0x13446a14e0b8026 0x38366bc84429a87 0x110a707c01f0369 0x384e4378e118782) (w 0x29ba70ac0d10d6d 0x3ec18e4e178d16 0x36ae6d5815a9c33 0x386e0d981af0202)) (q (w 0xe8464b8bd90855 0x386c29a85d70baa 0xd5c35986b70e12 0x386443784431c06) (w 0x8e405d80bd081a 0x1adc1ab84429c37 0x15b42ec4e1d97de 0x11ac52e4e1f8156)))) (q (q (q (w 0x38863a98391067e 0xd5c0d9802f1925 0xb0c18b4e2382fe 0x325c28b4e258e6a) (w 0x11cc3b283370856 0x386443784430782 0x1ab471285f9081a 0x2f42068e1d0d66)) (q (w 0x325e2828e230176 0x10aa163c2c708e9 0x200223ac3371712 0x214a5c4c7ef1786) (w 0x16a2712c85516ae 0x69c4de8a230786 0x1e943d8857716c2 0x12e45ca4e2795e6))) (q (q (w 0x26f42cf87210722 0x389c2bb8b61034e 0x8b470e86b30f4a 0x384a713cdcd0446) (w 0x12243b2831901f6 0x1ab43908b1905b2 0x2ec05e840d0d66 0x343c1aa8b6e9c27)) (q (w 0x2dbe2068e1d0722 0x37aa687c3c3116d 0x10042334deb86ae 0x205a714c3850706) (w 0xf043984e259c4a 0x303e2688c0e9c57 0x8b41118e131c4d 0x373423a8c970472))))) (q (q (q (q (w 0x2ec05e840d0a0a 0x110c0298dfe992f 0x38026ffcbef0d6e 0x103443784430782) (w 0x10346ff875f1c32 0x1a0a713c0bb017a 0x1344716c30f0d1e 0x38be40f88690b5a)) (q (w 0x2004718c30f1989 0x38be3fd8e2f0fde 0x214c42a8e31109d 0x1c745ca8e2f102e) (w 0x38ce6b2835c9c63 0x38bc7124e358976 0x389471a871c9c4b 0x1ab43d88e31095a))) (q (q (w 0x172405d80bd0d6e 0x1c72717c223045a 0x19d2718c7ab1c66 0xe446b284750bda) (w 0x11d439b4e338f62 0x169c16487a90bea 0x1c8c08a835d0c7a 0x12e408ace330de6)) (q (w 0x12b41e083151c4a 0x14c43784430206 0x2ec2068e2f0196 0x389c111822d0b92) (w 0x8b40658e129c4b 0x12243624e138446 0x45608a8d108d8b 0x14c08183150d8a)))) (q (q (q (w 0x21bc22183c11b1e 0x10347128b6b1c26 0x8b42e480bb017a 0x389a709ce270446) (w 0x267e64b8e13133e 0x13b41dd84850ec9 0x1034278843f1a8e 0x33bc2a584f29c27)) (q (w 0x1ab470984b31ac6 0x152e09a80cb17de 0x40c25980531b1d 0x10342a5886f0886) (w 0x2f44cf8c97026a 0x15cc32b454b8176 0x152e2a587ec933f 0x24ee0be8d191275))) (q (q (w 0x2ec05e83c11b1d 0x38960bd8294992f 0x10346018db3192e 0x1fb46d9c0cd10de) (w 0x2c9c28d454b8a96 0x1cd2593c42908da 0x1fc2163c5f1058e 0x389e40087ef1346)) (q (w 0x2c9c16385f90c76 0x21bc061861f15d6 0xb1c2fc4b27881a 0x2c9c3ff84890c6e) (w 0x372423a86b316de 0x31c2a5840d0a0a 0x20b2163c86f0196 0x190404a866b15f6)))))))))) (q (q (q (q (w 0x20c2593c61f1062 0x38be41388111a86 0x207c417862f1519 0x22dc7134a8d90c2) (w 0x6d4100818a9c67 0x2e3c3f74e358362 0x3e430f8aeb1652 0x1c3c71a81530a96)) (q (w 0x3f406380bd0d56 0x2e3e43780cb058e 0x2a346c783c31c65 0x32c16380bd171e) (w 0x21bc21f80c3018e 0x1fba163c54b081a 0x2bac7178a8d957e 0x1b144174abf8c3e))) (q (q (w 0x21a4349832c971f 0x2002717cb79112e 0x214a719c2ab13da 0x1fbc15586591c5e) (w 0xb0c55f8b8f15a2 0x11cc25c85f90e6a 0x2dbc35984af08d6 0x37346e484750176)) (q (w 0xb1c2a5840d0a0a 0x110c0618e26957f 0x2e3e01e81b096df 0x38be06580530886) (w 0x110c38780fd1c69 0x10347178c970d56 0x263264bc0bb017a 0x196c2fc82c304de)))) (q (q (q (w 0x11cc21585150a26 0x169c1ae498d88d6 0x4fc54c823b0e42 0x1fc271bc1550c6a) (w 0x2df43f74e398a96 0x125471b81029c77 0x37fc3bf87a9035a 0x1cdc3b086ff17de)) (q (w 0x12e425d83910e62 0x2e065c0881e9c6f 0x2ec05e840d1c6d 0x14540894e37992e) (w 0x325c2068e370856 0xf045b74e3796d6 0x2dac71b8b6f9a22 0x54c71d8b81131a))) (q (q (w 0x103405d8c9702aa 0x195431c82dc9c6f 0xe4428a87450cba 0x38dc24684b30856) (w 0x38ec5c08b6b131a 0x325c0a981551c72 0x10341638abf0176 0xb1e3f68db30a96)) (q (w 0x152e175869913c9 0x2e224c6c77f0929 0x33424f2c7ef04e2 0x1b9c3cd8abf8c72) (w 0x5c0c4890e62 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1992356458997280194564),(5,1040455223477985427),(16,62871669684270893737582734),(18,1044953874766020741),(19,1026874047126118425),(26,9408979022454189686972),(53,7969952820925654245509),(64,247720521641435143),(71,549707644132965457773498335366),(74,1148557009375428796),(82,1787959290313760772),(85,68725181653069),(87,155037179535383),(96,33853944789827131569438764),(107,22542538571781),(114,74356907728502485467472007),(127,68725651152941),(137,69827377856604),(138,686634336996225828361648847588654983769202202581152399378),(139,945858738031607955),(145,9408708756992618053774),(184,8412674664948774936708),(212,76171329655755786063356114),(230,631425591586592153365460287678),(232,220455974060076),(257,68723839295520),(268,67102983767830900373586054),(270,131957436235919),(281,292766964148076561),(300,132504104681649),(301,77380144848956864553394321),(311,1751932144508624914),(317,76473634987712128386293907),(319,12617973924),(324,1153060605781278880),(335,855785096552431766),(339,1107989974287310998),(344,9408879915220948369577),(345,833201119059836952),(355,756660268574613529),(359,119859586490514),(360,9076897086833086128283),(361,192970331111500),(378,12953575596),(379,140200686117036),(387,140200551833772),(390,454889953395154949),(403,33853944789827131770781740),(424,70126110225840185393381574),(430,8523726907),(438,999917878962151559),(456,224306412503116),(468,37480832969669508069965873),(482,38387453479846891496267846),(485,77380144655278989490192553),(486,77380661294714143680905388),(510,972890232742617221),(520,3136320334185749331972),(523,14351972260597132320786),(535,120960776315076),(539,77380587588826834210062549),(548,999917878962077846),(550,9076770979996205637767),(551,15053047628335000698926),(567,141304359002224),(568,14757823148216879308818),(570,454917444139106381),(572,74357940935342691024781490),(573,121508518387858),(587,37480131907821365780660300),(608,77380661434359820882550991),(618,1108005919353659542),(631,1004356049392238624),(643,213861857525859),(655,1049447026616762533),(658,1062977070777794724),(661,30239925592105),(675,1071984270166769830),(677,1139534415548391608),(699,13429788193594314162225),(700,37480722248671019093557292),(712,633901471333153050184327233708),(722,563003286044188704),(751,9408979023553701093560),(753,9445818464106941358256),(799,14905536733288342437946),(820,1153060608667254972),(822,1098984424568406169),(833,1153061708313116862),(834,113260906021007),(846,9335137996363531780241),(851,213856219611140),(852,9408965512754617868478),(853,216055242866692),(854,218254266122244),(855,9445602263833211363488),(856,213858904293420),(857,222652312633348),(858,3318039),(859,224851335888900),(860,115459056910483),(863,3252489),(864,3318025),(865,3350793),(866,68725584339004),(868,3285261),(869,1148557009375207615),(870,454917442997919749),(871,1819489987478298665),(872,3350799),(874,108312969494662),(875,3252501),(877,3318037),(878,3350805),(879,12684107808),(881,3252503),(883,3320765255823988736044),(884,3350807),(885,3186971),(886,3219739),(888,3318043),(889,3350811),(894,3318049),(895,3350817),(897,3219749),(898,3252517),(899,3285285),(901,3350821),(902,134153036562483),(904,3252519),(905,3285287),(907,3350823),(908,216057927548972),(909,1787960941527588882),(910,217707194990636),(911,1801471740409700370),(912,222105241501740),(913,224854020571180),(915,74357830281905344559374511),(917,3285297),(919,37782953708079925550268453),(920,213861052039244),(921,1769946543018106898),(922,1819486138919182354),(923,216060075294796),(924,220458121805900),(926,3219773),(930,3350845),(931,106115154387079),(933,1148557009375387838),(934,3252549),(935,972895727079120967),(936,3318085),(938,3187015),(940,3252551),(941,3285319),(942,3318087),(944,222657145061452),(945,134153036554409),(946,217709342736460),(947,15052948535398095282194),(948,218259904036963),(949,224307217989731),(952,69827176439887),(953,1004420927289540672),(954,3318097),(956,216060880781411),(957,222108194734179),(958,140204713058477),(960,4575224926977527496780),(961,572024229395554336),(962,45633423810585),(965,3318111),(966,1153060605177241773),(968,3219821),(969,9408978994412280684709),(970,604183958513249628683049336892),(971,117111210000518),(972,139103322153094),(974,9003038029852318171273),(976,8892375587506359509128),(979,1085493419378417797),(982,8560329705973257527462),(985,8560329705973257527465),(986,633901773896676373164203933900),(987,140204578439352),(988,8892344072204706979976),(994,56631425687559),(999,1148550411030372535),(1077,463924093772251215),(1078,8523849822),(1079,51682885672982),(1080,563009333223923780),(1081,8523595859),(1082,8523332619641111781512),(1083,9408812373322977894598),(1084,69827176570983),(1085,1153061708313116883),(1086,1139531666501050578),(1087,139102919524565),(1088,8254840854),(1089,123710025089228),(1090,15101321420),(1091,51682885394454),(1092,9445881522748330311893),(1093,9408839395470833500310),(1094,1148536666665402521),(1095,69827377725500),(1096,10268893316),(1097,123709488226454),(1098,118761551708293),(1099,1134995625105686592),(1100,101715093749800),(1101,60480052568134),(1102,9408979022452780179644),(1103,4649007398023202455628),(1104,1153027620096893104),(1105,140204712886465),(1106,9408852908468805836960),(1107,1148557008301686957),(1108,140200551858348),(1109,119307280056404),(1110,119307280056406),(1111,1148519072331612310),(1112,1049444273005002792),(1113,9076843046387410722982),(1114,1040449725516685462),(1115,69827377872990),(1116,1108009217821393049),(1117,69826371108947),(1118,118210855846020),(1119,101709120864280),(1120,9003024536647971258573),(1121,977386682524106816),(1122,8523849838),(1123,9445881522748867313852),(1124,1013430876733325465),(1125,122060287959175),(1126,9408979022453115945148),(1127,102266259710117),(1128,16577429688),(1129,25993934493259411985842180),(1130,106115355779241),(1131,120960776315085),(1132,9445818439364976648352),(1133,9445818456959310102681),(1134,14563876960),(1135,5132068673494926788620288161873952),(1136,9445872508951536042172),(1137,1148550412171165868),(1138,77078356160951919358492861),(1139,134153036562579),(1140,1139548159779504321),(1141,1153060609606779073),(1142,9445881489759491457184),(1143,9445881489759491457177),(1144,250093509938992619872183500836),(1145,1148541612990840974),(1146,62126769250321),(1147,77380587606836832189685934),(1148,101715093667880),(1149,1044953874564694152),(1150,105015844151461),(1151,9445872508950931939516),(1152,7010591510958125162646),(1153,9297843613625530097688),(1154,14429986999),(1155,56631627382820),(1156,90718903599145),(1157,1031448024155627655),(1158,1013428677844189334),(1159,8523620443),(1160,77380587593335931865440464),(1161,950360688727212182),(1162,1139534415481462938),(1163,106113140965512),(1164,77380587521269540660576461),(1165,9408668240540568174742),(1166,9445881507353825247385),(1167,69826572509278),(1168,572019281996062790),(1169,9445881518900643610814),(1170,69825498636310),(1171,7932928714643804045462),(1172,100615582834820),(1173,118757524684945),(1174,121508719468666),(1175,508942496047562769),(1176,1044961022799683748),(1177,74357940935341591244529842),(1178,201766424133708),(1179,8523595827),(1180,9445881522749001547998),(1181,2089311044680208033113542966165508),(1182,2140029502323630850052),(1183,623995533130310267332200071364),(1184,16980091054),(1185,9408924972110560551062),(1186,4612194984565687156772),(1187,572010484829143110),(1188,76473561146694288360972484),(1189,1153060607593250980),(1190,4612194980717128228932),(1191,1108019661101260950),(1192,75566866777478066511241399),(1193,74355948497810652302508182),(1194,9445872510600199241915),(1195,8855464076159572877366),(1196,633898146676441616215547707565),(1197,77078319244940828349309135),(1198,140204578291884),(1199,4685909891719534927897),(1200,563017031214440493),(1201,97311141625888),(1202,9445881516150925017278),(1203,508960090515308561),(1204,70125003331081981381017632),(1205,184665178586136593),(1206,201764276387884),(1207,563017029805252677),(1208,1098981675520942244),(1209,60480052191270),(1210,67627213692996),(1211,12953559214),(1212,68725651431484),(1213,563000536661000252),(1214,134152768077997),(1215,134153035472933),(1216,105559626096665),(1217,122606351818844),(1218,9408947493957323702462),(1219,9445881522749001547966),(1220,90716957876292),(1221,75318694191126),(1222,14315231900335205990476),(1223,391851654179504150),(1224,8560320698775009263749),(1225,47833453846550),(1226,563017031214735452),(1227,1148555359906676919),(1228,75566940623001156706558099),(1229,1148553160883421371),(1230,8523260544995784310824),(1231,563017030409093165),(1232,1013431976379195575),(1233,140200686051478),(1234,1013411082570825881),(1235,83018967040070),(1236,9298257997024627982514),(1237,1013430876867526816),(1238,10805059644),(1239,9076798002144061317270),(1240,1098979476094918789),(1241,572024230469492830),(1242,5192891141994123632034088530215056),(1243,74357239914028594649227462),(1244,1040455223679320279),(1245,9408852893623721066656),(1246,60480052568102),(1247,972895731106373767),(1248,9076694401758298259591),(1249,12617973797),(1250,1144046262788087982),(1251,38387490413869084560539692),(1252,463918594066268167),(1253,8781695141208258961583),(1254,69521019982603231002017926),(1255,1148550409084141728),(1256,69826572509254),(1257,9445746396616225038496),(1258,9445872500154570481824),(1259,9445818439364976771232),(1260,9445746394417134698656),(1261,563017031214735420),(1262,633899656173292975843179880608),(1263,1153027620096901265),(1264,9408979023553701462238),(1265,138005085388984),(1266,91269532467254),(1267,77380587354615454934646852),(1268,1153054008711504032),(1269,131398552535110),(1270,9408708773487305965734),(1271,105014636109975),(1272,9445872513900143747260),(1273,9076843046387410083975),(1274,14966317181),(1275,572025879736934494),(1276,846777892263993412),(1277,124807187726500),(1278,9408884439714182512806),(1279,15235219620),(1280,9408852906269715513494),(1281,77380661420849020725026988),(1282,132504104706225),(1283,288263915149049900),(1284,1135012671898640556),(1285,125906430869637),(1286,9076874545743393079471),(1287,9445881522745175900343),(1288,1107986675685253270),(1289,9335183005970855198870),(1290,1040435979876753558),(1291,8560329700476370092167),(1292,9408852906269715611798),(1293,572019282331623472),(1294,12348530725),(1295,9408965512753543889007),(1296,1148519072331563158),(1297,56631627399206),(1298,508960089911697440),(1299,17114259609),(1300,1071978770998018193),(1301,1148550411634352305),(1302,959375034069352613),(1303,9298239956233342033961),(1304,8855473062466562695209),(1305,9445746381770670342316),(1306,1139534415280120018),(1307,9003096603039176081613),(1308,1148541614467588280),(1309,9445746396616224669791),(1310,139101174472878),(1311,9076870068535266418886),(1312,9076838540037124833391),(1313,869295895434543254),(1314,77380661402831873436532908),(1315,3689754181594427990020),(1316,37783101318059662709923844),(1317,118761551708356),(1318,9445881516150925017260),(1319,9445818439364708245664),(1320,9445881518899099713708),(1321,139100503220357),(1322,77380144799411771899838671),(1323,990910679572594820),(1324,508929300297359377),(1325,1098999269653364805),(1326,50583642480708),(1327,1130530513351917695),(1328,105015642800300),(1329,1747442840008957956),(1330,563009333827960868),(1331,463924642386993193),(1332,1080994217999302821),(1333,1080994217999442085),(1334,77380587620358628872519864),(1335,9445881522749001416894),(1336,118207634522244),(1337,463926291654434857),(1338,558479892791279660),(1339,134153036587192),(1340,106115355779217),(1341,4612172457768974139436),(1342,4685981958111746252841),(1343,1842002487587225644),(1344,572010484828921881),(1345,1837530776884428881),(1346,1139543212782264511),(1347,56631627014151),(1348,495452590638030889),(1349,563009333827764284),(1350,134153372139574),(1351,77380587633871627382005948),(1352,68726255394893),(1353,77380587606819235909320797),(1354,14429642884),(1355,31131869195096938275454980),(1356,69827176046639),(1357,508942496047636512),(1358,9408947495606255362220),(1359,141304224292990),(1360,463926292258414633),(1361,30239858483222),(1362,27808430148951558582222852),(1363,15089819488501457166344),(1364,127008492937429),(1365,15089819488502061203481),(1366,1080994217999442092),(1367,549493036112371767),(1368,138553499295951),(1369,3691167763),(1370,3691192339),(1371,85233771693742297719390226),(1372,4501496501875354673202),(1373,14610082545395875258407),(1374,5192923331761572848961158693486764),(1375,901258131664140871547417485356),(1376,53332421550148),(1377,572010485097603104),(1378,727939572700668332718904606726),(1379,119861197504711),(1380,1153061709319692478),(1381,633902378470248625024578281678),(1382,563012082607079492),(1383,47833453879321),(1384,106115690905654),(1385,16980598910),(1386,9445872510600199241854),(1387,9445872508951535780027),(1388,140204712845505),(1389,1148557009375445207),(1390,563003285440167968),(1391,1139529467276443853),(1392,1157494381789184064),(1393,4575211414528975290444),(1394,572025879736918076),(1395,9445872513900143394990),(1396,8254840870),(1397,16980090944),(1398,14430036070),(1399,69825296998447),(1400,15089684372816524361732),(1401,56631627227183),(1402,9408979023552426025150),(1403,77380661402831873436410028),(1404,1824027674583752780),(1405,130299712094288),(1406,972895730905170070),(1407,9445881489759759892640),(1408,1783495277937418316),(1409,140202162454711),(1410,14429986870),(1411,563003284902903825),(1412,53330676416537),(1413,138005085356196),(1414,1153060607593291940),(1415,549493036112388155),(1416,9335151500565344125054),(1417,139102986625237),(1418,4612194980717128228900),(1419,9408974517205159870566),(1420,68725651284027),(1421,161079661477892),(1422,9408965508355497582782),(1423,9408979022453853921468),(1424,9076798001593969074199),(1425,609136625549340423124380074134),(1426,782415586030062204040893530138),(1427,626464157882877694014594351168),(1428,9002875902464084967576),(1429,9297978721614351212598),(1430,4132476041012858945552),(1431,14430150789),(1432,55531578957860),(1433,68726725247067),(1434,562985690770808864),(1435,307042983687456031321362907180),(1436,1040453574210543766),(1437,37480832969667857997201457),(1438,69822679752751),(1439,1153061709319749815),(1440,70126110225840184721735812),(1441,463901001410486308),(1442,633902378359595187678180262094),(1443,167679415926828),(1444,33852284393686771224117264),(1445,59380406231045),(1446,10133889062),(1447,56629546901545),(1448,8191327264457340936230),(1449,46180696375300),(1450,999917878961954951),(1451,1148557009375445175),(1452,8523395679932774531204),(1453,179771359150084),(1454,9445881522748665798861),(1455,9445881521099734130863),(1456,59380540940324),(1457,968378385771675814),(1458,9408979020803647135934),(1459,139104261480615),(1460,1108016365720871127),(1461,68726255427661),(1462,118209782145156),(1463,2555821323262962288069097571221558),(1464,292764215503224854),(1465,8302025742197657583784),(1466,463924644199129120),(1467,106115221454972),(1468,12953559164),(1469,139104597057719),(1470,16980123831),(1471,77379185420048368298098742),(1472,20771459311631038019889377604188618796),(1473,8523636830),(1474,1459212464192790532),(1475,463926291318824992),(1476,801732003204415542),(1477,132503634845865),(1478,59380540940356),(1479,319778115947659271),(1480,77077913394052658443714729),(1481,1468220762757849127),(1482,8523595835),(1483,33853944789819434383802372),(1484,307037240588845604125068541956),(1485,1148550411634622679),(1486,56631426162767),(1487,134152768077861),(1488,7674638256168252850309),(1489,74355948497810652570968233),(1490,1148538315999994054),(1491,1315111017260556292),(1492,5172623582532897679568312717508646),(1493,1013431426489106636),(1494,33853944789819433645621292),(1495,1153045214162182304),(1496,84122438541444),(1497,972883633122779269),(1498,1139534413736378528),(1499,14966317178),(1500,76473782561672966145056988),(1501,77380661434358717813727397),(1502,1139534415280120004),(1503,9445872513900143747292),(1504,8892375604549394137252),(1505,1148518522240155798),(1506,74357129233564152391721113),(1507,83019436843090),(1508,9408979023553499766974),(1509,4612194980717127925777),(1510,508960090381033489),(1511,84122774061188),(1512,8855513613009849483408),(1513,131399223705680),(1514,972878685320454279),(1515,9003056068991047368868),(1516,3689691126247949647876),(1517,121506840191070),(1518,117110606332082),(1519,103912372674652),(1520,9003096603039176081581),(1521,9003074085041173471396),(1522,12282159236),(1523,9076770979996407218326),(1524,8302025742196852195493),(1525,97314363261036),(1526,4685981953163004616783),(1527,1842020078028251140),(1528,7121298999747664085137),(1529,1031448024491663570),(1530,1139516820879155369),(1531,9445872506202488479932),(1532,9445818463007429894320),(1533,9445872513900345131182),(1534,563000535318634528),(1535,9445818456959444779168),(1536,9445818456959444770976),(1537,391858252256043033),(1538,1098986623591710854),(1539,8117526774614171517062),(1540,9445881516150320775343),(1541,77380661294717441678770326),(1542,9445818456959444811991),(1543,9408924968811890999441),(1544,1099004215777706117),(1545,9076870068535266394319),(1546,1148545463832297679),(1547,9445881521099398504670),(1548,441397847553171511),(1549,8302034753247350358097),(1550,1071984270166999255),(1551,9445881516150522241214),(1552,9408924968811622957209),(1553,77380661380287484470304921),(1554,117110941753497),(1555,125907034931369),(1556,125908578640082),(1557,1153061708313141438),(1558,1153061708312993982),(1559,1153061708514320574),(1560,1148557008569901229),(1561,70125593703468927250366550),(1562,4685909894469454929945),(1563,1098997070630109389),(1564,53330676359185),(1565,9445881507353825247377),(1566,9076798002144061571207),(1567,1080994217999245484),(1568,76473561187228334476247204),(1569,391843406298685448),(1570,69827377766487),(1571,139102651064525),(1572,11207630870),(1573,7121289990348714901657),(1574,1153060605781082265),(1575,15101255815),(1576,125908376821907),(1577,69827377897575),(1578,9445881507354093682848),(1579,125908847100117),(1580,9445746396616225063065),(1581,77380144857966262831538351),(1582,9445872495206566863053),(1583,1071984270166909094),(1584,1135039063399170237),(1585,508967236401635369),(1586,127008022667411),(1587,73752887684668677741027478),(1588,9445881516150992003248),(1589,8560329700476370673800),(1590,125908847075481),(1591,563003285440184388),(1592,9076798003793396162710),(1593,62128917061649),(1594,9003074085041039106244),(1595,8892375602351109079176),(1596,9335137994716412084412),(1597,1148557009375502556),(1598,1148557009039925461),(1599,8523224525002509721750),(1600,117110337847460),(1601,125906430910628),(1602,7969822195093433688214),(1603,14647174191377277050886),(1604,563017029805154349),(1605,15369429161),(1606,423386197419933718),(1607,125907034923177),(1608,8523251547150365376678),(1609,47834460635158),(1610,9408911461862038323398),(1612,9408924972660920205478),(1613,727939876666328871027303718935),(1614,563003285440069692),(1615,8744693534779314937998),(1616,15101280465),(1617,51682885427225),(1618,77380587633871626241040558),(1619,855784545857093785),(1620,959367887042379929),(1621,828750302635278481),(1622,8302034750497363517593),(1623,391858251249369095),(1624,72846562344937562689806512),(1625,959367887646433413),(1626,828762948495523990),(1627,117112082473093),(1628,631424986976139899957829845014),(1629,3006791),(1630,572017632124526614),(1631,134154580066468),(1632,42540427933790804778689814218281549996),(1633,15369691349),(1634,1148557009375518910),(1635,9335178535360133824573),(1636,9335178535359059173437),(1637,5132068673492159704942290835734560),(1638,76473782561602588071436305),(1639,631423777755100336306609701014),(1641,1099004217925476562),(1642,125908847075538),(1643,9076843046387410346119),(1644,73753035317191154398240964),(1645,828762947488784520),(1646,828755250907390102),(1647,9445881507354093748377),(1648,9445746396616225054880),(1649,572010485164728352),(1650,572011034853392434),(1651,9445818456959310536864),(1652,4685909891720273322016),(1653,77380587593332632860598448),(1654,563012080190726176),(1655,1837521980522930254),(1656,968379483134885942),(1657,3800484168587807080484),(1658,463893304023654407),(1659,9408979023553500029150),(1660,1153060606586691772),(1661,47833453633555),(1662,9445818456959444811936),(1663,33539064520742),(1664,463901001477644326),(1665,1153060609002799277),(1666,139103322218702),(1667,9445818456959444811989),(1668,1134976383651856408),(1669,423386199231766547),(1670,255042852133805447216663412740),(1671,572025878461669447),(1672,4649011904371877331020),(1673,1098999269653364935),(1674,2535548814157015163209898149330948),(1675,30239120080915),(1676,47832447107091),(1677,563017029335531597),(1678,13503584176538181550119),(1679,13195347542020),(1680,92919471218838),(1681,1315106070062211076),(1682,423386197419933721),(1683,140202699505868),(1684,17114587340),(1685,47832446984196),(1686,77078245480481981489201327),(1687,828750302635163783),(1688,9408852905719624155286),(1689,62127776063527),(1690,307043285955912527111399260236),(1691,292766964148019217),(1692,999917878961823879),(1693,69826371084375),(1694,69826370789398),(1695,1837524728295251974),(1696,38386900045993434027507756),(1697,140204712927415),(1698,124809335447748),(1699,53332622811168),(1700,885524789128048197636),(1701,17531416839961858464342022),(1702,633898145016045481901508853784),(1703,495452587550883862),(1704,495452587550908438),(1705,999917878961954963),(1706,633901773675279406685503455420),(1707,1107986125392388246),(1708,14161494171),(1709,3542193746401240399948),(1710,9445800424966601416864),(1711,572024230469533775),(1712,13195683086340),(1713,1783478785128718412),(1714,13503521126143398363185),(1715,1031424931928416389),(1716,77078245480485829779841196),(1717,120960574496901),(1718,959367337890619525),(1719,120960574963908),(1720,74357830308926942525276326),(1721,118761551593651),(1722,7969952809929598566553),(1723,9076870068535266394247),(1724,3763541157889266212870),(1725,463901001410486280),(1726,222855504085979446974875844612),(1727,436899746758729745),(1728,309519165997544756920166334510),(1729,3800452665381587591193),(1730,216195324652494865),(1731,9445881521099197178046),(1732,999903582089379975),(1733,1071984270166507591),(1734,391859352639684612),(1735,3763487110841554223108),(1736,391843405828792327),(1737,391851654179504153),(1738,14647264289761727758386),(1739,423386199232012307),(1740,9408979019154983493822),(1741,69825297047590),(1742,1107989974287311014),(1743,427889798121185318),(1744,3800484194979173294118),(1745,160531650773029),(1746,55531914371117),(1747,8560257638483614703761),(1748,37782252628212986168188974),(1749,88255274473443038205313028),(1750,161082346160172),(1751,2140029502325107499012),(1752,68726725238869),(1754,999917878962077849),(1755,135802304004260),(1756,122604069773350),(1757,572013783363805225),(1758,279808000370424894123485380652),(1759,69827377856572),(1760,972895729361354905),(1761,1013428677844074649),(1762,3959873574),(1763,68725584339012),(1764,454917444138770437),(1765,463926292795146247),(1766,463926292795170823),(1767,572025879736983633),(1768,563017030879060045),(1769,8302034753247350358161),(1770,143617668984422448746939432964),(1771,62126769537065),(1772,423386199433338905),(1773,68726725271643),(1774,423386199433158681),(1775,15053106176229332729888),(1776,1107989974220087446),(1777,27203708975711765798461486),(1778,68727060570157),(1779,30829748429675369062522886),(1780,508966137762521136),(1781,463926292795531271),(1782,563017029469773901),(1783,9408852893623251239065),(1784,67627347927078),(1785,572019281996005414),(1786,463918594066292755),(1787,240189082819664412155060797484),(1788,56630687752199),(1789,508950742452011053),(1790,9335115478367811158180),(1791,1012661249297499906464179961860),(1792,12027736546106338050089),(1793,62128782958640),(1794,39034273587204),(1795,423386199433084932),(1796,16949482578549265417219049435001192452),(1797,55528558764037),(1798,252566972055261712116812529670),(1799,310774765319159813),(1800,427889798859579414),(1801,14610258207224705490976),(1802,15089828495700107870212),(1803,9408979023552627589310),(1804,35737349333015),(1805,279805582408091693471548907545),(1806,123616465476733266517180420),(1807,563012081533165616),(1808,123314123377395616809844740),(1809,3800421139084214607879),(1810,30239321407495),(1811,82471828324406),(1812,596757224529252276527007203464),(1813,1751952487889862727),(1814,9408924975959052632247),(1815,3210102786537310855175),(1816,980486898641324024753576853548),(1817,869295345343185022),(1818,88859811120683203371794438),(1821,16980123702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195a64bc2711785 0x72c0c54cd18c72 0x38d4691815b0366 0x2e543678e189b67) (w 0x38de06380cb0d66 0x27926d5cd231b55 0x38dc6d581b102e6 0x3f435987090fe2)) (q (w 0x30c16380bd01f6 0x21bc06580c7019a 0x207c1558a4293cb 0xe940898e269487) (w 0x1ffc68a84910856 0x1c246d983551c76 0x3f435586b30e1e 0x32c4f28313017a))) (q (q (w 0x10fc06180cd018e 0x2796163840d10de 0x17e26d5c0c717b1 0x14c6161835d0a62) (w 0x26363988b811319 0x20c25c0c0af0591 0x2afa64bc811192e 0x1b3c1168abf85b2)) (q (w 0x5cc64b8e1b1c32 0x12541e384bb0a7a 0x1adc0618d631c42 0x1a9c3bf87a30d5a) (w 0x1c3c35987091b66 0x32c05e80bb0d56 0x10f407e846b019a 0x18f42988318892b)))) (q (q (q (w 0x386469186cf0362 0x122c298c4bf0fe2 0x279423584950716 0x36cc206878701f6) (w 0x1aac38786b30e12 0x32c05e80fd0176 0x36aa24ac2c7019a 0x3ec2984e1b8196)) (q (w 0x1acc3848db30f0e 0x32c07e86ab0e1e 0xe341ce84f3019a 0x12542158e1b0716) (w 0x2f44f282c7081a 0x389a24ac0fb0176 0xc4c23583910976 0x14c46d5842a8a63))) (q (q (w 0x32c06680c3081a 0x36ae71d87fe8a63 0x124408983a50855 0xe2c20684bf1b56) (w 0xe742794db3871a 0xe2c6d98cef0856 0x1adc3c384950a62 0x2794163840d0d56)) (q (w 0x32c06680bb017a 0x348c717449581f6 0x14c63858dff0d6e 0x19d26d9c16f001d) (w 0x1b3c0d8863d0a6a 0xc5a6ffc7091a46 0x37fc0da815b03c6 0xf043598d8f0e12))))) (q (q (q (q (w 0x8e43828e309bff 0x38040ee82231a46 0xf046ff83571c5e 0x37fe298875f0886) (w 0xd7418c852f161d 0x363c18e86cf0c7a 0x37fc02981010d66 0x1e3c25f87f1161f)) (q (w 0xb1c05e80bb0a62 0x103424a84430782 0xf0467789e508d6 0x125429889e50886) (w 0x103416380bd0176 0xa540bd8d8e9bff 0x2b4c5df4e1b9b76 0x12fc1c68e209c6f))) (q (q (w 0x110c1e08b0e9c73 0x38e420680bd0176 0x14c43c784430782 0x2c3e20680bd0176) (w 0x103422183c11c35 0x279458787f09c37 0x1a1a587c2c7092a 0x2d5c320882d17a6)) (q (w 0x77c0da4bd38c56 0x38e631c82dd03c6 0x2f4c4178d1b0cba 0x10ac1d2839d095a) (w 0x38ee08084f297a7 0xd5c7178d231c01 0x1cec3a086a70e0e 0x2f4a3a0c5310ebe)))) (q (q (q (w 0x348c0d84bd3861e 0x363c384817d1af6 0x99c5cf4e3d8d66 0xafc71e8caf1c5e) (w 0x38ec3a08bd31022 0x20c43118391073a 0x14c422183c11052 0xb1c05e80bb092a)) (q (w 0x12d42068dff0856 0x3e458789e5095e 0x13cc1ce833e973f 0x1d4c5878b9f026a) (w 0xb1c05e80bb0a62 0x2c3e2068dff0856 0x1fe4546c6231519 0x14c41c8849116f2))) (q (q (w 0x38ba5cfc46b081a 0xa524bfccaf12fe 0x25fc6c78bd382fa 0x2de43fc862312ff) (w 0x11ac5cf83910922 0x103429884430782 0x2a325cfc0bd0176 0x1fe4311897f16f2)) (q (w 0x12fc089897f96f2 0xf0419f838d074a 0x14c43c787530886 0x2ec5cf840d0856) (w 0x348c0d94a8d817a 0x3fc53d4b9f8362 0x110a6ffc5d9044e 0x40471c497f92fe)))))) (q (q (q (q (q (w 0x25fc27986550cba 0xcfc3a0839d074a 0xc4c29887530886 0x2c3c5468cef0856) (w 0x125422183c10a62 0x10344f280bd0176 0xa52163c7ed058e 0x14c669e84958a6a)) (q (w 0x1aac6c78787097e 0x1acc39a47418782 0x18d46f6839092ff 0x13ca4f2c4b90976) (w 0xb6c4cf4a8d826a 0x514232810a933f 0x51434a88da961f 0x16ec18889869c5f))) (q (q (w 0xb1c3ea49878c4e 0x2d840d389bc9c73 0x8e459d85a9034f 0x38f61578a209c77) (w 0x38fe2aa840106fd 0x337a720ce3d0fdd 0x337e46188310d16 0x53440088dd1149)) (q (w 0x17e2452c7d50fee 0x11b469d835b0a5e 0x156c2f5446d871e 0x52c3574e438af6) (w 0x19cc3f285930a9a 0x16243f381d91366 0x18cc322866911c2 0x23a434c86050c1a)))) (q (q (q (w 0x103421f835305d6 0x391651388168d5f 0x246a66fccdf105d 0x19045df491b855e) (w 0x392637180d29c8f 0x3262725c6b501a5 0xb644c64e4d8aa2 0x33424c6c4890dce)) (q (w 0x2afc38c4e4f85b2 0x1a6419947918f22 0x37bc4344abf85d6 0x37be15c814d157e) (w 0x37bc42988a310a9 0x200434988ec9ca3 0x27f2476c2b9029a 0x1b9a4fec5510a12))) (q (q (w 0x1c72729c35502f2 0x1ebc71d4c87990e 0x38ee11187611af2 0x3906400877d1c81) (w 0x390472aca271039 0x18fc16283169c83 0x20bc5758b268c7f 0x383e00b8e0e964f)) (q (w 0x395e3f78a271001 0x391e3448e470ff1 0x27f642c89fd10bd 0x35e2726ce4d10c1) (w 0x228c4004e598786 0x39763f88e5b8ffe 0x76272fc19d0a91 0xa8c179c2f305f2))))) (q (q (q (q (w 0x252c2b289889cc3 0x4c06b49898cd2 0x4c00d81b481af 0x8b44b68d649cc7) (w 0x81c7038e630472 0x36ec33c8d9b0786 0x39965ca840d087e 0x399e3f482af103d)) (q (w 0x2a47318e4b0d9d 0x2e5473280070076 0xec05482c70fe2 0x392e437840d087e) (w 0x207c43482711235 0x1ff40a28c0e9237 0x1f5440087f70f7a 0x39962aa8c98981f))) (q (q (w 0x398c11b8239181d 0x1fc4734c4831c0e 0x3902725c2c71c96 0x8e440087d50186) (w 0x390448d87e89c83 0x26243f1491b8186 0xbac3f086af0d32 0x19e4520884e8d5f)) (q (w 0xa0c34c860b0c2a 0x5f435782b913ce 0x187c1758b7d0fde 0x5cc206843f06a6) (w 0x1abc43687fe8d5f 0x381c009801b0362 0x392c2148483058e 0xae40a68bb48d5f)))) (q (q (q (w 0x279e5be87d9102e 0x2afa112c2250e39 0x2ec2520c2b9029a 0x50c625810702d2) (w 0xae4141827504fe 0x38120b4c61f05d6 0x21bc215843f003a 0x39061638e05881a)) (q (w 0x18ec1c846af8d5e 0x392e33c86770786 0xe62530c30b14c1 0x2646a44e6b8936) (w 0x77c0f38099836a 0x1c4c4358e3483cf 0x34c37086e50e6e 0x6c2158ac10916))) (q (q (w 0xec7038013003a 0x21bc054840d087e 0x8c43d78d649cdb 0xf0c31e87230ec2) (w 0x122c33c86771c96 0x10ac5608aef02fa 0x7400d8e630362 0xb1c7368e070026)) (q (w 0x1abe357840d087e 0x153c2d685091929 0x21346a1885c9c97 0xffc1cc4e6d9032) (w 0x39c63bd85f89cdf 0x39ce11882270e39 0x39d624884890ec9 0x1492112c22f0449))))))) (q (q (q (q (q (q (w 0x6c2117c57b0ab6 0x1c7411282011a92 0x283c1414e778d5a 0x90a73cc2af04e2) (w 0x2a40034e7b812e 0x25c2e982429cfb 0x6ba0d6c1ad0a22 0x337c3ed45119576)) (q (w 0x6ac73d4abb904e 0x134452640998132 0x6ae42e885910ae 0x9a414682090e39) (w 0x209c0b4885299bf 0x17c432a41698fc2 0x3a061638e069cff 0xb1c73488a50fe1))) (q (q (w 0x3a0400e842b0906 0x27f2452c40d0d5e 0x216a4fec8011c8e 0x27f443488651c9a) (w 0x5cc1a9891b02fa 0x6d40d8843f0472 0x21bc70380130036 0x120c35782c7081a)) (q (w 0x120c72e88a5091a 0x390435788a5091a 0x246e5be88208d5f 0x13c24fece6510c1) (w 0x2bc16482e1062a 0x1e6c3d286eb0e8a 0x2cec2bb8b370776 0x2c92170c1e10402)))) (q (q (q (w 0x1bb439e8719015e 0x174427881390dee 0x17b417082390476 0x6c410081e10bea) (w 0x6c7058dc91696 0x12142458e070026 0x21bc35788a5058e 0x20aa170c40d087e)) (q (w 0x2cde418882d1cca 0x381a720c2b904fd 0xb1c170842b0676 0x3812170c40d0d5e) (w 0xb1c17086af891a 0x246c43442e1914a 0x18ac1838a6e914b 0x2efc331881d0b12))) (q (q (w 0x214248dc61b0c82 0x236a703c68b0d12 0x2d5c42c48db8d1e 0x11bc48d4e479032) (w 0x1140d0446f9c8e 0x24e416588e29237 0x14840f98607148a 0x15ec30d855b045e)) (q (w 0x1a240f9c64113e2 0x5142328bfe948b 0x2e3e0198b8e97ff 0x110c01c802f0361) (w 0x8dc09d4b8f971e 0x1a5c4134e478632 0xe942ec4e4d8d2a 0x37a272eca47073a))))) (q (q (q (q (w 0x1fba6f4c781074e 0x11ac6f44e659a86 0x1a6442a4de99c06 0x1a3434588269cd3) (w 0x3a0473488309d03 0x1a0431387fa9cd3 0x11cc2fc4e818c82 0x14242d68d709d07)) (q (w 0xbf43404d718c4e 0x34c2214e858c56 0x4ec18c4e878782 0x3a2e39086fd1d13) (w 0x17e42ba87690f3d 0x88c745863919a2 0x14f60be853c8f3f 0x284a389c7131c69))) (q (q (w 0x8e46f44a1381c2 0x19c42ca8e7099a3 0xcfc3a887089ce3 0x110c0178039173e) (w 0x291c3a8c0010782 0x8e46654e8b8002 0x25f44948a209997 0x399c31182711416)) (q (w 0x1fa442d881f10d2 0x1fbc5ab87fc9d1b 0x1f82747ce8d1002 0x39967328e459c8a) (w 0x3846418909020d 0x208442a82af028a 0x3a3c11c8e650fd6 0x242674684ad1cda)))) (q (q (q (w 0x20443ed8e791061 0x2424734861f13ce 0x398c72e49099d1a 0x39746f4842a9cbb) (w 0x745234e658472 0x39e65ff87fc9cdb 0x156c746c60d0a41 0x1f8c3f3857b177e)) (q (w 0x3a3e19a861f1cf2 0x2fea748c4ad1cf1 0x178429085b70c1a 0xe642bd855b0802) (w 0x126c74887e30fce 0xcd430f84ad1d1e 0x12e425d8e6d0736 0x253c303852097f7))) (q (q (w 0xabc2bd80e10ab6 0x3a3e3f0884d10a2 0x2fee19a861f17f6 0x1f6440b8bff1039) (w 0x2c3a5fdc4ad17f6 0x2ffe1578b0f81c2 0x187c74786950fce 0x1a5440e4e8f866a)) (q (w 0x2fee5fd8e8f102e 0xb5c18f82370f75 0x33f463c812f0292 0x120c73c87e30fce) (w 0x284a67ec40d0856 0x21441578bbf1a06 0x12b467e87e1109a 0x1fbc206842b0906)))))) (q (q (q (q (q (w 0x1fdc34a87fc9427 0x39944848bfb1426 0x242425d84b9081a 0x514461810a9213) (w 0x1f6c41382af01c2 0x242648489e71022 0x207c4298e67161d 0xb1c4848a138fd2)) (q (w 0x39543f3490985c2 0x39725fdcb57161f 0x12b44008bfb0472 0x1fbc25784b50966) (w 0x1904665846e97f7 0x120c27184e51002 0x12b42068bfb0856 0x20c2237c61f096a))) (q (q (w 0x2df45fdc7db144e 0x50c346832c9997 0x208415c8ad105d6 0x11bc66587d91022) (w 0x242425a8d09096a 0x33da237c2e1058e 0x217c4a086270b76 0x198c0fd81ab177e)) (q (w 0x6ae30f86410cce 0x6ac4268bbf10a1 0x14820d5c6411c0e 0x33c55949098a9e) (w 0x20a42bd882c9567 0x332e30f88eb0cc6 0x1adc00f80170361 0x290441640179a32)))) (q (q (q (w 0x332c72687e710a2 0xcb410789769483 0x394415c830311e6 0x2194631882f0d26) (w 0xf1c22188db0186 0x21a468883c1077a 0x347a479c853028a 0x363a665c2391cc6)) (q (w 0x5346264cfd803a 0x39a43f588551062 0x5344dd832c9c0f 0x35c44324e4d8572) (w 0x39560198b9e9ca3 0x39542214e5d82f6 0x1c0c35580d102f6 0x399611c85d89cab))) (q (q (w 0x1d54733c17d06b5 0x1c2c3a48e5d002e 0x3a3e1c68e21067e 0x34ac2214e91803a) (w 0xb842068e911d27 0x399c2214e91803a 0x1d6c00280cf1a32 0x12fc3c387891caa)) (q (w 0x74170840d1d22 0x110c0548bd89d23 0x3a561c583c10ea2 0x11bc206801d1d22) (w 0x6ac4004e9185c2 0x12b421e8cd117a6 0x8dc6074e978906 0x33443c38e551cc6))))) (q (q (q (q (w 0x2a42358483097e 0x10342158e970886 0x21547178866981f 0x14f463181ab0fd6) (w 0x3a5c60783bd078e 0x1034748842b0906 0xb1c170846f095a 0x303e5598e1a8357)) (q (w 0x1c6270dc01d1a56 0x347c3d48e63045a 0x5ec0ba8ccb0b4e 0xa4414a8d3d04d2) (w 0x29d437d8e889c5f 0x1da42fc863d03a2 0x8b411b828d1c62 0x6c73181b10446))) (q (q (w 0x3446658d2b0026 0x12ec5598dbb1c5e 0x3a3c25f46fb881a 0x38c62068e550f0e) (w 0x34640b985510a91 0x216c31385091c62 0x1d02744c35310d2 0x5f41ab8d191d1e)) (q (w 0x3a2621e8e8910c2 0x21940a9854f0a4d 0xa343678ccb035e 0x1dac28485f904d2) (w 0x2a442d862310c2 0x12fc1c6833e9997 0x395435b87870ea6 0x3a2422180a901a2)))) (q (q (q (w 0x7437d81ab081a 0x3a2616382e108de 0x16b466586330cf9 0x1adc35986270d1e) (w 0x318c054886110ca 0xf1c3a884430a7a 0x3a241c583c1077a 0x12b42068335003a)) (q (w 0x1bec0d5886910a6 0x332e16382e108de 0x120c66888db10c9 0x21a40a28ccb0856) (w 0x1bec0d587e910a6 0xb1c170846f081a 0x745598e308357 0x3a5400e840d1d26))) (q (q (w 0x242237dc01d081a 0x7745a448db8a12 0x9a43828aa3044a 0x32bc5c78e5d1c02) (w 0x103472a875719fa 0x1d741ad4225803a 0x12ec55982249213 0x1c147394ccb887a)) (q (w 0x32bc72e8e0104d2 0x395467e8cd18eae 0x2acc718c01d081a 0x1bee37d84bb1996) (w 0x12b474083030fe1 0xb1c1708e071cd2 0x332e0d2864d0356 0x332c0be8d9f169d)))))))) (q (q (q (q (q (q (q (w 0x694170864d08de 0x1d1459287229997 0x17e4378876b015e 0x174c11886711ce2) (w 0x1f9c15c882c8de3 0x1fe43088c790506 0xa340b486f11482 0x398c0d8822102ea)) (q (w 0xe9c1cf80130036 0x187c3c08d2b15d6 0xb1c0d584430186 0xb8466584bb0972) (w 0x1934237842b0906 0x2aba0b4c40d034a 0x1d7439087790c7a 0xd6c55182310eae))) (q (q (w 0x363a378c0011cc6 0x1bc63788e5519a2 0x1d743d785a71a79 0x4731835b1546) (w 0x2a8c0ee871c8ebb 0x397470082690e0a 0x363c3ab8caf171e 0x12ec378875d1caa)) (q (w 0x5a421e840d1996 0x694170864d08de 0x694326846f1566 0x7437d8e9282d3) (w 0x6ac237840d02d2 0x5a60d282e10c9a 0x2724378c0d71a3d 0x5a437dc17d1a32)))) (q (q (q (w 0x694326846f058e 0x1d7600e8d1e82d3 0x8923bcc1a5058e 0x1de406884431c62) (w 0x12cc326846f081a 0x2acc0d282e102d2 0x8960d2864d08de 0xb1c68c89c91a3d)) (q (w 0x1934237801d02fa 0x219a112c225034a 0x1fe44518ae11c6e 0x1de63268b271a6a) (w 0x290668c80d7017d 0x29040be8d1d0ef1 0x1d8439887af0da6 0x10ac24184e30916))) (q (q (w 0x11bc163840d044a 0x12bc25a84b30c9a 0x8960d282e102d2 0x1d743bcc0d11c49) (w 0x694326846f058e 0x694326846f1566 0x3064367831c964b 0x122c3b0877b0632)) (q (w 0x1034592842b09ca 0x5a411284af0966 0x694170864d08de 0xb1c326846f0df6) (w 0x273c49f4169834a 0x188c19a839b0aa2 0x2acc35b42258a12 0xe447458b25803a))))) (q (q (q (q (w 0x89263cc4af0966 0x218443482b90286 0x8963f4885b105e 0x34ac5928d3f0885) (w 0x8946f685f1195e 0x12cc0b482c7081a 0x740d282e1096a 0x694170840d18f2)) (q (w 0x3fc0f18ac4844b 0x1cf438b82dd0396 0x110c1ad87570ebe 0x1c1c0ad41cb9ac2) (w 0x2fc0f1873d8db2 0x18e40e58005171e 0x39b41d28ded0cba 0xb1c206822508de))) (q (q (w 0x69417084af0966 0x2c3a0e5c01d0852 0x7940ad4225939e 0x72c63787fe958b) (w 0x1c7a0e5c169081a 0x1c1c28385f90586 0x376c3628ac50e02 0x742378e6d08e6)) (q (w 0xb843a88b8f000a 0x17e238fc40d034a 0xcfc05687490a0e 0x103473684731a2a) (w 0x740d2846f05c2 0x39f470845078e3e 0x74170871f0a0e 0x141e20681a5058e)))) (q (q (q (w 0x110c01c802f173d 0x2e3c6918e010e3f 0x31e61ad8442961f 0x1c0c3ad8b0f1cfa) (w 0x44c25f87870f12 0x141c1c5838d074a 0x11bc17082c7081a 0x141e00e8429034a)) (q (w 0x332e15582b90fb1 0x141a668c97704fe 0xf0438f4d3f8396 0x1b4c36c87310e0e) (w 0x1c7e0028001017e 0x110c6cfc3c11af1 0x1ad47434e079cfa 0x38d438787150e6e))) (q (q (w 0x381c00180130036 0x11ac24886b58e3e 0x10342378d3f0856 0x34fe0d282e1058e) (w 0x3447458e8f0885 0x381e0d282e1081a 0xf047038ab31a3d 0xb842068d2b0886)) (q (w 0x7469f81a5058e 0xcb42dd89769c0f 0x384634983030d06 0x1c0c3ad8b0f1649) (w 0x12fc3c387890f1e 0x2f3c085475b803a 0x11945d98b0f97aa 0x20bc42988970572)))))) (q (q (q (q (q (w 0xe943ad81130fd2 0x1034703838b071a 0x5a40d282c705c2 0x1d6e2148d3f0396) (w 0x21344278d7110a1 0xcc41088976964b 0x1a4c15c814d1c9a 0x21a415c8e109c0f)) (q (w 0x20bc4308853112e 0x12b468884910faa 0x8c46b24e3188d6 0x9a47318d410cea) (w 0x1ebc55985f91a3e 0x1d843b4817b02ea 0x124473a86dd1482 0xb1c20689e50c6a))) (q (q (w 0x38de0d282e108d6 0xb841638e310ffe 0x10ac0e58169034a 0x38c62068d3f0eb6) (w 0x13e4084837b0a91 0x51428486270aa2 0x209c418882b1186 0x2c921bdc7db1052)) (q (w 0x1f92476c80111da 0x1fac3f187e71ae2 0x2e0439148ed91da 0x194c2fc876b0de6) (w 0x23b411885d30c9e 0x5cc0ba828d06f6 0x34ac73180d70442 0x120c0e584ad058e)))) (q (q (q (w 0x12ec1e3842b08d6 0x110c06183bd0eb6 0x6941708e310782 0x1fa21bdc40d1a7e) (w 0xe2c25d837b11e6 0x72c0b482c71c62 0x1d6c215846b0906 0x72e0d282e1081a)) (q (w 0x2fa1bdc639155d 0x1c1c691475b8152 0x347c36c8b8f1c46 0x694163840d017e) (w 0x54c11081ae8e0f 0x38ca3b5c27f0652 0x1dac410817304e2 0x1fc45688ccb044a))) (q (q (w 0x4bc16b87071bea 0xe942798dff0cba 0x31bc00e8e6d073a 0x72c163840d091a) (w 0xb8425784b50966 0x1bec2374225834a 0x72c0d282c7044a 0x1bee5fd8810844b)) (q (w 0x1dae0a1814b0fc1 0xf043a88e7d0885 0x1f3c42847518716 0x5343fb48ed902e) (w 0x2c967038682955f 0x1f543498aaf1376 0x1fc466588010fee 0x1ff434d89e89703))))) (q (q (q (q (w 0x1fdc62987ef17f7 0xb1c5c087f10ed6 0x72c0d282e1095a 0xb1c3784b81844a) (w 0x5f468c89c9034a 0x442378cb810396 0x1c045cf804f08ca 0x346406b89c90d4e)) (q (w 0x214c44b817d0572 0x1bc423787e9105e 0x69416381cb044a 0x391442a41cb82d2) (w 0x1bc646e810a844b 0x1d544e4c1791c01 0x110c35e86bb0e32 0x6bc0da8e7d00b6))) (q (q (w 0x27240d946bd971e 0x14054805b0886 0x1ac436086db017e 0x56c38087090eaa) (w 0x4dc16d83150d7a 0xe741d284f30cba 0x12bc25982c71cda 0x6942468b1905c2)) (q (w 0x1034637801d0396 0x1b066fa87068d7b 0x2acc14a817b0eb9 0x31bc00e86bd1a56) (w 0x1af60d282c7081a 0x1c640ad8179035d 0x1c0c367865d05b6 0x34443c3878b074a)))) (q (q (q (w 0x1af41708507097e 0x72c215801d1632 0x2fa381c40d034a 0x1cf60028b8f0e7a) (w 0x1c8c5628223035d 0x17e471085330e16 0x2a40568c890886 0x1c1c1c684731bb6)) (q (w 0x1af417085070e06 0x72c215801d1632 0x743a8840d034a 0xb84163840d0856) (w 0xf046884507834a 0x10346b087038886 0xb8423586bd058e 0x1b823a8c491034a))) (q (q (w 0xf0422180d30f22 0x88c1168239131a 0x1c7c3a880031cc6 0x1034283846b0922) (w 0x72c0d282c705c2 0x3a0c25f45078d7a 0x74438e87890ed2 0x347c0568d1902ea)) (q (w 0x34ac22183c10e7a 0x19741d28d1083a3 0x1af40e882db0d8a 0x110c1e086c11632) (w 0xb1c215801d1a56 0xb8420681cb0a0e 0x34ac38141d1834a 0x11ac28386bd081a))))))) (q (q (q (q (q (q (w 0x74424881a505c2 0x19446ca871c8dc3 0x110c146879f05b2 0x8e40be898d0782) (w 0x35c111822d046e 0x74424886e11cc6 0x69416382e1081a 0x74628386bd0396)) (q (w 0x110c2fc852f1189 0x1c7c3838d61015a 0x12e431a8ded0d6a 0xb8416381d1081a) (w 0x8e44c6428d834a 0xa347318223045a 0x1af42068e6d0856 0x37b417084bb0972))) (q (q (w 0x6940e581d10c6a 0x36ec71b842a851b 0x74425d828d1c36 0x7460d282e1081a) (w 0x12cc2068e6d0855 0x7440d582e1095e 0x3252146c1cb034a 0x399443285510b5a)) (q (w 0x1424146839d074a 0x1b04221886106a6 0x1034215801d1a56 0x12d4434885b08de) (w 0x69417081cb0356 0x3942146c1d102d2 0x5f468e88611a6a 0x1ebc434885b02e6)))) (q (q (q (w 0x33bc36e8a410ec2 0x12bc14684e30916 0x11bc0d584b3096a 0xb840b481cb03a2) (w 0x110a0b4c1a5058e 0x19720d5c1b3005e 0x159c53281cb943a 0x209c476885483a3)) (q (w 0x11be2d6881c851b 0x1b9a283cda505b9 0x15cc328ce5319e6 0x18e4283865d0a2a) (w 0x110c6bc85050bf2 0x2fc00280a9015a 0x358c1c886d70e8a 0x12bc637833b066e))) (q (q (w 0xb84163840d0966 0x33ca35ac169034a 0x19446bc46bd9ca6 0x2e3c6b084430782) (w 0x197431c85150ae6 0xb1c17086c50cb2 0x10ac19d8b6b034a 0x141a328c169081a)) (q (w 0x2b468f46c18c72 0x14542878b8f0bf2 0x1952362c4731bb6 0x144c28a87430d82) (w 0x39f405f8b8f0db6 0x34441e084430152 0xb8416386510d8a 0xcec5b586b5034a))))) (q (q (q (q (w 0x1ad60b4840d0856 0x143c05f80ad0bf1 0x18d44f281130dba 0x1034215833b0d6a) (w 0x5a40d282c705c2 0x1b062358d108d6b 0x1ec09e81cf1cf5 0x1b2439586f904de)) (q (w 0x1b4c36c86d70e5e 0xbc05f8b8f0366 0x110c0548e7d0072 0x1b041e083bd0792) (w 0x1c62137c5670ae6 0x1c3c360c6ed156e 0x17d428282011c6a 0x6c7058dc901ae))) (q (q (w 0x9bc00180010026 0x1034545864f0ae6 0x123424882e108d6 0x10a40d282c702d2) (w 0x2a438140038d6a 0xb84235840d0403 0x69435a848d0922 0xe401781b284df)) (q (w 0x110c0e781ad0dc3 0xf1c03d82dd027a 0x1be41e083bd0792 0x1cc4364872b0e86) (w 0x1b4c36c86db0dae 0x55413780bf1a3e 0x194c5a585170a3a 0xb84235840d0006)))) (q (q (q (w 0xb1c0b4848d0922 0xe35a8429034a 0x2a640d782071189 0x14146bc41ad8c6a) (w 0x2a405684430bf2 0x38d2137c635000a 0x4c00d8dc90a0a 0x9bc364c0bf0002)) (q (w 0x12ec4f287170dba 0xb84235840d0006 0x69416381690922 0x1af439040038d6a) (w 0x193c2b985f904da 0x2ae2137c5050a32 0x30e402d46b58c9e 0x1c8c00281790366))) (q (q (w 0x1b3c16d80bf1c12 0xcec32886bf0dae 0x358c1c887611632 0x12cc257848d18de) (w 0x2dac16382e1081a 0x6aa02dc1a502d2 0x1ac436783c102ee 0x347c36986db0e62)) (q (w 0x2ae40894177817e 0x5dc05682010c6a 0x194419d82db0d8a 0xb1c206842b1632) (w 0x6940b48b6b05c2 0x1cbc28b417980b6 0x8020d5c50504de 0x1c44364420188d6)))))) (q (q (q (q (q (w 0x1c4c37246518dae 0x2e3c68f80d30026 0xb6472381b281a7 0x347c0bb8039005e) (w 0x226c069801b02aa 0x39d41e083c70886 0x103410086510df2 0x16c0b48b6b058e)) (q (w 0xb84001817908d6 0x9bc6bc4039834a 0x195a02dc0050ec2 0x110c05886b51b52) (w 0x16e31a81ad00b6 0x9b405889c71c19 0x55428985f90cea 0x12ec31a840d00b6))) (q (q (w 0xb84235816916d6 0x35e202dc005034a 0x2a405684430356 0x1d84206800500b6) (w 0x11ac0b48b6b0976 0xc170803902f2 0x12ec3b28651034a 0xb840bc846b0072)) (q (w 0xc0b48b6b058e 0xe65598003834a 0x34ac01c8e251a3d 0xb1c206842b0676) (w 0xe60b48003034a 0x3464221817d1b3d 0x2dac2068005019e 0xb8423581690006)))) (q (q (q (w 0x39dc66f405b834a 0x143c2b986b506f6 0x26467f40b18d5a 0x79c16e807b039e) (w 0x1ca436385d30cae 0x14642f686ad0e7e 0xf1c221813d0162 0x39d41e083bd0792)) (q (w 0x10345c786ad0df2 0x12340018b6b05c2 0xe402d81a5058e 0x195a03dc1690676) (w 0x141c0ba828f0be2 0x16c356873f0e3a 0x14540aa833b0072 0x5a403d851306f6))) (q (q (w 0xc3bc840d0006 0xb84206811480f7 0x2660b48b6b034a 0x1bf4058c13d012d) (w 0x90a069c7211692 0x1bac39586f50162 0x34c16480af0dde 0xf041de83c90886)) (q (w 0x382c06b81750132 0x141468f80130032 0x15cc2b386530bea 0x147428d8b8f0c9e) (w 0xb84235848d058e 0x1ec01c805b034a 0x1ee0b48003081a 0x2fc2218e2b0da5))))) (q (q (q (q (w 0x16c03d801b1a56 0xb84206803908d6 0xc5b581a5058e 0x39dc288407b82d2) (w 0x143c2b9837b0133 0x1ab404c40b18d5a 0x14545c780b08133 0xb6416d80988163)) (q (w 0x2e3c28c85ed0cae 0xf1c0ba82088133 0x39d438e86cf0792 0x1c0a069c6ad0d66) (w 0xdec06980d1181e 0x2c404c81550a26 0x2dac163840d0676 0x123403d81690006))) (q (q (w 0x16c0d282e108d6 0x1b0437b40998072 0x88c11b83190276 0x2e3c2fa8d1f1c16) (w 0x123403d82c70a36 0x16c0d282e108d6 0x15cc327840d0132 0x2c601c865302d2)) (q (w 0x6c397826902ed 0x2dac16385730162 0x694170846b00f6 0xc206803900b6) (w 0xb6c0bb400382d2 0xc5458b4b05b2 0xe4235805b0132 0x69417082c7081a)))) (q (q (q (w 0xe03d816916d6 0x342457a8aeb11a1 0x1f5415c87f115a2 0x1fc425684b5114a) (w 0x1fc44f387fe8073 0x69417082c70072 0x24ec63c40398006 0x1ab202dc005019e)) (q (w 0x1d6402d807b8ef2 0x16e25984af1ac6 0x218204cc17d1b41 0x2c642988691c22) (w 0xae40588e690511 0xe62067c7d50ed6 0x126c2518145175e 0x2aec41388c31cd2))) (q (q (w 0x26406787db105e 0xcdc19d805b095a 0xe40b4840d0856 0x69416382e10006) (w 0x12ec03d8764819f 0xcdc55980cf0972 0x103401c842b0676 0x1ee0b481a505c2)) (q (w 0x33e07081450215 0x16ac2d1822711bd 0x2c9c30f8aeb0c82 0x26472d882f1062) (w 0x139424587610f5e 0xc25984b509c6 0xb8403d846b0906 0xe60b48039034a))))))))) (q (q (q (q (q (q (q (q (w 0x373423a8dc91275 0x5a420685051542 0x34e00187fe8133 0xe6208ac0390fed) (w 0x19a432183af07de 0x45434c88e909fa 0x120c25680d305d6 0xe4170876b00f6)) (q (w 0xe63f881a5058e 0x139c2b28cc7063d 0x8e42c98c630baa 0x18ac18787e70d0e) (w 0x1fac3ec8b570c82 0x17e203dc61f095a 0x38ec6bc85050c7e 0x39f43ae8443015a))) (q (q (w 0x1405f40d38ec2 0xcdc6b186d701a6 0xb1c206842b0676 0x12d4259800302d2) (w 0xe40d282e1095e 0x120c72b807a800b 0xc1638d09000a 0x69417084b50072)) (q (w 0xcec19b805a800b 0x5a4170840d0856 0x2d2a03dc005034a 0x318c02d8e0b0aee) (w 0x1e8c3d78a411a3a 0x122c67787610dba 0x1404c807b09c6 0x103425984b5095e)))) (q (q (q (w 0xc0b482c705c2 0x319a002c1a50072 0x28344a0405b81c2 0x69471c407b9ad2) (w 0xabc46e805a81a7 0x143430f87ef04e2 0xc00281691426 0x16e06981a5058e)) (q (w 0x336a069c62b1405 0x45615782710f3a 0x10ac19b80051a21 0xb841e08169081a) (w 0x29c5ad413b834a 0x6cc0078e0102f6 0x1bc03a8a2f1af6 0xe04347804f00ca))) (q (q (w 0x4ec2348ca1123a 0x16c17083530782 0x10ac19d833510d2 0x1fa40b4840d08ca) (w 0xc42981a5058e 0x10ac19d8e93000a 0x29e02d8169081a 0x55c2fa8d2b0521)) (q (w 0x10343c08b3108ea 0x16c002800302d2 0x4ee0d282e108d6 0x11ac09d838b11e5) (w 0x10343f480a70906 0x69400182c705c2 0x2a243f240a7800a 0x29bc34186270b26))))) (q (q (q (q (w 0x7645dd8b288277 0x4ec18883091282 0x1f843f5861f0d16 0x5a417084ad058e) (w 0x29c02d80050626 0x347a09ec1a50072 0x5de0be8dcd1a32 0x318a0bcc0050fed)) (q (w 0x247467b83df0b26 0x1fec46e8e790c4e 0xb1c0bb88010d16 0x16c00282e1095a) (w 0xe4215833b014e 0x4f40b4840d034a 0xc44528413d82f2 0x1a2c45386270276))) (q (q (w 0x250209dc7eb0fca 0x1ed42ee86830622 0x23340a284fd075e 0x190430f868b0cc6) (w 0x143fb813b1002 0x120c2358099058e 0x143402d80a7027a 0x69417084ad02d2)) (q (w 0xcdc6be8c0e8133 0x12ec25c81690676 0x69404c8ab305c2 0x6c59840a780b6) (w 0x10ac71787811a56 0x12ec6dd8ab3014e 0x1402d80990972 0xb1c170840d0072)))) (q (q (q (w 0xe0018169034a 0x634007816319a1 0x18ac4d182a101d6 0x1f6417d874704e2) (w 0x38e400182b30fb6 0xcdc70e8390800b 0x103405e842b0176 0x20ac3e7885e8073)) (q (w 0x9c4158405b9036 0x1fc40a387bc8133 0x4ee04c87ee814f 0x16c09d899d166d) (w 0x19740f181588277 0x218209ec567162a 0x4f4417881f0132 0x2fbc22183530276))) (q (q (w 0xcdc3b283910e0a 0x103405e842b0072 0x12bc25984ad0006 0x218a002ce39000a) (w 0x9c471981950072 0x143f588211062 0x1625784b31c72 0x1a0c6a685b512ed)) (q (w 0x1c1409e87e70d22 0x31bc19d83370eca 0x1f6c3f587e90606 0x5a601e82948277) (w 0xe460183371af2 0x1409d80cd0856 0xc20684b3095e 0x25dc1964005895a)))))) (q (q (q (q (q (w 0xc0c138862b13ba 0x8943ec876b0d26 0x4ee15987db0fd6 0x34441e083c71135) (w 0x5de206842b066e 0x2b4404c846f0d05 0x9c41878c908133 0x2c644b80b082f3)) (q (w 0x1034215833716dd 0x1c540e781868357 0x14e41ab86b312fe 0x25fa0d6c5051136) (w 0x16a40e782071b96 0x2b470e87b1035a 0xc20685f9017a 0x6b42fc41e78a0a))) (q (q (w 0x265442941ad8a0a 0x80656886830d26 0x164c1008995105d 0x17e405e80ad035a) (w 0x6b62828003081a 0x806196824512ed 0x2620d6c1ad03cd 0xab40bc40998d26)) (q (w 0x16c04c8811133a 0xadc058405b851a 0x6b402d8995105e 0xc0d5838f08e6) (w 0xc09d8801095a 0xcc202dc0051c72 0x26618186930402 0x1f6c3f587e10ed6)))) (q (q (q (w 0x15cc54b40b1917e 0x9a439d85070cb6 0x14141ab85f90d4e 0x1a44428413b819a) (w 0x5a46c741798d26 0x3343ff813b0357 0x103405d8c03017a 0xcdc1e08d1108e6)) (q (w 0x16c058842b1806 0x38e4001840d000a 0x202c382813c800b 0xcec19b89cf1ac6) (w 0x10344068c6f0286 0x18e4391405b8006 0x197432c81ff0ae6 0x58c13f82d712ee))) (q (q (w 0x348406c80df001e 0x31bc19b83910286 0x308c43240b1881a 0xc44c80b115c2) (w 0x3c0b18b768163 0x50c69080d901be 0xcdc6b18705027a 0x1034058842b0676)) (q (w 0x226402d84af0966 0x2c9202dc0050006 0x2c640489bb0d26 0x2c9209dc9cf10a1) (w 0x1dac0bc813b0606 0x1a4c100413b81f2 0x7444298def0606 0x3e43b580b10276))))) (q (q (q (q (w 0x12b4001889900b6 0xc3f6405b800a 0x16e02d87f08163 0x97c2b081630391) (w 0x36406f8867001e 0x1e43828107027a 0x31bc19d83371ac6 0xc40782bd081a)) (q (w 0x293c519413b8286 0x269209ec69b04be 0x2154001880f057a 0x21a441881430276) (w 0x269a002c00500b6 0x1e43dc810d06a6 0x2894523405b88ca 0x3fc1028a7a8277))) (q (q (w 0x291c5248e1f0ba6 0x12cc09d84e7003a 0x1034637801d095e 0x6b63118bd682f3) (w 0x1fe4100c1650aba 0x31bc19a81790ffa 0x5e671c82b7081a 0x5e442d8b79184d)) (q (w 0x1fda0bcc0051c72 0x2643fb42258296 0x200471c82b7044a 0x94417b409982f2) (w 0x291a0bcc32d0666 0x23ba121c01d1c3e 0x1ff4348825f057a 0x90a128c0990162)))) (q (q (q (w 0xc0c19487ff0442 0x7409d812f057a 0x4e2136c40d0856 0xe4437386ff0456) (w 0x197407f8639074a 0x7409d82430cb2 0xb5c3ff840d0856 0x12cc25780f904da)) (q (w 0x94400280990162 0x5e434987f6800b 0x30c3784139857a 0xe9468883c10886) (w 0x10ac32c865d08e6 0x103409c82d7057a 0x2c40028aaf0ffe 0x15fc29240058132))) (q (q (w 0x200204cc55d02c2 0xb5c3ca4005800a 0x594311827f13fe 0x22bc30886808273) (w 0x4ee31580e1061e 0x1c32002c0050fe1 0x33f4657861f05d6 0x33421584430072)) (q (w 0x1904742840d0fde 0x1f5415b80bb0d1a 0x1425984af1c72 0x894144422b895a) (w 0x8ac71c82b70d1a 0x1fe2115c801000a 0x8ac71c82eb184e 0x9cc46a422b800a))))))) (q (q (q (q (q (q (w 0xbac13f82830f26 0xb9446a42438c3e 0x1a340a188ef02f2 0x1b2c1e54179857a) (w 0x2c2128c2eb0d1a 0x16002822b02f2 0x23dc64786451981 0x2364122878d11aa)) (q (w 0x8ae30f82eb157e 0x163f880051001 0x3022122cb5f14a1 0x9be4a0826d8622) (w 0x1df4122860b0506 0x206a146c61f0c82 0x299401c85651722 0x38e440f87d91032))) (q (q (w 0x9cc47186868563 0x364435642b38c22 0x29605d80a50206 0xc7435680d11545) (w 0x2ff439042e19566 0x77c53f8cae865b 0x2acc18e83190d5a 0x139c6b1839105c2)) (q (w 0x10ac25784b3073a 0x15841c44333881a 0x4dc3dd8077080a 0x10ac19a8a8d09e6) (w 0x6dc0dc83888793 0xac413883070542 0x5741e483df0666 0x9fc10088d102a6)))) (q (q (q (w 0xcd425784b3095a 0x1a94206842b003a 0x10e42338e390626 0x262a0dbc4e1084e) (w 0x1f642b0838917de 0x139c18c41b9866a 0x10340db83c905ae 0x119c71c83130d4a)) (q (w 0x6de27084270872 0x10e4233801d0371 0x139c1ef84e1084e 0x12cc257839d0722) (w 0xac658c832c8373 0xb8415880a50fd1 0x139c6b187610372 0x7425784b3073a))) (q (q (w 0xab41e4840d0856 0x10e42338e39081a 0x138435284e1084e 0xac2052c313036e) (w 0x6de406880305c2 0xe0c1a9875b0885 0xcd420680790ac2 0x740db80f9003a)) (q (w 0x358c3b08a270dae 0xc1ef839d09ce 0x103421584af0966 0x29418984e10d4a) (w 0x1cc2b087a0836f 0xac619a87c10373 0x1b5c170cab3017d 0x1f2a196c01d1ac6))))) (q (q (q (q (w 0x6e619a83370372 0x6e41968a270561 0x3484061844306a6 0x4bc09b87ed0402) (w 0xcd400181b709e6 0x1384352840d0856 0x1405280f90626 0x6e64408dec836f)) (q (w 0xac619682019a56 0x7415d88f9101a 0xcce07c840d0856 0x1400180a5036e) (w 0x4ec1588802814b 0xc163880d1c72 0x1034215801d095a 0xcc221413b814a))) (q (q (w 0x2ec5f781030d6e 0x1f620dbc40d026a 0x12cc1c881b7065a 0x1034215801d095e) (w 0x1fa409c87e28563 0xcd419b839d151a 0xc3c491897c858f 0xac4138862b079a)) (q (w 0x103421584ad058e 0x29609d80a5000a 0x1034215832d1cad 0x2062163c0a501f2) (w 0x6b21e4c81f0272 0xf2e42d81650abe 0x348406183c90372 0xcdc1ce84f3025e)))) (q (q (q (w 0x10342158335058e 0x29451380a50276 0x1fa410087d8814b 0xccc158839d151a) (w 0x1034215801d0006 0x38e209dc0a5000a 0xe420dcc2af055a 0x7454681b7073a)) (q (w 0x2172158c40d0856 0xccc19683370272 0x203c206842b066a 0x4ec41088690fd6) (w 0x12cc25782b10006 0x2944004139800a 0x1fba052c1390372 0x34441e084431a56))) (q (q (w 0x1034052842b003a 0x1a3c526881a8273 0xf244ab81d103ce 0x10ac19a88170fb2) (w 0x9fc0ae8165081a 0x4ee71c865905ae 0xa5401e8a971b1d 0x110c3ea80bb058f)) (q (w 0x376c644813b1a56 0x740528005095a 0x11cc1c7840d0856 0x23d443241398272) (w 0x328402e83830ac2 0x13c6c886a70d76 0xd4c06683350206 0x15ac2ec413b9806)))))) (q (q (q (q (q (w 0x1ddc1f58a97046a 0x21844328e1d1bd6 0x1dc1c188750ac2 0xd4c06683351942) (w 0x4ec09887d11806 0x10ac00e88530176 0x1ffa196c40d0006 0x16c40e41398272)) (q (w 0x200c40b83c903a2 0x103421583350006 0x119e1e08e928667 0x2acc237c1691a3d) (w 0x2941998d2b0886 0x3e4206842b003a 0x141e0a289a48667 0x4e4199880d10a6))) (q (q (w 0x80209cc0a50006 0x806206842b003a 0xcdc19a83c90796 0x200a1e4c40d0856) (w 0xf261e4880d0402 0x34442398c89058d 0x2ec60180cd0782 0x21a441083330fd6)) (q (w 0x1400183c90272 0x1034215801d014a 0x10ac00e84668273 0xb1c2374333881a) (w 0x322469584431566 0x1fbc1998d1108e6 0x1034215801d014a 0x185429342c7800a)))) (q (q (q (w 0x188c2af82d7050e 0x206432e880302ca 0xb1c19b83a50402 0x103421583350006) (w 0x328403b83828403 0x4c442d87d10abe 0x3444234813b065a 0x10ac00e8335000a)) (q (w 0xd4c05d80a510a6 0xaec3f48c030782 0x207c09c8003101a 0x1d0209dc40d0402) (w 0x149c284886106ae 0x216c0b286230abe 0x33409d838d066e 0xaec3f480bb1806))) (q (q (w 0x4e4100880d103e 0x10342158335003a 0x2fe209cc0a50006 0x57412a827f03f6) (w 0x1f9c2b0868f079a 0x1f843f587e303a2 0x218a09dcc8b04e2 0x1d4c19f8177115e)) (q (w 0x110c0618bef18fe 0x740528d110782 0x6e4138840d0856 0x174c42c41778272) (w 0xf346b4868f0b26 0x18ac16b827f02ba 0x2174426865d0c66 0xcdc1ce83a51bda))))) (q (q (q (q (w 0x38e4645813b02ee 0x103421580a5095a 0x5de09c81b904e2 0xc100ca27101d) (w 0x16c3fe42c78272 0xb1c05287f7081a 0x4e40dc81d102ee 0x16c513885c80b7)) (q (w 0x5dc09c82c71916 0x40c18a820880b7 0x168c01e8033006e 0x32c3d5871d0886) (w 0x143c2fc897f0e36 0x7458c81d103ce 0x322432c840d0856 0x3ac00740378176))) (q (q (w 0x21745f288ae82ef 0x38e409d8163006e 0xa0c311827f0516 0x9c40dc865905ae) (w 0xe3c2398ddb1cae 0xa2c05284ad00b6 0xde3ff80050272 0x16e25984af0561)) (q (w 0x8d469b83eb0bb1 0x1ddc54b8da50ad6 0x103470e85051bd6 0x34dc3de40a5819a) (w 0x38a454b80771b4a 0x37ac05287fd0ac2 0xd4c1e081ab0a0a 0x109c3f78c03019a)))) (q (q (q (w 0x2ec05e8e390872 0x10342158337066a 0x29600287d500b6 0x33da09cc1310f79) (w 0x174c29385930c0e 0x1fe43fe855f02ca 0x34441ce83a50fee 0x10ac19a861f095a)) (q (w 0x6aa09dc037081a 0x300c71081ab9c3a 0x79e1c680cd081a 0x4ec34481f30ff1) (w 0xdc25687ef03ce 0xcd405d801d00b6 0x4ee20680050856 0x1fbc09d83c11805))) (q (q (w 0x103405287d51002 0x25f403d40a59c72 0x1ee320862b0ec6 0x9c471c861f0fd6) (w 0x1a2c1e6413b8372 0x16c4be87f71002 0x29413881b90276 0xdc30f8005095a)) (q (w 0x16e344828c800b 0x110c55981690eb9 0x10ac00e80f91a56 0x29600287ef081a) (w 0x4ee15d85070fed 0xc24341821d0255 0x79e52881d90c4e 0x1a0a0f9c3111815)))))))) (q (q (q (q (q (w 0xc2c65342098622 0xa0c4a08201031a 0x6e4138861f0006 0x1601b8005014a) (w 0xde31383111a59 0x2ebc27d89d51cd5 0x79e0f981e6814b 0x1ef20f9c1450fed)) (q (w 0x13cc1f482018282 0x36445cc428d825e 0xac606680bd0206 0x1f6a163c81f0fd2) (w 0x6da158c8110562 0xac43ea81b7817a 0x11ac24182c71146 0x33bc24584e5091a))) (q (q (w 0x1fc2158c0050966 0x16c3fe42c79146 0x1fb415d8201199a 0x16e163861f0c82) (w 0x36406f8011001d 0x1fbc3f68d2105c2 0xac407c87ff00b6 0x123424184ad0006)) (q (w 0x12cc0028cef0dba 0x1a24137809480b7 0x187c138807a84df 0x12342568e390ffe) (w 0xa2c72b81b9000a 0x1034601405b80b6 0x1fbc60187d480f7 0x2f405d81aa8563)))) (q (q (q (w 0x3341e084bf0f1e 0x11ac20687d500f6 0x1ee02d87ef000a 0x1fb20d5c2c70ffd) (w 0x16c09dc0030276 0x3484404407b80f6 0xb8615d8506858f 0x324a196c05b0fed)) (q (w 0x344445783c10186 0x12440dc827108d6 0xc1c5d14333800a 0x1ec02d8332871f) (w 0x1a2c50788cc80b7 0xcce0dc87ff0c3e 0xf2603c84650219 0x120c196805b0665))) (q (q (w 0x40a002c07b000a 0x1d1c007405b80a2 0x1fc203dc80d105e 0x14400432d82f2) (w 0x6e415b8810800b 0xec6ee80068667 0x10ac21f84ed003a 0x1e206886f0152)) (q (w 0x1c24684830355 0x13c41dd8cee8357 0x10fc3ea8135036e 0x1420680070356) (w 0x6ae6ec87d4800f 0x3372003c005000e 0x21bc06184ed025e 0x5e43ff41b7857a))))) (q (q (w 0x1c05881b7091a 0x16d42f34179800a 0xeb417389411716 0x19042c086630cca) (w 0x5e43f841b78c3e 0x6dc694826e82f3 0x80469041b78d12 0x187c0db87fd199a)) (q (w 0xc3ff86410fda 0x1234241886f0186 0x1c07c81791c0a 0x4dc4b34007800a) (w 0x1fbc13888ae82f3 0x6de002886f0186 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5839167529),(2,69275608604757),(3,1148487180722298965),(5,1040455223477985427),(11,123615875099843272185790470),(16,62871669684270893737582734),(18,1044953874766020741),(19,1026874047126118425),(26,9408979022454189686972),(27,1148555359436914863),(28,255046176864339887379362463769),(45,144128933447737351),(53,7969952820925654245509),(61,76169078801650737387929640),(64,247720521641435143),(71,549707644132965457773498335366),(74,1148557009375428796),(76,1085493417432424617),(82,9445872500154973225120),(83,10805051408),(85,68725181653069),(87,155037179535383),(88,11275001941),(96,33853944789827131569438764),(103,1013428675763691673),(105,9445881521098123042988),(107,2751774725),(114,74356907728502485467472007),(127,68725651152941),(137,69827377856604),(138,9003038029301891203225),(139,945858738031607955),(145,9408708756992618053774),(156,79169199546393),(157,84119082688597),(158,8892344059559383736480),(180,39036353953799),(184,8412674664948774936708),(187,100615448477828),(188,508960090515578897),(211,4058770141607484596265),(212,76171329655755786063356114),(213,684598826245988407),(214,1044961020786180260),(219,9408668209198379212854),(220,101717107204181),(229,828731058161418277),(230,631425591586592153365460287678),(232,828731058497036380),(243,77380661375799826956157078),(249,10805780576),(256,10805780496),(257,68723839295520),(260,1153061708313116847),(268,67102983767830900373586054),(270,131957436235919),(274,12953329760),(277,77380587521253595594170528),(279,1139543212245418148),(281,292766964148076561),(289,1148557006153908393),(290,77380661420849022000414892),(296,9408979020801700724905),(300,132504104681649),(301,77380144848956864553394321),(310,1153061708514443439),(311,1148557009375445212),(317,76473634987712128386293907),(319,12617973924),(324,1153060605781278880),(326,725163660230271068),(335,855785096552431766),(339,1107989974287310998),(344,819738700904284230),(345,77078097884006443726037164),(355,8264862005084965044264),(359,119859586490514),(360,9076897086833086128283),(361,192970331111500),(368,15100879001),(377,106115691372716),(378,12953575596),(379,140200686117036),(387,140200551833772),(390,454889953395154949),(403,33853944789827131770781740),(406,1148557004543041600),(409,6826056463444020297782),(424,70126110225840185393381574),(430,8523726907),(438,999917878962151559),(445,563003834994483255),(455,631423775762676315618001911977),(456,224306412503116),(468,37480832969669508069965873),(482,38387453479846891496267846),(484,1013411082570768534),(510,972890232742617221),(520,3136320334185749331972),(523,14351972260597132320786),(535,120960776315076),(539,77380587588826834210062549),(548,999917878962077846),(550,9076770979996205637767),(551,15053047628335000698926),(566,6612379995671306050116424070217734),(568,14757823148216879308818),(570,454917444139106381),(572,74357940935342691024781490),(573,121508518387858),(586,499956188252135446),(587,37480131907821365780660300),(608,77380661434359820882550991),(618,1108005919353659542),(631,1004356049392238624),(655,1049447026616762533),(658,1062977070777794724),(661,30239925592105),(664,572013782290063382),(670,495452588557656105),(675,1071984270166769830),(677,1139534415548391608),(700,37480722248671019093557292),(712,633901471333153050184327233708),(722,563003286044188704),(751,9408979023553701093560),(753,9445818464106941358256),(820,1153060608667254972),(822,1098984424568406169),(833,1153061708313116862),(834,113260906021007),(846,9335137996363531780241),(851,213856219611140),(852,9408965512754617868478),(853,216055242866692),(854,218254266122244),(855,4612122919274128515096),(856,213858904293420),(857,222652312633348),(859,224851335888900),(860,115459056910483),(863,3252489),(865,3350793),(870,454917442997919749),(871,1819489987478298665),(872,3350799),(874,108312969494662),(875,3252501),(879,12684107808),(880,26391030718471),(881,3252503),(883,3320765255823988736044),(884,3350807),(889,3350811),(893,864760401983094808),(895,3350817),(898,3252517),(901,3350821),(904,3252519),(907,3350823),(908,216057927548972),(909,1787960941527588882),(910,217707194990636),(912,222105241501740),(913,224854020571180),(915,74357830281905344559374511),(920,213861052039244),(921,1769946543018106898),(922,1819486138919182354),(923,216060075294796),(924,220458121805900),(933,1148557009375387838),(934,3252549),(935,972895727079120967),(940,3252551),(944,222657145061452),(945,134153036554409),(946,217709342736460),(947,15052948535398095282194),(948,218259904036963),(949,106113677393944),(952,69827176439887),(953,1004420927289540672),(954,3318097),(957,222108194734179),(961,572024229395554336),(962,45633423810585),(965,3318111),(966,1153060605177241773),(971,117111210000518),(972,139103322153094),(979,1085493419378417797),(982,8560329705973257527462),(985,8560329705973257527465),(986,633901773896676373164203933900),(987,140204578439352),(994,56631425687559),(999,1148550411030372535),(1077,463924093772251215),(1078,8523849822),(1079,51682885672982),(1080,563009333223923780),(1081,8523595859),(1083,9408812373322977894598),(1084,69827176570983),(1085,1153061708313116883),(1086,1139531666501050578),(1087,139102919524565),(1088,8254840854),(1089,123710025089228),(1090,15101321420),(1091,51682885394454),(1092,9445881522748330311893),(1093,9408839395470833500310),(1094,1148536666665402521),(1095,69827377725500),(1096,10268893316),(1097,123709488226454),(1098,118761551708293),(1100,101715093749800),(1101,60480052568134),(1102,9408979022452780179644),(1103,4649007398023202455628),(1104,1153027620096893104),(1105,140204712886465),(1107,1148557008301686957),(1108,140200551858348),(1109,119307280056404),(1110,119307280056406),(1112,1049444273005002792),(1113,9076843046387410722982),(1114,1040449725516685462),(1115,69827377872990),(1116,1108009217821393049),(1117,69826371108947),(1118,118210855846020),(1119,101709120864280),(1120,9003024536647971258573),(1122,8523849838),(1123,9445881522748867313852),(1124,1013430876733325465),(1125,122060287959175),(1126,9408979022453115945148),(1127,102266259710117),(1128,16577429688),(1129,25993934493259411985842180),(1130,106115355779241),(1131,120960776315085),(1133,9003096605238333579460),(1134,14563876960),(1136,9445872508951536042172),(1138,77078356160951919358492861),(1139,134153036562579),(1140,1139548159779504321),(1141,1153060609606779073),(1143,9445881489759491457177),(1144,250093509938992619872183500836),(1146,62126769250321),(1147,77380587606836832189685934),(1149,1044953874564694152),(1150,105015844151461),(1151,9445872508950931939516),(1152,7010591510958125162646),(1153,9297843613625530097688),(1154,14429986999),(1155,56631627382820),(1156,1824013929413140486),(1157,1031448024155627655),(1158,1013428677844189334),(1159,8523620443),(1160,77380587593335931865440464),(1161,950360688727212182),(1162,1139534415481462938),(1163,106113140965512),(1164,77380587521269540660576461),(1165,1035923583082487951),(1167,69826572509278),(1168,572019281996062790),(1170,69825498636310),(1171,7932928714643804045462),(1172,100615582834820),(1173,118757524684945),(1174,121508719468666),(1175,508942496047562769),(1176,1044961022799683748),(1177,74357940935341591244529842),(1178,201766424133708),(1179,8523595827),(1180,9445881522749001547998),(1182,2140029502323630850052),(1183,623995533130310267332200071364),(1184,16980091054),(1185,9408924972110560551062),(1186,4612194984565687156772),(1187,572010484829143110),(1188,76473561146694288360972484),(1189,1153060607593250980),(1190,4612194980717128228932),(1191,1108019661101260950),(1192,75566866777478066511241399),(1193,74355948497810652302508182),(1194,9445872510600199241915),(1195,8855464076159572877366),(1196,633898146676441616215547707565),(1197,77078319244940828349309135),(1198,140204578291884),(1199,4685909891719534927897),(1200,563017031214440493),(1201,97311141625888),(1202,9445881516150925017278),(1203,508960090515308561),(1204,70125003331081981381017632),(1205,184665178586136593),(1206,201764276387884),(1207,563017029805252677),(1208,1098981675520942244),(1209,60480052191270),(1210,67627213692996),(1211,12953559214),(1212,68725651431484),(1213,563000536661000252),(1214,134152768077997),(1215,2140065534968940511236),(1216,105559626096665),(1217,122606351818844),(1218,9408947493957323702462),(1219,1153061709319823535),(1220,9445872497403911512132),(1223,391851654179504150),(1224,8560320698775009263749),(1225,47833453846550),(1226,563017031214735452),(1227,1148555359906676919),(1228,75566940623001156706558099),(1229,1148553160883421371),(1231,563017030409134125),(1232,1013431976379195575),(1233,140200686051478),(1234,1013411082570825881),(1236,9298257997024627982514),(1237,1013430876867526816),(1238,10805059644),(1239,9076798002144061317270),(1240,1098979476094918789),(1241,572024230469492830),(1242,5192891141994123632034088530215056),(1243,74357239914028594649227462),(1244,1040455223679320279),(1246,60480052568102),(1247,972895731106373767),(1248,9076694401758298259591),(1249,12617973797),(1250,1144046262788087982),(1253,8781695141208258961583),(1254,69521019982603231002017926),(1255,1148550409084141728),(1256,69826572509254),(1257,9445746396616225038496),(1258,9445872500154570481824),(1259,9445818439364976771232),(1260,9445746394417134698656),(1261,563017031214735420),(1263,1153027620096901265),(1264,9408979023553701462238),(1265,138005085388984),(1266,15053115190025522962517),(1268,1153054008711504032),(1269,131398552535110),(1270,9408708773487305965734),(1271,105014636109975),(1272,9445872513900143747260),(1273,9076843046387410083975),(1274,14966317181),(1275,572025879736934494),(1276,846777892263993412),(1277,124807187726500),(1278,77078319244922132490059878),(1279,15235219620),(1280,9408852906269715513494),(1282,132504104706225),(1283,288263915149049900),(1284,1135012671898640556),(1285,125906430869637),(1286,9076874545743393079471),(1288,1107986675685253270),(1290,1040435979876753558),(1291,8560329700476370092167),(1292,9408852906269715611798),(1293,572019282331623472),(1295,9408965512753543889007),(1296,1148519072331563158),(1297,56631627399206),(1298,508960089911697440),(1299,17114259609),(1300,1071978770998018193),(1301,1148550411634352305),(1302,959375034069352613),(1304,8855473062466562695209),(1305,9445746381770670342316),(1306,1139534415280120018),(1307,9003096603039176081613),(1308,1148541614467588280),(1309,9445746396616224669791),(1310,139101174472878),(1311,9076870068535266418886),(1313,9298028299147228971062),(1314,9408979020804116955332),(1315,3689754181594427990020),(1317,118761551708356),(1319,9445818439364708245664),(1320,9445881518899099713708),(1321,139100503220357),(1322,77380144799411771899838671),(1323,990910679572594820),(1324,508929300297359377),(1325,1098999269653364805),(1326,50583642480708),(1327,1130530513351917695),(1328,12819292332),(1329,1747442840008957956),(1331,463924642386993193),(1332,1080994217999302821),(1333,1080994217999442085),(1334,77380587620358628872519864),(1335,9445881522749001416894),(1336,118207634522244),(1337,463926291654434857),(1338,558479892791279660),(1339,134153036587192),(1340,106115355779217),(1341,4612172457768974139436),(1342,4685981958111746252841),(1344,572010484828921881),(1345,1837530776884428881),(1346,1139543212782264511),(1347,56631627014151),(1348,495452590638030889),(1349,563009333827764284),(1351,77380587633871627382005948),(1352,68726255394893),(1353,77380587606819235909320797),(1354,14429642884),(1356,69827176046639),(1357,508942496047636512),(1358,9408947495606255362220),(1359,141304224292990),(1360,463926292258414633),(1362,27808430148951558582222852),(1363,15089819488501457166344),(1364,127008492937429),(1365,15089819488502061203481),(1366,1080994217999442092),(1368,138553499295951),(1369,5838921747),(1370,3691192339),(1374,5192923331761572848961158693486764),(1376,53332421550148),(1377,572010485097603104),(1378,1315111021287088132),(1379,119861197504711),(1380,1153061709319692478),(1381,633902378470248625024578281678),(1382,563012082607079492),(1383,47833453879321),(1384,106115690905654),(1385,16980598910),(1386,9445872510600199241854),(1387,9445872508951535780027),(1388,140204712845505),(1389,1148557009375445207),(1390,563003285440167968),(1391,1139529467276443853),(1392,1157494381789184064),(1393,4575211414528975290444),(1394,572025879736918076),(1395,9445872513900143394990),(1396,8254840870),(1397,16980090944),(1398,14430036070),(1399,69825296998447),(1400,15089684372816524361732),(1401,56631627227183),(1402,9408979023552426025150),(1403,77380661402831873436410028),(1404,1824027674583752780),(1405,130299712094288),(1406,972895730905170070),(1407,9445881489759759892640),(1408,1783495277937418316),(1409,140202162454711),(1410,14429986870),(1411,563003284902903825),(1412,53330676416537),(1413,138005085356196),(1414,1153060607593291940),(1415,972878685320454276),(1416,9335151500565344125054),(1417,139102986625237),(1418,4612194980717128228900),(1419,9408974517205159870566),(1420,68725651284027),(1421,161079661477892),(1422,9408965508355497582782),(1423,9408979022453853921468),(1424,9076798001593969074199),(1425,609136625549340423124380074134),(1428,9002875902464084967576),(1429,9297978721614351212598),(1430,4132476041012858945552),(1431,14430150789),(1432,55531578957860),(1433,68726725247067),(1434,562985690770808864),(1436,1040453574210543766),(1437,37480832969667857997201457),(1438,69822679752751),(1439,1153061709319749815),(1440,70126110225840184721735812),(1441,463901001410486308),(1442,633902378359595187678180262094),(1443,167679415926828),(1445,59380406231045),(1446,10133889062),(1447,56629546901545),(1448,8191327264457340936230),(1449,46180696375300),(1450,999917878961954951),(1452,8523395679932774531204),(1454,9445881522748665798861),(1456,59380540940324),(1457,968378385771675814),(1458,9408979020803647135934),(1459,139104261480615),(1460,1108016365720871127),(1461,68726255427661),(1462,118209782145156),(1464,292764215503224854),(1465,8302025742197657583784),(1466,463924644199129120),(1468,12953559164),(1469,139104597057719),(1470,16980123831),(1471,77379185420048368298098742),(1473,8523636830),(1474,1459212464192790532),(1475,463926291318824992),(1476,801732003204415542),(1477,132503634845865),(1478,59380540940356),(1481,1468220762757849127),(1482,8523595835),(1483,33853944789819434383802372),(1484,307037240588845604125068541956),(1485,1148550411634622679),(1486,56631426162767),(1487,10773348921551653765124),(1488,7674638256168252850309),(1490,1148538315999994054),(1491,1315111017260556292),(1492,5172623582532897679568312717508646),(1493,1013431426489106636),(1494,33853944789819433645621292),(1495,1153045214162182304),(1496,84122438541444),(1497,972883633122779269),(1498,1139534413736378528),(1499,14966317178),(1500,76473782561672966145056988),(1502,1139534415280120004),(1503,9445872513900143747292),(1504,8892375604549394137252),(1505,1148518522240155798),(1506,74357129233564152391721113),(1507,83019436843090),(1508,9408979023553499766974),(1509,4612194980717127925777),(1510,508960090381033489),(1511,84122774061188),(1512,8855513613009849483408),(1513,56628540153878),(1514,972878685320454279),(1516,3689691126247949647876),(1517,121506840191070),(1518,117110606332082),(1519,103912372674652),(1520,9003096603039176081581),(1521,9003074085041173471396),(1522,12282159236),(1523,9076770979996407218326),(1524,8302025742196852195493),(1525,97314363261036),(1526,4685981953163004616783),(1527,1842020078028251140),(1528,7121298999747664085137),(1529,1031448024491663570),(1530,1139516820879155369),(1531,9445872506202488479932),(1533,1013416031312674928),(1534,563000535318634528),(1535,15100993689),(1536,9445818456959444770976),(1537,391858252256043033),(1538,1098986623591710854),(1539,8117526774614171517062),(1540,9445881516150320775343),(1542,9445818456959444811991),(1544,1099004215777706117),(1545,9076870068535266394319),(1546,1148545463832297679),(1547,9445881521099398504670),(1548,441397847553171511),(1549,8302034753247350358097),(1550,1071984270166999255),(1551,9445881516150522241214),(1552,9408924968811622957209),(1554,117110941753497),(1556,125908578640082),(1557,1153061708313141438),(1558,1153061708312993982),(1559,1153061708514320574),(1560,1148557008569901229),(1561,70125593703468927250366550),(1562,4685909894469454929945),(1563,1098997070630109389),(1564,53330676359185),(1565,9445881507353825247377),(1566,9076798002144061571207),(1567,1080994217999245484),(1568,76473561187228334476247204),(1569,391843406298685448),(1570,69827377766487),(1571,139102651064525),(1572,11207630870),(1573,7121289990348714901657),(1574,1153060605781082265),(1575,15101255815),(1576,125908376821907),(1577,69827377897575),(1578,9445881507354093682848),(1579,125908847100117),(1580,9445746396616225063065),(1581,77380144857966262831538351),(1582,9445872495206566863053),(1583,1071984270166909094),(1584,1135039063399170237),(1585,508967236401635369),(1586,127008022667411),(1587,73752887684668677741027478),(1588,9445881516150992003248),(1589,8560329700476370673800),(1590,125908847075481),(1592,9076798003793396162710),(1593,62128917061649),(1594,9003074085041039106244),(1595,8892375602351109079176),(1597,1148557009375502556),(1598,1148557009039925461),(1599,8523224525002509721750),(1600,117110337847460),(1601,125906430910628),(1602,7969822195093433688214),(1603,30829748465705265861550086),(1605,15369429161),(1606,423386197419933718),(1607,125907034923177),(1608,8523251547150365376678),(1610,9408911461862038323398),(1611,7084297404314439647286),(1612,9408924972660920205478),(1613,727939876666328871027303718935),(1614,563003285440069692),(1615,8744693534779314937998),(1616,15101280465),(1617,51682885427225),(1618,77380587633871626241040558),(1620,959367887042379929),(1621,828750302635278481),(1622,8302034750497363517593),(1623,391858251249369095),(1624,72846562344937562689806512),(1625,959367887646433413),(1626,828762948495523990),(1627,117112082473093),(1628,631424986976139899957829845014),(1629,3006791),(1630,572017632124526614),(1631,134154580066468),(1633,15369691349),(1634,1148557009375518910),(1636,9335178535359059173437),(1637,106115287662616),(1638,76473782561602588071436305),(1639,631423777755100336306609701014),(1641,1099004217925476562),(1642,125908847075538),(1643,9076843046387410346119),(1644,73753035317191154398240964),(1646,828755250907390102),(1648,9445746396616225054880),(1649,572010485164728352),(1650,572011034853392434),(1651,9445818456959310536864),(1652,4685909891720273322016),(1653,77380587593332632860598448),(1654,563012080190726176),(1655,1837521980522930254),(1656,968379483134885942),(1658,463893304023654407),(1659,9408979023553500029150),(1660,1153060606586691772),(1661,47833453633555),(1663,33539064520742),(1664,463901001477644326),(1665,1153060609002799277),(1666,139103322218702),(1667,9445818456959444811989),(1669,423386199231766547),(1670,255042852133805447216663412740),(1671,572025878461669447),(1672,4649011904371877331020),(1673,1098999269653364935),(1674,2535548814157015163209898149330948),(1675,30239120080915),(1676,47832447107091),(1677,563017029335531597),(1679,13195347542020),(1680,92919471218838),(1682,423386197419933721),(1683,140202699505868),(1684,17114587340),(1687,828750302635163783),(1688,9408852905719624155286),(1689,62127776063527),(1690,307043285955912527111399260236),(1691,292766964148019217),(1692,999917878961823879),(1693,69826371084375),(1694,69826370789398),(1696,38386900045993434027507756),(1697,140204712927415),(1698,124809335447748),(1699,53332622811168),(1700,885524789128048197636),(1701,17531416839961858464342022),(1703,495452587550883862),(1704,495452587550908438),(1705,999917878961954963),(1706,633901773675279406685503455420),(1707,1107986125392388246),(1708,14161494171),(1709,3542193746401240399948),(1710,9445800424966601416864),(1711,572024230469533775),(1712,13195683086340),(1714,13503521126143398363185),(1715,1031424931928416389),(1717,120960574496901),(1718,959367337890619525),(1719,120960574963908),(1720,1148550411634647206),(1721,118761551593651),(1722,7969952809929598566553),(1723,9076870068535266394247),(1724,3763541157889266212870),(1725,463901001410486280),(1727,436899746758729745),(1728,309519165997544756920166334510),(1729,3800452665381587591193),(1730,216195324652494865),(1731,9445881521099197178046),(1732,999903582089379975),(1733,1071984270166507591),(1734,391859352639684612),(1735,3763487110841554223108),(1736,391843405828792327),(1737,391851654179504153),(1739,423386199232012307),(1740,9408979019154983493822),(1741,69825297047590),(1742,1107989974287311014),(1743,3763563682484472832006),(1745,160531650773029),(1746,55531914371117),(1747,8560257638483614703761),(1749,12953026614),(1750,161082346160172),(1751,2140029502325107499012),(1752,68726725238869),(1753,125905155539078),(1754,999917878962077849),(1755,135802304004260),(1756,122604069773350),(1757,572013783363805225),(1758,279808000370424894123485380652),(1759,69827377856572),(1760,972895729361354905),(1761,1013428677844074649),(1762,3959873574),(1763,68725584339012),(1766,463926292795170823),(1767,572025879736983633),(1768,563017030879060045),(1769,8302034753247350358161),(1770,143617668984422448746939432964),(1771,62126769537065),(1772,423386199433338905),(1773,68726725271643),(1775,15053106176229332729888),(1776,1107989974220087446),(1777,27203708975711765798461486),(1778,68727060570157),(1779,30829748429675369062522886),(1780,4575301489820795904048),(1782,563017029469773901),(1784,67627347927078),(1785,572019281996005414),(1787,240189082819664412155060797484),(1788,56630687752199),(1789,508950742452011053),(1790,9335115478367811158180),(1793,62128782958640),(1799,37936372719621),(1801,14610258207224705490976),(1802,15089828495700107870212),(1803,9408979023552627589310),(1804,35737349333015),(1806,123616465476733266517180420),(1811,82471828324406),(1814,9408924975959052632247),(1822,1148518521837396118),(1823,8892371098751481725124),(1824,106115489890457),(1825,9445872508951535943856),(1828,14646958002100945174534),(1829,1148550411634647238),(1830,9445881507352281579673),(1831,68726725025851),(1833,2089311044680134223620899460161575),(1836,4095636601008636354566),(1839,74357498236005667501957255),(1840,74356059178275094828253334),(1841,3221561349),(1842,508966136890007593),(1843,98530332310453589293457414),(1844,1157564200911634496),(1847,1085491219885859022),(1854,243207575561093124),(1855,68726725247027),(1857,441404996392206386),(1862,9261364533069216522436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6dc1e5c1b90fdd 0xf220d5c0050356 0x1fb20dbc0b10186 0x1fdc0db83c98576) (w 0x1c0d5886f0006 0x175a002c801000a 0x9c463f40078b32 0x6de114831c8357)) (q (w 0x351c5f783bb0721 0x3ec05e84f11586 0x12d435743cd896a 0x4bc4b387e688cf) (w 0x17c19486970f76 0xcac045818f009a 0x23540ec800f05ea 0x9cc13a815d02c6))) (q (q (w 0x187c175828304fe 0x1f6c45f84670fd2 0x30c0588003079a 0x251c1a984b510de) (w 0x27e2026c40d000a 0x276c4ca82d70852 0x4f43f187e70ace 0x1f843ec876b1916)) (q (w 0x22e2ac87b280bf 0x1fec17d81951921 0x279470e87ef04e2 0x17c05e80bb081a) (w 0x1402680b10c6a 0xbee5f789e480bf 0x1ada02fc05f0fe1 0x300c05d80bd02d2)))) (q (q (q (w 0x10343ea8169819a 0x17e002805f13ca 0xc2068169117d 0x17c199800513ca) (w 0x2ed43ff405f8162 0x5a63f882250fee 0x8aa199c14b102d 0x1f843f4822b8d32)) (q (w 0x205c5be885288cf 0x3984075807a88df 0x58c5da881f04e2 0x11ce13f88d102ba) (w 0x3ac2fd89b100f5 0x6341388a430542 0xbac4bb881f05f2 0x17c0b4407b88e6))) (q (q (w 0x2f9414f405f809a 0x1d8c4a0818d0616 0x1fc20b4c61f14a6 0x17e058805f056e) (w 0x1ea17cc86d0009 0xc23782b7044a 0x37643b5846680f7 0x17c02682f900f6)) (q (w 0x2402026c0b1056e 0x1fc202fc94114c2 0x384730404d809a 0x9c413f88d102ba) (w 0x1fe42b38bfa80f7 0x1ec16b86570fee 0x18d425a81431916 0x89644882c680f7))))) (q (q (q (q (w 0x312c0dd8891122d 0xb1e13f816302ba 0x3504629877b06f5 0x4f43fe85670ade) (w 0x25dc32b81ff0fee 0x50c20682c705ae 0x12e431a8ded0ec2 0x12d403d87ef0976)) (q (w 0x8ac3ff407b800a 0xc13f8163044a 0x1ec00284b50286 0x2264058807b16f2) (w 0x34ba03dc003009a 0x1ec3f8413d80c6 0x8960a1804c80f7 0x89443780c319b9))) (q (q (w 0x134001889900f6 0x37a2026c7f10162 0xce42d3842b046a 0x1aac38c87b113ca) (w 0x62438787170e6e 0x14d41038269007a 0x110c69e8291052a 0x12ec25c84b5081a)) (q (w 0x1ee00180051566 0x81c0c489090e29 0x19e46cd83c30a6a 0x103421f803b0006) (w 0x17a112c00510de 0x294c3b1897d17ca 0x2f435b405f8c3e 0x2b439a422b8176)))) (q (q (q (w 0x2c64089850f0bf2 0x18d400e8429148e 0x22c3fd42c78ec2 0x3c0b189ff0117) (w 0x1f5405d80bd1c3a 0x27940588353081a 0x3ac002840d0886 0x1fbc0dc87ef01e2)) (q (w 0x145c00d8ba68673 0x1f8c3f285050a36 0x8ac1ab87fa8037 0xc20682c70036) (w 0x18d46f684bb0972 0x1402689e50e16 0x2c40dc81ab1916 0x1fbc19c840d0886))) (q (q (w 0x9c402f87e88673 0x119e52987fe80bf 0x3ac237c1ab0ff5 0x8ac70e802d001e) (w 0xb623380bb081a 0x11d428185050115 0x1fe405e802d0722 0x12ec25c840d00be)) (q (w 0x322c0dc8353000a 0x110c19c87ef0162 0x1c2c00d402d881a 0xc20689e5058e) (w 0x1346f684bb0972 0xbea00dc0050c6a 0x322c002801b017a 0x6e401680c30356)))))) (q (q (q (q (q (w 0x1cca00dc0b10fde 0x19c42fc83190586 0x326c44d85050e1e 0x103407d87f90ff6) (w 0x17c063843d0006 0x6e464581ab0036 0x13401680c30fde 0xac2001c0050162)) (q (w 0x1ec21e828b081a 0x19d2001c04d0006 0x269440b401b8b3a 0xb40708d20805b) (w 0xaec00284b503e6 0x3212016c0b10006 0x1ec06181f311ba 0x12d400182bb005a))) (q (q (w 0xe0588005009a 0x33740978e491c25 0xec06180a90276 0xc437840d087e) (w 0xb605882bb01f2 0x141423683a90a2d 0x1d7c1aa8e19123e 0x8ac3fd897f0ff2)) (q (w 0x322c02f81ab017a 0x10fc01d80c3172a 0x21bc20680a90856 0xb405887ef0372) (w 0x13400182f9000a 0x14146728038805b 0x322c23787f906aa 0x30c73e87ef081a)))) (q (q (q (w 0x7421483cb0076 0x14437840d087e 0x2c4054801d12fe 0x103421f803b172a) (w 0xc016800510de 0xc5a001c003044a 0x1632b86750b9a 0xb633a8d65062d)) (q (w 0xe634a83f509f9 0xe62026c59d0ba9 0x1c443b2405f899e 0x964197407b830e) (w 0x21bc1e6843e8117 0x25044d440b1881a 0x16c42a2413b8506 0x9240c781c6830f))) (q (q (w 0xe62678038831f 0x26520dcc5b70bcd 0xebc62c422592ea 0x132158c7b50cc6) (w 0x182c14242c79532 0xbee0ff81d885f3 0xa0c13f8273119d 0x16640c185388673)) (q (w 0xf2e2b68d808753 0xf362ec83bf0ba9 0x2942206c5bf0d0d 0xd0c292443f95ee) (w 0xc245c544678afa 0x11be23b84a688db 0x132239c1651b6d 0x164c2a3404d8452))))) (q (q (q (q (w 0x4ac10e868688eb 0x17ec3038526897f 0x143e4e0800e8a0f 0x1b9a288c20b0345) (w 0x24ba28cc4910912 0xfec2f5451b8262 0x13c1a983828ae7 0x168e06d82a48aef)) (q (w 0x11d22eec3571a19 0x1624463447586a6 0xd0c74686628c7f 0x352a327c61b0b0e) (w 0x8840da4651846a 0x196e61882f68ca7 0xf6453746718d02 0x25aa357c6410cfe))) (q (q (w 0x2af447b46b58266 0x29e412582570c8a 0xccc0524257865e 0xcce1998bae814b) (w 0x29619988830149 0x2942199c30304ad 0x29bc18889410c7e 0x7d60fa80a08c7f)) (q (w 0x1aee3328a850655 0x149a032c065020d 0x310235ec34b02de 0x16ec6cc46c18c36) (w 0x1b1e34b87fc8d8b 0x28f417682f70d89 0x1b265fa82f28d8b 0x22a365c4011c85)))) (q (q (q (w 0x2b5c12c408b85ea 0x1b661a189488da7 0x178236dc5af1825 0x5cc23a46dd8b6e) (w 0x1b9618488a888eb 0x13da375c54f17c5 0xf8c27846ed899e 0x1bc66948b3e8ddf)) (q (w 0x221237ac0530205 0x1ed237bc4fb13aa 0x272a1d7c663075e 0x165c6de46f98b76) (w 0x2dc23f84248dfb 0x2de13b895105aa 0x35b213bc4591371 0x18b45b442d584e2))) (q (q (w 0x11fe1388d66884b 0x119a0d5c2ad0355 0x1a2c26044678ab6 0x1c0e34a8cea8983) (w 0x942121c2b70485 0x188c35e4251856e 0x1b2e34a86ca8d7b 0x1b6a383c62f0e4d)) (q (w 0x137456d46db8aaa 0x1c363168b228e17 0x3932389c6251a25 0x182c15947158d26) (w 0xbe62fd82f88567 0x2fb238fc1831a01 0x13840524727877a 0x1ca62088d14814b))))))) (q (q (q (q (q (q (w 0x5a2395c45b1b85 0x1a640524169855a 0xc261848ae6814b 0x28ea397c6410622) (w 0x126c27b4733825e 0x5145d74735898a 0x1d0658d81588e7b 0xac6321849b0561)) (q (w 0x1d0e30286110551 0x16cc634846d0d05 0x166c2ca8d8e88db 0x169e65d85a68e8b) (w 0x33123a3c4d104dd 0x1a2432089870612 0x1d5654788c68ea3 0x1d6e4a0815d12e1))) (q (q (w 0x1f523aec96d0b55 0x13c1c1476b826a 0xc4420647778206 0x1a4084440d89be) (w 0x1de6106868280d3 0x2c219cc9410671 0x1cd41cc40b1896a 0x1b6e36d83988e6b)) (q (w 0xe623bdc6891001 0x130624d84a30982 0x76219cc61f0671 0x1df630f894112aa) (w 0xe623c0c0790fcd 0xc40c5478798ba 0xd1c22f8bbc8317 0x127425283988f13)))) (q (q (q (w 0x1e4e362889c8f23 0x98451e85b10bd1 0x1ef43fe85550d3a 0x1e56111831c8d3b) (w 0x1e7634a868910a9 0x1e7e3fb8d431001 0x4aa3d0c0030fe5 0x24c23d1c4cf0112)) (q (w 0x17623d9c5090aa2 0x7623dcc1e503ba 0x183c5dc420d841a 0x2b3a3e5c58115be) (w 0x33469e85931b16 0xe22401c0cd1892 0x11d465e48098806 0x12d4066895f191a))) (q (q (w 0xa4c01e844488eb 0x117c21b480d81a2 0x216e1e78398909b 0xc62437c45f18ad) (w 0x32c37a4875826a 0xf0c2098b2c8197 0x111435a8441197a 0x5ec5a946f5896a)) (q (w 0x1e7e3cf87ee9107 0x1102442c2391611 0x226625c88978826 0xe62452c4151b2d) (w 0xad406748a98736 0xeac1e98398915f 0x4f615e813c8757 0x1404670887f1cdd))))) (q (q (q (q (w 0x51434a84610942 0x113e391844e90ff 0x19a432285830115 0x22ac088408b8cce) (w 0x186c3754645809e 0x156c63a8c289157 0x22fe30e857b068e 0x28f41cc849d1139)) (q (w 0x230e30e85b50b66 0xc0c4618d290d05 0x12741cc48c396ba 0x97c15b832a919f) (w 0x1a0c5c284ee91b3 0x2a2400b85930ea6 0x2d840ab85171bf2 0x4bc405850502fa))) (q (q (w 0x16345368d5d056e 0x120c17580030a1a 0x189c42f85651146 0x79c0a187d489df) (w 0x5f46a780c3019a 0x30c40ec8c8f1016 0x16fc42f84ef10b2 0x207434186270b26)) (q (w 0xe6437884df0d5e 0x228c58f849d094a 0x187418188c305d6 0x1bc606686b489df) (w 0x184415b815d0501 0xadc46c86bb05ea 0x200235dc2eb04be 0xbdc472475389de)))) (q (q (q (w 0x18344f842ed85da 0x1ed41d9842e9187 0x2226320861d1112 0x6e2216c60f0859) (w 0x6e61728a3d04b2 0xe2136c4df04d9 0x23ac32183990296 0x2c3428f84348073)) (q (w 0xb96475860f0c3a 0xbac30e8a5b1311 0xe228fc8eb0c1e 0x12841758bf70b02) (w 0x200425087468073 0x234267812c8e8f 0x237622f8a34825b 0x12b41a9808d07b9))) (q (q (w 0x4b21eec4410886 0x16dc1ee80c314c2 0x2ee42c0839907ea 0x183c205841b1ab2) (w 0x4b60eb84a10c3a 0x128451a861716e5 0x1eae38887aa87bb 0x11ca46fc5931859)) (q (w 0x2222239c2eb056e 0x1e1a444c4a108c2 0x11840a685010562 0x3382158c4a10c3a) (w 0x1532280c461029a 0x66e2de819b06de 0xac625085010561 0xdbe22f83f909ed)))))) (q (q (q (q (q (w 0x1df21fcc3f50dd9 0x135c13745019a06 0x1cbc6178399093a 0x20c42e4875284df) (w 0x147c5ed82888ddb 0x93c010451f8572 0x50408a472f83a6 0x42420e8bb0822b)) (q (w 0x2d7413747538862 0x35ac3a946ed8dda 0x33437a475388c6 0x35ac44887528deb) (w 0x1f5430e81430efb 0x13c427684830dea 0x1bd625a85c91a8e 0x360c099869d0ff5))) (q (q (w 0x120c27583df0faa 0x4bc28f82eb0116 0x12d42e4861d0dea 0x1fba045c7ed0fe2) (w 0x22c30e851f96f6 0x5c66b581708117 0x1fe4376808b0fe1 0x106c1cc408b8fee)) (q (w 0x30bc13683088d3b 0x1df43ea426d8c82 0xb5c18c8875025e 0x256400861d012a) (w 0x9b6400826d0f21 0xd6a04ac08b012a 0x14d410383c30b4e 0x19e449b828f128e)))) (q (q (q (w 0x12d449280d110e6 0xc26487849681a3 0x13c42768d4719d2 0x12d41e1c0030c9a) (w 0x1fbc0b887d4892f 0x1fbc08a87d48b4f 0x125c09a81370f7a 0x172430e809501a2)) (q (w 0xd246b7408b8116 0x22e04587f6812b 0x18745df860f19a5 0x6e60dc8790892f) (w 0x19cc2c986d30bcd 0x15ec0dc89f10c66 0x7e401041b9896a 0x6e43f846f58142))) (q (q (w 0x125c24184eb07be 0x6e604586ed096a 0x1bd2376c26d092d 0x250404683f7049e) (w 0x4bc09b87910f7a 0x236252848319c6 0x2240b5872f03b1 0x1e443de828707ee)) (q (w 0x1844671812f026e 0x1bb404689f115ae 0x6e424b8483094a 0x22e3fb808b0c3a) (w 0x2360da818b035d 0x62e50d8595034d 0x69e2df8d290411 0x2c420dcc12f15fd))))) (q (q (q (q (w 0xccc3de42098c3a 0xae43ea81331002 0x1874276812f0512 0x182c143424f8906) (w 0x231c2c681f715ea 0x12b418184a50c3a 0x8264008209049e 0x5040278c430fb5)) (q (w 0x1f0c04480a1013e 0x27e27983df07d2 0x10d2104c2090fe1 0x19da127c58d19f2) (w 0x18743338633096a 0x10d40fb8a2c8667 0x8221fbc61d161a 0xcce0458aeb0666))) (q (q (w 0x10d63ea81330f79 0x7f405080890f21 0xbd433b86330cca 0xae421a82570642) (w 0x13ac09783df0512 0x1874199848309da 0x22c5758209096a 0x375c3fe42098fe2)) (q (w 0xb5c04582090fda 0xa2630e8ad484af 0x1ff4190c2390639 0x327a24bc7ed0667) (w 0x39942c6808907be 0x15941da87bd0f22 0x200432088c70cce 0x125c09781370ffa)))) (q (q (q (w 0x13b224bc7ed0c3a 0x163625a861d1526 0x30c49245bf892e 0x1f5423180750212) (w 0x4bc09a81370f7a 0x82412b84970b7e 0x22c3fe42098116 0x18ac18386ae84af)) (q (w 0x16fe0448128892f 0x51c2c98beb065d 0xfa425687bf0d06 0x1752376c4f309da) (w 0x6e4397c22111be 0x159424187910dda 0x203c32d88c7113a 0x6e630e880b100a))) (q (q (w 0x1e4432d872f065d 0x190433388c70aca 0x20b2376c12f0c3a 0x353a277c08b09de) (w 0x28c43e0817d019a 0x1f54110832f028e 0x189c2c9866d0baa 0xc0c53786830c16)) (q (w 0x13cc25683e901a6 0x231c2c4856509da 0x187432086670906 0x82457581b909de) (w 0x32dc59440d38116 0x18fc03f860902de 0x69c2568263013e 0xe6424b881109da)))))))) (q (q (q (q (q (q (q (w 0x231c2c3858901a6 0x1904333849d0906 0x82457584ef0c3a 0x1bb4277409f8116) (w 0x34e04f820915d6 0x79c3058c111121 0x26043ea8d290c7e 0x161c04f812f01a6)) (q (w 0x22c30e88c70b12 0x27e4008aeb0412 0x34e23180750711 0x35ca0d3c40b178d) (w 0x27a0dcc66d08c6 0x199a0f3caeb0b1a 0x3132216c61d085a 0x66c1cc4497825e))) (q (q (w 0x199c30783f68337 0xfde575861d0cd2 0x194a277c17d1be5 0x5ac1c18021009e) (w 0x1ecc2a8836102a6 0x1fec1cc83470112 0x1fbc09784b509de 0x13ac4ef83df0556)) (q (w 0x120c24e84a5086a 0x1ff424b87ed07ee 0x27c25a82090116 0x1f6a04fc1e715d6) (w 0x27c3f841e79302 0x1fb416b8dd6813f 0x1de21fbc09f04ae 0x8221ac2630422)))) (q (q (q (w 0x162421a8e6507be 0x22446384df0aca 0x12943c887bd1002 0x4dc14483130c3a) (w 0x22c3f68321025e 0x95c1fb809f0412 0x4240d38c288043 0x1ef43ea846300ea)) (q (w 0x5e4190812f026a 0x95c01084b50fda 0x863fb8209013e 0x32da045c5951aa1) (w 0x2cc4571409f8816 0x82634b87f082f3 0x1d4a12bc4e10042 0x69e2318431034e))) (q (q (w 0x1772144c2b91ae9 0x14ec00b8d190d9a 0x5e2828dcd02fa 0xa221fbc61d034d) (w 0x1fc4575814308c6 0x125e54f87f0886b 0x229470a458d896a 0x1774443880c8bbb)) (q (w 0x251a2eec8a50d6e 0x17740008d7910e6 0x19e42cd839114fa 0x40c0298b988bbb) (w 0xd5444d463f97de 0x2a7c01045978b2e 0x4cc596465389c2 0x19b657184ed09d6))))) (q (q (q (q (w 0x1ff2366cce909e1 0x177428f425784ae 0x1fb430e865304ae 0x177648786528a3f) (w 0x110401d80c70e89 0x55c28b85f3128e 0x13ac2e981790746 0x147c1c583e50ad2)) (q (w 0x194c12b87d50bba 0x1fb421a80030c9a 0x842c687f90fe2 0x4543f7417989c2) (w 0x4dc59641158f7a 0x193457184ed09d6 0xe2e2e481790006 0x841c5890f0ef5))) (q (q (w 0x2e0c28b438b89c2 0x147e1d383a3086b 0x13ac1d0839d0869 0x841c5877b0a3e) (w 0x3442d3438b89c2 0x172407c84eb0906 0x138401086891002 0xefc45d8946873b)) (q (w 0xe2c400839d0776 0xe2e27080210d12 0x120c278812f07ed 0x13a418e439d89d6) (w 0x27c22043bb8472 0x24ac0f780c300fe 0x118c04480a3013a 0x12943de879100ea)))) (q (q (q (w 0x1ff41f4820107ee 0x27e1c5839d07be 0xb7a1c5c4b50ef5 0x5c2d58317039e) (w 0x1ea4398873b0722 0x39942b581150e6e 0x4dc3fe823918c6 0xc3268ae309e6)) (q (w 0x12bc25984b50c3a 0x1384010809f0716 0x399200bc7ed02f2 0x5c3fe81158ad2) (w 0x5e43f6809f0716 0x175200bc4e10042 0xe2c19941cf943e 0x840bc82df8fda))) (q (q (w 0x27c00b84e709c2 0x27e31f8390802f 0x2fbc27986b507d9 0x1cc41c8809f0eda) (w 0x193433687d4813f 0xcce2e480170006 0x1a24199890f1001 0x2002199c4e10042)) (q (w 0x8434484f119d2 0x5e43b5833309c2 0x1dac6a34333802e 0xcce00b81790666) (w 0x27c1868b3b1695 0xe2e25a8800813f 0x138401086890666 0x13c21cec7fd0667)))))) (q (q (q (q (q (w 0xe743b584ed0776 0xe760bc87ed002e 0x27a08ac3e50229 0x5c19087e7026a) (w 0x1fb40bc83330966 0x1dac326839d095e 0x1ff200bc179002e 0x1fb41998017022a)) (q (w 0xc2200bc7f902f2 0x13b427884970d9a 0x138401080030c9a 0x27e27080210b1a) (w 0x8404f858d1a8d 0x1b1c010409f89c2 0x17bc4d9411589c2 0x15441a987fb128e))) (q (q (w 0x1d41f983890702 0xd1c63687bd0f22 0x120c636417988c6 0x95c0bc83e909d6) (w 0x1384010868d1002 0x1a3440084b5002e 0x5e63f884e10042 0x1fec2a884751b55)) (q (w 0x194c32687d5123e 0x4560bc8017022a 0x45212bc5510a41 0x1384010868d0716) (w 0x27e04f817903ce 0x4561a9843d0eed 0xd1c2ad8d450a41 0x13b4241861d0af6)))) (q (q (q (w 0x1fb20bcc0170ffa 0xb7c04f81790642 0x5e604f84e10042 0x1ff400b8463117d) (w 0xc26636801685bf 0x7bc13186090819 0x118c051809d1852 0x1ef404483f300ea)) (q (w 0x1a8c32083090f22 0x138401082df0b92 0x4dc0978313002e 0x4d43ea809f02f2) (w 0x295a00bc09f02f2 0x1e42b08d6b031e 0x5c28082bb08c6 0xce2010c4ed0906))) (q (q (w 0x1dec01040758576 0x22615d8ca88043 0x4bc3bd826d034d 0x344010c61d0042) (w 0xf0c010409f8b92 0x3842318c848043 0x8409787ef056a 0xfda010c017013e)) (q (w 0x843fe83e90402 0x86276848309e2 0xaec52b80df0219 0x3e43c084631ad6) (w 0x10cc1a48890813f 0x42406184410816 0x5c30e846300f2 0xe22010c021025e))))) (q (q (q (q (w 0xd1c23180790abe 0x187436f803481a3 0x5e61968016806b 0x11b20c7c3f318d5) (w 0x1a2401a87910ac2 0x3c3058cb2806b 0xe6406c80df081a 0xaec24e84a5021a)) (q (w 0x1d6320809f00ea 0x1d466682010111 0x187401a846300f2 0x190401084ad002e) (w 0x4bc044403582f2 0x12d44008017006a 0x90c3f840218042 0x843ea4035802e))) (q (q (w 0x4c55a8b5280eb 0x22606681031b22 0xd43b5800300ea 0x1a5c35d40218042) (w 0xe2c6518074806b 0xe3c4a040218042 0x18ac13882ad05de 0x5e616b8874813f)) (q (w 0x36320d3c0210fdd 0x110422280130066 0x94440e42438206 0x27c14142519022) (w 0x944136c2ad04e2 0x1d6c51042518c3a 0x69c31582ad1422 0x5c00182430186)))) (q (q (q (w 0x207215dc0750c3a 0x5c30e8811006a 0x1a5c46c40358042 0x5c3f882eb0d92) (w 0xb7c5be882c85bf 0x247c4184035806a 0x69c15d803516fa 0x5e60bc8762806b)) (q (w 0x5c01a81a70c3a 0x11cc536403580ea 0xbac15b8ad114de 0x5a440842bb8d1a) (w 0x94612885c90576 0x12b412881691041 0x187413681a682d3 0x5e44104251802e))) (q (q (w 0xd425a816904a2 0x1d401080170c3a 0x30c0d587fa8043 0x8403a80030486) (w 0x6aa01ac017034e 0x12d4136886317ca 0x18740d382d5006a 0x1d8a010c021002e)) (q (w 0x8409a81a715d6 0x5e00b861d00ea 0x1f6a010c1650f65 0x204201ac6950072) (w 0x1fda01cc6950072 0x18743e54075802e 0x1cd20b4c45f0942 0x117c200816907f2))))))) (q (q (q (q (q (q (w 0x1d40b4c4a10d2a 0x69e1ae8e5282f3 0xfac18f80910369 0x15e43b781e903ca) (w 0x318c1d087270e6e 0x165411c8d3b1436 0x79634588888123 0x1cdc3b788f507d5)) (q (w 0x90e2ea85d70ad2 0x34ec2b58569034d 0x62c0d3c921137a 0x1a64158418b8b2a) (w 0x20a2128c82d0fce 0x1a640c5ce690316 0x94600b8251109a 0x9b60bc884d00e9))) (q (q (w 0x1df20d3c1a71435 0x19ac16b831f025e 0x183c19a8b8d0aca 0x128430e88c9177a) (w 0x69a158c23908be 0x1a2c15887eb0b2a 0x1fe43f6823900ea 0x1fb4128826d0ffa)) (q (w 0x20b20d3c17900ea 0x5c13686990316 0x62e03a87ed02f2 0x9461c4804306fd) (w 0x90a136c1790ff9 0x165c40085951a76 0x69c426868b002e 0x9b411c807502f2)))) (q (q (q (w 0x21720d3c7ed0316 0x1a2c13681a70122 0x5c326818b109a 0x24603a87ed02f2) (w 0x2420c5c0f10551 0x1fec03a84a110de 0x69e0a58ce68123 0x1a6422f814b0ded)) (q (w 0xac603a826d8942 0x174c699856900f5 0xac615887f080f7 0x248448f843d1a79) (w 0xb8404842bb8b2a 0x7c3a042df80ea 0x2d845c6831703ba 0x31f4466856505ae))) (q (q (w 0x1faa170c4a10c3a 0x1f9c55982e10576 0x37e416f87e302d2 0xac403a8091034a) (w 0x1d443f87d482d3 0xad423080ce8577 0x2440f28821019f 0x79615d816900ea)) (q (w 0x1f643f5809f1199 0x1284048861d03ca 0x1ea04fc16900ea 0x34ec1ab84ad1836) (w 0x247c2cb8145137a 0x33c40e85951242 0x33e2508461034a 0x118406788af1031))))) (q (q (q (q (w 0xc6c6648a1a819f 0x4bc0a487bb047a 0x247c31984ad09f2 0xd5c03d83df10f2) (w 0x24842cb89bd1a76 0x165425081a50c3a 0x33c3f187e708be 0x2440b482bb013e)) (q (w 0x2b3a03dc0750562 0xe6204fc0cd0a62 0x342a067c3f107f6 0x3a0c6884169882a) (w 0x1a9c20a88a504d6 0xe6c00f833d0e92 0x15943da8b61171a 0x18740018c7d0d16))) (q (q (w 0x37e42508505002e 0x2b4c3fe88010b2e 0x1e7a0f2c17900ea 0x7963fc81e5002e) (w 0xd5c1218af30ca1 0x248469d89bd06ba 0x5c3fe85950b2e 0x2443fc809f034a)) (q (w 0x1ec0bc82b103ca 0x5c3c48074802f 0x1ee1108316802f 0x335a048c0170ff5) (w 0x27e30986090ab2 0x5e63358a69050d 0x5e43cc819b1281 0x106c1a0887f02f3)))) (q (q (q (w 0x182430786170c26 0x187423088c9177a 0x66e03a84a10122 0x244401874700e9) (w 0xd603a819b006a 0x340c01a82e50fe1 0xd603a84a10d2a 0xd401c812d11b9)) (q (w 0x128434a8d030a02 0x183c127403580ea 0x2c34474866903ee 0x128430e869905d6) (w 0x185c15f8b728073 0x117c2508a350072 0x5e201cc0750516 0x185c309841b0682))) (q (q (w 0x28d45de86090c1e 0x4b622f84a10c3a 0x10b467c82ab0149 0x128434c82eb0a96) (w 0xd401c87f108be 0x250201ac0750336 0x184c15f894b0e0e 0x117c51a83dd17d2)) (q (w 0x1a542508d030aaa 0xc4c03a819b0122 0x6740c54035806a 0x24401a812c8073) (w 0xb5c4d6403580ea 0xab43178d9c814b 0x27c3cc412d832a 0x24401a845f146a)))))) (q (q (q (q (q (w 0xd3c294403580ea 0x12845f4409f82de 0x1484010858900ea 0x14243d983470aa2) (w 0x8630e8091006a 0x1ef201acb470481 0xf542e14075826e 0x1d0c22882170a82)) (q (w 0x18ac34086830c1e 0x5e607488b48123 0x62e2648459088d 0x1c1c2a1895903b1) (w 0x361c30686470c92 0xbf434885ad1456 0x1c3433d85468337 0x796037810c833b))) (q (q (w 0x28fa121c48d0cb1 0x1804223424f8b5e 0xaee012800e8563 0x13e216fc1751ba9) (w 0x15d2170c4c50932 0x159c2ea42e5874a 0x150c025819e85fb 0x281451943098a8a)) (q (w 0x2b2a18dca4f13ae 0x843f9432d8d16 0x24bc42343338006 0x31c46d985068673) (w 0x313c224837506f2 0x209419c87c6867b 0xccc20083af067a 0xb5c27b8149025e)))) (q (q (q (w 0x13ec0a5811d0232 0xce6321849b0cce 0xccc19c89150fe9 0x47422587f48673) (w 0xce42fd86010902 0x126c27d86430666 0xce600187f4823b 0x111a19ec04b0551)) (q (w 0x37c433a434f86be 0x131c22c834e86f3 0x2d546a982ba869f 0x131c22c83ef06be) (w 0x111c309854c8717 0x184c223438f8c5a 0xe963148cf6873b 0xac208ec4c30239))) (q (q (w 0x18a40c542b18bf6 0x16e41b58c948317 0x4e00981028777 0xd5e0c283571b25) (w 0xf0e16d82d91a81 0xf765fe8b190e39 0xfae31484c91c2d 0x19a433586410d45)) (q (w 0x2f540378bce87e7 0x35c21fbc1110216 0x112a1fcce4b0096 0x18143078633176e) (w 0x10b62b2865c881b 0x9a41bd843b0521 0x6c62987690e42 0x12ec23587650ec2))))) (q (q (q (q (w 0x15bc1d3863510da 0x10d624383908037 0x40c01880330a75 0x3bc05c443b950e) (w 0x24f205cc42104f2 0x4c08182690062 0x2ad45b88291052a 0x182c30b8446887b)) (q (w 0x20540018812888b 0x11ce001882488db 0x125e31c86370795 0x129600180211069) (w 0x319422e844d0575 0x1c62226c3650c5a 0x139e1ac87571b8a 0x5545b081e1035d))) (q (q (w 0xa4c134871889ef 0x139c2d487c50f52 0x15ec45544e78006 0x147e1d38d5a8a03) (w 0xe92169c2d30979 0x8e417e43a58992 0x10bc241865c8a63 0x14a228ac3350a2a)) (q (w 0x1a244f845418b0e 0xf6c667454b8c82 0x1536095862907ae 0x112410c83d70249) (w 0x15a624f89d287af 0x62211fcb47047d 0x2e4c29b45798062 0x121c59945878a72)))) (q (q (q (w 0x169e0a589d88b1b 0x13ea2d5c3ad09f5 0x18d400245c38932 0x1a4c0a58c54800b) (w 0x177620189aa8bab 0x181622d80e31219 0x18fe05d80bd0d65 0x161a324c6351329)) (q (w 0x194e3b286518eb2 0x30f2334c4c71879 0xc04178466b8986 0x24fa180c2cb03a6) (w 0x166c45b466d99b2 0x11c4f6467b9c06 0x1ad613882ab1346 0x13ca35dcab316a5))) (q (q (w 0xdac12746c7891e 0x1b2611c81ae849f 0x1b361ea83d90891 0x1b7e316836b136d) (w 0xe0a376c41d1495 0xfb2030c36900c2 0xfb627984ed077a 0x38fa37bc4c318e1)) (q (w 0x2ac279470786ca 0x16142b9470d891a 0xf461e884088ae7 0x1462204c9b50cfd) (w 0xeb41c445858b36 0x1cbe08f84fe8e4f 0x194e5128b750ca5 0x2d62328c6510e39))))))))) (q (q (q (q (q (q (q (q (w 0x7745b04735952a 0xb7a39dc56b1436 0x8ec6c242df84d2 0x93451e86d28e83) (w 0x1b4e1a08398849b 0x236a127c62d049d 0x8842f247478afa 0x11743188bc48e93)) (q (w 0xe641f784a88ea7 0x1a4460b43ef875a 0xf3c43d88768953 0x6404b43cf87a6) (w 0x15fc46d401980aa 0x1d6e2b38e64812f 0x9323b0c5051599 0x196c357424d8d2e))) (q (q (w 0x21c37a46af8c52 0x19c237ac24b028e 0x1aba338c68d0c52 0x38c49546af8d1a) (w 0x154410b85488ec7 0x171431683650a12 0x132419642178b82 0x1be0378bb0865b)) (q (w 0x194a164c2690591 0x18a44f045499586 0x194e2d984d90b83 0x2a92127c54f049d) (w 0x18a454e4769817a 0x9e407782a48edb 0x36946d742798c62 0x14760f1851c8edf)))) (q (q (q (w 0x21d43bbc1df0639 0x2d123bcc135087a 0x1a444b2477b8c8e 0x10f60ef843c8f03) (w 0x24e23c3c68916b9 0x19043408ca50436 0x2e1c35683dc8f13 0xde62ca83788f3f)) (q (w 0x33722e2c21b0b89 0x83215ec2bd0286 0x397a106c2cb03da 0x11e21b4c62f06d2) (w 0x7ec14344798846 0x15120fdc16b0a46 0xa0c14b83070b8a 0x1716138862f016e))) (q (q (w 0x9c4141829b0d71 0x272c10d82a88537 0x17120ccc62f0332 0xf541658399146e) (w 0x142431787ad0552 0x183c0ea862304e2 0x108c05a8421083a 0xb2c14b82828437)) (q (w 0x1b6c2c7429784e2 0x9f429385230766 0x18bc05b8a1505ce 0x183c0ea86230a12) (w 0x108c05a8421083a 0xa5c10d8544816b 0x188c284862f016a 0x271451b8398816b))))) (q (q (q (q (w 0x192c3d6854507aa 0x9c405a861912ba 0x75c311862f0a12 0xb44166829b03aa) (w 0x142431780b50c32 0x7ea05ac62304e2 0x3ac0cc40b78c46 0x142405a80b703b2)) (q (w 0x14241b440b584e2 0x20fa05ac0b5001e 0x2d205bc84b0006 0x2f8205ac5090d7a) (w 0x264400741998c46 0x15020fdc00f02de 0x188c0b78399069a 0xabc2d1850e8437))) (q (q (w 0xe213ec27108fe 0x154c3f640398c5e 0x1f7400187de852f 0xb2e19c87f28537) (w 0xaa205ac5510169 0x2a441e142cd84e2 0x18d43ad89db0b3a 0x18841a3809685a3)) (q (w 0xcc018898e812f 0x50c15c83288063 0xb41d3893486d3 0x11ac31a888f0cae) (w 0x21b41e386350cb2 0x156c6fe402d918a 0x27ac34343a78af6 0x25b21eac6330bda)))) (q (q (q (w 0x195a211cd65167a 0x150616d831703c2 0x239a00bc52d002d 0x132c4d045538c4a) (w 0x1716232873c8b47 0x1e8a325c61b0db1 0x50c09e46b98292 0xdbe24f836e827b)) (q (w 0x230204fc623013d 0x107c33546d988be 0x17760a485dc8cd7 0xf3a36dc4590e0d) (w 0x31b40b843cf89b2 0x6e631281b882e3 0x15320cdc62b0335 0x1a6c18d454d89be))) (q (q (w 0x1c1e1a187468637 0x138423281f309f1 0x151410583088e7b 0xb6c69b420b8bca) (w 0xf2c24981128eb7 0xe62249c7310efe 0x1b6c12782770686 0x74e0e98a088db7)) (q (w 0x1dfe31b846b0cb1 0xa823d1cca10b4d 0x208a3d6c2ab05e6 0xd2c293447388e6) (w 0x39c00747b38aa2 0xb0e16182908f6b 0x18b428485511165 0x5941ba820a8f77)))))) (q (q (q (q (q (w 0x1bac284862d0a86 0x82e311854f11b6 0x3346018d9f0881 0x132c2d589d886eb) (w 0xc01088388a87 0xf0468745ab908a 0xefc1de88b68dd7 0x1fcc00b87fe877f)) (q (w 0x170e26285c2802f 0x1efe27d83ad09fd 0xd423e0c17d06f1 0x2fca3e5c37f0762) (w 0x2ce2402c41b0932 0x2036071880b88ba 0x11743b1484d89ba 0x191c26b86808ec7))) (q (q (w 0xede1db80a089af 0xc2437c55506e5 0xd946d34031805e 0x21de650802490e7) (w 0x21fe20d84991191 0x2d3c443c35316a1 0x226e2fe8b0a9113 0x249a44ec601197d)) (q (w 0x108450c48a584e2 0xe62455c45b01ba 0x199c3218a5f06c2 0x1a8c30f84f30906) (w 0xe6c6b285c91506 0x1c3c38b87370f62 0xd743b881730312 0x1ffc53a82c519fe)))) (q (q (q (w 0xb5c337831309c2 0x1de406481df121e 0x4d443a831d167a 0x123c32a439b8a5a) (w 0x108c37383cb0e1f 0x18d446282d90ee2 0x243c59e852d0736 0x21d409a831d03be)) (q (w 0x8b459a439b8ff6 0xe4454186c68847 0x1b1e6ef84b3095e 0x169a39bc4011841) (w 0x169e34d840108b2 0x341a3bcc3030f01 0x1cc453147818d1e 0x22be09a8adc90eb))) (q (q (w 0x22ce2b3858d1505 0x19f245bc9930521 0x18fc39048bb8bfa 0x230628c8654917f) (w 0x36c212dc57f04b5 0x15d63d283910aea 0x6720d3c69b034d 0x3d4048419d86ca)) (q (w 0x1e9632086a48123 0x123c27583a10ca9 0x232620e8cd4918f 0x14ea2bac7230ae9) (w 0x102c2f982931642 0x7419f440b8bee 0x1c8c3a68a8314ba 0x28942798ced07ba))))) (q (q (q (q (w 0x18f416448cd836e 0x23662be85e48593 0x12ce1f084b309d5 0x3072444c17d1111) (w 0x1040d1439d873a 0xe5e1cb877a8347 0x174c2eb81e1047d 0x8fe066829483c3)) (q (w 0xbac30f8a7704b1 0x237634a89108ef7 0xc2246fc2b9139d 0x189c2d685090a9e) (w 0x14de1e085368613 0x19d21d1c3a312dd 0x1ffa471c17d15d2 0x19a41cc48e58042))) (q (q (w 0x35c5a946698cd6 0x14242a781988cd7 0x23a62d68e2c8333 0x18b41b284590739) (w 0x23ae34a8918873b 0x320216fc26b05bd 0xe5a476c271055e 0x313c00748f389a6)) (q (w 0x235e24f88d691eb 0x3b444948f788ca 0x24061b1837e91f3 0x58c15e813d179d) (w 0x50c6e0413d9c82 0x9fa15ec2b908ba 0xbac58f88a314d6 0x12c02083809213)))) (q (q (q (w 0x24462d382ca921b 0x2446488849f034d 0x52c22f869b175d 0x69a48ac2cb0732) (w 0x1ff416589150932 0x245637b8398834f 0x69e3fe85a7034d 0x69a46bc45f11ad)) (q (w 0x1fd20d3c7fd1222 0x21b425a8911920a 0x12343f949178ffe 0x69c48b87f69233) (w 0x1f3c09089a2922f 0x245c40082ab139e 0x1dec45049178ffa 0xaac48b869705d6))) (q (q (w 0x1294420477b8ffa 0x245e19987f49143 0x1c8a1a6c34d0731 0x1adc363491d85b6) (w 0x248e2b389449243 0x225a055c0ab0dcd 0x159c1124897895e 0x151c1d58386844b)) (q (w 0xb7c14a43ab870a 0x1ed45ac42df8522 0x151c06e8b588a8f 0x1ed60718afc8a8f) (w 0x159c54585151245 0x24964f98a168a2b 0x12342b381cb1629 0x21c18881288397))))))) (q (q (q (q (q (q (w 0xfc02383aa8253 0x2740f7807e808f 0x2f2c3de407f8146 0x39fa04ec7fd0ff2) (w 0x28e14882df0ade 0x1da20f7c59b0795 0x2e941cc43ab97b2 0x24be0b98c98924f)) (q (w 0x1b3249ac5d10365 0xcb41d283cf0e5e 0x132c421432d8992 0x1084076844a874b) (w 0x4bc6e9813881db 0x1b260be86c8879f 0x21f21cbc629072d 0x61445f46cd893a))) (q (q (w 0x11743da41838306 0x29c4224418586be 0x1cbe2aa8c5e86bf 0x19fa1ffc3ff11d5) (w 0x10fa33fc5b518b6 0x504034443f89ba 0x50624384ec80d3 0x175a43ec30f09ad)) (q (w 0x6d22ebc59d1532 0x14243d948eb8476 0x21b41e382d28f67 0x1a0a169c6350cea) (w 0x1e9631386870f4a 0xfac34584590659 0xfae16b8922865b 0x146437383370449)))) (q (q (q (w 0xe5a112c5671b62 0x13fc6008ca104ee 0x184c61443378992 0xdfc1c4804303f6) (w 0x1bd44bb40438dda 0xe5e16c891c86ff 0x1a1a37ac4dd1b69 0x16e42ac838f13de)) (q (w 0x184c3078449182a 0xe3e1b2862d088e 0x3c343853f0049 0x183c2248d3913de) (w 0xd9431684470842 0x15bc6d68ac4804b 0x5345d9453f8ace 0x19a43cb842e8b73))) (q (q (w 0x235c20c84310bf6 0x2cc240442f88b2 0x10bc1cc84c318e2 0x10c42fd85fd069e) (w 0x2ce20c845911ae 0x127c24c88f90731 0xd2447a434f8166 0x2b1c26382b10866)) (q (w 0x126420c84590732 0x2ce1a780b3093e 0xd3e24d84a3158d 0x223c6df877f0a3d) (w 0x8fe0be823e885f 0x18a432384d30cf9 0x27c430882868903 0x130e31182eb0d2e))))) (q (q (q (q (w 0x109228fc0b5004d 0x156c2904669842e 0x6233ec3430afa 0x66120808307ce) (w 0x1492041c0530369 0x36c20dac55f02ca 0x1cca3bfc38d172e 0xbe420447338906)) (q (w 0x19842c744099136 0xec13580d48f2f 0x5f45a7828f052a 0x1b8e38e844f0dc6) (w 0xaa18dc14b0635 0xae0b6852903fa 0x1fd20b6c17d0ff5 0x1e5c14341fd8042))) (q (q (w 0x31b4015816f013e 0x18841c98363001e 0x156c1c086130c2e 0x314403784630712) (w 0x1b243f7402b868e 0x27e3f687fd0ff6 0x14f427985cf035d 0x209c416881102fa)) (q (w 0x54c04f88b11056 0x434294812f0572 0x23dc24183b50212 0x1884286827d18da) (w 0x156c06886130c12 0x243420d839906a6 0x106401583730092 0xd1c1c083890aa2)))) (q (q (q (w 0xfbc628806f08c6 0x89c003402b8836 0xae0158c6c800f 0xae015841903f9) (w 0xae01584631851 0x1be3ea8d7f0f79 0x1fd204fc41b1851 0xfc448040d19986)) (q (w 0x1bb4007427d8732 0x9421b9c34706c7 0x225213ec27d07f6 0xdca1c9c6bd0c26) (w 0x156c1c9834704fa 0xac3ea409f813e 0x1be015806e84fb 0x1bc241841b19a9))) (q (q (w 0xfec1cc83df080a 0x27c22f87f707e2 0x27c22f87f680df 0x135c2ed86a886e7) (w 0x10401f82a88727 0x12419e42a98706 0x15fc0b585248093 0x27c22a87f4867b)) (q (w 0xfc61b98c4507df 0x257c65e853510c1 0x1fa406684751a4a 0x15ec1f784b507e2) (w 0xfc61b9855b0056 0x14ea0dac347036a 0x6c60be81b10aee 0x39621fdc807108a)))))) (q (q (q (q (q (w 0x257c44b8cbd02f6 0x218431a8c8d118e 0x1fb406684b5047e 0x6d41fd87d50042) (w 0x236c292850302a6 0xd1c31083f10a42 0x27c22a855b0056 0x1fea0dac37300de)) (q (w 0x1bc2ad83470362 0x1c3c43041b18fda 0xa4c44b853306ea 0x17b42fa80cd1806) (w 0x33fc6f143758be6 0x195c0d7848f090e 0x5f4435852b0caa 0xdd43eb87e50fd2))) (q (q (w 0x140c65785210aca 0x6c42fa85ed0be6 0xdcc2ad83470c42 0x1c620d8c0210056) (w 0x1a443d487db1c9e 0x1c7c0ee85e90b52 0xe0c02781b30442 0x14e41a983550b26)) (q (w 0x1f943f4817d14ce 0x7762e487d70fd6 0x39fc60184e50229 0x33469282930bee) (w 0x9142ed868686eb 0x5b44078d290dca 0x7743ff856506ea 0x183428185650afe)))) (q (q (q (w 0x141c23389310a4a 0xac1a381b102a6 0x6d41b9806f0ab6 0xacc30c416d8042) (w 0x19541cc863308ee 0x1a7466a82130906 0x305418486271ae2 0x25c3ff88010aca)) (q (w 0x5b4284870711b6 0x6d42ad83470c42 0x233a04bc0210516 0x1a2463d85e107b2) (w 0xd1c2bd8787148a 0x181c4c2416d8ab6 0x25e04b83ee8363 0x6c62d984df0361))) (q (q (w 0xd1c04b80990dc9 0xe4c1cc41b18362 0x156c23385250362 0x264372860d0c0e) (w 0x25c0b28347012e 0x2640da88008133 0x156c0b289308133 0x149204bc099012e)) (q (w 0x30d44174099885a 0x2ac42e341b19092 0x12d4436881e836b 0x115440a88210042) (w 0x77604f809706e6 0x17ac2f082110369 0x6d624181130aca 0x120c0da81b10fd1))))) (q (q (q (q (w 0x1d220d8c6a11002 0x5cc29c81af0b26 0x140c5f28a61059a 0x54c0b788070c0e) (w 0x8bc01085ab0a42 0x1dec64581b10af6 0xac31081dd016a 0x1bc22f84550b92)) (q (w 0x156c19e809f06e6 0x4541ea41b1868e 0x26043fd84ed095a 0x45624186550faa) (w 0xef41d084af0181 0x1dac27984ed17fa 0x172408a87f10906 0xc1c28687f50ffe))) (q (q (w 0x18ac1a3855b067a 0x1dec0158455016a 0x6c40b683730b92 0x25c3f7809f00de) (w 0x25e04b87ee813f 0x3c53080490551 0x335435e8609083a 0xcf404f806f1a8a)) (q (w 0x25c13883470ab6 0x197c36e89408093 0x92c04383b680df 0x25e0a3897706fe) (w 0x248204fc4b513ed 0x1a3c60f41158026 0x6c61cb823282db 0x73a0a0c4b10281)))) (q (q (q (w 0x15bc11a86e50c66 0x920dac1db12c2 0x9dc26484591942 0x73e3bb8318804b) (w 0x1c642f687570b0d 0x23120eec35d0cea 0x8ce390822f8b42 0xb0c14a8181140d)) (q (w 0xabc4a741818192 0x92e2d48586848b 0x892154c5950a91 0x2584727804d1abe) (w 0xb362b386350567 0x23fa184c1e90a39 0x4743d143758946 0x9b4165869908b2))) (q (q (w 0x1994556866684db 0x167c25d83c486ff 0x15541ce4383877e 0xe7672788c08727) (w 0x31606280c90d4d 0x1ffa1d0cb2b1025 0x29845b143b79232 0xe641a68bc0877f)) (q (w 0x62e1b2818a869b 0xc721e2c4650e6d 0xe4418c83971532 0x18d409b8b070282) (w 0x187c2ef89088283 0x7260e487ec87ab 0xa0a198c2590661 0x15d21ecc61f05d6)))))))) (q (q (q (q (q (q (q (w 0xed458f43ef9a36 0xfc630f82eb1146 0x1ff20b2c1650fd9 0x319400743fb91be) (w 0x107613a82848837 0x10b615c827507b1 0x1fd223ac16f1c81 0x22f45a042bd857a)) (q (w 0x12be0748d5688ef 0x50c00780df00c9 0x311441f40658572 0x10b43ff8003106a) (w 0xae415e80650aa6 0x10b63d082bc80cb 0xa415e81b90f41 0x278a014ce4100ca))) (q (q (w 0xedc0e840658bfa 0x74641a88371076 0x20ec25ac14311bd 0x74226bc2bd0006) (w 0xaf426b85c90006 0xf643ff8bdd0e2a 0xf6615c82830c46 0x135e484865b1791)) (q (w 0x11d400181b903a1 0x48c06f8c05001e 0x1ffc13a82bd0236 0x2344354860309ae) (w 0x7ac132820f00ca 0x2fc425a8715027a 0xf6413982b91c82 0x2f42032c30306d2)))) (q (q (q (w 0xc0c1b48bf103d6 0x9cc72082b9027a 0x19603284b507b2 0x50c21684610511) (w 0x2c3a014c0650052 0x119415c814d0b72 0x48e00182bc80cb 0x96409ec2b911dd)) (q (w 0x23aa0a6c02905c6 0x2720dcc7c90c8a 0xae43fe81b90056 0xa403282eb0ffe) (w 0x10240a987ed0442 0x235453c814d0646 0xbdc09e82b905c6 0x1fcc01482e90246))) (q (q (w 0x3114400409d8246 0x48e17587ff057a 0x36fc2b3801b0cb1 0x48c42a88170c6a) (w 0xbac3ff82d7057a 0x6e0148065013a 0xae43fe82f50661 0x6c01482e305d2)) (q (w 0x18943be401b8286 0x1ffc5ef84831232 0xa400d832505d6 0x19742598496813b) (w 0x120c3be41238cb2 0x189416b81ff0246 0xbac3ff880107f6 0xaf404e801b064a))))) (q (q (q (q (w 0x1fdc014842d12ee 0x283465c401b80ca 0x18cc4d1862b0186 0x223c4bc86591002) (w 0x120c0b8406584e2 0xba417982d700ca 0x309417587ff057a 0xae4014842d12ee)) (q (w 0x18c3f6401b8036 0x18e0e287ec8053 0x13641dd860d0951 0x27626e877880cb) (w 0x2b3c14a8353125d 0x3a471e4123819a 0x311c3668ac6827b 0xf1c22741438832))) (q (q (w 0x17c449b8675029b 0x122424882d282e3 0x71651387d48373 0x4ac6f080871235) (w 0x4e45c484d1061e 0x19bc09782710516 0x4d43fb81c50c56 0xb5413141d1838a)) (q (w 0x13d410e82cb1742 0x764528899b0d1e 0x16fa107c4d10c56 0x127c24c83990236) (w 0x4a208dc1d50596 0x83a094c1d708f6 0xc3c26881290236 0x117c1e74129801e)))) (q (q (q (w 0x3c407581290596 0x1fdc09c84d101ea 0xc4c0e2813503a2 0x46c04a4129825e) (w 0x265c0ff81d90c1e 0xf342c9875d1336 0x8e40da8e4f0a62 0x1ffc16587fd0ace)) (q (w 0x19bc09781390ff2 0x3c05a852d0c56 0x134447482710072 0xc3c09687ed1a86) (w 0x3ac01cc7d50252 0x1fda04ac0e101ea 0x254513811b8ed6 0x46446b8398812b))) (q (q (w 0x4bc09380390596 0x1f5409c86b909a2 0x9404a830f0236 0x6ac1388bc30236) (w 0x965138129012a 0x1d201ccbff0fed 0xabc09780e11956 0x23f44b840398072)) (q (w 0xb2c03e86250142 0x49426784cb0732 0x2984078800d059e 0x7d2006c085060a) (w 0x1041528db703d6 0x9c4006839500fe 0x21453080f10012 0x7b40fc80a0801b)))))) (q (q (q (q (q (w 0x4e40428403001a 0xe4530811b025e 0xe62006c0390faa 0x133c26282cb0db2) (w 0x182431880450256 0x34153829f0bf6 0xe408d812f01e2 0xb2c0e98c06801b)) (q (w 0xa7c4e686310342 0x2dcc1654045854e 0x223c241804501ea 0x19341898271034a) (w 0xb2c16a800e808b 0xbc203ac0f501d6 0x25f4468800f022e 0x182431882cb05aa))) (q (q (w 0x9c403a82a70bf6 0x6840e988d080eb 0x11203ec2a7053e 0xb2c312828305ae) (w 0x1fb4138807d01ea 0x116189864d00ea 0xa0c16b8ae50059 0x1fe407a82cb0c4a)) (q (w 0x11429680b5142a 0x3401c811b04e2 0xa9a022c0251002 0x1ffc48b863101ea) (w 0x187c09d4045808a 0xe4c3fe407584e2 0x68405a87f9059a 0x15942b085e480fb)))) (q (q (q (w 0x314c2d087fd073a 0x6ac12987fb0806 0x21b42c983c700fa 0x1d43ff8635118a) (w 0x132c2d188a50fe6 0x29840ed830b0626 0x245c31289a880eb 0x3d403a407d8596)) (q (w 0x4e4400804500fa 0x46c012831304e2 0xe43ea800d0072 0x2d462987fa801b) (w 0x20043f982cd0ff2 0x120c2ee4045804a 0x4e403ec88f00eb 0x2eb41c684bc812b))) (q (q (w 0x1e2c2d0859f073a 0xb6c119867510da 0x10e431a809505b2 0x17e405d871a812b) (w 0xb4c2d0840f0e3a 0x1f431a82d90cea 0x2542828b6b133e 0x1f621c86350272)) (q (w 0x177422c85550f95 0x1f43fd80b515da 0x1fcc02287fd080e 0x46c3b5828b0b46) (w 0xe401288010272 0xd842d78a28808b 0xb8446b8399099e 0x4bc3fe840708be))))) (q (q (q (q (w 0x1fec08d82cb0272 0x21b203ec039008a 0x1fe403e853105a2 0xab43f687fb016a) (w 0x9440080450fea 0xe8c5c6400d801a 0xf0c217407d8ae2 0x19d443685a10b3e)) (q (w 0x25631a807d0c6a 0x1ff404a83730ff1 0xb2c001800d18a6 0x20043b580450fea) (w 0x1772006c039004a 0x177448b40258946 0x126c4498398808b 0x245c07a8025008a))) (q (q (w 0x46c09c800d0ffe 0x3601c87d50072 0x13f42418dcf0225 0x2372012c12f07be) (w 0xdd201cc4010ab6 0x19043aa40458d2a 0x2054010846c812b 0x25ec16b82868143)) (q (w 0x3ae2b087ec81c3 0xdb2078c01b0fa9 0x18ac43e411789b6 0x5e00180168233) (w 0x15a2092c62911e5 0x13641c7412788be 0x4b622c83368253 0x1eb209dc6410ce1)))) (q (q (q (w 0x11746e041ab84e2 0x716314843e836b 0x1ba0e8c59d03dd 0xd541c1406f8cc2) (w 0x75e282843a83ab 0x1fb20f5c2550fd9 0x5743f6415f82be 0x7b612e87ec82bb)) (q (w 0x1fb20f7c25f0fd9 0x157c3f641f58aba 0x83e2ab87ec83f3 0x1fb210ec5590fd9) (w 0x9243f64233856e 0x91e12387ec8493 0x1fb20ddc1bb0fd9 0x1dc3f6407380e6))) (q (q (w 0x1e603c87ec80ef 0x1fb2036c06d0fd9 0x58c3f6406780ce 0x94e15a87ec82c7) (w 0x1fb212ac2ad0fd9 0x6443f6418d831a 0x65e0cb87ec8323 0x1fb20cac1950fd9)) (q (w 0x59c3f6416182c2 0x1c603887ec82cf 0x1fb20dec1bd0fd9 0x7043f641938326) (w 0x6fe0df87ec8383 0x1fb20e3c1c70fd9 0x6940cf41c38386 0x6860d281a0833f))))))) (q (q (q (q (q (q (w 0x158a12cc1a5057d 0x10f418c41a5834a 0x9a4371425d863a 0x188c0b2852684bf) (w 0x117403c838484c7 0x84e109819e84cb 0xa2613882af17b9 0x5c201aca990069)) (q (w 0xa4414a8269040e 0x1634089889e82e3 0xab60eb879e854f 0x18d433a899f02e1) (w 0x398c44181b282e3 0xa640af8062856b 0x57e038819d060e 0x1e920cec625050d))) (q (q (w 0x112a14cc3110b76 0xcaa15bc45106ee 0x175c37342b98466 0x18d424784b709c6) (w 0x7ac12481d8857b 0x1e40758386857f 0x21604281a0859b 0xb464248dbf1095)) (q (w 0x85c1e989250575 0x18b421285510a12 0x2cbc1b1421786ca 0x2b1c23e80b88577) (w 0x2db415b800f17ce 0x26fc31883490682 0x34e40d040b98832 0xb560a983ea85a7)))) (q (q (q (w 0x682171c0530365 0x68415042f196aa 0xa2407289a903a6 0x6c31582af04e2) (w 0x47c0e640e58c4a 0x58c476411f8242 0x10c449682828243 0x2e415d41a18c4a)) (q (w 0x5e40ca89128173 0x27420bcc25301d2 0x85a0e9c91f0e9e 0x36e4444425398ca) (w 0x58c13f42bb82fa 0x10644df80b885e7 0xbde21088bc8173 0x214a122c6250489))) (q (q (w 0x14440314305894a 0x7ac0e4430b8392 0xc961cf8d108647 0xb2195c1651905) (w 0x83c0e34331800a 0xf0422041c7832a 0x371436743378886 0xa8410681c08683)) (q (w 0x209c04e884e86ab 0x22821b0c85110aa 0x18a4176436395b2 0x7bc18182b885db) (w 0x25dc0c681aa86d3 0xeb433f41ab85d2 0x160404a86631282 0x1fc2174c61f0c82))))) (q (q (q (q (w 0x1d4a176c54b05da 0x2dfa1b6c4d3083e 0x12041cc43738516 0xdde119827e86eb) (w 0x61e1078191030d 0xe0e30f82eb0cc9 0x29521c2c17d12e5 0x9b4411438d898e)) (q (w 0x1bc46186c0871f 0x17aa037c1f502ca 0x7ae0fa857f03d6 0xe4e0fa81650a49) (w 0xe563d3890b001d 0xdb463881050615 0x31dc36a83450956 0xb3403c8367117a))) (q (q (w 0x116431484c901d6 0x22ea082c8ab0802 0x30dc5d542cd8bf6 0x21ec69843458862) (w 0xa541a985930186 0x13240be8b4f070a 0x216043808486cf 0x328202fc5c300bd)) (q (w 0x117c27f84fb0932 0x148a1cec4d106db 0x58630d858902c2 0xe7e014806d001d) (w 0x7c60f881f70391 0x253a0fbc15d12e1 0xc3c25f40db81b6 0x22921d6c62b09ba)))) (q (q (q (w 0x3de12a819301ee 0x187c12a82ef03ed 0x6344a0828283ef 0xbbe0fb83070542) (w 0x2421ddca270fdd 0x2c0a048c4dd061e 0x77c6fd43c184aa 0x2f419f8dc6879f)) (q (w 0x4d400687d8867f 0x1b942ed8b1c87b3 0xe4c19e860d038a 0xcd40fa84dd04c6) (w 0xe4e1e087ee867b 0x60e07d81830529 0x1ffa1e0c4c10f11 0x1a3c1e043eb8e16))) (q (q (w 0xdca1e0c6290992 0xdce2e4866f15c2 0x34121fdcca11355 0x41427f44078ca6) (w 0x303420384590802 0x242082c4c90d1e 0x1ec412540918d4a 0x9c412a82ee8497)) (q (w 0xbbe3f7861f0c52 0x3741858163001d 0xc8a06ec3c901ce 0x79417b432382ba) (w 0x117407186f5111a 0x306439041e58792 0x15ac208863f0632 0x14144838b610676)))))) (q (q (q (w 0xada19dc1d7036e 0x98c35e800f01e6 0x7e430a861704ea 0x59430f828681e7) (w 0x2d9c0e142b781e6 0x25041888247163a 0x7e40b28077056e 0x18a426e87f90f7a)) (q (w 0xade30f8641199a 0x1c2418c8da51b45 0x1f540eb833b0c7e 0x141408d8a2516ea) (w 0x1ffc1c981e5056e 0x6d215bc7fb0fee 0xa3624683c9051a 0x46c2468b191199))) (w 0x33b851a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,572025879736623164),(3,508963388110790697),(5,1040455223477985427),(6,12281454625),(9,17593863946245),(11,8322342999),(12,227504470936384110036926869848439179156593069816594437),(13,1581209),(16,16980287575),(18,633893310382394418246206496801),(19,1026874047126118425),(20,84121834545192),(21,15369674905),(22,4686036006255144214588),(24,47832446869511),(26,314473646348316744244521140240),(27,1148555359436914863),(28,1139543212849668321),(33,8560320693277451485380),(34,1139543211977056444),(35,70126220915314025257164935),(36,16175112405),(38,572019282331312175),(45,144128933447737351),(47,77379554494590914934702240),(48,8560329696077518348423),(49,8560118003803140194344),(50,77077913376038259464462529),(51,9195020328),(52,972861642219069573),(53,7969952820925654245509),(54,84121834528808),(55,633901773564567415396318699560),(56,9195003944),(57,84122371432488),(58,123709487718493),(59,9731907624),(60,10268778536),(61,11878801468),(62,563017030543646797),(63,62871669612198455084646532),(64,247720521641435143),(65,216195324518277127),(66,1035919733248090153),(68,391859350760849433),(69,4685981958108659130390),(70,88859811120687052333850660),(71,549707644132965457773498335366),(72,77078319240432829802741943),(74,9445881522748867059900),(75,995409879811727505),(76,70126147029229946415054908),(78,1148550411634532545),(79,4686036006804967399511),(80,139102583701558),(81,37783101241479225107726340),(82,12684894273),(83,10805051408),(85,309512213788597724866498904108),(87,155037179535383),(88,572010484829167641),(89,15101255893),(90,15504023735),(91,139652339761278),(92,118761685950647),(96,33853944789827131569438764),(98,1751930493294796804),(101,391835709717291015),(103,16175022289),(104,15369674838),(105,8560248631284225745041),(107,2751774725),(109,9076897063741529727123),(110,574473699395963979680801947688),(112,73751042776041684797661252),(114,631425590848654830372736147497),(117,16175145000),(118,1108007568621101203),(120,1581080),(121,9076829530639987793960),(123,118209782013992),(127,68725651152941),(130,631422266302691423640609824808),(137,69827377856604),(138,2535581004224998302188050009178118),(139,118761685901447),(140,140754602909879),(141,123155503390753),(142,9445872500154771898583),(143,631425591586592153363446767767),(144,959367336212602920),(145,77077913376038250873282585),(146,9445881515601102069975),(147,1153045213960839328),(148,1148544913069760719),(150,1153061707440644256),(156,79169199546393),(157,9408979014206577369281),(158,1148536114761793689),(160,4686035998007196393489),(161,1139529467410686151),(166,33854018585813373099032620),(174,11611185192),(175,5172588922932803417538777500917800),(176,9335097462319832473640),(177,11074052136),(178,15369281576),(179,125905155432488),(180,51682885181459),(182,1148550411231813822),(184,314474553042879642188718202902),(187,100615448477828),(188,1040449723704746024),(192,2361457991251614965767),(193,31132976062808249782771737),(194,14430101657),(195,9076883578784056729640),(197,1148544913673740498),(198,100617059360808),(199,8560329700476303057032),(200,127005338427432),(201,100616522227752),(202,127005875298344),(203,127004801294376),(204,132506655170733),(205,9408924972660920164535),(206,117110606282916),(207,819750800901324841),(208,65289853518022464467083386),(209,1035927981531652233),(210,1080992019110461481),(211,15101075568),(212,76171329655755786063356114),(213,1107991623890296872),(214,1044961020786180260),(216,123617277034373528068292625),(218,118209849327769),(219,62126769430560),(220,4686035997458447384661),(221,97317853143080),(222,128104178720808),(223,6789194543930004275240),(224,8560118009300832780328),(225,8560081975006121230376),(226,1153061708514386092),(227,72846303856306410151280680),(228,8560118009300698333224),(229,6788964831207722066005),(230,631425591586592153365460287678),(231,4362444832),(232,38388006967750691788636218),(233,7969961796234306789479),(234,572025879065714767),(235,463926289104052231),(238,38387453520378738252300332),(240,279807697290302658488111005712),(242,140202162200616),(243,864774697848930337),(245,9445818459157528158248),(246,106114751537192),(247,132504104607784),(248,8744801627218558124072),(249,10805780576),(250,132506789388328),(251,139100503253032),(252,15638241320),(253,8560320698775009116294),(254,16980295893),(256,10805780496),(257,68723839295520),(260,141304224686144),(261,72846562344937014544752822),(262,12819341489),(263,132506789404712),(265,860287595594170409),(267,76775645023141755679858834),(268,67102983767830900373586054),(269,9335083949871146320005),(270,15638257704),(274,309519165702374333741468598316),(277,224855832338438),(279,69827377815599),(281,12953526312),(287,463918594066292761),(289,563017030140862524),(290,1108002618603675798),(291,97318524297256),(292,132503030849576),(293,8276030293280791453367686157418542),(294,1139543212245393585),(295,1085494519158989007),(296,1044953874766004359),(297,76775645023141755679858841),(298,12416639016),(299,9003074084491283415236),(300,864792845495762985),(301,77380144830940816776470673),(302,292764214496534550),(303,18611443501404090396009806521140846616),(305,1044961022799544360),(306,8560257632985922347048),(310,16980385985),(311,9445881522748665798860),(315,127008694296791),(316,968375087236694163),(317,76473634987712128386293907),(318,15369674776),(319,12617973924),(324,117110606323865),(326,64985408070984955601788968),(331,128108608659496),(332,77077876478042664596930735),(333,117661972496408),(335,855785096552431766),(339,309517654397570906560058212428),(340,314470925933361388378298949664),(342,2535556246633323030260554492166148),(344,1103503968993730758),(345,314474553411864067109517172801),(346,3099300728753740726280),(347,5172583969057025789912413471514664),(348,9445602264933595480104),(349,7969961783588311982121),(350,2576175538829316989266697464004652),(351,132503634845736),(353,33539064520726),(355,572024230469533743),(356,571990141984759834),(357,1753300),(358,1153061708783010014),(359,119859586490514),(360,9372081014205542219836),(361,69521425955105633276846121),(362,851271047671849061),(367,247722171512832004),(368,8302021240249244057760),(369,216195324652494855),(370,13429734148748914237484),(372,9445881522749001572557),(374,9408979020804116897856),(375,1148557007629238312),(376,569519521424225352752196542505),(377,103366442131496),(378,12953575596),(379,118211661586564),(380,16577396900),(381,12483657775),(382,563012083211083824),(384,1148556456263917743),(386,123153624596567),(387,140200551833772),(388,55529901105197),(389,574473698252265853157117050920),(390,454889953395154949),(397,132506252222648),(400,62126769381408),(401,8892375579808234537000),(402,38084705520616069168504910),(403,33853944789827131770781740),(405,125906430910504),(406,9408979020254428274903),(408,572025878998425660),(409,2072663),(411,47834259382294),(412,1753173),(413,4543792103217968166013505735499816),(414,9408924971010577965096),(415,97927603525213386760093721),(416,14905261975772955222054),(418,9003024536647971258574),(422,72846340952475784269037701),(423,1139534415615680711),(424,70126110225840185393381574),(426,4990047223805073543605530114949160),(427,463918594066161671),(430,8523726907),(431,8191327264457341583492),(432,67707778565886061436469312),(433,1148557008234356832),(435,77380661308241979623530537),(436,9445881516148374601768),(438,1153045214564884640),(439,1153045214564884685),(441,77077913299455623174258752),(442,9445881514500583702732),(443,106115489890344),(444,69826572509222),(445,563003834994483255),(447,633901773896676373164203671724),(449,1153060609606910145),(450,60480052191273),(453,1044958823038181559),(454,77380144799410672119767247),(455,1139534415010627648),(456,224306412503116),(457,140202161389608),(458,8892362091552159506578),(459,1842040971433844782),(461,38387158345440414719606809),(462,1153061707440627872),(463,84122438541352),(464,9298113876332685008950),(465,68727664648261),(466,1026944425064693846),(467,1139543212245663908),(468,508963389318815791),(469,2028468767024947253538992003530756),(470,631424986754742956026634698902),(471,633901773896676373164203933905),(475,138552692973661),(477,17114013750),(479,968374537145385126),(480,9408979022454189727959),(481,314474552415622775944287592494),(482,140203907621017),(484,12416393256),(485,37783101318059662709833774),(486,62129655373872),(487,62127776178221),(488,8855446084306689687696),(490,9408979023552828678328),(491,549710667369788644338594611334),(492,684600474036781089),(494,14610384306913283522592),(501,140203907539068),(502,101553901355201108105232400),(503,20771662165439751099645084773223088172),(504,140204712763585),(505,626471413208899039531325980860),(507,118759605141657),(508,1148550411634647175),(509,1013430877068910752),(510,972890232742617221),(511,9335137992517187469517),(517,74357129228998971589320742),(518,1130522268155428991),(523,14351972260597132320786),(525,1040449721691324548),(526,134152767963283),(529,562985690569449504),(530,130857387729111),(538,15053106167432971141196),(539,77380587588826834210062549),(546,999917878962077875),(548,999917878962077846),(550,70126220901799928511389849),(551,33854018585804027250196524),(563,132506520756388),(567,1008928926910283980),(568,14757823148216879308818),(569,117661972824128),(571,574473094970096311736594399364),(572,74357940935342691024519315),(575,125906363555973),(576,1153061708313092311),(585,21104030014089462360109902238228889646),(586,499956188252135446),(599,1108003718115483801),(609,1139543212245393572),(618,1108005919353659542),(627,1405099412452937610715205953208171797389082662),(631,4685981958111276490793),(635,463926289976598566),(640,1139543212379906212),(647,74356280539203979342659716),(650,7969952775290217078844),(652,37782363340203724858834988),(653,508942496047505425),(655,8523219974117707292697),(664,4612194985665198825513),(667,495452590437032015),(670,495452588557656105),(671,37783101318042068376133636),(672,68727664549933),(673,9445746394417134674080),(675,8523395679932774555780),(677,1148557009375502524),(678,9408807865323961450646),(681,117110606332051),(697,9445818460806594298029),(700,10847144907794660253705),(706,2576175538829833489089161882615852),(710,68726725288027),(712,633901471333153050184327233708),(715,508963389520404559),(722,563003286044188704),(723,132506252402881),(725,139103657705574),(736,9408979020804720935127),(738,140752589545625),(746,1148541614803255489),(750,123709823836305),(753,9445818464106941358256),(770,123709488152729),(799,222656809082886),(804,572025879736918108),(805,1139538264443338957),(807,9445872504003733717197),(808,272377942098587928078928166956),(809,1148557009375387855),(820,9372026980363983839438),(821,378324911237775366),(822,623995533130310267332200112324),(829,572025879736737840),(830,1099010815599329485),(833,1153061708313116862),(834,113260906021007),(853,216055242866692),(854,218254266122244),(855,9408979014206107541697),(856,213858904293420),(857,222652312633348),(858,140200686051463),(859,224851335888900),(861,391859350760636420),(862,127558718603397),(863,3252489),(864,9335137996365948010660),(865,3350793),(866,1148557008704118973),(867,15053106176229332672544),(868,4169428067157797052452),(869,1139543212245655728),(871,1819489987478298665),(872,3350799),(873,119861063303365),(875,3252501),(877,1085494519159070935),(879,8523409190731657134287),(880,26391030718471),(882,17114325164),(883,3320765255823988736044),(884,3350807),(885,69827377619015),(886,118761551593619),(887,436900846203306001),(888,3579060193706555678737),(889,3350811),(891,9076811514592278274198),(892,9408884439714383716527),(893,864760401983094808),(894,34156250045217882449068076),(895,3350817),(897,9335137996365679403184),(898,3252517),(901,140204713058519),(902,563003285440143392),(904,3252519),(905,120960574963911),(907,3350823),(909,1787960941527588882),(910,217707194990636),(911,56628540219439),(912,222105241501740),(913,224854020571180),(915,8560284664479895552136),(916,309515236103133249538357248004),(917,123709488038041),(919,1085498367583903910),(920,213861052039244),(921,9445746394409080692769),(922,1040453574210543748),(924,220458121805900),(925,572019281996062765),(926,1013431976714698905),(928,508929300431577105),(929,1130507972356915350),(930,38387564236863727164506116),(931,9003096602489420095684),(933,1148557009375387838),(934,3252549),(936,140204713058535),(940,3252551),(941,562985690569318417),(942,38085258954455229361668140),(944,563012082741321796),(945,14429659281),(946,217709342736460),(947,15052948535398095282194),(948,27808430148951558582378502),(949,83569393803297),(950,9408924967162288283820),(951,250093508868991385006808276996),(952,69827176439887),(953,1004420927289540672),(954,3318097),(957,12953510000),(958,1098999269652955289),(959,309518863434052967383548919812),(960,9408924968812025708757),(961,572024229395554336),(962,45633423810585),(963,1148557009375371469),(966,1153060605177241773),(968,139103053717710),(969,9408979022453518598337),(970,35737282355232),(972,139103322153094),(974,1157564208629399648),(976,1736791),(981,3006759),(985,1099005318040682629),(986,972895730905170073),(987,140204578439352),(988,62127776047141),(989,127008962699430),(991,9445746397715736666272),(992,572019281995685929),(994,56631425687559),(997,70126110248360382821957830),(999,1148550411030372535),(1025,8560329651539981819929),(1026,125909182669013),(1028,8560302678877800636552),(1029,1040453574142926998),(1030,127008492937369),(1062,140203236450457),(1069,119860794851527),(1078,8523849822),(1079,8892380099902751432838),(1080,563009333223923780),(1081,8560329699926614417553),(1082,3320792278522472734724),(1083,8560302679978654875781),(1084,69827176570983),(1087,123709756711065),(1088,8254840854),(1090,508960088569225241),(1091,8191327264448818110502),(1092,8191327264450965594153),(1093,9408839395470833500310),(1094,1148536666665402521),(1095,69827377725500),(1096,10268893316),(1097,123709488226454),(1099,53332421566486),(1100,69825095983126),(1102,14161477796),(1103,4649007398023202455628),(1104,139103255052384),(1105,140204712886465),(1106,968375087236694166),(1107,1148557008301686957),(1108,14631419981),(1109,1148541614467260563),(1110,119307280056406),(1111,4612122914325856264217),(1113,15053106176229601189969),(1114,1040449725516685462),(1115,47833453879318),(1116,1108009217821393049),(1118,118210855846020),(1119,3136207726600731697158),(1122,8523849838),(1124,125908847075475),(1125,122060287959175),(1129,25993934493259411985842180),(1131,15101239501),(1132,72846562326921515114274992),(1136,9445872508951536042172),(1137,572017632728244265),(1138,14295203927),(1139,134153036562579),(1144,250093509938992619872183500836),(1147,123709353992345),(1149,1044953874564694152),(1153,9297843613625530097688),(1154,14429986999),(1157,1031448024155627655),(1159,8523620443),(1160,12953509974),(1162,74357239914028594380767382),(1163,2072790),(1164,116556621946973),(1171,9408812373322709434566),(1172,100615582834820),(1173,118757524684945),(1177,74357940935341591244529842),(1178,4169455097550714748936),(1183,623995533130310267332200071364),(1184,16980091054),(1185,9408924972110560551062),(1190,4612194980717128228932),(1191,1108019661101260950),(1193,74355948497810652302508182),(1195,8855464076159572877366),(1197,77078319244940828349309135),(1198,140204578291884),(1200,563017031214440493),(1201,97311141625888),(1204,70125003331081981381017632),(1208,1098981675520942244),(1211,12953559214),(1213,563000536661000252),(1217,122606351818844),(1226,563017031214735452),(1228,75566940623001156706558099),(1231,563017030409134125),(1236,9298257997024627982514),(1239,9076798002144061317270),(1246,60480052568102),(1249,12617973797),(1260,9445746394417134698656),(1268,1153054008711504032),(1274,14966317181),(1277,124807187726500),(1278,77078319244922132490059878),(1279,15235219620),(1280,9408852906269715513494),(1283,288263915149049900),(1285,125906430869637),(1297,56631627399206),(1298,508960089911697440),(1308,1148541614467588280),(1315,3689754181594427990020),(1324,508929300297359377),(1328,12819292332),(1337,463926291654434857),(1338,558479892791279660),(1341,4612172457768974139436),(1344,572010484828921881),(1345,1837530776884428881),(1348,495452590638030889),(1352,68726255394893),(1357,508942496047636512),(1360,463926292258414633),(1363,15089819488501457166344),(1364,127008492937429),(1365,15089819488502061203481),(1368,138553499295951),(1369,5838921747),(1370,3691192339),(1376,53332421550148),(1377,572010485097603104),(1379,119861197504711),(1380,1153061709319692478),(1382,563012082607079492),(1383,47833453879321),(1384,106115690905654),(1387,9445872508951535780027),(1392,1157494381789184064),(1394,572025879736918076),(1397,16980090944),(1398,14430036070),(1399,69825296998447),(1400,15089684372816524361732),(1404,1824027674583752780),(1405,130299712094288),(1408,1783495277937418316),(1409,140202162454711),(1410,14429986870),(1411,563003284902903825),(1412,53330676416537),(1417,139102986625237),(1418,4612194980717128228900),(1419,9408974517205159870566),(1420,68725651284027),(1431,14430150789),(1432,55531578957860),(1438,69822679752751),(1441,463901001410486308),(1445,59380406231045),(1446,10133889062),(1447,56629546901545),(1449,46180696375300),(1456,59380540940324),(1458,9408979020803647135934),(1461,68726255427661),(1464,292764215503224854),(1466,463924644199129120),(1475,463926291318824992),(1476,801732003204415542),(1478,59380540940356),(1482,8523595835),(1485,1148550411634622679),(1486,56631426162767),(1487,10773348921551653765124),(1490,1148538315999994054),(1492,5172623582532897679568312717508646),(1494,33853944789819433645621292),(1503,9445872513900143747292),(1510,508960090381033489),(1513,56628540153878),(1518,117110606332082),(1522,12282159236),(1534,563000535318634528),(1540,9445881516150320775343),(1542,9445818456959444811991),(1546,1148545463832297679),(1547,9445881521099398504670),(1548,441397847553171511),(1557,1153061708313141438),(1561,70125593703468927250366550),(1563,1098997070630109389),(1564,53330676359185),(1565,9445881507353825247377),(1567,1080994217999245484),(1570,69827377766487),(1571,139102651064525),(1577,69827377897575),(1584,1135039063399170237),(1587,73752887684668677741027478),(1588,9445881516150992003248),(1593,62128917061649),(1598,1148557009039925461),(1603,30829748465705265861550086),(1608,8523251547150365376678),(1611,7084297404314439647286),(1614,563003285440069692),(1616,15101280465),(1622,8302034750497363517593),(1624,72846562344937562689806512),(1626,828762948495523990),(1633,15369691349),(1637,106115287662616),(1638,76473782561602588071436305),(1639,631423777755100336306609701014),(1655,1837521980522930254),(1656,968379483134885942),(1658,463893304023654407),(1661,47833453633555),(1663,33539064520742),(1666,139103322218702),(1675,30239120080915),(1676,47832447107091),(1677,563017029335531597),(1679,13195347542020),(1683,140202699505868),(1690,307043285955912527111399260236),(1694,69826370789398),(1696,38386900045993434027507756),(1700,885524789128048197636),(1704,495452587550908438),(1706,633901773675279406685503455420),(1708,14161494171),(1709,3542193746401240399948),(1711,572024230469533775),(1712,13195683086340),(1714,13503521126143398363185),(1717,120960574496901),(1720,1148550411634647206),(1723,9076870068535266394247),(1724,3763541157889266212870),(1725,463901001410486280),(1732,999903582089379975),(1745,160531650773029),(1746,55531914371117),(1751,2140029502325107499012),(1752,68726725238869),(1757,572013783363805225),(1759,69827377856572),(1763,68725584339012),(1768,563017030879060045),(1771,62126769537065),(1773,68726725271643),(1778,68727060570157),(1779,30829748429675369062522886),(1784,67627347927078),(1787,240189082819664412155060797484),(1788,56630687752199),(1799,37936372719621),(1811,82471828324406),(1831,68726725025851),(1841,3221561349),(1842,508966136890007593),(1843,98530332310453589293457414),(1855,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b3400f83a90edd 0x6dc1ee44078a0a 0x1f940ac81350e0a 0x101c4a6801f05b6) (w 0xcec58a85670cba 0x1fdc2468b19051a 0x1ff2146c393056e 0x258a15bc7ff0e16)) (q (w 0x9fc0e4812f05ae 0x59403c83c9036a 0xcee42c87e703f2 0x11741e480dd0219) (w 0x371a204c28b00f2 0x13cc1de889f067a 0xc337870d09da 0x10243f1811b091a))) (q (q (w 0x1dfa19dc33b01d6 0xef444f8dc7003a 0x22bc2d2870d17fa 0xc337833b026a) (w 0x7943f3433b891a 0x112417b888a867b 0x11741e480dd05e6 0x1d6412542f780f2)) (q (w 0x14145c383dd0e46 0xc6416b82f70fca 0x13cc5fe84ad077a 0x123458c800309da) (w 0xa2c19e80eb0cde 0xf2406e810e8497 0x4bc3ea807908ba 0xa2c19e80eb0496)))) (q (q (q (w 0xab43fd40dd8676 0x37409a80bd0176 0x37615b848d0676 0xc6416d82d9117d) (w 0x1fda087cb8703ae 0x3761c9828d01ba 0x227c1e38afb07e5 0x1fc2125c483090a)) (q (w 0x1caa06ec33901ba 0x3743ea828d8792 0xf3405585d8856f 0x185414340ab9b62) (w 0x159417bc6230a46 0xb5c16c80ab0677 0x8f628d823d0eb6 0xe24241833501c1))) (q (q (w 0x116420180770bba 0x1ef40db823c81c3 0x188c07980e10272 0x1ef2070c1f902ca) (w 0x101c28d865d00ea 0x1fe42b38b611c9e 0xe4c3ff80e10ff6 0xcb42648629056e)) (q (w 0x1d63f880dd0b92 0x1f52070c70b0659 0x1fe2079c33d020a 0x1fec08781c503d6) (w 0x4b409787ff0fe2 0x3cc3fe84010d1e 0x1d606e807501c2 0xd0c1be81f10b1d))))) (q (q (q (q (w 0x5940fc82630a46 0x1d416540dd8c46 0x25ec19a809880eb 0x38612481c88133) (w 0x6fa03ac0750fe5 0xc2a079c29d041a 0xe62025c0630096 0x1abc30d8125012a)) (q (w 0x722031c2eb0d1a 0x1ef2082c1ed00ee 0x43e1db87d5179a 0x1fda09cc2d70675) (w 0x5940318105021e 0x8cc00d87fd03f2 0x494253410f80ea 0x49634683f11146))) (q (q (w 0x1ffc0dfc1cb0ff1 0x1fdc03a82330ffa 0x28e403a810f024a 0x1fcc19c80750466) (w 0x4963488368821f 0x16d460485e31a4d 0x1a4463489770602 0x3ac0f7812505d6)) (q (w 0x1d603a810f024b 0x2894278824b09e5 0x9941a5841a821f 0x1eec0cb8365043a) (w 0x3c0b387b28397 0xe640ec841f04f6 0x874325861b02c2 0x1eec0c881970a12)))) (q (q (q (w 0x4a447d839882c3 0x87403c845d174a 0x11c007416786ca 0x62c50088770842) (w 0x11e22c827706ca 0x33e2268ba5019d 0x1e4c04a84d3094d 0x1a34362861b0276)) (q (w 0xe7a09dc7ff012b 0x366085811101b2 0x1a4424080650731 0x87402340658b5a) (w 0x42e17787fe808f 0x189c2848c1502c1 0x318413f4161843a 0x188c29185270766))) (q (q (w 0x65e284829702ca 0x149c2b2833510e1 0x14240b286230a46 0xf9415385a483d7) (w 0x7ac4ab84f307c2 0x205c3ec81350742 0x7c6326881d1022 0x3dc648815f001d)) (q (w 0x9c412a819504f2 0x42c10e816703e2 0xdd2085c43900ea 0x57e329868905d2) (w 0x7640f8c2730509 0x6640b28623030e 0xd544b841878a12 0x151400785ff02c6)))))) (q (q (q (q (q (w 0x9540ca827901ee 0x16b410787ef04e2 0x42e03a86270216 0x19e0338071001d) (w 0x25a2038c57919fd 0xcd43de842900ee 0xc2403886e6841b 0x2a0c38b8aa70632)) (q (w 0xa644a0810f07c2 0x83456087d509ba 0x19bc3b581b7144a 0xd9410e84390a5a) (w 0x187c3208ccd0ff2 0x42c0f2807502c2 0x2a9c049831c80e3 0xf9c09a83e30722))) (q (q (w 0x1fc403887fc8127 0x7aa038c7ff0fee 0x8a41e6410f852e 0x56438087310d62) (w 0x7c6d8865d1b4a 0x2c544a685670a26 0x123458c87e316d6 0x1d34459833e82b3)) (q (w 0xf841ee87230dce 0x22bc0db870d17fa 0x123458c8159026a 0x1d408781670ffa) (w 0x1c1439f4159891a 0x18e46d28da305ba 0x159c4ca85130cba 0x43c4148b15129a)))) (q (q (q (w 0x1d42468159105a 0x1ffa038c7f700e2 0x250a0acc5ad02be 0x1cbc0b984dd169a) (w 0x1d4038810b0b5a 0x4ec03a40718672 0xf543ff410b80e2 0x1d411986270216)) (q (w 0xecc493410b80e2 0x148c29380dd182a 0x87428481650c46 0x42c32681bf06ca) (w 0x1d403882330ffa 0x83c2f1806481bb 0x1960f786910b5a 0x1c403280dd0fed))) (q (q (w 0x1d2032c33900ea 0x1fcc1658065008e 0x19655986ac808f 0xc440438247043d) (w 0x192038c5bb0322 0x40c009871d0062 0x4c43ad81b70406 0x2444084031819a)) (q (w 0x1d0c042868480cb 0x3d41d6854d0256 0x11241a98b4e80eb 0x21e1b18826810b) (w 0x192a03ac30f00e9 0x1f32048c5090aa2 0x214210800f00d2 0x1374071888d1196))))) (q (q (q (q (w 0x187c3208ccd08ba 0x37602383bb0ffe 0x137407188ad0109 0x10e41dd80dd109e) (w 0x6c3f8884d008e 0x2e941fe839881bb 0xd9422e85470252 0x37408d83208217)) (q (w 0x18c3f8411b808e 0x3743ea8439004e 0x46c043811b008e 0x4046bd40638ffe) (w 0x9c04a87f0810f 0x10e4023811b0faa 0x18e3fb806301ba 0x1eec2dd8d89033d))) (q (q (w 0x18c3ff4095884a 0x5429f80aa80c7 0xe143648d7b0b32 0x1fbc3fd8de50472) (w 0xc84006848d1632 0x1bea055c04700c6 0x37600d80f90cde 0x40668f8d611a2d)) (q (w 0xa4c6bd85cd1cfd 0x40401d80331aa2 0x3740be8b4f01ae 0x11c07c801b1056) (w 0xce0558063091a 0x2ec394808100c9 0x14341f083e5017a 0x10e43ed802709e6)))) (q (q (q (w 0x2c0a06ec48d0c9a 0x24d2080c7d91996 0x1ca46d8817f00a6 0x2f428680bb113e) (w 0x10e43378101004e 0x13b427983e507c2 0xaac5814053891a 0x1bf2029c0531036)) (q (w 0x26544de84f70c72 0x3f46a44101948e 0x14f46bd80a90076 0x36c42e585d11aa2) (w 0x102c21580d70202 0xfa41f2848d02fa 0x2ec28683aa8203 0x1f9401380bd0102))) (q (q (w 0x13cc1de83e50202 0x10e406e805309da 0x29ea029c48d0c52 0x89c1188d510b9a) (w 0x194043c08701f6 0x1234326882b0fb6 0xcc582806580a6 0x37602380630156)) (q (w 0x281a080c3e10201 0xc0c5d48cff079e 0x1f940be8101000e 0x21a003c48d0c52) (w 0x37400387fb091a 0x11c019805300ca 0x1e26e80ab00c6 0x13cc1f4810b0f85))))))) (q (q (q (q (q (q (w 0x1234023801b0642 0x95a019c00700c6 0x159c3f185090c46 0x371c6d883350aca) (w 0x13cc1de83e5113e 0x123421c866f09da 0xce03180070066 0x2ec39480810fdd)) (q (w 0x14341f083e5017a 0xcc28f802709e6 0x18c24680470872 0x343f74033800e) (w 0x1960178d6080a7 0x398c05186e11ac1 0x1a043c48d0472 0x147c40840ab901a))) (q (q (w 0xf6458280dd8fb6 0x1c01980ab0872 0x4d40434101808e 0x42e05587d4810f) (w 0x79c09783030129 0x4041458063010e 0x9c01980070156 0x137402384390216)) (q (w 0x1b7c1cc40078fee 0x2222019c60f0c8e 0x2143fd40638992 0x21622d80e30992) (w 0x107c1678037011d 0x1a41eb836b0c1e 0x2430288b901c6 0x18a402380850a8e)))) (q (q (q (w 0x116c1dd88ab0992 0x260038145000e 0x1c2648075008d 0x3454d40378fde) (w 0xa1c12c82d700eb 0xfc0078023050a 0x1fc427c83b10702 0xac42108ca10732)) (q (w 0x4a434984451402 0x4b41b2818b04ee 0x1324023803708b2 0x1fea01bc009000e) (w 0x1c01b845900c6 0x9cc4994063808e 0x3c011889c810b 0x13e41d88381007e))) (q (q (w 0x1084650839904b2 0x9dc09486930892 0x116409683650316 0x11c01b828b00c6) (w 0x2600480070992 0x2409783210fe1 0x1c004814b008e 0x3ec14a40078ffa)) (q (w 0xde07180688013 0x1e3f980070671 0x31407e8701173d 0xc94220406381ae) (w 0x18dc73283cd0cba 0xb6c4b0856f0bde 0x398c16f40698472 0x1a6066823900d2))))) (q (q (q (q (w 0xc7203ac2db00e9 0x1d2c3ff4087801a 0x25600387f5011f 0xc3fa83731021) (w 0x204400d87d88157 0x1f3c4c189e8818b 0x56a07dc0070d22 0x6cc5d481e300ae)) (q (w 0x20ac2868173035e 0x1dcc28f8027192e 0x1fbc07d86fb19e2 0x18a421c80470cde) (w 0x3274172865c80af 0x13dc2734101891a 0x2a2455085051446 0x2a4149410b82fa))) (q (q (w 0x7464e411b84d6 0x4a6029831c803b 0x19bc5708ac90ffd 0x18fa096c0070b92) (w 0x325c384817305c6 0x19bc37d8cf100ae 0x4b4413848d008e 0x3ec3f740578252)) (q (w 0x4b402b87f7091a 0x23c00340578252 0x398c0328d7a811f 0x1944a187fa80cb) (w 0x398c16f80c30263 0x15c02380071612 0xd4c0618cce8277 0xe145a782950b26)))) (q (q (q (w 0x1fda0b0c62902fa 0x1a0a09dc4dd0276 0x13745b28161162e 0x1c2e4866f15c2) (w 0x19f41cc4167808e 0x17f43068647004e 0x1a0c34087e50b66 0x11c41586910036)) (q (w 0x250c0bfc629000e 0xd8473182df0186 0x1c2e4866f02c2 0x15c09d80470006) (w 0x2ac003405789ba 0x2042055c66f15a2 0x4ee3378ad1061e 0x84a0b0c0570252))) (q (q (w 0x1a0c5cd7107f2 0x30c0238b090262 0x11c73182df09ba 0xe12098c7f702c2) (w 0x1ffc41585c10b26 0xc0c417419181e2 0x11c0c8802705da 0xc0038159000e)) (q (w 0x20aa0acc4dd0c52 0x3f403241918606 0x250c0c840659af6 0x30c023800700ca) (w 0x194181877280cb 0x15c3378e6305be 0x1fd40988161008e 0x1a240e240578006)))))) (q (q (q (q (q (w 0xb6c3ff87f5000e 0x15c0ed8003062e 0x2ae055812c80cb 0x2ea207ec0030fea) (w 0x325c0b981af03c6 0x37467887731056 0x19bc3f7813d01f6 0x3f42468629008e)) (q (w 0x19400187f50fee 0x19409d805703b6 0x1fd40ac816681bb 0x7a432a40fd8006) (w 0x7340bf412d8cb2 0x193400387f50eda 0x1b943fa84dd0263 0x17c4319828f02fa))) (q (q (w 0x76c07e848d025a 0x11c001806500ae 0xca02bc7f701ba 0xa0a019c4c90f7e) (w 0x1844019845b04b2 0x1a3c2d68c17059a 0x1a3c1b387fb0992 0x4bc1458313000e)) (q (w 0x4a418b82d7063a 0xce19c804700ae 0x1c2e481a70fe1 0xce02b803300cb) (w 0x15e73f8d1b1759 0xe5206ec01b0fc5 0xc04a40fd9156 0x23c18787ee812b)))) (q (q (q (w 0xc5438683ec811f 0x1ac43ba879b0202 0x4062468b190e42 0x1434111822d0fee) (w 0x11c11b80070b92 0x1fc2047c08f0066 0x2ac24687ef01f6 0x252047c7f7011e)) (q (w 0xfb204ac7ef061e 0x2dac367877500a6 0x8dc24681011632 0x1fdc029c22d0446) (w 0x1c2e48047012a 0x3ec37d40958066 0x9c062848d0cde 0x1fdc0018047018b))) (q (q (w 0x1fd404780950156 0x16d44a0408f8006 0x256314854b02be 0x2ae19c83eb000d) (w 0x17c42fb826900ad 0x3fc0be871f051e 0x1fec38f810b091a 0xcc00385c90cde)) (q (w 0x23c05587f7008e 0x8dc111810080af 0xa3a047c48d01fe 0x1d443ff40ab9cfe) (w 0xe6207dc057000e 0x4062fe86470e8e 0x13ac1cc83df11b1 0x32c2085c4ad09a6))))) (q (q (q (q (w 0x257408083990afe 0x66c37c81cd0c8e 0x93c085864d0fde 0x15c2d6848d0a9e) (w 0x40600380330442 0x1fd4080830f0315 0x15c001804701f6 0x11c02980c5000e)) (q (w 0xc01980070b92 0x2a416f405381f6 0xfb418a801d017e 0x2dac36b8775004e) (w 0x2c6438e87210a1a 0xc11b8223011e 0x195200ec48d01fe 0x42c2b281310c66))) (q (q (w 0x93c0c581990416 0x16b429682210a9e 0x1fd4145848d00ae 0xcc07d8053003a) (w 0xc00385c9008e 0x2fe06e88288153 0xd9422e8613019d 0x1f6c2aa872f1736)) (q (w 0x2a4013809d0b5a 0x11c029801d0fea 0x15c01980070b92 0x763fb80fb0006) (w 0x1ef2029c40510e5 0x1a3c20084591876 0xcc0238237000e 0x740328339003a)))) (q (q (q (w 0xc0c615401d8fe6 0x5940fa81c28067 0x1c44bb8328808f 0xc0c11981ed028e) (w 0x19636f834480af 0x1ffa038c4790351 0x18a422a84470286 0x1c204ec01d0832)) (q (w 0x330c38982750a16 0x2aa45978447117a 0x189420c862908aa 0x1c600e809d0c9a) (w 0x1c204ec4550171 0x1c626e801d0166 0x189420c8457186d 0x2e603888008153))) (q (q (w 0xd610181410069 0x254a062c205089d 0xe341cc40cf94c2 0x37634a83ff023a) (w 0x3ee413848d105d 0xcba07fc9030fb9 0x16742c2410185fe 0x4a61d486508217)) (q (w 0x2452098c4d50731 0x1f2a09dc4591126 0x1c9c327413d869e 0x216a0a1c1f90686) (w 0x51430289d90a86 0x56603b8808828f 0x57e0e081a30391 0x16a0b0c01f10e9)))))))) (q (q (q (q (q (q (q (w 0x21bc069405b8266 0x35ac1a4806b1562 0xe72035c40508c6 0x183436040d38d26) (w 0x12dc3394167977e 0x1c43fa417f8b36 0x6462b387f88317 0x1ffa0cdc5ab10c1)) (q (w 0x9b441241a383fa 0x6a61c7883c834f 0xca0d3c1a71091 0x1c442240338d26) (w 0x2e43fa41bf90c6 0x205403888208383 0x21a403888488387 0x20c40388824838b))) (q (q (w 0x21040388854839b 0x114c25080dc83b7 0x286050881e81bb 0x21520d3c1a71081) (w 0x7140d3807104da 0xe1c210806683c7 0x9dc65084cb088e 0xd9410e862d08b2)) (q (w 0x2174038884283cb 0x20ac2d3884e83cf 0x211c038886683d3 0x7f600e80b683d7) (w 0x6a2102c0b90346 0x22840d380030042 0x6a60f181cc834f 0x77433c85ed0a6d)))) (q (q (q (w 0x2cc3f941dd8cea 0x2154059883e83c7 0x74400420d80e2 0xdb4093805e8427) (w 0xaf4089405f88be 0x2314436890f03a2 0x87e00e883e824f 0x17a113c48f0869)) (q (w 0x8a6349805f8296 0x85a116c8770e69 0x12643c042178016 0x20044ad84d10732) (w 0x235c3fe80eb0092 0x8f605987f48463 0x5b41cc42478fe6 0x134408c830f06de))) (q (q (w 0x1243fe41198d1e 0x1ef40a780d282db 0xd7a069c7f11002 0xd2456384db022e) (w 0x2c4c219849d0f22 0x45e30e841908aa 0x4ee07a86310275 0x53e13b83650459)) (q (w 0x8b61c582110b8d 0x45a10bc459042d 0xe7c0844117988e 0x116c07181450016) (w 0x47608e81468017 0x11438182d700f5 0x38c0c28130808b 0xccc3ff407b88ba))))) (q (q (q (q (w 0xae01587f88263 0x1ec45a86010cf9 0x51e284862d01c6 0xfda0c2c36b0f69) (w 0x27fc36042498402 0x95e25688888497 0x912131c2bb0ff5 0x1d12122c63101d2)) (q (w 0x2b3c55a8295007a 0x8e473180cd1a7a 0x15443368042807b 0x1424311834708be) (w 0x34f406181d284cb 0x95419541d38b2a 0x74e0e987fa84e7 0x9e63ff802101a1))) (q (q (w 0x59434a81f502cd 0x9ee1738ad682cf 0xb5c2b289fb0a45 0x117c65080428527) (w 0x10e1a381f9100a 0x6bc13381530339 0x3142278175051e 0xb42a082d705b2)) (q (w 0x31631a88c51b76 0x211a0cec01b0fe1 0x9e2133c0491986 0x7e4619429798a6) (w 0x59428682971986 0x2c22133c1c104ce 0x4d42a08771006a 0xe5c18c40358c6a)))) (q (q (q (w 0x1fc409a81b70d8e 0x7e40d6429784f2 0xa5c0b28233068e 0x1fdc0b6827d04ce) (w 0x9943fb40438086 0x33ec19b8e66835b 0x1d6435684151a32 0x32c211871d019a)) (q (w 0x9965b882030026 0x7ea01ec03d00d1 0x24fc03083b51192 0xd1c2a8866d0a42) (w 0x8fc3fd85090f7a 0x10c32686230de2 0x172413c827d01a2 0x3464335406182da))) (q (q (w 0x1fea034c17d1bf2 0x19342138069035a 0x34403085c904f2 0x1f52021c04302da) (w 0xf2c7324061848a 0x7ee02187ee835b 0x5b411fc239010d 0x1ad40bb416d84e6)) (q (w 0xaac4008e271416 0x9e43fd87f1013e 0x1243fe8271016a 0x314c400409f82da) (w 0x1bb4505800f0d6a 0x1fc41a3845f0556 0x2d413c87fb0fee 0x1243fe809f04e2)))))) (q (q (q (q (q (w 0x7ec068804302da 0xb5c3b583188087 0x44a024c57b05ee 0x34604c809f8272) (w 0x1fac02487ff01fe 0x10c1e487dd003a 0x92a09cc1f502ca 0xafa0b6c1f502ca)) (q (w 0x5de01481c903e2 0x7c60fa81650c46 0x1b6007806d0615 0x107417c818703e2) (w 0x7c60fa81650c46 0x3fc08982930131 0x188c0f887dd0fd6 0x1ffc0fa81650086))) (q (q (w 0x10c00e813902da 0x3fe1e487d48133 0xe1c224809b07a1 0x1b402581c901ce) (w 0x7e403c81b50286 0x594311841d0396 0x1fd407f87ff08ba 0x138418980990d46)) (q (w 0x1fec43c87fc8097 0x19340cb88010c6a 0x1c04c80ff0096 0x1e3ea80990086) (w 0x20e4025c25710d9 0x70204cc83f1026 0x1fea04dc55b01a2 0x123404d81531686)))) (q (q (q (w 0x143404c808f0fde 0x51c22e85c90086 0x1f32047c0070ffe 0x117461c82bb0ec6) (w 0x119c303807a8133 0x1d8c3e9409b874e 0x26c0a98b43046e 0x1fbc0a38099037e)) (q (w 0x354374875e8133 0x14bc13587c506b2 0x2d3c14782950b3e 0x23a04dc17d11c6) (w 0x10c00e80070132 0x98a047c7d50fea 0x10c00e845d04a6 0x266021801d1002))) (q (q (w 0x1f9c11c876b0639 0x1e04780070132 0x44c4628b1903a1 0x1c3fa408f891a) (w 0x26602187f2800f 0x90a003c0070fdd 0x1c0ce409f813e 0x138c69a40078faa)) (q (w 0x3562ca84ef096e 0x1d5c06b811b0d55 0x14f425b803b06b2 0x16540be84ef0116) (w 0xa407089408077 0x1404360806d13f6 0x594311841d03ea 0x35e02187a08053))))) (q (q (q (q (w 0x2a9c6774007800e 0x11c1ef804f09e6 0x1e0c2c981730bd2 0x29d4162835d19fe) (w 0x2cf40ef80350d42 0xc7418c80490442 0xc4c00e80f909c2 0x7d40b285c9026a)) (q (w 0x1fbc0e080430132 0x2a0441f4047800e 0x2082070c003003a 0x7407088130162) (w 0x5f43c18d648163 0x1b3c1a082c506ba 0x1ebc09a831d0632 0x20431f81c101c3))) (q (q (w 0x11c2e481350132 0x1fbc00380430162 0x1542ca8240808f 0x1ab43968aa70312) (w 0x2c0457c8cef0e22 0x2e541ae8cff0f06 0x12342458a75058a 0x1cb4120405583be)) (q (w 0x24c115863f1506 0x77c064805509e6 0x97418c8ab5167a 0x15609a831d1586) (w 0x382049c0990382 0x38609a831d0472 0x18fc070888510cd 0x7404c80930102)))) (q (q (q (w 0x11c3f781350086 0x11e00380430162 0xc9a049c043076d 0x1e0c27684f30962) (w 0x1ffc26187f08163 0x11c04c848d01c3 0x18d404f40e782ca 0x5940fa80e701c2)) (q (w 0x238204fc0470132 0x120c0498aeb0412 0x1e1468d4093808e 0x2c448787710182) (w 0x1ffc31a812d0226 0x1c04c85c90a1a 0x11c3f840c18126 0x16dc454839081c3))) (q (q (w 0x1e0c1ef85e70456 0x20656184f30102 0x1a5c175812f0201 0x76431986430102) (w 0x1a5c0b5827b0706 0x15ec07084c3049a 0x26404f80930182 0x5941bb4081800e)) (q (w 0x7404088008127 0x43a040c7ef0086 0x17343b486ad1c1e 0x23140c087651056) (w 0x5fc55a890f18a6 0x44c31a856f0ada 0x3ec417882d111e 0x10c00e84e11062))))))) (q (q (q (q (q (q (w 0x90c16b8092813f 0x26404f87ff0c6a 0x200400380470102 0x1ab2049c043003a) (w 0x17343b287691c1e 0x1dc40c087fd0ada 0x4b455a890f118a 0x246431a888f0226)) (q (w 0x26404080470ffe 0x20040498043000e 0x1fc2049c043003a 0x27e0b28aeb06ee) (w 0x19a42c983b91a69 0x2a0a060c50d084a 0x1fec06084e91556 0x122c3fe87f501aa))) (q (q (w 0x10c00e850d090a 0x67a060c0030c9a 0x16f435e807f0082 0x2442a883db07a6) (w 0x142421286690f76 0x10c00e803b0ff6 0x1ef405380030fea 0x27c06087fd179a)) (q (w 0x11c04080990126 0x10c00e8801000e 0xf2401440078fde 0x34141fa806e8053) (w 0x1f8401dc69502ce 0x1b2014c0070052 0xf2420e81f91216 0x1ff2020c1650c46)))) (q (q (q (w 0xaea014c7ff0052 0x26400187f508ba 0x116c08e40478052 0x1fe22c82ba80df) (w 0x10c02387e10536 0x2152014c029000e 0xc3fa809500de 0x1faa023c0070f3a)) (q (w 0x11c3f0829b0782 0x1ffc00380430c46 0xa40f580290132 0x1b2014c0990006) (w 0x188c1e4841d02ee 0x1f540fa81650a5a 0x1b600387f6808f 0x3f422d82bb1001))) (q (q (w 0xa3c2a0825e8103 0x18d447185a10b3e 0x7400180b708e6 0x204021801b02fa) (w 0x264014804700da 0x17dc13483ee808f 0xa3c11786eb0a82 0x20631a817d169e)) (q (w 0x102023c0470fa9 0x1fd400388510a5a 0x11c3f380990006 0x7404088668083) (w 0x6c41680430a1a 0xa402380410fce 0x21417d40298132 0x11e34a806e8083))))) (q (q (q (q (w 0x16c40ec406f8ffe 0x1f92042c1990416 0x1fd413d808500de 0x1ffc001857b0d2a) (w 0xbe40c387fa80df 0x532042c1650792 0x21b446282d905b6 0x7fc0cf4091805a)) (q (w 0x164c2a28d770122 0x5bc1a64093918a 0x38c26584d50e6a 0x18b4127854f08b6) (w 0x153c3168092812b 0x1bc04287fb0a12 0x1be04c802900da 0xa40378095037d))) (q (q (w 0x1be03680990006 0xa403780951055 0xa1a037c06d0036 0x5d416b81af02a6) (w 0xb6048802d0446 0x1fd2042c0430595 0x1be04c800300de 0xe6424880410dcd)) (q (w 0xf1c0898db11c9e 0x150443685650afa 0x188c46285930416 0x93c31a81990a12) (w 0x1bc3ea40418c5a 0x1bdc10d854680df 0x116c28480e30996 0x211c22d81850c5a)))) (q (q (q (w 0x2643f3806d0006 0x24e037802910be 0x26ba04ac3c9032d 0x25416f802d0186) (w 0x150425685470022 0x24c3ff863510da 0x7ac423845b0c5a 0x1f9c00d882d0006)) (q (w 0xa4036806f10be 0xa5200dc6230132 0x11ac33b402980c6 0xec3ff402d8c76) (w 0x6e4068403b80da 0x70400380430fe6 0x10e40b281f50076 0x5f428680288077))) (q (q (w 0x1e3410881d88053 0x1a5413d80390d96 0x96401486db10c2 0x1fea014c0f90626) (w 0x14343f980410102 0x1b401d80290086 0x6e04280b90036 0x6c3f882330635)) (q (w 0x1fc0f4402980da 0x169c0e6403b8db6 0x6c03680070076 0x1ffa003c0290872) (w 0x1c042401b84da 0x22a003c7ef0ffa 0x74a014c17d00c6 0x1c036803b88b2)))))) (q (q (q (q (q (w 0x1bcc05782908083 0xe4413482d90592 0x19bc10b40638dce 0x10400385c900da) (w 0x10e40e08007810a 0x1fbc003804303fa 0x33a020c273000f 0x12bc4a0897102d6)) (q (w 0x1be058811280db 0x18c431182af00d9 0x1c07a87d5000e 0x5cc6f8406d8ffe) (w 0x96c2c983bf0cea 0x8843e884050bd2 0x1c1388b091872 0x214c350855b0082))) (q (q (w 0x1b4337831310ca 0x4ac202815080ff 0x164c25682150bca 0xb041ae8b9503b2) (w 0x9c41df80f50626 0x8840b58a7514c2 0x2c2418c81cf0092 0x1c00680f90f2a)) (q (w 0x1ff42ad857b0082 0x1fec3fb807f00da 0x84a024c007016a 0x12602480438086) (w 0xe4365855b0459 0x19bc3ff8007016a 0xe602180490ffa 0x10411c8087000d)))) (q (q (q (w 0x123403740398072 0x108c28687f70c6a 0x104003800d0132 0x10e0208007047e) (w 0x11fc157850f1959 0x27d4003863104e2 0x18c431182af01b6 0x10e02187d5000e)) (q (w 0x1c8431f8cf50121 0x2f438e870502b6 0x1e5410184230a1a 0x1c00680990086) (w 0x20c31f40498082 0x1c140ad80490472 0x1e5405e871d0e42 0x143402184230406))) (q (q (w 0x1040038099001a 0x1fd401c84390382 0x24143f8403981ae 0xe601c87f08083) (w 0x35c01c8911000d 0xe62aa8052800f 0x38c20c88b50ff5 0x96422b804b0087)) (q (w 0x12608b87ff01fe 0x38c03d860b18cd 0x1c31280a908ae 0x1fcc3f780490faa) (w 0xd43ff40498fea 0x12408b8007004e 0x1adc00c873880a7 0x1d9c23887250da2))))) (q (q (q (q (w 0x1c09a8027082e 0x14e02987f28033 0x14140c487ab1ac9 0x2e543c180191832) (w 0x29d431e8cff06ba 0x2cf448780c903be 0x2c2412e8319156a 0x14c40a8843006a)) (q (w 0x1c0248027026a 0x253a00cc7f70fe2 0x184013803584aa 0x1c07a86310c4a) (w 0x58c14240498fe6 0x12400c40538c4a 0x6344a08bdc8033 0x9c40fb8a61053e))) (q (q (w 0x643fa404984aa 0x3c077894e8033 0x9c412a80f700a6 0x1fda030c6310c4a) (w 0x393c09340198032 0x10a036c5671bca 0x1f5408b87ff18a6 0x8d40ee40438032)) (q (w 0xe6c0db8b090b2a 0x1fbc0038135004e 0x1fd43f980190086 0x274021c7f10fee) (w 0x20e411c817880df 0x5cc0068379063a 0x9c415780e9054a 0xde441c407b8c62)))) (q (q (q (w 0x3d41528173032a 0x1ec3ee802704aa 0x18c40378823106a 0x1c02182710032) (w 0x1ffc494804880df 0xb5c54d8ae50242 0x210c00687df0512 0x1b4424407f800e)) (q (w 0x9540298be50092 0x210c420807f004e 0x9c403788251066 0x6600380190086) (w 0xf2417988e708ed 0x3ac003807908ba 0x12600387f88087 0x11741fb80a50085))) (q (q (w 0x1cc08340438792 0x1ffc30f804280db 0x6f42c84043884e 0x9fc083815d0376) (w 0xb5c2c981410402 0x223c46286a10ee2 0x10c3268635091a 0xf2400c80e30cde)) (q (w 0x10e3ea87fd000e 0x30e43de80390ff5 0x10c04d87d50ffa 0x1ef201cc7f70fde) (w 0xf24071820100da 0x162c237404398e6 0x11241bf86670cca 0x187c22e8aed081a))))))))) (q (q (q (q (q (q (q (w 0xb5c3ff800701c6 0x10c6eb87c1011e 0x19bc2e486a3084e 0x1f5400c890f0072) (w 0x1bba01cc7f70fde 0x1543f74043896e 0xe43fb8007004e 0x77c53a40198032)) (q (w 0x6600c87f08073 0x4b458081810d59 0x2f431a888f16d6 0x2bbc01c4055956a) (w 0xc7418c8b9510da 0x1e40864039801a 0x1f5412a80e908ba 0x1be15787d480db))) (q (q (w 0x117440582f11149 0x1f5431882af095e 0x1b407a8039095a 0x57416b827e8073) (w 0x3d41518a610632 0x9c401c802704aa 0x1c00c800d0c62 0x663fa87f10fee)) (q (w 0xbac0f786970571 0x1b60ae82f48073 0x1ffa039c2f3001d 0x5740af4081822e) (w 0x1fca041c2ff05ea 0x27d446540818102 0x3c13a81a0810b 0x18d45978455010a)))) (q (q (q (w 0x154c03940858832 0x1fcc119808480e7 0x3c2040c0190102 0x1c00c8085804e) (w 0x20a040c7f70102 0x8cc0f7803901d6 0x4a45ce81e08107 0x41403683288117)) (q (w 0x3c400c406d83da 0x123402a886c811f 0xd74099808a80ab 0x165415483a90e76) (w 0x1ffc02a87f88117 0x22a02ac0070626 0x1ff402487fb0a0a 0x20e14583130106))) (q (q (w 0xbd42c185731aa9 0x187c0f786970072 0x144115403985d6 0x2f340218cef154e) (w 0x29c03640438266 0x8cc18980430f7a 0x20c10e80390ffa 0x23c00c805505d6)) (q (w 0x645828081084e 0x1c04240398fee 0x2ec57840438fee 0x1bfc555813f0e82) (w 0x10c00c40518722 0x253a00cc7f50072 0x4c400c403981d2 0x32d200cc019188a))))) (q (q (q (q (w 0x1ca021c255031a 0x9540c681931282 0x22dc24a817080ab 0x1fda036c0cd1a7a) (w 0x104c47840198032 0x1c6c0ab830d0bf2 0xcdc1ad40818d66 0x32c063841519f6)) (q (w 0x3ac09e8c0c8107 0x37434a84590802 0x2418e4085800e 0x18d433a8b3d040e) (w 0xf240a280d88013 0x1f8c00c808b88c2 0xa3400c408f800e 0x6402387fc8127))) (q (q (w 0x11e3fa87ff0faa 0x234a049c0930fe9 0x6bc1478015005e 0x5c411181750366) (w 0x124023804b0122 0x12b429682d2802b 0x12bc152886d0122 0x18c407482af0f2a)) (q (w 0x6422d8271001a 0x6422d80150fde 0x1f543fa8093008e 0x1ffa00ac7d5033a) (w 0xbe00c84cb010a 0x21842658555029d 0x1141a8404788b2 0x1164059855506ca)))) (q (q (q (w 0x1fec00380190802 0xbc22c82bb008e 0x60c156402f8032 0xb428280bd06f6) (w 0x2dac0318091081e 0x231443683c70012 0x12455a86350a82 0xbc00c81e3002a)) (q (w 0xffc09d87ee8013 0x643ff84cb08b2 0x9c412a8282805b 0x6344a0402f8c3e) (w 0x9c40fb802f077e 0xb6004802c805f 0x33a022c1e30031 0x3b402180670646))) (q (q (w 0x18c412a84cb01ea 0x6422c80eb0fde 0x75c31f40438012 0x132c07a844915da) (w 0x3410187950e42 0x6422c80450fde 0x540218635133e 0x2601680090092)) (q (w 0x6400485a70fe1 0x8840e340098fea 0x34081831d009e 0x18bc0ca82a50186) (w 0x1ff200ac27104aa 0x189403240098012 0x3742016c4530832 0x118406c40438ae2)))))) (q (q (q (q (q (w 0x6421c82cb028a 0x11e3ea800901fe 0x14d40cd820f1005 0x33469e8295159e) (w 0x22025c4390142 0x1fbc031c04900da 0x954004804b00cb 0x19e02382330fe2)) (q (w 0x12c00a80170335 0x17e200bc0090872 0x1c7420981690e36 0x8bc0ea86e71a82) (w 0x267c031850500fa 0x12400482030c6a 0x19400680150ff6 0x69c3ff4015802e))) (q (q (w 0xc6c3f8401789c2 0x11c03380150032 0x11e0988008802b 0x2443684bb0189) (w 0x54023806f0fde 0x11840a283f68097 0xb2c00c804b0faa 0x202025c0090872)) (q (w 0x1f40ea8d4102d2 0x2431a80490a0a 0x19aa032c7210e3a 0x1c8c643875f0106) (w 0x80c03280678196 0xc00680cb0f2a 0x240248635133e 0x12c03187ef00c6)))) (q (q (q (w 0x1f5200ac015008e 0x1a6c02f4047833a 0x543f980190fe2 0x263fe80090006) (w 0x11943ef40158f82 0xb9c6ac404b88b2 0x86430b8023050e 0xdc445c80370212)) (q (w 0x1fec0c2862d0e6a 0xa340718605002a 0x132c30f814508b6 0x1ffc48b87d50032) (w 0x2c3fd40238fde 0x328423484bc8017 0x8e418e812f09fe 0x141cb878f0016))) (q (q (w 0x21b42ce859b095a 0x242708c53118a 0x1724326869f0032 0x1633783130012) (w 0x21b444787330631 0x143fa400b8032 0x1600c804b0046 0x2cc2b382b30fb9)) (q (w 0x6400287df0fc6 0x1c01186350012 0x187c3188038800b 0x8e00287f5055e) (w 0x8c3ef8321005d 0x8e002800d0012 0x16742cd82250ff1 0x2c46282d905b6))))) (q (q (q (q (w 0x6422d824500f6 0x42a005c0070012 0x44c46282d905b6 0x1fc2b3883305a2) (w 0x14004866f1086 0xde00380230ffe 0x1ffc01b800b0fa9 0x19bc00280230d3e)) (q (w 0x1618980090b92 0x6400481e50075 0x1114141400b8fde 0x6422c83650996) (w 0x375c16b87fb0c3e 0x96400480150ffe 0xc4c00280f90016 0x6446ed40058fde))) (q (q (w 0xcc41cb878f097a 0x21b4462859d0b36 0x2400c84e118a6 0x1ffa002c007000a) (w 0x340048321005e 0x1464123400b800a 0x159c3248d5f009a 0x6410189610092)) (q (w 0x2c31a800d0012 0x1fc4002c7f5000a 0x22005c0190036 0x6200ac00b18a6) (w 0x5600a87fb03ca 0x1405f80290011 0x120c051401b800e 0x1cd406183fb0022)))) (q (q (q (w 0xd941d284490296 0x2c004845904ee 0x215c00c80051052 0x5440c80070036) (w 0x140234011800e 0x36c405e80508037 0x1400c84e10086 0x2c31a85671abe)) (q (w 0x4400d80450012 0x102005c7ef002a 0x163fa800b000a 0x23c41b400b8262) (w 0x4600380050006 0x17d40008de7051d 0xe8c59885171b5e 0xb6416d859d1a82))) (q (q (w 0x44c6df88c510da 0x314c31a80050ace 0x200a000c00b0012 0x442b8011043a) (w 0x2c0048c53000a 0x940d64001800e 0x12e46eb831d05b2 0x21b433d859d095a)) (q (w 0x640008239118a 0x1724189869f000a 0x19bc005864d0012 0xf0c43640018fde) (w 0x159c31a82c71662 0x270c00480050016 0x159c0898dbf05ae 0x2c00482550092))))))) (q (q (q (q (q (q (w 0x1bc13f40118002 0x19c388808d02a6 0xb643ca8c530e3a 0x8e403a831f05ae) (w 0x4145800d0022 0x2c00280030012 0x281c1d183088003 0x6400184e10926)) (q (w 0x159c31a82c71abe 0xb0c00480050016 0x36fc00080cd1132 0x1400580090ace) (w 0x1fbc0008049008e 0x1fc41558bdc8023 0x421c82cb04e2 0x12457282d70022))) (q (q (w 0x6004800b000a 0x702002c1ab00e5 0x410240098002 0x1e1c344826e8017) (w 0x89c0d886e68023 0x2ff46fb4015890e 0x2dd4583801509da 0x562828203170e)) (q (w 0x21d46d783e50f71 0x4dc00a4019803e 0xf242318249002b 0x22c3ea401b8faa) (w 0x87c005801b0fee 0x402480090006 0x1afc11383dc8037 0x4c00a805d0d86)))) (q (q (q (w 0x4d45ba8b870206 0x561ab80cd0a0a 0x197431b8a911ab5 0x36bc16d89610f72) (w 0x8c2011c5671c9e 0x7c01140258002 0x2b345b085970752 0x9400185050ace)) (q (w 0x1fbc32680150fee 0x2c001821f0036 0xe00080090092 0x2e00787b71331) (w 0x15431583070541 0x9c40e2884b03ee 0xd200ac00104aa 0x4434862b0c4a))) (q (q (w 0x18400a802117ca 0xc138825500a6 0x6e0008800802b 0x2e31586250015) (w 0x2c0c989a90541 0x54326801b0c56 0x142c189862500a6 0xc12a82710a5a)) (q (w 0xe0008213000e 0xc1c0ae80f312e1 0x64c15282a1007e 0x9c431280530016) (w 0x47a005c62b04aa 0x74010831309c2 0x1edc088810d03e6 0x1fec3ea807908c6))))) (q (q (q (q (w 0x74001831301fe 0x22200ac01b0012 0xb84369401f826a 0x100c0c7814902b2) (w 0x68c01887bd00ee 0x7c3fe87f708be 0x1c43fd821d0246 0xc3f7801d084e)) (q (w 0x5600a801b0012 0x142c431800b0039 0xa1200fc0070002 0x74183862502ba) (w 0x7c0ca8c910036 0x95413880030626 0xfc0794003802a 0x189420e8281001e))) (q (q (w 0x2d82007c25504e2 0x159c3b0859702c2 0xe00187f0802b 0x7e3fe801b024a) (w 0x2d8403e86390031 0xea42cb8015171a 0x562b3858d0a0a 0x4cc02d8ab30229)) (q (w 0x543fd80570f7a 0x3c402487ef019a 0xc00480210ffe 0x400f821f0036) (w 0x87c00182290fee 0xa42001c0010036 0x3a00acacd0bea 0x3244152830702ba)))) (q (q (q (w 0x9c4029862b032a 0x1ad4002400f84aa 0x18ac007850b0016 0x6c10f800304aa) (w 0x72001c001000e 0xe00d8003084e 0x1c40108011108d 0x87a002c01b0ffe)) (q (w 0x2f4c001400b8002 0x224406f806a801f 0x193461c87bd1256 0x1fc400184630872) (w 0x2400587f70ffa 0x3c400580050faa 0x141e287fc800b 0x992002c7d50036))) (q (q (w 0xc01380cd026a 0x5cc0be89fd000e 0x2d4c67d811b06a6 0x33409a80cb0026) (w 0x460038003004e 0x3342aa800f0ff5 0x3e0038003004e 0x17a43fd85931aa1)) (q (w 0x3c20282610246 0x1a4437880cd0f7a 0x1c00180270fe2 0x6c01380210022) (w 0x1fbc0038003000a 0x13ca007c7fd0fee 0x1b9c11380119522 0x2e1c2fc86390e46)))))) (q (q (q (q (q (w 0x6600184230a0a 0x646bc848f0021 0x1447280268023 0x19aa00cc0070006) (w 0x30c0638b8902e6 0x4d406582710516 0x40018005004e 0xcdc008401f800e)) (q (w 0x2d4c20a80ad19f6 0x1fe400f88970026 0x9c09a80cb0032 0xc003800f000a) (w 0x1fdc007877b0fe2 0x8f404487ee801f 0x14347839d025e 0x4643fe800f0036))) (q (q (w 0x87c3fe801b001e 0x30c44040058002 0x1ef43fc892b132a 0x118c100877d0906) (w 0x30e43ea80070c4a 0xc3fb80210ffe 0x6c00287ef0316 0x464428002801f)) (q (w 0x440ed803d0609 0x205a008c0010006 0x460018011110a 0x3c00683210009) (w 0x394001400f8006 0x4007821e8027 0xe6434f85c4801f 0x212c43f88f70042)))) (q (q (q (w 0xc4c00285c90fd6 0x400784e1041a 0xebc61f82508033 0x31f43cc8641114e) (w 0x117c312868b0942 0x288c015401f800e 0x35ec027838706a6 0x14b40d2823902fa)) (q (w 0x21fc650845f0b92 0x1f543f780070006 0x8400987d48043 0x69400c845f003e) (w 0x3c00285c90a5a 0x10da009c0070006 0x2aa00fc0070d16 0x1d7439e81750906))) (q (q (w 0x14c43f782db05b2 0x133402485150ace 0x23dc65083990772 0x4001845f10fe) (w 0x117c00f87ff0faa 0x1411c80870b92 0xc00c8013001e 0x9c0ed400b8016)) (q (w 0x3e0008003000e 0x14008823f0005 0x2cc0d140118016 0xf43f740138022) (w 0xc00284e10012 0x2600880130016 0x3400283210005 0x26000821f0012))))) (q (q (q (q (w 0x2e000800703cd 0x87a006c009008d 0x4006800f11ca 0x4e00487f08023) (w 0xa540bd8b4b0d75 0xc00280cd0ace 0x10541bd4019801a 0x55428982b50eba)) (q (w 0xbf41e6801502ea 0x16411d874114b2 0x40028567019a 0x6400740158006) (w 0x1fbc0088049001a 0x2f7416a8284801f 0x6613886250556 0x4e00280490026))) (q (q (w 0x3c0088001043e 0x2447281a8801f 0x400784e1043e 0x5f44438a728023) (w 0x114c265802d10c6 0x2c007821f1096 0x175200fc0030002 0xf7c19787c7012e)) (q (w 0xbf42e982210476 0x1a4c01983030b26 0x159c0a5801f00e2 0x140e6800b0386) (w 0xc008800f0012 0x8a442e400b8002 0x3c10f80091052 0x34a003c001000e)))) (q (q (w 0x243f78069002a 0x44006800f043e 0xc00080070016 0x1400c80488007) (w 0x1e0098016800b 0x240e680050351 0x3c00184e1043e 0x10e400340058002)) (q (w 0x14004800f0006 0x62138001043e 0x801d0035 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h26 h28 h31 h36 h44 h52 h58 h59 h60 h64 h78 h79 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u90 := (R (R (R Z3944 u14 14) u26 26) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u100 := (R (R (R Z3949 u14 14) u36 36) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3960 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1130 21),(R u100 Z2054 100),(R u121 Z2933 121)⟩,⟨(R (R Z321 u5 5) u15 15),(R u90 Z1336 90),Z2325,Z3260⟩,⟨(R u10 Z576 10),Z1588,Z2487,Z3488⟩,⟨Z953,(R u100 Z1866 100),Z2793,Z3746⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4064,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1182,(R u121 Z2106 121),(R u121 Z2980 121)⟩,⟨Z403,Z1389,Z2367,(R Z3313 u124 124)⟩,⟨(R u79 Z757 79),Z1637,Z2588,Z3524⟩,⟨(R Z985 u81 81),(R u37 Z1908 37),Z2824,Z3814⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4124,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1205,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨(R (R (R u10 Z484 10) u14 14) u26 26),Z1447,(R Z2408 u15 15),Z3357⟩,⟨(R u79 Z808 79),(R u100 Z1749 100),Z2639,Z3602⟩,⟨Z1037,(R u37 Z1969 37),(R Z2853 u117 117),Z3902⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4152,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1228,Z2262,Z3204⟩,⟨(R u79 Z544 79),(R (R Z1526 u14 14) u26 26),Z2435,Z3424⟩,⟨Z922,(R u100 Z1797 100),(R u100 Z2692 100),Z3661⟩,⟨(R u21 Z1080 21),Z2019,Z2906,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4025,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1154 u31 31) u151 151),Z2061,(R u121 Z2937 121)⟩,⟨(R u79 Z335 79),(R u90 (R Z1340 u74 74) 90),Z2335,Z3292⟩,⟨(R Z613 u74 74),(R u79 Z1595 79),(R u121 Z2516 121),Z3495⟩,⟨(R Z959 u17 17),(R u100 Z1870 100),Z2797,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1191,(R u10 Z2135 10),(R u121 Z3037 121)⟩,⟨(R u10 (R u1 Z408 1) 10),Z1393,(R Z2379 u78 78),Z3318⟩,⟨(R u79 Z774 79),Z1653,Z2592,Z3547⟩,⟨Z992,(R u37 Z1914 37),(R Z2830 u53 53),Z3820⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4131,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,Z2218,(R u121 Z3144 121)⟩,⟨Z520,(R (R Z1470 u31 31) u157 157),Z2414,Z3376⟩,⟨(R u79 Z812 79),(R u100 Z1753 100),Z2644,Z3632⟩,⟨Z1041,(R u37 Z1973 37),Z2859,Z3909⟩⟩,⟨⟨⟨Z178,Z4167,Z178,Z178⟩,(R u57 Z1248 57),Z2276,Z3208⟩,⟨Z548,(R u90 Z1537 90),Z2450,Z3430⟩,⟨(R u90 Z926 90),(R u100 Z1801 100),Z2765,Z3668⟩,⟨(R u21 Z1085 21),Z2031,Z2910,Z3938⟩⟩⟩,⟨⟨⟨⟨Z35,Z4050,Z35,Z35⟩,(R u85 Z1159 85),(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨Z371,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2346,Z3299⟩,⟨(R Z617 u74 74),(R u79 Z1599 79),Z2548,Z3501⟩,⟨Z969,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2804 u117 117),Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4078,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1195,(R Z2166 u74 74),(R u121 Z3041 121)⟩,⟨(R u1 Z420 1),Z1425,Z2385,Z3323⟩,⟨Z794,Z1657,Z2607,Z3553⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z2839,Z3825⟩⟩,⟨⟨⟨Z146,Z4137,Z146,Z146⟩,Z1219,Z2222,Z3168⟩,⟨Z532,(R u85 Z1490 85),(R u79 Z2418 79),Z3390⟩,⟨(R Z829 u78 78),(R Z1763 u97 97),(R u100 Z2676 100),Z3639⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1986 101),Z2875,Z3916⟩⟩,⟨⟨(R u100 Z183 100),(R u121 (R u90 Z1265 90) 121),(R u37 Z2287 37),Z3225⟩,⟨(R u79 Z555 79),(R Z1550 u78 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3447⟩,⟨(R Z932 u81 81),Z1811,Z2770,Z3691⟩,⟨(R u85 Z1106 85),(R u100 Z2043 100),(R u57 Z2925 57),(R (R Z3946 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4057,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u85 Z1169 85),(R u121 Z2093 121),(R u121 Z2945 121)⟩,⟨(R Z377 u136 136),Z1373,Z2356,Z3306⟩,⟨(R u79 Z657 79),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3517⟩,⟨Z980,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2813,Z3774⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4117,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1200,Z2170,(R u57 Z3112 57)⟩,⟨(R Z455 u74 74),(R u90 Z1432 90),Z2394,Z3328⟩,⟨(R (R Z798 u14 14) u15 15),Z1730,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3560⟩,⟨Z1019,Z1958,Z2849,Z3871⟩⟩,⟨⟨⟨Z158,Z4144,Z158,Z158⟩,Z1223,(R u100 Z2254 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z539 79),Z1504,Z2425,Z3417⟩,⟨(R (R Z904 u17 17) u26 26),(R (R Z1787 u33 33) u36 36),(R u100 Z2683 100),Z3645⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1998 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z3924⟩⟩,⟨⟨(R u100 Z187 100),(R u121 Z1277 121),(R u101 Z2310 101),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z565,Z1584,Z2483,Z3471⟩,⟨Z943,(R u100 Z1850 100),(R Z2778 u53 53),Z3697⟩,⟨(R u85 Z1110 85),(R u100 Z2048 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z3953 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4018,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1132 21),(R u100 Z2055 100),(R u121 Z2934 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u90 (R Z1337 u74 74) 90),Z2329,Z3261⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1589 79),Z2488,Z3489⟩,⟨Z954,(R u100 Z1867 100),Z2794,Z3747⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4068,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1187,(R u121 Z2109 121),(R u121 (R u90 Z2981 90) 121)⟩,⟨Z404,Z1390,Z2369,(R Z3315 u124 124)⟩,⟨(R u79 Z771 79),Z1646,Z2589,Z3525⟩,⟨(R Z988 u81 81),(R u37 Z1910 37),(R Z2827 u53 53),Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4125,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1206,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨Z512,(R u21 Z1452 21),Z2409,Z3359⟩,⟨(R u79 Z809 79),(R u100 Z1750 100),Z2641,Z3603⟩,⟨Z1038,(R u37 Z1970 37),(R Z2855 u117 117),Z3903⟩⟩,⟨⟨⟨Z175,Z4153,Z175,Z175⟩,Z1230,(R u100 Z2264 100),Z3205⟩,⟨(R u79 Z545 79),(R u90 Z1527 90),Z2437,Z3425⟩,⟨(R u90 Z923 90),(R u100 Z1798 100),(R Z2695 u124 124),Z3663⟩,⟨(R u21 Z1081 21),Z2020,Z2907,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4030,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1156 85),Z2064,(R u121 Z2938 121)⟩,⟨(R u79 Z343 79),Z1341,Z2340,Z3293⟩,⟨(R Z614 u74 74),(R u79 Z1596 79),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3496⟩,⟨(R Z962 u17 17),(R u37 Z1873 37),Z2799,Z3755⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4072,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1192,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨(R u10 (R u1 Z411 1) 10),(R u90 Z1421 90),(R Z2380 u78 78),Z3319⟩,⟨(R u79 Z775 79),Z1654,Z2593,Z3548⟩,⟨Z995,(R u101 Z1932 101),(R Z2832 u53 53),Z3821⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1216,Z2219,(R u121 Z3150 121)⟩,⟨Z521,(R u85 Z1475 85),(R u79 Z2415 79),Z3382⟩,⟨(R u79 Z813 79),(R u100 Z1754 100),Z2645,Z3633⟩,⟨(R u21 Z1044 21),(R u37 Z1974 37),Z2862,Z3910⟩⟩,⟨⟨(R u100 Z180 100),(R u57 Z1251 57),(R u37 Z2278 37),Z3209⟩,⟨(R u79 Z550 79),(R u90 Z1539 90),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3441⟩,⟨(R u90 Z927 90),Z1808,Z2766,Z3670⟩,⟨(R u85 Z1103 85),(R Z2033 u36 36),Z2911,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4054,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1166 85),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨Z372,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2351 u14 14),Z3300⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1606,Z2551,Z3503⟩,⟨Z970,(R u101 Z1889 101),Z2806,Z3767⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4114,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1196,(R Z2167 u74 74),Z3105⟩,⟨(R u65 Z443 65),Z1426,Z2387,Z3325⟩,⟨Z795,Z1658,Z2610,Z3555⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z2840,Z3854⟩⟩,⟨⟨⟨Z149,Z4139,Z149,Z149⟩,Z1220,Z2250,Z3178⟩,⟨(R Z533 u15 15),(R u85 Z1493 85),Z2420,Z3412⟩,⟨Z883,Z1765,Z2677,Z3641⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z3917⟩⟩,⟨⟨Z184,(R u121 (R u90 Z1268 90) 121),(R u37 Z2290 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z556 79),Z1580,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3449⟩,⟨Z936,(R Z1817 u97 97),Z2771,Z3692⟩,⟨(R u85 Z1107 85),(R u100 Z2044 100),(R u57 Z2926 57),(R (R Z3950 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4058,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1170 85),(R u121 Z2096 121),(R u121 Z2977 121)⟩,⟨Z399,Z1375,Z2358,Z3310⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3519⟩,⟨Z981,Z1905,Z2814,Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4120,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1201,Z2183,(R u57 Z3117 57)⟩,⟨(R u10 Z463 10),(R u90 Z1434 90),Z2399,Z3351⟩,⟨(R (R Z799 u14 14) u15 15),Z1732,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3598⟩,⟨Z1027,(R u37 Z1959 37),Z2850,Z3895⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4146,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1224,Z2256,(R (R Z3183 u58 58) u190 190)⟩,⟨Z541,Z1515,(R u79 Z2426 79),Z3418⟩,⟨(R (R Z908 u17 17) u26 26),(R (R Z1788 u33 33) u36 36),(R u100 Z2685 100),Z3647⟩,⟨Z1076,(R u101 Z2000 101),Z2887,Z3925⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u121 Z1280 121),(R u101 Z2311 101),Z3257⟩,⟨(R u10 Z566 10),(R u79 Z1585 79),Z2484,Z3472⟩,⟨Z944,(R u100 Z1851 100),Z2790,Z3703⟩,⟨(R u85 Z1111 85),(R u100 Z2049 100),(R u121 Z2930 121),(R (R Z3954 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4019,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1133 21),(R u100 Z2056 100),(R u121 Z2935 121)⟩,⟨(R u79 Z331 79),(R u90 (R Z1338 u74 74) 90),Z2330,Z3262⟩,⟨Z597,(R u79 Z1591 79),(R u57 Z2490 57),Z3491⟩,⟨Z956,(R u100 Z1868 100),Z2795,Z3750⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4069,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1188,(R Z2112 u97 97),(R u121 (R u90 Z2982 90) 121)⟩,⟨Z405,Z1391,Z2372,(R Z3316 u124 124)⟩,⟨(R u79 Z772 79),Z1648,Z2590,Z3545⟩,⟨Z989,(R u37 Z1911 37),(R Z2828 u53 53),Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1213,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨Z515,(R u21 Z1456 21),(R u79 Z2412 79),Z3372⟩,⟨(R u79 Z810 79),(R u100 Z1751 100),Z2642,Z3604⟩,⟨Z1039,(R u37 Z1971 37),(R Z2856 u117 117),Z3907⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4163,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1231,(R u100 Z2267 100),Z3206⟩,⟨Z546,Z1530,Z2439,Z3427⟩,⟨(R u90 Z924 90),(R u100 Z1799 100),Z2753,Z3665⟩,⟨(R u21 Z1083 21),Z2025,Z2908,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1157 85),(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨(R u79 Z346 79),Z1355,Z2341,Z3294⟩,⟨(R Z615 u74 74),Z1597,Z2541,Z3498⟩,⟨Z967,(R u37 Z1875 37),(R Z2802 u117 117),Z3756⟩⟩,⟨⟨⟨Z88,Z4075,Z88,Z88⟩,Z1193,Z2164,(R u121 Z3039 121)⟩,⟨(R u10 (R u1 Z414 1) 10),(R u90 Z1422 90),Z2382,Z3321⟩,⟨(R u79 Z776 79),Z1655,Z2594,Z3550⟩,⟨Z1001,(R u101 Z1933 101),Z2837,Z3823⟩⟩,⟨⟨⟨Z139,Z4133,Z139,Z139⟩,Z1217,Z2220,Z3158⟩,⟨Z522,(R u85 Z1482 85),Z2416,Z3384⟩,⟨Z822,Z1757,Z2646,Z3635⟩,⟨(R u21 Z1046 21),(R Z1983 u167 167),Z2863,Z3911⟩⟩,⟨⟨Z181,(R u57 Z1254 57),(R u37 Z2284 37),Z3210⟩,⟨(R u79 Z551 79),Z1541,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3443⟩,⟨Z928,Z1809,Z2767,Z3689⟩,⟨(R u85 Z1104 85),(R Z2034 u36 36),(R u57 Z2923 57),(R (R Z3943 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4055,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨(R Z374 u136 136),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R Z2353 u14 14),Z3304⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1620,Z2560,Z3505⟩,⟨Z971,(R u101 Z1891 101),Z2811,Z3769⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4115,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1197,(R Z2168 u74 74),(R u57 Z3106 57)⟩,⟨(R u65 Z447 65),Z1428,Z2388,Z3326⟩,⟨Z796,Z1712,Z2613,Z3557⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1939 101),Z2841,Z3866⟩⟩,⟨⟨⟨Z152,Z4140,Z152,Z152⟩,Z1221,(R u100 Z2251 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z534 u15 15),Z1496,(R u79 Z2421 79),Z3413⟩,⟨Z896,Z1782,(R u100 Z2679 100),Z3642⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z3918 u14 14) u78 78)⟩⟩,⟨⟨(R u100 Z185 100),(R u121 (R u90 Z1271 90) 121),(R Z2299 u173 173),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u79 Z557 79),(R u79 Z1582 79),Z2475,Z3469⟩,⟨Z941,(R u100 Z1845 100),(R Z2776 u53 53),Z3694⟩,⟨(R u85 Z1108 85),Z2045,(R u57 Z2927 57),(R (R Z3951 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4061,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1171 85),(R u121 Z2100 121),(R u121 Z2978 121)⟩,⟨Z401,Z1384,Z2361,(R Z3311 u124 124)⟩,⟨(R u79 Z751 79),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3521⟩,⟨Z982,(R u37 Z1906 37),Z2815,Z3811⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1202,Z2188,(R u57 Z3118 57)⟩,⟨(R u10 Z474 10),Z1437,(R Z2404 u15 15),Z3352⟩,⟨(R (R Z800 u14 14) u15 15),(R (R Z1734 u33 33) u36 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3599⟩,⟨Z1031,(R u37 Z1960 37),Z2851,(R (R Z3896 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4147,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1225,(R u100 Z2258 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z542,(R (R Z1521 u14 14) u26 26),(R u79 Z2427 79),Z3420⟩,⟨(R u90 Z920 90),(R (R Z1789 u33 33) u36 36),Z2686,Z3649⟩,⟨(R u21 Z1077 21),Z2009,Z2888,Z3929⟩⟩,⟨⟨Z289,(R u90 Z1325 90),(R u101 Z2317 101),Z3258⟩,⟨(R u10 Z567 10),Z1586,Z2485,Z3473⟩,⟨Z945,(R u100 Z1859 100),Z2791,Z3706⟩,⟨(R u85 Z1112 85),(R u100 Z2050 100),(R u121 Z2931 121),(R (R Z3957 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4024,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1142 21),Z2057,(R u121 Z2936 121)⟩,⟨(R u79 Z334 79),(R u90 (R Z1339 u74 74) 90),Z2332,Z3263⟩,⟨(R Z612 u74 74),Z1592,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3493⟩,⟨(R Z957 u17 17),(R u100 Z1869 100),Z2796,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1189,Z2117,(R u121 Z3036 121)⟩,⟨Z406,Z1392,(R Z2377 u78 78),Z3317⟩,⟨(R u79 Z773 79),Z1650,Z2591,Z3546⟩,⟨Z990,(R u37 Z1913 37),(R Z2829 u53 53),Z3818⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4129,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,Z2217,(R u121 Z3143 121)⟩,⟨Z516,(R u21 Z1464 21),Z2413,Z3375⟩,⟨(R u79 Z811 79),(R u100 Z1752 100),Z2643,Z3613⟩,⟨Z1040,(R u37 Z1972 37),(R Z2858 u117 117),Z3908⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4164,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1235,(R Z2272 u124 124),Z3207⟩,⟨Z547,(R u90 Z1533 90),Z2444,Z3428⟩,⟨Z925,(R u100 Z1800 100),Z2764,Z3666⟩,⟨(R u21 Z1084 21),Z2026,Z2909,Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4033,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1158 85),(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨(R Z349 u69 69),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2343,Z3298⟩,⟨Z616,(R u79 Z1598 79),Z2547,Z3500⟩,⟨Z968,(R u37 Z1879 37),(R Z2803 u117 117),Z3757⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4077,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1194,(R Z2165 u74 74),(R u121 Z3040 121)⟩,⟨(R u1 Z417 1),(R u90 Z1423 90),Z2383,Z3322⟩,⟨Z777,Z1656,Z2606,Z3551⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z2838,Z3824⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,Z1218,Z2221,Z3166⟩,⟨Z528,(R u85 Z1487 85),(R u79 Z2417 79),Z3385⟩,⟨Z823,Z1758,Z2674,Z3637⟩,⟨(R u21 Z1050 21),(R u101 Z1985 101),Z2869,Z3914⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1256 u17 17) u26 26),(R u37 Z2285 37),Z3211⟩,⟨Z554,(R u90 Z1544 90),(R (R Z2459 u64 64) u176 176),Z3446⟩,⟨(R u90 Z929 90),Z1810,Z2768,Z3690⟩,⟨(R u85 Z1105 85),(R u100 Z2042 100),(R u57 Z2924 57),(R (R Z3945 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1168 85),(R Z2086 u33 33),(R u121 Z2944 121)⟩,⟨(R Z375 u136 136),Z1372,(R Z2354 u14 14),Z3305⟩,⟨(R u79 Z656 79),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3506⟩,⟨Z972,(R u101 Z1895 101),Z2812,Z3773⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4116,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1199,(R Z2169 u74 74),(R u57 Z3111 57)⟩,⟨(R u65 Z450 65),(R u90 Z1431 90),Z2390,Z3327⟩,⟨Z797,Z1729,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3559⟩,⟨Z1018,(R u101 Z1940 101),Z2842,Z3868⟩⟩,⟨⟨⟨Z155,Z4141,Z155,Z155⟩,Z1222,Z2253,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z538 u15 15),Z1500,(R u79 Z2424 79),Z3415⟩,⟨Z899,Z1785,Z2680,Z3644⟩,⟨(R u85 Z1066 85),(R u101 Z1997 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z3922⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1274 121),(R u101 Z2304 101),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z558,Z1583,Z2482,Z3470⟩,⟨Z942,(R u100 Z1846 100),(R Z2777 u53 53),Z3696⟩,⟨(R u85 Z1109 85),Z2047,(R u57 Z2928 57),(R (R Z3952 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4063,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1180,(R u121 Z2102 121),(R u121 (R u90 Z2979 90) 121)⟩,⟨Z402,Z1388,Z2366,(R Z3312 u124 124)⟩,⟨(R u79 Z756 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2583,Z3522⟩,⟨(R Z983 u81 81),(R u37 Z1907 37),Z2823,Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4123,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1203,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3129 u53 53)⟩,⟨(R (R (R u10 Z480 10) u14 14) u26 26),(R Z1445 u124 124),(R Z2406 u15 15),Z3353⟩,⟨(R (R Z801 u14 14) u15 15),(R (R Z1735 u33 33) u36 36),Z2627,Z3601⟩,⟨Z1036,(R u37 Z1961 37),Z2852,Z3900⟩⟩,⟨⟨⟨Z173,Z4150,Z173,Z173⟩,Z1226,(R u100 Z2260 100),Z3200⟩,⟨(R u79 Z543 79),(R (R Z1525 u14 14) u26 26),(R u79 Z2428 79),Z3422⟩,⟨Z921,(R u100 Z1796 100),(R u100 Z2689 100),Z3651⟩,⟨(R u21 Z1078 21),Z2011,Z2889,Z3930⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u90 (R Z1335 u74 74) 90),(R u101 Z2320 101),Z3259⟩,⟨Z570,(R u79 Z1587 79),Z2486,Z3475⟩,⟨Z946,(R u100 Z1865 100),Z2792,Z3742⟩,⟨Z1129,Z2051,(R u121 Z2932 121),(R (R Z3959 u14 14) u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s2743594 : Store4 := (node (node (node (node (node (lf 57349) (lf 1107986675685277862) (lf 123709958095056) (lf 12080021539)) (node (lf 936845489248256140) (lf 1728707) (lf 2023635) (lf 1925187)) (node (lf 14899724430) (lf 16040714383) (lf 3318163) (lf 14899724430)) (node (lf 1433647) (lf 1810525) (lf 3227975) (lf 1433647))) (node (node (lf 4630585349) (lf 4094124085) (lf 61029808365639) (lf 17046683683)) (node (lf 1243039678052057092) (lf 12027736546106338197510) (lf 8523833435) (lf 14362173526)) (node (lf 55528088969221) (lf 1728595) (lf 3293463) (lf 55528088969221)) (node (lf 3288719401) (lf 123709890928845) (lf 3244381) (lf 3288719401))) (node (node (lf 13355786375) (lf 1564735) (lf 2056427) (lf 12080144436)) (node (lf 47832446984211) (lf 1925325) (lf 68726725247036) (lf 1925222)) (node (lf 88859811120685952352403462) (lf 50583239802900) (lf 3326245) (lf 88859811120685952352403462)) (node (lf 3959840787) (lf 69825498701903) (lf 3195245) (lf 3959840787))) (node (node (lf 11611021453) (lf 1144019321196298414) (lf 16040960209) (lf 12214632502)) (node (lf 1794203) (lf 15906480325) (lf 9445881521099197104318) (lf 1794203)) (node (lf 1925293) (lf 122060220809414) (lf 3195197) (lf 1925293)) (node (lf 9002857885867424759956) (lf 140202699612375) (lf 3342715) (lf 9002857885867424759956)))) (node (node (node (lf 286727) (lf 12416630964) (lf 140752589652176) (lf 1335363)) (node (lf 1543675923) (lf 55531042021381) (lf 1728691) (lf 17047249022)) (node (lf 319523) (lf 1513254010252525584) (lf 3211529) (lf 319523)) (node (lf 4228243495) (lf 53332555767885) (lf 3162443) (lf 4228243495))) (node (node (lf 9463472261) (lf 8389107765) (lf 60480052543526) (lf 548904)) (node (lf 12147925139) (lf 1712327) (lf 16980599003) (lf 15033204832)) (node (lf 88255274414894044026257412) (lf 6107619411) (lf 3244315) (lf 88255274414894044026257412)) (node (lf 26941055115281) (lf 15101305037) (lf 3211615) (lf 26941055115281))) (node (node (lf 22541129293831) (lf 8523341879) (lf 13429720636300764741676) (lf 123157382692916)) (node (lf 12416360585) (lf 1925339) (lf 9445872513899808129212) (lf 16913358972)) (node (lf 26940786663461) (lf 1098999269653364932) (lf 3260711) (lf 26940786663461)) (node (lf 12148170899) (lf 12913288357932669026382) (lf 3342701) (lf 12148170899))) (node (node (lf 918828891648401540) (lf 4094042145) (lf 1007715) (lf 138550679928886)) (node (lf 14832607387) (lf 1695823) (lf 141304359002337) (lf 14832607387)) (node (lf 1417261) (lf 1108007568553951430) (lf 3211583) (lf 1417261)) (node (lf 1499191) (lf 14967038159) (lf 100065222246416) (lf 1499191)))) (node (node (node (lf 1335431) (lf 4228341811) (lf 59930162520133) (lf 14362632278)) (node (lf 1812127763) (lf 13758931077) (lf 16443416757) (lf 14227914836)) (node (lf 1368227) (lf 15101206733) (lf 3178773) (lf 1368227)) (node (lf 12819243183) (lf 12839492374438441861196) (lf 3293515) (lf 12819243183))) (node (node (lf 1543577607) (lf 12685107381) (lf 1925227) (lf 15033172008)) (node (lf 1482901) (lf 647245) (lf 2072701) (lf 138553498501216)) (node (lf 25841275035655) (lf 14698586323) (lf 3211553) (lf 25841275035655)) (node (lf 11879686289) (lf 16980353237) (lf 3318163) (lf 11879686289))) (node (node (lf 9731907719) (lf 11732696719070832541742) (lf 1957999) (lf 15772057652)) (node (lf 12349243528) (lf 6241787981) (lf 69827243532351) (lf 12349243528)) (node (lf 26391030824968) (lf 9003002017000365523092) (lf 3195179) (lf 26391030824968)) (node (lf 33538661834773) (lf 140202833862875) (lf 3309935) (lf 33538661834773))) (node (node (lf 13892968591) (lf 4026925088) (lf 811059) (lf 14362001475)) (node (lf 120958896783500) (lf 6375989319) (lf 3162371) (lf 120958896783500)) (node (lf 4094009381) (lf 8255152219) (lf 3178821) (lf 4094009381)) (node (lf 34638307581975) (lf 1843297) (lf 123154966773776) (lf 34638307581975)))) (node (node (node (lf 873787397950718084) (lf 12819341499) (lf 59380406698052) (lf 1335398)) (node (lf 1220629) (lf 56630687948871) (lf 2056315) (lf 139652204838996)) (node (lf 29140078370853) (lf 14027432081) (lf 3326229) (lf 29140078370853)) (node (lf 12819226767) (lf 15101305051) (lf 3342673) (lf 12819226767))) (node (node (lf 4764917767) (lf 139100905971885) (lf 1007723) (lf 1925160)) (node (lf 14295670933) (lf 876635) (lf 68727664902236) (lf 1925220)) (node (lf 56627600613383) (lf 1744981) (lf 3195173) (lf 56627600613383)) (node (lf 3959857203) (lf 53332690034775) (lf 3228003) (lf 3959857203))) (node (node (lf 1122437) (lf 12819292335) (lf 13503516619794991923246) (lf 13087719478)) (node (lf 155037179535378) (lf 7315628109) (lf 69826371108926) (lf 155037179535378)) (node (lf 483375) (lf 51682885648454) (lf 3326251) (lf 483375)) (node (lf 32988906012692) (lf 15101321431) (lf 3195259) (lf 32988906012692))) (node (node (lf 2951695233922430500872) (lf 680003) (lf 2056437) (lf 819267)) (node (lf 12751945870) (lf 6375989263) (lf 3227907) (lf 12751945870)) (node (lf 12685025453) (lf 14967087323) (lf 3293509) (lf 12685025453)) (node (lf 34088551759894) (lf 53332622934048) (lf 138548129792016) (lf 34088551759894))))) (node (node (node (node (lf 155653) (lf 1107989974287311014) (lf 140752589668572) (lf 12080930868)) (node (lf 936845489248256136) (lf 1859779) (lf 2023603) (lf 1597547)) (node (lf 6509830161) (lf 1712209) (lf 3326211) (lf 6509830161)) (node (lf 3288719399) (lf 53332555817045) (lf 3260743) (lf 3288719399))) (node (node (lf 2483200005) (lf 8389107771) (lf 56631493189671) (lf 17046986878)) (node (lf 1220755) (lf 14430101703) (lf 8523833403) (lf 15772336214)) (node (lf 55528894341157) (lf 5839167571) (lf 3326231) (lf 55528894341157)) (node (lf 26941189333009) (lf 139103322218709) (lf 3277149) (lf 26941189333009))) (node (node (lf 11208351879) (lf 4228341815) (lf 1941613) (lf 13087703092)) (node (lf 47832446984199) (lf 1695939) (lf 9445872513900345131228) (lf 16912449638)) (node (lf 100617059360903) (lf 46734747664404) (lf 3162407) (lf 100617059360903)) (node (lf 92484965266054652776169490) (lf 69825364451415) (lf 3244397) (lf 92484965266054652776169490))) (node (node (lf 13758505101) (lf 4228358193) (lf 2105521) (lf 12214648886)) (node (lf 14698373275) (lf 15906611405) (lf 9445881518900173848766) (lf 14698373275)) (node (lf 1925295) (lf 135254830145746) (lf 3277117) (lf 1925295)) (node (lf 9002839869819446395028) (lf 14967070935) (lf 10939924496) (lf 9002839869819446395028)))) (node (node (node (lf 9518817198302440767492) (lf 4228358203) (lf 6913040483) (lf 1597603)) (node (lf 1812111379) (lf 11953868503918561476612) (lf 9224480056518695862450) (lf 117661971955796)) (node (lf 417827) (lf 15101206735) (lf 3227913) (lf 417827)) (node (lf 7449468967) (lf 68725987057749) (lf 3195211) (lf 7449468967))) (node (node (lf 11074084997) (lf 8389107757) (lf 56631426072614) (lf 1597480)) (node (lf 14295408787) (lf 14027382921) (lf 16980598971) (lf 15033221216)) (node (lf 94569074278532) (lf 5839151123) (lf 3293467) (lf 94569074278532)) (node (lf 3288702993) (lf 16980386013) (lf 3244383) (lf 3288702993))) (node (node (lf 22541129293829) (lf 8523341871) (lf 13429788191944845393964) (lf 12080414772)) (node (lf 12349243528) (lf 1053962173398220994) (lf 9335178535360133824700) (lf 17046683755)) (node (lf 26391030841380) (lf 990909030104334484) (lf 3309863) (lf 26391030841380)) (node (lf 12550856883) (lf 12913288357932668993614) (lf 3211631) (lf 12550856883))) (node (node (lf 9731956871) (lf 4161241136) (lf 1007699) (lf 139650191573046)) (node (lf 103364428988556) (lf 5436465223) (lf 17249067233) (lf 103364428988556)) (node (lf 3288703013) (lf 1794139) (lf 3277119) (lf 3288703013)) (node (lf 34638307680295) (lf 17114587351) (lf 13087408144) (lf 34638307680295)))) (node (node (node (lf 1597575) (lf 4228341787) (lf 59930162520101) (lf 15033720928)) (node (lf 3422740499) (lf 14295801989) (lf 17114783959) (lf 14227955796)) (node (lf 1466531) (lf 1712333) (lf 3227925) (lf 1466531)) (node (lf 12819226791) (lf 12839492372788973043788) (lf 3342667) (lf 12819226791))) (node (node (lf 2617319431) (lf 139100906021045) (lf 893035) (lf 819240)) (node (lf 1745045) (lf 745549) (lf 68727732019293) (lf 139653010145376)) (node (lf 56628003282983) (lf 14295916691) (lf 3244321) (lf 56628003282983)) (node (lf 97318457409680) (lf 16980353229) (lf 3342687) (lf 97318457409680))) (node (node (lf 9731907719) (lf 12819325111) (lf 69826438291535) (lf 138550545711156)) (node (lf 1507464) (lf 7315529805) (lf 69827176546398) (lf 1507464)) (node (lf 385069) (lf 1098999269653250196) (lf 3244331) (lf 385069)) (node (lf 29140480991253) (lf 15101321435) (lf 3342703) (lf 29140480991253))) (node (node (lf 927837190414786694) (lf 1597507) (lf 679987) (lf 14362894422)) (node (lf 120958896734348) (lf 7449731143) (lf 3187075) (lf 120958896734348)) (node (lf 3020201997) (lf 6376087635) (lf 3195205) (lf 3020201997)) (node (lf 34088551858214) (lf 53332690051105) (lf 9664495632) (lf 34088551858214)))) (node (node (node (lf 1089541) (lf 12819325083) (lf 59380406698020) (lf 1335403)) (node (lf 46732801122323) (lf 56630151012359) (lf 8523849851) (lf 123159664394326)) (node (lf 55528357437477) (lf 1843409) (lf 3211543) (lf 55528357437477)) (node (lf 16040583343) (lf 139103053766869) (lf 3162451) (lf 16040583343))) (node (node (lf 4765048839) (lf 16980091061) (lf 1941739) (lf 16912449576)) (node (lf 14295408773) (lf 12175328519692063703106) (lf 68727664902204) (lf 16912449636)) (node (lf 56628540203047) (lf 51132995624981) (lf 3227941) (lf 56628540203047)) (node (lf 3557187603) (lf 69825498701915) (lf 3309923) (lf 3557187603))) (node (node (lf 1187977) (lf 140200551833775) (lf 13503584176538449985582) (lf 116560447045686)) (node (lf 155037179789339) (lf 14832771277) (lf 9445881521099734106334) (lf 155037179789339)) (node (lf 876603) (lf 51682885648406) (lf 3227955) (lf 876603)) (node (lf 29140413874196) (lf 140202833862863) (lf 3219847) (lf 29140413874196))) (node (node (lf 97316511015049) (lf 811075) (lf 2007251) (lf 1597540)) (node (lf 14899429518) (lf 14966989007) (lf 3252619) (lf 14899429518)) (node (lf 12684992677) (lf 16846151899) (lf 3342661) (lf 12684992677)) (node (lf 855785096552530086) (lf 53332622835744) (lf 139647641436176) (lf 855785096552530086))))) (node (node (node (node (lf 286725) (lf 1107989974220161190) (lf 1153045214564942032) (lf 12214255651)) (node (lf 936845489248239752) (lf 1613893) (lf 2056403) (lf 1925315)) (node (lf 158336117121040) (lf 53331750412305) (lf 3350935) (lf 158336117121040)) (node (lf 4228259887) (lf 68725987057755) (lf 3293511) (lf 4228259887))) (node (node (lf 4630683653) (lf 68723570860085) (lf 61029808136231) (lf 12080021544)) (node (lf 12147925139) (lf 14430036103) (lf 114248139091603012690067514) (lf 138552827412566)) (node (lf 55528894275589) (lf 6107603027) (lf 3162395) (lf 55528894275589)) (node (lf 3288719377) (lf 15101305045) (lf 3293533) (lf 3288719377))) (node (node (lf 13356032135) (lf 8523341883) (lf 68726792429645) (lf 116560312827956)) (node (lf 1252030384766599174) (lf 1925327) (lf 9445872513900345131196) (lf 17046683750)) (node (lf 100067236438178) (lf 50583239688212) (lf 3211559) (lf 100067236438178)) (node (lf 12282405043) (lf 69825364418639) (lf 3260781) (lf 12282405043))) (node (node (lf 13758472325) (lf 4228358177) (lf 1712305) (lf 12214689846)) (node (lf 14698373275) (lf 14832738445) (lf 9408965512754617893054) (lf 14698373275)) (node (lf 1925307) (lf 135254360342726) (lf 3309885) (lf 1925307)) (node (lf 9002857884217955877012) (lf 17114587355) (lf 9664004112) (lf 9002857884217955877012)))) (node (node (node (lf 1335429) (lf 4094124083) (lf 106993846205060452603936802) (lf 14228414548)) (node (lf 3422724115) (lf 11953940561512599404548) (lf 16980549845) (lf 123159530176596)) (node (lf 811043) (lf 15101206735) (lf 3293449) (lf 811043)) (node (lf 7449600047) (lf 68725987057741) (lf 3244363) (lf 7449600047))) (node (node (lf 13221798021) (lf 68723570810925) (lf 60480052314150) (lf 14227767336)) (node (lf 117110136283283) (lf 1630345) (lf 17114816731) (lf 15033262176)) (node (lf 1368103) (lf 102157552558725185994768402) (lf 3326235) (lf 1368103)) (node (lf 3288670225) (lf 139103053717709) (lf 3277151) (lf 3288670225))) (node (node (lf 1188959098322862084) (lf 69823216705591) (lf 16980484301) (lf 12080431156)) (node (lf 1212552) (lf 1679437) (lf 9445872510601273245884) (lf 17047576702)) (node (lf 22542538801160) (lf 1098999269653364884) (lf 3326247) (lf 22542538801160)) (node (lf 12282388627) (lf 12913288357382577635406) (lf 3244399) (lf 12282388627))) (node (node (lf 11745239183) (lf 4161241120) (lf 1007667) (lf 14227767363)) (node (lf 120956615032972) (lf 6376005711) (lf 17249050849) (lf 120956615032972)) (node (lf 4094042157) (lf 6376104027) (lf 3326271) (lf 4094042157)) (node (lf 34638307680279) (lf 17114587343) (lf 116557896908816) (lf 34638307680279)))) (node (node (node (lf 1335443) (lf 8254906427) (lf 55531981545509) (lf 1335396)) (node (lf 3025491222364862709779) (lf 117111747289221) (lf 17114783927) (lf 15772319828)) (node (lf 1859747) (lf 14027432081) (lf 3277077) (lf 1859747)) (node (lf 11745419407) (lf 123709890978005) (lf 3178833) (lf 11745419407))) (node (node (lf 4764803079) (lf 16980091067) (lf 909419) (lf 835624)) (node (lf 12147925125) (lf 745551) (lf 68727731888189) (lf 835684)) (node (lf 30239321546759) (lf 14698602707) (lf 3293473) (lf 30239321546759)) (node (lf 1466419) (lf 9298167940976811344076) (lf 3162467) (lf 1466419))) (node (node (lf 1122439) (lf 140200551866551) (lf 69826438291503) (lf 139650057355316)) (node (lf 12349243528) (lf 6241755205) (lf 69827176546366) (lf 12349243528)) (node (lf 483373) (lf 1761367) (lf 3260715) (lf 483373)) (node (lf 33538661720085) (lf 123710025162959) (lf 3252619) (lf 33538661720085))) (node (node (lf 1187857) (lf 565315) (lf 67076786634802) (lf 15033172035)) (node (lf 12819062927) (lf 5302181903) (lf 3195139) (lf 12819062927)) (node (lf 7315234853) (lf 8255168603) (lf 3227973) (lf 7315234853)) (node (lf 34088551858198) (lf 53332689952801) (lf 9664512016) (lf 34088551858198)))) (node (node (node (lf 1409359877) (lf 9224227824150620029082) (lf 55531914428452) (lf 1925283)) (node (lf 46732801122309) (lf 56630687883271) (lf 8389615707) (lf 14362116182)) (node (lf 29139809902597) (lf 1712273) (lf 3227927) (lf 29139809902597)) (node (lf 16040452239) (lf 14832853205) (lf 3277139) (lf 16040452239))) (node (node (lf 9597689991) (lf 16980091053) (lf 1958123) (lf 17046683688)) (node (lf 14295670933) (lf 1695949) (lf 68727664771132) (lf 17046683748)) (node (lf 56628540137479) (lf 51132995510293) (lf 3260709) (lf 56628540137479)) (node (lf 3959873587) (lf 53332690001999) (lf 3342691) (lf 3959873587))) (node (node (lf 9731940485) (lf 17114325175) (lf 17114718415) (lf 117659958689846)) (node (lf 1269907) (lf 15906513101) (lf 9445881521099734106302) (lf 1269907)) (node (lf 10994736881380318609442) (lf 47834259308566) (lf 3277107) (lf 10994736881380318609442)) (node (lf 32988905898004) (lf 15101321423) (lf 3277179) (lf 32988905898004))) (node (node (lf 792713258540826760) (lf 1614019) (lf 2007219) (lf 835651)) (node (lf 14899724442) (lf 16040845519) (lf 3260675) (lf 14899724442)) (node (lf 12684992653) (lf 14967070875) (lf 3162439) (lf 12684992653)) (node (lf 9076653869361651925158) (lf 53332488618016) (lf 327715) (lf 9076653869361651925158))))) (node (node (node (node (lf 155655) (lf 12416639157) (lf 140752589668560) (lf 12215148598)) (node (lf 1204243) (lf 55531042086981) (lf 2056371) (lf 16913031292)) (node (lf 303139) (lf 53331750395921) (lf 3178761) (lf 303139)) (node (lf 7449485359) (lf 68725718605909) (lf 3342663) (lf 7449485359))) (node (node (lf 4630814725) (lf 4094074925) (lf 60480052543558) (lf 12214255656)) (node (lf 14295408787) (lf 1630405) (lf 17114833147) (lf 139652339056726)) (node (lf 88255274378863047984037892) (lf 5704933395) (lf 3195163) (lf 88255274378863047984037892)) (node (lf 3288703017) (lf 139103322218701) (lf 3342685) (lf 3288703017))) (node (node (lf 1122313) (lf 4228309039) (lf 68726792429613) (lf 117659824472116)) (node (lf 1252047976952643590) (lf 1794243) (lf 9445872513900345000124) (lf 16912449643)) (node (lf 95668720124038) (lf 134704470204565) (lf 3227943) (lf 95668720124038)) (node (lf 12550840499) (lf 12913153249393756520526) (lf 3309933) (lf 12550840499))) (node (node (lf 13758734477) (lf 4228259873) (lf 1153052362329948336) (lf 15772074038)) (node (lf 12684845197) (lf 8707854109071898083468) (lf 17249067261) (lf 12684845197)) (node (lf 1053944579064430754) (lf 135254830145734) (lf 3162431) (lf 1053944579064430754)) (node (lf 9002857885867424645268) (lf 140202699579599) (lf 98965710602256) (lf 9002857885867424645268)))) (node (node (node (lf 1597573) (lf 8254890043) (lf 128658095751330) (lf 14362001443)) (node (lf 5570207763) (lf 14295867589) (lf 16980549813) (lf 14227898452)) (node (lf 1351843) (lf 14027448465) (lf 3326217) (lf 1351843)) (node (lf 4058562945784431820814) (lf 68725718556749) (lf 3260747) (lf 4058562945784431820814))) (node (node (lf 1105927) (lf 11658900734477227950124) (lf 495452590436827174) (lf 14362001448)) (node (lf 1220741) (lf 114362498449544) (lf 17114816699) (lf 15772418144)) (node (lf 30239724216359) (lf 14430150867) (lf 3178785) (lf 30239724216359)) (node (lf 11879702673) (lf 14832804045) (lf 3293535) (lf 11879702673))) (node (node (lf 1188972292462395396) (lf 69823216672815) (lf 16980484269) (lf 12080472116)) (node (lf 1507476) (lf 5436448837) (lf 2089087) (lf 139654889193596)) (node (lf 26391030841352) (lf 1098995421161226388) (lf 3162411) (lf 26391030841352)) (node (lf 1482805) (lf 123710025195735) (lf 3285391) (lf 1482805))) (node (node (lf 13892722831) (lf 4161142816) (lf 811091) (lf 14228676692)) (node (lf 120958896783508) (lf 7449747535) (lf 141304291885280) (lf 120958896783508)) (node (lf 7315267629) (lf 6241869907) (lf 3350935) (lf 7315267629)) (node (lf 30239992635415) (lf 9371954918371161194702) (lf 117657408552976) (lf 30239992635415)))) (node (node (node (lf 1597587) (lf 4501284810151336230938) (lf 59930162274341) (lf 835619)) (node (lf 945853788618653843) (lf 1630279) (lf 16577650871) (lf 138552693194836)) (node (lf 1351717) (lf 15101206733) (lf 3293461) (lf 1351717)) (node (lf 16040452263) (lf 139103322218715) (lf 3293521) (lf 16040452263))) (node (node (lf 2617434119) (lf 12685058221) (lf 876643) (lf 876584)) (node (lf 14295408773) (lf 876623) (lf 68726792364093) (lf 876644)) (node (lf 56628540153895) (lf 14430134419) (lf 3178789) (lf 56628540153895)) (node (lf 3691421747) (lf 1826911) (lf 3195235) (lf 3691421747))) (node (node (lf 9731907717) (lf 17114325179) (lf 13503584176538450182222) (lf 12214362166)) (node (lf 155035032051730) (lf 7315497029) (lf 69827176415294) (lf 155035032051730)) (node (lf 385059) (lf 52232641372183) (lf 3309867) (lf 385059)) (node (lf 32988906012708) (lf 140202833862871) (lf 3187075) (lf 32988906012708))) (node (node (lf 26940249612297) (lf 581699) (lf 2023669) (lf 15033983072)) (node (lf 14966546575) (lf 7449862223) (lf 3219847) (lf 14966546575)) (node (lf 7315365933) (lf 4501428942933745877018) (lf 3260741) (lf 7315365933)) (node (lf 30239925518358) (lf 53332622934096) (lf 15771762704) (lf 30239925518358)))) (node (node (node (lf 2483101701) (lf 1548349) (lf 59380406452260) (lf 16912769148)) (node (lf 1243022085866012676) (lf 12027664488512300269574) (lf 8389615675) (lf 14362132566)) (node (lf 55528894308389) (lf 15101206673) (lf 3277079) (lf 55528894308389)) (node (lf 1450033) (lf 16980353243) (lf 3178845) (lf 1450033))) (node (node (lf 11208302727) (lf 1135011022429913260) (lf 1925347) (lf 100067638165556)) (node (lf 117110136283269) (lf 1679555) (lf 563017030879117372) (lf 876646)) (node (lf 88859811084653856798556166) (lf 50583239802948) (lf 3309861) (lf 88859811084653856798556166)) (node (lf 3691405331) (lf 69825498701911) (lf 3178861) (lf 3691405331))) (node (node (lf 112709673787525) (lf 17114325167) (lf 17114718383) (lf 123157516910646)) (node (lf 1532059) (lf 14832738501) (lf 9445881521099733975230) (lf 1532059)) (node (lf 1433773) (lf 1108007568553951430) (lf 3309875) (lf 1433773)) (node (lf 6936804533563976614036) (lf 17114603743) (lf 3309947) (lf 6936804533563976614036))) (node (node (lf 936828446616682632) (lf 1630403) (lf 2056439) (lf 1597542)) (node (lf 122058542629006) (lf 14966972559) (lf 3293443) (lf 122058542629006)) (node (lf 15906349229) (lf 9224371956933029675162) (lf 3211591) (lf 15906349229)) (node (lf 1107989974287311026) (lf 1153045214564942032) (lf 1335336) (lf 1107989974287311026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd62252c4390949 0x80a368c299077a 0x79a0fdc1fb0906 0x7fa0efc1df08fa) (w 0x126c26b41e7838a 0x1b4e191835a8407 0x1b5625c846b067d 0x132236bc46b09ad)) (q (w 0x812264c4cd08f2 0x59c12d84dd032e 0x13362648235047a 0x574127812f03e5) (w 0x13ec29b8553024e 0x2c27884f909e6 0x1b6e0ce80728db3 0x135c36ec46d03e9))) (q (q (w 0x1b86239835a8dbf 0xd2e1a9847b0695 0x7d21a9c4850699 0x129c26146e3836e) (w 0xc8c1a046e5891a 0x1ba624983628dcf 0x1bae06e80a901d5 0xd861b0848106cd)) (q (w 0xd3a1b3c3d50546 0x152205fc0bf0526 0x102c21345498b9e 0x1bbe05c834c8ddb) (w 0x1712378c5db0b15 0x9740ff45c58b9e 0x11ac26941ff892a 0x1bd614783488de7)))) (q (q (q (w 0x1bba37bc4a70989 0xa941b046f98922 0x1bf612484d68df7 0x312293c5db0a4d) (w 0x146c06346ff8a36 0x1c0e05880ca8e03 0x1022382c28f0695 0x6dc0ed47078636)) (q (w 0x1c2e1f583608e13 0x1642280c5010a41 0x57415d85570b62 0x1c3615280188a43) (w 0x15660ae85050ab1 0x131a387c4710839 0x1ba2388c23b091e 0x175428e46e987d6))) (q (q (w 0x2c405986448a3b 0x1c56246834c8e27 0x1c5e31282070c4d 0x1322291c5050a45) (w 0x1c6e1d98719889a 0x78238ec2a506c9 0x9540b3471f8476 0x1c3613f870c84ab)) (q (w 0xd82390c4430991 0x128426b472387b2 0x120424482008e4b 0x1ca6254837e8e4f) (w 0xd0a395c4950401 0x155c0ae472d88e6 0x1cbe1ef84068aaf 0x130a398c3ab0e21))))) (q (q (q (q (w 0xd6a266c4cd08fa 0x125c10047338dae 0x44408986070e6b 0x714247871e8e6f) (w 0x1ce60db81d88e3f 0x33239dc3af0e09 0x126c25e473d80b6 0x1d0612481f28e7f)) (q (w 0xfba3a1c0af01a9 0x11b425e474586fa 0x1d2612081f28e8f 0x1d2e15d86f10b95) (w 0x13e23a6c4a709b5 0x2c2a9874f8baa 0x8cc11c81668ea3 0x2c3a7858c8ea7))) (q (q (w 0x9c0a6474f8576 0x1d5e16a83f68eab 0x2c27a84f70dfd 0x1d660db81d689ef) (w 0x106a3adc5d50b19 0xefc1ac475d88d2 0x1d8608183fc8ebf 0x1d8e070839f06fd)) (q (w 0x7ca3b2c47103e5 0x8f40b34767836e 0x47c20e4235846a 0x3ec10d82608ed3) (w 0x1414281476b8202 0x14160e480968a07 0x1db619f846f0831 0x784129817b02cd)))) (q (q (q (w 0x1dbe0e281e703c6 0x35a3b8c11f0295 0x12e2045c3410116 0x9243b340d78936) (w 0x1dd611481d88ee7 0x59a3bbc25d09b9 0xf8c1b144af895e 0x1dee11484bc8ef3)) (q (w 0x13e4005477d8936 0x37c07e44f989f6 0x1dfe191875e89f7 0x12e23c0c5590ba5) (w 0x1d440ae478385ae 0x154e2a9815c8ea3 0x10623c2c46d0971 0x163415d478788d2))) (q (q (w 0x8dc11881668b1b 0x8de23584bc8463 0x3841bf4789867e 0x7823c5c4ad07ca) (w 0x6d40f2417b82f6 0x1e3e06f821c8f1b 0x1d043c8c46d09ad 0x13cc278800a8f27)) (q (w 0x13ce12e84e489e3 0x11042574795876e 0x1e5e0e5821c895f 0xd723ccc4a709b9) (w 0x9143c0479b8646 0x134c26b818d08b2 0x1e7611484ba8f03 0x7623cfc0610101)))))) (q (q (q (q (q (w 0x175c29247a18e8e 0x1e8e0d880808a4b 0x1e9631783bf0c79 0x2ac3d3c0dd012d) (w 0xd323d4c333039a 0x37407c47ab8762 0x1ebe02d80d28f5b 0xd8a3d8c38b0979)) (q (w 0x1bc42d447b3865e 0xf361e686f18576 0x1bf23dac1ad04e1 0x1ee61df87b78936) (w 0xd2a3ddc3d90801 0x11c420d47bd850a 0x20a3e0c1db0f7f 0x18407947c380da))) (q (q (w 0x1f1e19b83648f8b 0x176c2b947c9892e 0x1f2e02282008ae7 0x1f3622984550a41) (w 0x10223e7c46f0855 0xc3420347d18622 0x1d0e02c87428fa7 0xd723eac0b103bd)) (q (w 0xa1420e47cf8f9e 0x1f6626286c88faf 0xcbc3edc0b9069d 0x140c00547dd8922) (w 0x1f7e03681008a07 0x7f212ac25b04a9 0x129c12d84dd032e 0x64c10041fd892a)))) (q (q (q (w 0x10a20c9c1c503ce 0x5ec0f147e18816 0x1f8e205842a82f7 0x1d4a3b7c1930edd) (w 0x1cda0fec1c503fa 0x126c26a473783d2 0x137c22f84ae8fcb 0x1d6c2ba47e789c6)) (q (w 0x7fa3adc28d0576 0x95c26f41ff838a 0x138a3f4c4af02ce 0x1b6a270c4e108fe) (w 0x4440a244e38602 0x103e141840e828b 0x4aa0a3c111028d 0x81c0ff412b821e))) (q (q (w 0x112e219844a83ff 0x502224c4330891 0x42409f41418212 0x70e08581c2827f) (w 0xa32196c2790659 0x9dc14f428d84ea 0xa8613b82a0853f 0xa2a22dc43508b5)) (q (w 0x10d422b428b84ea 0x116621a845888af 0x49a206c4370819 0x41c0944127820e) (w 0x1b6e24887da8253 0x13323e6c4350f99 0x41c36c44cd894e 0x13fe27f800a8db3))))) (q (q (q (q (w 0x2a27ac4f50015 0x153c0ae400b89fa 0x153e2a8815c89fb 0x70a0aec55502b9) (w 0x15740e145518ab6 0x70e2af81c28aab 0xaea2adc5890575 0x163c15d455d8b16)) (q (w 0x16262c882ba8abf 0xcb215dc5930575 0x166c196458b8b3a 0x163e2dc840c865b) (w 0x10322c8c5bd0819 0x16ec20645938b6e 0x10362da840c8b37 0x12922cec5dd0949))) (q (q (w 0x176425245b58bc2 0x12962ef84a48b6f 0x150a2b3c5d70acd 0x175c2be45438bae) (w 0x13f62eb84fc8afb 0xcb22adc5d70ab5 0x175c206432d8bae 0x14e62ed8538881b)) (q (w 0x17022b0c5db0ac1 0x176c27a45b98bb6 0x153e2ed854e89eb 0x164a2aec5db0ab9) (w 0x176c2db45938bb6 0x142e2ea850a8b6f 0x14ea289c5d50a25 0x17542a3453b8baa)))) (q (q (q (w 0x15d62ea85748a8f 0x15422c0c5d50b01 0x17542c745518baa 0x14f62e7853c8b1f) (w 0x160a2bbc5cf0aed 0x173c00545838b9e 0x5762e7815c8017 0x14322afc5cf0abd)) (q (w 0x16c428b450d8b62 0x14ae2d8852a8a2f 0x15e229ac5b10a69 0x16c42c245798b62) (w 0x165e2d885968b0b 0x16ba2d2c5b10b49 0x16c427f45af8b62 0x16262d8858889ff))) (q (q (w 0x15022b6c56f0ad9 0x15bc29645418ade 0x15362b7854c8a5b 0x1462287c56f0a1d) (w 0x1a1400c45198ade 0xb0e16180188adf 0x62140c2810031 0x1a0c00c427d84fa)) (q (w 0x9ce13980188b63 0x6213fc27f0031 0xafc00c42838506 0xb1e1638018857f) (w 0x622ddc62b0031 0x19bc00c45bd8cf6 0x173e34380188b83 0x622eac6890031))))))) (q (q (q (q (q (q (w 0x196400c45d78ce6 0x176e33f80188bb3 0x622eec6770031 0x17ac00c45df8c86) (w 0x5e00b82ca8033 0xb2a2f0c60b0595 0x4c165400f801e 0xb2e30e85e08027)) (q (w 0x103a2b7c61d0add 0x186c2d8440f822a 0x9ce30482728b63 0x1642141c1150505) (w 0x4342cd4591821a 0x1036086840c8b37 0x163a2c9c10d0b25 0x17fc2dd458f821a))) (q (q (w 0x16f630a85bc8b77 0x173a2e0c60d0b81 0x188c2ea45cf8c3e 0x175e30885d68bab) (w 0x176a2ecc6070bb1 0x184c2ee45db8c32 0x177e30185de8bbb 0x133200cc5e30031)) (q (w 0x47c3e044cd892a 0x178e08f841e8bc3 0x17ae08f870f03ad 0x182e0dd81b90ea1) (w 0x18360ee81d9023a 0x78c0bd802b0255 0xf441ed80128c57 0x29c05b85ba8c87)))) (q (q (q (w 0xf6c18683fe8cb3 0xffe1428350861b 0x19be19383250e9d 0x1d42339c72d03b1) (w 0x137a33bc1330272 0x4dc214467b894e 0x1a0e1dd87248cff 0xd92048c09101b1)) (q (w 0x4dc3f04685890a 0x1a260e3878e8d0f 0x1c3e08481070295 0x12a41f183350ec5) (w 0x72419b80968e4b 0x7d23a7c0a901ba 0xe0c19f4763837e 0xe0c1dd83f88f1f))) (q (q (w 0x1f6e1f5867a8f83 0x1c823f5c4930cf5 0x104423a47ed8702 0x1fc61f584e48fdf) (w 0x158a3f9c4ab098d 0x4022b1c22f02ba 0x4dc21547f580d6 0x1fe617184c68fef)) (q (w 0x7da37ac3ad0de9 0xe041a047fb826a 0x1f23ffc4cb0ffb 0x12ec363407d80c2) (w 0x12e2400c4330872 0x6f423a48038872 0x201e1f48360900b 0x1392404c49f0979))))) (q (q (q (q (w 0x124405f480b8926 0x124419786ee817f 0x6140c384d48ddf 0x9e413a833e901b) (w 0x156c2df844a901f 0x204e0b788118866 0x165240ac025083d 0x112a2cac3090ab6)) (q (w 0x140c2bd481782de 0x206613a80250516 0x19ea40dc4e70e99 0x45c3c6481d84ba) (w 0x207e21b841a8f1b 0x154a410c4e70fd5 0x10aa411c2110aa2 0x60c0fc482588e2))) (q (q (w 0x10cc4014827830a 0x20a620584749007 0x20ae08481070299 0x1db2416c16d0981) (w 0xc223b6c445050e 0x88c404482f8b2e 0xb3c3c384b89013 0xe42154831888a)) (q (w 0x61c0c187e09067 0x20de205841a906b 0xd041a282870cdd 0xbdc2134839901e) (w 0xdc419483b85e2 0x20f61f586ce9067 0x107a40ac1211029 0xcb241fc2d505b2)))) (q (q (q (w 0xcb619d836f011e 0x10cc40b85590b91 0x10e421a84d28677 0x210e25184d69083) (w 0xb6420c4845848a 0x21262058832908f 0x1f6e24984e70fb5 0xf041fd82ef09a5)) (q (w 0x207e219881e9097 0x2136223816d0975 0x11d2427c24504d9 0x12ea209c4b30826) (w 0xfac33547878f0e 0xb6016827c90a3 0x2136223875d1099 0x20b2429c0230299))) (q (q (w 0x139c263482d82de 0x215e2478855894e 0xd82016c10f0059 0x216e14b8859876e) (w 0x106242ec3c109ad 0x135242fc433086e 0x113c37b48618946 0x202431c48f0472)) (q (w 0x812432c06f061e 0x5c13f4867825a 0xb3c16986d490d3 0x21ae2e984588dab) (w 0x155a427c223109d 0x9ba436c1a1034e 0x8ec42b486f8496 0x21ce273886290e3)))))) (q (q (q (q (q (w 0x5c00780130bad 0x94413648758d46 0x21e624e84bc90ef 0x1c7243dc56b04a1) (w 0x124c1b2487d892e 0x218c12a84de90ff 0x1482440c4a709ce 0xc9419f4883908a)) (q (w 0x221e2ca83fa910b 0x1162444c40b0839 0xbcc215488b8ba2 0x223609b840b0d0e) (w 0x1fac3a6819b0fd1 0x113c262486390c6 0x1f9a447c1670ea6 0xeec2c447e784be))) (q (q (w 0xc943c743bb8782 0x1e3e1f586988783 0xe24183c30707f9 0x224e14b83689123) (w 0x21a615182a510d1 0x12e205fc32f017d 0xfa41af4895893a 0x92436f435f8546)) (q (w 0x103e21f840e8dbf 0x52a056c0ad069d 0x3ca44bc117026e 0x126c26948998766) (w 0x11341d686e49137 0x6bc0368080913b 0x22861158270913f 0xfea451c83504dd)))) (q (q (q (w 0xec14f483b9076 0xa342bc85c6914b 0x4ec0f948a78892 0x4f40fb48a9848e) (w 0xbbc17584269157 0x10aa41dc83b115b 0x112214dc29b027a 0x22c627e88af8b7e)) (q (w 0x1f4a459c0b103c1 0x66403947d387ba 0x1e6245ac0fd01f6 0x65c0a34799892a) (w 0x1c9c1b24197808a 0x22e602a8280916f 0x22ee27885710519 0x21245ec17b0255))) (q (q (w 0xbcc15048bf80c2 0x230e24881e09183 0x231605180af0b75 0x9c2463c32f06c9) (w 0x101a464c22b105a 0xdcc1a048cb8636 0x42c0f9437386da 0x4dc0fb48cd8212)) (q (w 0x23461a1866c919f 0xd2a469c45f09c1 0x101246ac0bb0526 0x15c06648d7863e) (w 0x1c6038810091b3 0x236e13c82770ebd 0x1ba246ec20f1009 0x2bc46c46e9865e))))) (q (q (q (q (w 0x237e02c80cc91b3 0x238613c827706b9 0x1382471c209019d 0x1cba472c45d07b6) (w 0x9d43b448e789d6 0x9dc3fb48e984f6 0xf7c27048eb84f6 0x11741f684e091db)) (q (w 0x12341d884ca91df 0x23ce18d840091e3 0xa406648f587b2 0x237a014c0af01e6) (w 0x92413548df815e 0xd3416f834e91ef 0x19f4475862891f3 0x23ae0d6826e8cfb))) (q (q (w 0x76247dc24909a9 0x2cc06648fd8132 0x1bd624686f491ff 0x2cc3d54901865e) (w 0x1bea3d5c32f091a 0x154066490387d2 0x241e1ec86fa920b 0x1002484c4eb0805)) (q (w 0x644233490b862e 0xf761ee8400921b 0x332394c3cf0e51 0xcd41b1490f808e) (w 0x244e11484c09223 0x21248ac0b1019d 0x246618c891780c6 0x195a431c4e710c5)))) (q (q (q (w 0xe2c19f46578cfa 0x1de619a87788cfb 0x9e404c80b911a1 0x15406948d184ea) (w 0x247612e82049237 0x81248fc10304e1 0x12542794921892e 0x19e4474862889e7)) (q (w 0x2e424881e291d3 0x11dc0c982309247 0x107408b81df03c6 0x9d4340860911a2) (w 0x81c0e2867904f6 0x77e32b88e90c82 0x125c01f8041116d 0x22de24b87b28cf3))) (q (q (w 0x33a468c3810995 0x18ac06848e98132 0x249610a826a8c57 0x10ba493c5470281) (w 0x125448e442f825a 0x24a637081f6923b 0x4c00780170b81 0x95c344492b8d2a)) (q (w 0x59c25782310d13 0x1702496c1b1035e 0x1d42497c0a5016a 0x22a40fb82430112) (w 0xa643bf48a983e6 0xb641b682ba8eff 0x93412785209263 0x26c04e85029267)))))))) (q (q (q (q (q (q (q (w 0x1e261c58788926b 0x1ca61cb83350e51 0x24de18583110025 0x59a3ccc2550f31) (w 0x130c0bf89398432 0x182c0ec493b898e 0x24f602d80ca8c17 0x127416982eb0b29)) (q (w 0x12f4260835907ee 0x13da49fc3230716 0x7740db81bb004e 0x22c227bc33d03b2) (w 0x12ec16c841302ea 0x1fec09348b1897a 0x154c27f853b0186 0x5d426049418aae))) (q (q (w 0x251611681d71287 0x30c0fb803b06b9 0x252617582a0928f 0x1cce12483bf0e65) (w 0x1bfa4a5c5890949 0xe0439f494d8aba 0x5340238702929f 0x81c2fe81070212)) (q (w 0x42c084874092a3 0x2556287804c92a7 0x1c3c22d81ad0ba6 0x10a42158299029a) (w 0x41c00480050212 0xda2002c157021a 0x55e2728009890a 0x12ea387c38b0dcd)))) (q (q (q (w 0x2c439e49578892 0x254c002861692b3 0x162fe89510c0a 0xa5c24983eb02ad) (w 0x10ac310824108a2 0x185c4a988cd0852 0x2544302810d0212 0xd02002c0050c1e)) (q (w 0x13b438341098716 0x181610f8720821b 0xa82307c3ab0219 0xec426346178afe) (w 0x2643de4621843e 0x1ef61ef84028e43 0x212c175846b0ebd 0x1fb610f87ec919b))) (q (q (w 0x101a38ac32f0e29 0x243c4154951863e 0x42c2fe81db0132 0x1608380050c02) (w 0x163a083c27b0b35 0x9ec2c8410b84f6 0x103613d840c8b1f 0x24ba13dc27b0b25)) (q (w 0x13ac18645918172 0x164e2198930861b 0x22022cdc38f0ed9 0x123c44745fd892a) (w 0x1db60b5884c8c03 0x1b52415c2d11061 0x124c43146d5871e 0x213608f87089063))))) (q (q (q (q (w 0x218e1c183890575 0x1c423b4c40b0ed1 0x12341d880bd06a6 0x22441987509103) (w 0x76c0eb81850416 0x6dc3b381f70296 0x75a3a8c005026e 0x6dc3a8814b02da)) (q (w 0x740ed4751826e 0x7a432b81b70ea2 0x223e09281da8ea3 0x1d3245dc0051175) (w 0x13ac46b492f89d2 0x12a41cf871091af 0x207624a881c8953 0x82e105820d03e5))) (q (q (w 0x6143b2c7650851 0x8e42644931830e 0x7fc3674239889e 0x256e329866912a7) (w 0x25762ae85a90791 0x257e15d8387067d 0x258600285031176 0x258e06081bf03ed)) (q (w 0x1e0e1c78783067d 0x142788511013d 0x259e0b5812892cb 0x248a4b4c5370251) (w 0x22f605c8491117a 0x25ae06080c312c9 0x10124b6c3ab0995 0x12f218bc3170752)))) (q (q (q (w 0x5f449c496f8456 0x3ec07680ef0332 0xdc06340fb81fa 0xd820bec1f503e6) (w 0x1041b04045808a 0x12841e184d28083 0x134e36e84d48333 0x100249cc5870541)) (q (w 0x13a440e47fd8ffa 0xfec16883f892e3 0x1e06002878085a3 0x18323e6c0050f99) (w 0x1433b460d800a 0x13c600284f08cef 0x13d2005c0050015 0x1433744f5800a))) (q (q (w 0x140e00285028cdf 0x13fa27cc00509f1 0x142ab44ff800a 0x156600285588aaf) (w 0x13f22a9c0050aa5 0x142a744fd800a 0x576002815c8a9f 0x220a41cc0051071)) (q (w 0x142904883800a 0x208e00288228a43 0x158a436c00510d9 0x1440c4563800a) (w 0xcee002833a9033 0x24ca454c0051151 0x1427b4933800a 0x182e002860a89ef)))))) (q (q (q (q (q (w 0x24d2458c0051161 0x144a04935800a 0x25062af85a2800b 0x14822e6c4f90b99) (w 0x112a0d5c5950356 0x102c3b4841b05ae 0x13c42834973823e 0x49c27f853e92eb)) (q (w 0x25e61e284d892ef 0x11d441c83711295 0x16741df84d89073 0x4c2ee459d88ea) (w 0x252e3578017001e 0x21b24bdc5030575 0x25f613682710486 0xcdc4bfc49706c5))) (q (q (w 0x260e08f81da9303 0x3320c9c2070325 0x8c4bb40418082 0x1bfa4bbc1d703b2) (w 0x57443d46ff89ea 0x2616044896490f7 0x261e1de83b90b19 0x1b9a4c4c18708b1)) (q (w 0x132436448e991d2 0x262e21d83810716 0x26362c685810541 0x10ec220848f0989) (w 0x264609b8766931f 0xda24c9c0c312f5 0x4dc0a7436988f6 0xcbc24b848a932b)))) (q (q (q (w 0x12440e2843f0882 0x24e62818938887f 0xd6a478c8f10d91 0x2d42b749978182) (w 0x11043ca4999814a 0x28c13f4795887a 0x22f24cdc0cd015e 0xd7245ec1c5040e)) (q (w 0x1c9c1b1499d8dfe 0x1b2411486508e4f 0x1f5e3eb8350933f 0x110410f822911e1) (w 0x1a0440848f18876 0x9243f886cc9343 0x26961ef84e49347 0x1aba4d3c35703f1))) (q (q (w 0x13941db83df07f6 0x90412482650d9a 0x268a4d4c43d0882 0x268e21e84410482) (w 0x26ae0b881770835 0x1b323eac21f0fa9 0x268e4d182490926 0x15624d6c22904d5)) (q (w 0x19da4d7c221044e 0x1d024d8c1b90376 0x161a412c137104a 0x14824d9c29f0a06) (w 0x1c024dac2230456 0x26de0df870189ea 0x268c3b389590ca1 0x25d64ba804c9373))))) (q (q (q (q (w 0x1f3a4ddc1f90186 0x25d43e7c29d0186 0x1a044dc86a312c6 0x52c00f86c100ea) (w 0x26e63338137132a 0x5840d9819f092a 0x26e24dec6c102c6 0x6cc4de84dd04ba)) (q (w 0x58c21e844102c2 0x118c31c86c1033e 0x2d448d856e9373 0xe1c25c49bd814a) (w 0xa5c41249bf893a 0x216c3c949c18d82 0x18e442dc137104a 0x26e436686c10492))) (q (q (w 0x81c262899e9387 0x11041b1872708f6 0x267e10f84970876 0x21f41b282ad1335) (w 0x80c36484c508f6 0x1874220899f076e 0x270c33384970876 0x67c135821f08c6)) (q (w 0x1f624cfc9b90d9a 0x10ec220821f0452 0x76404c873c8fb3 0x71432887d9138b) (w 0x90410281b508fa 0x5840d98463133e 0x270c333849702c6 0x9ac10f88b2933f)))) (q (q (q (w 0x8041208477033e 0x156a0fdc20703f6 0x16fc14386830efe 0xeac4b987690d5e) (w 0x1a5426486390d72 0x8a411388f10d92 0x10c4120826b043e 0x1a8c0cf86810876)) (q (w 0x1b040fd8651133e 0x81423189b90d9a 0x40403d88fe8eff 0x267c16482c507de) (w 0x1cfc364407b9372 0x1ec20483810746 0x1b340cf826b0482 0x26c37f407b9372))) (q (q (w 0xd0401c80251167 0xe043698359067e 0xc8c4a88409076e 0x6cc23284630d02) (w 0x267c351816302c2 0x131407484c28813 0xefc49f80fd0d92 0x1a5420486af07de)) (q (w 0x9040d9807500f6 0x1dfc23b87d904d6 0x11040b0846308ca 0x10c416482c502c6) (w 0x1a8c0cf86810876 0x7ec32881e9133e 0x1e4a03ac9b90d9a 0x4dc1248825134e))))))) (q (q (q (q (q (q (w 0x1d4333863900f7 0x1a8c4dc86cd0d82 0x47c35c4075933e 0x19443ec81d701d3) (w 0x118c03d8667038a 0x26e436686c10c72 0x11f40da899f0d46 0xfc0a3407580ea)) (q (w 0x7ee2ac85d28367 0x4b40cf87710c71 0x1c0a204c6b900ea 0x58c03a81b3040e) (w 0x58c2048651028a 0x126c25d407580ea 0x6ce1c287cc828b 0x1a52204c11f03ad))) (q (q (w 0x6e40eb44658dde 0x1dfe0de81f28e07 0x16fa3ecc3a50f75 0x10940a648ff89fa) (w 0x46c0d38150927f 0x484144841c92a3 0x4e414e87e292e7 0x269e18d8466933f)) (q (w 0x25b24dcc55108e9 0x10ec220848f0476 0x154c09a84f892db 0x269612e89a49387) (w 0x271e24e836d0971 0x125421e84411349 0x10f42208776934b 0x85a3bbc6cd092a)))) (q (q (q (w 0x12543ca49c981b2 0x36a3cac3bf0d9a 0x9142ab40db8426 0x266406742138496) (w 0x1b224ccc2071236 0x21243cd496d92da 0x30c00f84f89093 0x7e44b1814b029e)) (q (w 0x172c22c89890316 0x1a04218858d0aba 0x273619187829397 0x33401e805b00e5) (w 0x1dac16281630172 0x272c4e6869502c6 0xbdc1db84cf00f6 0x1edc1e1849b09aa))) (q (q (w 0x25b44cc86670492 0x270431c403d8c72 0x199c3db83b706c2 0xf4351896d1332) (w 0x47408c8676807b 0x1a042188151029e 0x10f427689a680e7 0x1abc36480750876)) (q (w 0x1a603480f292db 0x9ac12280730d81 0x266639e85f680e7 0x11c03989a7835a) (w 0x15bc04380a3019a 0x18e401e86510452 0x77408c860c80e7 0x1a24e0c6810862))))) (q (q (q (q (w 0x270404c80cd00a2 0xb040b0826b0496 0x332034c02f0702 0x18342fb809900a2) (w 0x1a40d3880d035a 0x1a042188073005e 0x1944114873f0936 0xe040148639007a)) (q (w 0xf432882290e7e 0x5840b284b1047e 0xa6357896d007a 0x1b0201ec2f30575) (w 0x17dc0d68069932a 0x18e4333804700b6 0x1b340ff80b1019a 0xc7c23340738052))) (q (q (w 0x10f40d685f709d6 0x1ef20b0c0750876 0x1a23dec4e90756 0x8240b080d5008e) (w 0x199c39c80990c72 0x1ef436482290ca2 0x1b3403989a50ca2 0x18aa014c6af0052)) (q (w 0x1a60e28207137a 0xc741fd81030bed 0x1a2039c0290606 0xa41f884ef091e) (w 0x1ce039846680d3 0x1d421d843d00d2 0x1a601486cd077e 0x6c03580dd0add)))) (q (q (q (w 0x13d43b580fd0bee 0x116416885cb0206 0x4bc3af82f31396 0x1e4c36b84d90d06) (w 0x1b7c12480c30182 0x1a4333826100f6 0xfbc340816502c6 0xd5416482c507e2)) (q (w 0x18e401486cd077e 0x6ec012897480d3 0x99c0eb81dd02a2 0xa4340810304ca) (w 0x1a543e0881081ab 0xa434088f1044e 0x9c40d3833a82c3 0x92c06a883b02c2))) (q (q (w 0xb5c4cf840b108a 0x1ae43b4811f106e 0x35601483bf0d82 0x1b440eb82271341) (w 0x35436b87910d06 0x47c3b4883705ae 0xa41df86c10d72 0x1a432886cd0962)) (q (w 0x13bc03940698c72 0x1d421d843d00d2 0xa436683bf07e2 0x1ce09b896280d3) (w 0x464002c6c1000a 0x1ce40eb8023023e 0x3560db86810862 0x6ec37080250dfd)))))) (q (q (q (q (q (w 0x47c3b481d703ba 0x1a0436086b9133e 0x8a4014879503d2 0x1ddc31c84e70d92) (w 0x1a40ff8651099e 0x79444b86c082c3 0x8ec4c741638906 0x596328806909ce)) (q (w 0x584333847702c5 0x52c00f897482c7 0x4dc3e7899512c6 0x1a0408182670d82) (w 0x98601481610cce 0x2c413089a704e1 0xb164ac85f684c3 0x18e4130826b035a))) (q (q (w 0x16c04142618ca2 0x3bc18280f70bee 0xb441c083850a42 0x139418183b707f2) (w 0x98c13281631352 0x10f42208241048e 0x1a403a86810862 0xa405881610cce)) (q (w 0x3de1158223043e 0x258c0a5801f1375 0x9a43608137132a 0x58433386810206) (w 0xfbe31c80f70052 0xd64360846f1075 0x6841c2852105d6 0x9bc1fd83f905a2)))) (q (q (q (w 0xa4340843107de 0x18e407b822b0446 0xc7407a808287df 0x12441da80ef00b6) (w 0xfc403a82c90582 0x1e340a540758052 0x1d4360813703e6 0x9a42fb816309ca)) (q (w 0x1a421e84410206 0xa405881610cce 0xedc31c80f7043e 0x1ae203ac6c907de) (w 0x14841c683fd1056 0xee403a826f0342 0x8ac07b83ef077a 0x1a0421882610446))) (q (q (w 0x59436480290ca2 0xe3418340758c72 0x90c12380d481ef 0x1d40b0866704d6) (w 0x24a406184f881ab 0x90c2a9416392c6 0x6840a481630ece 0x75c06a811d0232)) (q (w 0x199c0db86810862 0x23a206ac07502c2 0x1b2434a84e71316 0x35410f822911e2) (w 0x1d431c81cf0412 0x35603481610052 0x10c412182470009 0x5243b340058d02))))) (q (q (q (q (w 0x464002826b02c7 0x6dc0eb811d023e 0x59623b84c4800b 0x8a436484e709b6) (w 0x3541db8005043e 0x10ec21e84410c72 0x1d40b0866700d2 0x1a609e87ce800b)) (q (w 0x1d60c4818d0851 0xfc02b874f0add 0x40c05880cb0bee 0x1c7c364403f8052) (w 0x90401f826c81ab 0x71410381e70402 0x4f600286a3092e 0x75c0a581b510cd))) (q (q (w 0x2de05b80d082c3 0x18e409e80e90ca1 0xfec168882e81a3 0x99c0d6886d1096) (w 0x3440eb816108da 0x125c21886cd108a 0xa412080050d46 0x1fc431c813d0ca2)) (q (w 0x1a8c24b843d0882 0x1fc2068c241000a 0x2712074c43d0882 0x3a40b0c6cd0f22) (w 0x17dc00286a3092e 0x344014826d0206 0x582074c13d0ca2 0x40c2fb80e904ba)))) (q (q (q (w 0x4f4328802904da 0x40c16240d181a2 0x1a8c4d1802904da 0x3a60688667000a) (w 0x9ac3b3814903ad 0x268c0748651036e 0x34433380050d46 0x5f4005851e81a3)) (q (w 0x4f6059873c81d3 0x352068c0d10c71 0xfc1fc838b0162 0x71410386950402) (w 0xfe0148497087e 0x158a06ac1370d81 0xfe40b681a10716 0x18e4014843104de))) (q (q (w 0xa4081899882c3 0x5841c0846484c3 0x354105826107f2 0x199c4d186390052) (w 0x1a8c32880b1007e 0x1ffa01fc0d1000a 0x10ec220847b0642 0x1b044d1899082c3)) (q (w 0x15bc0b0887d0cce 0x1a5404c80af0146 0x20ec4d041618c72 0x1b0408f840b106e) (w 0xfe416883830d72 0x1a54114822704c2 0xfc01480d111e2 0x87c00286a302c2))))))))) (q (q (q (q (q (q (q (q (w 0x34447882290d92 0x1e9a014c639007e 0x53201fc337039a 0x34608f840b0ea2) (w 0xa5c238842b0d81 0x1a8c06a836103e6 0x268c01483b7000a 0x266a06ac0050d46)) (q (w 0x1bec1b0856f00b2 0x14351861d1302 0x23aa002c029076e 0x35433340298206) (w 0x53a002c639000a 0x35615080350076 0x1b4c1ac80391309 0x1e6a0b0c1df0646))) (q (q (w 0x160404f80d50112 0x77c15d858d0a32 0x74090815084c3 0xb161ef89708583) (w 0x542164c98d06b9 0xbc41ae4307804e 0x10c6274867a87df 0x221221dc8bb067d)) (q (w 0x15ec15d828d06da 0x53c018879a887b 0x25e209cc139053a 0xa343ad85790426) (w 0x834135443f84ea 0xcfa220c1c30422 0x11d2232c287108e 0x56e21c815b0aaa)))) (q (q (q (w 0x1f843f182f308b5 0x174c40b88370292 0x257a262c8350b92 0x1f32277c57b051a) (w 0x15be3f0814b0236 0xe422fbc29d1091 0xe4230ec55f0b46 0xf7c46b4639856a)) (q (w 0x119423484d48ca3 0x199e2e982bb1312 0x172c23884650ab9 0x21842518459042e) (w 0x199c296855901b2 0x199e1c3887881b3 0x163206cc0d912b9 0xb441fc82eb0706))) (q (q (w 0x1a0619183fb06b2 0xcfa34ac4470975 0x218c15d86a3850e 0x10d44bd46af8a06) (w 0x1ae609b868712c6 0x502108c2110385 0x1b060a681510306 0xe42364c03b0299)) (q (w 0x5540e1459f8b3e 0x127c4ab46cd8252 0x156c29085bf0dbf 0x127c25d4751870e) (w 0x53c0a981408ed7 0x1dde36089670252 0x167a3c6c54d0d81 0x1b7a2cfc55b0ea2))))) (q (q (q (q (w 0x109426a46df8446 0x4d449c44a38946 0x2384124807b03f2 0x1e56191835d05e2) (w 0x1e6e0a68967029d 0x22ea3dec2d51175 0x10943b847f18042 0x80424a86c48fff)) (q (w 0x192416286548403 0x1482415c63f0ca6 0x9dc44d884105e6 0x212614c8520908f) (w 0xaea425c4ff0385 0xf0c1e2849b139a 0x89c09181dc90f3 0x13641b8803c910b))) (q (q (w 0x13fc01ec21309ae 0x80c0c68846912f 0x161444548479136 0x11d4205888b8542) (w 0x1bf412586ff0126 0xe40ef84d70332 0xc8c1b882b506b2 0x1a5246bc2890da6)) (q (w 0x77c30e46958456 0x1d0c48d85da91c3 0x46c0a54743840e 0xf4436814111d3) (w 0x19a201ec8450a96 0x21c3558743021a 0xa644bc82490dfe 0xe040ef88e105e6)))) (q (q (q (w 0xc8c1ac803905aa 0xa82475c2890da6 0x140c2c080931052 0x126c17982bb0b1a) (w 0x194a414c0391136 0x20a44758649021a 0xb541c081df11ae 0xa2436983590682)) (q (w 0x1102414c3230686 0x24c27f8503098a 0x9aa220c40b08ea 0x54c0c4822f845e) (w 0x6b40a5814102b2 0x143c20a86c1009a 0x161c23a85610a9a 0x24e415080930afe))) (q (q (w 0x110601c81df0882 0x8ba262c2d506b2 0x6f4436814b0236 0x102c09b847503da) (w 0x30427f89390aca 0xd6401c81df098a 0xc8c15a8371070e 0x1f820f6c2890da6)) (q (w 0x116c117c8370292 0x7fc35944c59026 0xb5447045618cbe 0x159619183430682) (w 0x235e33582071229 0x235c27484a70e61 0x23861ef88f291af 0xe0408688eb8d9e)))))) (q (q (q (q (q (w 0x1aac19188290682 0x7b41ac85650532 0xc8c1a083431052 0x4cc0c687e08acb) (w 0x12d4436826b04a2 0x140c0498475093e 0xa6415d85890ada 0x1b122b6c0390816)) (q (w 0xc8c2b686c591c2 0xa2416a838103be 0xaec14c86c491e3 0x77c47880c10a06) (w 0xd6401c82d50702 0x7b414486d30646 0xa6435c856c91e3 0x159447886ab0072))) (q (q (w 0xb540ef882903da 0xa2436983590682 0x173a0f6c3230686 0x1ae449c456580aa) (w 0x11d4049800b02b6 0x10e415b82b9086e 0xb540ef828903da 0xd6401c83410686)) (q (w 0x11d20adc6d30646 0xdc40cc82a10842 0x16841c881ed856a 0x24c2b885750afa) (w 0xb540ef88bb051a 0x22ea15bc3590072 0xc8c15b42b98182 0x24fc4c642b78da6)))) (q (q (q (w 0xbcc3ad8021004e 0x1c7a2b6c3871136 0x212238fc0b1040e 0x154c2a8814103da) (w 0x13620f6c54f0a8a 0x7b4124807b1182 0x21140d3886d0b0a 0x9c0a8814d0306)) (q (w 0x77c15b80030042 0xc8c1ac803905aa 0xb540ef856d0da6 0x1b4c19183590072) (w 0x256c46b882a83db 0x77c01c88bb0182 0x304415856105aa 0xe416a81df1176))) (q (q (w 0x15b6103872a856f 0x11d40da86bd0cc2 0x77c4a6472b86e2 0x108c3c6858e9053) (w 0x1404062478d829a 0xa64360854b1093 0xc8c3c6872b1052 0x1cae0a6812d0072)) (q (w 0x4dc362c6c50d51 0x9c0a6864b0e56 0x1b4c15b80030042 0xc8c1ac82d50702) (w 0x4a40a542b783da 0x9ac12881530312 0x11d424f84b510da 0x15e42b3840d0a82))))) (q (q (q (q (w 0xa6404985710af6 0xb543ad88bb051a 0x88c2cf45678072 0x153a2cfc3870a42) (w 0x15142dcc5b90dbe 0x69c2cf82990d82 0x9c0a8814d0306 0x159c36fc2d50042)) (q (w 0x159e1c380390646 0x1fc409b87551175 0x159c06086c50e57 0xe040ef81ed056e) (w 0xe41a0834305aa 0x56c369832306b2 0x150c2a0877683db 0xade14685710af6))) (q (q (w 0x56e0ad86b703d9 0x25e20f6c503112d 0xbac17983fb04ce 0x159e42281a10a42) (w 0x1b1614c81330a41 0x92c3aac9270aa5 0x1b144c682f312f2 0x21144a88567029e)) (q (w 0x155c08d814c8eef 0x25e4127824d03e2 0x140c27f886305e6 0xd6401c87770182) (w 0x1dde1c186d30646 0x1322b3c1a70acd 0x1b1428789ab123e 0x102c14c856f10c6)))) (q (q (q (w 0xf22b7c38303be 0x92c026850f0a1a 0xbcc1fd89790206 0x159c2b7898d05d6) (w 0xc8c1ac8039108a 0x77c3bb83830da6 0x7c44748552807b 0x25e403b824f049a)) (q (w 0x218c17582f307f6 0x3044ba850309f2 0xe40ef8777007a 0xb54369832306b2) (w 0x1744262403d8512 0x1de0d08589131a 0x1c42127c71f0cd5 0x93c253824f09ce))) (q (q (w 0x24922b7c95b098b 0x1104388c4a5041e 0x106a220c1df0b12 0x85c0f984690292) (w 0x21b41338269037a 0x9ac10784748eef 0x7c40f784150aae 0x1ddc0a78151025e)) (q (w 0x40c4ba89510896 0x172429480910d02 0x30428184f909fe 0xe040ef856f0a53) (w 0xc8c1ac803905aa 0xa241c583830da6 0x1b44326456f807a 0x11023c6c0770eef))))))) (q (q (q (q (q (q (w 0x15bc3c685290eee 0xb540ef8289007a 0x1b4c19183590072 0x31201ec38b0706) (w 0x218c3ad85230006 0x5340f889788883 0x22ec4c6802705e6 0xe4060872b0fe2)) (q (w 0xb540ef84408a53 0x25542bd44418706 0xc1a15bc28d056e 0x40c15b83078042) (w 0x110436882eb07f6 0xe0c29480390ace 0x1b4c191835905aa 0x21c435d42b783be))) (q (q (w 0xe2c1c085298d7a 0xf601e82b70c96 0x45c40f87f10299 0x24c33281e503de) (w 0x1c7c058823b036a 0x193c3638475091e 0xe2c01e8439086e 0xd6416a803902b6)) (q (w 0xc8c36983410686 0x74429403d83be 0x74011815082b7 0x69c0fd8988856f) (w 0xbcc0c58161056e 0x1ec12484d90f26 0x2114420832306b2 0x159e103866883f7)))) (q (q (q (w 0xadc2b7c84910d9 0x15ee37f80390112 0x77c420884503f6 0xd6401c803d0112) (w 0x1cc23bbc6d30646 0x1cc6253865f09d2 0x1cc43c6c1c50ad9 0x1e343674731849e)) (q (w 0x25cc2cf478d8cd2 0x15b414c84230d96 0x4b410381c50402 0x238432f4201871e) (w 0x1cc43c682010cd6 0x5340d081a7025a 0x58400e8023056e 0xc8c1ac838103be))) (q (q (w 0x15b639e85fa8403 0x1cc621c843708e9 0x4dc2b688e10d55 0x8c15b814d035a) (w 0xe0404c8161003a 0xf43bb856d8402 0xe437f478d839e 0x26123f8c1df06b2)) (q (w 0x77c3c6833f004a 0x1b4c19183590072 0x154a3c6c1cf007a 0x89c0ee41a38346) (w 0x98c3c848298232 0x9c0ed81dd02a2 0x27445948498042 0x7b244bc1df10a7))))) (q (q (q (q (w 0xd0c41482d51092 0x21b411388f683db 0x212627c84ff0aa6 0x22401c81df0af5) (w 0xf432781fb108a 0x1b4c19183590f1a 0x15ee0b7815083f7 0x136425082f30c39)) (q (w 0x15e414644d789ae 0x135e26b82130f1b 0x304384811f1175 0xb5436983590072) (w 0x22ce19183410686 0x21143b9812f1091 0xc8c1ac803903be 0x26c04e88410da6))) (q (q (w 0x5dc225477383f6 0x5de08f85e103ba 0x2126384811d1165 0xe4459c1df0dfd) (w 0x1b4c19187f09183 0x178c3f685ea8fe3 0x46436c47ed867e 0x6ec3f846d9836e)) (q (w 0xd0c08f828903b6 0x47c36c48d78646 0xb5426b83588db3 0x210419183410686) (w 0xe1c112884689af 0x1fc40dd81d909ae 0x77c08e811f0232 0xd041a182d506b2)))) (q (q (q (w 0x6ec0f644d78646 0x210426b81ed83b6 0x1b4c1ac803903be 0x214a26bc3230682) (w 0x211e0ef87f18072 0x1b4c191835909ae 0x135c3b9884889af 0x26120fdc1df03f6)) (q (w 0x1b443ad44d783be 0xe0c420898c8ee7 0xbcc21f48e98712 0x47408c877311d2) (w 0x1b4c1ac803903be 0x235c1c483830686 0x7b442083230682 0xe442081df0682))) (q (q (w 0x214c369832306b2 0xc8c1ac803903be 0xbcc49c41ed8da6 0x274124899109b2) (w 0x1ddc0f680c11092 0xc8c1ac803903be 0x1af20f6c1fb0da6 0x7ee33086a9058a)) (q (w 0xe40ef811d0dfd 0x842b78150887f 0x10fc0ed81b91182 0xd641a1843f8072) (w 0x1aea2b7c6d30646 0x1dce114811f03f6 0xe442d185770519 0x15d4146439185aa)))))) (q (q (q (q (q (w 0xa6420647778aa6 0x11d4146875b0ae2 0x212616a8391096a 0x6ec0ed877303b1) (w 0x8a4363456f8ade 0x178435b47739002 0x7b401e856f0866 0x214e24a82048adf)) (q (w 0x23061c783870b19 0x5320d1c1a90345 0x154c0d1818312ea 0x1c0a0d1c1df09f2) (w 0xac431c41a9844a 0x19dc0d1814a8c73 0x211c2b7470383be 0x211e369832306b2))) (q (q (w 0xe446bc0891165 0x23a6369832306b2 0x6b4100873d0bcd 0x23a401282b7067e) (w 0xc8c2b7809903da 0x4bc2a94201908e 0x1ef41a1456f8296 0x4dc45447bd8682)) (q (w 0xac431c843a908f 0xdc410785b48877 0x27408e8708841f 0xc8c42687bc86e3) (w 0x21b42b748a986e2 0x6dc0eb82270442 0x140c2d3843a91d3 0x1cc408c88468877)))) (q (q (q (w 0xc8c21d8939036e 0x82c0d148f183be 0x23c40a581d702da 0x77c21d8939026e) (w 0x5b619181b70e62 0x5b4105c11f11d1 0x13fc19181b70e62 0x154a0b6c1df09f2)) (q (w 0x11d41358215048e 0x211c0828107035a 0x23a4114811912fa 0x14cc0db873103be) (w 0x13e427f832311e3 0x22a40b6820b03be 0x1cc41b884f909fe 0x3040ef8323036e))) (q (q (w 0x85423a416d8186 0x7c4135420b83e6 0x5b40b0803c91e7 0x804369832306b2) (w 0x19543288648922b 0xe040d6856d0bce 0x245401282b7067e 0x1b4c1ac816d007a)) (q (w 0x5b60f683230402 0x884132840d0b39 0x7641fd85710aee 0x1b4417582f3051a) (w 0x10fc22080030376 0x1b4c19183590072 0x80619e83890706 0x10fe01c80c11151))))) (q (q (q (q (w 0x77c21f86b70401 0xcf419183590da6 0x53c0ea88f28403 0x40c37f897511d2) (w 0x27427f84f90d02 0xd6401c81df0112 0x1bfa21fc6d30646 0x77c21f8731036e)) (q (w 0x22419183590072 0x1bfa21fc09d0da6 0x88413381d702c6 0x13e443686810372) (w 0x77c044809d09fe 0x1adc19183590072 0x8041a186d3087e 0xb3c1fb41638646))) (q (q (w 0xcfc044809d1176 0xe40ef81630682 0x5b4369832306b2 0xbac16784ee82c7) (w 0x200c1fb809d126a 0x58c1c58341067e 0xc8c36983590072 0x192a0b1c16d03be)) (q (w 0xe2c1c081ed0a52 0x5820f6c16302da 0x806191833f004a 0x58e0b1803d03da) (w 0x6ec28185c902ed 0x76c1c4838b0512 0x47c0ef83410686 0x13e447486fe83db)))) (q (q (q (w 0xc8c1ac803909fe 0x27404d81df0da6 0xd64369803903da 0xc8c0b6811f103e) (w 0x9a41fd41ed82c6 0x5040f88091042e 0xbac2df85250a86 0xe440988170676)) (q (w 0x11a4205816f0306 0x25cc40a814d08e2 0x58400e80230582 0x5b40ef83830712) (w 0x1b4c0f6803d02c6 0xf4100832306b2 0xe2c100409183da 0x7b401e816d0122))) (q (q (w 0x246273881c807b 0x10c0a341618cc2 0x121c22f88530087 0x58e24a84df09c2) (w 0x13920b6c3b702c1 0x4020c1c1010602 0x58e275825d02c6 0x5b435d41ed876e)) (q (w 0x18e20b6c6bd007a 0x20442e383bd0b4a 0xdcc414883f0896 0x47c19183410bc2) (w 0x10fe1d58706842f 0x232c220c81d0cbd 0x121e01a86c88897 0x112e27383b70895)))))))) (q (q (q (q (q (q (q (w 0x13e44cf881d0cc5 0x139c3f68287130e 0x47c40f83b70646 0x26c04e81df0896) (w 0x13be018814c8897 0x261c27c899f0d85 0x1496358881f050e 0x17ac41f82271021)) (q (w 0xee4292833f0bc6 0x19a40f686b1077a 0x27408f83230896 0x77c01e82170136) (w 0xd7401b84ee83db 0xee4357844b890e 0x1b3c30786b3077a 0x85c04e809b03da))) (q (q (w 0xc8c0b6811f103e 0x4120b6c03d03be 0x84c135826d035a 0x232a0f6c11903aa) (w 0xf41db848789da 0xefc292c6a909df 0x14a635d816d007a 0x140c15d883f0d45)) (q (w 0x207c225809d0136 0xf14294811f042e 0x77c191816d0786 0x1104359416d807a) (w 0x164c0dd8502842f 0xd0c2f081db0512 0x2672220c11f0682 0xa240dd852985e2)))) (q (q (q (w 0xc8c1a181db0882 0x1c0a220c11f03be 0x30404a45438372 0x15b61de875a812b) (w 0xd0c1b982d50722 0x6dc39883710682 0x10ec1e443918646 0x11d40f683750b66)) (q (w 0x23a408c88470b1e 0x13e427f89350e62 0xe4404d84f10a5e 0x77c19181b7128e) (w 0x8542da41ed86e2 0x1d9c216858f08ea 0x7b401e4215836e 0x52413541ed82da))) (q (q (w 0x115c1ae821503e2 0x4640ea88470542 0x174c2c384ff11d2 0x24d41de83b9077e) (w 0xe4404d84f90e62 0xc8c0db894706e2 0x5b401e81df03da 0x13fc27c88e88293)) (q (w 0x52408f87090136 0x6dc1b88731128e 0x5260ef832302da 0x47441484f1115d) (w 0x5b60ec81bb03ba 0x53c2df81a109f9 0xd7401880370892 0x5b40f6c75b05e2))))) (q (q (q (q (w 0x47423681b90976 0x20a40ee81d91002 0xdcc1c784b10452 0xc8c0ef83410686) (w 0x12fc16b88ba82db 0x112c0e8846d067a 0x26c04e832303a6 0x14a4460421583be)) (q (w 0x274191844b09f2 0x20041c8c1df0136 0x74c0e88215067e 0x7460b683230962) (w 0x85626082d70891 0x10ee2e48229128a 0x10ea22bc37508e9 0xcf40e881df126a))) (q (q (w 0xb5c0f644bf82da 0xc8c40486670982 0x12fc225811903aa 0xc8c0e88731067a) (w 0xf40a4816d013a 0x3141ae41ed83be 0xaec28f84bf85e2 0x77c19189350016)) (q (w 0x1d42294c09b013a 0xf22297c38f0342 0x16a4297826b0426 0xdb41c585890aba) (w 0x41443b452f871e 0x155c0ae85350ad6 0x112408585c28ad7 0x127c3b584750aef)))) (q (q (q (w 0x10b40d681a10ad6 0xd740188037029e 0x14bc17882f7078a 0xe2c191873103be) (w 0x15dc25d452f871e 0x14bc294457788ea 0xe3c1c8811903aa 0x1cc40f6833f06da)) (q (w 0x52401e816d03a2 0x111c2a1416d8646 0x24e4205883708ea 0x1bfc15a837506ba) (w 0x110404e809b0a52 0x47c2cd881f0896 0xf40ef832302da 0xae41ae416d8292))) (q (q (w 0x7641c5838f1092 0xdc41a0834306e6 0xc8c0db89470e62 0x75609b842c83a3) (w 0x13e427f838b11e1 0x6dc4a381d10136 0x7b61b881df0646 0x24d40f6843b067d)) (q (w 0x52401e81df03a2 0x5b419181b7128e 0x1dc40c2876683a3 0x8b427f8557025e) (w 0x1c240eb809b044a 0x1cc44a381d1023e 0x5240b681b706e2 0xd720a4c1df0646)))))) (q (q (q (q (q (w 0x146c06283c90946 0x152c360855d0b52 0x5b60a681df0b12 0x8340b683f304d9) (w 0x9c01081c30422 0x156c2b8828d0006 0xb541b981df0b12 0x5b619183410686)) (q (w 0x840e1c5490d81 0x31437f851f004e 0xbdc1ae84270126 0x11c40ef816d05e2) (w 0x1b320b6c3230686 0x4225878d0a7e 0xd0c16a816d000e 0x52401e83230682))) (q (q (w 0x1b1c38f866482db 0x7b62fe86ca83a3 0x5b40a481d10c9d 0x7460fd895a82db) (w 0x21820fdc4ed0c91 0x69c43684250426 0x1b040a8814d06ba 0xc0138021018a)) (q (w 0x157428d875b0a96 0x77c0e883c50b12 0xdcc0b687310292 0xd041a182d5007a) (w 0x15e429f41d18646 0xdc3cd8211851a 0x4178835d0062 0xe46000875b0573)))) (q (q (q (w 0xd0c1b982d503a2 0x77c19187310682 0x5b60b68149007a 0xedc3258161049d) (w 0x5b40e8c3bf12b6 0x19920b6c149007a 0x7b6002861b03da 0x19241db81fb1195)) (q (w 0x940ef875a849f 0x1aa41db88ca8877 0x1c7c276865e8883 0x33a127c24f0882) (w 0x128e32984418ace 0x52401e8099049e 0x24431f416d82da 0x7440b6424f8caa))) (q (q (w 0x11d20b6c149007a 0x3043b141d189a2 0x7460df81d109a3 0x53415081ef06b9) (w 0x11d428180270042 0xf14191810703a2 0x9c010814c8a5f 0x1ac22a1c9630a06)) (q (w 0xd43cd454991d6 0x13d4061813506ba 0x7a447145938a72 0x1d24270459d8132) (w 0x754215845108e2 0x13443ca45b5826e 0x944b585c38492 0x69c2a7465183be))))) (q (q (q (q (w 0x11644b285cb056e 0x6f409a812f086a 0x77c0fa81f909a6 0xe042a446a38492) (w 0x59e00281668a93 0x1dba266c0050999 0x1411a46af800a 0x8c60028230846b)) (q (w 0x1d4a12ac00504a9 0x143f446bd800a 0x7f600281fc8d93 0x4a007c005001d) (w 0x1400b4013800a 0x190e0028642802f 0x20c22fec0050bf9 0x1430046cd800a))) (q (q (w 0x1b4600288688c03 0x1e62381c0051275 0x144964731800a 0x1d4e00289368ea3) (w 0x82a002c00501f5 0x56c04f40fb837a 0x77c4b2420b92c6 0x99c06a4763804a)) (q (w 0xd740fc82cf07fa 0x1d8c06181350722 0x52419185930afe 0xef4258816d03be) (w 0xcf4292803d0772 0x16dc23a4593804a 0xd74121861704f6 0x1c060808d09a2)))) (q (q (q (w 0x12c40b683230b26 0x14941dc83bf077a 0x7ac23a427b807a 0x237443684a504de) (w 0x41c4be820b0b27 0xe2443185890a32 0xc8c13d833f07e6 0xee41de81df0292)) (q (w 0x5b429283bf0d7e 0x150a13dc03d0962 0xe44083897d0b26 0xfcc1c488630b12) (w 0x1afc13d83410686 0x5b40ef81490646 0xee41df83bd0962 0x259213dc525007a))) (q (q (w 0x1caa1f9c1df02b6 0xfcc1a083430712 0x9ec09b89630f9e 0xc8c258816d0a4a) (w 0x1b1a13dc1df0292 0x14f409443f39006 0x5d409445258a2a 0x11d410685548b27)) (q (w 0x164c29b853d081a 0x10ec1ba89c70cce 0x9419e816d1006 0x52415c844b000e) (w 0x11d2106c323007a 0xa340468571081a 0xc8c21d837512c2 0x940b681df007a))))))) (q (q (q (q (q (q (w 0x235c1f7440d841a 0x1adc01e820d081a 0x1e6a106c323004a 0xfbe1ae80370062) (w 0x1036225896701aa 0x235c2aac2a106b9 0x16b429c8583081a 0xb5c06b83c90b52)) (q (w 0xc8c10682b10566 0xcf40b68149007a 0xbc41f7416d804a 0x144428a855b0a7a) (w 0x1c000809f0d6e 0xbc44c6420d83be 0x77c46b835d07df 0x157428084be881b))) (q (q (w 0x8c36085450a96 0x77c2068003003a 0x262426a440d841a 0x11d44b281eb056e) (w 0x42c09a85d103a2 0x230428c820b0b12 0xc8c43c849b071e 0xf41b681df0292)) (q (w 0x7ae24f880483a3 0x112c09c853d12cd 0xc8c04f89650a2a 0xd7209cc1df0292) (w 0xac417882b911ae 0xae627588ca8417 0x150c2c081370a5d 0x14062b08648897f)))) (q (q (q (w 0x12fa28ac00f0bbd 0x21e446085890722 0xf0c0ef81490646 0xe3c24d803d078a) (w 0x146609980d4897f 0x1424283854f0afa 0x54446b804d06ba 0x53a297c44b0296)) (q (w 0x224026835d0a32 0x143428b809f000e 0x14dc29f857d09fa 0x8ac134852f0252) (w 0xb5c1fe84c10206 0xef40a4843b059e 0x9ec1f9803d0772 0x19f4012838b1012))) (q (q (w 0x1cc09c450d8646 0x7e409a876280e7 0xee42b6451989a2 0xff413284c08a5f) (w 0x146429782cf05ae 0xfcc012850d12d6 0xf4191838b0cfa 0x143613d81df0292)) (q (w 0x153c09481330295 0x14e443684c10456 0x25742d485af05ae 0x52401e816d0792) (w 0x94404850d03be 0x27a28cc323067e 0x1496003844b0a4a 0x15642c981a10295))))) (q (q (q (q (w 0x11d421e84230a82 0x224046896f06ba 0x4e41598375138e 0x52401e816d0a32) (w 0x94404850d03be 0x941058323067e 0x52401e8323067e 0xd74178895c82db)) (q (w 0x52419189850417 0xf41b6850d03be 0x16e428d443d871e 0xbc41ae8519818a) (w 0xadc0d081a70b3e 0xe3c106843d0006 0xf4191816d06da 0x1adc28681df0292))) (q (q (w 0x42c22b83c882db 0x4bc0ae85530b5a 0x14944b2808d12c6 0x77c4b5835d05e2) (w 0x130416b895c82bb 0x14340ae822b0cce 0xd7417880731012 0x52419f802512d6)) (q (w 0xf4191816d03be 0xc8c4b5820a80e7 0x5b428681df0292 0x1cc1c7803d06da) (w 0x154c085847482bb 0x21b2085c223096a 0x9b424f81050a6a 0x7bc0f8810b0aee)))) (q (q (q (w 0x167c178835d0217 0x6840d381ad026e 0xe3c0ae82b702b6 0x77c01e832300e6) (w 0x1ce35b816d0a1a 0x6b411588b10295 0x13412582450426 0x108c210879b0fca)) (q (w 0x2614046835d08ea 0xf142c4820d0272 0xf0c24d89cd081a 0x143c2a083230292) (w 0xf40ef807310f2 0x6840d3859e8273 0x10ec19f8139056e 0xf0c28681df0646))) (q (q (w 0x126c4e6803d078a 0x74209cc6b700e6 0x1ec26a833f086a 0x126c09c82490ca2) (w 0xf41918073078a 0x1e3408340738292 0x1dda083c4b508ea 0x24c083842d0266)) (q (w 0xbc417b835d0dfe 0x88c0ef839112ba 0x6b42b541078456 0x84409441398342) (w 0x6243aa41298296 0x127c09c826b0252 0x41413841298aee 0x11a445384ba82bb)))))) (q (q (q (q (w 0xa32094c129084e 0x9ac12885690ae6 0x4a40aa8153034e 0xbdc1ae86ff0126) (w 0x77c1c8895d05e2 0xdcc1a18149020e 0xd041c7870f007a 0x1462083c32300e6)) (q (w 0x5441ae81a1034e 0xc01380210dbe 0xe3c1a183910e1e 0x52403983730682) (w 0x4a619181df007a 0x4a408383c50eb5 0xf41b9834303be 0xc8c0398341071e))) (q (q (w 0x91c2ab41078d6e 0x5241c887bc8253 0x2574178835d0182 0x1c3c1b98343097e) (w 0x77c0398341071e 0x54e0838323007a 0x6840d381ad0215 0x9c0108151029a)) (q (w 0xbdc1ae81d502a6 0xd0c25f895d05e2 0xd041c7870f06e6 0xf403981070646) (w 0x1aea039c6b703be 0xd72039c07304f6 0x52a083c14f0062 0x1484085c6c5106a)))) (q (w 0x26141ae82f1131a 0x127c20b84470896 0xf433384bd0982 0xa242cd81df0292) (w 0x5360398323067e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,999920074428203156),(4,1130538761300140230),(5,1805979735667294212),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(20,53330475032593),(22,108312969494662),(30,51682885673001),(31,118209782120595),(32,122060220301447),(33,11678310543),(34,122060220457095),(52,56630687752199),(56,122059683774639),(57,54981420556329),(58,56631426015279),(59,1405115745175741733767516148746220968320770054),(61,572013783363805225),(62,792728651904958600),(69,10404378035472652779547),(72,140204712902839),(74,26297162090371741957390355),(86,9002970490152766840979),(91,117110337503365),(95,118211795656837),(104,32040334703960659788636198),(106,12027736546106338050089),(107,69827377856604),(108,43610993503228078565576781554747749491217308071476456543761039378),(109,155037179830299),(116,212945636320753039272520499204),(123,563003284902903825),(125,441397847418920998),(131,26297162157924637863100423),(132,563003285440184340),(133,9683596973183987975960744513545159924913526874148),(134,16980386012),(147,10773348923201055662084),(148,14905446627756328017964),(149,11544076420),(156,2555846082364872515314046105649193),(158,1745041),(159,10847144907794660253702),(160,10847144912193109417990),(162,69827377856572),(163,11678310534),(164,47834460495913),(166,309517049750157625861320548373),(171,77078097870495646521802942),(173,22542538678277),(174,1297089473267761168),(176,1148557008099377206),(177,140202833854647),(178,9445872513900546457788),(179,102266259734690),(187,110016824832366882230444052),(189,9002839869819446468756),(190,10256777048639016419346),(193,9408965512753544028350),(201,135252212621487),(203,16040648871),(204,69826371084375),(209,2150079033842598957475367904919556),(212,68723436593188),(213,2150158271677774314969489413120046),(217,21104030009139818081447655068085469228),(225,121198576795374533795184646),(234,495452588557656105),(239,67),(243,1107989974287311029),(245,563003834994483255),(246,9335052399928568274998),(253,1157564204535513140),(254,633902378470018916152197423266),(255,17114259637),(256,3468402264857574277141),(257,69827377741886),(261,20937491106743614927114551351960944662),(263,15053110685878018875453),(265,1819524075560099884),(266,110016861721360227189096492),(267,77380587516765934992490550),(279,4058770141607484596265),(280,103915996954786),(282,139100905914530),(283,68725651431484),(284,1153060607593193645),(295,9335052399378812026932),(298,1148522920622260386),(304,1182078345683406502083690926921352937526697988),(313,80273342496835),(318,887298196832829572),(319,896305396087570564),(320,950348591616016516),(321,124804368744580),(325,1459212463857246212),(326,1459221259950268420),(333,463924642990972935),(335,1468220762757849094),(336,1468229558850871302),(347,26391030702085),(348,17114603742),(349,15053020595190753755202),(351,923326993851793540),(352,454889953395122181),(353,932334193106534532),(354,140204712927415),(355,986377388634980484),(356,17614339972785212019921104479910543366),(357,119860593524899),(360,53332622811168),(387,37936372719621),(390,140202833838287),(395,140752589668557),(406,1751951388109856789),(413,37480722140567033904218156),(421,120960574849172),(425,1130537661654278292),(431,135254360342735),(432,14899929286),(435,15101255887),(436,1108020213407473862),(440,382836208453361669),(441,52232909922324),(477,122408425186410819356295234),(480,53332421550148),(486,311992929939422362203222278210),(494,123709823779023),(503,262474119442187531080054620166),(505,16912310364),(511,9003002017000365129797),(516,454896551270432809),(519,227),(521,37782953708079925550268453),(535,752161617823416390),(536,9408979023552627589310),(541,32040223973969267557703701),(543,17181941985),(544,1135006621832806454),(548,1639370194458083372),(549,391858250309730311),(556,1648378493358686254),(557,1648386740299874350),(562,454917444139106381),(579,16980386014),(593,1134988478279761972),(594,14905536733288342437946),(596,140754468692149),(599,1148555905367113890),(610,1139531664151527478),(612,1153060608667254972),(614,77380661434354321914781858),(616,47832917008403),(617,572017629976780822),(619,234199826416320516),(624,1153061708313116862),(625,131401304367238),(631,1139534406622027817),(632,1751936540138848260),(633,1148555359906676919),(634,1769950938648330244),(635,230282539526695494737429979142),(636,1787965337157812228),(637,14899724475),(638,1751958533056086060),(639,1823994134176776196),(640,1008875592206434356),(641,1842008532686258180),(642,945855437886095507),(645,3252489),(649,3252501),(650,65894058146388948185825332),(651,3318037),(654,3252503),(656,262470492037476332793191841836),(657,3350807),(659,3219739),(660,17614197995917986568899581996653780998),(661,3318043),(662,3350811),(669,3252517),(675,3252519),(676,1134976383652200541),(678,3350823),(679,1769972931565568044),(680,14646976032994075500562),(681,1783483730447679532),(682,98531217826241567279726598),(683,1819512527466643500),(684,1842030525603495980),(685,14352044320389790793794),(687,14794766178158820032578),(689,37480611392548597437677612),(690,1134987379641188476),(691,1135008823070654518),(695,980480549788311002314281656356),(698,3252549),(700,3318085),(701,490917101146767368),(704,3252551),(706,3318087),(708,14942340130748496445506),(709,14757800630218742456338),(710,14610298737421724516418),(711,224307217989731),(712,99515802632276),(714,32039854998555396720312336),(715,3318097),(717,68726255427661),(718,12080046101),(722,3318109),(727,3318111),(728,80273342496875),(730,77380661294669605875671081),(733,80273342496808),(734,80273342496868),(736,954843394345042004),(737,314465485176818742300386705412),(738,3285357),(742,1652857348336697348),(743,1134987379439861884),(746,1143994578694602878),(747,963850593599782998),(748,819735405523927094),(749,80273342496870),(750,1008886589873487968),(751,810728206269186100),(752,486444288650321940),(753,486444289657053225),(757,454900949786730537),(763,463926292795531271),(766,9408979010355669147810),(768,77380587633839737786450082),(770,1153060607592603709),(773,2150098844208105591415719610859524),(774,2150098844208105591415721020260358),(775,2072801),(782,307041169819187842248950251586),(784,9445872513900344942653),(789,1098979476296319124),(796,1567320846489067599),(801,1148541615004549255),(811,1491011),(812,117107988676648),(823,262468981064678267941168398340),(825,382843355748802580),(827,2150190453584585897409895756611588),(828,968375087236456583),(829,9445881522749001416894),(830,563003285440184388),(831,495452590436704297),(832,980480551227332701892322541600),(833,69825498669118),(834,138005219827910),(835,495452590638030889),(836,1148555356550946997),(842,68727664844845),(849,2576118583007859219960479380316178),(855,74357940746170613403762836),(860,140213118500505720982149428001397092171780),(862,1139514621721690274),(864,88859811120683203371794438),(868,77380661402821424854696098),(870,9408979010357816631458),(872,8043748802220791185540),(873,51682885672982),(874,68725181653069),(875,69825297276990),(876,172881056005563541084963187352185109266436),(877,117112082825397),(878,67624126308374),(880,51682885394454),(881,34088551882774),(882,9445881522748330311893),(883,50583374045204),(884,17114521813),(885,103366240919692),(886,60480052568134),(887,120960709206197),(888,12950091770787864870978),(889,69826371108947),(890,139102516822221),(891,9445881522748867313852),(892,120960574963893),(893,14899929223),(894,69827176415287),(895,2435213424755130548228),(896,3173137230899041058820),(897,633901773896676362166604251298),(898,120960574922900),(899,17181712604),(900,30240126828564),(901,17114521798),(902,968383332164452484),(903,563003285574426644),(904,14905536733288342437936),(905,9999908916),(906,1139531666433941652),(907,101708449873960),(908,1153060607593390268),(909,140754468577468),(910,135254360342663),(911,16980041909),(912,120960573808661),(913,15101255878),(914,16980336855),(915,9076798001592225161382),(916,1139534415481462938),(918,46733808001044),(919,140754602959056),(920,77380661434355418943291554),(921,572010484828921878),(922,968375087236792486),(923,118209849516195),(924,32989040254996),(925,14295867540),(926,1212561),(927,69827377725500),(928,69822679760934),(929,100617461842022),(930,9371954918370892693659),(931,68725651243059),(932,105007051849766),(933,13540387581146570522690),(934,9445881522749001547998),(935,14429888659),(936,1148517422661386385),(937,123709689569415),(938,262474118076966323544475885574),(939,436900846270783557),(940,32989040255012),(941,262473514794756239832709087236),(942,67627213692964),(943,572010484829143110),(944,53332488618001),(945,310776963000320006),(946,495452588020785190),(947,34088551882790),(948,463926291520200745),(949,68726724984891),(950,68726255132717),(952,454892702644117542),(953,16912310325),(954,68723033915412),(956,16510574807),(957,68727664771125),(958,69827377725493),(959,34088820334630),(960,38387896255756103330676780),(961,563017029335531597),(962,68726725247027),(963,563009333827764284),(964,563003285440069692),(965,140202498285778),(967,1004420928631717972),(968,69825297104947),(969,572008833883758630),(971,9224227824150620070042),(974,68727664902197),(975,936845491127328910),(976,563000534983155732),(977,936843839980814476),(978,1144031959606616104),(979,115460667506835),(980,14295687315),(981,16980304085),(982,12751888526),(983,1507473),(984,563017030140862524),(985,135254830145749),(986,32988100558865),(987,69827377741879),(988,572025878663061559),(989,123709823836368),(990,247613700556306142509884555268),(991,59380406312996),(992,572010485097603104),(993,936845491261546632),(994,990895283725566097),(995,135254360244371),(996,118210789040275),(997,9076694401758298259591),(998,314470321470415540720478142508),(1000,140752589652173),(1001,17181712591),(1002,101167217803325),(1003,604181237950603191448037507108),(1004,123709488275664),(1005,140204712845502),(1006,118211795779765),(1007,122058542801041),(1008,60480052568102),(1009,56631627399206),(1010,69827377872958),(1011,77380661402821424921804962),(1013,9445881522747390746814),(1015,4501496501875354673202),(1016,25692293401736602496196629),(1017,9445872510600199241915),(1018,122058542555271),(1019,463924642386993193),(1020,77380587633871627382005948),(1021,247725470047715335),(1022,8302034746641488691220),(1023,33551491978487742350098473),(1024,16912310332),(1025,8389484636),(1027,14430101702),(1028,8389361723),(1029,9408965508355497582782),(1030,69827176046639),(1031,6174711875),(1034,486444287844851717),(1035,1639378441399271473),(1036,3099395315889445421062),(1037,1148557009711120606),(1038,1153061709319749815),(1039,7181475876),(1040,1148557008100319422),(1041,262462330902642123870004674578),(1042,572013782222954537),(1043,30239858483222),(1044,29140078370836),(1045,6641395388264651079732),(1046,68725651152941),(1047,1824002384541089808),(1049,56631425687559),(1051,59380540940324),(1052,772470550095933517331647990608296416822087462681416089604),(1053,463924644199129120),(1054,1135029716073300092),(1055,55531578957860),(1056,8523702366),(1057,69825297104955),(1058,8523595835),(1061,163425616602537183589726994436),(1062,454893802491289620),(1063,69827377455136),(1064,1004420926618452022),(1066,1148557009576755388),(1067,1148557007965880501),(1068,14430027871),(1069,7932671965476793278505),(1070,572024229395554366),(1071,7181475908),(1073,123314344747336099095494722),(1074,113811265822860),(1075,1107989974220161063),(1077,1837529677708247086),(1078,1819512527466668073),(1079,69822209974304),(1080,140204712886453),(1081,140204712566957),(1082,981902380337037398),(1084,1010197460063806521014512951362),(1085,38085074311363111413989420),(1086,118211594346631),(1087,140202162667718),(1088,140754468642997),(1089,2576128491365168170659189658861612),(1090,55528894341140),(1091,2150175606767775954911349197504528),(1092,56631627382820),(1093,4095636594411230838790),(1094,463926292258414633),(1095,454892702778163205),(1096,436895898266763281),(1097,1108007568553951303),(1098,68726725247067),(1099,3136189716049103593478),(1100,1139523418284261516),(1101,69827377872990),(1102,1153061709319676109),(1103,114360954527884),(1104,68722698330144),(1105,463926291117498400),(1106,1468220762757849127),(1107,4021840609817492029444),(1109,463901001544548359),(1110,56631426162767),(1113,243207025469734916),(1114,999912377309855878),(1115,122060220833975),(1116,950348591616041092),(1118,117110270763140),(1119,936845491127328904),(1120,119688268305299409180672066),(1121,7859159753297432559764),(1122,10000318504),(1123,135254360367302),(1124,68725651120160),(1125,17181712606),(1126,4685909891720273322016),(1127,463901001544704022),(1128,9335178535360133562461),(1129,1153061707239112879),(1130,14765695109),(1131,243207025671061508),(1132,1187973),(1133,69825498636355),(1135,133),(1136,17114603740),(1137,12215287956),(1138,1153061707440578750),(1139,17114603728),(1142,1153061708313141438),(1143,140754602811582),(1146,15101296855),(1147,69823015346224),(1148,1098995421161300116),(1149,69827176546359),(1150,81917643235378),(1151,1643872141999194156),(1152,139102651064525),(1153,14430101639),(1154,1212551),(1155,15101255815),(1156,140202833854684),(1157,123709958095053),(1158,9445804952206936891567),(1159,1212425),(1160,135254830178519),(1161,68726725247029),(1163,936861434247258248),(1164,112711754195080),(1165,1507463),(1166,140200014921894),(1168,968378385771675814),(1169,959367887847833764),(1173,981901280825409620),(1175,9408979023553500029150),(1176,463901001477644326),(1177,2576128490155799620174094440783916),(1178,15089819494550180372486),(1182,12349243537),(1184,12876304794493026664514),(1185,563000534983090213),(1186,563000534513369133),(1187,391858251249369095),(1188,1468229559052197894),(1189,1008926177124515936),(1191,121504558719036),(1192,55528357437448),(1193,1135007723559043196),(1197,1134976383651856436),(1198,311992929976338370547801489474),(1201,47832447107091),(1202,2435204416456364179460),(1204,14315123789751604518916),(1205,26296571794562482562048004),(1207,68727664771117),(1209,454917444138770437),(1211,2028404386586195586886435954900998),(1213,262470492037476332790507159556),(1215,122060220809399),(1216,122060220588179),(1217,454892702778335252),(1219,119687567288493311217205314),(1220,1648378493358686257),(1222,262474119257666047147430658054),(1224,463904850171043881),(1225,17614096576439607659654618920056406020),(1226,463901001410486280),(1227,423386199232012307),(1229,109412279713926),(1231,463926292795170823),(1237,55531914371117),(1238,68723637919792),(1239,1842030525804879918),(1240,2150190453584401461496005454520324),(1241,25994783133581884581265412),(1242,309517049676330112222436499502),(1243,25994340339658275512434692),(1244,982961267046021349965711179794),(1247,68726725238869),(1249,17613609726801645310645872814238875652),(1251,68726725271643),(1252,698235057715145910666859528210),(1254,563017029469773901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743594,get4 s2743594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112c23a808d12c9 0xdd44e384170822 0x6243f2415383be 0x126c406814b0316) (w 0x25cc20586c082ab 0x27c000801d0046 0x70408585568003 0x106c259844708ea)) (q (w 0x12cc3f7410b8816 0x634014804c82db 0x1c09987e1029e 0x8ac04f82610ab2) (w 0x534285851310da 0xaec2c488090512 0xe2c33e870f130e 0xf419183bd0772))) (q (q (w 0x1cc2cd81df0292 0x636044820a8267 0x4c408341d183be 0x156c27e886d05e2) (w 0x27c4b285110a2e 0x1fbc06b410783be 0x41c04681d10936 0x534144822b02a6)) (q (w 0xc8c373833f1012 0x1cc2cd8149007a 0x77c4ae41318266 0x19aa0a9c36d029b) (w 0x58c32a41d18572 0x140437681d10e86 0x21c0a982f105ee 0x166c01e83b70292)))) (q (q (q (w 0x54e03981310266 0x154a09cc76b0271 0x4e411184b51372 0x53c20a84170342) (w 0xdc018844b12a2 0x2574178835d0dfe 0x524191828902a6 0x4cc039859b03be)) (q (w 0x4e601e813106da 0x102c08584130831 0x58e1b6818c82a7 0x628985470001) (w 0x31400e81c30a3d 0x760ef844b12ca 0x104c082882304d9 0x88c0a78787035a))) (q (q (w 0x41c01b803102b2 0x74011811b12ca 0xbc417b835d0dda 0x58c00085331182) (w 0x52419181390686 0x4cc039859b03be 0x7601e813106da 0x1c2c4810b1319)) (q (w 0x5b44da84ba818b 0x554062835d0126 0x1f3416440c58936 0x11d426a81c10126) (w 0x31408d84150426 0xf142c4849b0646 0xf41b680730b36 0x2632062c00703be))))) (q (q (q (q (w 0x224046835d02a6 0xc8c00380c50686 0x1cc2cd83c50b12 0x77c00e813106da) (w 0x88c2a840c5807a 0x105420b84750976 0xd0c14484f90896 0x126c2c680c50002)) (q (w 0x4c41b6801d078a 0x77c0a4803d0646 0x1f5200ec0730b36 0x207c4008207022e) (w 0x52400e864f0cca 0x257200ec4b100e6 0x4dc1f740c59266 0x1c060896306ba))) (q (q (w 0x742cd81df0646 0x42e01e836d00e6 0xf419180c501b1 0x1cc00e859b03be) (w 0x3660d1856e818b 0x13e4208844703d6 0x13e406c413383be 0x112c09940d983be)) (q (w 0x8ac06c4133882e 0x106c23484bb0446 0x91c0c740d98896 0x21b417c82f7025e) (w 0x13e427f88c10aa6 0x30c2e1820a8273 0x46c20a81eb0272 0xc8c144813301b2)))) (q (q (q (w 0x1cc00e859b03be 0x42c01e836d0716 0x27242a740d98262 0x9b408285310a4e) (w 0x314178835d03e2 0xb040ad81a1035a 0x112c238840b12ca 0xe2c0ef8149083a)) (q (w 0xd0c085803d06da 0x12cc00e832301b2 0x4c425b8073088e 0x104c0de8106818b) (w 0x52422380c50046 0x42c01e836d0b36 0xc8c06c83430262 0x41a00ec073003a))) (q (q (w 0x1e1c40a82230456 0x42c06c8343003a 0xf4191813106da 0x76039859b0292) (w 0xe2c356831b0ff9 0x7442f8803067a 0x1cc01e83b70646 0x30435c8554803b)) (q (w 0x6142ab40c5800e 0x6f40fc811b01aa 0x4d4225899f06ba 0x31427c80c3128e) (w 0xee44c385890b02 0x25cc35c40c5877a 0x102c446899f08ca 0x35603981df0646)))))) (q (q (q (q (q (w 0x2634205871108e9 0x1d8c1ae808d00ee 0x1de0ef858911ae 0x144c03b8007013d) (w 0xcfc1448287130e 0x77c0a483230682 0xefc1de801d00e6 0x93a03bc03d0772)) (q (w 0x256c03b8381098a 0xefc00e83b70292 0xa1c0624077807a 0xf4191833f0512) (w 0x36603b807303be 0xf419182890189 0xe2403b807303be 0x205c40a410581b2))) (q (q (w 0x4141a180c50582 0x3641c485890b8e 0xc8c1de83b900ee 0x7403981df007a) (w 0x740a4895a80ef 0x3662748402818b 0x4160e282070c55 0x5c2ec41078cd6)) (q (w 0x1f4c3a9810b801e 0x43c0fe41318e5e 0x71410381e103c6 0x3641cb83a70262) (w 0x123c280810709d2 0x1dc01e83b70292 0x31419183410132 0x1dc00e81491056)))) (q (q (q (w 0x41e38f865e818b 0xd0404c860f0945 0x41c0a4801d0646 0xc8c1a080990946) (w 0x4c60a4801d00ee 0x1642ef80870001 0x163409880cd00aa 0xa1c06283c3078a)) (q (w 0xc8c1a0833f0132 0x1cc0ef8149007a 0x194c05884a28003 0x41a043c01d0292) (w 0x41c08077021a 0x7ec21f4001810e 0x21c00080c58c92 0x532000c0770292))) (q (q (w 0xc8c19f828700ee 0x21e01e82f100e6 0x1d4c00780170b9d 0xdac47383110616) (w 0x7435886cf010e 0x25ac1ae408780ee 0xcfc1448087020f 0x77c0a483230682)) (q (w 0x742a4800100e6 0x258c4b2408780ee 0x1aac0ef8137133e 0xd0400080770292) (w 0x1cc191833f0512 0x5c00985da8263 0x13bc0434133801e 0x43435541318262))))) (q (q (q (q (w 0xe041b680d500ee 0xf400080870262 0xa1c4c985c2810f 0xf0c03981df0512) (w 0x924268803d078a 0x20fa06ac001010e 0x1a8c30e896b0046 0x134406a833f0686)) (q (w 0xf0c1e2824900f6 0xc8c03b8001010e 0x1cc0ef8149007a 0x1a1c0f64001803a) (w 0x1cc01e83b70d7e 0x1b1c0a4864f086a 0x1992039c01d0002 0xd0404c810511f6))) (q (q (w 0x1de24784350872 0x1ab403b83810219 0x193c3638073077e 0xf40a4801d0002) (w 0x6dc4a340018646 0x145201ec935003b 0x16ea039c0170026 0x1d4c03bc00f002e)) (q (w 0x35612f88d2810f 0x97c0b341058d7a 0x11dc230892e8263 0x101425384c70992) (w 0xf6191803c826b 0x9bc27c80c3104d 0x155a09cc24709a2 0x4e609c88091192)))) (q (q (q (w 0x940a4c63b0c4e 0xfd44c3858903fe 0xee41de8001059e 0xc8c19f880f0dce) (w 0x54e49e85e4829b 0x12940aac4470981 0x108c2ab843b08ea 0x91c1218265027e)) (q (w 0x1c0df84d112c6 0x16242898547013e 0x941dc83bd130e 0xff4081815282b3) (w 0x1b9c04c8001029a 0x14ec20b8126829b 0x11b44c381d7128a 0x8a426084bd05ae))) (q (q (w 0xd72093c63b0c4a 0x19a20a9c96b02b2 0x1b720acc63f1226 0x58e4e684c104ca) (w 0x203c000814d024d 0x1b9c191833f004a 0x16240a98148829b 0x941dc83bd130e)) (q (w 0x9944b586dc8293 0xb5c4e683fd0982 0x1c5c31d8149059e 0x9440781cf040e) (w 0x5340938323067e 0xcfc012880f0002 0x58a093c6e70646 0x526191833f05ae))))))) (q (q (q (q (q (q (w 0x18f20a6c46d03ad 0x189a093c001024e 0xbc408341538002 0xcfc01281cf020f) (w 0x7e20b1c6e70646 0x144401d84fd048e 0x163a0b6c09f12ca 0x91c20884230ab2)) (q (w 0x234268896308ea 0x25bc4b5835d02da 0x5b64ae8375138e 0x49c404815302c6) (w 0xcfc01281cf0cae 0x431d86e70646 0x16ac2d7813882c7 0x944b583c90292))) (q (q (w 0xc8c19f82b30562 0x195c31d86270273 0x49c0008163039e 0x9408341498dce) (w 0x5b43738323067e 0x75c20b8976820f 0x6dc4898229128a 0xcfc1a0809b003a)) (q (w 0x54c08381638646 0x9432b81270002 0x20241918341067e 0x5644898138820f) (w 0x195c093810705ae 0xc8c0a4833f0682 0x49e000863a820f 0x7dc1238423027d)))) (q (q (q (w 0x155a09cc35703ea 0x49a0a4c221044e 0x7fc31e4107820e 0x12f2083c1070002) (w 0x56620b814d829a 0x18cc31289130452 0x4191833f020e 0x11d2083c0010c76)) (q (w 0xd7409c8243094a 0x25ac003808d09a2 0x21a09cc1df013e 0xe5c1d3872f0fa6) (w 0x21e31884e901b2 0x5b6089810f03c5 0x144c2a3803d0271 0xc8c4c385890576))) (q (q (w 0x18ca09cc3b9077a 0x12c40008139050e 0xd0419f80250cae 0x63608381530646) (w 0x41c1db8001010d 0x431e4087831a 0x242043c087031b 0x17444c418f876e)) (q (w 0x17fc2dd8235001e 0x676180819d09c6 0xbc00982cd0a51 0x7a406e80e1033a) (w 0x40427283010132 0x129c1db825d01fa 0x252a0cec3b9092a 0x113c38d84c9073e))))) (q (q (q (q (w 0x184c12a845d046a 0x21a0d1c25b09ce 0x431e8107031e 0x41e1218838810f) (w 0x416273810510ad 0xe0400088710c75 0x16ea0c7c0870716 0x1004066875300b2)) (q (w 0x3740e1c0e10383 0x42ff81d1800a 0x2c43188381076e 0x63e0c780870002) (w 0xedc1c589090c91 0x78e0c780870702 0x102c0df810709a1 0x192c144864d09f2))) (q (q (w 0x41e19183430c82 0x28c05785df005e 0xdb41c4858d0132 0x63c0f18641077a) (w 0x17dc32641eb810e 0x4e41a1875b020e 0xe242c683230036 0x432083bd06da)) (q (w 0x63c324808703c6 0x8c444864c83db 0x192c083833d0272 0xe2432083bd0b1a) (w 0xbc0f1800106da 0x1406e81ed0bbe 0x180c0f58381076e 0x41e0c78649010e)))) (q (q (q (w 0x4d627482350269 0x78c32980d9020d 0x63c0438381076e 0xe2c048865281b3) (w 0x36431f8087076e 0x78c4154107831e 0x3660c780d9020e 0x21c000838b0c61)) (q (w 0x134406d8094820f 0x76c1a1802709f2 0xc8c00e81b7007a 0x139c10b403d8a5a) (w 0x198a04ac6b1076e 0x36e33481610bee 0x36c000819d0c75 0xe242c6803d126a))) (q (q (w 0xdb40ef83bd10c6 0xedc04380d9020e 0x102c11088388273 0x13e40dd866303b2) (w 0xd0c0ef81610512 0x37c0b341618cd2 0x8d407980ef00c2 0xedc191816081df)) (q (w 0x163401e81070272 0x77c1de88630712 0x36c06c808706da 0x163401e8107076e) (w 0x77c1de88630712 0x36e043836d01b2 0x41c06d80910c75 0x25406dc001076e)))))) (q (q (q (q (q (w 0x24d41a14095820e 0x25741e482d50b66 0xf42d0413986da 0xdb409c86390b4e) (w 0x77c00ec323003a 0x21c08380db012a 0x2640e0403d81b2 0x70204ac381076e)) (q (w 0x13dc01785bb015e 0x37407080950686 0xe041db825d01fa 0x2574178835d03be) (w 0xfc41b680010646 0xe3c0a9803d03be 0x25606c8229010e 0x54c04a82c50c75))) (q (q (w 0x1e1a04ac03d0002 0x167439c40db8826 0x36404a81cf0452 0xf41f88087003a) (w 0x36404a81e90cae 0x9641298166803b 0x7600e818c807b 0x21e19182010681)) (q (w 0x11d204ac44f0999 0x1ef42818415041e 0x1ce41a18709004e 0x166418440d9836e) (w 0x40c49a82cf05d6 0x1b9c1fb833f010e 0xd6401c81df07f2 0x252083c6d30646)))) (q (q (q (w 0x21c4312409589ce 0xe04000838b0c76 0x49a09cc01d020e 0x49e00e81070716) (w 0x59c3f081cb10cd 0x1cc4228845f0c6a 0x139c04a863304aa 0xe0431384950bfe)) (q (w 0x1a0204ac001020e 0x24f427c85e50206 0x3641048099013a 0x404a81e90182) (w 0x1b4c01c81cf0716 0x41c09c832306b2 0x25609381df003a 0x742060c0dd0009))) (q (q (w 0x18c42ff80b107be 0x36604383810002 0x1922083c0dd0bbd 0x21c1c080d911c2) (w 0x1ef2043c01d012a 0x6ec01384bb082e 0x7640ee834308da 0x1e40ae40278646)) (q (w 0x25dc027817302d6 0x230406d82eb05ea 0x6dc0b181d709ee 0x13e42848531112e) (w 0x9c044809d09ea 0x18c2013c3230452 0x75a027c0950002 0x4d203cc2270246))))) (q (q (q (q (w 0x9a06cc3ab01aa 0x9e01c81df0002 0x18ec27483df01b1 0xd6401380010bfe) (w 0x13c00e86d30646 0x1da00ec095010e 0x4c085404f8026 0x7600e818c80ef)) (q (w 0x29405a891b0b75 0x25600080cf010f 0x4fc2a585850541 0x10940c5803b01b3) (w 0xc8c1ae84d303f2 0x400e8249078a 0x36e1c080c08077 0x42e00085ff0dce))) (q (q (w 0x42c01280db067d 0x36e00085ff0646 0x36c085c9050b75 0x18a443c85030036) (w 0x36e000801d076e 0x18ea060c3ab0181 0x18c41db80db090e 0x2c4000801d077e)) (q (w 0x924268803b0186 0x400e80950e2e 0x25638b80ce8077 0xbcc212818b01b1) (w 0x412484d90f26 0x1b4c19183590072 0x21c04a40d9803a 0x401d80d90e2e)))) (q (q (q (w 0x21e20584648077 0xee000803b0c49 0x25626a898904d5 0x742002c1c30009) (w 0xd0c19f80990702 0x419185ff0c62 0x36e00e83bf076e 0x48e01e84fb02cd)) (q (w 0x1872093c80d04d5 0x9d41e283c305aa 0x112209ac01d077e 0x12ec0ee841702ea) (w 0x171c01d833d0452 0xf1424d89cd0b12 0x36c13a801d0786 0x4e600e803b0efa))) (q (q (w 0x2641d580c10009 0x4e431d81350682 0xefc06d85ff0c62 0x740008323076e) (w 0xd0c3f88358800b 0xec19181df0da6 0x1f3426c40c1800a 0x89c27b40db8426)) (q (w 0xb5413a858901b6 0x13da06dc0390532 0xbcc1fd84d904ca 0x211406d898d05d6) (w 0xe41c182d504ea 0x9c086863a81b7 0x1b4c19183590076 0x41c083f1000a)))))))) (q (q (q (q (q (q (q (w 0x4d644b8340804f 0xd6401c803b004e 0x9e00286d30646 0xd6400e80db0181) (w 0x9c31880050da6 0x4d4000803b0646 0xc8c1ac80390076 0x36200ec0050da6)) (q (w 0x18da002c01d000a 0x1a22000c0050002 0x1382002c167095e 0x8c4002401d87ca) (w 0x9e1258202800b 0x1b2201dc22b02a9 0x92c09340c18fce 0x36e081830881b3))) (q (q (w 0x9fa093c38b0ef9 0xe1c29041358f96 0x23fc2244139871e 0x54e12b84fa827f) (w 0x55614e829912f5 0x3c2094c2430251 0x47436c415d81ba 0x132422185e2823b)) (q (w 0x102c08f841a82c3 0x137417e867a82c7 0x18142f0416b894e 0x12ac3cb417383ba) (w 0x113c0b3418d81be 0x67612b8166831f 0xdfa0e0c1af0f85 0x38e23d847901c6)))) (q (q (q (w 0x8d411e845f0e61 0x136081804c8387 0xfea098c2570261 0xf9402741d1860a) (w 0x78e08e81d683b7 0x19ca0f5c11903ad 0x9e433741ed850a 0x7c61f586cc83df)) (q (w 0x1c9a0fdc16f0675 0x139c0e141fd892e 0x5b60b686ae8387 0x24c20aac27702a9) (w 0x21043c042018276 0x83612b86008417 0x131c26484ab031d 0x1f7c091420f846a))) (q (q (w 0x1fe437b4123807a 0x85e07080fc8423 0x1452127c4510d0d 0xf6c1e88643002e) (w 0x95e18583dc84a3 0x123c35e87f302cd 0x5ce08f817284b7 0x182a130c3330f4d)) (q (w 0x9d644281dd024a 0x16244a4836f06b1 0xcc0a042778b0a 0xe6c1d6804e8283) (w 0x9ee0d0886e84f3 0x20a14cc06f0201 0xa76037810105f6 0x1ca0c8c19102cd))))) (q (q (q (q (w 0x7ec20d42a187ca 0x92c132827483f7 0xace0dc81d884eb 0x9c4136824510d9) (w 0xb160e1871a8583 0x13c4164c5110141 0xcac4cb42f183be 0x235c195835a85eb)) (q (w 0x1ac03f42f985e2 0xbf606187fa80ff 0x1c1a180c21f0bd5 0x1022182c4ed0746) (w 0x110c08f830b8f7e 0xffa188c4c30d52 0x12340b985eb0132 0x17ac39081dc8647))) (q (q (w 0x1564435432b823e 0xd5e0db84088677 0xd760ee81bb1031 0x1f5a1b5c1b7119d) (w 0x4021bac32108de 0x1b414e80f90e8a 0xb2c198848a853b 0x119a08ac113022a)) (q (w 0xe4617d844f02f2 0xe6e253825f0e05 0x123419184850621 0xd4414285e28623) (w 0x131c26484850886 0x264188821f0647 0x1d32188c48d02e6 0x117424a87310722)))) (q (q (q (w 0xe461f680d486a3 0x131c1a6821f11f9 0xb2c14043a3891a 0x8e611c825a875b) (w 0x672068c13701a1 0x10220cec8ef0722 0x129c24686350c42 0x13fa12dc1b70d6a)) (q (w 0x6ec012886d0896 0x17ac0ee84730372 0xf0e08f881f0812 0x342082c3e50209) (w 0xc8a1e4c11f103e 0x102404c821f0762 0x6dc246863d109a 0x33419988b88647))) (q (q (w 0xe040b043dd869a 0x416883f91032 0x87c221830a82c3 0x47c24684c70dca) (w 0x2064180430b894e 0xd6c225808902c2 0xe040b9809906ea 0x123400082d107f2)) (q (w 0x23541ee4161823e 0x23bc198804e8603 0x129c246839b0746 0xf241d885ff113a) (w 0x96e0db832304b6 0x97440e88ef03b5 0xc8e31e8627113a 0x5cc31180990601)))))) (q (q (q (q (q (w 0xc8c1d8848d0616 0xe44106417384b6 0x412106c4a711de 0x2274106804f04f2) (w 0x4162ff863d0c4a 0x172c343888d08b5 0x1cc228801c841b 0xe6c32688ef0d0e)) (q (w 0x123432a8603113a 0x96e05c8300803b 0xec408288810039 0xd44150881c803b) (w 0x131c44086030c7e 0xec444e84a7091a 0x4144408654820b 0x222a00ec173003a))) (q (q (w 0x1d7c212818b05e6 0x1b5c26c879103e6 0xefc39982490186 0x123405983008187) (w 0xf0a082c3b10bfe 0xadc17c417384d2 0x260c13a87908543 0x1dc40a880330542)) (q (w 0x41408f816102e6 0xefc42088db0002 0x1c4c18041618186 0xec424688810c06) (w 0x76000801d02c2 0x123405983b10601 0x740b9c61502c3 0xc4412d8648803b)))) (q (q (q (w 0x1aa41d88613091a 0x78a00ec01d0c62 0x6dc17e82f5049a 0xbf4421811c83c7) (w 0x6dc17a81e303ae 0x6bc0b3411d9082 0x9360a0814a83c7 0x1b84012844b1165)) (q (w 0x10240ee84730376 0x47608e85eb023e 0x20ba12dc05b055d 0xfec1688213119a) (w 0x9c40d381ad04da 0x25041c94275877e 0x10241ae85ea85eb 0xcc15042f9823e))) (q (q (w 0x47c0bb877102a2 0xfdc081859482ef 0x425882f507f2 0x123418042a183be) (w 0xbd605983b10c46 0x15340a042fd89ce 0x46c4a885d30296 0x50637e820b08b2)) (q (w 0x52c04981211095 0x504205842508ea 0xe41338265023a 0x92c37e835b06b2) (w 0x98c3ff8276823b 0xfe412582750292 0x180c180414187f6 0x1c7c303830084eb))))) (q (q (q (q (w 0x50413ac71304ea 0x1bf408e83f90702 0x211425086830332 0xd641ad803905fa) (w 0x123400082a10652 0x77c08283f1003a 0x50642086ca823b 0x46c234840b0415)) (q (w 0x20fc16a84190333 0x66420f427785b2 0xfdc16982cf0832 0x41408e82fd04ee) (w 0xfc400e84e70282 0x30c0bb8274823b 0x168c2d285c510da 0x12c41fb83810726))) (q (q (w 0x504082848d0002 0xbd442282b50562 0x4741f8801d09ce 0xbbc379875e8187) (w 0x47417a80c305d6 0x30e1f8801d09ce 0x7406183bf05f9 0x36c1fb401d87e2)) (q (w 0x740b940c387f2 0x36e059834a803b 0x5b2082c1af0539 0x244332411d840e) (w 0x5ce198878a8283 0xc1400e861302c1 0x5de4d58562803b 0x2da0ccc08905e1)))) (q (q (q (w 0xfac0a040b780b2 0x81c327879d0d8e 0x50633284390866 0xd840fe8297085d) (w 0x5041f58437086a 0x1a8433286cb0d7e 0x6560ca80428283 0xd8a0fec1030f69)) (q (w 0x4040ca89210912 0x210426a83b70482 0x199424b84350872 0x10dc21a8428832b) (w 0x1a840ca814084eb 0x65609789c28283 0x22b4176846f06b1 0x4ee09d87e084ef))) (q (q (w 0xa7632280010c8d 0x74150c0010b81 0x3400886110563 0x125c1b242b5802a) (w 0x21d4000892a85ab 0xbc6249892e85df 0x5ca17ac47f0d09 0x6c40424173873a)) (q (w 0xf5c21842fd863a 0x16c2f3430b8926 0x7ae11681ea8623 0xc8e19b81cd012d) (w 0xed2194c3b70405 0x124c374848b066a 0x1cfc25e85d50932 0x8ec2e783810506))))))) (q (q (q (q (q (q (w 0xa0e16f83f1043e 0x17043c4823b0b9d 0x175c10f82830dde 0x432d4283850a) (w 0x1c4c0f042df8cba 0x1a320f0c1cf043e 0xa7219ac001003a 0x153a1a8c647003a)) (q (w 0x7bc2bf80fb81f6 0x5bc0a541ef853e 0x153a08dc11b106e 0x20cc2e581f7037a) (w 0x7be00081ef08b6 0x7cc01a80931365 0x80403a899503f2 0x8a43ac4035826e))) (q (q (w 0xd6610387368127 0x180c389849103c9 0x43c089821f0452 0x4400a800d0b82) (w 0xd7637485d486b7 0xbc21bac6f1078d 0x8142ec42f187ae 0x44c00a82410492)) (q (w 0xe460888011001a 0x175c1c8870b0ba9 0xe460088015001a 0xe4e1a583810981) (w 0x16f41cdc11f0bfd 0x26405c85df03ba 0xe8e008800d002a 0xc340aa83850c25)))) (q (q (q (w 0x4dc08a842b12c6 0x1be42ec8481090a 0x47c3018491117a 0x102c20e85bb0242) (w 0xd2c2de8285051e 0x12ec25e82d90702 0x186c008800d002a 0x6b40238994822b)) (q (w 0x176439e8019019a 0x44c49182070b76 0x540088619021e 0x10242ff4121801a) (w 0x11b409085df0b7a 0x17041ad83a3022a 0xac430f86190002 0x456008800d002a))) (q (q (w 0x1da42ec88bd0c05 0x16f414285bb00f6 0x1cfc1d183810696 0x187c00085c106b6) (w 0x3400a80110562 0x45630c81150c46 0x48614284170725 0x162c005829b0abd)) (q (w 0x1824209836f011e 0xd72005c40b0c36 0x1e1c222800b0e7e 0x6dc3ac81250242) (w 0x342eb835b0b82 0x26c2005c011002a 0x10243b687e3004a 0x16ec13582970ed2))))) (q (q (q (q (w 0x125c102824106ca 0x444089800b0bb2 0x1704197861b0c12 0x5400685d706b6) (w 0xe6c0ee400b8022 0x48404c800a8243 0x1eac30f400b86b6 0x175c2e086190016)) (q (w 0x18540088015001a 0xa0c1d286128017 0x124437786db03ca 0xcbc00586030b22) (w 0x175c08781130b82 0x2e008800d002a 0x940fb883309ad 0x1e241a0846d08d2))) (q (q (w 0x5561c58237097a 0xa0e25e83811211 0x7cc21582970721 0xf5c141846d08d2) (w 0x342eb81370926 0x1482141c011002a 0xe3c0d081a7037a 0x1d043f282f706da)) (q (w 0x9243db873f11ee 0x55430982830c46 0x16ec09b823b0c3e 0x43c08981e5043e) (w 0x2c30c861b0c12 0x342ec8603022a 0x180a005c0150022 0xa5c1b2410f8162)))) (q (q (q (w 0x16f42dd81370fc6 0x43c005847708f6 0x3400a85d70bb2 0xd6430c81150022) (w 0x3408a85d70c06 0x1852005c011002a 0x6439e80990242 0x904114826b035a)) (q (w 0x44c0888497040a 0x54008800d0b76 0x4861518806821f 0x136434180790f99) (w 0xf643098791108a 0xedc12086090c46 0x39c03188b482ab 0xa141d984cb05ce))) (q (q (w 0x11ec3b48313089a 0x9740aa8363090a 0x187c2de85bb059a 0x8140908619021e) (w 0x175c0898111092e 0x39e0088015001a 0x48407387790595 0x5400685d7092e)) (q (w 0xf2430a40e78022 0x4400680e70bb2 0x342dd8619002a 0x242a008c0150022) (w 0x27407440e78752 0x2a074c1b70136 0xd02005c1150022 0xe843e84011864e)))))) (q (q (q (q (q (w 0x44611b8340821f 0x44e21488a5084d 0x3aa08ac3851129 0x4a4137415580c2) (w 0x29405a85d68507 0xb2e05c88c28537 0xc3602b80510bad 0xd6620580751145)) (q (w 0x1022029c05300fd 0x102c41d407f8e8e 0xebc1ce800e86b7 0xccc24880ac86bb) (w 0xdbe2e6845a815b 0xff41fc82ed0611 0xe461e789108613 0x10021c9c39d0699))) (q (q (w 0x1b541fe439b874a 0x1542ef43a38716 0xf1e08183108787 0xf2636882a3001d) (w 0xce41c087130699 0x18c18c889e879f 0xfbe0de819487bb 0x179a1fac3e300e5)) (q (w 0x1924181831d0ec2 0xfd2181c31b0702 0xbec23b8349051e 0xcbc181836106ca) (w 0xd2641988aa85f7 0xfd61f183e900e5 0xd821ffc0591171 0x194173440187ea)))) (q (q (q (w 0x26ac13840658522 0xe0c42288830356 0xfac1fc83fb0caa 0x10ac0c588b5076e) (w 0x192408186ed1076 0xa5c32786410f76 0x192c326840b0546 0x240432282cd0bce)) (q (w 0xecc03285df01ba 0x1c941e48313089a 0x6ae1a882a50c06 0x812148c4931035) (w 0x6c40b382530396 0x81624b8603035e 0x94e1a884971221 0x94c1e4805f0109))) (q (q (w 0x81415689810bbe 0x180c31288250c7e 0x4b40d5831d054a 0xa4432a840b0856) (w 0xa5c32586ed08a2 0x18fa096c3510c9a 0x51c2158137040a 0x102c1528297035e)) (q (w 0x6ac32583510c9a 0xfd409642058c4a 0x6ac18e891706a2 0x63a096c205055a) (w 0xe7c10784c901c6 0x180c11a871b00e6 0x2084148819b00e7 0xfac32a84e706a2))))) (q (q (q (q (w 0x221a071c3510caa 0x8d20c7c7c106b6 0x179c0c783c70382 0x193c320821f03fa) (w 0xc4c166864b0c06 0x18941a889010c8a 0x66e38d80c5076e 0x6bc0d5c3c70109)) (q (w 0x7f42f3818f00c6 0x1904039871b043e 0xc4c166864b0c9e 0x3141a889010c8a) (w 0x2164071819b0c4a 0x1ce3268351025a 0x179c0c780630355 0x63e166864f0c82))) (q (q (w 0x7f4014824b02ed 0x118c326840b031e 0xc4c325864f108a 0x3141a889010c8a) (w 0x9320c7c4b10c4a 0x5dc0b889510816 0x91412582490426 0x5c62a581ad0052)) (q (w 0x18c029810701e1 0x193c10f81710bce 0x177c11a815c820f 0x179c0318053113e) (w 0xecc032810703fa 0x1134189864b0c06 0x63c1dd84b1018a 0x193c320862500e6)))) (q (q (q (w 0x19607180c5059a 0x1ce096840106a1 0xaf4039406580ca 0xf9c148406580ca) (w 0xc0c201407388ba 0xdf41e440c5880e 0x180c1b287b3012e 0x11f423b834b051e)) (q (w 0xfd2071c32f069a 0xbec1b082af051e 0x23e2083c2a500aa 0xa5c1b2840108ee) (w 0x4dc325840b0856 0x18942ef864d014e 0x18fc197810700b2 0xde41d783c8825b))) (q (q (w 0x38c09688b70f92 0x41c02c85df014e 0x19432940e38c06 0x4b638980cc820f) (w 0xa2071c0e30672 0xbac13b415d8492 0x8640bc819082e3 0x63e18a805282ef)) (q (w 0xb9a010c0210515 0x13a02fc29500be 0x33a0c8c3950742 0x8a409640a7814e) (w 0x1ea402c85de8337 0x14820cdc2290336 0x9b4260818505a6 0x6ae464880904e2))))))))) (q (q (q (q (q (q (q (q (w 0x1d2a0d7c46d0e81 0x1cfc25d809505b2 0x126c25e836d0936 0x2563f2820305ee) (w 0x8ac135816f0975 0x81621a833a82df 0x6aa074c1df01d1 0x2c12a41ab9006)) (q (w 0xa0416a85d8841f 0x1da4355421984fe 0xdb425e424b8d52 0x4347424d893a) (w 0x63a12ac69d04a7 0x74348418f80c6 0x18b213bc69f0002 0x247214ac63b003a))) (q (q (w 0x12241b084f3032e 0x65e1f5897f090a 0x21210bc3e5042d 0x39c1e442a385ca) (w 0x3841cc837e81cf 0xaf603082fc855b 0xb5605a80a50b9d 0x137a172c0590ac9)) (q (w 0x1412173c4ad07ca 0x334172833301ba 0x29409a40b98172 0x254a052c1c5016a) (w 0x71439a4135899e 0xbae41286c285cb 0xbee3c981370d85 0x9241528361076e)))) (q (q (q (w 0x4352891b0ace 0x1b3c05c86970c76 0xd8414b82ea85fb 0x435282fb076e) (w 0x92405c86970c76 0xbf416a84410d9e 0x4d609a86688173 0x11c0d689950d85)) (q (w 0x2c439e80cd0bf2 0x2e605c863b026a 0xaec499852302f9 0x4d62398325064e) (w 0x7f20bec1a71141 0x4b402a83110336 0x194329863f0c8a 0xb5618d88e68337))) (q (q (w 0xb54324819b0c49 0x15405385de8337 0x824322812d016e 0x192a053c19b03d2) (w 0x2de15782970fc6 0x66e22389ab0289 0x34a013c3bf004d 0x94406242eb8622)) (q (w 0x78a087c4eb021e 0x11e426d41b18362 0xa9402d899a83c7 0x26fa17dc36104a3) (w 0xbf62e482bb0892 0xd82181c0610f45 0x65c32a431187aa 0x19dc0468474862b))))) (q (q (q (q (w 0x25bc40483410816 0x6c3258625016e 0xaa4153849b0716 0x1bec1ff86530bbe) (w 0x1904327860300ca 0x26041b083150c9a 0xce414e897f0642 0x180c073408d8c92)) (q (w 0x125c04687230722 0x1f1a046c339053a 0x180c46c85df04a2 0xfe41c58106816f) (w 0x14c05b40e78206 0x39c2f3831900c6 0xedc1ec83f50c92 0xce414e8497011a))) (q (q (w 0x80c1db839a811b 0x2de07183510ca6 0x1ea409688df0785 0xff2046c08d0c8a) (w 0x29c32a40e78356 0xfdc16984b8814f 0x234471412d871a 0x19141c583410132)) (q (w 0x11bc449842a8357 0x4dc0d582518642 0x18fc1f584930c9a 0xa7432a808d0c4a) (w 0xa7612384fc8357 0x8240d5815d05d5 0x41c04686250c7e 0xce405341078c92)))) (q (q (q (w 0x1ee432340a7820e 0x192431f80a701c6 0x1943298107011a 0x312053c10f00cb) (w 0x1914000864707ae 0x29e03284eb014e 0xd8414b88250c99 0x194046863f07b2)) (q (w 0x195432280010c8e 0x2da062c625014e 0x18fc12480650636 0x29c32a80c5011a) (w 0xe5c1d3887480cb 0xf441ed8874811b 0x4dc0d784d4814f 0x120408e40b78492))) (q (q (w 0x7412940c588f6 0x41e0df83ee81c7 0x43e0e282071245 0x47635280010d2d) (w 0x229a0d5c3d30559 0x130420b81af85ae 0x27419f8945029a 0xe2c3d887a108d6)) (q (w 0xf844884253836e 0xe8438242a78926 0x3f417f80f88553 0x1a9c0008698855b) (w 0x1a7c000869085a7 0xbfe300806485d7 0x1a6a18ac17503b9 0x38c34e4335866a)))))) (q (q (q (q (q (w 0x222416b802081c7 0xe340d94021906e 0x1de17480768367 0xb0613d81490581) (w 0x156219dc46d0f39 0xcec0ec434d8456 0xcac1c0807e8677 0xe7c1d9892a8657)) (q (w 0xd6e05e816c86a3 0x23521b6c1b70ee9 0xdc074435d86ba 0x3a60db81f503e6) (w 0x195c0fa810703f1 0xcc41c9410783d2 0xe0e3ae879c86ff 0x3fe036825f01fd))) (q (q (w 0x3fc002823102a9 0x120aac0a901ba 0xe4607f80eb00c2 0xdd21c9c00f0759) (w 0x4c1c9437585ee 0xe561f1894a8727 0x19214ec2430539 0x2cc39d41f183e2)) (q (w 0x16ec06e82ac8737 0x1cec46f8055009e 0x76a156c0b3019a 0xfb40c141db87da) (w 0xa661f682988307 0x15407080970b75 0x334027847b08fa 0x36c059828f0602)))) (q (q (q (w 0x64404bc5ff11aa 0x2f605e806481b7 0x13720c8c865009d 0x3021d0c45f121a) (w 0x2c403240c187d6 0xeb6090804e8163 0x1921e1c3e9009d 0x1ac2dd41c98392)) (q (w 0x5e40bf879f00be 0x3bc06e80df047e 0x18c2ff80ed01e6 0x3c40bb80f880bf) (w 0x1ac04081b101be 0x17c05d80ab0b76 0x17e03185ff113e 0x192040c25d05cd))) (q (q (w 0x79403240ab83ce 0x37e37580648177 0x192054c0a900c9 0x123c03240b5816a) (w 0x3c6248806481db 0x19207cc20700c9 0x71c0324177838a 0x5fe119806482f3)) (q (w 0x1920e2c1cf0411 0x1be403241c78476 0x5b60b6806483cb 0x1920f3c23100c9) (w 0x1b6c03241ff83fe 0x8263ee8064840f 0x1920bdc17b00c9 0x1d3c03242318d7a))))) (q (q (q (q (w 0x8ee2fe80648467 0x19211fc87300c9 0x18ac03243c78b22 0x2fe05f806487a3) (w 0x1921e9c75100c9 0x64c03243d58952 0xf6e38f80648327 0x192002c00500c9)) (q (w 0x78403242398472 0xf9e0e788e283c3 0x192165c2cb00c9 0xb9403240ad815a) (w 0x2e605c806485cb 0x192052c0a500c9 0xa6c032410f821e 0xd6e1ad80648537))) (q (q (w 0x192062c0c500c9 0xe44032415582aa 0x17e0e7805e80cb 0x73e144872d111d) (w 0x23e196808f0591 0x126c26a83750405 0x79c3e280048513 0xcb6111834c8593)) (q (w 0x19603280ff03cd 0x862055c0f90155 0xc6c3ec40ff8016 0xd36005827c8637) (w 0xdd60f984710fed 0x124c25683e109b5 0x7dc1a487008723 0xdd20fbc473064e)))) (q (q (q (w 0x4642bd4349826e 0x2bc05182be86eb 0xd1416b813487df 0x4f42f741358682) (w 0xfd6114832a8683 0x31a0e4c1c904c1 0x1d040fc8039037e 0x81428e81370692)) (q (w 0xe4a01cc2490aa6 0x1d7a130c3330662 0x8a419d4331884a 0xa5600082948667) (w 0x95a1c9c4eb11c9 0x33a06dc0db074a 0x6421fbc717017a 0xf4c1648061075e))) (q (q (w 0x6462ff800502e6 0x40c1fc83810601 0x18c405e80f10bfe 0xf74027440181b6) (w 0x5cc0c8825f0532 0x17fc1d7830087bb 0xf742f2430181e2 0x1ee431e80bd0802)) (q (w 0x36c31883f7052a 0xc0605e830087bb 0x1761e9805d10c9 0x97c1808071009d) (w 0xcb2038c3b702e6 0x4a4136826f034a 0x40c07b85890576 0x140c881690bca))))))) (q (q (q (q (q (q (w 0xf741de83b900e2 0x2f41fb87b90c7a 0xa5431485ff0c6e 0xab2038c0db0c62) (w 0x18c4081826d0482 0x1c4114817301b6 0xc6402f40f7852a 0x6c43cf405f875e)) (q (w 0xc3c14c81530262 0x17c02781db00de 0x1c42ff80f70bca 0x1a54319405f82e6) (w 0xe1409686371106 0x1c424d82290e7e 0xa5406d8631004e 0xba404b40278c52))) (q (q (w 0x8a439f8381004e 0xd5402f863d0f4a 0x1c406d8631052a 0x9c374862e804f) (w 0xf8c1e1405f8c7a 0x23c209863280e3 0x6a425e81d90046 0xce4112876b0372)) (q (w 0x25e02f80270936 0x75c092808f0825 0x11c40e9841c811f 0xd2c1428339011e) (w 0x9c05983810c66 0x226c3e68634811f 0x1ce4313897f076e 0x18a40a28447011e)))) (q (q (q (w 0x18cc1c2838d012e 0x36c318805f065e 0x1dec11480270c5e 0xd6a02fc05f0936) (w 0x23e078849701f2 0xedc02082330059 0x1cfc10f80bb0dfa 0x120c249863d0936)) (q (w 0x13c047862706be 0x23e41e7820906fe 0x9c317832f017a 0x9e2016c05f01e2) (w 0x18bc016863b0242 0x1bec32c4041804e 0x1bd4020871500e2 0x18bc197802d0c76))) (q (q (w 0xfac17d4027804e 0x10617682fc805b 0xde3b380370dc5 0x237c05882330215) (w 0xe641b3804e80bf 0xaac3dd40718752 0x1c446280cd0e46 0x2640f64071920e)) (q (w 0x132c06682af043e 0xbd423d833707fe 0xf9c48d83ee811f 0x23c38e4097838a) (w 0xfc2dd408f854a 0x25c24b808f118a 0x1c940278313089a 0x48409388df0c76))))) (q (q (q (q (w 0x1c431885ff00be 0x1e22047c0270c5a 0xe2c114891302b2 0x1c6c1d08234812f) (w 0x13c06dc313089a 0x139c2538073054e 0x124c02f80970c76 0x18b42ff808f0c7a)) (q (w 0x1c43188633004e 0x23e22d8112809f 0x13c1cf83b30759 0x189c0cb863c81ef) (w 0x17c11482530e7e 0x13c1c080f70c76 0x9c31680710c62 0x17e04e81ce809f))) (q (q (w 0x18bc01380010c59 0xe9c38c4027809e 0x2f406281e4809f 0x5dc07c83d080e3) (w 0x124c06040c5817a 0x50c12c89208183 0x17b400085ee81ef 0x44e27687d28217)) (q (w 0x236089808d0219 0x43617082dd055d 0x7041e988bf0009 0x44e08f8382800b) (w 0x812092c3e90729 0x56647d814385ee 0x21d20b9c46d0f22 0x6620c8c37905c6)))) (q (q (q (w 0xde37180370046 0xa6a0ccc0f91235 0x2a41e380ff0002 0x66406781e9016a) (w 0x5ac0c840a981f2 0x2154273823b0dee 0xad40768495041e 0x13b402740b5847e)) (q (w 0x6462538210809f 0x66632e801d05bd 0x5920d2c3b106a1 0x1d641b282f5043e) (w 0x86409981630886 0xa0413f82b10bae 0x47c15f82c70586 0x1c8a0b1c0270b7a))) (q (q (w 0xc7412d416584fe 0x21c0ae81ee8353 0x1fdc44681f7006a 0x177408d89730d0e) (w 0x58c10485c102ca 0x4dc1aa82730b62 0x9f40d48019004e 0x9fc09985bd0816)) (q (w 0xd615f82c70586 0x13b42ea815d0bb9 0x64013803509ce 0xd613f827d0352) (w 0x175a043c7ab0b9d 0x21e2e78087003a 0x21c17780350431 0x2c16182bf058e)))))) (q (q (q (q (q (w 0xf5c05340358b9e 0x20624a8080810f 0x292053c3d90249 0x10cc09f40a581f2) (w 0x4ce11481e0824b 0x55209dc4550275 0x126c06c4015802a 0x36006805c81b3)) (q (w 0xe202ec1df0e01 0xdd40a24039837a 0x21fc2eb413f845a 0x51613f82810002) (w 0x81c0aac3f5004d 0xd340a285c10b7a 0xd20a2c281006a 0xd411485bd0656))) (q (q (w 0x3e41654035804e 0xa041a7416382ee 0xd407880bd0016 0x2c0b24035869a) (w 0x59601a82a10bae 0x3fc0d4815d0031 0x5942ee81450baa 0xd41a682a10bae)) (q (w 0x66013800b04fe 0x75c17c84730895 0x6f40c58172806b 0x39a0a2c1f503f2) (w 0x39e1fe82ed049a 0x35e08a80d70799 0x512073c0e707f1 0x126c12488fb0d2a)))) (q (q (q (w 0x51607880ba822b 0xb120b2c38b1225 0x28c00c417389ce 0x62e06980cf0cf2) (w 0x2b605f80ad0bb9 0xdf424583470645 0x103c0e683c906f6 0xa3c1b185dd118e)) (q (w 0x21f424b86130526 0x1140a341a9865e 0x11c43a4880a808b 0x4dc0ea87f708a2) (w 0x119c1278026839f 0x21f40d480ac83a7 0x3c406240ad865e 0x1ec32f86a907ea))) (q (q (w 0xcd435880010d1a 0x252062c02706aa 0x31435541a98492 0x756000868c818b) (w 0x4bc0f981b5028a 0x4bc0a541d7804e 0x75c08b80270342 0x58c0ea41d7848e)) (q (w 0x58c0eb865e82c7 0x60430980b103ce 0x6243b886a882c7 0x8a401381a104d6) (w 0xd5419a86b102c6 0x60611282b282c7 0xd5419a83f50d61 0x401386a90d1a))))) (q (q (q (q (w 0x75e062850083ab 0x22344b1815b06dd 0x267c0eb81370d0e 0x9c0b180c50cea) (w 0x56e35586a903aa 0x6b40eac90f029d 0x1dfa0ecc73d0be2 0x76e0d3886d0252)) (q (w 0x9c355813703b1 0x4920ebc1d70162 0x1e840c0811f05b2 0x8a40ee88290666) (w 0x58c013815b03ae 0x56e1aa83350d62 0x130c11882db0741 0x3b4253844d0322))) (q (q (w 0xcd430981f082c7 0x68c32f41d78d62 0x1fac12086ab1322 0x68e19a83e10722) (w 0x87c32f83570d51 0x68c4a5871b02e6 0xcd4039861303ae 0x36c4a541a38d62)) (q (w 0x1cc25386130e4a 0x75e35883350926 0x620ecc1370ec9 0x3e0078013002e) (w 0x78a009c3a7072e 0x56c34d401788ee 0x78e12080e883c3 0x39e114838b01cd)))) (q (q (q (w 0x75a0f3c919001d 0x13220ebc6b109ce 0x13ac039844f0026 0x59c10d872883db) (w 0x13c0f6845f001e 0x13e18582f100e6 0x13ac1c982e7001d 0x1be037800e83db)) (q (w 0x1cc39280db001d 0x36e24984a709ce 0xcca0fac3d70571 0x23a0c0c181024a) (w 0x5244d785850ba6 0x23e20583591076 0x81e10b8299001d 0x4220f8c1f10171))) (q (q (w 0x3a104c38b046e 0xf94007420f87c2 0xdc14e85108423 0x137a011c0230142) (w 0x16d412082970012 0x73a004c4931322 0xd8c1b08485052e 0x26c00840378926)) (q (w 0x89424f87b08023 0x42626b81088143 0x2ea0e7c0a910a1 0xc9c23a421786d2) (w 0x3840324219837e 0x1fd400c40e187ca 0x260c1c4828c8437 0xc9c00881bb0686)))))))) (q (q (q (q (q (q (w 0x10a001c0030136 0x1224272891d08be 0x4044bf8493090a 0x1f6c41e86690087) (w 0x20400741bb899e 0x129c27381730306 0x6ec32e811d092a 0x412080818016)) (q (w 0x59408c81ae8307 0x8dc19f814d012e 0x8a41c587a1013a 0x10a04ec183004e) (w 0x27432f83eb0482 0x2aa021c09d03c2 0xec43d409d8926 0x198c330840b00ea))) (q (q (w 0x202426783550282 0x60c02180a90716 0x1d40ff82de80eb 0x133c02185010086) (w 0x1742b880028087 0x9d40a58119053a 0x26541b581370062 0x1f6c361400386e2)) (q (w 0x904013800300bb 0x65203ac3550086 0x21343b880790136 0x6dc1b881e90cae) (w 0x1cc0b1820e80f3 0x1ce24984e71042 0x90400580750172 0x7ac16b812480eb)))) (q (q (q (w 0x6dc04b81650f12 0xa744b4409b8452 0x46411589428233 0x265409b814b003e) (w 0xe2c10a8788829b 0xfe402083fc82c7 0x16fc0b182650746 0x7a432b829d0ab2)) (q (w 0xe2c1f982470486 0x246410340418962 0x11c0b2c5f507a6 0x7f4260817502a2) (w 0x2c0a680410456 0x12c41c583f30482 0x90c12380750136 0x7ba020c0270086))) (q (q (w 0x102c3f1811b12e6 0x11e09b8687111a 0x27c0a880070099 0x1e2426082b7082e) (w 0x141c1c5811104e2 0x86404f40078a22 0x12741b98411060e 0xbb429080d70782)) (q (w 0x1c13283f907fa 0x91c121829d0a22 0x195c258838b07e6 0x10401d859b03d2) (w 0x1d404d838b06aa 0x9c0218243048e 0xb601685f4800f 0x90c2a7820d0231))))) (q (q (q (q (w 0x46c34e403b848e 0x52c00f80030076 0x1a7c3508995026e 0x10c01384cf0002) (w 0xadc1a24003800e 0x943c44007860e 0x19fc35540258412 0x126423484e508a2)) (q (w 0x12ec1c781248077 0x22343554041897a 0x10c01380030d52 0xc940458376809b) (w 0x1341e581390a42 0x90c0f48657099e 0x4a42d7852b048e 0xec354859b0d5a))) (q (q (w 0x75c34d849307d6 0x10c01382410006 0x1aa2026c00302b6 0x124c1f5803b0d2a) (w 0x75c01380010d36 0x9040218003009a 0x19a4242897e8007 0x124c18583d709be)) (q (w 0xc5c007404389d6 0x124c1eb84df095a 0xc026c39309d6 0xc5c0f640758482) (w 0xc275824107be 0x403a865d092a 0xbac343869c80eb 0x90402688ed08a2)))) (q (q (q (w 0x403a802709d6 0x15c00c40038006 0x81c48c806b009b 0x17a41e980150202) (w 0x2a432f8029039e 0x133c13580810452 0x400180270016 0x3a44c186ba80eb)) (q (w 0x9c00080b9036e 0x1cc4c8805c8117 0x9c001800b0116 0xc4128810880e7) (w 0xe2c0038995026e 0x15c028801881af 0x3a62fa81650466 0x3a2084c0571231))) (q (q (w 0xfcc003810701ae 0x124c00580290716 0x9ac03982290962 0x1ce03a8003004e) (w 0xd24228829702ad 0x1cc355849303b2 0xfac03a8003004e 0x284008819480e7)) (q (w 0xfcc0f486570ece 0x198203ac4b10716 0x17c33b40e9903a 0x440748771005a) (w 0x139c22784c90702 0x87c00081410016 0x9c135822103be 0x97433440118006)))))) (q (q (q (q (q (w 0x17c008823e80bf 0x9c00580290262 0x1cc0eb83eb0006 0x3d416d83028023) (w 0x57c16480e9876a 0x4c405880e100ca 0x197c01481cf0bd2 0x133c13582290152)) (q (w 0x4425880270016 0xb2008c0730006 0x2c148845103b2 0x9c01483eb004e) (w 0x3ac07080e88223 0x4c403080b101e6 0x124c06b800b0bea 0x44404582290052))) (q (q (w 0xc013826b043e 0xfcc003810707d6 0x1cc088808b0716 0x1e0088003004e) (w 0x1860d184e70d61 0xa5c0da8117042d 0x4dc1a481f30296 0x18411486ab0162)) (q (w 0xc249826b043e 0xfac00380270022 0x2a41148080800f 0x46135865d04ba) (w 0x3a030c22100f1 0x18411f83d5033a 0x2c273871b0d3a 0x9c135821f0d42)))) (q (q (q (w 0xc32030c0010006 0x1ce48c806301be 0xed4103825f0591 0xf4c05880e100e6) (w 0x44030811d0452 0x9ac014821f0bde 0x9c00580070d36 0x302003c0010006)) (q (w 0x42039c4e70016 0x89c05c807300c2 0x4001826b0456 0x7aa003c00702d2) (w 0x13c02f4011836e 0x2c021826b043e 0x472021c0070006 0x1c0008043011a))) (q (q (w 0x13e0fa80068087 0x26b402780a905bd 0xbaa021c0030086 0x17e013845103b2) (w 0x6d408b80b10175 0x18609b81f30296 0x26b4275801705d6 0x9ac10f808d023a)) (q (w 0x9c027805f0002 0xf7c00180070086 0x2c439e4003800e 0x1e143c18124800f) (w 0x9a41d18308802f 0x13f42cb85bf02c6 0x10e1c588090aae 0x7ea027c0db0cd1))))) (q (q (q (q (w 0x17ac23881b9050e 0x20202fc11f0812 0x2c027825d0002 0x2a400385e8809f) (w 0x40a08043012e 0x1e0d381a1035a 0x1fc039c33d03b9 0x1aa4114824b023e)) (q (w 0x1e412e809c80f3 0x9c02780070cbe 0x9a404740078006 0x95405a81a100be) (w 0x2c267811d0386 0x13e01380010006 0x13c021809703fd 0x1a6c0d681a1034e))) (q (q (w 0x50400382df0d3e 0x1e00180270002 0x2132004c3eb0011 0x2435a805d03c6) (w 0x1afa004c0270002 0x10cc21a86b7045e 0x1b0c06886ba809f 0xc027800909ce)) (q (w 0x2600581f1004e 0x25cc2e581f701f5 0x2234343840b08b6 0x1a7c35081370d3a) (w 0x133c0d081a70012 0x1c0f486570006 0x26a004c001004e 0xdc40508075030a)))) (q (q (w 0x1a7a027c38b105a 0x10c2cd8047005a 0x400581ad0342 0xe2c41684b107e6) (w 0xb626780270006 0x11b423981bd002d 0x1041f5803a802f 0x124c120824304c6)) (q (w 0x4e400b403b834e 0xd240f982f3037a 0x7a432b803b03b2 0x69c10081370d5a) (w 0x2f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(1,140201960316976),(2,9408776315384538136628),(3,1148541064509562934),(4,1148541064509882453),(5,163),(6,1148531714164826164),(7,14631420108),(8,562980193548214313),(9,139103322218702),(10,1148539960636350516),(11,347125237004266791305543528679215555026985),(12,9798992004),(14,16980287575),(16,11953954086056383250441),(17,262468677800093088571323490322),(18,563003285440004101),(19,40),(20,53330475032593),(22,9408794309438860861495),(26,250090185171618744657963720740),(27,9408839394913560223785),(28,21103746043020827929327129551543042089),(30,105015642783906),(31,118209782120595),(32,309521885748574968614087933996),(33,2535563673971511845160623494496272),(34,122060220514471),(35,2555846084482005454262976314196009),(38,80274080735366),(39,37782510914143669816008745),(41,114358941220999),(48,604171562485095994323108233257),(50,77077212084469148891095092),(52,56630687752199),(55,119860458823823),(56,120960574742580),(57,3431477241615481217060),(59,981896881167261750),(61,572013783363805225),(62,792728651904958600),(63,4612140932571314167849),(67,1148541615004549206),(70,139103322161238),(72,140204712902839),(73,68723168157732),(74,38388006936220543708807228),(82,9076694401207132921908),(83,122609976574048),(84,1499188),(85,135252682399796),(86,8265109736052033847348),(88,1220660),(91,572017632728244265),(92,16912449588),(94,14295408692),(95,118211795263540),(97,12396648918379894784076),(98,123153825923159),(104,3911173669917072728105),(106,140754602934447),(108,69827377463343),(112,9408825854980640612404),(113,16980295780),(115,4612122914324916641824),(118,16980549684),(119,9335043388883439091857),(120,16443416628),(123,968374537145409671),(124,12416639028),(127,968354193227153462),(130,76775054650748760080130184),(131,32038821863774984626946052),(132,112711754195077),(133,117661972430864),(134,130305886830728),(135,117110270623796),(137,563009333827641385),(138,4686036000757518884886),(142,138552828133500),(144,1761487),(145,999899734134243473),(147,572025878663045173),(149,11544076420),(150,563017030140936269),(152,140200551743650),(153,9002839868166621528125),(154,172881555277442533867509609379641036210196),(157,572013784303329327),(158,1745041),(159,4686035973815725793288),(160,7181353014),(161,4095636603756207259692),(162,7859159749997756579892),(163,11678310534),(164,1819512527668027438),(169,17114579131),(170,117106377793589),(172,314473645979548500905083387948),(174,572010482681323537),(176,16980287650),(179,102266259734690),(181,9445881522749001294014),(182,9076897063741529686068),(183,68727664525357),(184,56630687965263),(185,1148557006959206562),(187,12282388532),(188,12550823988),(189,9002839868169843277876),(190,68722496970784),(191,139100906020916),(192,37782621554074615445553172),(197,118209849516164),(198,1139515171947372727),(199,13758505095),(200,9445881522748867059900),(201,135252212572212),(203,17114521783),(204,139102583701558),(205,572025878931587117),(206,1153061706232332450),(210,139103053660244),(212,38388006936220543708790839),(213,137454054760658),(216,102266460979345),(217,2576175538225075449395465035399212),(224,114360954527880),(226,12416630837),(227,16980090932),(228,117107921674292),(232,436900846203306001),(233,77379960255384544518905911),(234,81367082016806),(237,14905446623357677412390),(239,67),(240,15034138720),(242,120960574963764),(243,981897980276777096),(250,17114603735),(254,53330340814865),(255,17114259508),(256,56628540219439),(257,69827377741886),(258,4095636594410358423596),(259,140201424306321),(260,563003285440004116),(261,4686022489958167199788),(264,140202699505868),(265,1819524075560099884),(269,999903580679970948),(280,1139514621251829812),(281,14429610036),(282,139100905914530),(284,9445872497402972487732),(287,140204712501300),(299,15101296847),(304,117112150016204),(314,7181492262),(315,16980295782),(317,69822142816288),(321,14905446623357610328096),(324,2576175536713659888931101622157374),(325,1459212463857246212),(335,1468220762757849094),(337,8154397742013869072520),(340,123709353992340),(347,26391030702085),(350,11611021448),(352,14905541226987667136544),(353,932334193106534532),(360,53332622811168),(361,139652339761278),(362,2089185),(367,117661972742198),(370,968375087236694068),(378,16846086342),(383,77380587633839737316589620),(386,16980386005),(388,12396648917279309037584),(390,963850594338021462),(392,123709488226502),(394,490925348289355796),(397,15101255893),(404,122604070346814),(408,38387490413872933589631015),(413,563009331076177940),(416,117662039064592),(425,1130537661654278292),(430,14295875717),(431,135254360342735),(432,14899929286),(438,68723168157716),(447,134155117174932),(461,1745101),(477,122408425186410819356295234),(489,1148515222631358516),(493,16980041780),(499,12215025717),(503,112710814703750),(505,16912310364),(619,234199826416320516),(639,1823994134176776196),(649,3252501),(656,262470492037476332793191841836),(657,3350807),(681,1783483730447679532),(683,1819512527466643500),(698,3252549),(700,3318085),(708,14942340130748496445506),(715,3318097),(717,68726255427661),(746,1143994578694602878),(757,454900949786730537),(774,2150098844208105591415721020260358),(775,2072801),(842,68727664844845),(875,69825297276990),(884,17114521813),(893,14899929223),(899,17181712604),(902,968383332164452484),(905,9999908916),(927,69827377725500),(928,69822679760934),(938,262474118076966323544475885574),(939,436900846270783557),(948,463926291520200745),(952,454892702644117542),(953,16912310325),(956,16510574807),(967,1004420928631717972),(969,572008833883758630),(980,14295687315),(982,12751888526),(983,1507473),(987,69827377741879),(988,572025878663061559),(992,572010485097603104),(1010,69827377872958),(1028,8389361723),(1042,572013782222954537),(1044,29140078370836),(1046,68725651152941),(1049,56631425687559),(1058,8523595835),(1063,69827377455136),(1069,7932671965476793278505),(1070,572024229395554366),(1086,118211594346631),(1096,436895898266763281),(1101,69827377872990),(1103,114360954527884),(1119,936845491127328904),(1125,17181712606),(1128,9335178535360133562461),(1135,133),(1146,15101296855),(1148,1098995421161300116),(1149,69827176546359),(1153,14430101639),(1154,1212551),(1155,15101255815),(1159,1212425),(1164,112711754195080),(1166,140200014921894),(1191,121504558719036),(1201,47832447107091),(1207,68727664771117),(1226,463901001410486280),(1243,25994340339658275512434692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x80400b859b008d 0xb435686ab0d36 0xc26780010012 0x10a003c027000e) (w 0xe2c41681ad0342 0x27c04481068013 0x99c1348209004a 0x166c28985970612)) (q (w 0x2440485530aae 0x12c41f981ad0342 0x26027838b105a 0x47c03f80730bd5) (w 0x7d400340178452 0x16c1518086804b 0x40cf87071196 0x6b4085831f09d6))) (q (q (w 0x1c0128003004e 0xc0cb865a8007 0x960fe85ec800f 0x133c3c78037004d) (w 0xc34880070006 0x3740268084800f 0x19c18c81b100d6 0x54c080812301fa)) (q (w 0x8a40fe85ed040e 0x1a3404886970016 0x7fc12e8003004e 0x842016c0030cb6) (w 0x1254005816b02e6 0x974001869709ce 0x640d88108806f 0x51c48e81cd0396)))) (q (q (q (w 0xc64031889f00a6 0xf941f685ed001e 0xdc005822903fa 0x9c346865b005a) (w 0xc32d81ff0006 0x9c068868e805b 0x3a01bc0030d26 0x5e410e819101ca)) (q (w 0xbfc1188131033a 0x35401b823f01da 0x1a4400584a709ce 0xdb201dc003005a) (w 0x4604980110046 0x17b40d6804b1329 0x6c07e80dd0436 0x8e0ed82828037))) (q (q (w 0x67c02d831d117d 0x4c4014826f0bda 0x8c27f801b0482 0x19b4349800b02fa) (w 0x9c034813712c6 0x15c0f3401b8006 0x14403e400d801a 0x86c00c813101ea)) (q (w 0x2c403280e1001a 0x40c2f683d3002a 0xec34b80110036 0x4dc4b186930016) (w 0x9c346802d0d22 0x3600180070d16 0x87c0bf81b10049 0x3b4347819103a6))))) (q (q (q (q (w 0x2c273844d006e 0xc4c001868d004e 0xe140b88588802b 0x5f41fc83fb0046) (w 0x16c002401b826e 0x4400d81030bda 0xb3418980150d2e 0xedc1f283ed001e)) (q (w 0xb409b8963001a 0x2c34880070d16 0x1a34013866d0d26 0x47c01a40038006) (w 0xe16a8002800b 0x2f447c40078dd2 0x1752006c0f1065e 0x20a008c0a3015e))) (q (q (w 0x50200ac91900de 0x6e21c843511f6 0x62011c1870409 0x62012c90511be) (w 0x241446f83e7007e 0xebc1ce800e805b 0xd7c1ae8018806b 0xcbc24b87a910fa)) (q (w 0xee3bc800e806f 0x8d2021c00b02cd 0x2c16140478016 0xf6005803c809b) (w 0x582027c00b01dd 0x2c11c40518016 0x15e00580a480a7 0x1c3202ec00b07dd)))) (q (q (q (w 0x6ac007400b8016 0x136481804c80bf 0x412031c47906a5 0x1b43d6406584b2) (w 0x1a606c860c80cf 0x1b0a035c13d0bf1 0x1c352406d84ee 0x664334406f8d9e)) (q (w 0x8b418a833a80e7 0x14841dd81d080eb 0xc16940798292 0x206001869880fb) (w 0x95c031826100bd 0x1a202fc3a50552 0x1d40c040638452 0x1fc16c800480d3))) (q (q (w 0x1a9203ac2290226 0xea03fc1e1011a 0x2cc02f403b8242 0x20e02886a480bf) (w 0x1e4c26c86d70661 0x23d2042c249077e 0x71406940878756 0x6405183e68113)) (q (w 0x166044805900aa 0x89c03c4089806e 0x241401f80fe80f3 0x132a01fc1e911be) (w 0x22e34b8047034a 0xd0c1428313055d 0x122419080f70116 0xbd4086806308f6)))))) (q (q (q (q (q (w 0x2c017805510fa 0x77c05180af00ba 0x4841aa81e90282 0x26441484970076) (w 0x22402c803f004e 0x87c468806e805f 0x40c13880e707f2 0x11ec1db85fb035a)) (q (w 0x1bec17a810d031e 0x2c00780c910fa 0x2bc481818b0d32 0x77c00880b30146) (w 0x1de40038355004e 0xbc359802d092e 0x62003c059000e 0xb405180af120e))) (q (q (w 0x2e0418007800e 0x192007c00700fd 0x11c0fe85ef061a 0x1c0f08027043e) (w 0x1c005868a8023 0x88444880788017 0x40c0fe87c104f6 0x1c0f0802703be)) (q (w 0x4401e8066805b 0x632008c23d008e 0x19415e8043007a 0x44017c00700b6) (w 0x1a8402c802d0216 0x2c19c800300fa 0x3a005c0070d4a 0x9a005c00b07e2)))) (q (q (q (w 0xd04005822903fa 0x49c353400f800e 0x1c00780030d16 0x3e00381e10016) (w 0x1c00581550d39 0x4fc04c890e8023 0x126c00b804100d2 0xe3c06c8289048a)) (q (w 0x1a2c114873f070e 0x1a84005802703be 0xc00782d307e2 0x82005c0070022) (w 0xcc2a987550aea 0x54411382210312 0x6b40fe80290ee2 0x1dcc000805903d2))) (q (q (w 0x1ac013811f0016 0x2c00e81e10d76 0x17ca007c05f000e 0x8a40fe800100ea) (w 0x78400780270016 0x9a007c13d000e 0x46005800100ea 0x1da2007c05f001d)) (q (w 0x1243aa85790516 0x9ec16082d10096 0x6b408181510ee2 0x87c113802f0216) (w 0xefc422805903d2 0x1a4c001869903c2 0x1c013811f001e 0x1d5a00bc00b0002))))) (q (q (q (q (w 0x5c2f58005059e 0x1c0f083bf004e 0x400780030d32 0x3c34b868f0016) (w 0x1a5a002c00b0002 0x2c000800f0c1e 0x3c3478011000a 0x724002c00b0002)) (q (w 0x213c0ac87b6800f 0x2b2005c49b04f6 0xd2007c0050636 0xcbc0f28233009a) (w 0x92442d4011800a 0x2c41198024802f 0x148c2c3401d800a 0x6fc419829f018e))) (q (q (w 0x1d040fc84530842 0x92409b80b7104a 0x9600280bc8043 0x3c2016c00501d9) (w 0x140bb402f800a 0xd600281c68067 0x5b201dc0050e25 0x140bd403d800a)) (q (w 0x10600280be807f 0xf6a021c00509ad 0x140294047800a 0x12e00282e48093) (w 0x43a026c00500ad 0x1405c4053800a 0x16600280f880af 0x2a202ec0050161)))) (q (q (q (w 0x140384063800a 0x19e002819280cb 0x182034c0050289 0x140064061800a) (w 0x1600280aa801b 0x114c3a0816f0071 0x126c12480b708aa 0xc13a800105a6)) (q (w 0x8ac0a1406b826e 0x25410187e50446 0xe00186a680df 0x1a42008c0410021) (w 0x44013865b0042 0x18bc0ae83408023 0x46008865d0d16 0x9c14b88250d55))) (q (q (w 0x1a6c00680a706c2 0x36008865f0d1a 0x9c01487af0bd9 0x125c02c80050482) (w 0x32a008c00d006e 0x16401f812b0056 0xbc019802500a6 0x4600680110d16)) (q (w 0x44346800f0d35 0xc4021400d801a 0x4bc15b81f9029e 0x24037885d026a) (w 0x126c1c5896f0972 0x2601082490036 0x16403380450095 0x18434f400f892e))))))) (q (q (q (q (q (w 0x13a008c035005a 0xc740e08015073e 0x17402d8011033e 0x5742f7824900ae) (w 0x2400e869b004e 0x1a6c0068671004e 0x18c32e4009803a 0x214004c01d0012)) (q (w 0x6cc2cb80c2801b 0x114c0cd812d0426 0x80c44d8245086a 0x4624d83bf0816) (w 0x1b200ac05100ad 0x4740238199001a 0x36004801506aa 0xdfc1cd80770415))) (q (q (w 0xefc33080110d2a 0x1ee40ef802f0936 0x340048063004a 0x5603182de8023) (w 0x4400483550f72 0x38c35d400d801a 0x3406280088023 0x1a7400b80268013)) (q (w 0xc44009400d8d6a 0x19c01e8049009a 0x24276802d00b2 0x1a740068661092e) (w 0xd5400840138d76 0xca400740118026 0x4424b80050482 0x1634e800d0cc2)))) (q (q (q (w 0x14013807b0d69 0x198402c80ce801b 0x43478025001a 0xe43a04005800a) (w 0xbdc21a81370276 0x1a5412482030fca 0x1a2006c0050936 0x1d0408b8025036a)) (q (w 0x9a410f812f0296 0x34005809500de 0x9c3f284350d2a 0x92418280570936) (w 0x3600281df0012 0x3e1f8831b00fd 0x253a008c31b0cb9 0xcc02c80650266))) (q (q (w 0xbc006800f0022 0x22006c0090672 0xfc403f8057010e 0xc44db400f8012) (w 0x53c0a58741003e 0x2c08a8269025e 0x92403581a900de 0x3c24d869503be)) (q (w 0x1a2c00280270036 0x7400a800d003a 0x1ec036400b801a 0x18c039400d86aa) (w 0x360058355001a 0x752004c05f0011 0x88c011812f0076 0x6a447d806f078a))))) (q (q (w 0x403d82490f6e 0x14005849b0d2a 0x77c0048693002a 0x9c006800106aa) (w 0x7400140058016 0x2600280808007 0x33402a80070031 0x24003c02511be)) (w 0x2400080028013 0x5000e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h32 h44 h58 h59 h64 h75 h76 h78 h79 h100 h108 h116 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743594 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1391 u75 75),(R (R Z2483 u80 80) u108 108),Z3983⟩,⟨(R Z403 u80 80),(R u101 (R u65 Z1703 65) 101),(R u121 Z2937 121),Z4092⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u101 Z2000 101),Z3326,(R (R u79 (R Z775 u75 75) 79) u80 80)⟩,⟨Z1129,Z2329,Z3645,Z1129⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1501 32),Z2606,Z4015⟩,⟨(R (R Z481 u12 12) u14 14),(R Z1788 u36 36),(R u57 Z3117 57),Z4127⟩,⟨Z899,Z2064,Z3428,Z899⟩,⟨(R u32 Z1187 32),Z2366,Z3745,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z118 65),Z1553,(R u101 (R u85 Z2746 85) 101),Z4036⟩,⟨Z528,(R u101 Z1892 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4149 u115 115)⟩,⟨Z962,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3496,Z962⟩,⟨(R u57 Z1254 57),Z2390,Z3811,(R u57 Z1254 57)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1601 u96 96),(R u120 Z2888 120),(R Z4057 u114 114)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1937 101),Z3261,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1064 85),(R (R Z2218 u75 75) u108 108),Z3599,(R u85 Z1064 85)⟩,⟨Z1337,Z2420,Z3872,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z2487 u80 80) u108 108),Z3991⟩,⟨(R u1 Z408 1),Z1732,(R u121 Z2944 121),Z4102⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2034 u36 36) u56 56),Z3352,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1140 21),Z2340,Z3661,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1513 32),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z4020 u84 84)⟩,⟨(R u78 Z491 78),(R u116 (R u100 Z1850 100) 116),(R u121 Z3137 121),(R Z4133 u114 114)⟩,⟨Z908,(R u57 Z2076 57),Z3445,Z908⟩,⟨Z1194,(R u78 Z2370 78),Z3752,Z1194⟩⟩,⟨⟨Z147,(R u32 Z1560 32),(R Z2776 u56 56),Z4041⟩,⟨(R u76 Z605 76),(R u101 Z1901 101),Z3208,Z4159⟩,⟨Z990,(R Z2164 u108 108),Z3503,Z990⟩,⟨(R u121 Z1271 121),(R Z2406 u15 15),Z3817,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z296 u69 69),(R u32 Z1620 32),(R u57 Z2923 57),Z4063⟩,⟨(R u78 Z707 78),Z1958,Z3293,(R u78 Z707 78)⟩,⟨Z1076,(R Z2222 u75 75),Z3608,Z1076⟩,⟨Z1341,(R u79 Z2426 79),Z3902,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1458 21),Z2547,Z3998⟩,⟨(R u1 Z417 1),(R u100 Z1751 100),(R u121 Z2982 121),(R Z4117 u115 115)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z2048 100),Z3412,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1157 85),(R Z2353 u14 14),Z3668,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u78 Z1532 78),Z2700,(R Z4025 u84 84)⟩,⟨(R u78 (R u76 Z497 76) 78),(R u37 Z1873 37),Z3158,Z4139⟩,⟨Z942,(R u121 Z2096 121),Z3470,Z942⟩,⟨(R u120 Z1224 120),(R u78 Z2374 78),Z3756,(R u120 Z1224 120)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1579 u15 15),Z2806,Z4045⟩,⟨(R (R u76 (R Z615 u75 75) 76) u108 108),(R u37 Z1907 37),Z3227,(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2168,Z3519,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1294,Z2411,Z3824,Z1294⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u57 Z2927 57),Z4083⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 Z1969 37),Z3317,(R (R u78 Z721 78) u80 80)⟩,⟨(R u21 Z1081 21),(R u37 Z2284 37),Z3632,(R u21 Z1081 21)⟩,⟨Z1358,Z2435,Z3909,Z1358⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1475 85),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4004 u115 115)⟩,⟨Z459,Z1782,Z3105,Z4123⟩,⟨Z894,(R u120 Z2053 120),Z3420,Z894⟩,⟨(R u85 Z1169 85),(R u78 Z2359 78),Z3696,(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1544,(R u37 (R u21 Z2720 21) 37),(R Z4029 u84 84)⟩,⟨(R u76 Z501 76),(R u37 Z1885 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4143 u114 114)⟩,⟨Z946,Z2117,Z3489,Z946⟩,⟨(R u57 Z1242 57),Z2383,Z3769,(R u57 Z1242 57)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u79 Z1596 79),(R Z2829 u56 56),Z4052⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1913 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1050 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3525,(R u21 Z1050 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2415 79),Z3867,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z376 u136 136),(R u37 (R u1 Z1677 1) 37),(R u121 Z2931 121),(R Z4087 u114 114)⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u37 Z1973 37),Z3321,(R (R u79 (R Z771 u75 75) 79) u80 80)⟩,⟨(R u85 Z1104 85),(R u101 Z2304 101),Z3639,(R u85 Z1104 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3916,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1392 u75 75),(R (R Z2484 u80 80) u108 108),Z3984⟩,⟨(R Z404 u80 80),(R u101 (R u65 Z1704 65) 101),(R u121 Z2938 121),Z4093⟩,⟨(R u32 Z797 32),Z2011,Z3327,(R u32 Z797 32)⟩,⟨(R u21 Z1130 21),Z2330,Z3647,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1504 32),Z2610,Z4016⟩,⟨(R u78 (R u76 Z486 76) 78),(R u100 Z1796 100),(R u57 Z3118 57),Z4128⟩,⟨Z901,(R u57 Z2067 57),Z3430,Z901⟩,⟨Z1188,Z2367,Z3746,Z1188⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1554 32),Z2753,Z4037⟩,⟨Z532,(R u101 Z1894 101),Z3205,(R Z4152 u115 115)⟩,⟨Z979,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3498,Z979⟩,⟨Z1256,Z2394,Z3813,Z1256⟩⟩,⟨⟨(R u78 Z288 78),(R u32 Z1608 32),(R u120 (R u116 Z2903 116) 120),(R Z4058 u115 115)⟩,⟨(R u78 Z654 78),(R u101 Z1939 101),Z3262,(R u78 Z654 78)⟩,⟨(R u85 Z1068 85),(R (R Z2219 u75 75) u108 108),Z3602,(R u85 Z1068 85)⟩,⟨Z1338,(R u79 Z2421 79),Z3899,Z1338⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1449 21),(R u57 Z2490 57),Z3992⟩,⟨(R u1 Z411 1),(R Z1734 u36 36),(R u121 Z2945 121),Z4114⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z2042 100),Z3353,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1142 21),Z2341,Z3663,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1515 32),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4021 u84 84)⟩,⟨(R u78 Z492 78),(R u100 Z1851 100),(R u121 Z3138 121),(R Z4134 u115 115)⟩,⟨(R (R Z932 u84 84) u114 114),(R u57 Z2080 57),Z3447,(R (R Z932 u84 84) u114 114)⟩,⟨(R u32 Z1196 32),(R u78 Z2371 78),Z3753,(R u32 Z1196 32)⟩⟩,⟨⟨Z153,(R u32 Z1562 32),(R Z2777 u56 56),(R Z4042 u114 114)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u80 80),(R u101 (R Z1904 u69 69) 101),Z3209,Z4160⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2165 u108 108),Z3505,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1274 121),(R Z2407 u15 15),Z3820,(R u121 Z1274 121)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u57 Z2924 57),Z4064⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1959 37),(R u120 Z3298 120),(R (R u78 Z718 78) u80 80)⟩,⟨(R u21 Z1077 21),Z2276,Z3610,(R u21 Z1077 21)⟩,⟨Z1352,(R u79 Z2427 79),Z3905,Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1461 21),Z2548,Z4000⟩,⟨(R u1 Z420 1),(R u100 Z1753 100),(R u121 Z3037 121),Z4118⟩,⟨(R u85 (R u65 Z873 65) 85),(R u120 (R u100 Z2049 100) 120),Z3415,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1166 85),(R Z2354 u14 14),Z3670,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1533,(R u37 (R u21 Z2710 21) 37),(R (R Z4026 u84 84) u114 114)⟩,⟨(R u78 (R u76 Z498 76) 78),(R u37 Z1875 37),Z3166,Z4140⟩,⟨Z943,(R u121 Z2100 121),Z3471,Z943⟩,⟨(R (R Z1229 u84 84) u96 96),(R u78 Z2375 78),Z3757,(R (R Z1229 u84 84) u96 96)⟩⟩,⟨⟨(R u100 Z174 100),(R u79 Z1591 79),Z2823,Z4048⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),(R u37 Z1908 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108)⟩,⟨(R u21 Z1044 21),(R Z2169 u108 108),Z3521,(R u21 Z1044 21)⟩,⟨Z1296,(R u79 Z2412 79),Z3825,Z1296⟩⟩,⟨⟨(R Z349 u69 69),Z1659,(R u57 Z2928 57),Z4084⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1970 37),Z3318,(R (R u78 Z723 78) u80 80)⟩,⟨(R u21 Z1082 21),(R u37 Z2287 37),Z3633,(R u21 Z1082 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2439,(R Z3910 u114 114),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1487 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4007⟩,⟨Z469,Z1784,(R u57 Z3106 57),Z4124⟩,⟨Z896,(R u120 (R u100 Z2054 100) 120),Z3424,Z896⟩,⟨(R u85 Z1170 85),Z2361,Z3697,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u78 Z1545 78),(R u101 (R u85 Z2736 85) 101),(R Z4032 u84 84)⟩,⟨(R u78 Z503 78),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4146 u114 114)⟩,⟨Z954,Z2124,Z3491,Z954⟩,⟨(R u57 Z1245 57),Z2385,Z3773,(R u57 Z1245 57)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1597,(R Z2830 u56 56),Z4054⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1933 101),Z3258,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1057 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3557,(R u21 Z1057 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2416,Z3868,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z385,(R u37 (R u1 Z1678 1) 37),(R u121 Z2933 121),(R Z4088 u114 114)⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u101 Z1986 101),Z3322,(R (R u79 (R Z772 u75 75) 79) u80 80)⟩,⟨(R u85 Z1107 85),(R u101 Z2316 101),Z3641,(R u85 Z1107 85)⟩,⟨(R Z1388 u75 75),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3917,(R Z1388 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1393 u75 75),(R Z2485 u80 80),Z3985⟩,⟨(R Z405 u80 80),Z1712,(R u121 Z2940 121),Z4094⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z2020,Z3328,(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨(R u21 Z1131 21),Z2332,Z3649,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z44 1),Z1507,Z2613,(R Z4017 u84 84)⟩,⟨(R u76 Z488 76),(R u100 Z1800 100),Z3129,Z4131⟩,⟨Z903,(R u57 Z2070 57),Z3441,Z903⟩,⟨(R u32 Z1190 32),(R u78 Z2368 78),Z3747,(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1557 32),Z2770,Z4039⟩,⟨(R (R Z533 u12 12) u15 15),(R u101 Z1896 101),Z3206,(R Z4153 u115 115)⟩,⟨(R (R Z984 u84 84) u115 115),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3500,(R (R Z984 u84 84) u115 115)⟩,⟨(R u121 Z1265 121),Z2399,Z3814,(R u121 Z1265 121)⟩⟩,⟨⟨(R u78 Z291 78),(R u32 Z1609 32),(R u120 (R u116 Z2904 116) 120),Z4059⟩,⟨(R u79 Z660 79),(R u101 Z1940 101),Z3263,(R u79 Z660 79)⟩,⟨(R u85 Z1073 85),(R (R Z2220 u75 75) u108 108),Z3603,(R u85 Z1073 85)⟩,⟨Z1339,(R u79 Z2424 79),(R Z3900 u84 84),Z1339⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1452 21),Z2511,Z3996⟩,⟨(R u1 Z414 1),(R Z1735 u36 36),(R u121 Z2978 121),Z4115⟩,⟨(R u21 (R u1 Z849 1) 21),(R u120 Z2045 120),Z3357,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1144 21),Z2343,Z3665,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1518,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4023 u84 84)⟩,⟨Z495,(R u116 (R u100 Z1854 100) 116),(R u121 Z3143 121),Z4135⟩,⟨Z936,Z2086,Z3449,Z936⟩,⟨(R u32 Z1199 32),Z2372,Z3754,(R u32 Z1199 32)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1566,(R u120 Z2793 120),(R Z4043 u115 115)⟩,⟨(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),Z1905,Z3210,Z4161⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2166 u108 108),Z3506,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1277 121),(R Z2408 u15 15),Z3821,(R u121 Z1277 121)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u57 Z2925 57),Z4081⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1960 37),(R u120 Z3304 120),(R (R u78 Z719 78) u80 80)⟩,⟨(R u21 Z1078 21),(R u37 Z2278 37),Z3612,(R u21 Z1078 21)⟩,⟨Z1353,(R u79 Z2428 79),Z3907,Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1462 21),Z2551,(R Z4002 u114 114)⟩,⟨(R Z429 u137 137),Z1756,(R u121 Z3038 121),Z4119⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z2050 100),Z3417,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1167 85),Z2356,Z3689,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u78 Z1536 78),(R u37 (R u21 Z2716 21) 37),(R (R Z4027 u84 84) u115 115)⟩,⟨(R u76 Z499 76),(R u37 Z1879 37),Z3168,(R (R Z4141 u114 114) u115 115)⟩,⟨Z944,(R u121 Z2102 121),Z3473,Z944⟩,⟨Z1235,Z2376,Z3765,Z1235⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1592,Z2824,Z4049⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R u37 Z1910 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R u21 Z1046 21),Z2170,Z3522,(R u21 Z1046 21)⟩,⟨Z1305,Z2413,Z3854,Z1305⟩⟩,⟨⟨Z353,(R u37 (R u1 Z1666 1) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4085⟩,⟨(R u79 Z764 79),(R u37 Z1971 37),Z3319,(R u79 Z764 79)⟩,⟨(R u21 Z1083 21),(R u37 Z2290 37),Z3635,(R u21 Z1083 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2444,(R Z3911 u115 115),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1496,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4008⟩,⟨Z479,Z1785,(R u57 Z3111 57),(R Z4125 u114 114)⟩,⟨Z897,(R u120 (R u100 Z2056 100) 120),Z3425,Z897⟩,⟨(R u85 Z1171 85),(R u78 Z2362 78),Z3703,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u78 Z1546 78),(R u101 (R u85 Z2742 85) 101),(R Z4033 u84 84)⟩,⟨(R u78 Z504 78),(R u101 Z1889 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4147 u114 114)⟩,⟨Z956,Z2135,Z3493,Z956⟩,⟨(R u57 Z1248 57),Z2387,Z3774,(R u57 Z1248 57)⟩⟩,⟨⟨(R u78 Z284 78),(R u79 Z1598 79),(R u120 Z2840 120),Z4055⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1934 101),Z3259,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3559,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3870,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z400 u80 80),(R u101 (R u65 Z1692 65) 101),(R u121 Z2934 121),(R Z4089 u115 115)⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u101 Z1998 101),Z3323,(R (R u79 (R Z773 u75 75) 79) u80 80)⟩,⟨(R u85 Z1110 85),(R u101 Z2317 101),Z3642,(R u85 Z1110 85)⟩,⟨Z1389,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3981 u84 84),Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u76 Z1423 76),(R (R Z2486 u80 80) u108 108),Z3986⟩,⟨Z406,Z1729,(R u121 Z2941 121),Z4100⟩,⟨(R u21 (R u1 Z836 1) 21),Z2026,Z3351,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1133 21),Z2335,Z3651,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1511 32),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4018 u84 84)⟩,⟨(R u76 Z489 76),(R u116 (R u100 Z1847 100) 116),(R u121 Z3132 121),Z4132⟩,⟨Z906,(R u57 Z2074 57),Z3443,Z906⟩,⟨(R u32 Z1193 32),Z2369,Z3749,(R u32 Z1193 32)⟩⟩,⟨⟨Z141,(R u32 Z1558 32),Z2771,Z4040⟩,⟨(R (R Z534 u12 12) u15 15),(R u101 Z1898 101),Z3207,Z4158⟩,⟨(R (R Z985 u84 84) u115 115),Z2163,Z3501,(R (R Z985 u84 84) u115 115)⟩,⟨(R u121 Z1268 121),(R Z2404 u15 15),Z3816,(R u121 Z1268 121)⟩⟩,⟨⟨(R u78 Z293 78),(R u32 Z1614 32),(R u120 Z2909 120),Z4060⟩,⟨(R u78 Z705 78),Z1957,(R u120 Z3292 120),(R u78 Z705 78)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2221 u75 75) u108 108),Z3606,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1340,Z2425,Z3901,Z1340⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1456 21),(R (R Z2537 u114 114) u115 115),Z3997⟩,⟨(R u1 Z415 1),(R u100 Z1749 100),(R u121 Z2979 121),(R Z4116 u114 114)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u120 Z2047 120),Z3359,(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1154 u151 151),Z2346,Z3666,(R Z1154 u151 151)⟩⟩,⟨⟨Z88,(R Z1525 u14 14),(R (R Z2620 u59 59) u179 179),(R Z4024 u84 84)⟩,⟨(R u78 (R u76 Z496 76) 78),(R (R u100 Z1866 100) u108 108),(R u121 Z3144 121),Z4136⟩,⟨Z941,(R u121 Z2093 121),Z3469,Z941⟩,⟨(R u120 Z1218 120),(R u78 Z2373 78),Z3755,(R u120 Z1218 120)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z1571,(R u120 Z2794 120),Z4044⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),(R u37 Z1906 37),Z3211,Z4167⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2167 u108 108),Z3517,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1288,Z2409,Z3823,Z1288⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u57 Z2926 57),Z4082⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 Z1961 37),(R (R Z3313 u96 96) u124 124),(R (R u78 Z720 78) u80 80)⟩,⟨(R u21 Z1080 21),(R u37 Z2281 37),Z3613,(R u21 Z1080 21)⟩,⟨Z1355,Z2429,Z3908,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1470 u157 157),Z2560,(R Z4003 u115 115)⟩,⟨(R Z455 u75 75),Z1765,(R u121 Z3041 121),Z4122⟩,⟨Z883,(R u120 Z2051 120),Z3418,Z883⟩,⟨(R u85 Z1168 85),Z2358,Z3694,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u78 Z1543 78),(R u37 (R u21 Z2719 21) 37),(R Z4028 u84 84)⟩,⟨(R u76 Z500 76),(R u37 Z1880 37),Z3178,(R Z4142 u114 114)⟩,⟨Z945,(R u121 Z2106 121),Z3488,Z945⟩,⟨(R u57 Z1239 57),Z2382,Z3767,(R u57 Z1239 57)⟩⟩,⟨⟨(R u76 Z178 76),(R u79 Z1595 79),(R Z2827 u56 56),Z4051⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1911 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1049 21),Z2188,Z3524,(R u21 Z1049 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2414,Z3866,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z370,(R u37 (R u1 Z1672 1) 37),(R u121 Z2930 121),Z4086⟩,⟨(R u79 Z765 79),(R u37 Z1972 37),Z3320,(R u79 Z765 79)⟩,⟨(R u21 Z1085 21),(R Z2299 u173 173),Z3637,(R u21 Z1085 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3913,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1500,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4014⟩,⟨(R (R Z480 u12 12) u14 14),(R Z1787 u36 36),(R u57 Z3112 57),(R Z4126 u115 115)⟩,⟨Z898,(R u120 Z2057 120),Z3427,Z898⟩,⟨Z1182,(R u78 Z2365 78),Z3742,Z1182⟩⟩,⟨⟨(R u65 Z117 65),(R Z1548 u96 96),(R u101 (R u85 Z2745 85) 101),Z4034⟩,⟨Z505,(R u101 Z1890 101),(R (R Z3183 u58 58) u190 190),(R Z4148 u115 115)⟩,⟨Z959,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3495,Z959⟩,⟨(R u57 Z1251 57),Z2388,Z3810,(R u57 Z1251 57)⟩⟩,⟨⟨Z286,(R u79 Z1599 79),(R u120 Z2841 120),Z4056⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1936 101),Z3260,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1060 85),(R Z2217 u108 108),Z3560,(R u85 Z1060 85)⟩,⟨Z1335,(R u79 Z2418 79),Z3871,Z1335⟩⟩,⟨⟨(R Z401 u80 80),(R u101 (R u65 Z1698 65) 101),(R u121 Z2935 121),(R Z4090 u115 115)⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1999 101),Z3325,(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1111 85),Z2325,Z3644,(R u85 Z1111 85)⟩,⟨(R Z1390 u75 75),(R Z2482 u108 108),(R Z3982 u84 84),(R Z1390 u75 75)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

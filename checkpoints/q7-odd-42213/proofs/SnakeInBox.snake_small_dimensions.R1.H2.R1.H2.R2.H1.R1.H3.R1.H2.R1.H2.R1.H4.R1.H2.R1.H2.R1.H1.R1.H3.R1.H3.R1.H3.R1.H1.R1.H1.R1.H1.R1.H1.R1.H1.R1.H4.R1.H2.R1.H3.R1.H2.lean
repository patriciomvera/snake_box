import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2722680 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 140200686117039) (lf 1666398938913718322) (lf 12886376500)) (node (lf 1237015) (lf 1794243) (lf 9408965512754617893054) (lf 16107765872)) (node (lf 8486285992611741450374) (lf 16711950549) (lf 3375445) (lf 8486285992611741450374)) (node (lf 12282405043) (lf 1925227) (lf 1376412) (lf 12282405043))) (node (node (lf 10000343173) (lf 680003) (lf 16712114405) (lf 13087719478)) (node (lf 153933104447496) (lf 6375989319) (lf 3293443) (lf 15772336214)) (node (lf 1532067) (lf 8523604059) (lf 3391845) (lf 1532067)) (node (lf 9002857884217955877012) (lf 110016382146554406048989228) (lf 1376419) (lf 9002857884217955877012))) (node (node (lf 11208302727) (lf 125908377247941) (lf 2039929) (lf 1835200)) (node (lf 1368227) (lf 132506252353741) (lf 3309863) (lf 15772467302)) (node (lf 1433647) (lf 55531981545509) (lf 3375481) (lf 1433647)) (node (lf 4094124083) (lf 140203907735783) (lf 1835043) (lf 4094124083))) (node (node (lf 12013723795) (lf 127008023044231) (lf 208915397443644) (lf 15302418532)) (node (lf 6641602578041397330052) (lf 186922681532436) (lf 3522871) (lf 6641602578041397330052)) (node (lf 132504104607919) (lf 61029808136231) (lf 3383707) (lf 132504104607919)) (node (lf 106115557138589) (lf 132507192107217) (lf 12215189558) (lf 106115557138589)))) (node (node (node (lf 1597573) (lf 1144019871287689390) (lf 2007251) (lf 116560312827956)) (node (lf 712727) (lf 5436448837) (lf 141304358904001) (lf 15034122324)) (node (lf 96768366002340) (lf 136354475983060) (lf 3490133) (lf 96768366002340)) (node (lf 12282388627) (lf 1007723) (lf 1597596) (lf 12282388627))) (node (node (lf 13221601413) (lf 1728707) (lf 16443416757) (lf 15033876534)) (node (lf 990878240020267148) (lf 7449731087) (lf 3449251) (lf 15302656100)) (node (lf 7315267629) (lf 8523604047) (lf 3457383) (lf 7315267629)) (node (lf 1396149973036711958) (lf 1080994218401956012) (lf 12215148598) (lf 1396149973036711958))) (node (node (lf 13356032135) (lf 8412634141899923931268) (lf 25233924200) (lf 1925312)) (node (lf 55528894341157) (lf 5839167571) (lf 3244331) (lf 16108052592)) (node (lf 7449468967) (lf 13134568226422340206628) (lf 3473785) (lf 7449468967)) (node (lf 16845873339) (lf 140203907735727) (lf 15435874339) (lf 16845873339))) (node (node (lf 5704425491) (lf 13490495625) (lf 1720444884832075870) (lf 16107044931)) (node (lf 56628540203047) (lf 1540282755446358086) (lf 3195205) (lf 56628540203047)) (node (lf 106114751766673) (lf 131407143297191) (lf 3539327) (lf 106114751766673)) (node (lf 1564735) (lf 141303419117745) (lf 1638568) (lf 1564735)))) (node (node (node (lf 1335443) (lf 1153027620231151792) (lf 2023635) (lf 126455917625396)) (node (lf 47832446984211) (lf 15906480325) (lf 141303956119745) (lf 15772319828)) (node (lf 96768365985928) (lf 123709890977949) (lf 3424599) (lf 96768365985928)) (node (lf 1387141674136125460) (lf 2056427) (lf 1835164) (lf 1387141674136125460))) (node (node (lf 7231862348606289805445) (lf 46734412128261) (lf 16712130775) (lf 131953610063926)) (node (lf 778263) (lf 16040714439) (lf 3178761) (lf 16107962480)) (node (lf 11879686309) (lf 140202699579599) (lf 3342703) (lf 11879686309)) (node (lf 135801968320663) (lf 62129856897103) (lf 1335363) (lf 135801968320663))) (node (node (lf 110512261111941) (lf 56630687883271) (lf 1007707) (lf 1638467)) (node (lf 95119098552453) (lf 14698586323) (lf 3375413) (lf 17047576702)) (node (lf 16040468655) (lf 1062975421309026468) (lf 3375485) (lf 16040468655)) (node (lf 1548349) (lf 8855513644349823500462) (lf 1925283) (lf 1548349))) (node (node (lf 99516339626131) (lf 876635) (lf 14093884496544365527102) (lf 17047249022)) (node (lf 100617059377319) (lf 14430036119) (lf 3227975) (lf 100617059377319)) (node (lf 8855234388183685070992) (lf 1108012517094375590) (lf 1597584) (lf 8855234388183685070992)) (node (lf 4228309039) (lf 1153054011731607728) (lf 15302197348) (lf 4228309039)))) (node (node (node (lf 4630585349) (lf 140750441906352) (lf 1859795) (lf 136351522422836)) (node (lf 117657878806662) (lf 8707854109071898083468) (lf 3187075) (lf 15034138710)) (node (lf 1532077) (lf 1008927827197264028) (lf 3318163) (lf 1532077)) (node (lf 846776247694688404) (lf 7584194637) (lf 16107405424) (lf 846776247694688404))) (node (node (lf 2617434119) (lf 117111747322053) (lf 17114783927) (lf 1597632)) (node (lf 319523) (lf 132505178595529) (lf 3309861) (lf 15772450916)) (node (lf 11611185293) (lf 106993846205060452603936802) (lf 3482023) (lf 11611185293)) (node (lf 1107986125593821334) (lf 69826438291535) (lf 14227767331) (lf 1107986125593821334))) (node (node (lf 10134659219) (lf 127008023060679) (lf 17114816731) (lf 14362001475)) (node (lf 125905424130181) (lf 1744981) (lf 3359031) (lf 125905424130181)) (node (lf 1450033) (lf 1892455) (lf 3473789) (lf 1450033)) (node (lf 106115557187765) (lf 13577312605488510992464) (lf 16644333688) (lf 106115557187765))) (node (node (lf 117108525670533) (lf 1925325) (lf 9445881521099734106302) (lf 15302459492)) (node (lf 127004935774343) (lf 15101255881) (lf 3244363) (lf 127004935774343)) (node (lf 3959857203) (lf 66527500755045) (lf 15436218470) (lf 3959857203)) (node (lf 106115691405495) (lf 1007667) (lf 16107503728) (lf 106115691405495))))) (node (node (node (node (lf 1106053) (lf 140200551866551) (lf 2023669) (lf 12080144436)) (node (lf 3691175955) (lf 1925339) (lf 141304358969569) (lf 16644636792)) (node (lf 8486322024707295297670) (lf 16711852233) (lf 3391829) (lf 8486322024707295297670)) (node (lf 12550840499) (lf 893035) (lf 12080873524) (lf 12550840499))) (node (node (lf 11074084997) (lf 811075) (lf 16712114357) (lf 13423263798)) (node (lf 102814874558611) (lf 7449731143) (lf 3326211) (lf 131955757547606)) (node (lf 1925307) (lf 69825364418639) (lf 3457381) (lf 1925307)) (node (lf 1098981675319459988) (lf 132507057823949) (lf 12080021539) (lf 1098981675319459988))) (node (node (lf 13355786375) (lf 125907840311429) (lf 25233924200) (lf 15302393956)) (node (lf 1466531) (lf 132506252353737) (lf 3326247) (lf 131956831289446)) (node (lf 4228259887) (lf 59930430971973) (lf 3408249) (lf 4228259887)) (node (lf 4228341811) (lf 132507192058063) (lf 1835171) (lf 4228341811))) (node (node (lf 14161207443) (lf 7896134315035445444742) (lf 25502367804) (lf 15436636262)) (node (lf 8412490009117514285188) (lf 117112149942421) (lf 3178813) (lf 8412490009117514285188)) (node (lf 106114751766697) (lf 13208364209916567371846) (lf 3408255) (lf 106114751766697)) (node (lf 106115557073053) (lf 132507192107185) (lf 1573032) (lf 106115557073053)))) (node (node (node (lf 1204359) (lf 1144019321196298414) (lf 2007219) (lf 117659824472116)) (node (lf 3691175943) (lf 7315529805) (lf 141304358772929) (lf 125358553464916)) (node (lf 792726454291169416) (lf 136353804878024) (lf 3539285) (lf 792726454291169416)) (node (lf 1482805) (lf 1941739) (lf 1638556) (lf 1482805))) (node (node (lf 11074183301) (lf 1859779) (lf 1117027413064843444) (lf 125356540198966)) (node (lf 990895282651873420) (lf 100949364644900102929432590) (lf 3514795) (lf 15436873830)) (node (lf 4094009381) (lf 140202833862875) (lf 3211625) (lf 4094009381)) (node (lf 1396146124410372118) (lf 1067481769849749676) (lf 1572899) (lf 1396146124410372118))) (node (node (lf 1122313) (lf 8412670172895966150788) (lf 25233924200) (lf 16107700336)) (node (lf 10773132750418740527108) (lf 6107603027) (lf 3309867) (lf 16643981419)) (node (lf 7449600047) (lf 13134550210374361710628) (lf 3539321) (lf 7449600047)) (node (lf 12819325083) (lf 140203773452495) (lf 15436374118) (lf 12819325083))) (node (node (lf 3556941829) (lf 14027399305) (lf 1720444884832075838) (lf 16107724912)) (node (lf 56628540137479) (lf 1540282755446358038) (lf 3227973) (lf 56628540137479)) (node (lf 132504104607917) (lf 1108016365720846534) (lf 1179683) (lf 132504104607917)) (node (lf 4228341815) (lf 1153054011731837136) (lf 14228455508) (lf 4228341815)))) (node (node (node (lf 1597587) (lf 140750441922748) (lf 2023603) (lf 12080472116)) (node (lf 5838921751) (lf 13758931085) (lf 141303419248833) (lf 131955623329876)) (node (lf 10994736881380318609442) (lf 121510733455517) (lf 3473751) (lf 10994736881380318609442)) (node (lf 1387137825643986964) (lf 1941613) (lf 15302099044) (lf 1387137825643986964))) (node (node (lf 1105927) (lf 55531042021381) (lf 16712130743) (lf 136351656640566)) (node (lf 778303) (lf 13893165199) (lf 3522841) (lf 16644833400)) (node (lf 12685025453) (lf 17248821469) (lf 3375473) (lf 12685025453)) (node (lf 855784546461073558) (lf 62129856897071) (lf 1597603) (lf 855784546461073558))) (node (node (lf 110512261177481) (lf 12027736546106338197510) (lf 1007675) (lf 1638595)) (node (lf 125905692598437) (lf 14295916691) (lf 3391797) (lf 136355548954736)) (node (lf 12819226791) (lf 1099004218327990436) (lf 3391869) (lf 12819226791)) (node (lf 4094124085) (lf 9372026984762365821102) (lf 16107044899) (lf 4094124085))) (node (node (lf 117108525670547) (lf 12175328519692063703106) (lf 141304358887615) (lf 14228717652)) (node (lf 127005338443943) (lf 9076798001593970114710) (lf 3342663) (lf 127005338443943)) (node (lf 8855301943827497320592) (lf 1108016365720617126) (lf 1638544) (lf 8855301943827497320592)) (node (lf 69823216672815) (lf 1153054011597390000) (lf 15436415078) (lf 69823216672815)))) (node (node (node (lf 2483200005) (lf 1597507) (lf 1859763) (lf 139650057355316)) (node (lf 117659959222418) (lf 5436465223) (lf 3195139) (lf 125358687682646)) (node (lf 1925293) (lf 1826911) (lf 3514795) (lf 1925293)) (node (lf 1098981675319574692) (lf 7584194605) (lf 16644276344) (lf 1098981675319574692))) (node (node (lf 4764917767) (lf 125907840344261) (lf 16577781975) (lf 1638592)) (node (lf 417827) (lf 114912858284177) (lf 3162407) (lf 131956697071716)) (node (lf 15906218149) (lf 15504023779) (lf 3359091) (lf 15906218149)) (node (lf 1107989974220062870) (lf 69826438291503) (lf 14228414548) (lf 1107989974220062870))) (node (node (lf 10403094675) (lf 118210990497927) (lf 17114816699) (lf 14362894422)) (node (lf 125906229502117) (lf 186922681647172) (lf 3408183) (lf 125906229502117)) (node (lf 106114751783081) (lf 61029942616135) (lf 3506557) (lf 106114751783081)) (node (lf 106115557187741) (lf 13577312605488510992432) (lf 17046683683) (lf 106115557187741))) (node (node (lf 117110136348821) (lf 1695939) (lf 9445881521099733975230) (lf 15436677222)) (node (lf 127005875364007) (lf 16711950551) (lf 3293515) (lf 127005875364007)) (node (lf 3959873587) (lf 66528037642343) (lf 1925264) (lf 3959873587)) (node (lf 140200686117051) (lf 811091) (lf 16644374648) (lf 140200686117051))))) (node (node (node (node (lf 1204357) (lf 140200551833775) (lf 2056437) (lf 13087703092)) (node (lf 5838659603) (lf 1053962173398220994) (lf 141304358969537) (lf 17047289982)) (node (lf 97318121824421) (lf 16711950537) (lf 3424597) (lf 97318121824421)) (node (lf 12148170899) (lf 909419) (lf 12215091254) (lf 12148170899))) (node (node (lf 13221568645) (lf 1614019) (lf 16443547861) (lf 116560447045686)) (node (lf 119859250946194) (lf 5302181903) (lf 3350935) (lf 136353804124246)) (node (lf 1053944579064430754) (lf 6376054863) (lf 3539301) (lf 1053944579064430754)) (node (lf 1499191) (lf 132507057823917) (lf 12080930868) (lf 1499191))) (node (node (lf 11208417415) (lf 125908377182341) (lf 25233924200) (lf 15436611686)) (node (lf 1859747) (lf 132505178546321) (lf 3162411) (lf 136354877866086)) (node (lf 7449485359) (lf 59930162274341) (lf 3424633) (lf 7449485359)) (node (lf 12819341499) (lf 132507192058031) (lf 15301640227) (lf 12819341499))) (node (node (lf 1220629) (lf 110514274869385) (lf 25502253116) (lf 1925187)) (node (lf 8412526040113556504708) (lf 9003002017000365523092) (lf 3350935) (lf 8412526040113556504708)) (node (lf 97318390276241) (lf 13208364209916567371814) (lf 3441023) (lf 97318390276241)) (node (lf 103915996946589) (lf 141303419363505) (lf 1376323) (lf 103915996946589)))) (node (node (node (lf 1335431) (lf 141300197744817) (lf 2056439) (lf 15033860148)) (node (lf 5838659591) (lf 7315497029) (lf 141303956250849) (lf 126458065109076)) (node (lf 92919873962120) (lf 136354475966664) (lf 3359063) (lf 92919873962120)) (node (lf 33538661720085) (lf 1958123) (lf 14228357204) (lf 33538661720085))) (node (node (lf 13221666949) (lf 1613893) (lf 17114800375) (lf 126456051843126)) (node (lf 990895282651824268) (lf 14027448519) (lf 3547567) (lf 1835115)) (node (lf 7315234853) (lf 140202833862871) (lf 3309933) (lf 7315234853)) (node (lf 1396149973036613654) (lf 1957999) (lf 1573027) (lf 1396149973036613654))) (node (node (lf 145136138895364) (lf 1630279) (lf 140754200477940) (lf 16644571256)) (node (lf 10773348923200854310916) (lf 6107619411) (lf 3326251) (lf 16644923512)) (node (lf 11879702695) (lf 1099008066820260036) (lf 3187075) (lf 11879702695)) (node (lf 16845889723) (lf 140203773452463) (lf 1925155) (lf 16845889723))) (node (node (lf 5704425477) (lf 936859236700815496) (lf 1720444884831944766) (lf 16643981379)) (node (lf 10846928735012479320070) (lf 1540278906820018198) (lf 3293509) (lf 10846928735012479320070)) (node (lf 106114751733905) (lf 1108016365720846502) (lf 1335440) (lf 106114751733905)) (node (lf 69823216705591) (lf 1153054011731837104) (lf 14362673238) (lf 69823216705591)))) (node (node (node (lf 873787397950718084) (lf 1153027620231151792) (lf 2056419) (lf 15772057652)) (node (lf 118209782145171) (lf 15906611405) (lf 1157564758318907584) (lf 136353669906516)) (node (lf 1433773) (lf 123709890863261) (lf 3490135) (lf 1433773)) (node (lf 103915996881045) (lf 7584194661) (lf 15436316774) (lf 103915996881045))) (node (node (lf 2617319431) (lf 11953868503918561476612) (lf 17114783975) (lf 139650191573046)) (node (lf 1335331) (lf 16040845519) (lf 3178789) (lf 17047486590)) (node (lf 15906250925) (lf 1153045214564942032) (lf 3408241) (lf 15906250925)) (node (lf 1107989974220161190) (lf 69826572574799) (lf 1638435) (lf 1107989974220161190))) (node (node (lf 900799099506311300) (lf 127007486189767) (lf 8523833435) (lf 14227767363)) (node (lf 99517145063557) (lf 14698602707) (lf 3506485) (lf 139654083887216)) (node (lf 16040452263) (lf 9003074083391570215076) (lf 3416479) (lf 16040452263)) (node (lf 4094074925) (lf 9372022478413690945710) (lf 16107462768) (lf 4094074925))) (node (node (lf 117110136283283) (lf 1695949) (lf 140204578824383) (lf 14362935382)) (node (lf 100616656707719) (lf 15101255893) (lf 3162443) (lf 100616656707719)) (node (lf 1466419) (lf 9076870067985174806694) (lf 14362476630) (lf 1466419)) (node (lf 8523341879) (lf 1007715) (lf 1376363) (lf 8523341879)))) (node (node (node (lf 4630683653) (lf 565315) (lf 1728691) (lf 12886392886)) (node (lf 117659959222406) (lf 6376005711) (lf 3227907) (lf 126458199326806)) (node (lf 1433763) (lf 69825364451415) (lf 3228003) (lf 1433763)) (node (lf 1098981675319574676) (lf 7315693645) (lf 17046929534) (lf 1098981675319574676))) (node (node (lf 4765048839) (lf 125908377215173) (lf 16577781943) (lf 14228652116)) (node (lf 811043) (lf 132506252353743) (lf 3211559) (lf 136354743648356)) (node (lf 15906349229) (lf 8634112179769926238370) (lf 3391859) (lf 15906349229)) (node (lf 9076653868811560468630) (lf 110620845065368920025317422) (lf 14362001443) (lf 9076653868811560468630))) (node (node (lf 14161191059) (lf 127007083520135) (lf 16846119099) (lf 1835075)) (node (lf 125905692565637) (lf 186922681647124) (lf 3424567) (lf 125905692565637)) (node (lf 132503030849705) (lf 57731273252903) (lf 3539325) (lf 132503030849705)) (node (lf 103916399665309) (lf 13577312604388730732592) (lf 17046986878) (lf 103916399665309))) (node (node (lf 117110136283269) (lf 1794255) (lf 9445881521099197104318) (lf 1638507)) (node (lf 127005875298439) (lf 16711868617) (lf 3342667) (lf 127005875298439)) (node (lf 3691405331) (lf 66528037642341) (lf 1277987) (lf 3691405331)) (node (lf 106115691372719) (lf 811059) (lf 17047027838) (lf 106115691372719))))) (node (node (node (node (lf 1335429) (lf 864796144299327662) (lf 2007267) (lf 13423247412)) (node (lf 450583) (lf 1679437) (lf 141304358904033) (lf 117661971955796)) (node (lf 792726454291169416) (lf 123159665344712) (lf 3473749) (lf 792726454291169416)) (node (lf 12550856883) (lf 876643) (lf 1573020) (lf 12550856883))) (node (node (lf 11074117765) (lf 1630403) (lf 16443547829) (lf 117659958689846)) (node (lf 846763051944411276) (lf 7449862223) (lf 3416479) (lf 139652339056726)) (node (lf 4094042157) (lf 8523604055) (lf 3359079) (lf 4094042157)) (node (lf 1396149973036711974) (lf 132507057627309) (lf 12214255651) (lf 1396149973036711974))) (node (node (lf 13355901063) (lf 7822338331541218279556) (lf 3080313) (lf 1572971)) (node (lf 1351717) (lf 132506252353681) (lf 3195179) (lf 139653412798566)) (node (lf 4228243495) (lf 13134568226422340206660) (lf 3449251) (lf 4228243495)) (node (lf 12685107355) (lf 140203907735759) (lf 15302156388) (lf 12685107355))) (node (node (lf 3556941843) (lf 13490512009) (lf 2089087) (lf 1597547)) (node (lf 1368103) (lf 1761367) (lf 3178821) (lf 1368103)) (node (lf 132503030833321) (lf 13208337187768711561254) (lf 3506559) (lf 132503030833321)) (node (lf 864795044787617948) (lf 132507057660081) (lf 1597608) (lf 864795044787617948)))) (node (node (node (lf 1597575) (lf 106115624304816) (lf 2023651) (lf 125356405981236)) (node (lf 5838921751) (lf 15906513101) (lf 141303956250817) (lf 14227955796)) (node (lf 96768366002312) (lf 1794139) (lf 3408215) (lf 96768366002312)) (node (lf 1387141674136125476) (lf 1925347) (lf 14362574934) (lf 1387141674136125476))) (node (node (lf 13221798021) (lf 55531042086981) (lf 16712130791) (lf 15772074038)) (node (lf 516119) (lf 16040730831) (lf 3383707) (lf 1925344)) (node (lf 7315365933) (lf 140202699612375) (lf 3211631) (lf 7315365933)) (node (lf 105015642742935) (lf 69826572574823) (lf 1597475) (lf 105015642742935))) (node (node (lf 110512261111943) (lf 56630687948871) (lf 1040507) (lf 17047224446)) (node (lf 99517413531813) (lf 5839151123) (lf 3227955) (lf 17046683755)) (node (lf 12819243183) (lf 1099008066820260004) (lf 3219847) (lf 12819243183)) (node (lf 9224227824150620029082) (lf 131407143362735) (lf 1335403) (lf 9224227824150620029082))) (node (node (lf 5704687637) (lf 745549) (lf 1720444884026638398) (lf 16644595832)) (node (lf 10847144907794593103878) (lf 1540282755446259734) (lf 3211591) (lf 10847144907794593103878)) (node (lf 132504104607913) (lf 1071983720075411622) (lf 1573008) (lf 132504104607913)) (node (lf 8523341883) (lf 1085498367919390896) (lf 1835176) (lf 8523341883)))) (node (node (node (lf 2483101701) (lf 140750441922736) (lf 2056371) (lf 131953475846196)) (node (lf 118209782145159) (lf 15906480269) (lf 3162371) (lf 139652204838996)) (node (lf 1417379) (lf 121510330736797) (lf 3539287) (lf 1417379)) (node (lf 134702322458773) (lf 62129722662957) (lf 1925276) (lf 134702322458773))) (node (node (lf 4764803079) (lf 11953940561512599404548) (lf 17114783959) (lf 1572931)) (node (lf 303139) (lf 16040714383) (lf 3227941) (lf 126459138850916)) (node (lf 12684992677) (lf 6913040483) (lf 3457393) (lf 12684992677)) (node (lf 1107989974220161174) (lf 69826572574767) (lf 1638563) (lf 1107989974220161174))) (node (node (lf 936845489248256140) (lf 113812943986823) (lf 8523833403) (lf 14228676692)) (node (lf 125906229469349) (lf 8043744303020015894674) (lf 3522869) (lf 139654620758136)) (node (lf 16040583343) (lf 1099008066820014244) (lf 3441021) (lf 16040583343)) (node (lf 1423171021246464044) (lf 1974385) (lf 16643981347) (lf 1423171021246464044))) (node (node (lf 99516339626117) (lf 1679555) (lf 9445881521099734106334) (lf 1835208)) (node (lf 127005875314855) (lf 14430150857) (lf 3195211) (lf 127005875314855)) (node (lf 3691421747) (lf 62129454243941) (lf 1835152) (lf 3691421747)) (node (lf 8523341871) (lf 1007699) (lf 1925288) (lf 8523341871)))) (node (node (node (lf 4630814725) (lf 581699) (lf 9224480056518695862450) (lf 12214362166)) (node (lf 188437) (lf 7449747535) (lf 3252619) (lf 14362173526)) (node (lf 1925295) (lf 6376087639) (lf 3375461) (lf 1925295)) (node (lf 1098977826827436180) (lf 7315693613) (lf 1376291) (lf 1098977826827436180))) (node (node (lf 10134560903) (lf 125907571875973) (lf 16577650871) (lf 14362869846)) (node (lf 1351843) (lf 132505178579145) (lf 3227943) (lf 139653278580836)) (node (lf 15906218125) (lf 1876069) (lf 3252619) (lf 15906218125)) (node (lf 4228358203) (lf 110621361578709332567638062) (lf 14362632278) (lf 4228358203))) (node (node (lf 10403111059) (lf 127008023109831) (lf 25502367852) (lf 1835203)) (node (lf 125906229436549) (lf 1531270608053633044) (lf 3506487) (lf 125906229436549)) (node (lf 106114751783057) (lf 56631493189671) (lf 3359103) (lf 106114751783057)) (node (lf 106115557138605) (lf 141303419363565) (lf 12080971828) (lf 106115557138605))) (node (node (lf 954848892909928580) (lf 1925327) (lf 9445881518900173848766) (lf 1925320)) (node (lf 6715398561535624495238) (lf 15101239497) (lf 3359055) (lf 6715398561535624495238)) (node (lf 92484965266054652776169490) (lf 1621357445551800420) (lf 1335452) (lf 92484965266054652776169490)) (node (lf 140200686117047) (lf 679987) (lf 100067638165556) (lf 140200686117047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6ce0d984130375 0x6660cc840b0345 0x6620d1c181036d 0x11b20ddc07701aa) (w 0x1b6e0fa86d9889e 0xb6a36ec2c905d5 0x49236fc45f07ee 0x11b20fdc1fb0402)) (q (w 0x155429046e187ee 0x5dc03781908dc7 0x1b9e2b0850c8dcb 0x154a26cc56109b1) (w 0x101c1ab46e98aaa 0x12d4066435186a2 0xd5e00084970932 0x1bae209841b06d9))) (q (q (w 0x292376c3af08d5 0x29605480ad038e 0x2a623683f90351 0x12a4255856509be) (w 0xbaa056c5110a2a 0x5dc0d441c787fe 0xb72377c0930957 0x15842af46f18592)) (q (w 0x1bd604982ec8de7 0x24c19380ad05d5 0x100c0ce46f78592 0x14d637485348df3) (w 0x150237dc33706c5 0x111c37ec55f0ac2 0x14342b085008dff 0x12bc29d84008a1b)))) (q (q (q (w 0x14ee2a784f6895f 0x111a380c5550a05 0x11a2254c4a90a8a 0x151c2824703889e) (w 0x1c161fb84688a0b 0x150c223470785d2 0x140c385c4a70e13 0xb24387c2df0e1b)) (q (w 0x35c35c81248e23 0x1aa2389c0bf019e 0x33c092471586f2 0x1c660b181248e2f) (w 0x64c385c70b09a5 0x5bc10c471b82ee 0x1c7e0bb81928e3b 0x13ea299c5610a65))) (q (q (w 0x44c13984cb0a32 0x1c8e07a81b88e43 0x1c9634184230c0d 0x1d4393c1850339) (w 0xa9415487068e53 0xaa60b78210854b 0x66212dc25b0029 0x12942664707819e)) (q (w 0x15542a144cd8226 0x10e40db472b89a6 0x1cbe1d7846e8e5b 0x672398c40b0371) (w 0x4c409247338302 0x134e2aa84d28e6b 0x19be2ec866f0029 0xb7c29185390a0d))))) (q (q (q (q (w 0x10f41b945078696 0x3c40d9473781ee 0x80e10181248e73 0x96a284c51b0a11) (w 0x5bc088425b844e 0x2fc060810c8e77 0x1cfe38085428e7b 0x44a293c5610a4d)) (q (w 0x14cc2af44cb8996 0x3e4087453388d6 0x58c06781108abf 0x1d0e0b782168e83) (w 0xfb23a2c6e105d5 0x43a3a3c1110276 0x151c2ab474982de 0x1d361ca84648e97))) (q (q (w 0x107a3a7c23d06a5 0x14ec297445d88ba 0x14ee1de852f84e6 0x1372288c5470a21) (w 0xea226ec5650a8e 0x151e1a683530276 0x63a38bc717033d 0x14fc27c475182ee)) (q (w 0x1d561fa83488ea7 0x69a3abc181033d 0x129425141a782ee 0xb6c1fd83468947) (w 0x129625385030a42 0xd32290c187083d 0x146c28a4759845a 0x1c9a26fc4df0a2b)))) (q (q (q (w 0x61c092451b80e2 0x1d6e227845e8e4f 0x11323aec4230899 0x113c231475f885e) (w 0x1d8e0fc82128ec3 0x18c23b2c1d10429 0xa123b3c62b072a 0xfc41f682ad074e)) (q (w 0x4d41f54769844e 0xfac1d5876b87e2 0x1dbe22d81248edb 0x5dc17784df0355) (w 0xe6c23044df811e 0x12ce25684b28ee3 0x155a3b9c4210899 0x117c17085058a0a))) (q (q (w 0xd3c1a98393045a 0x118c1fb82dc8eeb 0x127c24e80008eef 0x127e210834c893b) (w 0x1de60c983ff05b9 0xfb41f8828f0755 0x19e41ca86808ef7 0x117616a845c8efb)) (q (w 0x6da3bfc28d08bd 0x1e0606080fb0e4e 0xb823c1c06f0bfd 0x6040cd478580ca) (w 0x138625684e08f0f 0x17e23c4c0f30249 0x1bc38f478b872a 0x12b625684d68f1b)))))) (q (q (q (q (q (w 0x1e1a26bc39308bd 0x1324089478f81b6 0x117c28282dc8993 0xb741fb845e8a0b) (w 0x1e4e1fa83468f23 0x49227cc4f904e5 0x774092479583b2 0x19242c381dd83ca)) (q (w 0x105c0e487168f2f 0x14e429b47178722 0x1e66015819c8a6f 0x64a3cdc1370339) (w 0x1bc2c1479d80de 0x129c28182e08b07 0x1e7e04381ac8a07 0x125e24c84970001))) (q (q (w 0x11e224cc1f50f3d 0xe443b7479f83fe 0x2dc05d879c8edf 0x1e8e04381aa8f43) (w 0x6aa3d2c1770355 0xd4a3d3c2ed07fe 0x154c22f47a9848a 0x154e1ca84a7894e)) (q (w 0x117a37bc1f50ded 0x75423047ab872a 0x77c3ca47ad8736 0x1ebe09b81e68f2b) (w 0x1ad23d8c3050bdd 0xd3a3d9c685060a 0xd223dac3530522 0xa3c1f647b787fa)))) (q (q (q (w 0x14cc1ed428f87e2 0x4400680988a67 0xbb41fd83628f73 0x84c0af87948f77) (w 0x5a40fd47bd842e 0x11a23dfc2130432 0x123422647c1875e 0x46410447c3885e)) (q (w 0xc04c47c5822a 0xf3409247c7800a 0x54409981708f93 0x1e1a3e5c2170426) (w 0x11ea3ccc1810f32 0x1f3621f81ff065a 0x143636e850d05b9 0x1f3e0ed81e30249))) (q (q (w 0x6e2274c54f09d1 0x6623e8c0470092 0xac41e947d3818e 0xee41dd87208fab) (w 0x1f6619d836c8faf 0x1b6a3edc0e706c9 0x58410b46db864e 0x8640fe87ce8fbb)) (q (w 0x1f3c3b147df842e 0x1f7c0b58161024a 0x14a629c85288ec7 0xdd23f0c39508c1) (w 0x14e429147e3849a 0x6740e287ae8a47 0x53410b4539833e 0x7f40b581248f5f))))) (q (q (q (q (w 0x1f96109821903f2 0x15123f3c0fb0369 0x1d2e23185458e96 0x15023f4c44f0886) (w 0x1bf422147eb8dce 0x110c3f582ea8dfb 0x7e409247ed8592 0x10e40ff81b48fdf)) (q (w 0x1fce37e86d88fe3 0x1fd601080230331 0xb723e6c48b0f99 0x1fde221873f8e7e) (w 0xdc239ac14f0e69 0x106c0cd47f98086 0x106c0cf47fb880e 0xb0c1f847fd880e))) (q (q (w 0x128e25180008fff 0x110a400c43506d9 0x7a410948038a8a 0x5843ca480583a2) (w 0x7f43d781b4900f 0x1014201879e9013 0x203607e81b89017 0x86410b81fd0f29)) (q (w 0x8260e28208901f 0x67a101c2050405 0x6d2408c42701be 0x54c0dc481382aa) (w 0xd9240ac1810346 0x10f43f34817866e 0x206621e81a28fcf 0x8260d188150411)))) (q (q (q (w 0x110a3cdc79b033d 0x7443e9481b8a86 0x20760e4841e8fa7 0xd9a40fc1e90369) (w 0x8240ce4821866e 0x10e40d142098302 0x1dbc23c482383fe 0x209e02e841e904b)) (q (w 0x26e04e800b0135 0x2c04ec00300fd 0x20ae02281b49053 0xdaa416c41708f1) (w 0xb24286482f8676 0x11ec1e4876e8a1b 0x1d4c275483188fe 0xe64275c23704e6))) (q (q (w 0x201c3f24753872a 0x5ac10c4807901e 0x103423f480f83be 0xc9c36c447d88fa) (w 0x9c09c80e288ff 0xe341ea40e3817e 0xf461c683d087ab 0x98a19ec22b0679)) (q (w 0x8a416b4263844e 0x92e112824a85af 0x922123c225048d 0x30407f4249844a) (w 0x40e060810281ff 0xf4a080c0c10201 0xe2c1d443d3871a 0xeae1c583aa8753))))))) (q (q (q (q (q (q (w 0x392070c0bf01c1 0x108c3c340e5817e 0x20d621981a29067 0x1d723abc4230ead) (w 0x2fc39a48378866 0x1f561c687d48e6b 0x1be21d0c3830741 0x2e407646f98826)) (q (w 0x3be05c80ee81db 0x8da0bfc0bb02fd 0x87c1294237843a 0x32e05b80ca84a7) (w 0x8d21dfc385077d 0xe141de4235843a 0xce61c38338877b 0x157a066c0b70199))) (q (q (w 0x16b43cb455f809e 0x1d3e212874e8f2f 0x1d1a3d4c4250f51 0x10f43c0474782ce) (w 0x1da608d87688f03 0xa9238bc4050e2d 0xe0c3a942a58646 0x1f5e1c287d68ea7)) (q (w 0x21abc0b706ad 0x126c00044a18942 0x126e26281128003 0x5fa089c4c70225) (w 0x13d4139417f899e 0x131e27b8272898b 0x9ca267c4fb04e5 0x13fc155427389fa)))) (q (q (q (w 0xce628e83388557 0xaaa200c53d0801 0x155420042ab8ac2 0x12ee2a684ba8803) (w 0x131224dc54d0935 0x153c00044c58a9a 0x44e2a781128003 0x12da263c54f098d)) (q (w 0x14fc25f44b78a7e 0x13c629f84f0897f 0xce20bfc53f02fd 0x146427643398a7e) (w 0x128628c84a089db 0x130a267c519099d 0x9ec00a44c389ca 0x8a6114801484f7))) (q (q (w 0x52112c2250029 0x199c00a44e58b5e 0x86e10d801489eb 0x52113c2270029) (w 0x9dc00a422b8456 0xa06140801484ef 0x5227bc5e70029 0x194c00a44fb8cc2)) (q (w 0x13fe32b801489fb 0x5228cc6390029 0x19ac00a451d8ce2 0x14fe32d80148a7b) (w 0x522a6c6210029 0x197c00a454f8cc6 0x158630280148aab 0x522b8c5710029))))) (q (q (q (q (w 0x4c14240158b12 0x16262d982848027 0xa12004c0090509 0x17442c4400f801e) (w 0xcf6062833c850b 0x13d2272c0b509c9 0x16c410d44f58b9e 0x8ae062822a8437)) (q (w 0xce22c4c4230f31 0x168427b4339817a 0x13ee2e384fa89ef 0x13fa27ec5b709f9) (w 0x16b428c44ff8b76 0x14762ee851c8a33 0x14fa29ec5d50a79 0x16a42a6453f8b7e))) (q (q (w 0x153e2e5854e8a9b 0x15822d4c5c30aa9 0x15b42b845618b4a 0x562bf80148adb) (w 0x1d4a2b8c7810365 0xe4c1aa45af843a 0x4c337435588ca 0x16c63668009001e)) (q (w 0x3dc2d9c43d06e1 0x179e27081a88b9f 0x14e40da46058ad2 0x1b6c25385628a73) (w 0x642253c395089e 0x158e0bb84450e56 0x188606b8185033d 0x133a31cc2030e59)))) (q (q (q (w 0x67a329c325063e 0xdf436a465781aa 0xdf4318465b8d7e 0xdf433c465f8c56) (w 0xde41be86c28cc3 0x199e07b836c8cc7 0x19ae21c833b0782 0x84c0af81690fdd)) (q (w 0xac0cd41698432 0x19c627382348057 0x1ba41a483f508bd 0x1edc0d446db8dc6) (w 0x1276041849c8e57 0x2a2396c1e9041d 0xb82054c1f5010e 0x5f40d44753851a))) (q (q (w 0x7c170417d8106 0x1e661ff81a88f03 0x14623dbc3af06c5 0x1fbe004800f0026) (w 0x1b44004800f0a39 0x20ee0f7846c9073 0x2dc05e83490b89 0x1276045849c816f)) (q (w 0x1f8241ec0870351 0x138c0eb483f889e 0x138e1ca86da83af 0x118a420c4c503ad) (w 0x514235484388a6 0x87416d41438286 0x5fc26448458442 0x77c418417f8386)))))) (q (q (q (q (q (w 0x70e24481ff0422 0x1292423c12708c9 0xd9a252c39d045e 0x148c2a443678076) (w 0xcdc22483491093 0xe601c83669097 0xd1a1b3c3c107e1 0xe14234484d866e)) (q (w 0x9641b5484f8712 0x214e162826c90a3 0x13ea42ac02f0449 0x215e0048013001e) (w 0x2152094c129108d 0x19243f74847817e 0x215622b846a8fdf 0x1b7a42cc5290a91))) (q (q (w 0xef2145c2890516 0x3ec1b6485b8a62 0x5ac418485d878a 0x122421c81ff0386) (w 0x24007853e8387 0x1d8242fc6a10026 0xb2c16d486183a2 0x12240fd883090c7)) (q (w 0x5840fd882490cb 0x1cca412c48902d6 0x219e21481e100f6 0x20e636880131071) (w 0x21a60b581610249 0x21ae06180bf0335 0x5603d807d0029 0x21aa436c1e10331)))) (q (q (q (w 0x117a437c57f03c2 0x1d400a487188a2 0xdac0aa80fe802b 0xe3c19e487386e2) (w 0xae015819c867b 0xf4a3b6c3c70ed9 0x211432a42af855e 0x8dc276852c90eb)) (q (w 0x4bc00e83a18742 0x8bc36f44ed85ba 0x14b63748701073a 0x127436fc0eb0355) (w 0x127626584c90942 0x32a43bc0f10369 0x3540884879825a 0x8cc03682e090f7))) (q (q (w 0xe5422785328467 0x21f616487f68a67 0x206a406c43d1019 0xf04412481b8dc6) (w 0x1043fc4825886a 0x21fe1d183f28ff3 0x22062f8837d0bf1 0x220e40781fb0425)) (q (w 0xd4a442c0930db9 0x139c11b48878ffa 0xdec2fc4889892e 0xd3a445c5f30bf3) (w 0xd3a446c3a501b6 0xcec24f488f8676 0x204e0ab8812893f 0x20d2448c2fd0bd1))))) (q (q (q (q (w 0x20ae0c084331056 0xb72449c2b507a1 0xa94155489580de 0x11ec409876e854b) (w 0x1b6a155c20308fa 0x151422f4897818e 0x1eea2a2c44f0886 0x1cd23ddc6e70a4e)) (q (w 0x534080489983f2 0x14542b386d88203 0x226644c87869137 0x204244ec2c307e5) (w 0xddc1a4489f80ee 0x1bfc23548a1866e 0x1fac22348a3889e 0x88410f86f50fd7))) (q (q (w 0x1c3638682da914b 0x874110806f0e1d 0x84c0e587348e1f 0x1c0443a48a78432) (w 0x150243ac4470a86 0x22a60d4844709b2 0x1942455c1770321 0x1b9c37a48ad85fa)) (q (w 0x88410f88450a02 0x88410f86f4915f 0x22ce1e4847c9163 0x194245ac8a50cb1) (w 0x21241a348b785ee 0xb1c19a4849888a 0x22e63f582ec858f 0xf2c45dc25506d5)))) (q (q (q (w 0x35c0cc48bd886a 0x10d41e08476917f 0x214621d88509183 0x382310c4270c41) (w 0x229c0cc48c38276 0x23160b78108914f 0x194445a82f710e9 0x7a40d448b58c3e)) (q (w 0x12dc06648c7810e 0x145e2f38516896f 0xd422f3c33b0e9d 0x5dc41e48c9847a) (w 0x19b418186509197 0x22b43364651916a 0x672456c659116a 0x22bc45648b58846))) (q (q (w 0x187e30f86510caa 0x1384328c1f51195 0x23361238352915b 0x1f02467c23d0699) (w 0xfe445448d1889e 0x7d437f86d89153 0x234e1d788a28dff 0x85a46ac1e1117d)) (q (w 0xea246bc10902a6 0xcec1a9413f827e 0x236e0fa81a891b3 0xfc246ec13d0751) (w 0x31c1a848df8572 0xf9e1f3811091c3 0x10641a988c30699 0x3dc08648c38812)))))))) (q (q (q (q (q (q (q (w 0xefe0a483be91c7 0x67a472c0f70371 0x11da473c181084e 0x87c3db48e9865a) (w 0x4e407047b78446 0x1b9c04482ec91d7 0x87c11084470a82 0x239a45bc8b70cb2)) (q (w 0x22dc43a48e781ae 0x28e05181ce90eb 0x121c13a82bd0ed9 0x22de0e381aa8edb) (w 0x66a476c15107a5 0x1c62477c0d70306 0x10f40da471982b6 0x22e616488b891e3))) (q (q (w 0x1482479c43506d5 0x10d41b94521887a 0x7cc39048f58782 0xbc07048f783da) (w 0x23e619d85ce805f 0xbaa424c3951091 0x23ee16480890fd6 0x119225bc4b70991)) (q (w 0x134c0ea818f025a 0x105c40444d38dd2 0xcf40e688269013 0x3d407b812509ca) (w 0x6042e680b5019e 0x16d2413c4330846 0x226408748fd860a 0x1394415803f008a)))) (q (q (q (w 0x17342c4819d00b2 0x21da47fc4230302 0x23fc3ca890183fa 0x173405a85ab0b3e) (w 0x15f247fc4330302 0x10cc47f881503ba 0x209a481c0b50b9a 0x6740cd859f01ae)) (q (w 0x20540dc89030b12 0x108c0c088ff106a 0x1f432b48278866 0x25c39146578852) (w 0x23fe07a84e48e47 0x15f242cc85906c9 0x1dc2be490380e2 0x3d4481857d89ca))) (q (q (w 0x432481c1810372 0x16aa482c0d50042 0x43c0cb81951132 0x2414272803f021a) (w 0x65e02c85cd035e 0x65c0da80450af9 0x65e0c0890300b2 0x174c1d788590885)) (q (w 0x17142d5837902de 0xfc086810f01ae 0x1640d8890509ca 0x10e42ed80bd0172) (w 0x175c0cb843d0b92 0xb142b541af904e 0xebc2e9816f07de 0xd941c985b5075a))))) (q (q (q (q (w 0x15043718527016e 0x2f405c84430a86 0x35c05bc5c506f2 0x10e42ed88270bae) (w 0x2f60cb843d0b92 0x1e54272c1fd0e71 0x173405a80bd0336 0x6bc0cb84030302)) (q (w 0x17c04c40bd8b56 0x65e0da81cf01ea 0x68c0da805f11fd 0x33c09281f9039e) (w 0x664201840501aa 0x173405a8795033a 0x2d62d580bd0302 0x1fc42e480b70bb5))) (q (q (w 0x2d40fe80f111e2 0x60405e88e70b56 0xbaa05ac8270bae 0x3ec3ec40b78636) (w 0x2d605a859e817b 0x6aa0d7c70505d5 0x33c084456b811e 0x167e0a886ea8afb)) (q (w 0x91a26ec4dd08d5 0x1943ba45ab8522 0x10b4241844c8b8b 0x1736242875c8b93) (w 0x17022e9c8fd0b81 0x15aa2edc5b505f2 0x15ae223854b09c2 0x2d42d380bb0172)))) (q (q (q (w 0x176c2de85d30bae 0x109c0ec88ee816b 0x1e540fd87dc8173 0x1d0a05dc883101e) (w 0xac413145a783fe 0x8f417245db86da 0xbfc2e04705884a 0x1d0e1e388de8b83)) (q (w 0x17062dc85c10b69 0x6d23bac0d10221 0x142416e47d9830e 0x1bc26ac2c909aa) (w 0x168c3d080b50b46 0x1e822e0c5c1016a 0x10f405e47a18e16 0xbdc3d085b8817b))) (q (q (w 0x175c2e085bd0b6a 0x2d605a85a30ba6 0x4fa111c2230671 0x10b42e6413f852e) (w 0x168e1bc88208673 0x212a2dac43f0e45 0x9fc3b645b986f2 0x2ee24480ba8b7b)) (q (w 0x21222e0c15b11ad 0x10e415545cd86fa 0xdbc20783728557 0xdce05a888886df) (w 0x1132163c487058d 0x1b9c45b45d38866 0x6fc24e44d989b2 0x2d40d581a901d2)))))) (q (q (q (q (q (w 0xcd4161830a8baf 0x1db604780a08e47 0xbaa3d0c6b910ad 0xb5417947dd810a) (w 0x1dfc16d42d5886e 0x1d12410c6e90e02 0x209e049832703ea 0x1d561ca87550fc1)) (q (w 0x10d41ba838d0f91 0x24009856c8f93 0xcd22bdc57b001e 0x1fc2424c2c1062a) (w 0x1d2c223484b81ee 0x115418e84688e97 0x22419381ae88ab 0x22418f82ea90af))) (q (q (w 0x220e454846a90b3 0xb7a279c4f304a5 0x131c000806d0462 0x5f401e825309de) (w 0x1b9c37a80b3035a 0x150418f84e10e02 0x11243f6854b0a86 0x605a80890592)) (q (w 0x2d418e83230e41 0x101c20c82e48463 0x1f5e05a87d689df 0x128a24bc0b5092d) (w 0x2d425044a3816a 0x132e05a84ca8943 0x1322266c0b50999 0x2d424d44c9816a)))) (q (q (q (w 0x44e05a81128937 0x5fa390c0b50e41 0x2d424e417f816a 0x222605a88f6893b) (w 0x3ba05ac0b5096d 0x18b225bc4a10982 0x132a260c62b06f2 0x1bac0dc48998942)) (q (w 0x22de19d86669153 0x13602684970961 0x174c226842d0c69 0x132425f80ec8963) (w 0x2400785a881db 0x9ca25fc6af0026 0x1f3c10c48d78946 0x7cc26e81a691bf))) (q (q (w 0x4220d3c0e90776 0x1e2226ec10f0046 0x6c1ab47898182 0x8521abc18f0322) (w 0xd42477c13d026a 0xa741ec40dd81ba 0x150437983b508d2 0x1c9a1dac5490a6e)) (q (w 0x18e60d9863901e2 0xb92393c43d11c9 0xbaa03ec42900fa 0x19fa172c3270112) (w 0xdd2472c6af060a 0x1c043bc48f781ee 0x1de62a58543095a 0x233a47ec43d116d))))) (q (q (q (q (w 0x233e1c7838b084a 0x1bba021c04304c5 0x10f433348ff89c2 0x1ae4389834e8ccf) (w 0x13e427882529207 0x100c209802a84a7 0x13e622786ec89e3 0x282299c3af0a65)) (q (w 0xe6c39046ed80de 0x1a44467867e920b 0x5b42bd49078fda 0xa0c13f82790bee) (w 0x1b9c379882684f3 0x13ca13fc4470a82 0xb412342838946 0x138437387a689e7))) (q (q (w 0x23c223854b0a82 0x39c07b824d0c5e 0x2144350836d06d6 0xd322bdc38d071e) (w 0x1002017c34f005e 0x24417542238446 0x48c08f89028123 0x199a413c38f0716)) (q (w 0x1bd2333c38f071a 0x152c270808f0f32 0x98a3ccc5410dce 0x23da481c2fb060a) (w 0x23de1c7838d087a 0x120213cc2790c91 0x12061c68391065a 0x6d21cbc39701d9)))) (q (q (q (w 0x109c41349098302 0x6c06548278d72 0x4ac09783488037 0xe4421b88e89217) (w 0xddc29948e9871a 0x243620581b48a67 0x6f2487c425069d 0xfaa488c1e90102)) (q (w 0x22436e43eb890e 0x100c209819a9227 0x245e2668530922b 0x118248cc3b30e41) (w 0x71c302491b889e 0xe2c1c683ec8c0b 0x10e43cf491d84f2 0x12721c8c38d0722))) (q (q (w 0x1b223cfc06b00ce 0x124c357491d923a 0xd1a364c6c90c92 0x24721a3c34b10f2) (w 0x12e406546c98d92 0x120621b84808197 0x216042808d0945 0x23622981d308c1)) (q (w 0x1b341bd86670d81 0x21e62fb86c911ca 0xe4248ec1270e41 0x234436883918916) (w 0x150437986670d82 0x1abc2fb88790886 0x192447286cd0d92 0x1f041b786c08ccf))))))) (q (q (q (q (q (q (w 0xfdc07386c9071a 0x49c00f85d690f3 0x1f842e6834907b6 0x241c1b086b9072a) (w 0x1b443e486c106f6 0xfdc1fd82cf10f2 0xbac0e380e7049a 0x1bcc26c853705de)) (q (w 0x138437186e90dce 0x152c2a185410a92 0x199c317808f088e 0xe0409185d10236) (w 0x1b343648665071e 0x1bfc317411b91ca 0x1b4447286cd0cce 0x1a8435781e90902))) (q (q (w 0x122c10341278236 0x1b6436888e90902 0x47c22385410de6 0x46c35086af0246) (w 0x49c47286cd0cce 0xdec42886c08237 0x2394366838f071a 0x81e0e88770824f)) (q (w 0x1e9a1b0c3270da1 0xde0478037006a 0x93412888f70d81 0x1a403688b90946) (w 0x1b342fb8665013e 0x21c4139448191ca 0x1ae41508395094a 0x27c24088e71172)))) (q (q (q (w 0x17dc332838100ca 0x112c2a186e90236 0xb7447286cd0d92 0x1b3422585430e02) (w 0x27e35082c911ca 0x1c4c0f483950e55 0x7840cc820f018e 0x47c03285970c92)) (q (w 0x13842fb82790246 0x112c2a186e30a96 0x23c47286cd0d92 0x1a8404f862f10fa) (w 0x1d6a04fc8e50d9a 0x27c30a411f872a 0x1ae40638754813f 0x1ccc473819f03a2))) (q (q (w 0x1b8c36485f70302 0x81c10741238dd2 0x19941c081e91112 0x81e22786c904f2) (w 0x6b41db803d01dd 0x81c3cc84f91146 0x19941c082730986 0x138447286cd0d92)) (q (w 0x1bcc2a186e90a96 0x46c18e83230a82 0x48c03d8596840f 0xe6422f41238852) (w 0x1b2422782070903 0x81e04785430dd2 0x122c10c81e10b2d 0x18bc32482070da2))))) (q (q (q (q (w 0x150c35782790246 0x1a4447286cd0896 0x27e3508615013e 0x1abc08d839106c1) (w 0x1202091c6490d42 0x2222103c5430dd2 0xc8c18e82070f5a 0x46c3328381089e)) (q (w 0x1bbc2a186e90d92 0x11f213cc54b09c2 0x7a413c86d10916 0x1924091862f0dde) (w 0x1abc08d831b071a 0x1a84225854b09c2 0x27e04f88e50d9a 0x27c35782f90cfd))) (q (q (w 0x1c442018758813f 0x1a84348806f0af6 0x19fc30a8127119e 0xdf436086b9104e) (w 0xe3c1c5809f06f6 0x239436686c90bee 0x46e1648820813f 0xd42091c1e908fd)) (q (w 0xfd41b2412784ca 0x13ea132c3af0f82 0xbb213cc07700e2 0x21604284a304a2) (w 0xa2e145839907b9 0xba41b0c2a30e05 0x11443a543818646 0x161441185868717)))) (q (q (q (w 0x122c155438d8b3a 0x16441c6859d0f72 0x6040cc81e103be 0x2243f6438f813e) (w 0xf7638086f08723 0x1e2c36d44518a86 0x31c05388a70926 0xcfc0f0819901c6)) (q (w 0x1942c085ef013e 0x11242a185e310fa 0x16643dc81c281c7 0xe362c2838d0b3a) (w 0x17f419d843510e5 0xcc128831d0be6 0x17d42f2837309d6 0x1b4150824d0be2))) (q (q (w 0x1b7416482ed00d2 0x11242a086e70112 0x109c03281e10e66 0x16042f180e30be2) (w 0x37c27b437390fa 0x1c041b982da8903 0xdce22482c90a86 0x6a4261c3f91041)) (q (w 0x152c27082c90166 0x1b9c04486dd0a86 0x1ccc2f084490a82 0x17c4213806503c2) (w 0x21f42c085e301c6 0x22542ef40e386e6 0x11242a187010592 0x3f41b840e381c6)))))) (q (q (q (q (q (w 0x7f4060812486e7 0x27c0db81b903f2 0xe241c384ae89b3 0xa6c15183d8870f) (w 0x12be22b883a8537 0x115e22b81bf08d9 0x15ee1e0833b11e5 0x27c0ff85ad0405)) (q (w 0x9e01388ea8b2f 0x174606180c10369 0x10d419d83c106d9 0x10e40ff847a8baf) (w 0x17de19d834c8bcb 0x4920fdc09f03f5 0x27c2b84125813e 0x185604f877a8ae3))) (q (q (w 0x151a0eec09f03b9 0x27c3ca4547813e 0x192604f87ce8c5f 0x201a332c09f0fbd) (w 0x27c39a4667813e 0x80e04f82028cff 0x1ef2348c09f0fc9 0x27c00446a1813e)) (q (w 0x5a604f81688013 0x3a357c09f0f7d 0x27c009400f813e 0x1ae604f88648027) (w 0x2ea360c09f10d1 0x27c41240bb813e 0x1b3604f87628d93 0x1c62155c09f0555)))) (q (q (q (w 0x27c46f46d1813e 0x1bfe04f87888de3 0x172a04fc09f0c71 0x171c2ee85d50bae) (w 0x124c33346398182 0x1c6600485608e27 0x1192395c7f10a99 0x75a39ac6db0fa6)) (q (w 0x4c2a641d78936 0x3c2a7449b8012 0x9ca3aac0090026 0x2114034822f010a) (w 0xb2411982dd05b6 0x172c0e186c2810b 0x212a119c62d0c8a 0xf2431746c38302))) (q (q (w 0x1d8e063886c8eb3 0x1dc624584890d61 0x33c0ef84050f0d 0x1dee0c082ab0bca) (w 0x1dea39ac6e90e69 0x1c723c4c6310baa 0x1e241c6878b83c2 0x2121c6c2e70ee2)) (q (w 0x150c2a087010dce 0x18a436184430d56 0x208c3dc877a8d87 0x1b6c3b185848ef7) (w 0x110c43e854300ca 0x1b0c245877b0ece 0xcfc173838d07ae 0x214000438d81c6))))) (q (q (q (q (w 0x150c2a087010dce 0x662000c8af0892 0x1f6a042c0650f2e 0xb0c1f88109075a) (w 0x140429383370c76 0x23d2361c2c905ba 0x934361823301ee 0xb7428086e705da)) (q (w 0x4540678167010a 0xb2432584870556 0x21630e81810b5a 0x1194329812b0195) (w 0x1b437484a50db6 0xe54221887d0a86 0xe3431b8641010a 0x38c18d80890002))) (q (q (w 0x21618f83250316 0x18d42ee87130da9 0x1b6c063838e8197 0x110c43e854300ca) (w 0x431a80cb072a 0xc7c04286b50c9e 0x21618d82e7064a 0x1fda065c0c10fe1)) (q (w 0xaae300823380de 0x1922119c2330c35 0x11ec0ad84170196 0x7fc24582170426) (w 0x160c2ff860d0872 0x443e80cb80de 0xaac1198325063e 0xc6c16480e3010a)))) (q (q (q (w 0x110c39a85428003 0x1d641084085872a 0xe3e0ef81fa871b 0x84a252c2170432) (w 0x56c0b1862f03f6 0x7842cc44a5894a 0x18de03286bb117e 0x194e06b8427110d)) (q (w 0x19435488d50b21 0x51422981d68d87 0x46c23283d90252 0x13ac2d782890516) (w 0x14dc16d8845003a 0x150c2a487010dd2 0x4a60c582c90886 0x21bc0ef84130d71))) (q (q (w 0x35c21388bf033e 0x4a431b878b0b26 0xc6c192831f0916 0x4a607186c300ca) (w 0x1afc45f81e10b39 0x38c000812900ca 0x516078862e8253 0x2412094c12910f9)) (q (w 0x11940a08453051a 0x75e0e8864908c6 0xa26009800f0e31 0x212418886070e86) (w 0xb9c16c816f0e46 0x75a145c48b0636 0x7ea0ebc1d10716 0xc7e109821902c6))))))))) (q (q (q (q (q (q (q (q (w 0xa84145861703ae 0x1ba437382db0dea 0x122c2a185410e02 0x180c30685a50892) (w 0x11042c180cb00de 0x4a411980e30636 0xe941a740cb8592 0x32c43e40e381a6)) (q (w 0x34c1d283508197 0x35c2e0862e8253 0x1ff40e8835483af 0x34060872a8467) (w 0xa2e00880c3000e 0xb6c11682330331 0x150c38086e90467 0x178c06b80650892))) (q (q (w 0x190c16482ab084e 0x643e80010196 0x32e21c85971061 0xaae004801309ed) (w 0xb6e0fd86d1042d 0x86410981f90da1 0x4940c38196864b 0x183204fc439013e)) (q (w 0x2fc0cf419780de 0xcdc1a543558186 0xf6603786168697 0x9b2229c06f0c1d) (w 0x129212ac2bb04aa 0x35c46c42bb8916 0x80c43b44a5884e 0x10e40c081e50f2e)))) (q (q (q (w 0x1ee40dc44eb8b5a 0x77438345978182 0xb6a102c2050406 0x122c18f81db03c6) (w 0x5740b3812483b7 0x10e42e881da85b7 0x23e432245af83fe 0x109c06b87868b83)) (q (w 0x1be406784d88ba3 0x58c04f46038332 0x27e0ff821102b6 0x183430085a503b5) (w 0x600083908c6f 0x41a361c0d7110d 0x3c15546d5807e 0x126e007849a8557))) (q (q (w 0x173a36dc1f90249 0x3ba383c7270836 0xc9c0004713828e 0x1c662e7854e8003) (w 0xe42391c0f711e1 0xb6c08740018002 0x1cae249878a8723 0x35c05c86d10221)) (q (w 0x1d6607a87488e6b 0x128a36dc1fd0db5 0x1c62251c06900da 0x1f5445b47198456) (w 0xe423b1c43d11f2 0x1c1c3938267030e 0x4b40c7439181ee 0x1dee24986cc8e0f))))) (q (q (q (q (w 0x172a1dbc3b707b5 0x3323c4c0c30e4e 0xe0c22f40cd8256 0xe262a183890dd2) (w 0x1922000c0010886 0xc96192866502b6 0x176229cc1810a71 0x1e2e05f85a50eae)) (q (w 0xdb22edc5db06e1 0x17c0e747958faa 0x1014067866f024a 0x77439981990376) (w 0x68c0da80f101ea 0x60436b8439040a 0x1e5e3e88370840b 0x18643d3c3050c0d))) (q (q (w 0x8b413647bd8002 0xc609f80308f7f 0x8a209fc7bd0c19 0xcf619e841f00c6) (w 0x3d409280a30131 0x1b640f481b501e2 0x20436e85150ace 0x1be420280cf09b2)) (q (w 0xb9c0f087330332 0x19342cd80a38302 0x11b23dec32700ca 0x1b740f485150ace) (w 0x3c42278081036a 0x119c0f081dd0412 0x8223e4c181033a 0x8260c0879b09b2)))) (q (q (q (w 0x1b7428786e910c1 0x108c0ce82090102 0x60419387bd0866 0x82623380650f16) (w 0x180430684910649 0x1e2c10486190b06 0x8142cd420980ca 0x13ac32747bd80ca)) (q (w 0x240431744eb83c2 0x67427585870f9f 0x6043de84330846 0x18dc30d47bd80ca) (w 0x1e2c10487bd0b06 0x1fa104c00100ca 0x18de16c80590f8e 0x6d40a786d50131))) (q (q (w 0x10cc0c081dd01e2 0x12520cac071032a 0x9b4258810f07d2 0x141c342822d060a) (w 0xc1434243e9866e 0xdbc1f284950a0f 0xfa436384b1021e 0x1f4401f82030d7e)) (q (w 0x33c04c882b01ea 0x65441985d1018e 0x6040d282c905ce 0x1ee403884230866) (w 0x1c5c19e43e985ce 0x14e219ec0f101ee 0x10cc19e84330846 0x604211819d11ce)))))) (q (q (q (q (q (w 0x43a19ec75701aa 0x3d401f81c50cfe 0x1d5c0ce833d1056 0x108c0c080010f16) (w 0x14e616c807e867b 0x27219ec6370679 0xc9c051409d80b2 0x6d2051c5d9040a)) (q (w 0x48e0c084030246 0x99445081f7072d 0x1b6c47886c50e5e 0x48c0cd80c7019e) (w 0x159c25787490da6 0x144c28a86e30a52 0x1b5c19386dd0a1e 0xcc07a803f0fe2))) (q (q (w 0x20405180710cde 0x6ec2ec8181034a 0x40f085d10d7a 0x28e0c086028067) (w 0x2454091c0cf0db5 0x19bc07a81b90366 0x6ec01980a300e2 0x42ec864d03c2)) (q (w 0xc9c3e440338302 0x6043c5819d09d6 0x1b720ddc4230866 0x7a4102c3271136) (w 0x99604085191056 0x26636d882b0131 0x99606782e704ca 0x33c132809907d1)))) (q (q (q (w 0x1c417381951066 0x21bc2d6409980ee 0x20cc0918518832b 0x20540dc81dd01ea) (w 0x1dc0ca8099106a 0x10cc21181bb00e2 0x60410480010066 0x113c3f886d68067)) (q (w 0x744317846301e2 0x28a04cc5d90302 0x49433781cf00be 0x1b6c0da80f101ea) (w 0x1be420280cf01aa 0x156c04c87330332 0x17640c082dd0a12 0x2743e3866e8133))) (q (q (w 0x26417382d900b2 0x27616480010c9a 0x77c31786db0e71 0x1404379847e8147) (w 0x100c0d182dd03d2 0x48e41186d70592 0x3d40e7805b0cdd 0x103439c81b3024a)) (q (w 0x1e1c06784d90db6 0x27405181230056 0xb242ec864d0132 0x18ea02dc1810002) (w 0xb9c19e4099860a 0x1b6c43b409d80b6 0x60445a879b0c5e 0x1f3a051c4230866))))) (q (q (q (q (w 0x162429c41238302 0x27405180590246 0xd5204ec05b0866 0x274008800700fe) (w 0x27602d842305b2 0x28e31d83050c81 0x33c419419580b6 0x3040ca812309b2)) (q (w 0x16c219809d0372 0xce10481810066 0x43a02dc7a70c19 0x4940b383910086) (w 0x173c0ab87d50562 0x61c20d81b30dd6 0x4fa021c4330372 0x14d43f040338066))) (q (q (w 0x4fe1e2836c813b 0x40cac6f70c65 0xaec32641bb8066 0x40dd86d70bb2) (w 0x11f20ddc0010d66 0x73e244816f071a 0x1eaa0eec3dd09b5 0xcc31142098f26)) (q (w 0x1bcc27c42658dee 0x1724342433d8aa2 0xc1c0dd82650846 0xeda132c2e705b2) (w 0xf4141438d8286 0xd3c01685aa8723 0x104c0cf839786a6 0xc1413243b7881e)))) (q (q (q (w 0xfe423542658376 0x10360a0812487d3 0x49226dc24b04d9 0x6740cc8183019e) (w 0xcc37b862889d7 0xce4320403384ca 0x6ec13280330d6a 0xecc07483648067)) (q (w 0x6ee1cc890481d3 0xd5436186210449 0xece019860684cb 0xecc00083050c31) (w 0xce019860d0066 0x1d721d9c2470a8d 0x1ffa289c0d7076e 0xd420aec3c902ba))) (q (q (w 0x144a294c3a30476 0xf2430a45138846 0x10a29ac64903c6 0xf2c131453981ee) (w 0x36411f83508b13 0xc606c823f0062 0x135603784d50dc9 0xe422d5c0f70bb5)) (q (w 0xbb436e81ab0542 0x11cc37543918592 0x180e07b87270366 0x188603783270a19) (w 0x18de16483950a09 0xb7a310c0890c41 0x1bc31b42df8682 0x188436b4341889e))))))) (q (q (q (q (q (q (w 0x4326848b0c6f 0x1884327467f8066 0xcc33f84910906 0x121431086b48907) (w 0x424186b30c82 0x74439644838066 0x1b4410687d88cff 0x1afe000864c841b)) (q (w 0x23fa361c2bf07e5 0xb74286850b0166 0x22436ac06f0592 0x166c2ec81da8e2f) (w 0xcc35f80010c6e 0x16aa31bc0010d66 0x26431b45ab8866 0x1cbe18286228d7f))) (q (q (w 0x1b7239cc4210ba5 0x19023abc6ef0166 0x55c30a46bf8d7e 0x185413587468f17) (w 0x160c286474787e2 0x6dc18d86490102 0xb9c0ff85e5013e 0x202c0788892813f)) (q (w 0x102c20287f10bca 0x85c08a878a836f 0x304084478b8de2 0x23c3ab4793817e) (w 0x1404373850b09c2 0x1e4c3c5858a8eaf 0x99c087478b82de 0x16423cdc0f70b9e)))) (q (q (q (w 0x5bc3c983c50de2 0x4f434847a7860a 0x9d415c83f30756 0x1e4c19f846707aa) (w 0x27c35a469182de 0x101420588130d22 0x1e4c0c584330ba6 0xcfc0b787470f4e)) (q (w 0x1d5c16e409f860a 0xc1404f86918c52 0x1afc24182c90f16 0xcc037833f0c6e) (w 0xd061a08680813f 0x1a143a3c1db0b15 0xcc33b85b70682 0x6da1a0c09f0d7e))) (q (q (w 0x102c31086b51096 0xd0418286910ba6 0x1afc24182c9013e 0x27e019806f0c6e) (w 0x5dc04781dd11b5 0x1aa41828678836f 0x188639786288683 0x120c1a08739036e)) (q (w 0xcc037809f0c6e 0x113421687b2836f 0x120c0db83410842 0x235a04fc09f0c6e) (w 0x22620dbc251049e 0x55c0d940eb81d6 0xd0607b88fd0ec6 0x1d92241c5170db9))))) (q (q (q (q (w 0x1640dc451783d2 0xc9c0fa84828c6f 0x1a460bb84838126 0x1afe11f80df06a5) (w 0x1cf639e86d1021d 0x1d5e358837d0d51 0x23623b2c3cd06d9 0x1b7211fc23f01b2)) (q (w 0x1e541b8478b8fd6 0x2400784fc8f4f 0x23c3c547b98026 0x1ef60b787928f17) (w 0x1b923e4c3790be5 0x23ea066c78d019a 0xdec35b478d864e 0x1bfc3b247cf8d76))) (q (q (w 0x22a23b2c435024a 0xf0c45d47d3887a 0x1f7e1e680bc8fb7 0xb523f2c3b11231) (w 0x14c12a42d5865e 0x1afe21386be84ab 0x21623f5c43d10b9 0x87c14147ed859a)) (q (w 0x165e06185968507 0xc22d3c4890b4d 0x121c0ae403180a2 0x13ae43584ea82bb) (w 0xeda129c21f04a5 0x109c13243b78806 0x6ee1c181ba84cb 0x1f920dbc21f036d)))) (q (q (q (w 0x122429a421f870a 0xe4645883908707 0x9b2042c37d0109 0x1f242f8453584ae) (w 0xb6c3b487648be3 0x1c5638a86aa85b7 0x172a1adc35b05d1 0x19ea3b4c5c706f2)) (q (w 0x20023e4c67906f2 0x30406285dd0782 0x198e33187ce8fcb 0x1f3e2c9837d0b31) (w 0x23c420d81870ec9 0x171a3b2c0f70406 0x1d8a2e3c5d506fa 0xdec30847f782ae))) (q (q (w 0xdec33d46118c2e 0x3040dc46178d02 0x1e2402147fd8186 0x10e07b83590c06) (w 0x16ae2d580470b9d 0x173a0a7c14f0249 0x23f23c4c22b044e 0x4dc09247f78fee)) (q (w 0x5e60bc81909003 0x7a41ba841b11e1 0x6bc370824d075a 0x1b9c37982eb05de) (w 0x1f8c1744375887a 0x1b8623786e1075a 0x12f416783870225 0x4ac0df80ef096e)))))) (q (q (q (q (q (w 0x22ac0a38017006e 0x1b9c37781ab0eda 0x150427084b3095a 0x5dc38d84470a96) (w 0xde04781a50c3e 0x3be270856908d9 0xa1400780130449 0x174a089c2450482)) (q (w 0xb3417540438086 0xb3c048412b863a 0x906266885a8123 0x916208841d0369) (w 0x82a1c3c0cf0335 0x2302208c1150232 0xa14114441d8656 0x2b43028744897b))) (q (q (w 0x1692056c1f50126 0x213c367456990d6 0x11a40a583bc8c0b 0xbac01d8252877b) (w 0xebc22a403b85d2 0xba60fb846e84a7 0x9b2234c5c10c39 0x1bcc42b426d847a)) (q (w 0x190a237c5410dce 0x16622e0c64506f2 0x190a2ccc59506f6 0x2b2367c64b06fa) (w 0xb3c3ee40ad864e 0x19a63db86688e8b 0x1ede07b843d1211 0x1fe437581510215)))) (q (q (q (w 0x60c11286ff024a 0x12c2085c413030a 0x54607b86030e62 0x104e34f82fd0cf9) (w 0x1b2a1c4c389088d 0x155a1c4c3890826 0xf0c41744138952 0xcd624983348953)) (q (w 0xf0c17887d104c5 0x12c61b683710372 0xdb41b5804901fd 0x3fe0ec86c08093) (w 0x151a2abc1530f5d 0x213237fc403081e 0x100c48647319036 0x1f4619585e48f5f))) (q (q (w 0x1f7626e8055021d 0xf2e1e5825f11e5 0x1f4a333c48f0ccd 0x45407d857102ae) (w 0x1fe618286728fc7 0x542403c6490425 0x14e621e853908ce 0x205606080c506e1)) (q (w 0x11aa40dc1e100fd 0x176a410c44f0dfa 0x176e06280c1001a 0x209606280bf121d) (w 0x31405f874f0b6d 0x31405f874e904f 0x31405f87b49057 0x20be1a783a90f6b))))) (q (q (q (q (w 0x340618015033d 0x45c4174015817e 0x2152417c0c5017e 0x1ba43c8483183da) (w 0x1e4622385430e02 0x1c27e83050b85 0x79a41ac011001a 0x45c2b4819f00f6)) (q (w 0x169409080bf0186 0x113c04e83da822f 0x2761ca8377075e 0x109c090c82f0b8d) (w 0xbe427e41e78b8e 0x169629f85c30ad3 0x16da2e3c3930eb5 0x20ee2e1882f85f2))) (q (q (w 0x427f84290029 0x20ec2df83d703ce 0x1c00888350cde 0x1c28c4015801a) (w 0x20520f3c00d0022 0x4842e584030f2a 0x31406083d706f6 0x1c41a866f023a)) (q (w 0x16da062c00d0022 0x427f811d85fe 0x20d433785c3018a 0x3160068011000e) (w 0x170a090c2ff09f9 0x1bc01b411d823a 0x41bd828b0b97 0x79c062811d0b76)))) (q (q (q (w 0x542b088350cde 0x16940088007001a 0x560068011000e 0x12fa062c8ad0a95) (w 0xdc42a7411d8ad2 0x54113822b06f6 0xdac0aa83d283cf 0x154c2a1415586e2)) (q (w 0x1e822a9c443089e 0x16961eb837d0a8e 0xdf42d284270f41 0xa0413d811c8f2b) (w 0x151a08ec01504ee 0x542aa48358842 0x1d36374874c8aab 0xa043dc82ff0aa9))) (q (q (w 0x155600a827704f6 0x39c2a681770ad5 0x27c1bd81e70e32 0x1e8441a86ff0cde) (w 0x89427a822b07ae 0x217c27f84f7044e 0x9dc140811d0aaa 0x16920f3c01504f6)) (q (w 0x8ac337809f0856 0x13fc42f822509ea 0x9ec13b8281023a 0x74418f409f802a) (w 0x14742ad848508ca 0xb743f7844f0a12 0xe5404f806f0a0a 0x13dc0c581e7067e)))))))) (q (q (q (q (q (q (q (w 0x155427f885f0592 0x9ec13b8281023a 0xc1425f409f802a 0x9dc13d82810f72) (w 0xbfc25f41e7802a 0x1e5427a803309fe 0x8ac112809f0ac2 0x79c337811d10be)) (q (w 0x9dc13d82810f72 0x23ca04fc4f7002a 0x105422c845b05b6 0x47624388c10782) (w 0x1fc20f3c3f705d9 0x9de0c08823008a 0xa060ce859f09d5 0xd3216dc25f0951))) (q (q (w 0x57c32442ed8746 0x63c1fc87e082bf 0x149429184ad0ab2 0x12da0c7c3951142) (w 0xbfc35a431f80ce 0xcec2d9434d8d0a 0x16402f80a687f3 0x29e1a6869680bf)) (q (w 0x23621a6c0b305dd 0x121c1b3442b8842 0x148e1d386c28953 0xc6613a827d0631) (w 0x27604e88050a65 0x7440f4833d08c1 0x2740ac8219042e 0x11e204ec44f072a)))) (q (q (q (w 0x55c09241598f96 0x1f8c3ea87d2867b 0x4f419e447985e2 0xcf60e283f307e2) (w 0x1852292c6490429 0x78e32481e3078a 0x1c0a299c4210ebd 0x57c0b44555875a)) (q (w 0xafc43f415f8cca 0xb6e21d82da82d3 0x18422acc3a30bed 0x1d3a2b0c6070586) (w 0xbe4303456b81b2 0x169624488c08b3f 0x1b7a2fbc1310ec9 0xf407640398072))) (q (q (w 0xef61de846c81db 0xfbc1f9848907a9 0x1ae621b86b88d87 0x10fc0c480950371) (w 0x13c12b826c8dbf 0x9b60ab83d284af 0xa60148293048d 0x164010803f09fd)) (q (w 0x714099814e8527 0x115c0a58916829f 0xc7422a86d9077a 0x6411a4457889e) (w 0x10f412e83728033 0x2f40ab81bc846b 0x1cca37fc43d01f6 0x18c40c4719838a))))) (q (q (q (q (w 0x176213805d0e32 0x73439980591031 0x10f402e841f0392 0x17621381810676) (w 0x36c1a7813d0f0d 0x109c19d80fb024a 0x18da031c05d0022 0x72621e80630302)) (q (w 0x36c1a7813d0341 0x204c092413d884e 0x18c1b681c9027a 0xcec21e801100ba) (w 0xe5c408405d8302 0x18e21380df0d7e 0x68409282d71039 0x98c1cb83a504fa))) (q (q (w 0xc06f86bf069e 0x4f41d441c9884e 0xd4c1a783970486 0x89c06f86bf0392) (w 0xdac05e80c101fa 0x60419d843d06da 0x89205ec05d084e 0xd4c0168397046a)) (q (w 0x60419d80db027a 0x1e5a016c05d084e 0x60419d843d01fa 0xb5e3c484f68393) (w 0xcec031805d0392 0x244445c40638302 0x93441b85d91146 0x16ec40a834f07be)))) (q (q (q (w 0x542ea86390b7e 0xeb403180bf0182 0x10f41ac833f017a 0x18e21381810676) (w 0x223205ec82b0bb5 0xbb400741c9884e 0x73420f82d10226 0xda41318047037a)) (q (w 0x72409284270302 0x18c05e833b0fd6 0x892089c3c3087a 0x13da0e6c3530f52) (w 0x3f40e680df11f2 0x109c02e811306e2 0x10f403180bd0676 0x89c06f81cc8227))) (q (q (w 0xcec1b6836b01fa 0x18c05e805d084e 0x27c29e4369887a 0x109c0e680df07bf) (w 0x4f417183528a7b 0x11d4101841f01b6 0x11c37f81bd0faa 0xcec29e80fd0b66)) (q (w 0x2f402e84270302 0x6f61b4843d00c6 0x44c11a86bf05ad 0x18c05e8369037a) (w 0x18e02e833b087a 0x1740e680d70901 0x13da05ec4270676 0x20941b683e30212)))))) (q (q (q (q (q (w 0x2fc06080150baa 0xcec02e80bd000e 0x9841b940bd887a 0xf0c1d44113887a) (w 0x211c121834f0012 0x6f6213833b044a 0x11740de848106a5 0x205407d802d024a)) (q (w 0x10f41b888f906d6 0x2f402e84270302 0x6f619d80630226 0x49407d813f0751) (w 0xd3c121800908ba 0xb411380df06a6 0x1742138181087a 0x97c19d8113017a))) (q (q (w 0x2332016c063037a 0xb400380bf0f6a 0x44c05e81bd04b2 0xb6213833b00c6) (w 0x1e3a02ec0150ba9 0x18e21386db0c5e 0xf7a05ec0971019 0x1f6203bc07100ee)) (q (w 0x9c14c40fb8406 0x6740c2809e804f 0x37e0cc842701be 0x30405f88c50b41) (w 0x1752060c0150baa 0x7ea00ac0150fca 0xefc37d40c18182 0xd740d641bd8b46)))) (q (q (q (w 0x152c270808f0f32 0x6a438981aa839b 0x1b640a5870283f7 0x90e3de805c8297) (w 0xe1a130c4290e51 0x11643e8429983be 0x18e0fe806285af 0xcf2171c1a50a71)) (q (w 0xe14120433d829e 0x54621781508483 0x12c2061c0c30215 0x1b442be410b887a) (w 0x3dc3db81f90db6 0x21fc14441f98486 0x18442b0816f0e86 0x1c421b4c48b0c0e))) (q (q (w 0x1fc0ed82af0f7e 0x13c02e82d900ca 0x101c1b8407f87be 0x76403f82810df2) (w 0x157c39e836f02b6 0x1cd4331825d01f2 0x17400083df009e 0x138439681ac80ff)) (q (w 0x414223808f0a96 0x39c079862f0332 0x198c0fc865f00ba 0x17415d40f98002) (w 0xa0437b865a8503 0x99433181f90cbe 0x99603f800b0002 0x1662140c7cf0001))))) (q (q (q (q (w 0x1b44092810901e6 0x109c06b80b90532 0x61413280710502 0x1fe02e800100fe) (w 0x1cd4140807701f1 0xc06a8051021a 0x111a03fc05d00fe 0x99616480f98e7e)) (q (w 0x2cc0d6428180ca 0xa840d6c283007a 0x1a4047878b0dea 0xf641bd82c900da) (w 0x1b9c2a584e10002 0xf743c184470a82 0x184478428380fe 0x3dc3fb8235044e))) (q (q (w 0x17419d88f90682 0x184037861080c3 0x16bc1be84530062 0xa0c16e858307b2) (w 0x1c04000807f0502 0x6b2018c7090592 0xa84270806d00d2 0x22e43c5854b08a2)) (q (w 0x17e42f0808f088e 0x3e2030c0310002 0x18401685df00de 0xb2401888811116) (w 0x1862f180318002 0x1fe09e81750721 0x207cc06f04c9 0xea209ec0310d9e)))) (q (q (q (w 0x194036806900fe 0x1294228834f0476 0x1804234842701ae 0x152c27083590676) (w 0x18422385410dce 0x22e4126813d01f2 0x19411940318062 0x150c37487010592)) (q (w 0xb7406b8427088e 0xb2400080310c22 0x18422385430e02 0xf7a018c13d01f2) (w 0xc2030c189047e 0x1940cf40318112 0x1afc01881c90186 0x109c06b84a50676))) (q (q (w 0x1fe252822d0e22 0x472061c323098d 0x4142eb413d8656 0x172c31a41058952) (w 0xc74061419f8c36 0x113c3c585430236 0x187c30985ff088e 0x1bc3bc84468187)) (q (w 0x1b6c39141ad8186 0x93404488b88467 0x14ac0d6823f91f2 0x419f83d706fe) (w 0x61c119426586b2 0x67c3f5864f024a 0x31c069810504ca 0xd6401882c3017e))))))) (q (q (q (q (q (q (w 0x193a05fc07f0676 0x41633580f7118a 0xc6c24d84df0511 0x22f409e824d01ce) (w 0x67c2bd85d7023a 0xcec1ac8015020a 0xc405f852900fe 0x46c00f8236817f)) (q (w 0x111c22787110a86 0x13a4061806f035a 0xc41eb837f0a56 0x1fc1ac8001067e) (w 0x14a203fc23f017e 0x1562013c3a3004e 0x181401d40bf8476 0xd64061c3270077))) (q (q (w 0x150c227811b08ce 0x150437386f30702 0x115a082c2c9088e 0x9c41c58871025e) (w 0x1b9c3798381020a 0x111c2a185410dd2 0xd6401883d70592 0x21c42768862820b)) (q (w 0x1c04164826f0716 0x47622385430dd2 0x3c00482270af5 0x17f209ec8390026) (w 0xcec018813d117a 0x67e082801500fe 0xfbc1b6814d0091 0x1241e0859c8093)))) (q (q (q (w 0x100c2138027062a 0x67c11d83a3017e 0x1fc19d80310586 0xf041f54049820a) (w 0xe8c01383150b3a 0x10f43ed813d0476 0xc41618049005a 0x41400a807f0676)) (q (w 0x121c22c841c804f 0x4f6249864e8093 0x1242fe419f8062 0xc403f8105004e) (w 0xcd418d878a804f 0x167401882c30622 0x1fe3c686350c9e 0x9cc22882510945))) (q (q (w 0x6aa082c6470c8a 0x19141ae81050986 0xa842a182c90002 0x13843c5808f1172) (w 0xcd2082c4470a96 0x73c2c141ad8622 0x734228858103d2 0x4140d685950afe)) (q (w 0xc41618001088e 0xcac30f830f004e 0xb1c2b741cd80fe 0xb0c2c28311066a) (w 0x73403f832b0062 0xd44116870c80ff 0x80c1d2889d0262 0x1bcc1c080c2839b))))) (q (q (q (q (w 0x150c2a0811b0dce 0xb243638447089e 0x246a0e7c30f004e 0x1c0a101c1d10726) (w 0x1bcc193823786b6 0x422385410dce 0x193a0e7c1cf0592 0x22436e831b066a)) (q (w 0x1504373859d0622 0x73c01882c3088e 0x11ec2d681cc839f 0x10e416b84590656) (w 0xb2403f81cf090e 0x121c0cf407f8062 0x1cac30d41cd8062 0x1674228806f0c9e))) (q (q (w 0xda20e7c4470062 0x114428c80b900de 0x4c004800f024a 0x73c0ae8743050a) (w 0xe940b4807f004e 0x111c161800107e6 0x18720aec1cd0062 0x9c082c61f020a)) (q (w 0xc41eb833f023a 0x576018815d02de 0x1a40d584c3036d 0x11441ae84e100da) (w 0x47445c854b0a86 0x23c1648001088e 0x1a62f085f30bea 0xcfc01883d702ba)))) (q (q (q (w 0x15543ff406d804e 0x414249816f064e 0xcfc08e802700d2 0x1504379803107ae) (w 0x23ea013c06d088e 0x14a415540698636 0x22741e381670262 0x1b616183a50ed6)) (q (w 0x1b4065828b0b59 0xc942ce406d834a 0x9c2fe85dd0c9e 0x32c034806c8197) (w 0x9e013807f0062 0xc401384870279 0xc9c11b803a804f 0x46c37386f30702))) (q (q (w 0x113c08e85430a82 0x40138467088e 0xcfc01883d70592 0x1b1c2378446804f) (w 0x5bc3ff83ad0b7a 0x124c01380010be2 0x2214260403b8062 0x165419a83250636)) (q (w 0x1da416185410dce 0x42f880310926 0xfcc14a8447004e 0x124c01385f102de) (w 0x1a601882c30002 0xf5419581ad0b29 0x1a43aa83ab022a 0x1ffc16183f30076)))))) (q (q (q (q (q (w 0x9c00085f102de 0x6a201dc0310926 0x5dc26a81dd0a2e 0x1304229860f011e) (w 0xde42c983250e56 0xc4249816f0076 0x9c00085f10ed2 0xee00080270b82)) (q (w 0x21c408e834310c5 0x150c37487010002 0x46c0614069888e 0xb24034844f0702) (w 0xec1ac803107ae 0x150437986e70a86 0x12a2034c467088e 0x82c477406d8d92))) (q (q (w 0xeac2ce8119064a 0xf140b783f30952 0x2ac0e5821480ff 0xa54092859d03c6) (w 0xf1403f83a7052e 0x5bc25483f30ffe 0x5401380310586 0xeb442b40278076)) (q (w 0x1dbc0a6836c80ff 0x244a055c435082a 0x12a405588c10636 0xc416183c1090e) (w 0x5422385410dce 0x193a055c03b00d2 0x67c03485fd004e 0x2ae03480ab004f)))) (q (q (q (w 0x1daa013c069004d 0x2ac01383c1090e 0x9e01882c30076 0x1dac15e82c10f71) (w 0xc624383c10092 0xb0412380250221 0xe9409480d307e6 0xc42f487c902ce)) (q (w 0xb9c1854031890e 0x9e16c80270882 0x75448d812d0ea1 0x150c374854b095a) (w 0x126247875c8077 0x18fa034c6db0369 0x1934055c63d004e 0x32e249871c8187))) (q (q (w 0x4160e081bf0351 0x1a1208cc5b70e8d 0x19dc31d81190906 0x1cac2c5411b8bd2) (w 0x19ec33c83770d02 0xb64248875f0a26 0xcc31d80270d06 0x9c39286070cfa)) (q (w 0xd82019c11b02ee 0xa74381411b8542 0xec223411d853e 0x61c07181248077) (w 0xe6442040e38836 0x118c22f8105025e 0x4a61318154820b 0x35c05c86d10211))))) (q (q (q (q (w 0x4b624785d28173 0x42a097c0510ee9 0x442085c0f70f36 0x20240b8413d81b2) (w 0x85c109813302b2 0x12241b3414d83fe 0x576189870482b3 0x20f20b3c3790e61)) (q (w 0x242c48d417183ea 0x67e37486e3073e 0x19c20d4c2ff0c0d 0xbc447c41ad898a) (w 0x54623381a502a2 0x6a601381a90c11 0x372071c40b01c5 0x4d40938055004a))) (q (q (w 0x34c08488e302ca 0x3dc47c80470eca 0x4943b78520804b 0x49e04482ee81bb) (w 0x53209ec0510279 0x53624581db02be 0x18320afc0410205 0x6a430541658b3e)) (q (w 0x183402d861902ca 0x84c07f821680b7 0x75c30a40ff891e 0x16a0b2c1df02de) (w 0x18bc02d41a98176 0x1b6161806c836f 0x7062df86490b1d 0x7220e5c01d0359)))) (q (q (q (w 0x1c2c37241c98676 0x1c9c01287f6839b 0x1ac2012c0f711e2 0xc1417e85970cce) (w 0x16dc33341cf8866 0x1220e7c1cf0d02 0x18ba024c3070862 0x144c065861502ae)) (q (w 0x203c02485e902de 0x19da024c0ff091e 0x1c72024c0490602 0x11c42f783ad02ca) (w 0x113c36e85150ace 0x1a643448093064e 0x3fc0f480bb0d6a 0xbf41818629091e))) (q (q (w 0x206a024c049060a 0x16dc43583550606 0x108c0248011000e 0x1a0418286b08093) (w 0x16c0e780490127 0x1cec0a988008093 0x71419e826b0e92 0x5bc12182170432)) (q (w 0x17a205dc7b1091e 0x19dc065c6850232 0x24a07fc0930176 0x1a4433a40bb8176) (w 0x12418082fb0ce6 0x12605d867701fe 0x12431186cd0b15 0x24c24780bb0b6e)))))))))) (q (q (q (q (w 0x24e0a981028093 0x111a05dc3ad0c29 0xbfc34940c5818a 0x3fe17c86a3004e) (w 0xb8400f83450741 0x150c380871b0f22 0x51c0754153888e 0x3ae0bb84ab0356)) (q (w 0x2e207fc0ff0da5 0xf7a05cc5d1028a 0x3fc35841458312 0x246a07fc0490d02) (w 0x5ac29141659006 0x17b401385ea839f 0x76e3fa805a83af 0x1a5a0eec06f0ef1))) (q (q (w 0x23820f1c6a7004e 0x1632105c393045a 0x227211bc58f004e 0x124c0eb816f0b8e) (w 0x78c22385430dd2 0x10401f81b2847f 0x70e0e1805a8083 0xbfc0eb85a7047d)) (q (w 0x17a20ebc0ff05f2 0x3fc249858b064a 0x1c820ebc1d70b6e 0x219c02d423f811a) (w 0x9960eb86768487 0x1c82137c26705e5 0x1d62138c1ef03ee 0x19fc3f44273809e)))) (w 0x48c2f742818fe6 0x1c52142c5c30507 0x1a2400085ef03f2 0x144c4270852)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,15503483006),(12,1459212463857246217),(13,1315079681447600149),(18,72544072604064736223764642),(19,123703179010133),(20,116561655931021),(21,1098981675319574661),(22,127008962437301),(23,73753182891143742128226472),(24,631422266118165427859403776105),(25,8301935646009344041015),(27,4464571480832150511636),(28,886458763716739102561779728391),(29,572023676820955181),(32,104465886683271),(33,75264635322567810335711382),(36,16711688304),(38,297247471615131652),(45,1474612),(46,1966243),(47,846763051743076492),(48,4949502224333780162829817136619654),(49,8449478085502700003490),(52,74356059173768746019111074),(54,77077913371531360362569890),(59,1080963426908545158),(62,8117526774614708363397),(63,1720563090183938135),(66,815232904535613541),(70,208914457518133),(72,1540282755446136851),(73,1035932929870848134),(76,16711950528),(77,14362787991),(78,9445602230293945442405),(79,80273342496881),(81,2040000),(82,8117549263472565567628),(83,17046683732),(84,1720545490481430583),(85,1013427578131185785),(86,8523538487),(90,32040223829836485148057604),(91,1540353673946349590),(92,8449478081104519176354),(93,9445818458605624852591),(94,1040449723704950919),(95,9003096602489420095689),(96,140200686117036),(97,1117016417009041600),(98,69827108986933),(101,123708481478782),(102,93098061459272188503171076),(110,5172618633494152180603390147264674),(111,8449455562004655816817),(112,810742502202318980),(113,72846230064824316528500898),(114,1026919682631049348),(116,108203030288100962167349295),(117,421967749342159459622661977496996930535428),(118,32039153918684608174850087),(119,1400689311288639550),(124,66526292647989),(125,77078097640790622163222690),(127,16107708528),(128,1035925232349929606),(129,1035927981531652230),(130,517280707779396908088641698521564762767382),(133,72846304045457594635387049),(137,1040455773166428295),(139,1098995419952996404),(140,1148541613460955305),(141,210015244378183),(142,210015244394575),(143,208915733028965),(144,1013427023945711748),(145,74356059200793093166407842),(146,102266259734690),(147,188022797295686),(148,5152341178370925285348833846952070),(149,1540300897656692758),(150,1121530463808659639),(151,905320293735932037),(158,1031434827398979717),(159,9076883578784056729766),(161,1720444884831576111),(162,1080964527896445060),(165,210015244501039),(166,631423777828900811304695251101),(167,105016045478050),(168,77078208519438739678093481),(169,299615342566300032484910661652),(170,76775866424604137023455430),(172,9408924972109620846768),(174,69219083806223987876536468),(175,1035927981531652233),(178,572023680378142780),(179,544994935452770372),(180,9445818459157327061168),(184,170432825581618),(188,1387141674538803220),(190,170428463505427),(191,262462330902642123870004674578),(199,4169428086949341995044),(202,9150404785519161172053),(203,123157382602773),(204,103366241058964),(207,15385156571807825543213),(209,1107989974220185750),(211,4686022490505305563183),(212,1148550409083961396),(214,262470492258846274375257702404),(215,115465033918161135642271766),(217,104465886920854),(219,869298643609600052),(221,34156176199688194714189870),(222,60819442221795472521859221434713882694),(224,963876435814367318),(225,77077913330981370321977396),(227,1540282755446104086),(228,1085494519158710445),(229,262470492258846274375257702421),(230,544982288182992949),(231,9445818445962919026861),(235,1013416031312355440),(237,103363288014900),(238,207263646523428),(241,9371959417022582866041),(243,1540298698364862486),(252,1040437629077069993),(253,93702598165046504173256710),(257,208923115626623),(258,572004987136622614),(259,207266130042957),(260,114861087454136391298752580),(261,125901396811813),(262,636375536251859229494211821730),(269,80273342496835),(271,279808000370424893023302664236),(273,126045163959114853190877234),(274,887298196832829572),(275,896305396087570564),(276,950348591616016516),(277,124804368744580),(280,2576128491667288936085707345477676),(281,69822587350213886613987490),(282,1040455772226904199),(283,1013427578130890873),(287,63140520562491190380812954459311554604),(288,33854018585804027250196524),(289,959372835784204340),(290,116011228913830),(291,954875284611965060),(292,1026932878649892996),(293,1026937276964839556),(297,14093884491596093415511),(298,8523328117690751852689),(299,69218862422775455957721223),(301,7933005284632488460420),(304,117110606307475),(305,963883583378350214),(306,900826040628093040),(310,1144046262788145343),(311,74357129229057803381031049),(312,314468809833471633322033012780),(313,8892235973168259735687),(315,1148524020133961863),(316,8412530535465772695652),(317,932334193106534532),(319,69827109249079),(320,7121235915813413519454),(321,74357202916943360337289378),(322,9076806996697187541173),(324,74054971462036404374020183),(327,1153054011731583152),(329,954846144130785364),(332,9002880402216092803241),(333,13577312604388730724423),(338,68629144009654251201440942259461283910),(340,9445818439365111021737),(343,1144046262788169902),(349,9408852893623049855138),(362,1148538315932745878),(365,1085494519158989007),(367,102762421355449467036540948),(369,75264155630643656852258966),(370,188025011888210),(372,1720444884026638383),(374,9003096601389707141316),(396,123160135065756),(399,252559717245803276298761584644),(412,140204444229813),(419,881501563393400308432514744324),(421,13134550211474074664996),(422,1540278906014654486),(424,129757741613220),(427,6247229765882061438279230744051718),(439,130857387475110),(442,1022608294668062850242652594198),(448,14094852773211485651023),(449,631422266228760317861628756125),(452,876630),(454,945897415875457571913424764975),(455,9408708777335999340706),(459,73752924623208216073109653),(468,131957301805228),(473,604187283170069167737939755140),(474,113945944521174806136946767),(475,9113723013288842141860),(478,945896811412547764048678862926),(485,1148544913740849359),(488,1080995317645164718),(489,1144046262788145326),(495,131951194325124),(499,8892398111549998530696),(500,1720444884026376243),(508,1040457421293019302),(512,1878068121400131634),(518,102266125434927),(520,139650796011693),(521,3121273),(533,1121523316177797284),(554,1720444884026613847),(558,74357940935341591244529842),(572,76775645023134057957351590),(574,1153061708313116862),(575,210015244443710),(587,1751936540138848260),(588,170432825581606),(590,421967749342159459622661963987299036446724),(591,1121526065091354820),(592,1823994134176776196),(595,572019281861730359),(597,1396149973036736534),(598,3547445),(599,210015244501051),(601,3547417),(603,30830043577577798159613956),(605,3186983),(606,65894242622850078675615876),(607,123159933731020),(610,14352044320389790793794),(612,1783483730447679532),(613,1819512527466643500),(614,1842030525603495980),(615,14942340130748496445506),(617,229251731570733),(619,25503309946),(620,9076667379610442629270),(621,564564738657337360201624387716),(622,96768366002309),(624,3547447),(625,1878063174000615460),(626,869295345141883030),(629,9002857884217687482516),(631,1022438075987951764),(632,135802303979653),(633,954875284611965077),(634,80273342496875),(636,1720444884228038718),(637,1026900988382969956),(638,109960961769604),(639,954843394345042004),(641,229253879201812),(642,549498533872025620),(643,139654688678014),(644,3514709),(646,423386199433068564),(648,3449175),(652,105562915258500),(653,1098981675319402643),(654,1143994578694602878),(658,77378373754329416970027165),(659,3383655),(660,1085493418036633764),(662,229254953082957),(663,13540387581146570522690),(665,140754200355045),(666,7674777890300112208007),(667,3481969),(669,2271904730338006202848682145497134),(671,963850593599782998),(674,69827109421160),(675,9003092097790079762628),(678,819735405523927094),(679,1035908187637710950),(681,572023680713687141),(683,140750441799847),(687,1040442026653720711),(689,4464580473187998277652),(692,1013428123457339524),(693,8449626716386238996613),(694,80274013601924),(696,1040435979809554582),(705,98966516178965),(708,77077839584549018143350918),(722,9408965510005369061569),(724,123155101302916),(725,616563963369094323335022846103),(727,9408852893623184072861),(728,1117012568181407864),(730,968374537145360519),(732,544994935452770340),(738,73752924623181824371146837),(740,140204444647649),(742,544997684097597508),(743,1040455772025577641),(744,1031427681043259561),(745,140754200461495),(749,1108012516289085603),(754,9445881521098123124919),(755,1040457422299799716),(763,77077544220450713630974114),(769,9482774998797564321942),(778,9445818464106672685228),(779,1080990367828877417),(783,1491011),(784,16711598134),(791,869298644079460514),(804,869298643609600157),(808,170432825581621),(809,1031432078955454612),(811,959366238378991749),(815,8855464076159304409142),(816,1026930674324349033),(817,1080990369707925609),(818,9445602261084499361949),(820,13208949690512576405571),(823,1116972980930379896),(848,9445602264933125603473),(855,9445881489759759777937),(860,77077913330993465621053602),(864,1085473625552068770),(865,596758434045349691514223460526),(868,9408924972108614082722),(872,869296994543542434),(874,391859900516835350),(876,210015244501054),(877,869299743725289634),(879,118209782268051),(880,63477573991950504935607605853692813374),(881,3416421),(882,1387155418501275701),(883,3383639),(884,3416445),(885,130857387319462),(886,1261054628464869384),(887,1396163717401862197),(888,9445602257236074447005),(889,3383679),(890,1540278906820018231),(891,69824827531319),(893,13208364209916567396422),(894,25703686248),(896,3416405),(898,8449599694789079015572),(899,11363685274753373192237),(903,66526158282805),(906,1035953273654157417),(907,47834460512309),(909,544965795038658580),(911,1387138925356941332),(912,262470492037476332793191841836),(913,1040435979809603753),(915,1040432131183288470),(917,8892344059559182409885),(919,136904298643510),(923,1071983718196240553),(924,140754200338615),(928,869294245496037512),(929,9445881516149314232496),(930,188022797295635),(932,1085473624411127944),(933,8188272700),(934,229255758520380),(935,1031448573777617060),(937,1531283802394566676),(938,1035947774888738918),(939,1080989269927862377),(941,25502408812),(943,140754200461543),(944,25502408764),(945,76775645023141753464930473),(946,9408879909722651959458),(947,1080989267109191734),(950,1261055728110698504),(952,141304358510704),(953,140754200477925),(955,1711554781082255380),(957,8892344059559316570269),(958,131956697792621),(959,208915397189701),(960,1531270605033340933),(962,186926976639044),(964,69822218352273219801628804),(968,66527701934100),(969,11812544675),(973,8523413686082799534249),(974,1387155418031472676),(975,421967749342159459622661977500297076244501),(977,170427993702438),(978,1396146124611698710),(979,76775866424604137023193254),(981,208915397484645),(982,1711434936193818669),(983,134702926586022),(985,17047691390),(989,124825649627337670324174870),(992,14093884496544566927454),(993,1121530463808970977),(994,139650863194285),(995,14362534021),(998,9408965501208202059959),(1001,1071983717189468310),(1002,1144046262788087982),(1003,314470321470415540720478142508),(1006,7379490355938111651974),(1007,1148544913941913775),(1011,1040435979809603759),(1012,69827109388348),(1013,1085494518957400239),(1014,22951977047),(1016,1148524020133937318),(1017,572023680109625406),(1018,103366240837765),(1020,136904298889300),(1021,124807187701924),(1022,135252212474006),(1027,9445602264932655841437),(1029,9445881518350417797303),(1033,1108016912255041711),(1035,13208364209916567396390),(1039,1107986125593821247),(1040,572023680512360510),(1043,15369674915),(1044,116558702747783),(1045,125908377215139),(1046,9445881518900173586611),(1047,15101255843),(1048,1720444884026351671),(1049,1121499673590669476),(1051,140754199961781),(1054,170428463505458),(1055,1711437684973281340),(1057,25501859899),(1062,13134568226422474448964),(1063,210015244607582),(1065,8892235975917911023752),(1067,1720563082667606103),(1072,25502916735),(1078,869294244891959444),(1080,25502253147),(1082,991299),(1085,815248300919816325),(1089,115457101791187840623108118),(1095,1099008066954502308),(1096,16711868584),(1099,1878091761571397733),(1102,9445818463006959935664),(1103,1031423832416821381),(1104,13134590746619634556964),(1105,69827109437502),(1106,66526292500535),(1113,9445881516150320775343),(1121,8449559153044570308740),(1123,170437120548914),(1124,1062975420436652196),(1125,170428463505461),(1128,1720444884228038750),(1129,572023680713678910),(1134,131957301805245),(1137,1040432130579267720),(1139,1031424932129874068),(1142,1144046262788145329),(1144,1040435979809603750),(1148,1040457421293019305),(1150,1071983720276615337),(1152,9076667379610442653865),(1153,1121520016099434630),(1157,13134550210374361653293),(1166,2150158270771006118243477641109550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722680,get4 s2722680 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722680 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1142d4828304c1 0xa2e0c085c300d2 0xc2414586570bdd 0x21ea145c18105ce) (w 0xa143fa85ef02de 0xa2c34c80950b52 0x170c0c08069008a 0x66402c85a8808b)) (q (w 0x1d04067812f009e 0x672034c1df02d6 0x25402c86990512 0x1a42f7412f8302) (w 0x1d242f74045808a 0x13c409785a9007e 0x1c5414040698362 0x1b0419385ef0172))) (q (q (w 0x1a402d85c303b2 0x11421f843d0d32 0x13942f7404580b6 0x17ba034c5c30c5e) (w 0x4be13085a904e6 0x42f780b90e29 0x10f434c812f0d12 0x9ba05cc5c3087e)) (q (w 0xa2434c87f30636 0xa643a087150812 0x7a40c084d903f2 0x17bc2e181a300c6) (w 0x2e603480b9025f 0x1a405c84f1025d 0x75c07f8049008a 0x402022c05b04ca)))) (q (q (q (w 0xa0c10882a90d92 0x7fc3b882770fe2 0x6042e186b50872 0x16c02280ff03ae) (w 0xd2c1468018808b 0x124431440198b72 0x42a034c61d0a66 0x1ce41f2879301c6)) (q (w 0xd5a05cc33b0fd6 0x10a071c19100ce 0xea401741018b56 0x4040a88478825f) (w 0xcec21080f711f2 0x9d4001812882a3 0x10ac2a3813b01c2 0xcec210842f093e))) (q (q (w 0x14cc24885ee81c3 0xccc05285868253 0x13cc01480050a66 0x38413a827d048e) (w 0xb418083051206 0x10bc1b680fd06d6 0x3f609485ef0676 0x14cc19980a50b01)) (q (w 0x9f41d984f3000a 0x1084217815504ea 0xb407080290676 0x4ba002c3050602) (w 0x1f5408a802f0522 0x108418280e1000a 0x3f42f7802d0676 0x142e485ee800b))))) (q (q (q (q (w 0x1603488910842 0x142f784210f85 0x9411a8060800b 0x23f405c805d02a2) (w 0x108419d8069000a 0x23b42fb88e2800b 0xdb43cd82b104ce 0x3dc02e842f0b9e)) (q (w 0x106c3e28722804b 0x1f1c12582548053 0x174106802902e6 0x11cc1e9827501ee) (w 0xa620d88130e46 0xbe02e82330929 0x4e409b805f0b21 0x4242af822b005e))) (q (q (w 0x3dc239802909ba 0x174c182842f0606 0x106c39182fd0086 0x1d940174029804a) (w 0x99c471810f0262 0x9420d80290e6e 0x3dc02e85d3060a 0xa420380248053)) (q (w 0x1c9c17885aa804b 0xa6203840b0b9e 0x106c2e782f10201 0x180c23981b5005f) (w 0x10e2e980f7085e 0x10bc0da802f0365 0x83431d402f81ee 0x174c21780f700ba)))) (q (q (q (w 0x1402fc0250052 0x15e09c805680c3 0x49407281c509d5 0x1543c4805900ae) (w 0x1374084810f007e 0xabc07b805d00c2 0x106c393826d056e 0xbc0ab87d50b9e)) (q (w 0x1401280290086 0x15c119863a8053 0x17402f81090fba 0x98c15982ad01ee) (w 0x1bac023802505e2 0x3dc01487370fa6 0x1cbc3148005800a 0xc142f44005800a))) (q (q (w 0x142f78005004b 0xa617e8676800b 0x5bc203840b0215 0x142f78641025a) (w 0xbec04d402f8c52 0x1dec2c04043805e 0x101c2d585db0bc6 0x10c3e1830505f6)) (q (w 0x16217802f000a 0x1ff417d82e30bd1 0xbc2178005060a 0x188c182802e800b) (w 0xf5c0244005800a 0x10e1518240805f 0xe5437186e90411 0x16c03d886c80af)))))) (q (q (q (q (q (w 0x17e3d6823e80b3 0x1a82030c6f70f65 0x12f2034c6af071e 0xc0c33b409b8012) (w 0x1a2419c8060814b 0x16c0518005014a 0x184014869880c3 0x1244211875e80c3)) (q (w 0x18602d80a300c2 0x26a05cc0ad0f65 0xc14344409b801e 0x18400287170606) (w 0x18617e83050d32 0x184070c2fb0ced 0x19da07ec0610cea 0x46405c410180c2))) (q (q (w 0x17a400280fd0c76 0x1182002c10100c2 0x18ea030c1d50e0e 0x1bea05cc3050232) (w 0x12431d40fd8536 0xcc311410187ae 0x18ec24886790e72 0xc0417d86750ce6)) (q (w 0x1a0431d8491013a 0x1a14002867b0202 0x27618280338172 0x16a05cc1e100b5) (w 0x942f7406980d2 0x36c0ef819a804b 0x42e24286ae8203 0x532015c02b00b5)))) (q (q (q (w 0xbe42f441198872 0x17a2094c0270bda 0x17ba096c5ef05fe 0x17ac01285fb0252) (w 0xbfc2f74025825a 0xfec16f879c8253 0x1c042a584ad07fa 0x16a096c06f0a86)) (q (w 0x61402d407b80f6 0x4c60f2805a825f 0x16a067c0cf00b5 0x67402d41378336) (w 0x5460ef805a8273 0x16a0aac1a100b5 0x1c402d41578332 0x1d603a805a80e3))) (q (q (w 0x16a0b5c42900b5 0x35402d4173884e 0x6060c0805a81ab 0x16a0c1c18300b5) (w 0x36c02d40d781ae 0x3960c580e481b7 0x16a0c2c83300b5 0x1fec02d4199906e)) (q (w 0x67644f805a8337 0x16a0d0c18b1185 0xce402d41a391ce 0x1f603e805a8363) (w 0x16a0e2c27900b5 0x62c0cb4085810a 0x48e091805a832f 0x16a0c5c18b0b05))))) (q (q (q (q (w 0x174402d41d98ca6 0x78615d805a83bf 0x16a0f2c72b00b5 0x146c02d41f9876e) (w 0x836130805a8413 0x16a031c06300b5 0x37c02d407780ee 0xb6016805a81bf)) (q (w 0x16a0e4c1c900b5 0x65436b405b8202 0xe3402f41018d4a 0x113c1ca83b510e2) (w 0x150437985430dd2 0x8da02fc5490a6e 0x17c0cac6a30ef6 0x1a7c22185430a5a))) (q (q (w 0x78c34386590b7e 0x8cc1be81d68467 0xca419082708467 0xdf4296805e847f) (w 0x906062862680bf 0x231c10a816d0ae9 0x74412081e30916 0x13843138177039a)) (q (w 0x90634384470a96 0x79435183210209 0x11ac36c82a7046e 0x138431386590d3e) (w 0x1bcc2a186e90a96 0x78c22784470a82 0x7d42df824103c2 0x9040f081e30c4e)))) (q (q (q (w 0x17b431380870b7e 0x2bc05886d8820b 0x43c02586ec815f 0x204223854b0966) (w 0x4140ad84e501e2 0x2cc27c40b18d0e 0x1a6c3b1869d11a2 0x16bc05881e30466)) (q (w 0x111c2a086f30bda 0x2c611b83d7020a 0x154a0f0c1df0bd9 0x4640f141e586fa) (w 0xf5c2df823703ca 0x2e40f04119820a 0x2c408c869b046e 0x16fc0828195020a))) (q (q (w 0x8043b086a68163 0x111c2a186e90382 0x124c10b821903a2 0x4162f686a302de) (w 0x21c40df81431239 0x1ba40b283b507b6 0x20842a485370a86 0x111410385410de6)) (q (w 0x8bc02b4119889e 0xe5437488710e42 0x50e40983d080af 0x5960ea80c9031d) (w 0x192a0c7c6fd11a1 0x2b4343419581fe 0x11641978476837f 0xbe431d41c1886e))))))) (q (q (q (q (q (q (w 0x1e443a9815283c3 0x8dc2cd41538e02 0x8ce11d82ec845f 0x17b211bc0d706a1) (w 0x1a62120c6a5013a 0x1a92082c63f020a 0x41631f81050092 0x95a123c4130eb5)) (q (w 0x26c0d082290572 0x68611e882b05a6 0x26a0aec07b02b9 0x18a204dc2d305a2) (w 0x31c2d4871b01ea 0x5bc3a48111027a 0xc4c2c8413d8c82 0x4f4114c0650e0a))) (q (q (w 0xae404d84bf04d6 0x8da125c2ff057e 0x8f412580d707ce 0x5742c8423784d6) (w 0xc4c039870482bb 0x4a411b859100e7 0xafc15c809b097e 0x13c09e409b85fe)) (q (w 0x1cc38280790b52 0x164417f82290626 0x1ce17f815d05fe 0x1e611e807b03b1) (w 0x1d413d804f0a69 0x1e418c870500fa 0x20ac06b8529097e 0x1cc17f809b047a)))) (q (q (q (w 0x5bc24483f080eb 0xbfc04d83c70c82 0xe4c03f83ee80f3 0x1bcc320816f048e) (w 0x1ad422385410dce 0x26c17f82f70d32 0x12240b4407980f2 0x8c40d7407d82de)) (q (w 0x23c01d86e70de6 0x228c314854103da 0xeb40a08901088e 0x1f41f786c30d6a) (w 0x103c20d864102de 0xa1c11980bf0746 0x1cc03a8079097e 0x1ab432e809b084a))) (q (q (w 0xee17f82f70d32 0x8cc2b581a101ad 0xec20c82d10e9e 0x1acc17f85ef084a) (w 0x1aca01dc2ff0606 0x23740ab407385fe 0x18e03181b280eb 0x228a03cc0db02a9)) (q (w 0x55203ec3ad03ea 0x1044108407f8f0a 0x2fe0ad80248137 0x1d52019c0330bd1) (w 0x1bba06dc5b1000a 0x68c012412983d6 0xee419182a4827b 0x47637986e7023a))))) (q (q (q (q (w 0x92069c0d30049 0x3dc012415583be 0x20c045849681ef 0x1bb401a81fa8107) (w 0x12d425d80830f4a 0x16241b84035819a 0x12b401a408386da 0x111c2a584e10966)) (q (w 0x189401386268117 0x5dc04540cd8c52 0x56e47e80248117 0x9206ac0d50049) (w 0x33c01241118222 0x35e06b8024819f 0x57624981610431 0x92083c1070049))) (q (q (w 0x33c06040f381e6 0x406080869482c3 0x920b4c6d10049 0xdec00041238246) (w 0x27604e80248343 0x68e24884850d69 0x92086c10d0049 0x10542d241af8e92)) (q (w 0x15da0ecc3310796 0x19dc3648159058a 0x3bc25541598b86 0x6042da802481df) (w 0x3d607a802483bf 0x7ae1ce877f02cd 0x9220f6c23909f9 0x89441381ed05fe)))) (q (q (q (w 0x9c04e85d883db 0x15a429f81ed09fe 0x45a0f6c5a9044a 0x5cc02d411782d6) (w 0x7ee1c2853a80b7 0x72a0d6c21d0359 0x10d404141cb843a 0x6f61bc81bc8107)) (q (w 0x9208ec24f0239 0x344012416382c6 0x5b60b6802481a3 0x920b7c16f0049) (w 0x13c012405380a6 0x3c60788024809f 0x9206cc0d90049 0x424012405180a2))) (q (q (w 0x9608780248213 0x43e0b980d706a5 0x214a10ec0f706e1 0x20b40da422580a6) (w 0x10f410e42298872 0x54113836a843b 0x147411583df0782 0x8ce2b485a8802b)) (q (w 0x8de04f80490a31 0x5211cc0f10c91 0x4842d44015886a 0x8cc07c853e8243) (w 0x19ba090c12109fe 0x4860908237846e 0x16a200ac0150a39 0x8cc29f8237004e)))))) (q (q (q (q (q (w 0x8cc13f853e848f 0x45c1134249846e 0x9242a68045043a 0xde42a78015022f) (w 0x8dc090822b013e 0x45a113c24709fe 0x8dc090822b013e 0x45e00a824709fe)) (q (w 0x14620d6c1ad068d 0x1db4124c54d008a 0x27c00d80170497 0x11242a584b30242) (w 0x6e11b82330a7e 0xd2c00c81cb0495 0x12e427381ad0036 0x13d410d84cf098a))) (q (q (w 0x12cc1238121013e 0xcdc0cf86e30a96 0x150c374844f03d6 0x150408b854f023a) (w 0x8cc29f82270892 0x23c0bf4019846e 0xeec17586d90e8a 0xb3422a831d0802)) (q (w 0x13d4227819f0032 0x1bcc37385430242 0x150408b854f066e 0x8cc29f82270892) (w 0x1fb429f4019846e 0x6e2a086e70466 0x7b412682250ad9 0x6f20bfc3df09fa)))) (q (q (q (w 0xbbc15381eb0a5e 0x23c0bf87bb03ce 0x1ba404f84f50436 0x6c29386e70a86) (w 0x150408b854f0032 0x8cc29f82270892 0x48404f8249046e 0x48408784fb046e)) (q (w 0x64a00cc1ed0456 0x5e03580a1002e 0x6e01186df0465 0x43447880d10db5) (w 0x27e07b87f08047 0x1b6c13180470ae1 0x1b9c3f64117843a 0x1e920c9c55102ff))) (q (q (w 0xfec04786f506be 0x6f62458684835b 0x19d40de80ad0c45 0x7a420d86e0837b) (w 0xdd404081b30372 0x1bcc373843d01ee 0xc9c22385410397 0x79e33d80ad0c46)) (q (w 0x79c193837b031d 0x79e06c8108831f 0x25e07a80970365 0x20f20f5c1ff042d) (w 0x150427086f307d2 0x7b622281f50a96 0x39409281870045 0x940868163017e))))) (q (q (q (q (w 0x7438f402381ee 0x74c0bc401d803e 0x3ee21c80fa81cb 0x3261cf80c90691) (w 0x5e6358803b0ced 0x61e355871506f6 0x86e34482f70ced 0x8960ff816f0429)) (q (w 0x1ae401f83a509b5 0x96c007832f05aa 0xe1f0800b0006 0x8a2005c1ff012d) (w 0x55a01fc3c901e2 0x4fa04bc21102c2 0x8402a40f381e6 0x6dc0b182108043))) (q (q (w 0x11f422d83cd024a 0x2400c405588f6 0x482004c013001e 0x3e0088007001a) (w 0x4ec00181030211 0x1b419686b9039e 0xf243a1889d001e 0xe161816f07e2)) (q (w 0x4e09a813b0221 0x189a036c0010ce9 0xc32081c6250002 0xfd401c41218882) (w 0x1e4410582e08073 0x1c04037813583ba 0x304109413b8a86 0x122c05c821902c6)))) (q (q (q (w 0x85422d8168827f 0x7a4465416188f6 0x162a0b0c1d102c2 0x5843724169829a) (w 0x5a624581690c46 0x12b40b480690ae5 0x185c221854b09c2 0xcb431d848b086e)) (q (w 0x7320b4c121105e 0x84083416182c2 0x84404b88290126 0x4fc0a880cf00d2) (w 0x18ec0b7848b0386 0x149427088c68043 0x110c0bb858b0a96 0xc401081d70c46))) (q (q (w 0xf5c0b786b9022a 0x122c196882f02d2 0x86339863b0242 0xc6010861700d9) (w 0xc41eb80f90209 0x6a2010c6730042 0x18ec01080310b6e 0x134c0a940218ce6)) (q (w 0xc6223854302ee 0xc2034c13b088d 0xbe4320403187ae 0x30c320406d8042) (w 0x1e42036c06d0882 0x106c03f406580ca 0x5cc1a8834f045a 0x9a400983a880ff)))))))) (q (q (q (q (q (q (q (w 0x35c087834f0476 0x34123409382e6 0x1dda04bc011000e 0x4d2082c7010dd2) (w 0x110a087c5430e02 0x1b407f837b0276 0x150c00f85028243 0x111c037808b03ba)) (q (w 0xcfc30f81210c5a 0x138c0c68790803f 0x15c1d880fc8243 0x242c07481d3072a) (w 0x65c3548563025a 0x1b8c07f86ad0d56 0x14dc2a085270a86 0x18a4331844b0a92))) (q (q (w 0x7e30f806d003e 0x15e01382f90161 0x7e0368021003e 0x3b406980fb0819) (w 0xd941b1835101ce 0x1dfc22f821f0726 0x8b41fb83fb0596 0xb8416e81d303aa)) (q (w 0x1ba438081a5020a 0x110c2a085270a86 0x3f60b6820e81db 0x14c07e82390049) (w 0x1742bb80fd82da 0x43c225410583fe 0x1b400f81050316 0xdec35541058042)))) (q (q (q (w 0x1b407f8105025b 0x1aa41ca8790820b 0x1b407f8105032e 0x3b2082c02105f2) (w 0x1c3c00f805d00de 0x1a7434f806d01fe 0xb7200fc1050002 0x138c23283f7031a)) (q (w 0x1ba438087ab072a 0x110c2a1801f0d36 0x1b407f81050002 0xdec07c869c803f) (w 0x41403680ff003e 0x3b601380b0803f 0x35c05c819b0125 0x1b400f80210b22))) (q (q (w 0x2e4032815681f3 0xe541a480c70b22 0x3e435586a9066e 0x3fc22185430dc6) (w 0x3fc096806d003e 0x8417c801f80da 0x10e4091815481f3 0x3e4076801e820b)) (q (w 0xe4071401f80da 0x152c25684e10e96 0x150c26985410a4e 0x1a2201cc177088a) (w 0x2fc40340e3803e 0x75405a40f9842e 0x2d62b1871b01ca 0xe426981d30939))))) (q (q (q (q (w 0x5c0a380b500ce 0x1a1c04786ef0356 0x138425984ad05f2 0x5dc222854b0a86) (w 0x1a341bd86550d1e 0x38c19f802101fe 0x163201cc01f00da 0x2d63128439029a)) (q (w 0x7c02e80e30072 0x2cc048403980da 0x12740be82f90d0e 0x149c00e808d01d2) (w 0x138425686e90dce 0x59c2a585430a82 0x1a3c0bb844502ca 0x1a3419b837b0caa))) (q (q (w 0xe434580e3072a 0x8403680ff003e 0x7c02e80e3016a 0x4fc2c6403980da) (w 0x1b401c80e300bb 0x1bc018401f803e 0x5bc0f5801f0c52 0xc6036801f0912)) (q (w 0xc407681d70005 0x7c24483d70042 0xe6344803180da 0x1bbc0f485250b19) (w 0xf24223854b09c2 0xb0c00183f10d0e 0x5bc01086250072 0x3c036801f0912)))) (q (q (q (w 0x19242c640038062 0xc0ff8225007e 0x7c244800f0062 0x25c2dd400380da) (w 0x7c00181a8801f 0x30a001c00f00da 0x110431d864105f2 0x58c0688108803f)) (q (w 0x5437583cd01ba 0x1b7c3d782450836 0x7fc07b809f0016 0xc00784670c46) (w 0x1e04045400b803e 0x4843a640218f3a 0xc634086790efa 0xcfc010c06f0041))) (q (q (w 0x187c0bb83590062 0x1c042a584ad034a 0x82018c4470a86 0xd64340803106fa) (w 0x69430f81770006 0x150c380854b095a 0x872005c00b088e 0x1d9a010c09f0836)) (q (w 0x84037879100d2 0xc6001801f04b2 0xb841ca801d0069 0x13840bb806f0f22) (w 0x1c042a584ad0966 0xd6401884470a86 0x964010861f01fe 0x2e001800b003e)))))) (q (q (q (q (q (w 0x6cc01080470105 0x27c20d80f703fe 0x7600f80030c46 0x1bc32f810f088d) (w 0x58c01240318206 0xf3400a80dd00a2 0x106c0c486eb04ba 0x27c01087af048a)) (q (w 0x7401881ff01ee 0x7c001800f08ce 0xdc34c401d8016 0xd64005801d032e) (w 0x764004400b8006 0x261e084890382 0x7c00181590015 0x27c20b87cc8017))) (q (q (w 0x7417c8622803b 0xc00f800b01da 0x152c2708160803b 0x122c196801d088e) (w 0x2c076800f086a 0x1d2005c003003e 0xd3c1a983970522 0x7619d80d702e6)) (q (w 0x5602780510029 0x7e1ca80650109 0x22010c33b0125 0x5bc24483c1051e) (w 0x8400f86a88013 0x190400486b10cee 0x52004c0030016 0xea402d8013025e)))) (q (q (q (w 0x5cc1a783530522 0x1d5c00e833b01ae 0xc23386990002 0x56400486410016) (w 0x784000c0030c82 0x862004c0010156 0x154060816302a2 0x2424580ed065a)) (q (w 0x10d4007800b0002 0x2634480018006 0x400482f90ce5 0x7fc07c822e8017) (w 0x1104005863d0916 0x3e0048001001e 0x12dc00fc03d0699 0x1ac03387a5028e))) (q (q (w 0x1a1c3778037011e 0x150427086e70016 0x3c31284470a96 0x432a800306b2) (w 0x2402e863c8007 0x1e2000c0030002 0xe5a001c1730262 0x1dc06f40098336)) (q (w 0x3e0c1845c8017 0x210a005c0b90015 0x3400c402183a6 0x19da003c011000e) (w 0x417b800105ea 0x14406c8110801b 0x9606981108023 0x1c82018c00d0d09))))) (q (q (q (q (w 0x1a0a01ac7d705d2 0xbe4341403980e6 0x6447681e6807b 0x44c36f836d04be) (w 0x10fc19d80f7043a 0x11e003814c807f 0x1b6a02ac0070ef5 0x16e003866502c6)) (q (w 0x1760e981d50991 0x492032c03d0d65 0x1c0db4069800e 0x1b6003864880d7) (w 0x1bc203ac0070351 0x1c36d4077800e 0x20e003838280f3 0x42a045c007029d))) (q (q (w 0x1c031408d800e 0x246003811680c7 0x3e2049c0070209 0x1c07e4097800e) (w 0x2d600385248157 0x48a011c0070045 0x1c07d40d1800e 0x96407b836e800f)) (q (w 0x376242877281b3 0x25a06fc0e100c9 0xbf4032405b80b6 0x57c088406581be) (w 0xf3c04840df8212 0x3dc3d3836d022a 0xb92048c33b087a 0xc9c46885650a22)))) (q (q (q (w 0x1f9c008814481c3 0x8d43d381fd017e 0x4621e80f70676 0x18ca070c2c901c1) (w 0x3dc3d340e38122 0x19440a08633087a 0xcec1c080210e42 0x138437386f30ab6)) (q (w 0x142c28085090d7a 0x141416e83950736 0x1cc34a806f0592 0x19435286cb0cda) (w 0x1b1436b844f0da6 0x1bc16485048043 0x841cc80390d2a 0x1b4c03286a50d06))) (q (q (w 0x1a92010c6d7089e 0x172072c0650326 0x4ac0f9850f0446 0x113c0bb808f01de) (w 0x1af407182cd063a 0x1b2c072811f08c6 0x1b14326844f0da6 0x19435280210dae)) (q (w 0xb740bf850080bb 0x174039869500de 0x1943528021059a 0x1cc07086948043) (w 0x19435280210d06 0x1a0a010c6d30dae 0x54011405d85fe 0x56233809f0312))))))) (q (q (q (q (q (q (w 0x23c01c86d50d29 0x166a01cc0650d4a 0x18cc21c86b3008e 0x86010864d0072) (w 0x18cc01080550b35 0x86359864d0072 0x50a01cc1630181 0x102c40585e5056a)) (q (w 0x6ea02ac44d080a 0x94c41884610646 0x12b4379855d11a2 0x5dc0d3819109a2) (w 0x82039c44f075e 0x1b204ec591013a 0x62036c2170402 0x82028c051009e))) (q (q (w 0x27e0108301014a 0x372032c0650d31 0xe6411840a5885a 0x74c0ea850d0a0a) (w 0xb242278073034e 0x5b4036808c80e7 0x1cc0d186b50aee 0x65c356865d011e)) (q (w 0x1aaa036c0050d56 0x152039c00501c2 0x10cc03986b50346 0x1904002806d0c52) (w 0x27401080650d12 0x16a02ac195013e 0xcc010405b8922 0x154010830500aa)))) (q (q (q (w 0x1904017c021005e 0x86010802f0132 0xfc048402f818a 0xfe21c80468067) (w 0x6c089841b0179 0x3dc0b781af0212 0x193c006863e8037 0x1a6400686b4808f)) (q (w 0x1560bb879e801b 0x10fc04a818909b1 0x18ec00d862280cb 0x1b643a80208037) (w 0x8e01186df00a1 0x1a2008c0110d35 0x3dc00a80070fbe 0x1460c38688800f))) (q (q (w 0x179a018c0310ce9 0x1e003801501a6 0x5a00ac0010d2d 0x17c0104073838e) (w 0x6c33d405f8a86 0x44313401b8cea 0x18a400380008023 0x1aac33b86410d6a)) (q (w 0x75c31140078042 0x75c066408d8c76 0xe74426408f8c7a 0xfc2c540918efe) (w 0xfe31d86850c46 0x8a04ac08d0ced 0x18a412c80f707f2 0x1aac33b86410d32))))) (q (q (q (q (w 0x19843be85448047 0x19ec31d86230066 0xce1eb84670042 0x18fc008c0110d39) (w 0x364312409985f2 0xeb417f868d0d0e 0x2641ca837d0232 0x2661eb84670042)) (q (w 0x14c055802500f1 0x165435b857902da 0xf5c17c8010804b 0x14e0f0863e8023) (w 0x264223805f0022 0x8401780230066 0x18fa008c06d08ce 0xbe4313403385f2))) (q (q (w 0x8c019c03303ae 0x440ca802f0036 0x8fc3e040118042 0x149c37987ad0cd2) (w 0x150c2a082070dd2 0xf5c1bd88d3088a 0x1a6200dc44f0042 0x31c0ee40238436)) (q (w 0x282025c04b0222 0x8c037804b015e 0x152c2a084b30de6 0x654320844702de) (w 0x232011c0210036 0xca025c021018a 0x6c011804b005e 0x52008c0210022)))) (q (q (q (w 0x34018801b85fe 0xb6402b40238042 0x84018800d0046 0xe240088021008e) (w 0x18a40ad86a88023 0xbfc06640238d56 0x960e58024805f 0x94322815b0c85)) (q (w 0x17340c78023005e 0x1c84128877f077a 0x132c08d85310942 0x1cc1d68061099a) (w 0x7bc0fb884f024e 0xffc11083fb059e 0x11fc19380ad10ae 0x224173844f05ca))) (q (q (w 0x1bcc2a186e9095a 0x1b9c3f6854b0966 0x8e01084470a82 0x1c01f80270035) (w 0xfa003c3d70042 0x68400a83d705fe 0x2ac2bb40258042 0x1ad42c8862903fe)) (q (w 0x1c01286770c82 0x22400f40078046 0x229418f8036803f 0x68400d40258042) (w 0x1d14026401b8042 0x3aa017c76d0166 0x6c33e803789a6 0x5dc00b88a50a86)))))) (q (q (q (q (q (w 0x152c27084ad0966 0x6e0338021088e 0x19c00d86ad006d 0x7c400f8025005e) (w 0x1bbc09487a3002e 0x2240038177114a 0x1b9c2a184ad09c2 0x111c2a584b30a82)) (q (w 0x23a003c0230042 0x254173802705fe 0x84401d80828037 0x5bc00081ff0ee2) (w 0x190435a85910c52 0x65401080950036 0xfdc05b88b28037 0x1540b78061016a))) (q (q (w 0x18ec34281bd0b16 0x12b417382ff0cfa 0x5dc0d285430dd2 0x138437781e9114a) (w 0x111c2a086e70a96 0xde010806f002a 0x15401d80c90d51 0xdc356867700a2)) (q (w 0xd640d6806f002a 0x7c400f8025005e 0x1bbc09487a3002e 0x65400d8177114a) (w 0x1b8c3738023000e 0x150427084b3095a 0x224223854b0a86 0x18fa003c0210022)))) (q (q (q (w 0xbfc31d40118162 0x6e0a481fa802f 0x3a00fc6f70d19 0xebc0f6400f800e) (w 0x8e05f80688043 0x162012c19b069d 0xc5c1d4402f800e 0x106c03d800309de)) (q (w 0x23243a78591000e 0x1c1eb80d7047a 0x19d2001c1790cee 0xbc2c5403785ea) (w 0xc17f802f8c76 0x19da001c00701ae 0x22c0204037806e 0xee07a8109021a))) (q (q (w 0x9201fc0e7103d 0x4440b981330026 0x62009c00701ae 0x1c05c820903b6) (w 0x4440098022804b 0x2c09b804f0306 0x1c06b81730172 0x1ba426b807e8017)) (q (w 0x1712009c0070e02 0xe5a011c1570336 0x66c0888025009e 0x5cc05c816f02ae) (w 0x9600380d70006 0x8e00381730045 0x8a004c00902ad 0x5cc004402383a2))))) (q (q (q (q (w 0x4e2004c0070006 0x1c0a84041800e 0x12e0038156808f 0x5aa026c00700f5) (w 0x1c0b9404f800e 0x156003818080a3 0x1aa02bc0070309 0x1c0cc4059800e)) (q (w 0x186003807480bf 0x672015c0070055 0x1c0d84067800e 0x1b600381c480d7) (w 0x7e2037c0070109 0x1c1064073800e 0xb6003802c80eb 0x722022c0070089))) (q (q (w 0x1c1214079800e 0x1c6003807080f7 0x18a03fc0070171 0x1c06b4063800e) (w 0x21600380d48107 0x24a044c007019d 0x1c0aa408b800e 0x24e003813c811f)) (q (w 0x34204ac00703bd 0x1c00e4099800e 0x20c0118462800f 0x1ba422780030d12) (w 0x1ad400ec4470a86 0x1902011c0030002 0x8e01186b30092 0x113c37488610025)))) (q (q (q (w 0xe8c00780da8027 0x10ec079888f00d2 0x1b1419d807905b6 0x1dca007c08300a2) (w 0x20c001848d00e6 0x2410183ec80d3 0xeb431d849302de 0x150c37480831146)) (q (w 0x8c17c81f5088e 0xa9c00d84988013 0x6e227846d1146 0x417c80090d09) (w 0x37a004c0230006 0x5bc1ac81090aae 0x24326800f0926 0x2601182fb0106))) (q (q (w 0x30c007c30500d1 0x9411740698006 0x960348003001e 0x260ca80230012) (w 0x4a034c2f90c51 0x189422385430106 0x18a417d86330006 0x1fc02040138012)) (q (w 0x3e00786328083 0x18c40018013019a 0x3a009c0090c52 0x18a400986350002) (w 0x2600180090c62 0x19dc00e82fd0d65 0x4e0018306801f 0x1904009800b0b21))))))))) (q (q (q (q (q (q (w 0x3e007800907ae 0x3a003c2f9000d 0x185c010401385f2 0x19ec009800907ae) (w 0xbec00986830026 0xf5c0018007001e 0x6fa003c00f0012 0x9c00840138006)) (q (w 0x1c00780030026 0xc005822e8023 0x119c080401387ae 0x1e0088003000e) (w 0x1cc3b984910c75 0xc0418007060a 0x5434a4007801e 0x3600686b2801f))) (q (q (w 0xc4327800b0b39 0x241eb80030002 0x1c006803d000e 0x1a9400086a68017) (w 0x2e00380030016 0x3600080270d69 0x1acc34180130185 0x2400582e7001a)) (q (w 0x260018007001e 0x1fc04b80390431 0x294320400b8916 0x3600380090d6a) (w 0x2400685c90a0d 0x78a003c00700a2 0x1c03440098002 0x340038622801b)))) (q (q (q (w 0x3343108632801b 0x1e0038003001a 0x15403380710031 0x422006c0070126) (w 0x18f40b7805901e2 0x23c04180030d26 0x2643204011800e 0x784003808f087e)) (q (w 0x1c047843f0132 0x5601180250027 0x9c04c84330da5 0x8c00a86a30c96) (w 0x1c04780110026 0x3600685868023 0x3c4083829300c5 0xc31e8059017e))) (q (q (w 0x1c049808f0106 0x1a9c1bd87e8802b 0x1aca00ec69d0d4a 0x7600e86ab0342) (w 0xc000808b0c99 0xb400e4021800e 0x44003808f03a2 0x4601080150026)) (q (w 0x30c076807f0b35 0x1c04780030022 0x32001c0150026 0xc21980990076) (w 0xe0038083011e 0x1e0e880c700ad 0x13c03a802b0031 0x15421f80950132))))) (q (q (q (q (w 0x2140328018801b 0x102008c0950112 0x5d42c8804f009a 0x111c2a584e102e2) (w 0x1904344800d0c52 0xdf41bc801a801b 0x150c2968721033e 0xca441e817b07fa)) (q (w 0x220c0a480a90642 0x7d42a086f3010e 0x111c2a584e10932 0x1ab432e86a90027) (w 0x112006c00d0006 0x1aa4006862903ca 0x1acc34c80030c82 0x3605686990052))) (q (q (w 0x1acc00680450c51 0x5632080490c82 0x6600186a903ca 0x1bcc40b803f09f1) (w 0x1aac1bb83af0a4e 0x15400a86a9000a 0x1acc00686290866 0x228200dc0030032)) (q (w 0x154428f883f000e 0x1aac00686290036 0xe5400c86b3000a 0x1e00186a9002a) (w 0xc34d800d85f2 0x5605680030cf2 0x190c00a81d70c55 0x18aa00cc003000e)))) (q (q (q (w 0x1c246801500be 0xc35d80190d7a 0x661bc8090802b 0x4a00dc0470135) (w 0x69430f81ed070a 0x6c03e86148027 0x119c029849302de 0x7600181a5000e)) (q (w 0x7400380330119 0x1fc0ae8076803b 0x652010c16f0926 0x34341401d803a) (w 0x1c17d801d0047 0x76003801d0482 0x9600e80ad0c39 0x215a014c0ad0039))) (q (q (w 0x150437986e70176 0x124c00d801d088e 0x119c012816f000e 0x12bc01a401b8006) (w 0x1bcc37383270fda 0x9600e84470a82 0x215a015c22105c9 0x67c012402d870a)) (q (w 0x1b8c19b8019023a 0xac22785430dd2 0x150437386f3005a 0x6600e8015088e) (w 0x49c257814b0085 0x9600e832710ae 0xb9401283fb033d 0x1bcc37385430032)))))) (q (q (q (q (q (w 0x5400e84470a82 0xc9c0e586448033 0x6c00c837903ae 0x742238541000e) (w 0xbfc0034015802a 0x842cd40198d06 0x5600380150c9a 0xc14014805f0c45)) (q (w 0x6540038015091a 0x6e01b8672802b 0x76001800d0cf1 0xdf4009800d0035) (w 0x34311801d002a 0x4e17d8022801b 0x34009401b800e 0x1b42c9400d800e))) (q (q (w 0x25404c80110096 0x343218003087e 0x6c00a81e50006 0x340f2869a801b) (w 0x341208003002a 0x2b4315400d800e 0x540f28003001a 0x1a2c03d85928023)) (q (w 0x3400380270c86 0x540f280030022 0x3425380148023 0x18cc056800c8027) (w 0xc04003401b8022 0x18b2010c01b003b 0x1a2a011c62501c2 0xc006801501c2)))) (q (q (q (w 0x14006801f0026 0x6c00280210046 0x1652009c00d002a 0x3400a858d01c2) (w 0x6600880188037 0x1a5400a80e10019 0x3200fc0110032 0x20400c8695040a)) (q (w 0x3dc0da81e90372 0x7c362843d00aa 0x74008c0130022 0x1c07087f88033) (w 0x64008800d002a 0x191402d801a801b 0x4c0038019001a 0x29c002c011000a))) (q (q (w 0x2417c8684800f 0x1b5c35a800705b2 0x1340374007800a 0x3600b86408013) (w 0x3c003819500c2 0x340074011800a 0x24354400d800a 0x164400180070016)) (q (w 0x140078011001a 0xc17f86788013 0xbfc44b802e8007 0xe541be84470a86) (w 0x4400780090006 0x1740074003800a 0xe00280030d66 0xc16c80010d65))))) (q (q (w 0x2c2cd4009800e 0xb6400080090c9a 0x28c000c0070006 0x403586b48007) (w 0x32a003c0050006 0x40018007060a 0xa 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h16 h20 h28 h36 h44 h46 h58 h59 h62 h64 h79 h92 h108 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u14 := (R u16 (R u15 (R u12 Z778 12) 15) 16)
  have u8 := (R u16 (R u15 (R u12 Z782 12) 15) 16)
  have u32 := (R u16 (R u15 (R u12 Z783 12) 15) 16)
  have u48 := (R u16 (R u15 (R u12 Z784 12) 15) 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722680 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1588,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4035 u32 32)⟩,⟨Z512,(R u101 Z1898 101),Z3263,(R Z4110 u36 36)⟩,⟨Z985,(R u108 Z2261 108),Z3707,Z985⟩,⟨(R u121 Z1265 121),Z2700,(R (R Z3943 u14 14) u20 20),(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z63 65),(R u37 (R u1 Z1677 1) 37),(R u121 Z2974 121),Z4052⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u37 Z1969 37),Z3325,Z4128⟩,⟨(R u85 Z1069 85),(R u15 Z2398 15),Z3776,(R u85 Z1069 85)⟩,⟨Z1339,Z2776,(R Z3982 u20 20),Z1339⟩⟩,⟨⟨(R u65 Z117 65),Z1755,Z3052,(R (R Z4070 u32 32) u48 48)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2051,Z3505,Z4149⟩,⟨Z1129,Z2551,Z3858,Z1129⟩,⟨(R u21 Z1452 21),Z2837,(R Z3999 u48 48),(R u21 Z1452 21)⟩⟩,⟨⟨(R u65 Z446 65),Z1811,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4088⟩,⟨Z930,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3579,Z930⟩,⟨Z1217,Z2613,Z3881,Z1217⟩,⟨Z1538,Z2888,(R Z4018 u20 20),Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1603 u79 79),(R u121 Z2933 121),Z4039⟩,⟨(R u15 (R u12 Z519 12) 15),(R u37 Z1906 37),Z3299,(R Z4115 u48 48)⟩,⟨(R (R Z1037 u92 92) u116 116),(R u108 (R Z2272 u76 76) 108),Z3713,(R (R Z1037 u92 92) u116 116)⟩,⟨(R u121 Z1277 121),(R u37 (R u21 Z2720 21) 37),(R Z3948 u14 14),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z68 65),(R u101 (R u65 Z1703 65) 101),(R u121 Z2982 121),(R Z4056 u48 48)⟩,⟨(R Z719 u80 80),(R u37 Z1974 37),Z3333,(R Z4133 u48 48)⟩,⟨(R u21 Z1080 21),(R u15 Z2402 15),Z3789,(R u21 Z1080 21)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z2803 u126 126),Z3986,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),Z1761,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z4074 u32 32)⟩,⟨Z901,(R u57 Z2067 57),Z3521,Z4155⟩,⟨(R u21 Z1142 21),(R Z2563 u58 58),Z3862,(R u21 Z1142 21)⟩,⟨(R u85 Z1482 85),Z2841,Z4003,(R u85 Z1482 85)⟩⟩,⟨⟨(R u12 Z463 12),(R u108 Z1859 108),(R (R Z3232 u59 59) u64 64),Z4095⟩,⟨Z954,(R (R Z2191 u44 44) u59 59),Z3633,Z954⟩,⟨Z1222,Z2639,Z3886,Z1222⟩,⟨Z1553,Z2905,(R (R Z4022 u20 20) u36 36),Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1654 u92 92),(R u121 Z2937 121),Z4043⟩,⟨Z528,(R u101 Z1937 101),Z3309,Z4119⟩,⟨(R (R Z1041 u92 92) u116 116),Z2359,Z3719,(R (R Z1041 u92 92) u116 116)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u101 (R u85 Z2746 85) 101),(R (R Z3952 u14 14) u48 48),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z87,Z1730,(R u121 Z3028 121),Z4061⟩,⟨(R u16 (R u15 Z731 15) 16),(R u101 Z1996 101),Z3351,(R Z4137 u48 48)⟩,⟨(R u85 Z1103 85),Z2425,Z3825,(R u85 Z1103 85)⟩,⟨Z1387,Z2812,Z3991,Z1387⟩⟩,⟨⟨Z183,Z1785,(R u62 (R u57 Z3111 57) 62),(R Z4079 u36 36)⟩,⟨Z921,(R u121 Z2096 121),Z3563,Z4161⟩,⟨(R u85 Z1159 85),(R Z2590 u116 116),Z3873,(R u85 Z1159 85)⟩,⟨Z1500,Z2855,Z4008,Z1500⟩⟩,⟨⟨Z491,(R u37 Z1885 37),(R Z3237 u59 59),Z4102⟩,⟨Z967,(R u108 Z2205 108),Z3645,Z967⟩,⟨Z1231,(R Z2644 u116 116),(R Z3905 u8 8),Z1231⟩,⟨(R u15 Z1570 15),(R Z2910 u116 116),(R Z4026 u20 20),(R u15 Z1570 15)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1658 u80 80) u92 92),(R u121 Z2942 121),Z4047⟩,⟨(R (R Z560 u76 76) u79 79),Z1957,Z3318,(R Z4124 u48 48)⟩,⟨(R u85 Z1062 85),(R Z2379 u126 126),Z3756,(R u85 Z1062 85)⟩,⟨(R Z1335 u92 92),(R u62 Z2767 62),(R Z3957 u14 14),(R Z1335 u92 92)⟩⟩,⟨⟨(R u1 Z102 1),Z1749,(R u121 Z3038 121),(R Z4066 u32 32)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2043,Z3495,Z4143⟩,⟨(R u85 Z1108 85),Z2511,Z3830,(R u85 Z1108 85)⟩,⟨(R Z1391 u92 92),Z2823,Z3995,(R Z1391 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),Z1799,(R u121 Z3143 121),Z4083⟩,⟨Z925,Z2117,Z3572,Z925⟩,⟨Z1182,Z2594,Z3877,Z1182⟩,⟨Z1527,(R Z2880 u64 64),Z4012,Z1527⟩⟩,⟨⟨Z503,(R u101 Z1892 101),Z3259,(R Z4106 u36 36)⟩,⟨Z972,(R u108 Z2254 108),Z3665,Z972⟩,⟨(R u57 Z1242 57),Z2649,(R Z3911 u8 8),(R u57 Z1242 57)⟩,⟨Z1580,(R u57 Z2925 57),(R Z4030 u20 20),Z1580⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1592,(R u121 Z2930 121),Z4036⟩,⟨(R u12 Z515 12),(R u101 Z1901 101),Z3296,(R Z4111 u36 36)⟩,⟨Z988,(R u108 Z2263 108),Z3708,Z988⟩,⟨(R u121 Z1268 121),(R u37 (R u21 Z2710 21) 37),(R Z3944 u14 14),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z64 65),(R u37 (R u1 Z1678 1) 37),(R u121 Z2976 121),(R Z4053 u36 36)⟩,⟨Z650,(R u37 Z1970 37),Z3327,Z4129⟩,⟨(R u85 Z1073 85),Z2399,Z3780,(R u85 Z1073 85)⟩,⟨(R Z1340 u92 92),Z2791,Z3983,(R Z1340 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),Z1757,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z4071 u32 32)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2054,Z3506,Z4150⟩,⟨(R u21 Z1131 21),Z2553,Z3859,(R u21 Z1131 21)⟩,⟨(R u21 Z1458 21),Z2838,(R Z4000 u48 48),(R u21 Z1458 21)⟩⟩,⟨⟨(R u65 Z447 65),Z1813,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),Z4090⟩,⟨Z932,Z2152,Z3598,Z932⟩,⟨Z1219,(R Z2615 u59 59),Z3882,Z1219⟩,⟨Z1540,Z2889,(R (R Z4019 u20 20) u32 32),Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1605 u79 79),(R u121 Z2934 121),Z4040⟩,⟨(R u12 Z520 12),(R u37 Z1908 37),Z3300,Z4116⟩,⟨(R Z1038 u116 116),(R u108 (R Z2273 u76 76) 108),Z3715,(R Z1038 u116 116)⟩,⟨Z1288,(R u101 (R u85 Z2736 85) 101),(R (R Z3949 u14 14) u36 36),Z1288⟩⟩,⟨⟨(R u65 Z69 65),(R u101 (R u65 Z1704 65) 101),(R Z2998 u126 126),Z4057⟩,⟨(R Z721 u80 80),Z1983,Z3337,(R Z4134 u48 48)⟩,⟨(R u21 Z1081 21),Z2411,Z3794,(R u21 Z1081 21)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z2804 u126 126),(R Z3987 u32 32),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z141,Z1763,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z4075 u32 32)⟩,⟨(R Z904 u20 20),(R u57 Z2070 57),Z3524,Z4156⟩,⟨(R u21 Z1144 21),(R Z2565 u58 58),Z3864,(R u21 Z1144 21)⟩,⟨(R u85 Z1487 85),Z2849,Z4004,(R u85 Z1487 85)⟩⟩,⟨⟨(R u12 Z473 12),(R u108 Z1862 108),(R (R Z3233 u59 59) u64 64),Z4096⟩,⟨Z956,(R (R Z2193 u44 44) u59 59),Z3635,Z956⟩,⟨Z1223,(R Z2641 u116 116),(R Z3898 u8 8),Z1223⟩,⟨(R u15 Z1565 15),(R Z2906 u116 116),(R Z4023 u20 20),(R u15 Z1565 15)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1655 u80 80) u92 92),(R u121 Z2938 121),Z4044⟩,⟨(R u15 Z531 15),(R u101 Z1938 101),Z3310,Z4120⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2362,Z3721,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2753,(R Z3953 u14 14),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z88,Z1732,(R u121 Z3029 121),Z4062⟩,⟨(R u16 (R u15 Z734 15) 16),(R u101 Z1997 101),Z3439,(R Z4138 u48 48)⟩,⟨(R u85 Z1104 85),(R u108 Z2473 108),Z3826,(R u85 Z1104 85)⟩,⟨(R Z1388 u92 92),Z2813,Z3992,(R Z1388 u92 92)⟩⟩,⟨⟨Z186,(R Z1788 u36 36),(R u62 (R u57 Z3112 57) 62),(R Z4080 u36 36)⟩,⟨Z922,(R u121 Z2100 121),Z3564,Z4162⟩,⟨(R u85 Z1166 85),(R Z2591 u116 116),Z3874,(R u85 Z1166 85)⟩,⟨(R u62 Z1507 62),Z2856,Z4009,(R u62 Z1507 62)⟩⟩,⟨⟨Z492,(R u37 (R Z1888 u5 5) 37),Z3246,(R Z4103 u36 36)⟩,⟨Z969,Z2222,Z3651,Z969⟩,⟨Z1232,(R Z2645 u116 116),(R (R Z3906 u8 8) u36 36),Z1232⟩,⟨Z1571,(R Z2911 u116 116),(R Z4027 u20 20),Z1571⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1659,(R u121 Z2943 121),Z4049⟩,⟨(R (R Z561 u76 76) u79 79),(R u37 Z1959 37),Z3319,Z4125⟩,⟨(R u85 Z1064 85),Z2382,Z3763,(R u85 Z1064 85)⟩,⟨(R Z1336 u92 92),(R u62 Z2768 62),(R Z3958 u14 14),(R Z1336 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),Z1750,(R u121 Z3039 121),(R (R Z4067 u32 32) u36 36)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2044,Z3498,Z4144⟩,⟨(R u85 Z1109 85),(R u121 Z2516 121),Z3833,(R u85 Z1109 85)⟩,⟨(R Z1392 u92 92),Z2824,Z3996,(R Z1392 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),Z1800,(R u121 Z3144 121),Z4084⟩,⟨Z927,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3574,Z927⟩,⟨Z1213,Z2600,Z3878,Z1213⟩,⟨Z1529,(R Z2881 u64 64),Z4015,Z1529⟩⟩,⟨⟨Z504,(R u101 Z1894 101),Z3260,(R Z4107 u36 36)⟩,⟨Z980,(R u108 Z2255 108),Z3668,Z980⟩,⟨(R u57 Z1248 57),Z2652,(R Z3913 u8 8),(R u57 Z1248 57)⟩,⟨Z1583,(R u57 Z2926 57),(R Z4031 u20 20),Z1583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1597,(R u121 Z2931 121),Z4037⟩,⟨(R u12 Z516 12),(R u101 (R Z1904 u69 69) 101),Z3297,(R Z4113 u36 36)⟩,⟨Z1016,(R u108 Z2266 108),Z3710,Z1016⟩,⟨(R u121 Z1271 121),(R u37 (R u21 Z2716 21) 37),(R Z3945 u14 14),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z65 65),(R u101 (R u65 Z1692 65) 101),(R u121 Z2980 121),Z4054⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1971 37),Z3328,Z4130⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u15 Z2400 15),Z3783,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1341,Z2792,Z3984,Z1341⟩⟩,⟨⟨(R u65 Z128 65),Z1758,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z4072 u32 32)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2056,Z3517,Z4151⟩,⟨(R u21 Z1133 21),Z2560,Z3860,(R u21 Z1133 21)⟩,⟨(R u85 Z1475 85),Z2839,Z4001,(R u85 Z1475 85)⟩⟩,⟨⟨Z459,Z1848,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z4092⟩,⟨Z934,Z2168,Z3613,Z934⟩,⟨Z1220,(R Z2616 u59 59),Z3883,Z1220⟩,⟨Z1543,Z2894,(R Z4020 u20 20),Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1641,(R u121 Z2935 121),(R Z4041 u48 48)⟩,⟨(R u12 Z521 12),(R u37 Z1911 37),Z3307,Z4117⟩,⟨(R (R Z1039 u92 92) u116 116),(R u108 (R Z2275 u76 76) 108),Z3716,(R (R Z1039 u92 92) u116 116)⟩,⟨Z1305,(R u101 (R u85 Z2742 85) 101),(R Z3950 u14 14),Z1305⟩⟩,⟨⟨(R u65 Z70 65),Z1712,(R u121 Z3026 121),Z4058⟩,⟨(R Z723 u80 80),(R u101 Z1985 101),Z3339,(R Z4135 u48 48)⟩,⟨(R u21 Z1083 21),Z2414,Z3816,(R u21 Z1083 21)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2806,(R Z3988 u32 32),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z1765,(R (R Z3100 u92 92) u116 116),(R Z4076 u32 32)⟩,⟨(R Z906 u20 20),(R u57 Z2076 57),Z3525,Z4157⟩,⟨(R u85 Z1156 85),(R Z2588 u116 116),Z3866,(R u85 Z1156 85)⟩,⟨(R u85 Z1488 85),Z2850,Z4006,(R u85 Z1488 85)⟩⟩,⟨⟨(R u12 Z474 12),(R Z1867 u116 116),(R (R Z3234 u59 59) u64 64),Z4097⟩,⟨(R Z957 u20 20),(R (R Z2194 u44 44) u59 59),Z3639,(R Z957 u20 20)⟩,⟨Z1225,(R Z2642 u116 116),(R Z3899 u8 8),Z1225⟩,⟨Z1566,(R Z2907 u116 116),(R Z4024 u20 20),Z1566⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1656 u80 80),(R u121 Z2939 121),Z4045⟩,⟨Z554,(R u101 Z1939 101),(R Z3314 u126 126),Z4121⟩,⟨(R u85 Z1060 85),Z2370,Z3722,(R u85 Z1060 85)⟩,⟨Z1331,(R u62 Z2764 62),(R Z3954 u14 14),Z1331⟩⟩,⟨⟨(R u1 Z91 1),(R Z1734 u36 36),(R u121 Z3036 121),Z4064⟩,⟨Z830,(R u101 Z1998 101),Z3488,(R Z4140 u48 48)⟩,⟨(R u85 Z1106 85),(R Z2485 u80 80),Z3827,(R u85 Z1106 85)⟩,⟨(R Z1389 u92 92),Z2814,(R Z3993 u36 36),(R Z1389 u92 92)⟩⟩,⟨⟨(R Z189 u76 76),Z1797,(R u57 Z3117 57),Z4081⟩,⟨Z923,(R u121 Z2102 121),Z3569,Z4164⟩,⟨(R u85 Z1168 85),Z2592,Z3875,(R u85 Z1168 85)⟩,⟨(R u62 Z1518 62),Z2858,Z4010,(R u62 Z1518 62)⟩⟩,⟨⟨Z495,(R u101 Z1889 101),Z3252,(R Z4104 u36 36)⟩,⟨Z970,(R u108 Z2250 108),Z3661,Z970⟩,⟨Z1235,Z2646,(R Z3908 u8 8),Z1235⟩,⟨(R u15 Z1572 15),(R u57 Z2923 57),(R Z4028 u20 20),(R u15 Z1572 15)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),(R Z4050 u32 32)⟩,⟨(R (R Z563 u76 76) u79 79),(R u37 Z1960 37),Z3321,Z4126⟩,⟨(R u85 Z1065 85),Z2394,Z3769,(R u85 Z1065 85)⟩,⟨(R Z1337 u92 92),(R u62 Z2770 62),(R Z3960 u14 14),(R Z1337 u92 92)⟩⟩,⟨⟨(R u1 Z104 1),Z1752,(R u121 Z3040 121),(R Z4068 u32 32)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2045,Z3500,Z4145⟩,⟨(R u85 Z1111 85),Z2537,Z3835,(R u85 Z1111 85)⟩,⟨Z1393,Z2829,Z3997,Z1393⟩⟩,⟨⟨(R u65 Z441 65),Z1801,(R u121 Z3150 121),(R Z4085 u48 48)⟩,⟨Z928,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3575,Z928⟩,⟨Z1215,Z2604,Z3879,Z1215⟩,⟨Z1532,(R Z2885 u64 64),Z4016,Z1532⟩⟩,⟨⟨Z505,(R u101 Z1895 101),Z3261,(R Z4108 u36 36)⟩,⟨Z982,(R u108 Z2257 108),Z3670,Z982⟩,⟨(R u57 Z1251 57),Z2658,(R Z3941 u14 14),(R u57 Z1251 57)⟩,⟨Z1584,(R u57 Z2927 57),(R Z4033 u20 20),Z1584⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1600 u79 79),(R u121 Z2932 121),(R Z4038 u36 36)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1905,Z3298,Z4114⟩,⟨(R Z1036 u92 92),(R u108 (R Z2271 u76 76) 108),Z3712,(R Z1036 u92 92)⟩,⟨(R u121 Z1274 121),(R u37 (R u21 Z2719 21) 37),(R (R Z3946 u14 14) u32 32),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z67 65),(R u101 (R u65 Z1698 65) 101),(R u121 Z2981 121),Z4055⟩,⟨(R Z718 u80 80),(R u37 Z1972 37),Z3331,Z4132⟩,⟨(R u21 Z1078 21),(R u15 Z2401 15),Z3784,(R u21 Z1078 21)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2795,Z3985,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z129 65),Z1760,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4073 u32 32)⟩,⟨Z883,Z2057,Z3519,Z4153⟩,⟨(R u21 Z1140 21),(R Z2562 u58 58),Z3861,(R u21 Z1140 21)⟩,⟨(R u85 Z1481 85),Z2840,Z4002,(R u85 Z1481 85)⟩⟩,⟨⟨(R u12 Z462 12),(R u108 Z1853 108),Z3211,Z4093⟩,⟨Z936,Z2170,Z3632,Z936⟩,⟨Z1221,(R Z2618 u59 59),Z3885,Z1221⟩,⟨(R Z1550 u126 126),Z2901,(R Z4021 u20 20),(R Z1550 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1653 u80 80) u92 92),(R u121 Z2936 121),Z4042⟩,⟨(R u12 Z522 12),(R u101 Z1934 101),Z3308,Z4118⟩,⟨(R (R Z1040 u92 92) u116 116),Z2276,Z3718,(R (R Z1040 u92 92) u116 116)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u101 (R u85 Z2745 85) 101),(R Z3951 u14 14),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z71 65),Z1729,(R u121 Z3027 121),Z4060⟩,⟨(R u16 (R u15 Z730 15) 16),(R u101 Z1987 101),Z3341,(R Z4136 u48 48)⟩,⟨(R u21 Z1085 21),Z2420,Z3820,(R u21 Z1085 21)⟩,⟨Z1384,Z2811,Z3990,Z1384⟩⟩,⟨⟨Z177,Z1782,(R u62 (R u57 Z3106 57) 62),(R Z4078 u32 32)⟩,⟨Z920,(R u57 Z2080 57),Z3557,Z4160⟩,⟨(R u85 Z1157 85),(R Z2589 u116 116),Z3868,(R u85 Z1157 85)⟩,⟨Z1496,Z2851,Z4007,Z1496⟩⟩,⟨⟨(R u12 Z475 12),(R u37 Z1875 37),(R (R Z3236 u59 59) u64 64),Z4098⟩,⟨(R Z959 u20 20),(R (R Z2195 u44 44) u59 59),Z3644,(R Z959 u20 20)⟩,⟨Z1226,(R Z2643 u116 116),(R (R Z3903 u8 8) u32 32),Z1226⟩,⟨(R u15 Z1569 15),(R Z2908 u116 116),(R (R Z4025 u20 20) u48 48),(R u15 Z1569 15)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1657 u80 80) u92 92),(R u121 Z2941 121),Z4046⟩,⟨Z558,(R u101 Z1941 101),Z3317,Z4123⟩,⟨(R u85 Z1061 85),Z2373,Z3724,(R u85 Z1061 85)⟩,⟨Z1334,Z2766,(R Z3956 u14 14),Z1334⟩⟩,⟨⟨(R u1 Z92 1),(R Z1735 u36 36),(R u121 Z3037 121),(R Z4065 u32 32)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2000 101),Z3491,Z4141⟩,⟨(R u85 Z1107 85),(R u57 Z2490 57),Z3829,(R u85 Z1107 85)⟩,⟨(R Z1390 u92 92),Z2815,(R Z3994 u36 36),(R Z1390 u92 92)⟩⟩,⟨⟨(R Z403 u80 80),Z1798,(R u57 Z3118 57),Z4082⟩,⟨Z924,Z2112,Z3570,Z4166⟩,⟨(R u85 Z1170 85),(R Z2593 u116 116),Z3876,(R u85 Z1170 85)⟩,⟨(R (R Z1521 u14 14) u32 32),Z2859,Z4011,(R (R Z1521 u14 14) u32 32)⟩⟩,⟨⟨Z502,(R u101 Z1890 101),Z3258,(R (R Z4105 u36 36) u48 48)⟩,⟨Z971,(R u108 Z2251 108),Z3663,Z971⟩,⟨(R u57 Z1239 57),Z2648,(R (R Z3909 u8 8) u48 48),(R u57 Z1239 57)⟩,⟨(R u15 Z1573 15),(R u57 Z2924 57),(R Z4029 u20 20),(R u15 Z1573 15)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 (R u1 Z1672 1) 37),(R u121 Z2945 121),Z4051⟩,⟨(R u16 (R u12 Z566 12) 16),(R u37 Z1961 37),Z3322,Z4127⟩,⟨(R u85 Z1068 85),(R u15 Z2395 15),Z3775,(R u85 Z1068 85)⟩,⟨(R Z1338 u92 92),(R u62 Z2771 62),(R Z3981 u20 20),(R Z1338 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),Z1754,(R u121 Z3041 121),(R Z4069 u32 32)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2049,Z3501,Z4147⟩,⟨(R u85 Z1112 85),Z2541,Z3854,(R u85 Z1112 85)⟩,⟨(R u21 Z1449 21),Z2830,Z3998,(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z443 65),Z1808,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),(R Z4086 u48 48)⟩,⟨Z929,(R (R Z2141 u44 44) u58 58),Z3578,Z929⟩,⟨Z1216,Z2610,Z3880,Z1216⟩,⟨Z1537,Z2887,(R Z4017 u20 20),Z1537⟩⟩,⟨⟨(R Z507 u76 76),(R u101 Z1896 101),Z3262,(R Z4109 u36 36)⟩,⟨Z983,(R u108 Z2260 108),Z3680,Z983⟩,⟨Z1256,(R (R Z2670 u20 20) u36 36),(R Z3942 u14 14),Z1256⟩,⟨Z1586,(R u57 Z2928 57),Z4034,Z1586⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

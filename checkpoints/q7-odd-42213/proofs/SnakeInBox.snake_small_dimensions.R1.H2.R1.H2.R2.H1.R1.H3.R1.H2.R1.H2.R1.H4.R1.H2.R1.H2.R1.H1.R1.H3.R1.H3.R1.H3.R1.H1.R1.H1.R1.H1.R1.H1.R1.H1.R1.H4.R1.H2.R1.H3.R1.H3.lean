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
private def s2722680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362632278) (lf 57349) (lf 57349)) (lf 12684992677) (lf 16040845519) (lf 3080313)) (node (node (lf 113811198713999) (lf 12885590080) (lf 113811198713999) (lf 113811198713999)) (lf 1387141674136125476) (lf 794709) (lf 3178765)) (node (node (lf 1261025489326342152) (lf 126459138850916) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 69823350956091) (lf 61029942616103) (lf 3162443)) (node (lf 10773348923200854310916) (lf 918844288368394372) (lf 140203907735727) (lf 3219847))) (node (node (node (lf 1409359877) (lf 12080971828) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 132506252353741) (lf 1007677)) (node (node (lf 5570207763) (lf 15033172035) (lf 5570207763) (lf 5570207763)) (lf 1396149973036711958) (lf 6510338127) (lf 3227941)) (node (node (lf 720662262378037388) (lf 17047576702) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115691372719) (lf 1108016365720617126) (lf 3408215)) (node (lf 56628540203047) (lf 8486430125394151096454) (lf 141303419363565) (lf 10939924496))) (node (node (node (lf 1006706695) (lf 100067638165556) (lf 1006706695) (lf 1006706695)) (lf 97318524493969) (lf 1761367) (lf 9445881521099733975230)) (node (node (lf 3556941829) (lf 15034024032) (lf 3556941829) (lf 3556941829)) (lf 12685107355) (lf 1144036915530088654) (lf 3326257)) (node (lf 270353) (lf 11806208975238779502624) (lf 1925347) (lf 3424613)) (node (lf 97318121824421) (lf 1794255) (lf 1666398938913718322) (lf 10940022812))) (node (node (node (lf 1140924423) (lf 12214362166) (lf 1140924423) (lf 1140924423)) (lf 1466419) (lf 16644833494) (lf 3187075)) (node (node (lf 450583) (lf 17046683732) (lf 450583) (lf 450583)) (lf 4094074925) (lf 59930162520101) (lf 3375425)) (node (lf 123708011454609) (lf 680003) (lf 1067481769849749676) (lf 3375473)) (node (lf 1925293) (lf 1062963875027648652) (lf 16712114357) (lf 139648446742556)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302156388) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 53331750412305) (lf 140754200477940)) (node (node (lf 44533509398537) (lf 126456722931776) (lf 44533509398537) (lf 44533509398537)) (lf 99517816152213) (lf 794653) (lf 3490067)) (node (node (lf 153933775552520) (lf 136354743648356) (lf 153933775552520) (lf 153933775552520)) (lf 4362592303) (lf 61029808136231) (lf 3293515)) (node (lf 99517145063557) (lf 47834057990151) (lf 131407143362735) (lf 3441021))) (node (node (node (lf 4630683653) (lf 1597608) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 132506252353681) (lf 69826438225983)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 135801968320663) (lf 8523604059) (lf 3227943)) (node (lf 846764701413179532) (lf 140200551833775) (lf 66528037642343) (lf 3539287)) (node (lf 100617059377319) (lf 14027399367) (lf 141303419117745) (lf 105562780467216))) (node (node (node (lf 4764852231) (lf 13423247412) (lf 4764852231) (lf 4764852231)) (lf 106114751766697) (lf 1540282755446358038) (lf 141304358969585)) (node (node (lf 83418980840616371454885892) (lf 1925320) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 9224227824150620029082) (lf 1585320401457250336) (lf 3391797)) (node (lf 6509830161) (lf 141300197744829) (lf 62129722662957) (lf 3408231)) (node (lf 792726454291169416) (lf 1053962173398220994) (lf 2007251) (lf 105563585773596))) (node (node (node (lf 110510650499207) (lf 117659958689846) (lf 110510650499207) (lf 110510650499207)) (lf 3959873587) (lf 778331) (lf 3260675)) (node (node (lf 5838921751) (lf 14362173526) (lf 5838921751) (lf 5838921751)) (lf 106115557187765) (lf 13134568226422340206660) (lf 3506497)) (node (lf 303139) (lf 1728707) (lf 62129856897071) (lf 3359091)) (node (lf 1925307) (lf 6375989319) (lf 16712130791) (lf 12080930868)))) (node (node (node (node (lf 1597573) (lf 1335403) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 12396644407632502292496) (lf 8523833435)) (node (node (lf 97316510998665) (lf 136352327729216) (lf 97316510998665) (lf 97316510998665)) (lf 1098981675319574692) (lf 12839366270349736509468) (lf 3408153)) (node (node (lf 119857237680274) (lf 131956831289446) (lf 119857237680274) (lf 119857237680274)) (lf 69823216705591) (lf 13208364209366475784230) (lf 3211601)) (node (lf 125906229502117) (lf 12027736546106338197510) (lf 1974385) (lf 3359103))) (node (node (node (lf 13221568645) (lf 15033761888) (lf 13221568645) (lf 13221568645)) (lf 62126769446959) (lf 5839151123) (lf 1720444884026638398)) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (lf 1107986125593821334) (lf 8523604047) (lf 3244331)) (node (lf 6375612439) (lf 1144019871287656622) (lf 1621361844068098150) (lf 3375457)) (node (lf 127005875314855) (lf 936859236700815496) (lf 1153054011731607728) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 125356405981236) (lf 10134560903) (lf 10134560903)) (lf 132504104607917) (lf 14967038151) (lf 141304358904001)) (node (node (lf 98966516703378) (lf 14362001492) (lf 98966516703378) (lf 98966516703378)) (lf 4362575931) (lf 1153045214564843680) (lf 3522869)) (node (lf 6509830173) (lf 869299194305052832) (lf 7315693613) (lf 3539303)) (node (lf 385069) (lf 630853) (lf 2023635) (lf 117658213859356))) (node (node (node (lf 110512261177481) (lf 12214689846) (lf 110512261177481) (lf 110512261177481)) (lf 12550840499) (lf 14967070875) (lf 3416479)) (node (node (lf 5838921751) (lf 139652339056726) (lf 5838921751) (lf 5838921751)) (lf 106115557138589) (lf 13134568226422339960868) (lf 3195205)) (node (lf 1351843) (lf 46734412128261) (lf 69826438291535) (lf 3375481)) (node (lf 4094042157) (lf 7449731087) (lf 17114783959) (lf 12886237248)))) (node (node (node (node (lf 1335443) (lf 16643981347) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 114912858284177) (lf 16846119099)) (node (node (lf 7674638256168252833928) (lf 688195) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1098981675319459988) (lf 53332690001999) (lf 3522841)) (node (node (lf 2214830101) (lf 16108052592) (lf 2214830101) (lf 2214830101)) (lf 8523341879) (lf 1108016365720846534) (lf 3473749)) (node (lf 8412490009117514285188) (lf 127007083520135) (lf 13577312605488510992464) (lf 3473791))) (node (node (node (lf 13221666949) (lf 1925288) (lf 13221666949) (lf 13221666949)) (lf 11215908654132681342992) (lf 981902380672499858) (lf 140204578824383)) (node (node (lf 46732801122323) (lf 17046683715) (lf 46732801122323) (lf 46732801122323)) (lf 4094124083) (lf 140202699612375) (lf 3457327)) (node (lf 10551960982613844475918) (lf 35738356260897) (lf 876643) (lf 3514795)) (node (lf 127005875298439) (lf 1679555) (lf 1007667) (lf 15771762704))) (node (node (node (lf 11208417415) (lf 131953475846196) (lf 11208417415) (lf 11208417415)) (lf 7084346957107568115856) (lf 16711950551) (lf 141303956119745)) (node (node (lf 188435) (lf 876628) (lf 188435) (lf 188435)) (lf 4362575925) (lf 15504023779) (lf 3506487)) (node (lf 53330676293649) (lf 1153027620231053472) (lf 132507057823917) (lf 3309933)) (node (lf 10994736881380318609442) (lf 15906513101) (lf 1859763) (lf 10469859356))) (node (node (node (lf 95118293082253) (lf 139650191573046) (lf 95118293082253) (lf 95118293082253)) (lf 12550824083) (lf 745557) (lf 3383707)) (node (node (lf 117657878806662) (lf 15772418144) (lf 117657878806662) (lf 117657878806662)) (lf 864795044787617948) (lf 1099004218327990436) (lf 3211591)) (node (lf 1351717) (lf 125907840344261) (lf 140203907735783) (lf 3473785)) (node (lf 7315365933) (lf 16040730831) (lf 16577650871) (lf 1638563))))) (node (node (node (node (node (lf 155653) (lf 15033172003) (lf 155653) (lf 155653)) (lf 11611185293) (lf 16040714383) (lf 25233924200)) (node (node (lf 113261375774854) (lf 117660629778496) (lf 113261375774854) (lf 113261375774854)) (lf 1387141674136125460) (lf 6510256157) (lf 3244301)) (node (node (lf 1261025489326342152) (lf 15301697636) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 35738356211759) (lf 57731273252903) (lf 3195211)) (node (lf 99517413531813) (lf 1026932878448541828) (lf 132507191861423) (lf 3375485))) (node (node (node (lf 2483101701) (lf 12215189558) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 132506252353737) (lf 892989)) (node (node (lf 82814444134824463330082835) (lf 15033983072) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396146124410372118) (lf 8523620447) (lf 3309861)) (node (node (lf 846764701413228692) (lf 136355548954736) (lf 846764701413228692) (lf 846764701413228692)) (lf 140200686117047) (lf 9076870067985174806694) (lf 3424599)) (node (lf 56628540137479) (lf 8486466157489704943750) (lf 132507192107217) (lf 11275468816))) (node (node (node (lf 1543577607) (lf 105565196386356) (lf 1543577607) (lf 1543577607)) (lf 132503030849705) (lf 52232641470535) (lf 9445881521099197104318)) (node (node (lf 5704425477) (lf 15302459492) (lf 5704425477) (lf 5704425477)) (lf 16845873339) (lf 1843297) (lf 3227955)) (node (lf 532513) (lf 1441187619047604256) (lf 2056427) (lf 3457381)) (node (lf 97318121808009) (lf 1925327) (lf 2023669) (lf 11275567132))) (node (node (node (lf 1140924421) (lf 13087719478) (lf 1140924421) (lf 1140924421)) (lf 3691421747) (lf 16644751560) (lf 3195139)) (node (node (lf 712727) (lf 123159664394326) (lf 712727) (lf 712727)) (lf 4094074909) (lf 55531981545509) (lf 3408193)) (node (lf 123156108116112) (lf 811075) (lf 1957999) (lf 3408241)) (node (lf 1433763) (lf 5436465223) (lf 16443547829) (lf 1376291)))) (node (node (node (node (lf 1106053) (lf 15435874339) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 62128917192781) (lf 1040507)) (node (node (lf 82209907356971112272592904) (lf 12885778496) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 103915996881045) (lf 696397) (lf 3522835)) (node (node (lf 153933775536136) (lf 139653278580836) (lf 153933775536136) (lf 153933775536136)) (lf 69823350956079) (lf 13208364209916567371846) (lf 3342667)) (node (lf 125906229469349) (lf 56630151012359) (lf 8855513644349823500462) (lf 3473789))) (node (node (node (lf 4630814725) (lf 1638568) (lf 4630814725) (lf 4630814725)) (lf 16040452239) (lf 8855446076609906966728) (lf 1720444884832075870)) (node (node (lf 12013723795) (lf 1925187) (lf 12013723795) (lf 12013723795)) (lf 855784546461073558) (lf 69825364418639) (lf 3309863)) (node (lf 2214813719) (lf 864796144299327662) (lf 66528037642341) (lf 3178845)) (node (lf 96218610196615) (lf 13490512009) (lf 1153054011731837136) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 12080283700) (lf 2617434119) (lf 2617434119)) (lf 97318390276241) (lf 1540278906820018198) (lf 141304358969569)) (node (node (lf 99516339626131) (lf 16107765872) (lf 99516339626131) (lf 99516339626131)) (lf 1548349) (lf 15101321377) (lf 3424565)) (node (lf 6510092321) (lf 106115691323553) (lf 7584194637) (lf 3424615)) (node (lf 92919873962120) (lf 5436448837) (lf 2007219) (lf 10469531676))) (node (node (node (lf 110512261111943) (lf 123157516910646) (lf 110512261111943) (lf 110512261111943)) (lf 3691405331) (lf 745555) (lf 3293443)) (node (node (lf 5838659603) (lf 15772336214) (lf 5838659603) (lf 5838659603)) (lf 106115557187741) (lf 13134568226422340206628) (lf 3522881)) (node (lf 319523) (lf 1859779) (lf 69826572574799) (lf 3391859)) (node (lf 1053944579064430754) (lf 7449731143) (lf 16712130775) (lf 12214255651)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 12396716465226540220432) (lf 8523833403)) (node (node (lf 7674638247921714299016) (lf 139650862661696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1098981675319574676) (lf 1826911) (lf 3424537)) (node (node (lf 119859250946194) (lf 136354877866086) (lf 119859250946194) (lf 119859250946194)) (lf 8523341883) (lf 127008828350631) (lf 3375445)) (node (lf 125905692565637) (lf 127007486189767) (lf 62129856716849) (lf 3383707))) (node (node (node (lf 11074117765) (lf 15302197348) (lf 11074117765) (lf 11074117765)) (lf 35737416605713) (lf 14698602707) (lf 14093884496544365527102)) (node (node (lf 1946329107) (lf 16107724912) (lf 1946329107) (lf 1946329107)) (lf 1107989974220062870) (lf 140202833862875) (lf 3260715)) (node (lf 6375858209) (lf 1144019321196298414) (lf 1925227) (lf 3440993)) (node (lf 127004935774343) (lf 647245) (lf 1153054011597390000) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 126455917625396) (lf 11208302727) (lf 11208302727)) (lf 106114751733905) (lf 14430036119) (lf 141304358772929)) (node (node (lf 98966046916740) (lf 15033172052) (lf 98966046916740) (lf 98966046916740)) (lf 4094124085) (lf 1859683) (lf 3359031)) (node (lf 4362346513) (lf 1153027620231151792) (lf 7315497005) (lf 3211625)) (node (lf 876589) (lf 7315497029) (lf 2023603) (lf 123155772080156))) (node (node (node (lf 900799099506311300) (lf 15772074038) (lf 900799099506311300) (lf 900799099506311300)) (lf 12148170899) (lf 1126021967331868826) (lf 3449251)) (node (node (lf 47832446984199) (lf 125359358771296) (lf 47832446984199) (lf 47832446984199)) (lf 106115557073053) (lf 1099008066820260036) (lf 3227973)) (node (lf 1368227) (lf 55531042021381) (lf 69826438291503) (lf 3408249)) (node (lf 7315267629) (lf 100949364644900102929432590) (lf 17114783927) (lf 1597475)))) (node (node (node (node (lf 1597587) (lf 16644333688) (lf 1597587) (lf 1597587)) (lf 91277957943850287122137102) (lf 132506252353743) (lf 1144052309766652090)) (node (node (lf 1204243) (lf 1597524) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 69825498701911) (lf 3490079)) (node (node (lf 4093911069) (lf 16643981419) (lf 4093911069) (lf 4093911069)) (lf 8523341871) (lf 1108016365720846502) (lf 3490133)) (node (lf 8412526040113556504708) (lf 127008023109831) (lf 13577312605488510992432) (lf 3506559))) (node (node (node (lf 13221798021) (lf 16107503728) (lf 13221798021) (lf 13221798021)) (lf 11216124835161333678124) (lf 5704933445) (lf 140203773386943)) (node (node (lf 1946329093) (lf 17047249022) (lf 1946329093) (lf 1946329093)) (lf 8254890043) (lf 140202699579599) (lf 3178801)) (node (lf 1318945) (lf 35738356162593) (lf 1007723) (lf 3539297)) (node (lf 6715398561535624495238) (lf 1794253) (lf 811091) (lf 136349106503696))) (node (node (node (lf 13355901063) (lf 136351522422836) (lf 13355901063) (lf 13355901063)) (lf 8855301943827497320616) (lf 16711868617) (lf 141303419248833)) (node (node (lf 3691175955) (lf 1925204) (lf 3691175955) (lf 3691175955)) (lf 35738221912093) (lf 8634112179769926238370) (lf 3522871)) (node (lf 106113677893777) (lf 1153027620096835744) (lf 132507057627309) (lf 3211631)) (node (lf 1433773) (lf 15906480325) (lf 1728691) (lf 15771861020))) (node (node (node (lf 112710479126669) (lf 12885450816) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 6107602973) (lf 3178761)) (node (node (lf 117659959222418) (lf 131956428636256) (lf 117659959222418) (lf 117659959222418)) (lf 1564735) (lf 1099008066820014244) (lf 3227975)) (node (lf 55528894341157) (lf 112713432342661) (lf 132507192058063) (lf 3506553)) (node (lf 11879686309) (lf 14966972615) (lf 2039929) (lf 688163))))) (node (node (node (node (node (lf 155655) (lf 15033720928) (lf 155655) (lf 155655)) (lf 15906218149) (lf 1712209) (lf 25233924200)) (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 1387137825643986964) (lf 794701) (lf 3457297)) (node (node (lf 153933775552532) (lf 15772450916) (lf 153933775552532) (lf 153933775552532)) (lf 4362592311) (lf 61029808365639) (lf 3244363)) (node (lf 95119098552453) (lf 1630279) (lf 140203773452495) (lf 3391869))) (node (node (node (lf 4630585349) (lf 12886278208) (lf 4630585349) (lf 4630585349)) (lf 11745419407) (lf 123709085524113) (lf 208915397443644)) (node (node (lf 10134659219) (lf 15301640259) (lf 10134659219) (lf 10134659219)) (lf 1396149973036613654) (lf 69825364451415) (lf 3326245)) (node (node (lf 846764701413228684) (lf 139654083887216) (lf 846764701413228684) (lf 846764701413228684)) (lf 140200686117039) (lf 62129454243941) (lf 3473751)) (node (lf 10846928735012479320070) (lf 13490512069) (lf 141303419363505) (lf 98965710602256))) (node (node (node (lf 2617319431) (lf 12080144436) (lf 2617319431) (lf 2617319431)) (lf 106114751783057) (lf 52232641372183) (lf 9445881518900173848766)) (node (node (lf 5704687637) (lf 15436677222) (lf 5704687637) (lf 5704687637)) (lf 12819325083) (lf 6510338081) (lf 3277107)) (node (lf 794657) (lf 1441187618913386528) (lf 1941613) (lf 3539301)) (node (lf 792726454291169416) (lf 1794243) (lf 2056437) (lf 98966515908636))) (node (node (node (lf 1188959098322862084) (lf 13423263798) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3959857203) (lf 16644833480) (lf 3227907)) (node (node (lf 3691175943) (lf 125358687682646) (lf 3691175943) (lf 3691175943)) (lf 4094009373) (lf 57731139018789) (lf 3440961)) (node (lf 123158188531856) (lf 1614019) (lf 69826572574823) (lf 3457393)) (node (lf 1532079) (lf 6376005711) (lf 136355885383860) (lf 1376419)))) (node (node (node (node (lf 1204357) (lf 15436374118) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 62128917192721) (lf 1007707)) (node (node (lf 82209907429028706310520840) (lf 15772155968) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 134702322458773) (lf 696349) (lf 3277077)) (node (node (lf 102814874558611) (lf 15435915366) (lf 102814874558611) (lf 102814874558611)) (lf 8523358271) (lf 13208364209916567371814) (lf 3359055)) (node (lf 125905424130181) (lf 56630687883271) (lf 9372026984762365821102) (lf 3506557))) (node (node (node (lf 10000343173) (lf 1376340) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 5839167571) (lf 1720444884832075838)) (node (node (lf 14161207443) (lf 1597547) (lf 14161207443) (lf 14161207443)) (lf 1107989974220161190) (lf 6376054863) (lf 3162411)) (node (lf 4228128795) (lf 1144019871287689398) (lf 1621357445551800420) (lf 3342685)) (node (lf 127005338443943) (lf 13490495625) (lf 1153054011731837104) (lf 13422952464))) (node (node (node (lf 4764917767) (lf 117659824472116) (lf 4764917767) (lf 4764917767)) (lf 132503030833321) (lf 1540282755446259734) (lf 141304358969537)) (node (node (lf 99516339626117) (lf 16644636792) (lf 99516339626117) (lf 99516339626117)) (lf 35738222026805) (lf 15101206689) (lf 3473717)) (node (lf 2214830097) (lf 141300197744817) (lf 7584194605) (lf 3457383)) (node (lf 96768366002312) (lf 663629) (lf 2056439) (lf 13423050780))) (node (node (node (lf 110510650499205) (lf 125356540198966) (lf 110510650499205) (lf 110510650499205)) (lf 92484965266054652776169490) (lf 1007707) (lf 3326211)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 103916399665309) (lf 13134550210374361710628) (lf 3547567)) (node (lf 417827) (lf 1613893) (lf 69826572574767) (lf 3424627)) (node (lf 1417261) (lf 5302181903) (lf 16712130743) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 16107044899) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 123709085573321) (lf 17114816731)) (node (node (lf 7674638256168252850316) (lf 1638467) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1098977826827436180) (lf 53332690034775) (lf 3473689)) (node (node (lf 1286173) (lf 139653412798566) (lf 1286173) (lf 1286173)) (lf 4228309039) (lf 131407143297191) (lf 3391829)) (node (lf 125906229436549) (lf 127008023060679) (lf 62129722499121) (lf 3408255))) (node (node (node (lf 13221601413) (lf 15436415078) (lf 13221601413) (lf 13221601413)) (lf 62126769446957) (lf 14430134419) (lf 141304358887615)) (node (node (lf 3556941843) (lf 16643981379) (lf 3556941843) (lf 3556941843)) (lf 9076653868811560468630) (lf 140202833862871) (lf 3309867)) (node (lf 6375858199) (lf 1581121) (lf 893035) (lf 3473761)) (node (lf 127005875364007) (lf 12175328519692063703106) (lf 1007715) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 12080472116) (lf 13355786375) (lf 13355786375)) (lf 132504104607913) (lf 9076798001593970114710) (lf 141303956250849)) (node (node (lf 98966516703364) (lf 15301640276) (lf 98966516703364) (lf 98966516703364)) (lf 4094124061) (lf 6913040483) (lf 3408183)) (node (lf 6509830161) (lf 1153027620231151776) (lf 110016382146554406048989228) (lf 3228009)) (node (lf 876591) (lf 893005) (lf 2056419) (lf 125354795368476))) (node (node (node (lf 9887797121271134789636) (lf 131953610063926) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12550856883) (lf 6510305365) (lf 3514795)) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (lf 103915996946589) (lf 1099008066820260004) (lf 3293509)) (node (lf 1466531) (lf 11953868503918561476612) (lf 110620845065368920025317422) (lf 3424633)) (node (lf 4094009381) (lf 14027448519) (lf 16577781975) (lf 1597603)))) (node (node (node (node (lf 873787397950718084) (lf 17046683683) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 123709085556937) (lf 1007725)) (node (node (lf 1812111379) (lf 14362001475) (lf 1812111379) (lf 1812111379)) (lf 34638307680295) (lf 6510338135) (lf 3522847)) (node (node (lf 4093878293) (lf 16644923512) (lf 4093878293) (lf 4093878293)) (lf 106115691405495) (lf 1071983720075411622) (lf 3539285)) (node (lf 1368103) (lf 127008023044231) (lf 13577312605488242360368) (lf 3539327))) (node (node (node (lf 7231862348606289805445) (lf 16644374648) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11216124826914795126800) (lf 5704818709) (lf 9445881521099734106334)) (node (node (lf 3557007381) (lf 1638484) (lf 3557007381) (lf 3557007381)) (lf 8254906427) (lf 9371954918371161194702) (lf 3211569)) (node (lf 270365) (lf 1441187619047702576) (lf 1941739) (lf 3228003)) (node (lf 8486285992611741450374) (lf 1925325) (lf 811059) (lf 139647641436176))) (node (node (node (lf 13356032135) (lf 139650057355316) (lf 13356032135) (lf 13356032135)) (lf 8855234388183685070992) (lf 16711950537) (lf 1157564758318907584)) (node (node (lf 5838659603) (lf 16107044948) (lf 5838659603) (lf 5838659603)) (lf 4362575917) (lf 1876069) (lf 3178813)) (node (lf 123705863938193) (lf 565315) (lf 130307497500845) (lf 3285391)) (node (lf 1417379) (lf 13758931085) (lf 9224480056518695862450) (lf 131951865233436))) (node (node (node (lf 112711552966797) (lf 13087801408) (lf 112711552966797) (lf 112711552966797)) (lf 33538661834789) (lf 745501) (lf 3227913)) (node (node (lf 117659959222406) (lf 136354475212896) (lf 117659959222406) (lf 117659959222406)) (lf 35738356244535) (lf 1892455) (lf 3293511)) (node (lf 55528894275589) (lf 125907571875973) (lf 132507192058031) (lf 3539321)) (node (lf 12685025453) (lf 16040714439) (lf 25233924200) (lf 1335380))))) (node (node (node (node (node (lf 548883) (lf 15301640227) (lf 548883) (lf 548883)) (lf 15906349229) (lf 62128917192783) (lf 17249018101)) (node (node (lf 44531361898505) (lf 125357211287616) (lf 44531361898505) (lf 44531361898505)) (lf 1387141674136010772) (lf 6510190621) (lf 3522833)) (node (node (lf 153933104447496) (lf 131956697071716) (lf 153933104447496) (lf 153933104447496)) (lf 69823350956087) (lf 56631493189671) (lf 3260747)) (node (lf 125905692598437) (lf 56630687948871) (lf 140203773452463) (lf 3416479))) (node (node (node (lf 2483200005) (lf 1376323) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 132505178546321) (lf 2089087)) (node (node (lf 14161191059) (lf 15302418532) (lf 14161191059) (lf 14161191059)) (lf 105015642742935) (lf 6376087639) (lf 3211559)) (node (node (lf 846763051944411276) (lf 139654620758136) (lf 846763051944411276) (lf 846763051944411276)) (lf 140200551866551) (lf 66527500755045) (lf 3490135)) (node (lf 10847144907794593103878) (lf 110514274869385) (lf 141303419347121) (lf 100065222246416))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (lf 132504104607919) (lf 1540282755446358086) (lf 9408965512754617893054)) (node (node (lf 46732801122309) (lf 1638507) (lf 46732801122309) (lf 46732801122309)) (lf 16845889723) (lf 6510223393) (lf 3375413)) (node (lf 4362346513) (lf 106115691421873) (lf 7584194661) (lf 3359079)) (node (lf 96768366002340) (lf 1925339) (lf 2007267) (lf 100066027552796))) (node (node (node (lf 92918464454791) (lf 12214501430) (lf 92918464454791) (lf 92918464454791)) (lf 3557187603) (lf 1794139) (lf 3252619)) (node (node (lf 5838659591) (lf 126458199326806) (lf 5838659591) (lf 5838659591)) (lf 95507501207548606221221916) (lf 59930162274341) (lf 3473729)) (node (lf 1335331) (lf 1630403) (lf 62129856897103) (lf 3482023)) (node (lf 1925295) (lf 7449747535) (lf 17114800375) (lf 12080021539)))) (node (node (node (node (lf 1335429) (lf 1925155) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 12396716473473078771788) (lf 1007675)) (node (node (lf 82209907429036952849072136) (lf 131954281152576) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 846776247694688404) (lf 630813) (lf 3375385)) (node (node (lf 120407060603027) (lf 15772467302) (lf 120407060603027) (lf 120407060603027)) (lf 4228341815) (lf 13208337187768711561254) (lf 3178833)) (node (lf 99517413499013) (lf 12027664488512300269574) (lf 9372022478413690945710) (lf 3539325))) (node (node (node (lf 11074084997) (lf 14362673238) (lf 11074084997) (lf 11074084997)) (lf 35737416622097) (lf 6107619411) (lf 1720444884831944766)) (node (node (lf 7748434236364146507923) (lf 1925315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1107989974220161174) (lf 8523604055) (lf 3195179)) (node (lf 4228128791) (lf 1144019871287689390) (lf 1621361843598311524) (lf 3318163)) (node (lf 100616656707719) (lf 14027399305) (lf 1085498367919390896) (lf 9664364560))) (node (node (node (lf 4765048839) (lf 123157382692916) (lf 4765048839) (lf 4765048839)) (lf 106114751766673) (lf 14430134423) (lf 141304358904033)) (node (node (lf 85771907383428) (lf 17047289982) (lf 85771907383428) (lf 85771907383428)) (lf 35738222026781) (lf 17248821409) (lf 3506485)) (node (lf 4362346525) (lf 141300197744801) (lf 7315693645) (lf 3506535)) (node (lf 96768365985928) (lf 7315529805) (lf 2023651) (lf 10469670940))) (node (node (node (lf 110512261111941) (lf 126456051843126) (lf 110512261111941) (lf 110512261111941)) (lf 12282405043) (lf 8255168603) (lf 3350935)) (node (node (lf 5838659591) (lf 136353804124246) (lf 5838659591) (lf 5838659591)) (lf 106115557138605) (lf 13134568224772871192612) (lf 3178821)) (node (lf 811043) (lf 55531042086981) (lf 62129856700463) (lf 3252619)) (node (lf 3288703013) (lf 7449862223) (lf 17114783975) (lf 12885426211)))) (node (node (node (node (lf 1597575) (lf 16107462768) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 132505178595529) (lf 17114816699)) (node (node (lf 7674638256168252850312) (lf 1638595) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9002857884217955877012) (lf 69825498701915) (lf 3490073)) (node (node (lf 4093878299) (lf 16107044971) (lf 4093878299) (lf 4093878299)) (lf 69823216672815) (lf 135805189808295) (lf 3424597)) (node (lf 6641602578041397330052) (lf 118210990497927) (lf 62129454063665) (lf 3441023))) (node (node (node (lf 11074183301) (lf 1376363) (lf 11074183301) (lf 11074183301)) (lf 62126769446929) (lf 14698569875) (lf 140204578824415)) (node (node (lf 5704425491) (lf 16644595832) (lf 5704425491) (lf 5704425491)) (lf 4228358203) (lf 140202833862863) (lf 3326251)) (node (lf 10551960982613844508694) (lf 35738356260913) (lf 909419) (lf 3490145)) (node (lf 127005338427527) (lf 1695949) (lf 1007699) (lf 9664552976))) (node (node (node (lf 11208351879) (lf 15772057652) (lf 11208351879) (lf 11208351879)) (lf 132503030800529) (lf 15101255881) (lf 141303956250817)) (node (node (lf 1237015) (lf 15435874388) (lf 1237015) (lf 1237015)) (lf 35738221977645) (lf 106993846205060452603936802) (lf 3424567)) (node (lf 6510092321) (lf 9445602264933595480224) (lf 132507057823949) (lf 3178861)) (node (lf 876603) (lf 14027432133) (lf 2056371) (lf 126454307012636))) (node (node (node (lf 86321394720901) (lf 136351656640566) (lf 86321394720901) (lf 86321394720901)) (lf 12282388627) (lf 794715) (lf 3547567)) (node (node (lf 118209782145159) (lf 15033262176) (lf 118209782145159) (lf 118209782145159)) (lf 864795044787683500) (lf 1062975421309026468) (lf 3342661)) (node (lf 1859747) (lf 11953940561512599404548) (lf 110621361578709332567638062) (lf 3449251)) (node (lf 7315234853) (lf 14966989007) (lf 16577781943) (lf 1638435)))) (node (node (node (node (lf 1089541) (lf 17046986878) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 132505178579145) (lf 8255283261)) (node (node (lf 3422724115) (lf 14362894422) (lf 3422724115) (lf 3422724115)) (lf 1396149973036711974) (lf 69825498701903) (lf 3178789)) (node (node (lf 6936696433977169445004) (lf 17046683755) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200686117051) (lf 1108012517094375590) (lf 3359063)) (node (lf 30239724199943) (lf 7896134315035445444742) (lf 13577312604388730732592) (lf 9663963152))) (node (node (node (lf 1105927) (lf 17047027838) (lf 1105927) (lf 1105927)) (lf 106114751783081) (lf 1531270608053633044) (lf 9445881521099734106302)) (node (node (lf 5704491029) (lf 14362935382) (lf 5704491029) (lf 5704491029)) (lf 12819341499) (lf 1008928926708973774) (lf 3309873)) (node (lf 4362346525) (lf 1441187619047702560) (lf 1958123) (lf 3391845)) (node (lf 8486322024707295297670) (lf 1695939) (lf 679987) (lf 10469269532))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (lf 8855301943827497320592) (lf 15034138824) (lf 3162371)) (node (node (lf 188423) (lf 16643981396) (lf 188423) (lf 188423)) (lf 4362575901) (lf 59930162520133) (lf 3350935)) (node (lf 123708011454621) (lf 581699) (lf 1080994218401956012) (lf 3342703)) (node (lf 1532077) (lf 15906480269) (lf 16712114405) (lf 136349911810076))) (node (node (node (lf 3154255887) (lf 13423345728) (lf 3154255887) (lf 3154255887)) (lf 29140480991253) (lf 6510256205) (lf 3326217)) (node (node (lf 2214780949) (lf 139653010145376) (lf 2214780949) (lf 2214780949)) (lf 4362592315) (lf 61029942616135) (lf 3342663)) (node (lf 10773132750418740527108) (lf 125907840311429) (lf 140203907735759) (lf 3187075)) (node (lf 15906250925) (lf 13893165199) (lf 25233924200) (lf 14362001443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24a61c38499088d 0x24ae437852910e9 0xaae15585d30565 0xace34987770e65) (w 0xa3e14785cb0531 0x63e066818f05ea 0xa3a14cc26f055d 0x18ba399c0cd0312)) (q (w 0x24be18c892d8c16 0x47a498c42d0891 0x7aa499c2010406 0x18ba18fc31f064a) (w 0x1e1c39f49358b6e 0x113249bc7630e7f 0x42434786790e3e 0xe0a49dc49d1273))) (q (q (w 0x1274226493d8bc6 0x25060628282927f 0x1e4c38f494384c6 0x251e3c986d2928b) (w 0x41415089498d1e 0x2536062894b84c6 0x1e124a7c4a3125d 0x171c27d49518f0e)) (q (w 0x176428d44f789ee 0x3a408244fb8ba6 0x25562b2862c92a7 0x48409482c10225) (w 0x255e4a2868e8227 0x16e415049598892 0x1e5c36c895b8c5e 0x1c8c39386730cea)))) (q (q (q (w 0x257e2df844892bb 0x3c44b0c2630541 0x25963c9879092c7 0x3c422549678f06) (w 0x11224b5c42d12d3 0x10b407884af12ba 0x25be2e1829292db 0xa0a3b1c9510ec5)) (q (w 0x38c49f4971817a 0x25ce26a850a927f 0x25d63c887930ee1 0x1e4c38949778c02) (w 0x1da42e049798e3e 0x1e1c37147698cf2 0x25f63c0870292f7 0x10fa4bfc7930e61))) (q (q (w 0x1ddc365497992f2 0x2606294859c8d97 0x260e3a687670e49 0x1c524c2c9470d8d) (w 0x1dd430049878f0e 0x25fc38f46738ce6 0x26261ca851e92ff 0x1b2239bc7390e6d)) (q (w 0x182c315498b92f6 0x1c5e3bb8716931b 0x111c4c7c5b70c55 0x264e3b986009323) (w 0x10fc38a89958ce2 0x18b24ccc42d132f 0x24140f5499b8c16 0x26760b881830316))))) (q (q (q (q (w 0x182c4cfc3070c5d 0x268e3c986e09343 0xd0c339c6730dc9 0x269e29388f2934b) (w 0x19e44d4c6e10685 0x1e4c3c149ab8f22 0x26be4a386e0935b 0x7aa4d8c18303d5)) (q (w 0x265436449b38492 0x26d61318285132b 0xa124dbc25506b5 0xbec1a149b984c6) (w 0x26f63c987609377 0xed435a872f0e11 0x6bc15849bf83b2 0x23342f088489383))) (q (q (w 0x271613982929387 0xfc61f683f11321 0x724c8c25506a5 0x60c1474397872e) (w 0x76433786b6938f 0x1b243c387728d6f 0x272e2f982ae9393 0x18c24e6c935088d)) (q (w 0x172c15849cf8aca 0x274e137829293a3 0x1b224eac1fb03d5 0x22dc00e49d78f0e) (w 0x1ce436748b79036 0x1c624edc71b13b3 0x10fc38cc7430ece 0x9dc00e49dd89da)))) (q (q (q (w 0x6c42fb852093bf 0x278e0d482aa93c3 0x1e424f2c32703d5 0x26ac31849a39346) (w 0x1c6e39c871a9357 0x73a1cbc367072d 0x5cc0e549e784aa 0x1ddc3ba49e982e2)) (q (w 0x17fc4f6c6e513d7 0x1d1a4f8c34313df 0x184431749f38f26 0x17442ed82b093eb) (w 0x27e62f982b093ef 0x7624fdc5bf087d 0x26f43c846b58d6a 0x7324fec62d137b))) (q (q (w 0x196c2d849ff8366 0xe644ef82b09403 0x11ca4efc1b10bee 0x73a087c437021e) (w 0xd62239c2490306 0x24d42244a0384aa 0x73c10285ac940b 0x282612a81cc940f)) (q (w 0xa8a505c9af067d 0x1b1c506c6790da6 0x1b2c3c44a0f8506 0x28463bb87888d97) (w 0x1e0a509c9670c49 0x1b8419f4a15928e 0x220432688e0942f 0x1e164bd87849433)))))) (q (q (q (q (q (w 0x157a4bdc1b11059 0x18642ee4a1b87b6 0xed44be875a8c33 0x1c8a4bec5750eb7) (w 0x28763cb87238eee 0x1ddc36b4a1f888e 0x18bc14f86d78f2e 0x288e3b786649443)) (q (w 0x253a512c0090d62 0x8142af47918f22 0x73a513c4f309f2 0x28a62af81ff040a) (w 0x1c123c8c6790f21 0x288e1da80091446 0xa024d8c9b10529 0x1dbc3824a2b84c6))) (q (q (w 0x28be2da84ea945b 0xa52518c2cb0c49 0x126c2234a3384de 0x28de2de829e946b) (w 0x20a51cc263053d 0x19bc3364083844a 0x7fc2d38a1a844b 0x62c27a81cf09f2)) (q (w 0x19be13a85dc8cdb 0x1c9a50dc36d09e5 0x28f636c8a3b8e72 0x744e2c0cb1389) (w 0x9d40f54a3f8e66 0x290e2f086089483 0x2882522c5e90c11 0x288630584a30632)))) (q (q (q (w 0x18f2523c31d06a9 0x114630485c508a2 0x21d2524c2cb06ad 0xcfa525c86d0a8e) (w 0xf22526c2831316 0x16c42d683f50ab6 0x7fc2d54a4f86ce 0x11444684a518b62)) (q (w 0x25ee4bd886694a7 0x1c9c33a86d912c6 0x18fc42582fb127e 0x18242f485c50bc2) (w 0x14542f4838514a6 0x16ac52885608ceb 0x19d624086748e4f 0x1892529c61703d5))) (q (q (w 0xb641a287858f0a 0x295e51e82a294ab 0x29660748263089a 0x15343124a5b8936) (w 0x24ee071893a94bb 0x1a62093c0b1024d 0x98c51046998cee 0x28860ce81b110ce)) (q (w 0x20b252fc40d0991 0x18242f0884b1442 0x19d633a88e10bd2 0x1822510c0bf0f89) (w 0x19940044a618bbe 0x177c27946658cce 0x19d624086748ccf 0x16b42d883d90ac1))))) (q (q (q (q (w 0x230c2a388ca94c7 0x299e219861894cb 0xaba534c5450b5d 0x29ae0b981b51482) (w 0xa42536c0c51081 0xb1c2ee4a6f84de 0x1b6e33b86da94e3 0x26e2539c1ad03d5)) (q (w 0x19dc3684a75818a 0x29de1b988c28cef 0x29ba512ca2503b1 0x1ac40ec4a798322) (w 0x29ee2da84e88d63 0x7aa382c7050769 0xbb40f54a7d85d2 0x22343e48a7f85ea))) (q (q (w 0x175c16189b09503 0x1d9c3b249b18a86 0x217239ac7350ecb 0x3840824a839486) (w 0x1b243c38690950b 0x2a264fd8284950f 0x19c633886c90e2a 0xa4a364c0bf0f99)) (q (w 0x8041494715806e 0x2a3606282849517 0x2a3e07083191299 0x267a510c0c51441) (w 0xdb421f4a918b72 0x2a5607082a49527 0x42254bc5b90c5d 0x261c34849499292)))) (q (q (q (w 0x198432f80089533 0x198605882928cbf 0x177254dc3191529 0x25143634a9d815a) (w 0x254c4ab844a953f 0x112a550c42d01d2 0x3a41318aa394ae 0x2a9e191863e954b)) (q (w 0xa62554c0d70899 0x150c5294aab85f6 0x5a40b68a8c94a7 0x2abe07082a2955b) (w 0x20fa49dc1451275 0x1ddc3494ab18362 0x414559c6e50d27 0x2ade18282a4956b))) (q (q (w 0xa8a55cc4830f8d 0x12744784abb84c6 0x112c2df82a2957b 0x2b062df844a957f) (w 0x1b4e369871f157d 0x1c7e1a28ab30211 0x5cc0d68a7f147d 0x1f3c4168a3f8bc2)) (q (w 0x236c02e83670912 0x12243e74ab38902 0x23542ef84f49587 0xa042a2854702f2) (w 0x1b1c3c188dd0c4a 0x286433c864905b2 0x296c2db86d311c2 0x19e61318aa501d2))))))) (q (q (q (q (q (q (w 0x25ea369c0c10215 0x144c0ce83850cf2 0x120433a8ab31096 0x23441ca88bc8a27) (w 0x1322289c4810a26 0x27641414675893a 0x132233cc1050d2e 0x25b24bdc44d12fe)) (q (w 0xb84312496d8632 0xb0417b497f8a9a 0xbde51e844a8583 0xbe24ecc2ef14f9) (w 0x2b421c4a3d8402 0x18ac4de859a94b7 0x2ace22e883094fb 0xa0a552c42d1549))) (q (q (w 0x26bc1524ac5930a 0x6c441849af8686 0x2b1c52c886a958f 0xe7c22e88e3109e) (w 0x178431e849307f6 0x67430484510b8a 0x1741b383850bd2 0x2382228c5130a2a)) (q (w 0xe1422c88f1154a 0x67447f88791506 0x2ac42f4851308a2 0x117447f445188a2) (w 0x13d2541c8cf0a26 0x2ac627c8aa587b6 0x2b1e05f814f1541 0x2b2628980c511a5)))) (q (q (q (w 0x283a55acab50689 0x67416c82631592 0x6c4435864d110a 0x2a0c32585131062) (w 0x2b1c3e94a0f88a2 0x283c4278a3f11a6 0x1741b3838501d2 0x21ac326888511f2)) (q (w 0x192c28988310362 0x192c47184511506 0x283e28984511506 0x192c50783951181) (w 0x114628984511506 0x283e257830d0c5d 0xa1451fc5bd09d5 0x1bb43bb86d10e82))) (q (q (w 0x16b2368c78f0f12 0x2a523a0c5b107b2 0x2a0e07089499292 0x17724fec9fd0b35) (w 0xf1c2a088af14b6 0x5407c4a5b8a86 0x16ec2854a958032 0x9144ec4ac78896)) (q (w 0xc7a564c35906aa 0x2b2e1aa835b049e 0x1e5a566c5650c55 0x19543044acf8eee) (w 0x77c1974ad18bd2 0x136428f4ad383b6 0x2c07c4ad58bd2 0x161c0f54ad7801a))))) (q (q (q (q (w 0x8840fe825c95b3 0x29ba56dc35906aa 0x22da38ac26f0e2a 0x12d43204add81ea) (w 0x7aa56fc5f90646 0x1d1a570c2eb05e6 0x151c2868625135a 0x1e04378474789aa)) (q (w 0x26b60af835a8de3 0x2b8e02d805d0561 0x26fa572c3fd0b19 0x143a573c5710ae6) (w 0x136428d4ae98b76 0x182c2b2874695d7 0x24be257892e8e8f 0x13ac49bc9370b35))) (q (q (w 0x2bbe123835895db 0xd641ad832115c1 0x7ac5708a4695e3 0x291e5788251048e) (w 0x1d2a38cc71909d1 0x1d9c3a6474b959e 0x2b3e2a386248e9b 0x1d0a579c3850a45)) (q (w 0xafc51e47438ece 0xd6251ec2950526 0x9440f54af5843a 0xd541ad831d0642) (w 0x6741c2851e95ef 0x2bee0da82ac95f3 0x112a3baca110ee9 0x25143b84a1195d2)))) (q (q (q (w 0x25d64ba85fc95d3 0x2bf62fe8ae90891 0xc740f54aff885a 0x17cc19182ac9603) (w 0x2c164ba892c9607 0x2c1e016802f051d 0x235a56fc65315bd 0x239a584c8dd0aca)) (q (w 0xa3a585c8d7085a 0x87c4ea4b0d8162 0x2c3e02a851e93ab 0x2bfa588cae90bf9) (w 0x17641484b13895e 0x176414a4b158b8e 0x108c2d84b178b8e 0x89611280089633))) (q (q (w 0x17f258dc5ef0a35 0xbec1aa47758eea 0x91c4ec4b1d8596 0xc8457a82ac963f) (w 0x17142e18aa69643 0x2c960dc82b09647 0xd6c1ac832113b1 0x2ca615f832e964f)) (q (w 0xa524f2c32913c9 0xab2595c5e3032a 0x88c1584b2d844e 0x18c2597c26f0532) (w 0x2cc62b283411346 0x2bea599c4d50a19 0x17dc14c4afb8bee 0xa645978b28966b)))))) (q (q (q (q (q (w 0x2a2e54582949653 0x2cc259bc7730bf9 0x166a598c4af061a 0xb0c2ee4b398aca) (w 0x1bae37686ea9677 0x143a59ec9e50531 0x28742244b3f89aa 0x182c50ec4af141e)) (q (w 0x2d0e0fd825a9683 0x2ca61378b290525 0xa6259ec5f31679 0x18fa5a2c3230be6) (w 0x29c2ee4b4794a6 0x3f400980fa9693 0x4c00580ce81f7 0x2d2e02c82ac81fb))) (q (q (w 0x18fa5a6c74b0c61 0x136428c4b4f8bae 0x1a76376869c96a3 0x283a509ca131259) (w 0xc344d24a0f8c16 0x19042c08a5296a7 0xb7c3eb4b558c8a 0x2d6616f87cc96af)) (q (w 0xddc1da8a2d0de5 0x28b62a3854b0de7 0x2bda5adc6eb0685 0xd6a58fcb27163e) (w 0x1912593c2ef04a2 0x24b22e6c6430b9a 0x80c0cc4643895e 0x15c04141998066)))) (q (q (q (w 0x20e0b8819880af 0x163a0ccc5430c35 0xd9c1d1458f8a7e 0x162e29f858a8747) (w 0x136a1d0c3670741 0xd9c1cf44db86d6 0x10e61b48438873f 0x24f21c1c3650705)) (q (w 0xd941c0461b86ca 0x6ee0b981ba8703 0x6f20dfc173037d 0x14fc2c641bd82e6) (w 0x157e29e855e8b1b 0x65a2b0c53d0ac1 0x5c40cd419782e2 0x19162f08a6e8337))) (q (q (w 0x28ca49ec5ed0531 0x17b45214a338bc2 0x27560b889d496bb 0x1552572c53f15c9) (w 0x174c4b745558a6a 0x6960b581a492df 0x9b20d3c16b034d 0xd741bb426d82da)) (q (w 0xe3e1af838e86ef 0x5fa1c8c35f0721 0x14dc2bb417f82d2 0xdd61ae83748aef) (w 0x135a2bac5370ae9 0x5a40c044d78a72 0x27fe03589fe8303 0x2ada540c7f11501))))) (q (q (q (q (w 0x9345034b5f81e2 0x29ae2fb8a6a940f 0x26c2527c1e1149d 0x14f451449b18b8a) (w 0x1d1e29287469453 0xfc24efc36713bd 0x14d451643f18956 0x2b9e29b8ae6945b)) (q (w 0x22336c5e10cd9 0x198c004466b8cd6 0x2633480088cc7 0x28a334c6890145) (w 0x1ab40ec40a38d16 0x1a2e35781d88d13 0x86a0ecc6b303b1 0x1b0c136421b8d72))) (q (q (w 0x9b6362826c8d5b 0xed2357c7010769 0x1c1c1da46b38e06 0x1b0e38483b48d73) (w 0xfca1dac70b0769 0x1cf426b43f38e1a 0x1b163b585c089af 0xfca2e0c76d0b81)) (q (w 0x1e1c36243f38f26 0x1a163b386848d8b 0x170210dc7670435 0x1ce434b45c18eee) (w 0x1a6e39c869a8d2f 0x1a1a334c7390cd1 0x1bb405146878dda 0x1a263bf86888147)))) (q (q (q (w 0x198a357c77f0d5d 0x1e0434546638f02 0x1ace3c086b28d17 0x1a8233ec76f0cf9) (w 0x1dbc35446a18ede 0x1bb63b786fa8d53 0x1ab237dc76f0ea9 0x1dbc26b46ad8ede)) (q (w 0x263ae800889af 0x1ae20ecc75d03b1 0x1cbc37a46b98eba 0x1bf639786fc8deb) (w 0x1b0a335c72f0cd5 0x1b7c35246c38e5e 0x19fe36f867e8d4b 0x72360c6df0d81))) (q (q (w 0xefc00e46df915e 0xda61b4801c877f 0x721b2c3650039 0x22b400e47018fe6) (w 0xd9e1b3801c8e07 0x721b5c36b0039 0xf1400e43b98772 0x1c1e414801c878b)) (q (w 0x72384c8a70039 0x226c00e470b912e 0x1cbe43e801c8e1b 0x7239cc8bb0039) (w 0x227c00e473d9166 0x1d76431801c8eab 0x723b3c8a90039 0x211c00e476b9146)))))))) (q (q (q (q (q (q (q (w 0x763d5801c8edb 0xf2200dc01b0791 0x441e4476f8fea 0x5e00b83c88023) (w 0x1b7a1e4c8130edd 0x5dc26d46df9026 0x1c060b3870089b7 0xdaa381c8110e05)) (q (w 0x178438a436b82ee 0x135e0b784d68e2b 0x1c22383c7e50e0d 0x1fe438547099012) (w 0x1c363fe870c8e17 0x1ce2397c7f10e5d 0x205c39e4739903e 0x1d5640087548e7b))) (q (q (w 0x1d9a3aec7ed0eb9 0x20143b54767901a 0x1db63f4876c8ed7 0xaaa00ec7a10039) (w 0xd74516476f94d6 0x1dfe4f783448eef 0x28923c0c30d13e1 0x22da3c3c26704ca)) (q (w 0x247400880170036 0xc1407882a08f27 0x1eae2fb851e8f43 0x1b6c15047f38362) (w 0xab2414c79d0feb 0x87c12f4847947a 0x4dc08b8ace90c7 0x1e743ca869d12a2)))) (q (q (q (w 0x182c2578319125e 0x72c0fd819a822f 0xa4a43ec1b313fe 0x175c30b8a8b05f2) (w 0x17fc4e48282912f 0xa5244fc2631137 0x272a451c18b04e6 0x27b419f48a793ca)) (q (w 0xc34456c6011153 0x22a645485fe915f 0x14d40f983d3137d 0x16b2459c4eb09da) (w 0x129c36148bb8af2 0xc1443c492f895a 0x98c3d049ed861a 0x2164295885093df))) (q (q (w 0x242c295892493e3 0x21b42958874945b 0x2d8629588c294d7 0x237244bc5c5112d) (w 0x24425b1c8d50a56 0xda2488c5270a56 0x21924fbc9f7035e 0x2b144b14b65860a)) (q (w 0x2d9e1828ac584c6 0x146c2ac81ad14a5 0x17bc2bc88bb0c7e 0x6c428d4b6989b2) (w 0x17cc26c857916d7 0x9141278b0096db 0xa42127c35b06aa 0x1bbc1ba4b01806e))))) (q (q (q (q (w 0xa3c041812896df 0x261c4fd82828107 0x36c3324b7193ae 0x125e24b89f496e7) (w 0x102e203840b0769 0x256a4fac0cb0e19 0x28924adc31901c2 0x14dc2cd4a2584d2)) (q (w 0x9ac1504b758a6a 0x4125bcc0db16ef 0xa825bdc0b701b2 0x137c3b44b7d8b7e) (w 0x2dfe004868c89bf 0x142a5c0c0b30cd5 0x2e1626a8b838aca 0x248400880170e71))) (q (q (w 0x1dc0368098970f 0x1de189862e80db 0x201a5c4c43b0d89 0x5a60b4816f09d6) (w 0x1ce25b9c0e516e5 0x3841504b8b81ee 0x22942a384e8971b 0x18925c7c35d06c6)) (q (w 0x2b3a5c8c5350a76 0x1b741734b938c16 0x1b7602f810085cf 0x18b256ec0f715b9) (w 0x18c25cac2110426 0x1c3a5cbc2110426 0x104e2098b998d5e 0xa41ba82250ded)))) (q (q (q (w 0xbbc5aa4b9b86ba 0x2e76328832306a6 0xa925cfc5bd0a1d 0x3225d0c211041e) (w 0x1342874b7f96fe 0x84c1078b329747 0x1d0e3a18778841f 0x2e9626a860309d6)) (q (w 0xfa45d3c3ef0a15 0x12e0258ba29753 0x4245d1c6990ef9 0xf2c1ba4bab8c06) (w 0x2eb62bc85b086eb 0xd4a5d7c4d509d1 0x14dc3154bb18646 0xf542744bb38a76))) (q (q (w 0x2ede5d18604976b 0x12a5dcc3950a31 0xf9c3154bbb89aa 0xcfa5dec49f0992) (w 0x13843b44bbf8602 0x29ec31244e18c3a 0x2f0601d836494f7 0x2f0e16882ff067d)) (q (w 0x4400d80170e11 0x2f1e21e8104978b 0xa625e4c6970209 0xf741c14bcb8bf2) (w 0x2f060b88bc0979b 0x13a25e7c3090685 0x18b25e8c5350a72 0x1d343bc4bd38c26)))))) (q (q (q (q (q (w 0x1b0c3ac855497ab 0x2f663af857497af 0xd0a5dfc2d1177d 0x6d428d4bdb8616) (w 0x9445aa4bdd8afa 0x19442f98323173a 0x4400b8754973b 0x191a5efc8eb0036)) (q (w 0x1b9419f4be18baa 0x2a441504be38d26 0x2d52548c94712ca 0x2d1a5f2c651063e) (w 0x19441288247063e 0x2f9e4b2862e968f 0x15e45a385790e81 0x1bfc1c74be98ca2))) (q (q (w 0x2fb62be852097d7 0xcfa5f7c6db0ea1 0x6c5c347858f0a 0xc145414b879242) (w 0x94412381ea9507 0x5d40b8829097e3 0x2fd63e082f117e7 0x246400d80170e79)) (q (w 0x1b844a382a097ef 0x2a461838a9097f3 0x147c28c82270375 0x136e2a084da97f7) (w 0x26a61838a911351 0x162a548cb010525 0x1a643a84b018452 0x2ff62bf87268ea3)))) (q (q (q (w 0x2f3a5ffc3f90b19 0x83c1a14bcf845e 0x38418282a09803 0x2ea65d484c89807) (w 0x1d621c7c04f071d 0x1d662aa83770dea 0x301607083050271 0x301e18181a1053d)) (q (w 0x19ac5b981a30545 0x142a604c6b50d62 0x2ea4605c3e707c6 0x67411681cc9753) (w 0xca41564c0d80be 0x12842644c0f8352 0x30460d482ac8943 0x73a609c1f702fd))) (q (q (w 0x38455b4c158312 0x305e228851a956f 0x30662f386270a32 0x17fa60dc2d90c49) (w 0x1b143ca4c1d8a4e 0x15943058a7c983f 0x1e544a88ace94fb 0xcb40f283309843)) (q (w 0x45e0788116865b 0x27f2198c3fb0745 0x2c921fdc5470c16 0x1cfc59b49fd8bee) (w 0x28ec3cd862c964b 0x17bc2bc8b469847 0x2c3e0298b0e968f 0x1c1a612c5570b65))))) (q (q (q (q (w 0x20ea613c01b0022 0x24c2614c8330a56 0xc7c1aa4c2b928a 0x3c44984c2d964e) (w 0x30c658b84f8985f 0x1bbe32f86ef06ed 0x20d4619c5291075 0x15640c884f4986b)) (q (w 0x1464289851a986f 0x19d60a586749873 0x182261dc4d909e9 0x13643334c3d8c92) (w 0x2cb61148b2c8ccf 0x24f261fc0cb0e0d 0x2d2e13785ed1696 0x30e2620c4010b15))) (q (q (w 0xfca621c5e909b2 0x260c28543f187e2 0x260c28743f3889a 0x26f64de85989307) (w 0x294a622c565159a 0x27942e68641165a 0x25144f98ac6988f 0x30ae615868e958f)) (q (w 0x2c4a624c31d13a9 0x8740de4b1381c6 0x28ec3cd892c837b 0x31266248a6e9897) (w 0x18b2626c4230b65 0x1c6421f4c4f8e96 0x314624989308e33 0x2caa629c2f514f1)))) (q (q (q (w 0x14942754c55819a 0x33461f4c5789aa 0x182c4bb862c987f 0x2de40d08a2498b3) (w 0x1802512c2a50542 0xd7c4b48ae995d2 0x2c945c74c5b86c2 0x265a592c8a50a56)) (q (w 0x265e1ae8361018a 0x18045c7c9470ee1 0x13642ee4c5d8542 0x98c1414c5f8bbe) (w 0x2f265e486ce98c3 0x412631c6990209 0x55c0824c65817a 0x31a6182834298cf))) (q (q (w 0x31ae1b0835f12d1 0x22620a4c14914bd 0x1dc43004c6d8902 0x1dc44a2896a98df) (w 0x2272638c60112d7 0x1d0c2744c5b98b6 0xd7429587438bfe 0x10a42684c7386c6)) (q (w 0x31de22b889498eb 0x146263ccae90895 0x31ee2f785850726 0x18f263ec18b051d) (w 0x71a63fc5ef0af2 0x1df43004c818316 0x2ee62fa8bb89907 0x15fc642c4b70b99))))))) (q (q (q (q (q (q (w 0x228e2f188a2990f 0x2cda644c77b0c01 0x25a259bc60b0d8a 0x9540e34c8b9622) (w 0x31b663688a0991b 0x218444a8c5b08ae 0x38417d82a098b7 0x1fd63fa8728991f)) (q (w 0x255e22589570209 0x32463b486c70505 0xcfa649c2631719 0x325616c8bf997f2) (w 0x30f264bc5e10525 0xbec1ac4c998bbe 0x22744b688989937 0x316c45a8c6d08b2))) (q (q (w 0xc646494c9d90c2 0x57c2684c9f8db6 0x31ac06289789943 0xd8422c889d1132) (w 0x31b4430884506ba 0x290a430cc5b116a 0x22e4430864b0bce 0x316c45a8c6d193a)) (q (w 0x25e60a5834290c3 0x4dc34dc69b0db1 0x4de0708c03060a 0x10fa62dc38109f1) (w 0x31b61ae8361018a 0x2c0631e8b010c81 0x2b3264ec2570b61 0x1e443b84ca38c16)))) (q (q (q (w 0x16e462e47918c02 0x329e2bf85cc994b 0x24b2654c2630d89 0x3162655c31912ee) (w 0x1a5c6444cad8aca 0x31f2657c1091913 0x50c19f4cb185e2 0xa5265ac3051967)) (q (w 0x1b6c3d04cb78316 0x266265cc6010efa 0x25dc4cf4cbb8162 0x384631499f8c16) (w 0xd62631c6030efa 0xd1265ec1c70446 0x8242af46738ce6 0x330626c84f8997f))) (q (q (w 0x1732661c3070679 0x2cda1fbc3f707f2 0xa8259bc36306c2 0xe542904cc58632) (w 0xb7452e4cc78bea 0x332618382a094bb 0x157a665c60b0ed1 0x105c2d84ccd840e)) (q (w 0x33461318970999f 0x72a669c4930991 0xb6419f4cd58366 0x33660d881ca99af) (w 0xcf2588cb110895 0xd7c5884cdb85f6 0x85c2bb4b1186c2 0x33760d882b08aef))))) (q (q (q (q (w 0x337e17d822d0679 0x338613785e30529 0x2e0a671c4b50c79 0x65a5c1c36306be) (w 0x38c2254ce58406 0xd843008771128a 0x3382673c89d06be 0x31dc4504ce18316)) (q (w 0x31de44c8ce70902 0x254a673c10d0591 0x106c5fe4ce9818a 0xa8a5fec64f076e) (w 0x6c3864ceb92be 0x33b646d80170022 0xbe42e182bf0559 0xa540fe8a7f13b2))) (q (q (w 0x163217cc26f051e 0x9c41484cef8442 0x8fc4d94cf18316 0x33ce2fb82ac9367) (w 0x146263cc42d18f1 0x17dc3374cf58bde 0x15e42f785208cdf 0xc4418b89be99ef)) (q (w 0x33ee01d819699f3 0x142c28782170349 0x33fe26c87f299fb 0x5a3a1c5470e85) (w 0xa82680c415083a 0x25144a380e912be 0x24640088bf69a07 0x319609e8c6497ef)))) (q (q (q (w 0x11223c3c7870505 0x341621680e315d2 0x2ca2590c5d71641 0x24d2683c5ed0bc2) (w 0xc34574844912ee 0x33844034977895e 0x412684c5270fc6 0x35c6834d0b976e)) (q (w 0x341e08581090162 0x2d22686c3850899 0x7ac38084db058e 0x59c0c181af0362) (w 0x17b42f0826f101e 0xa440c187e29693 0x2d0440e89e505ea 0x2d2c07b87ff085a))) (q (q (w 0x59c06687fb0e02 0x35c2f0826f101e 0x2f8c0824d0f814a 0x1efc24687fa97c7) (w 0x1fda687cd0f1a23 0x17c6834d1388ba 0x275437281cd0d26 0xbec15f89e5067e)) (q (w 0x9bc4078167055a 0x341e16583350bda 0x1c044d884db1539 0x341c02c81a90362) (w 0x59c3f18ce10312 0x344c40181570bda 0x28cc2f08a8b0526 0x73254ec26f1a1e)))))) (q (q (q (q (q (w 0x2d2c02880591892 0x1c5414980a50e02 0x341e2f0826f101e 0x2764687c3211821) (w 0x2a743f787e31a0e 0x17b4137880f02ce 0x29fc24687be953b 0x203c2f68a9d165e)) (q (w 0x2d22683c7fb02ce 0xa4c14887e30316 0x2cbc1588d070e2a 0x17841378a9d127a) (w 0x3dc4e04a9d8bda 0x2d260d787009383 0x1432683c2fb1349 0xb7c4564bd597aa))) (q (q (w 0x2e8c08548ad829e 0x32c6884d158c02 0x1c040668d109a2f 0xac40d78d171a23) (w 0xb40e54d1784de 0x25dc40e4d198312 0x60c62489e50fde 0x72c0e6828d0516)) (q (w 0x1c0407b80510ffe 0x203c0b382a71a32 0x29406b8a9d1032 0x31266448104851b) (w 0xa3415680591a21 0xa361378d17014a 0x20542b28bd50bf9 0x201c3f7852704aa)))) (q (q (q (w 0x72c0e6818b12ee 0xaa468c870100a2 0x5bc0b580d7014a 0x17dc40585f3103a) (w 0x206414685f90ffe 0x5542644bd5953a 0x1e7c401849b1913 0x16bc20284270846)) (q (w 0x158c2b2881504aa 0x5a428685450fee 0x1dec39f89f30e6e 0x5ac2fe87730ee2) (w 0x5a6403852702de 0x207454e88190316 0x202c2fc87ff0be6 0x278a0b7c28d0bee))) (q (q (w 0xa444ec879f8642 0x9bc407816702de 0x5be5ea828d0b86 0x1fbc403c0e312ed) (w 0x17e440e87ff02de 0x2a7440c828d0be6 0x41405f87fa82df 0x1efc300877d0d32)) (q (w 0x38c407816714fe 0xa3654e88190286 0xb240d780a901f1 0x27940f58815855a) (w 0xa3c2e28183167a 0x203c0b3828d0526 0x17cc220816f04de 0x2a7440c8807103a))))) (q (q (q (q (w 0x201c40e85f3181e 0xa3654e881904de 0x87c3808189038d 0x6a459782ad01ea) (w 0x25de13785f91382 0x1c040c482f9038d 0x203c0b382b101ea 0x9bc2fc89c102de)) (q (w 0x2fc3df42f992ee 0x1fec1478a7f1a16 0x3d438081430312 0x2704407816701ae) (w 0x34244bb826f0bf2 0x1ffc17c81b11016 0x5bc54e8819051a 0x22b453f87be85f3))) (q (q (w 0x59c0c487bf851e 0x5bc54e8819101e 0xbe414c82fb12ee 0x22b614687ff0bf2) (w 0xb140f581830f7d 0x22b43808435015e 0x25dc17c829905f6 0xa343ff85f91382)) (q (w 0x2064137880f02ce 0x2d22146c16f153a 0xb2414c82ad0152 0x6240c181eb063a) (w 0xa4c14785c30b8a 0x9bc407816713b2 0x59e14687ef02de 0x1ffc40581691039)))) (q (q (q (w 0x6a44bb8cf31606 0xa343f781670642 0x2064137816f19c2 0x124c57e4167953a) (w 0x6d457541698c8e 0x59e0b387e282df 0xa8a146c98f0891 0x295c22442f981d2)) (q (w 0x1efe0c181c68e03 0x14323f1c22109f5 0x1b5c31647ef969a 0x203e1ed83809017) (w 0x192c304481d8062 0x126c31548ad8bce 0x193452149778c16 0x200c24087fa931f))) (q (q (w 0x2fb24f1cd131007 0x115c4014a57835a 0x1b6c17c47f78fee 0x5ac17cc6010efa) (w 0x20640b387eb02da 0x59e3fb87ff13c6 0x5ae2f182e919e1 0x2c9c4ec831f15dd)) (q (w 0xc8c501416d985a 0x1fde1fe839e8fd7 0x200e3f987ff8a36 0x73a501c57f199d) (w 0x5142644a9d830a 0x2bbe2bc8c1895d7 0x2ab257ec2750559 0x1fec4f18819132a))))))))) (q (q (q (q (q (q (q (q (w 0xe420b3c1670fce 0x265414047e78df2 0x2066186833e8ff7 0x30620b7c5f702dd) (w 0x19242bc86090b8e 0x16cc1fc858e93c7 0xec1c043f98b5a 0x1d2e3a58acc8077)) (q (w 0x1b60ae842500d9 0x32fa1b1c36309ad 0x179c4c744d787be 0x278e2f789e2931f) (w 0x2cca556c527167d 0x149c5dd4b3f8a4e 0x2d362f48c389693 0x317a5ddc5e318a5))) (q (q (w 0x17e44e04bd58bd2 0x2e162928b849383 0x30125d2c5271749 0x51c5e74bed8286) (w 0x2ff61e18bfc979f 0x2fa243ec00b10f9 0x19440b64be98bde 0x301611f8cbc82db)) (q (w 0x1d0a09bc143026d 0x17cc62347438a56 0x34400680d4981f 0x14742e7852081a3) (w 0x14762f38c9881ab 0x2fa2290c06b10f9 0x1c43dd487d877a 0x1ac45b4be9907a)))) (q (q (q (w 0xf740924c2d907a 0x11d423f83b49873 0x59c05d8b80988f 0x180c5b887729703) (w 0x317e0be828498a7 0x31d2377c1670ddd 0x17b43044c758c9e 0x276e4ed82869933)) (q (w 0x32f64a3894519d5 0x32fe21880dd0895 0x333e268842308c5 0x1432615cc2b0209) (w 0x28de1098211146e 0x2f12678c0e9020d 0x1140d24bc5920a 0x344606e84489a13))) (q (q (w 0x3843018b8f0541 0x3741c38a229a27 0x288e0b38931088e 0x10ce2f8843308a9) (w 0x59c11284790769 0x3b413582a29a2f 0x2af62518abc9a37 0x232a68ec5bb0891)) (q (w 0xc645024d1f96c2 0x2b3a690c0f1095e 0x12243e84a2f945e 0x148c29f8ad89a47) (w 0x6c00e4ad98bde 0x763dc80170022 0x34962f884b508a9 0x349e20a84b709a1))))) (q (q (q (q (w 0x18aa694c1b11605 0xa32695c611094a 0x1122696c0e3095e 0x18b2697c0e3094e) (w 0x1bfc1c84ca5994a 0x11c06182251a63 0x59c5bd8109020a 0x30c1b8843e9a67)) (q (w 0xe4437c86b30cc6 0x4cc1528b79009e 0x261c4a289691a66 0x1dc425386db0d32) (w 0x180c57f877d0ee6 0xdc60b380e3085a 0x59c25284ab137d 0x1e3c375833c9a67))) (q (q (w 0x250613289409a6b 0x38c69bc1430211 0x34ee1e684c89a73 0x22ca573c16715cd) (w 0x59c32f48b382ce 0x260b380088cbf 0x892331c1670cc5 0x59c332422582ce)) (q (w 0x19ae0b3866a8ccb 0x1ada35ac1670d69 0x59c35846b782ce 0x1a260b386888d63) (w 0x762345c1670d15 0x59c4df41d982ce 0x2dfe0b38b7e937f 0x2dca5cdc1671735)))) (q (q (q (w 0x59c6044b7382ce 0x28960b38a249813 0x1e1a67cc16719f1 0xc34659416782ce) (w 0x19ac35581a68f0f 0x21b4293886e9a7b 0x262e4c582809a7f 0x350618684a31259)) (q (w 0x6026a1c66b0d69 0x8cc4df4d458d3e 0x3bc22442338826 0x351e27d82b081df) (w 0x16ba6a4c4d916d5 0x1bac19f4d4b8b1e 0xc346a08d4d8f3a 0x14943f74d418296))) (q (q (w 0x19ea3f7c4d50aca 0x21e233dc0650cbe 0x353e64c86090bce 0x69635886a90349) (w 0x35462f385e91229 0x1daa6a9c0e91855 0x23e400d8011002e 0x355e11283b49aab)) (q (w 0x28e24d6cae11359 0x6842b983171016 0x73401781c69473 0x31405e87ce9ab3) (w 0x82410381289ab7 0x29ce0b98a729abb 0x357e357872b0921 0x358610381ff06ad)))))) (q (q (q (q (q (w 0x16620c9c19309ed 0x25942b5862b07ca 0x358e3bc87650ee2 0x50c6b2c0e31855) (w 0x8c0f781669acf 0x414085828701ce 0x126424a87049ad3 0x35b610985749ad7)) (q (w 0xabc520c1a91481 0x229a6b7c5ed0556 0x191a520c2ab1482 0x17dc66e4d7193ca) (w 0x12bc071844899bb 0x35d622e88c89ae7 0x35de2a0853f1699 0x35de6bb8d7511f1))) (q (q (w 0x20e26bcc1b10a45 0x14ac6bdc91904aa 0x35fe12988389afb 0x14f429f84230b55) (w 0x13cc01d84f49b03 0xee2a0853d077a 0x24b26c1c5f71a91 0xbec1918921157a)) (q (w 0x258c4394abd8882 0x1dc436d8965157a 0x2af617d85fd0efa 0x13da02ac055073d) (w 0x146c28c81c1074a 0x36162a0853d0a7e 0x13cc0e083a501a9 0x14fc6c285c309ea)))) (q (q (q (w 0x20e41d2c5410a7a 0x36166be89051192 0x21cc19184c109a1 0x1d942cf8963080a) (w 0x23e43be87790db6 0x23ac2a38abd0bfa 0xe9448c8bb9178a 0x14fc116883904aa)) (q (w 0x15041e383c3077a 0x24746c2834b05f6 0x2daa1a5c34d1aee 0xd2c46443a58bee) (w 0x130632189208697 0x2af6482899d09e9 0x14fc28d805d0a31 0x29c36f4b6b8a82))) (q (q (w 0x150c54882930bba 0x14fc28d4d858a82 0x25ac4754d878a82 0x23241c28bb90bfa) (w 0x236c2a0853f0a32 0x36142f18bc51afa 0xd2c42b834716d6 0x24741e183bd078e)) (q (w 0x6c441c43479aee 0xd1e1a388731b0e 0x25ae38286ed0721 0xd1c2fb85ef0665) (w 0x344a1a3c1e903ce 0xec4824d1385f6 0x14fc6898d7d1772 0x9bc43982610a82))))) (q (q (q (q (w 0xd2c42b83470b96 0x317201dcd77123a 0x21cc01d88eb01d2 0x215c1a3826104de) (w 0xbec6bb891d0696 0x170c2e98a908077 0xd2e2948d7a868f 0x35ec548c60b12a9)) (q (w 0x26742a684ea98bb 0x18c0e58a2502f2 0x24640a0810900be 0x68c1298255003a) (w 0x215c2de8839033a 0x1cfc6498b8d054a 0x1df43b986db0d32 0xc8c43980e10c06))) (q (q (w 0x22ac29981e903ce 0xef41e183c705f6 0x3172689c03b121e 0x24842fe877112ca) (w 0xec48782fb1a26 0xfee2b283fa98bb 0xec487834b18b9 0x5046bf87b898bb)) (q (w 0x263c42b88db129a 0x38462e891d05f6 0xfec490832310e6 0xec48782fb045a) (w 0x24b42548ae69a27 0x344c6bd4d778c5a 0x344c2928d7a9a27 0x258a689c03b121e)))) (q (q (q (w 0x23ac30585651016 0x179c2f588571242 0x13d43048873133a 0x79c12a8c991232) (w 0xbec2a0853d03d2 0x177c1a6803b121e 0x317448e8d13120a 0x314083403b9072)) (q (w 0x267615688729017 0x12ac1e78b990821 0xa342ce8d2b0936 0x22ac29985651672) (w 0x31762a689be9733 0x344e32685e70c7d 0x3c46bdcaff11b5 0x17cc24988eb10e6))) (q (q (w 0x247431f85cd0be2 0x35f62a1853f1a26 0x236a6bfc4bf0c8d 0x36266aa8d878902) (w 0xf1c1e18d7d0ca6 0x344c48e834b077a 0xee2a1853f0076 0xef4464845d1b11)) (q (w 0x23aa689c3c70786 0x103447c84571a5a 0x25144b287651302 0x15942fe87710ef2) (w 0x24741a58d13123a 0x246401d89211a26 0xf0c129801d04aa 0x8b441c83bd078e))))))) (q (q (q (q (q (q (w 0x12046aa401d9192 0xe7c22c88f88077 0x14fc28c8b6b169a 0x243c2f485410786) (w 0x117447c434b803a 0x150429f834b169a 0x34821a5c01d121e 0x1dc44c0c94512ca)) (q (w 0x17bc31f4d7d8c02 0x362e1c280d49b13 0x11326c6c0e91979 0x8946984d8f81d2) (w 0xad41c28aa89a63 0x364601c83809553 0x364e48c85470b35 0x1dc436d8945157d))) (q (q (w 0x21cc07486010efa 0x14640ce81b1070a 0x15045dc88eb0a36 0x26044904d958a7e) (w 0x36542fb88730bde 0x23ac1a5891d1072 0x14fc2a088c91772 0x2474637801d121e)) (q (w 0x33ec279401d8696 0x3b4224434b89ea 0x31be21688da9303 0x126c0ab80e91351) (w 0x33ee0a187809353 0x14f40f481e71579 0x14fc1d24abd8a82 0x52c4d243a58a82)))) (q (q (q (w 0xe9443983071b2f 0x14fc5a6891d1242 0x223447c822d0a82 0xa7a6ccc839003a) (w 0x1dc436d8965152e 0x36763008d9b8efa 0x17bc32382fb1b2d 0x23e45a6891d1b32)) (q (w 0x8b42a0853f0a86 0x1b7a6cbc01d111a 0xa3c3ed80cd0196 0xbec19e82cb05be) (w 0x14fc2a185ef0c8e 0x6cc00e888d045a 0xa926ccc8390382 0xc1c6cd83430262))) (q (q (w 0x8b40ce8d991242 0x1b6c375801d111a 0x2df44b44d998efa 0x1df436d80e91b37) (w 0x23aa6cfc771128a 0x17bc2fa89211a42 0x150429f8d990a36 0x34863b88965128a)) (q (w 0x8b46ccc2d90679 0x3686375801d111a 0xc1c49085ef0c8d 0x368e29f854305f6) (w 0x34843be8da110ad 0x744468da30c02 0x4fe09f87da9a43 0x368622c845d073d))))) (q (q (q (q (w 0x24742f48b6b0a32 0x15041e1853f1a42 0x50c1a14b6b9b2e 0xe944394d21861a) (w 0x27325b5c83916d6 0x18043b8894512ca 0x17a4490891d060e 0xc1c6ce49cd8bde)) (q (w 0x14fc2fb8d789b2f 0x14fc06a4d798a82 0x24846cb891c9b3b 0x67428c8cf50bd2) (w 0x14fc6bc88731b3a 0x20e400e888d0a82 0x24726bccb6b0926 0x189c25e8d971b42))) (q (q (w 0x21cc24983c70786 0x365448e44bd874a 0x67428b84bd08a2 0x23245b583950732) (w 0x7444688391af2 0x11444e6851a88a3 0xe541d288eb10e6 0x124c6bc83851192)) (q (w 0x150429f883916d6 0x26fa228c01d111a 0xf3c0fc8c0b180e 0x2f4c2dc85b50c22) (w 0x15944aa8b390b3a 0x8b445585330a52 0x27cc4a38451121e 0x74446830712ca)))) (q (q (q (w 0x12f60a987b8879f 0xf3e1e7891904ae 0x8b41838cc30686 0x1df4375801d111a) (w 0x2e6228bc7790eca 0x18c42da850b088a 0x2464294856512aa 0x243c11687b904ae)) (q (w 0x25944f9894508a2 0x8b40a983428c23 0x1bac308801d111a 0x23ac3bc87650efa) (w 0x145e28b88730bf2 0x145a308c0d71a15 0x145e00e888d061a 0xce407486610209))) (q (q (w 0xce600e888d0596 0x17cc330c30510e5 0x18043b885171242 0x364a4e6c01d111a) (w 0xa943dc850904ae 0xd0c6cf80e902a6 0x8b455e8527139a 0x1b6c3758451121e)) (q (w 0x23ac3bc87650efa 0x24842f988730be2 0x170c30087710a2e 0x22324e6c01d111a) (w 0x1df436d801d13de 0x23ac43989cd10ae 0x145c49085f10be6 0x267228bc6010ee2)))))) (q (q (q (q (q (w 0x5e4140826104c6 0x27360628b70933b 0x267427b836d11b6 0x8b429e833d05f6) (w 0x145c16c801d111a 0x1dcc3be86770dd6 0x267600e888d0c02 0x2ce600e82d91119)) (q (w 0x14fc2a184b50c8d 0x2dac186892096d7 0xd1417d814b11f2 0x145c1168b39067a) (w 0x2234300877d0dd6 0x15240d24b39803a 0x74186888c9733 0x16dc0978448980f))) (q (q (w 0x124c16c8acf068a 0x18fc32786471232 0x150c17d8c071242 0x1df4375822d0a7e) (w 0x1dc44a2877312a2 0x366400e888d0c02 0x18043be86eb045a 0x25e26bcc01d111a)) (q (w 0x18043be86eb045a 0x35e447c801d111a 0x301c6bf89209b27 0x23ac6bc8d9305f6) (w 0x150c4ce89051672 0x145c1e383c30a7e 0x2ce60c486de933b 0x3bc1da80eb0449)))) (q (q (q (w 0xac1e883e702d2 0x167c2cd85b70c1a 0x151c3a18acf18ae 0x124c25f864f1232) (w 0x14fc2a1863f0c8e 0x22ac29983c70786 0x13544758517045a 0x25143b989510e7e)) (q (w 0x17f43bc87650ee2 0x336c228890f0a4e 0x1bac00e888d045a 0x243c29385fd0efa) (w 0x337c44640eb88a2 0x9bc15640ef803a 0x3bc6618873078f 0x1df437580eb1242))) (q (q (w 0x223411685270bfa 0x145c228890f003a 0x2af2075c99d10ae 0x2232077c9050bc6) (w 0x5a225fc01d141e 0x150c439832b01e2 0x740f481e70a7e 0x2484228890f0a4e)) (q (w 0xbec0a189a482d3 0x12fc0b482ad157b 0x223411685cb18de 0x17f43b88965003a) (w 0x5a6228890f0a4e 0x12fe1378a5b0561 0x24641d8836d0e85 0x232412b8071084a))))) (q (q (q (q (w 0x55c1c287b911f2 0xce44d28d9f02a6 0x1df434c84d5045a 0x243c07785270bfa) (w 0xce600e888d08a2 0x21cc19c82610f41 0x23ac0758169097e 0x1b6c28b801d111a)) (q (w 0x3bc29385fd0efa 0x1144487899d10ae 0x7d40fc84ea81d7 0x52c5b588f882d3) (w 0x7a40f389210656 0x8b418289a50536 0x26941e7801d111a 0x74446822d060a))) (q (q (w 0x17f43bc87650ee2 0xce6228890f0a4e 0x9bc4e08b390395 0xc1419c833c879f) (w 0x1bac00e888d045a 0x243c29385fd0efa 0x3d41e7433988a2 0xce4439826f0562)) (q (w 0x267442b80ef0a2e 0x35c69b40eb81d6 0x12f219cc26f0562 0x4fc06586df00ce) (w 0x26941658b07051e 0xce44398305067a 0x1a64075805f0386 0x149c2fe877d0dd6)))) (q (q (q (w 0x145c4ce885701de 0x243c00e888d045a 0x17c4671406788a2 0x359a075c53f0a86) (w 0x215c24988eb018a 0x290c31e80eb11b6 0x150c6c388f90c96 0x179c00e888d0a7e)) (q (w 0x12fa09fc067123a 0x247219cc5ed0bc2 0x12f603383cf9aea 0x26a4475845b1191) (w 0x23e400e888d045a 0xb3416b86b6897f 0x29342b98571188e 0xac417d82611356))) (q (q (w 0x31461580d70556 0x23ac19c849b10ae 0x14cc0ab88c908b6 0x1144487822d1156) (w 0x236c00e888d11f2 0x12f425f88730bda 0x19c48e813f1242 0x4fe29283fa80cf)) (q (w 0x215a19cc5cb0559 0x266427a80c50c36 0x14f41de88db0706 0xad21dec36d0a82) (w 0x16aa1fdc2fb01ae 0x14f429f84290c9e 0xe340798a108853 0x19e0338838897b)))))))) (q (q (q (q (q (q (q (w 0x12fe0bf86a10d61 0x1bc4359847906e9 0xf2c60584110e22 0x13ac274859f0056) (w 0x1de439f89f30eca 0x22ac29987730ee2 0x114448784d5045a 0x38c49843758a8e)) (q (w 0x170c2e982908797 0x167e0e084f68a2f 0x115c1be83bd11d5 0x241446481c10b3e) (w 0x243c29e85271072 0x273230dc06708a2 0x167c42b836d05b2 0x236c29e890501de))) (q (q (w 0x7444685fd0ee6 0xb64339499d80ce 0x74446822d1353 0x2c430882989357) (w 0x215c14788730a2e 0x26ac16582fb060e 0x1bac11686730686 0x1ee40a981c10efa)) (q (w 0x2ccc2b2891904ae 0x27cc033819d133a 0x223430d85fd0ee2 0x20e4228890f003a) (w 0x17c455e8b6a8c23 0x24842fd822d08c6 0x186e00e888d0c22 0x7042cf837d0779)))) (q (q (q (w 0x96a033c0670a7a 0x78403382590852 0x1844490801d03ce 0x19e30d845711d6) (w 0xdd212cc64f1b01 0x96448c825f010a 0x19c48285270c06 0x243c0f381e10c36)) (q (w 0x23e4308892108a2 0x5e4140401d803a 0x766c3801c80cf 0x19ca042c569137d) (w 0x741e742598296 0x96e6c388f8803b 0x282c4b1401d803a 0xef6305862486eb))) (q (q (w 0x5e41e7c54718ad 0x114611a89be8853 0x18b22cfc2d91a81 0x18462b2860b1842) (w 0x2b3c2cd833712a9 0x1d344a887610f32 0x15942a3874913e6 0xc3431843378c16)) (q (w 0x1d264af88288c37 0xc1c07489a112ba 0x1e6650f8acc8ec3 0xcf23dccd35159d) (w 0x2a9a414ca911346 0x255629f85430be6 0x363a4cec0b51811 0x17c0e649ab8936))))) (q (q (q (q (w 0x13b460984e89417 0x2846132828089d3 0x127e24f85710c55 0x1d5a526cb490cd5) (w 0x108c12d47578d12 0x7429e853f0b5e 0x2dc083425b9192 0x12ac1da45af81ba)) (q (w 0x96e12d891894b7 0x2f4a48cc0c518a5 0x85c35b4aa78602 0x2ce62f88b6a957b) (w 0x1324205c4770815 0x3740738224980f 0x183c16986249827 0x314e1d2890e9843))) (q (q (w 0x96c689891d0a52 0x7c44df4c6f9072 0x10c40108b7e9987 0x336e16c82df008e) (w 0xd1422684491a16 0x31bc0a18d3901c6 0x1df434c86eb1156 0x18043b889450796)) (q (w 0x19863308d13123a 0x337e21880210cc9 0x11342248d0b008e 0x34e45e180e30d62) (w 0x1bac455853318de 0x1dc44a2877d0d32 0x8d4689891d0c02 0x198419d825b0462)))) (q (q (q (w 0x1ac40278cde99c7 0x11342248109020a 0x21cc07482fd19d6 0x8d4118833b19c6) (w 0x1b6c45585330cc2 0x1dc44a2877d0d32 0x344c48e825b0c02 0x112466d81048cc3)) (q (w 0x34e4071833f089a 0x251433083cb0286 0x1df43b886eb0d32 0x344c48e88ab0c02) (w 0x255632989548cc3 0xe944878ca31242 0x31bc2fe877112ca 0x247412d88f91072))) (q (q (w 0xe96330888d1a26 0x14fc56680d5121d 0x19862db819d04b6 0x2b6448785291af5) (w 0x6741c286611242 0x259465e844d0892 0x3a43008771128a 0x204c0f083a510e6)) (q (w 0x247412d854103d2 0x2b3462941e19a26 0x20e42fe877112ca 0x344c48e8c6f04b6) (w 0xbec5b589210c16 0x78447588f90bf2 0x349466e83a0874b 0x1b7c2e480f508ae)))))) (q (q (q (q (q (w 0x9bc39989c11b0a 0xb6416f88570fb6 0x1df4375833f0596 0x2b7c44681430c0a) (w 0xf0c2a18b051242 0x344c48e88f91072 0x31bc0f088eb0bf2 0x32ac43943a1874a)) (q (w 0x2484689891d0742 0x23ac47c82fb1672 0x8d419e43a583c2 0x194c19543c385ba) (w 0x24b449080eb1672 0x79c300877112ca 0x78447588f903d2 0xe94689891d0742))) (q (q (w 0x14a45dc890e81d7 0x344c48e85410a7e 0x79e1b6899883c3 0x3aa0f4c0c51369) (w 0x55c66b40eb9b0e 0x357c1e6859c8657 0x22ac299814f0676 0xf542cc433b84b6)) (q (w 0x8d469983a1879a 0xc2c180833b068a 0x96c45585330c52 0x1de43b2877d0dd6) (w 0x12ac689891d0c0a 0x248219dc0eb094a 0x8c44df43a5895e 0x11c0228abe8cc3)))) (q (q (q (w 0x118a409c0e90dbf 0x130256cc4d1084a 0xd6c1a8865305f6 0x12343ed82f10983) (w 0x259400e8143111a 0x344c48e86050ee2 0x89259cc13b11d6 0x11a40754b6b809e)) (q (w 0x19fc0a080649773 0x2ce447c467f876a 0x1a940bf84f09673 0x12ac52e83b5087a) (w 0x3ac45585330c16 0x314e12d85470186 0x2f0c1a183c30cc1 0x17cc32382fb095a))) (q (q (w 0x14fc2a18c531242 0x3ac24988ab0a66 0x2ee439f877d0dd6 0x3384482848b12a2) (w 0x1dcc42b88390162 0x344c48e825b0c0a 0xbc40af84c08cc3 0x259400e8661111a)) (q (w 0x344c48e86050ee2 0x130605f87db10ae 0x204c332848b0e09 0x3a44b4810907d2) (w 0x2dc06184c110e6 0x1b6c07588ab0a66 0x1dc44a2877d0d32 0x24743028bb9085a))))) (q (q (q (q (w 0x38c08244c19a26 0x1a6447c8b390982 0x247447586050efa 0x1a9a260c8571a26) (w 0xbec19f46618d16 0x130626088da8fb7 0x3ac1d2c9550749 0x50c44688eb11f2)) (q (w 0x1de43b283a092ab 0x2ce44bf8cf89673 0x182c25584a50c52 0x96c07588ab0a66) (w 0x1b6c4b1877312a2 0x194c2e646298efa 0x258c17d86291242 0x50c446895510e6))) (q (q (w 0x23e407584930a7e 0x23ac302877d0db6 0x25562608d13123a 0xcec49085f30c8d) (w 0x8c46b482fb018a 0x150c16c8345067e 0x124c45585330a7e 0x19dc34c86eb01d6)) (q (w 0x96c47586050efa 0x25542608d13123a 0xcec1d2888c8677 0xcee47588f901d6) (w 0x223416c80670389 0x67402f85cd0ca6 0xa8c08482fb1242 0x98c07489630c52)))) (q (q (q (w 0x13044aa833b10e6 0x1df436d86990cee 0x7429f88eb0c0a 0x247407584931072) (w 0x232200ec8f91a26 0x7600e88f908ae 0x72033c661034d 0xc0435a401d9b0e)) (q (w 0x170c50d40eb8616 0x236c0628d951332 0x232442b81e111d6 0x14ac487890501de) (w 0x150429e801d0a52 0x344c48e825b1072 0x3be17d8642803b 0xa920f0c3a709ed))) (q (q (w 0x16d4286425b833a 0xcee2b28acd0603 0x1e821d2c3e7137d 0x251424e80f112be) (w 0x1df43b886db074f 0x12f60d184bc8983 0x14ce10a82190a19 0x1c2229ec0310701)) (q (w 0x342a29fc0cd0196 0x112a2a0c14301c6 0x150e6098225071a 0x1da2314c36f1769) (w 0x75e29d81d704da 0x2e9a136c46d0ed1 0x2632236ca23070e 0x12ac223866187d6))))))) (q (q (q (q (q (q (w 0x1e860a980648e13 0x19940eb846d0e09 0x27cc4a2842d0012 0xec421184608013) (w 0x11b669783b483af 0x18a4071844b070e 0x1cfc21684d50a86 0x180c3b889450ee6)) (q (w 0x189241cc837104e 0x11c69c48578aa2 0x112c1f48d3110e7 0x10b441c80e31262) (w 0x1dc44a2877d0d32 0x209c05b80c30c06 0x2d143e448398a82 0x311a446c7e10f8e))) (q (q (w 0x131424c8d0b1826 0x2a543298c0e9157 0xbbc3e9888d0fc2 0x74137828f05e2) (w 0x23260718afe911b 0x112c68583e90cfd 0xfc00480dd0b5e 0xbc40af8083187e)) (q (w 0x1df434c84dd04f6 0x20e44128771128a 0x22ac41883d108d2 0x261c216843f06e6) (w 0x232441b86030ee6 0x112a004c4d5104e 0x38c359803f0fce 0x2404184ad187e)))) (q (q (q (w 0x12343e182f102be 0xf441b988ab1062 0x1374216843f08d2 0x1dcc4c38837104e) (w 0x20943018771128a 0x20a004c8c91072 0x16be26e82f102be 0x16bc3f3c4811061)) (q (w 0x2405880bf0f86 0x19fa004c839104a 0x11a41e883731026 0xfa421f895319e2) (w 0x3a4498842d12d2 0x150c314846c8b5f 0xfa441b882709aa 0x3a4498842d12d2))) (q (q (w 0xfa41b8446d928a 0x2dc236842d12d2 0x261c2d7873f0186 0x1df436d86990ee6) (w 0x3a44988827106e 0x243018771128a 0x11b630786248013 0x1bba307c3070c59)) (q (w 0x943794629804a 0x19fe225810707d2 0x22ac26280250215 0x10b421f877d0d32) (w 0x13163018773130e 0xf4449884690cfd 0x38c33fc42d087e 0x2441b88271073))))) (q (q (q (q (w 0x1dcc4c3877d0d32 0x22ae3018771128a 0x209c1da88730449 0x251422583e9106e) (w 0x1a642458469104a 0x22ac05b80c30efa 0x1dc44a280e31262 0x1c1a46dc42d0c06)) (q (w 0x150c1b848eb832a 0x20dc4138469076a 0x112c1f480b70186 0x25140718931085a) (w 0x274c41186030ee2 0x2c405f87c305e2 0x2441985e31156 0xa1a004c48b11b6))) (q (q (w 0x17cc48a43718c46 0xa1a455c2b10bee 0x1e8246dc2d702f6 0x150441247a1808e) (w 0x23e60048821018a 0xe4413384d51995 0x112c0838047044a 0xed43828c130dda)) (q (w 0x25143be86990956 0xdcc23483d10ee2 0x261c21680c5087e 0x309a482c6030ee6) (w 0x349c268841d1a02 0x185424687c302be 0x194c2f983230c82 0x208c4158905107e)))) (q (q (q (w 0x1df434c86db0b5e 0x20dc4138771128a 0x1dcc4c38821018a 0x124c41880090c06) (w 0x20e400e88f91192 0x1dc44a2877d0d32 0x20840628837104e 0x243018773130e)) (q (w 0x20e426288c89073 0x209c41b8821018a 0xb7442b40098012 0x209e3278cce898b) (w 0x147a236c2d108d9 0x5cc0f548398372 0xabc158831d0642 0x14e43b44857803a))) (q (q (w 0xfac2cc48f98a76 0x184c03b490587c6 0x184c15b862e80ef 0x15e426c8cf4921f) (w 0xc8c3f889e4923b 0x11e43824921803a 0xb4c50849558916 0xbfc18486b09423)) (q (w 0x10fc1e886ee9437 0xce0198ce48ddf 0x2bfe0ba81730559 0x146a5d3c5791b11) (w 0x2ed62f784d90af2 0x2ee62f983230c81 0xcfa076c0ed16ed 0x13ca08cc11d0232)))))) (q (q (q (q (q (w 0x7418f4b7789b2 0x7ae00e81ea863f 0x19b23b7c01d0edd 0x74531466d803a) (w 0x29fe00e8a7e94c7 0x2762513c01d144d 0x7457049d9803a 0x1c9e00e872695c3)) (q (w 0x2c7a578c01d15e1 0x744ea4b1f803a 0x279600e89e493ab 0x2cf257bc01d15ed) (w 0x745644b3d803a 0x229e00e88a69593 0x93a008c01d0021 0x74565424f803a))) (q (q (w 0x5e00e80169597 0x2f9200dc01d0035 0x745f84be5803a 0x5b600e816c97e3) (w 0x291a5a3c01d168d 0x746074a47803a 0x26ce00e89b2981f 0x35ba613c01d1a01)) (q (w 0x744d64c3f803a 0x311e00e8d70935b 0x2902539c01d14e5 0x2ed4406401d803a) (w 0x5cc404881f102e 0x21ac5ce88fa9483 0x1f8417889d298a7 0x196c58f4c6f90f2)))) (q (q (q (w 0x332e11683509957 0x1ad266bc0110ed9 0x2c0c3ae4cdb8606 0x221462988fe99bf) (w 0x137a629c805109e 0x1a2417344df8c3a 0x18765968c4685cf 0x311e008801b0eb9)) (q (w 0x4400d80170ecd 0x33961378d2899c7 0x23ea675c58113b1 0x29ba680c6530ca2) (w 0x2ee40c182ef0b8a 0x26da689c26f181e 0x344a692c2f102be 0xd4a689cb45152a))) (q (q (w 0xbbc18f4ceb99d6 0x34d61ac835b1a4f 0x9244ec831f06a9 0x1f4a69acd35047e) (w 0x1f82658c8f31962 0x242c05f8c7d05e2 0x6a44ec4c7d8162 0x6c00b8cd69a83)) (q (w 0xd6c124831e99af 0x156427a4d6986aa 0x156427b4d6f830e 0x30144ec4d71830e) (w 0x5cc66f4c058316 0x640ba800f002a 0x17cc4908b5499bf 0x4400d87069aeb))))) (q (q (q (q (w 0xc7c4d983589af3 0xd5418e89b29af7 0x9d440a4d7f86b6 0x20562f9801d03d6) (w 0x112a025c04b19f9 0xa0267ec225008e 0x33f469c4d818b72 0x33f621680b701c6)) (q (w 0x2dac2254d85876a 0xc140788b5f01da 0x12b42538b6b876a 0x363e062884e9b0f) (w 0x60435186f506ed 0x364e13086c48deb 0x36560ba81710529 0x21626cbc4d509d9))) (q (q (w 0x3144284d99818a 0x10641c983b09b3b 0x368e2b185cc8833 0x3612645c42d1915) (w 0x1dc40618699128a 0x11a430185410efa 0x34d26c2c4ad10c2 0x217c6d2c65302be)) (q (w 0x2443587ed1b0a 0x30c40982249b0b 0x3c44a9810916f6 0x30c2d7867e9b4f) (w 0x3b4152804f0cca 0x261c4a28da70266 0x1dcc3b886db0d32 0x3c464586030efa)))) (q (q (q (w 0xed43828d851b4f 0x11a42458861095a 0x36146d387c69b0b 0x122c2568705076a) (w 0x342a6c2c86108d2 0x12346c24da9827a 0x151c2784d85893a 0x33026d6c1791b57)) (q (w 0x36c62f18daf8316 0x32c26d9c6531a69 0x29439f888d0852 0x6bc2fe80f90ee6) (w 0x2d146728b0311ea 0x9bc14d888518a6 0x1a644a28cfc8853 0x180c061877d0ee2))) (q (q (w 0xed4214888d8a82 0x1104246848b095a 0x22846c284690926 0x2052214c49d1062) (w 0x17140c189e50c3a 0x17cc13789d3051e 0x314e4f28c108c3b 0x17cc13782f51502)) (q (w 0x60c0e54a818fe2 0xab402889211963 0x32c39781af0562 0x1fc454087330c3a) (w 0x33962f9826f0882 0x187417a8c5314fd 0xac230ec5f304de 0x22629c173152a)))))))))) (q (q (q (q (w 0x3614249848d19ca 0x2c42a0842902be 0x314c24980090c3a 0x11046c2826f0be6) (w 0x33963298d128c3b 0x1f2c1da888d0f91 0xab40d7872e8f97 0x80c59e89e50152)) (q (w 0x9bc0948123051e 0x13aa446c7330be6 0x166c0bf896b0a0a 0x221c116854706e6) (w 0x7b40c18bbb038a 0xac415680511242 0x10fc397803f035e 0x112c44680b10196))) (q (q (w 0x261c39f89450eca 0x17f43b987710ef2 0x223c49787330d46 0x10b443d80e31502) (w 0x209c13785f318a6 0x2467287cb0c3a 0x12342458d85095a 0x17ec249842908d2)) (q (w 0x29fc4e345058882 0x48a446c32913ca 0x6a407c8a7f0152 0x223414c82ad035e) (w 0x248613785f318a6 0x141449080b10a81 0x12b467287cb0c3a 0x2424584690882)))) (q (q (w 0x124c6c28429091a 0x25546d383b48013 0x322c1f484690916 0xbac1798d7a8853) (w 0x422175c6531ad2 0x1df4112869900c2 0x17f41da80c3016e 0x210c25680e30a82)) (q (w 0x4ec0ae815f0f4a 0x30c67e4505908a 0x12b423483b50a82 0x251417588430c3b) (w 0x17f43be87710d32 0x208442284690a0a 0x122c24e884f0fd2 0x26004848d0f8a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,5172326446394993095448576505061428),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,77076031587433920668647574),(25,98967322140813),(29,1008926177124515925),(37,886453928013460644046087569431),(42,963883583378350217),(43,13825794191),(51,32040297616812779986280454),(54,8301940153461960220805),(59,210015244501051),(65,68915708509049480019157140),(66,18777597050402363529304283675741339692),(81,130869245464505973024653331),(104,12080873621),(106,130857387475110),(117,14905541226988472623148),(118,1396163717401862163),(119,210019539738711),(125,14362787991),(126,10470203527),(135,1126021967331434643),(137,8043501078399339872396),(139,38387564191836529467064349),(140,1441187619047448597),(147,846763051944345621),(155,423374102792126490),(159,4685981958111746310192),(164,1585329197751713809),(179,51177427936563469212387987540404125700),(180,13134550210374361653293),(181,1031430430090764457),(182,9408924951217087725728),(183,1071983720276615343),(191,1315079681447600132),(192,1315106069726666756),(199,99517413433477),(201,1062975419295572101),(203,810742502202318980),(204,139654822838458),(205,1026919682631049348),(210,32038674285319895036256262),(211,1324114368627269638),(221,819750800968704134),(222,1035925232349929606),(223,1035927981531652230),(235,74962293110631371300700296),(236,1806001728584532012),(240,8707894637619850805385),(243,887275652884635668),(244,544982287847432228),(245,102266259734690),(263,13208337187768912715823),(269,128452426897000134244352014),(274,1842008532686258180),(281,152464114477142015958780054190553332850734),(295,77378373745326065200660625),(300,544988885588344880),(301,1396207697866973206),(310,1860040528281354290),(326,115465033918161135642271766),(327,103366241058964),(332,1107989974220185750),(341,104465886920854),(345,2892057),(352,864795044384964763),(371,262462633392378466706752110620),(373,77077322904553426873745565),(379,1400667318371532822),(380,544983387359035430),(384,13208422760010325221414),(399,1148524020670759074),(405,1441205211435089973),(406,139650863194294),(408,1035950524204638342),(411,108505778292371630066540609),(412,1108020211259728038),(413,945894393560867997995703713830),(419,135802303979653),(421,73753182891143742128226472),(433,218259904036963),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(440,1387168612170891284),(442,26296534932603932728795168),(443,1459221259950268420),(448,112163609419908),(449,125358017388676),(455,1468220762757849127),(456,1468229558850871302),(459,7933005284632488460420),(463,963883583378350214),(464,1657386792662138957),(465,1035945575865442438),(466,2251609936497483573855380341899308),(467,15238406774100727439415),(474,15053020595190753755202),(476,923326993851793540),(478,208915732987964),(479,932334193106534532),(481,1441214007528112173),(482,986377388634980484),(483,1107989974220185766),(484,119860593524899),(485,188022797295701),(487,1603343596663906340),(504,68629144009654251201440942259461283910),(505,272378244514564324466885181462),(507,1153061706366836926),(508,77380624486822979638263982),(509,9076622340864583655447),(517,15053052129185513480258),(521,277330608654923736974124138512),(524,8523328117690751656072),(532,299613529878632471329365311543),(537,9408839397120100843670),(540,119861130453138),(552,18777495598732707710884520403124232238),(566,208914457567291),(569,869294245496037512),(587,1720444883154198590),(591,14093884496543895789647),(592,1585320400517718048),(606,108211478896886720403791879),(607,32038674276312695781498884),(608,1697910391671627831),(610,1711434935388610605),(619,16108069005),(621,15436906723),(623,15237501552774313713714),(624,15237501552774313558053),(628,881501563393400308432514744324),(635,129757741613220),(637,130857387319462),(649,1121523314164293729),(651,135802303979684),(654,140204444623077),(656,8523422693281852891271),(665,13208337187768711503919),(670,112163609419913),(671,8412530535465772695652),(672,544992735355478036),(673,1012738319093439253098075930628),(682,13429734148748914294828),(687,131957301805228),(688,130307430383788),(698,13503521126143398363182),(699,13503584177088541343783),(709,1080995317645164718),(710,1144046262788145326),(711,1144045712428351662),(719,69825498456117),(727,465562776425904932536773373094775950336020),(736,1896082519909613618),(742,1153061708313116862),(775,14093884496544365289527),(776,4685981958111746310204),(780,74357940935341590908985522),(781,1720444884026638401),(782,465552803382130326839205301343930028671041),(788,30225949706249592599814150),(801,210015244443710),(802,1121499673590669476),(815,1751936540138848260),(816,1720444882952773703),(817,1769950938648330244),(818,1787965337157812228),(819,1121526065091354820),(820,129660319644891343849947155),(821,1823994134176776196),(822,77682671420237203461447816),(823,75566866777478066511241399),(824,15384967400829044949012),(825,544971293066657824),(826,1585320400987488321),(827,3547445),(828,2213848007115335188500),(829,2435051291319650533380),(830,3252489),(831,56831393532348857358355310152226357268),(834,3481873),(835,3547409),(836,1751958533056086060),(837,1769972931565568044),(841,3449113),(843,3514649),(844,3547417),(845,2547999),(846,3547423),(848,3252517),(850,3350821),(852,3252519),(854,14646976032994075500562),(855,14352044320389790793794),(856,1783483730447679532),(857,14499618272979467206722),(858,1819512527466643500),(859,1842030525603495980),(860,14794766178158820032578),(864,3350833),(865,14942340130748496445506),(866,1878068121400131634),(868,109961632456725),(869,3121461),(872,115154169283443240294711316),(873,1261037034869424133),(875,3137847),(877,3547447),(878,1261083214357905428),(879,103374594950219899986845703),(885,3547457),(886,3252551),(887,6896266878942124250284575321800708),(888,3219781),(889,262473514794756239832709087236),(890,3689691126249694732292),(893,3252585),(894,3318087),(896,28412966863738020437475350),(897,80273342496875),(898,14610298737421724516418),(899,92368775725188),(900,14094852773211485651023),(901,109960961769604),(902,80273342496852),(906,1121499673590669445),(907,3449173),(908,267426484283635822124312592404),(909,3514709),(911,2398346971950310670344),(913,3449175),(915,9445818464106672947404),(919,864771401797632064),(921,846776247090651269),(922,3023201),(923,3514721),(924,1143994578694602878),(926,1080944183911415920),(927,3416421),(928,1153054011731583152),(929,544997684097597508),(931,4685981958111746293798),(932,115767265224433358701256726),(933,13245334269153927553118),(934,3481959),(936,2941209),(938,963850593599782998),(939,1643872141999194156),(940,33853944789819434383802372),(941,13540387581146570522690),(942,819735405523927094),(944,572008835561562167),(945,3121521),(946,3481969),(947,1035908187637710950),(948,1860053722890649650),(949,1008886589873487968),(950,810728206269186100),(951,1040435979809554582),(954,25569468520),(955,4169455102501000355844),(959,4464580475937112850464),(960,4686017987456105054240),(962,4501491978483175751712),(963,175930383802428),(968,69827109330999),(969,1117012568181407864),(972,314473646385412919117069566022),(975,869295345141883030),(976,9740200662228529127428),(981,1040455772025577638),(988,36876406917306148840767536),(991,815248301188522150),(1005,1441256888481579040),(1009,1040429932092973222),(1011,15033761877),(1013,77380661380287484403196064),(1015,38387564200851427920691238),(1017,1040455772025577641),(1018,1544768760739938326),(1019,1076477972109123718),(1021,544968543817842724),(1023,609136323133382041686701817990),(1025,4990044759108665685488665401540742),(1027,69827109249089),(1029,1261054628464869384),(1031,130305551278212),(1033,12618969110134265028615),(1034,42374213497940874093789315517537132706),(1036,1441221704109490208),(1038,130305551278217),(1043,77078171670984389979455648),(1044,38387564200831634563891248),(1052,9076838540037124972679),(1059,4990076935272673854947752901050516),(1067,9076667379610442629270),(1072,1491011),(1073,8855301951524280041616),(1081,1261055729184808967),(1086,9408924972109419520162),(1094,631407152995754114171500994708),(1099,9408969986663605567636),(1101,4464580473187864035348),(1103,4464580473187998277652),(1105,1031423831812767891),(1107,9408663734191759048854),(1108,4464580475937247166496),(1109,6752310062980900307046),(1110,140204444647649),(1111,572023677492101152),(1113,484579372508127609298420768501293839138852),(1115,1116972980930379896),(1117,9445881516151260635312),(1124,544992735825420373),(1133,11363649248705133256724),(1141,8449424029661579591814),(1148,227056332455986),(1154,13577312604388730724423),(1159,1720444882952626235),(1160,1080990362527146085),(1164,4464580486932766097461),(1166,1148550411634647238),(1172,12618036870511105556559),(1173,8855473083358559150134),(1174,210015244501054),(1175,14942340133497879494722),(1176,1540282755446382614),(1177,6383316631413488566420),(1178,1720444882952806462),(1179,13171484235866900856880),(1180,3468379737510031573000),(1181,53332152991752),(1182,1121500773102297238),(1183,188022998622278),(1184,1387155418501308469),(1185,1387155418501275701),(1186,3383639),(1187,3383607),(1188,2287643984012358369288),(1189,2287643992258695577620),(1190,3136225745947647541270),(1191,210015244525623),(1192,3416445),(1193,1261055728110796820),(1194,1783483732259881026),(1195,3210102802479960997908),(1196,1265563178176757782),(1197,1720545490481430583),(1198,12655038443398636167190),(1199,1540282755446104086),(1200,1396149973036736534),(1201,1396163717401862197),(1202,3383679),(1203,3137917),(1204,1540278906820018231),(1205,262474119257666047147430658054),(1206,69824827531319),(1207,135802303979668),(1208,1387141674136125469),(1209,13208364209916567396422),(1210,25703686248),(1211,1720444884026662999),(1212,1441205211435089968),(1213,29319919505397767626555414),(1214,2271904730338006202848682145497134),(1215,1711434936193818669),(1216,12617996332616565317651),(1217,12654934865557425012774),(1218,2548021),(1219,3416405),(1220,9076838540038265970854),(1221,1445688469291941924),(1222,210015244632158),(1223,140204444229813),(1224,9445818439365111021737),(1225,3407993),(1226,2531449),(1227,66526158282805),(1228,544983389372448788),(1229,210015244632126),(1230,3456759802610970293228846919682433648594952196),(1231,572023679438299191),(1232,1720444882952658999),(1233,3137857),(1234,544971293200875552),(1235,8412724170455587283040),(1236,544971292596895776),(1237,12618144956902162350135),(1238,77379554359460933263442077),(1239,19647332212727234408218646),(1240,75867068865325044331724948),(1241,869296994543542434),(1242,544965795038658580),(1243,9445818439364976648352),(1244,1387138925356941332),(1245,1441256888481480736),(1246,14130714927699797540944),(1247,262470492037476332793191841836),(1248,968374537145360519),(1249,134703597158452),(1250,1098981675319402643),(1252,3088693),(1253,1148522370866495638),(1254,1878047778421571637),(1255,14093884491596093440062),(1256,1108020210789826710),(1257,1098981675453816980),(1258,105015844151461),(1259,3416373),(1260,869298644079460514),(1261,1535760461839237140),(1262,257522057164249056065618214932),(1263,571989054014909715107240132740),(1264,1071983718196240553),(1265,140204444623079),(1266,1148522920622260386),(1267,1085473624411111560),(1268,11342733448),(1269,3449209),(1270,139650191073343),(1271,1396163717603188789),(1272,8855464075059792781364),(1273,3383655),(1274,6678428501746964791380),(1275,63777589254200074196631684),(1276,1148518522240155798),(1277,1531270607113969684),(1278,1040432131183132807),(1279,1040442026653720711),(1280,8892402623948336406704),(1281,9445881516149314232496),(1282,115465033918152339079282710),(1283,9445818464102981640328),(1284,1085473624411127944),(1285,96768366002185),(1286,1860016886029533206),(1287,210015244443713),(1288,169328750534692),(1289,4686022493256701952060),(1290,3121463),(1291,1855518784765788192),(1292,1157562001888280640),(1293,1783483730917580844),(1294,4686022481711024578582),(1295,1724930340168548422),(1296,98966516178965),(1297,3813571725788028250200155760373684982306095108),(1298,51509735027119074808543427315323944964),(1299,9003092097790079762628),(1300,1080994216388403336),(1301,1387141674270367780),(1302,9372026978707803414633),(1303,940942028424285317519381069860),(1304,208919893852268),(1305,1121496924677243028),(1306,12618144956902162448454),(1307,886458763716739078921877053478),(1308,4686022490505305563183),(1309,3514711),(1310,73751559406503730701631636),(1311,13134568226422339821604),(1312,734156016010969188),(1313,140754200477877),(1314,140754200461543),(1315,77380144655275139454468253),(1316,9445602264932790042685),(1317,1080989267109191734),(1318,8215262291120861381497029038063620),(1319,77380144857956366622785709),(1320,1153054011731607725),(1321,1148555905367113890),(1322,4501491978482571673632),(1323,9076883578782177681577),(1324,3468379737511575330854),(1325,1010197459362780703868869771330),(1326,1711434936193916973),(1327,12987016787982039646225),(1328,140754200477925),(1329,9445818464106672685228),(1330,131956697792621),(1331,74357940935341591244529842),(1332,1085498366040080493),(1333,8855464076159304409142),(1334,819754093932625941),(1335,1098981675453816996),(1336,74357940935336641831592114),(1337,1040433780048076967),(1338,1387155418165714980),(1339,1026930671908069381),(1340,9003042535651304448173),(1341,114861087431616193937047612),(1342,38387564223371075929227312),(1343,851279847053607069),(1344,5172489875034758844498768365617180),(1345,292764214899245064),(1346,153935319138324),(1347,2531609),(1348,102770058244436240212721684),(1349,1098977826827509908),(1350,1387155418031472676),(1351,572003885611655200),(1352,1720444884228038718),(1353,1531332180906229780),(1354,14362632343),(1355,1720444882952634419),(1356,2793753),(1357,170432825581606),(1358,792728653515522181),(1359,2810165),(1360,3210116313280386695188),(1361,26297162157928486757777430),(1362,9003042556543501901988),(1363,1720444884026400827),(1364,6937193211099269804917620864696407),(1365,1107986125795016767),(1366,13208413748962578186278),(1367,170427993702438),(1368,1099004218328064164),(1369,136902687916128),(1370,2398346971950310670356),(1371,170428664832038),(1372,819740900598652982),(1373,1396146124611698710),(1374,15089936610131060293671),(1375,103374594950228148538884118),(1376,1540278906014556182),(1377,10469777492),(1378,3210012724991399206932),(1379,124825649627337670324174870),(1380,77378373754332164943773841),(1381,77380661164111952100982929),(1382,14093884496544566927454),(1383,1711434936194211900),(1384,1121530463808970977),(1385,139650863194285),(1386,1121523316177813670),(1387,14362534021),(1388,77380403053828803430449297),(1389,633897844481704544924962390160),(1390,9150553435095270719608),(1391,9408965501208202059959),(1392,869298643609600157),(1393,1107994922022486151),(1394,1144046262788087982),(1395,314470321470415540720478142508),(1396,2809977),(1397,193520556818512),(1398,279807698323500494243930439716),(1399,1148554810352263394),(1400,77378373722804218773110941),(1401,9076870067985174544455),(1402,9445602264932722991264),(1403,77380144655277889642840224),(1404,1108012517093335079),(1405,1040435979809603759),(1406,1107989974488637606),(1407,135252682399907),(1408,633902378359595187678180262094),(1409,1148524020133937318),(1410,572023680109625406),(1411,103366240837765),(1412,1080990362929848404),(1413,126458199326803),(1414,103366241058837),(1415,1108012517093875847),(1416,544992735355494422),(1417,572023680109568085),(1418,124807187701924),(1419,124806717800596),(1420,9445818464106471563440),(1421,1148548762367180966),(1422,1153027618216861757),(1423,77380144655275140729553056),(1424,77380513828852892863684768),(1425,9445881518350417797303),(1426,125352446664771),(1427,9445818439364506919072),(1428,628947897897755379059177734292),(1429,1031423832416747653),(1430,1108016912255041711),(1431,1107986125795221654),(1432,314470925933311831188466696224),(1433,13208364209916567396390),(1434,1040435979809628310),(1435,572023680109404210),(1436,1697919189308473421),(1437,74357940935336641697374386),(1438,9408663735841026490518),(1439,13208413752811003355174),(1440,572004986935320598),(1441,8855301943827497287845),(1442,1148524020133961878),(1443,9408924972108614082722),(1444,13208413748962577801223),(1445,1121500773102297223),(1446,1121527164602957921),(1447,9445881518900173586611),(1448,1108016365720871110),(1449,572023677492002848),(1450,633902378211998707192077582498),(1451,1035913683047817277),(1452,109961632292925),(1453,1950094376940470304),(1454,140754199961781),(1455,1396163717603188774),(1456,1026930674324349033),(1457,1080989263015518292),(1458,109963377123391),(1459,3210026235790281318420),(1460,5192928280801167231442936556495010),(1461,3813849396697815097338119068442337100580708356),(1462,9408924972111030050985),(1463,1747442840008957956),(1464,15384967400829514850324),(1465,1787965339640979460),(1466,1657386792460812336),(1467,1099008066954502340),(1468,170428463505427),(1469,153937332404243),(1470,1396161518378606614),(1471,207993875794555023565875363844),(1472,1823994134915096582),(1473,13208440776058102145091),(1474,13208440776058035019846),(1475,1144034165945630846),(1476,15385134050510079828018),(1477,76774722469722402436710526),(1478,170428463505458),(1479,3088695),(1480,25502244924),(1481,1711437684973281340),(1482,1720444884831576111),(1483,1720444882952527919),(1484,2292182188181463694134998152306694),(1485,3099395315889445421062),(1486,77077913330981370322133154),(1487,13208337187766832357414),(1488,1396146124343336982),(1489,3088665),(1490,544994935452770340),(1491,9445881521099398504638),(1492,886471457437845056170932953120),(1493,544992731664138248),(1494,9445881516150924902576),(1495,13134568226422474448964),(1496,9445881489759759950000),(1497,210015244607582),(1498,1148550411634647206),(1499,18858582120),(1500,9445881521098123124919),(1501,1031424932129906845),(1502,115465402853049207104331808),(1503,1441221704109482016),(1504,108312969494662),(1505,175926223003680),(1506,1026940575633997924),(1507,1261054629538693142),(1508,169876694155284),(1509,968378385771700374),(1510,125357547167876),(1511,175926222905361),(1512,1603340298196131908),(1513,1720444884026376251),(1514,9224493560170953719986),(1515,2271899778577775274351287710793772),(1516,15053047628335000698926),(1517,11806488200064138600480),(1518,9076883578784056795311),(1519,981902380337037398),(1520,9408947493957323702462),(1521,2398355985746635178004),(1522,77078097884006443927306402),(1523,1860056473280430142),(1524,1117003217701371920),(1525,1837515932202229766),(1526,1288081174836994062),(1527,2941239),(1528,1085473625552068770),(1529,134153036538019),(1530,1098984424098521116),(1531,1080983771162443888),(1532,19647332235249081641074710),(1533,74357461319984127709347974),(1534,1148550411433287887),(1535,1144046262788169902),(1536,7261894951168312449307894763348000),(1537,170428664832050),(1538,633894518238582130567208517792),(1539,1010265461698437987236542169120),(1540,421967749342159459622661963987299036446724),(1541,13208337187768711651407),(1542,92912021200905),(1543,77380661294713593589498018),(1544,9076653868811560542377),(1545,1842020080779714564),(1546,815248300919816325),(1547,75264709141078651300274302),(1548,1148554810150936802),(1549,1711434935858372661),(1550,206716307038309),(1551,1724945734069534770),(1552,208914457518133),(1553,1544804499364626494),(1554,9445818459157528420528),(1555,1013429776953188487),(1556,1080989266169765993),(1557,3468379745756368781332),(1558,9150490364358582894712),(1559,1540282755446382647),(1560,9003042540049216602260),(1561,1080956277666685031),(1562,1080990365681393769),(1563,9003096601389706944685),(1564,7564052382712339865754),(1565,1099008066954502308),(1566,1148554810687914225),(1567,75262642858011976906588310),(1568,1080995317645303982),(1569,1121527164602982497),(1570,314473646385435442613838397520),(1571,8043708269823003770934),(1572,66522601144340),(1573,188574767759422),(1574,9445818463006959935664),(1575,1616862093402554430),(1576,1540353673946374166),(1577,1108003168359694499),(1578,1031423832416821381),(1579,13134590746619634556964),(1580,69827109437502),(1581,73752924623203818026598532),(1582,2292182188181057955849465059819566),(1583,11363649242107861958661),(1584,1387141674270367764),(1585,544992733207724052),(1586,153935184896022),(1587,1261061226339942420),(1588,1441187618577842208),(1589,188022327369783),(1590,186922681524277),(1591,628947291553228117385169780764),(1592,544983389372465207),(1593,544997684567384131),(1594,9408924968812025217169),(1595,991299),(1596,544983389372465174),(1597,1148544913740783817),(1598,628931877306252117802262110229),(1599,9445881521099398504670),(1600,1031423832282701990),(1601,3539065),(1602,9445881514501254799550),(1603,9445881516150522241214),(1604,1585320401457250321),(1606,1085473624411127972),(1607,170437120548914),(1608,36875853429412795251048468),(1609,170428463505461),(1610,19647332212729983992594454),(1611,1121499673456427156),(1612,140754200461495),(1613,1153027619291398207),(1614,9445818464105330450577),(1615,238052790689845),(1616,9445746397715199697053),(1617,1720444884228038750),(1618,115457101791187840623108118),(1619,9445881516150320914622),(1620,15385134050509878386741),(1621,72846082535909922618753184),(1622,572023680713678910),(1623,66522601144328),(1624,815246651652620424),(1625,175926223028284),(1626,175926223011895),(1627,9003042531802678108308),(1628,544983388030165042),(1629,671102870770851908),(1630,15237433991081509568534),(1631,188022327394323),(1632,1099005318040944804),(1633,2150158270771006118243477641109550),(1634,1396185707164614678),(1635,1071983719337238694),(1636,11437553318590417354774),(1637,869299194304921649),(1638,131957301805245),(1639,77380403125888047273132192),(1640,1387141674270367773),(1641,1585389670891126816),(1642,1040424433662099591),(1643,981897982156111924),(1644,1040432130579267720),(1645,122105418783589787358388268),(1646,1040432131183288470),(1647,140200685887542),(1648,1031424932129874068),(1649,1035947774888738918),(1651,75564874335441879278264467),(1652,10330568541177865740320),(1653,5192928280801462217218529659584674),(1654,119860593524820),(1655,1144046262788145329),(1656,1261055728110698504),(1657,1040435979809603750),(1658,1148548762367180998),(1659,1148550411634393254),(1660,2576128490155799620174094440783916),(1661,572023680109387824),(1663,1040457421293019305),(1664,1157565304919687264),(1665,1860038328989499447),(1666,66526762426453),(1667,860254053643714592),(1668,1324087980348203017),(1669,544992731664138260),(1670,1540340480276619286),(1671,9076667379610442653865),(1672,1540282755446358035),(1674,66522601127944),(1675,262468980880201814504038776836),(1676,815244452427899013),(1677,1396163716931960851),(1678,1540285504695230486),(1679,1080989268317249641),(1680,175930383802416),(1681,117658213949526),(1682,77380144799395826363605149),(1683,9408708777335999340706),(1684,9408879915220948369577),(1685,1720444884026613847),(1686,1720563082667606103),(1687,188022595969106),(1688,30830486412040401280090116),(1689,2576128491667288936085707345477676),(1690,77380661164108104280064160),(1691,153935990145032),(1692,153937466892296),(1693,1585320401457225760),(1694,30830043577577798159613956),(1695,8486529194685113376822),(1696,58337644489923968843964578),(1697,262463237744553761983627837444),(1698,1747451633954234372),(1699,9076870067982288863382),(1700,9076870067985376010409),(1701,628946386445504106124769886382),(1702,1724914395572043808),(1703,1153058410180100150),(1704,136905774579814),(1705,3468379745757912367124),(1706,1008926177124515936),(1707,262470492037476332790507159556),(1708,96768366002309),(1709,10469416981),(1710,1067448230181314708),(1711,262472305868963647901279993884),(1712,9445800424966601416864),(1713,113945944521174806136946767),(1714,423386199433150484),(1715,423386199433420820),(1716,77380661164111952570761376),(1717,119687567288493311217205314),(1718,13503521126143398363185),(1719,9003096601389706879145),(1720,1085493417432424617),(1721,188025011888210),(1722,633902378027445676620377243712),(1723,7748194942240954458372908090081324),(1724,981897982156013702),(1726,69827109249079),(1727,77378373745326065670439072),(1728,1387176309222187044),(1729,1071983720276615337),(1731,465557787682851136399674957637017089269764),(1732,9445881521099197178046),(1733,130857387212871),(1734,1860038328989442086),(1735,1008905279020638229),(1736,112163609419925),(1737,1878099459092267090),(1738,134152566628500),(1739,13134550211474074664996),(1740,1080962874132307989),(1741,103374594950228149008785430),(1742,1026919677798555669),(1743,1697904892972613687),(1744,1121520016099434630),(1745,1153061707239112815),(1746,77077322904560024413290653),(1748,544992731462811668),(1749,13134590744420476813348),(1750,13134824936549104001092),(1751,9003051565391419973801),(1752,1040457421158785193),(1753,77077322904560024413290656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722680,get4 s2722680 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722680 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5041b9804700c9 0x41433f844b020e 0x10fc4aa867d01c6 0x25142568505885a) (w 0x1dcc3b88699130e 0x7aa3d2c6030efa 0x19fa3e2c243049a 0x31922d7c5af01d2)) (q (w 0xc244df47cb81c6 0x17cc57f82ea908b 0x57c17549218646 0x261c4a28504938f) (w 0x1dcc3b88b110d32 0x31430180e30efa 0x36a2004c4ad0012 0xbac42f4b1181c6))) (q (q (w 0xbae3f688230f8e 0xa3a632ccff1111 0x2c421e8c7d1b5a 0x31f624687e105e2) (w 0x144156834d0389 0x7b439c8857035e 0x5e40bf809b0a2e 0x137c1b98c570a86)) (q (w 0x1ccc13788b9085a 0x249441f82f11afe 0x12343f0815f1956 0x207c24088ff10ba) (w 0x62c53744df928a 0x7d43124c8b8bc6 0x315c26f817f0b72 0x57c65589250a8e)))) (q (q (q (w 0xdcc40f848111fe 0x1f841788c8b1216 0x5fe41f885d091a 0x1fcc05285c718dd) (w 0x25ac66e803f01f2 0x31f421f817f122a 0x1104071844b070a 0x261c492826f085a)) (q (w 0x25143b989510e7e 0x1a8c25683b50ee2 0x207c65585fd125e 0x11a424088ff02be) (w 0x12343f088b90916 0x2441f887910ba 0x25bc0c1885682ff 0x251430e44df851e))) (q (q (w 0x17f43be87710d32 0x122c45c817f1126 0x3143d2417f8012 0x10a4004817f1172) (w 0x2052004c0091172 0xc8c1a9823f0492 0x764f2801c82ff 0xbaa214c15914bd)) (q (w 0x454435885f02be 0x210c3f489c685d7 0x24464461d909e 0x5cc4fc87ec8013) (w 0x83c1a047a582ea 0x1fb60c58c308683 0x26ea40ac5d909e9 0xac37749bb845a))))) (q (q (q (q (w 0x27e602881c48ddf 0x35e2175c2eb0f8d 0x5c6234c31802e 0x31be18e81ea988f) (w 0x337263ec48d0fc1 0x8c44d24cab84de 0x17643f94ce58606 0xb641414cfd99ba)) (q (w 0x8540d34d1384c6 0x35ee68d80ed1af3 0x1d9a004c4af0011 0x6c46794d858fe6) (w 0x261c4a285ae9b4f 0x1dcc3b886db0d32 0x244644da98efa 0x23263e281cc8013))) (q (q (w 0x73a692c65b1a49 0x36d60c5816b1366 0x892637c32118dd 0x36126dbc0b70186) (w 0x15b43164d8586d6 0x33fc5728d489b73 0x9d44644d498bee 0x6c467e8cdd0756)) (q (w 0x36ee0fb82809193 0x35b63168d6d0679 0x166a6dec65b148d 0x33744064dbf8ada) (w 0x24146984dc182ea 0x35640cd81c69b87 0x277e4ef8cfc9b8b 0x6026e3c4170b1d)))) (q (q (q (w 0x332c5ba4dc983ea 0x6c4286890c96eb 0x332e29c8537033a 0x10fc48180b1196d) (w 0x178c4814cb797a2 0x15025e8cbd1196e 0x1b141308bd1087a 0x261c39f85390a76)) (q (w 0x17f421688370ee6 0x2d7a5e8c00910aa 0x369447b4cb7809e 0x204424684810fb2) (w 0x215441b8bd11116 0x2c4e0048b13123e 0x18b448b82fb16e9 0x2c0c0af891f1b7a))) (q (q (w 0xb64240888b11ee 0x123431287d90596 0x14dc29d88110a6a 0x21c441b89f31996) (w 0x14ec362826104c6 0x25943bc87650a72 0x17f43b989510ee2 0x26004842d1626)) (q (w 0x35fc578823f15c1 0x211e13788469023 0x5c43f48a331035 0x1ffe3ff851e9627) (w 0x1f7a5bacae50a35 0x2a41644bd1817e 0x17140c188b703d6 0x29fc4e9828f0e66)))))) (q (q (q (q (q (w 0xa6415681a9035e 0x9bc49385f3111a 0xab419488ce911b 0xa4c22e8a7f0352) (w 0x9bc44685ed0bc2 0x2b8c28f4ccb8012 0x372e22e88489aff 0x177c4564dcd90b6)) (q (w 0x2c4c6658dcc9b9f 0xdb41d84dcd8012 0xf626b803c9ba3 0x1cd42ce4dd389ee) (w 0x1cd605f87e08b3b 0x10b46eac0e31681 0x37662168b409baf 0x2fc3e94ddb81ae))) (q (q (w 0xaac1148ae49bbb 0x6c467e8cdd09f6 0x332c24088fe99fb 0x29fc0d482ad0652) (w 0x22342f685e10526 0xda2665c26f0012 0xda626d85dd015a 0x27945a582ad0362)) (q (w 0x62439a8897167a 0x17b42f08a331516 0x9bc6708ccb17a2 0x136e19a80b10012) (w 0x213a39ac0b11b99 0x136c39a88978902 0x240588b131bae 0x2c4c6eb84db1442)))) (q (q (q (w 0x3e226dc0090162 0x6a40d781eb19ce 0x1e6c49682fb055a 0x215c06b89311476) (w 0xa3c4b785c50306 0x9bc22082f113a6 0x2c44488bd10e6b 0x1e6c3174ce7895e)) (q (w 0xab449882fb1476 0x2ca40d4860b01ae 0xa4c31382f114fe 0x215c5944dcd84de) (w 0xab26efc26f1516 0x123417d87c91a82 0x28ec3cd826f125a 0x37346ef80d71262))) (q (q (w 0x339c2f685e10526 0x2c4589826f095e 0x19644084ce78c4e 0x210c44b8de182be) (w 0x2c4c673885b1442 0x22345e84ce78162 0x2a044494bd18162 0x1f22540c11505e2)) (q (w 0x343c4ec4de3817e 0xa4c5408de31bcb 0x9bc5e885ed0bc2 0x120430e4bd18162) (w 0x339c5e88a2110ba 0x240588b1309b6 0x14465889e489b7 0x22dc0d782b1055a))))) (q (q (q (q (w 0x9bc44680cb019a 0x375c49385f31036 0x12343ef461d8012 0x33a658c00917a3) (w 0x32c2673c0a515ae 0x27e407c461d8c3a 0x29fc0d482ad043e 0x29c24fcc5ed04de)) (q (w 0x33419789f706d6 0x5cc0d78ddf0196 0x376c49e8b2f0562 0x17b419a826f0c4e) (w 0x332a4fbc61d0bc2 0x27e2538c0091626 0x1972145c0cb0516 0xec46a781cd0b52))) (q (q (w 0x2774467836d08ba 0x117446745a989aa 0x3542d2865d13f3 0x16a448a8d4f039a) (w 0x2b8c02889e51216 0x60c07c8b4b035e 0xa2c3228c8b02f2 0x9bc14d842d0882)) (q (w 0x2a5406585e10bda 0x60c59e45a98882 0x6bc53f87390c8a 0x16a459782b102e6) (w 0x27dc53880cb019a 0x17b419a826f09b6 0x26c41b449f78c3a 0x1f321b4c1a90362)))) (q (q (q (w 0x123424087d308ba 0x211a30ec9f70c3a 0x17b41b485ed0bc2 0x9bc2f0829319c2) (w 0x7321b4ca330312 0x6bc02882bf13aa 0x28cc14983691696 0x178413780091626)) (q (w 0xeb422f436999ce 0x211e6e784f7039e 0x206c44684af0e69 0x170c07782ac8e6b) (w 0xc6c5cc40ef84de 0x244c4e7833b18ae 0x5e40c18c6f19e6 0x282449180ef0522))) (q (q (w 0x1cfc3a6879b00ee 0x24c439087251476 0x1445818927095e 0x32c45b803f035e) (w 0x9bc14d80d70e6a 0x322c48487331036 0x137a077c00905e2 0x60c637433b84de)) (q (w 0xac4155851709bf 0xcec06588b7035e 0x2244178873301de 0x3be13780091036) (w 0xa4c54084af1b99 0x17842f6826f1626 0x12bc62589308677 0x1cbc5a582fb0a2f))))))) (q (q (q (q (q (q (w 0x2d2c07c473581ae 0x110439a888d98de 0x22342d447358306 0xa2c32281830e6a) (w 0xa2e06680cb0882 0x1cba2d4cbf50fe1 0x29fc0d7864509be 0xa2c49e8b2f0562)) (q (w 0xcec06580cd0b52 0x45407785ed0bc2 0x187413784db0012 0xa2e22e887e81df) (w 0xcee658844106d1 0x2a2c4ec8c6f1821 0x17842f6826f192e 0x136e1378de486d3))) (q (q (w 0x29426d8715019d 0x32c42f6833b06d2 0x3c0678d948677 0x32c42f0833b0032) (w 0xda624687c88677 0x136c42b81830c89 0xcec158817306d2 0x18740778cb10bda)) (q (w 0x372c42740ef84de 0x2442d84810677 0x232402a81cc89bf 0x2b941fe81eb049a) (w 0xaac27d87f30452 0x17b415882750bb2 0x3be07784de8b53 0x2b3a26fc3a30761)))) (q (q (q (w 0x2c44ee461d8ec6 0x1cd6148829302f2 0x8b411b8be90399 0x22362be851a8ec7) (w 0xa3c0e580cb1859 0x25b443b49b18e66 0x27de0778009139f 0x298a538c0091199)) (q (w 0x2a0632785810486 0x10b421f8a9912a5 0x25146c38d02952b 0x340c2458d869533) (w 0x1b840618947128a 0x3a42168cb517c6 0x1b9a589c143060a 0x2f3c0d0807f0436))) (q (q (w 0x16ac4df822d0ac6 0xc142a2854f189a 0xdb40eb407f8846 0x6fc54a8c2d00ba) (w 0xa3c4d880b10196 0x75e39988770882 0x1ac40d180630cc9 0x2f3c5af80ed1a72)) (q (w 0x1d1437586db0d32 0x1fc0eb817909d6 0xc14430891309aa 0x1fe004814310ee) (w 0x15e463f8a5114a5 0x209c0ae87bb00fe 0x110424984ad094e 0x2440d8da51122))))) (q (q (q (q (w 0x2d7a03fc4230c9e 0x1b6c1a18d39181a 0x340c39486e10d1e 0x50c18280e91262) (w 0x1fc0ed8a8083af 0x224426e887703ae 0x1fe004881b1b4a 0xfc4a38a2512d5)) (q (w 0x22dc24583730d1e 0x32c54a89531542 0x129c25680e90162 0x1d8c5ad87448437) (w 0x2d7c2de819d09d6 0x1b9e0a183051806 0x1cfc34b8bc71b55 0x2437386d50db2))) (q (q (w 0x1b9e2a3814301d2 0xa3c058821b1acd 0x1fc49186e702f2 0xb2c16882dd0e66) (w 0x29c418281431626 0x21dc4308da51122 0x27dc49380ef1036 0x260c4b4407f8012)) (q (w 0x1b9e24088fc8437 0x173203fc00900fe 0x1d16328825519d6 0x1fe004807f17a1) (w 0x2a623b1c96d124d 0x2f8c37080c3128e 0xb2c1828143196a 0x260e43b8861085a)))) (q (q (q (w 0x261c34b8a3b0cfd 0x300c4d8c6d50db2 0xa3c14880b104c2 0x21dc430848b1306) (w 0x24484818b0bc6 0x3bc004887701e2 0x36943b1407f80fe 0x245e880091036)) (q (w 0x224407788770dce 0xa4203fc00900fe 0x56c1a8476384c2 0x25b407788649307) (w 0x28962c38c1893ef 0x2a063c189651521 0x219254ac80f09e9 0xb2c5894a9992da))) (q (q (w 0x178445688ce967b 0x110422f807f13ee 0x2d6e5ca8dbe93ef 0x25a25ccc04f1a61) (w 0x28ec08281070f42 0x2daa3d0c0e90d2e 0xe1c23d8947128a 0x53c4a98aa10d1e)) (q (w 0x7bc2cd447b885a 0x19b440e84f496d7 0x178426c8daf148a 0xe4407481d8316) (w 0xa54407c4f909ea 0x27da5e3c5cf0ba6 0x2f4a5fac07f08ba 0x184e3098269183e)))))) (q (q (q (q (q (w 0xa4a601c5b90c59 0xec2606c0b1167a 0x2ffc1db8c118706 0x312e240886a983f) (w 0xa3c138818303d5 0x32c653f8c978526 0x8943d086d916f1 0x1c4c13084e08f43)) (q (w 0x10fc4ee87190e6a 0xed433e87a106e6 0x1386216848b12aa 0x2fd4077896d1895) (w 0x1dac01f866a8e6b 0xb4416e87330d6a 0x30341398b130596 0x32c410680c3016e))) (q (q (w 0x22146ee88050162 0x1e862f088ff131e 0x11e418284ad09c1 0x27143b5803f03ae) (w 0x11ec3e98b3d0e66 0x135438c836f06e6 0x2bb20ebc547085a 0x3540bc84d30ac6)) (q (w 0xe6466a822d0a3e 0x1dac03581b313fe 0x1f4c59e8733138a 0x1e840eb88f5091a) (w 0x30f444288fb0a8e 0x23cc47f85e7131e 0x12042f0886110d6 0x1fc4fb8bf50e6a)))) (q (q (q (w 0x204c08441d781de 0x101c1c3897a88f7 0xeb433644e18932 0x62c3f68b170cdb) (w 0x143239aca430bc2 0x31722b4c5690342 0x174c39a454b8a96 0x1cd60c585e1052a)) (q (w 0x6ac1518a7f0ec5 0x1dac03581cb033a 0x12343e980cb019a 0x21ac40280e91362) (w 0x1cd424080b110c2 0x178426e818b08ba 0x1d8e24687d28e6b 0x1fc4fb80ef0e69))) (q (q (w 0x228c1b2407f83ae 0x2122077cd950fda 0x117442d41d780fe 0x225c03f81d70012) (w 0x204c083407f80fe 0x41c012843e83af 0x1e860228d3c8e6b 0x20423f6c381144d)) (q (w 0x2f1c521489782be 0x90c58c49dd8316 0xde427b49f78b02 0x12dc3c94aed8aae) (w 0x124c63f4b138966 0x27762f089dc967b 0x13b25fac5e71879 0x1cfc362843f04fe))))) (q (q (q (q (w 0x139c60d427f930e 0x1c8433b8951050e 0x288a276c2d90e52 0x1e545074a2394b6) (w 0x182c03f842d04fe 0x9fe26a8009124e 0x304c27684791445 0xdcc1b780c501ce)) (q (w 0x1fc2168dd904fe 0x24493860b116a 0x12ac023896a84ff 0x1c8408389310896) (w 0x21da1b7c42d0d22 0x376406b80e91192 0x242440d827f1226 0x193c5388009124e))) (q (q (w 0x2414062850484ff 0x251438b87650896 0x1e0c3c4878b0d32 0x151c2168acf0f1e) (w 0x1fc00488b505b2 0x112c482850489db 0x25143b286970e36 0xa0c36386cd0d9e)) (q (w 0x13b42dc80c51193 0x1fc2a382d9116a 0x248c0718009085a 0x31c6e144ed8012) (w 0x112c26a804f0172 0x1da43b282a30506 0x1e2c36d8677128a 0x10b4567878f0f06)))) (q (q (q (w 0x41205cc2630a8e 0x1e3c34c8a238286 0x306c2dc88c894b7 0x31416c842d14b6) (w 0x15bc2cd48c980fe 0x59c6098231076a 0x19dc3b2817d02f6 0x39c3c7878b0da2)) (q (w 0x242413f84ec8adf 0x1174465427f8012 0x31403f44ed8caa 0x11e42b78a5a8da3) (w 0x1c5c63686d10916 0x151c16c8acf0f12 0x2414025456f80fe 0x255435389150097))) (q (q (w 0x198c4f9876519fa 0x1b341b988790cca 0x3a406e80e70d8e 0x2324141871901ae) (w 0x16d430588b9018a 0x13b42a3856f0b72 0xb6432a864b085a 0x352276c27f00fe)) (q (w 0x6c42d4456f8ac6 0x12ac1c383f28b6b 0x192c6eb890a87e7 0x3a44d889628d9b) (w 0x9fc27686cc8da3 0x13b62c2839e84ff 0x1b360c6837d09ed 0x2f8c25682ff1089)))))))) (q (q (q (q (q (q (q (w 0x153438bc1431ace 0xb6400488b51192 0x1fc23c848b018a 0x38c38b471981ae) (w 0x1c6400e81ed116a 0x248c062848b08f2 0x206c6eb89270c9e 0x1c5e03f800905b2)) (q (w 0x1c662168dd5124d 0x1b323c5c95f0505 0xf60c6837d007a 0x251434b871b0cfd) (w 0x250c33fc6c70d9e 0xb6445a80c5108b 0x2438b887701e2 0x9fe13f84dd00fe))) (q (q (w 0x41a38bc1b10ffd 0xac0118b710d22 0x296e6eb88ce920b 0x2dc2538c64b08ba) (w 0x3a44224c0d8056 0x29c413f4845818a 0xa8c1f48b9884ff 0x29c6216844b1262)) (q (w 0x2e6613f80090dcd 0x120461ecb4111fd 0x18d427d4c5d885a 0x332e0d88cdd0556) (w 0x23fa627cc4f1665 0x38c4644cd59baa 0x23ec675c54719cf 0x22842168cd50c92)))) (q (q (q (w 0x14126c3c27f1732 0x361c479450587d2 0x5e462b4d8784fe 0x361e2408d869b5f) (w 0x31726dfcae306cd 0x24bc6b34c5d81ae 0xa1c48281810d46 0x232433f848b0a9a)) (q (w 0x317428e88fb1b1e 0xb6426e827b01ae 0x22845cc8d8700fe 0x10b466a454d84fe) (w 0x15141168846920b 0x38c0a188c9156a 0x7447d81871b1e 0x11042a689050a3a))) (q (q (w 0x361c03f82d904f6 0x9fc40288a11732 0x3a433f454d8902 0x21ac1318d8f0506) (w 0x361c26e827f04f6 0x1534430807f05b2 0x153610e81be84ff 0x9fa423c19d0545)) (q (w 0x15ac4df427f8902 0x190c31580770636 0x11e44a8879b12fe 0x24c43908a3b0916) (w 0x19fa464c60b095e 0x2e606289430172 0x19fe2458479137d 0x28e42b284d507e6))))) (q (q (q (q (w 0x38c46449058c16 0x2e66271843e925f 0x275c4c386c514ea 0x2414245847906de) (w 0xb4c13180c5085a 0x182c07480b905c2 0x248c49789268173 0x22d4448865b0ca6)) (q (w 0x24ba1b7c07f0012 0x1954447889310f6 0x1fc1b786590c96 0x24bc47d436f84fe) (w 0x2214326865711fe 0x241b788fd1142 0x155213fc27f00fe 0x120413f436f8eae))) (q (q (w 0x26cc1a68afc84ff 0x1d5e3328a1a8aab 0x22a38cc0090e31 0x1240238075081e) (w 0x1a0438788db0f76 0x1abc379815d0cca 0x12b4225882712aa 0xac4af82670926)) (q (w 0x251434282870506 0x122c23c89d716e2 0x414348868f0d2a 0x110424687df0286) (w 0x31416c88b5085a 0x1fc071859111fa 0x257a024c0090e32 0x25144df8283095a)))) (q (q (q (w 0xbfc184823513ae 0x2f8c55a86910d1e 0x11e40718143020a 0x22d402489230916) (w 0x2444880c505b2 0x1eea024c48100fe 0x326c319408b8282 0x12bc4988a3b0f36)) (q (w 0x12343ef815f01c6 0x103e12a89270c16 0x2b84413863b06ad 0x11045e885811036) (w 0x57c5e8468184aa 0x2c642b1840f0d02 0x107c2d9440f84aa 0x233420784608d03))) (q (q (w 0x124004827f0882 0x22d44648926881f 0x206c4e3468581c6 0x24491868517a2) (w 0x1b9c207807f0092 0x17b438b40498012 0x1a166eb887e881f 0x233a34acdd510fd)) (q (w 0x1a16024845d0d0a 0x1c3e06282d916cd 0x1c6c4b485051261 0x1b1c36789450d2e) (w 0xdcc13385428a0b 0x2dc44a283b50506 0x122c23c84ad13ae 0x41461586910d1e)))))) (q (q (q (q (q (w 0x23142a1c0e30286 0x10b416c88951186 0x278c43f807f018a 0x9fc64c85df08ba) (w 0x2192342c0490d0a 0x3145b3871788ba 0x1fc342828b05b2 0x177c64c46858092)) (q (w 0x232c5328ce68e33 0x117438c8685112a 0x117443f827f0092 0x2d9c43a48278092) (w 0xb644308ceb018a 0x211438b487b80fe 0xb64430804910f6 0x10b4282484580fe))) (q (q (w 0x4cc498450581d2 0x12243dcce912c6 0x209c34288450516 0x31421685428d0b) (w 0x1fc24088a105b2 0x16d406b8c3c8a87 0x2752413c8050882 0x33640e68827064e)) (q (w 0x6c43f982ad0756 0x171c2e5854311ea 0x9fc21688c11932 0x23cc24080490bda) (w 0x9fc02487190902 0x209e24088848a87 0x16ca2a1c6850a86 0x14144a148458ab2)))) (q (q (q (w 0xb64062848110d6 0x150c430868500fe 0x298a2a1c685104e 0x278c43c46858452) (w 0x1aa46b548c990de 0x298c1d78a06920b 0x6a462049d58b62 0x17145818bb91646)) (q (w 0x76c3424b678b96 0x1a160af89ad06b2 0x30f60b88173038d 0x1a6436d80e910f5) (w 0x1c7638989450e3a 0x1c7443c848d05d5 0x1fc062842d087e 0x1c7624687cc85d7))) (q (q (w 0x95461e88c10d0a 0x1fcc1d581cc8d0b 0x4ec547487b8362 0x21ac3b18ae106b6) (w 0x15f42e388ff10f6 0x95461e8a4513c6 0x1d440814c4188ba 0x17c0ce80e31666)) (q (w 0x2bdc0e781c70276 0x16cc2b08207040a 0x189c2c783b7082e 0x95461e80c509ba) (w 0x1f4a3a8c8f50ac6 0x23fc0bf848d15c2 0x17142e58b2d0ea2 0x30f422085ed1932))))) (q (q (q (q (w 0x137412a89d51882 0x4ec1ad417f88ba 0x324434782cb19d2 0x98c062842d0ed2) (w 0x2bde31089428ea3 0x5fc43587510a0a 0x228462088f509aa 0x954342845d13aa)) (q (w 0x1374024854304fe 0x1c720bfc07f018a 0x2e2342c7f91bc2 0x1c723a8c8cb112a) (w 0x1d4446789d5938e 0x23043fc868510ca 0x5fc024854300fe 0x23ec450892e8d0b))) (q (q (w 0x24be6948b668ea3 0x32642e5875111fe 0x23ec45080b88ea3 0x4ec3478ce88173) (w 0x138c3108d690ed2 0xbac4a18a750596 0x98c05c850511fe 0x2014450875110d6)) (q (w 0x10b40bf868508ba 0x1242a1833504fe 0x2e6240807f018a 0x5fe64c85cb125d) (w 0x98c07489b11989 0x138e22e88c285d7 0x1c5c435450591e6 0x1c6443082eb0a87)))) (q (q (q (w 0x2e4024827f0a0a 0x23fa175c07f018a 0x177c30485e713f2 0x12413f82eb0a0a) (w 0x355a024c4810172 0x350a05cc38d070e 0xe142b7427f8346 0x352411482aa85d7)) (q (w 0x24c2282c1b11b06 0xe34551456f8fea 0xbf466d46858346 0x2dc437782868ea3) (w 0x2922377c9d7130e 0x1c40e7476985f6 0x8dc2ce84288feb 0x2b5c0cd4429881a))) (q (q (w 0x24be34781048b3b 0x1a12511c0e31445 0x1fdc5fd468581e6 0x292605282b08fef) (w 0x2d9e1c2819d15a9 0x38c257813d1855 0x12bc18c856e9883 0x31762b18b4c8adf)) (q (w 0x15ba64dc57b0b61 0x3316131856f81e2 0x33561be819509f1 0x73266dc27519e5) (w 0x23ca4f4c9e91366 0x146a673c8fb0a56 0x6346604ce98b0e 0x2ba44984ceb86fa))))))) (q (q (q (q (q (q (w 0x34a6110858a95d3 0x147a549c0b11525 0x5c3854d6796ea 0x2ba26c3c01b0022) (w 0x95461e4ae981d2 0x372e29388349b87 0x29d653a8dc91285 0x34126e4cca910a9)) (q (w 0x6a46e24dcd895e 0x1a5c38d85ae9b8b 0x1b3c4a3894511f2 0x10b413189430d8e) (w 0x241c29489008b5f 0xa6c43085ae8e37 0x139414345af818a 0x29cc6744ddb96e2))) (q (q (w 0x326a674c5ef03d6 0x17dc6a34417882e 0x351e0a787d29937 0x132249bc93718ad) (w 0x2c3fb4ddf8812 0x3786681868e8fef 0x2126f1c58702dd 0x12e421940858ace)) (q (w 0x106603884188867 0x3352490c15f1241 0x17dc5ee4cd58bc6 0x34be2178d2e97bb) (w 0x34c219bc525066d 0xd7c3144d3186be 0x314e0ba8c528c53 0x1faa6dec15f1b79)))) (q (q (q (w 0x365465847eb8ca2 0xf6037803c9963 0x27da0bfc64d02fd 0x2fcc64b49f78c9e) (w 0x1bce1ae86f2992f 0x2f1a4b5c35f12d5 0x178c0774bc78b86 0x152e29a854a81df)) (q (w 0x21205cc35f0171 0x68451b40858a6e 0x35ee0028d7a946f 0x24da309c3110c25) (w 0x31ac53849378a4a 0x18a6023862894e3 0x122635c0bf1881 0xeb427b4de58a4a))) (q (q (w 0x37a61b98b709bcf 0x4125f7cbef0a1d 0x28343474deb829e 0x86c2de8aa2941b) (w 0x17c1d8421b81d2 0x13642c28c189bdb 0x28760718a1c9833 0x25e46f7cd030dc1)) (q (w 0x2514349847a9be3 0x11ee37086e5128e 0x37ce11a82310d6d 0xaba419cdcb1065) (w 0x33a26e5c5cf0bb2 0x31e23e2c7c5149e 0x149c48a4df5870a 0x269c47a4df79216))))) (q (q (q (q (w 0xad417d8630934f 0x147c06a85d90ac6 0x28d4224838501ae 0x126c2fb894512ca) (w 0x13fe27f84469bf3 0x18025d1cba30209 0x149c40644c18982 0x149c4624dfb9012)) (q (w 0x15e458d4dfd9186 0x2c6e0b98177103e 0x1f7238dc9110e35 0x33a2488c7d50a56) (w 0x279467985d904ea 0x14ac4044ce98362 0x98c65c4809902e 0x37fe1148d489973))) (q (q (w 0x216642c852910a5 0x380646585291189 0xa124acc9590209 0x2f2613380dd1792) (w 0x236c143817d02cd 0x1324159810482cf 0xace0a2849d01c6 0xac25dbcbb70215)) (q (w 0x16a2701c17502e6 0x6c427e8ccb1b82 0x103c02d87f28b53 0x3564102819a881f) (w 0x87c0f54dc1838e 0x25942b1828c9c0b 0xe1439880d5128a 0x381e24d897b0992)))) (q (q (q (w 0x200e0d885f71005 0x158c06a84fb1551 0x16dc49a862b05f6 0x25142fb849b1bf2) (w 0xd9c3f945b792ca 0x37fc6c14aa986d6 0x37fe10081ea9bf3 0xb3e16782db0d69)) (q (w 0x33ca16dc2650505 0x158c17d85230bb2 0x11341468935070a 0x17dc4a289650892) (w 0x158c57984468a47 0x367a49ac631126a 0x329430085631b16 0x251c12d80e912ca))) (q (q (w 0x10c469e425b81d2 0x10c447c868a95e7 0xadc0d38d3d0d4e 0x854011881303ea) (w 0x258c1518cf118c2 0x1b6c34c8677128a 0x26d4300877d0ee2 0x3a414d886104c6)) (q (w 0x112418b8af28d17 0x21844a28d03197a 0xd12579c0e90536 0x33c616b828703de) (w 0x362e36d879d0c5d 0xdd6182814306e9 0xa8c704c04f0899 0x1aa46bd40f381e6)))))) (q (q (q (q (q (w 0x22a2705c6b10cd6 0x38245794e0d82ae 0x2bce4a280e9197a 0x28d22d4c5a91931) (w 0x6a51ac35f06c2 0x85469e4e09821e 0x384613188469c1f 0x1122709c0f90569)) (q (w 0x3856252842f885e 0x1e8a4c0c4311301 0x2b4c43147a3846e 0x2f6635b8bd890c7) (w 0x2a1e0828a8718c1 0x1e2a70bc5271205 0x1a4434789d7128a 0x176c156478b820a))) (q (q (w 0x5e45d245d18ba2 0x386e0c182909c33 0xcca1d3c947074d 0x4da70ec1db03be) (w 0x24ba04ec26b013a 0x16ec5f74137997a 0x147a497caa30546 0x2bbc4064847908e)) (q (w 0x16fc4974bef82ee 0x12cc63f421b8436 0x12bc09e8958925f 0x32f60748a8692b3) (w 0x86a70fc0e30f15 0xbec6d1421b81d2 0x3a43b88d9f158e 0xc146f08a22958f)))) (q (q (q (w 0x25141c28d9a9b47 0x67434780d5128e 0x378607489490212 0x2514710c4930899) (w 0x2b1e0748771158e 0x3c44ae87491409 0x1d424aec3190e93 0x28161a2833f046a)) (q (w 0x272e13080d71395 0x388e2b3838712e5 0x15d2712cbb3123d 0x25aa2bac62b0432) (w 0x1362238449009a 0x18c2695c5651a55 0x319442f46318636 0x28161678a0498cb))) (q (q (w 0x11161c28445108d 0x211e06080b50449 0x142a37ec6fd0d55 0x13ca221c5bb0886) (w 0x10ae21583d907ae 0x389e4448527110d 0x38a63eb85290fb9 0x38ae44785291111)) (q (w 0x336e4f4831d19b5 0x38b6447852b110d 0x2572167cb81059d 0xe34226495d895e) (w 0x10c46884e2f81ce 0x37ac5c08a049a23 0x2e0c4584a05829e 0x96e183825a9163))))) (q (q (q (q (w 0xf1e0d885f7078d 0x2c3c27d82210391 0x9c41b28a7303d6 0x7aa110c5d304e6) (w 0x185c5ee8519149e 0x2d1c6c485d50c2a 0x293e19186510af2 0x306a539cae106a5)) (q (w 0x353a587c77312a2 0x27460d88ccb13a2 0x23625c1c457118d 0x2e0c47b8d4f8902) (w 0x6c3814b8391d2 0x2d426c4c0170022 0x196c6504deb8af6 0x1e3c37587869c63))) (q (q (w 0x412719cc1b05b2 0x9545394e35818a 0x151460d4a738352 0x114c571839e9c6f) (w 0x146c28f82b10af6 0xc5c0d08c4e9c73 0x146402e81ba989f 0xba45f8405d8a36)) (q (w 0x2bd61118af48377 0x38ee2e185cf144d 0xed406c80df0449 0x16fc13386ee9c7b) (w 0x50c0a087a88ddf 0xce62e183388f53 0x256271fc4b31771 0x1cc0e6495981c6)))) (q (q (q (w 0x5045d14e419ab2 0xc6c6dc4ba38c02 0x16141cd8cf49c87 0x33461718cd09c8b) (w 0x391e4c682eb088d 0x392608480210209 0x86e0d1838d0435 0x392e16e82d11a65)) (q (w 0x1a4c5bc8e490449 0x393637086e5128e 0x1145f6869b16bd 0x22426440418082) (w 0x340c34787310212 0x12141da408981d2 0x1adc04484990d37 0xd0c16e82d1045e))) (q (q (w 0x355a044c477067e 0x39240848485008a 0x1a4c5bc82a50932 0x1b8437289471a06) (w 0x22607484770112 0x143a5a8c5e916a1 0x2d240848045008e 0x8bc11884128a1f)) (q (w 0x18045c78ba0845f 0x1146a14b49934a 0xa94724810904d2 0x2de434c8b490542) (w 0x2e3e300877d0db6 0x1ee6183860b0f71 0x220a5f6c4810e19 0x195c58f4e4f8012))))))))) (q (q (q (q (q (q (q (q (w 0x2f9e5f386e0963f 0x326a728cae10f9d 0x76c0da876f0452 0x166604285989ca7) (w 0x234c72ac45d1179 0x57c57083549caf 0x396e05280f89cb3 0x13da72ec0311451)) (q (w 0xa0c0bc85b91c6e 0x352a71bc2d9050e 0x27421ebc3b707ae 0x16d62fb85b50c4e) (w 0x147a3fdc2d90ff5 0x33a6a5c17302ee 0x25d43164e5f85e2 0x543ff4e618c16))) (q (q (w 0x357a3ffc17702e6 0xb7c4544e6387aa 0x1fe4576873c9ccb 0x3c00c85291bf6) (w 0x399e27e8171002a 0x2ac2734c9751319 0x334a558c17702e2 0x2ac42af4cd38e6e)) (q (w 0x5dc0b881dd09ea 0x8e6360823883bb 0x142a360c31117a5 0x226a1c7c50d071e) (w 0x1ff25e9c5b90c42 0x28fc62f4e6b8902 0x28fe0be89d70e7e 0x201254fca9f12d1)))) (q (q (q (w 0x3c3858e6b08ba 0x166a736c019002a 0x14942b2860b0c3a 0x774404461d8a8e) (w 0x202640485e303bb 0x2024737c0090e19 0x640078e6d116e 0x1c2a404c591002a)) (q (w 0x39ac4028e7188ae 0x3c4048e6b8eaa 0xd12404c0150032 0x1fe2739c23702a6) (w 0x32d43ae4e7588ae 0x3c00c801505b2 0x32ce17d8cb29cef 0x39dc2f981751c26))) (q (q (w 0x18043be86eb05b2 0x22dc404876d0e5e 0x640b9800f1cda 0x207a709c0150882) (w 0x22dc3978e13100e 0x5400c800f1cda 0x170c5ba8d4a9c27 0x164429481dd101a)) (q (w 0x22dc0f1817702e6 0x5400c800f1cda 0x3c73688b71cde 0x1a2a0eec0150032) (w 0x14a466f81e3818a 0x384c0ee87fd0012 0x20243b68e6d116e 0x39ac00c800f002a))))) (q (q (q (q (w 0x77600a8019001e 0x35522e1cc9f0ef9 0xefc738880997da 0x2dd60ee83c50772) (w 0x322a5f6c2631929 0x147c3b34c958596 0x7741b3836b0a52 0x2dc061866a8ecf)) (q (w 0x1464113858c993f 0x1bb41c74e138a3e 0x1c2e22e870a9cd7 0x16442958a271789) (w 0x39b42f18bc49cdb 0x177c5134e6f8a56 0xb840bd8d809cef 0x98c17c4e7992fe))) (q (q (w 0x1d9c6c2819d0eba 0x38ec45b80490a52 0xdac2c88bc51cee 0x1c1c1b383650e06) (w 0xf145ba8bdf0e1a 0xbe60ee83bf0772 0x22dc02485e51cd9 0x2f7c1b2870306d6)) (q (w 0xee41e28b750e1a 0xea2f2c1dd077e 0xbe426e85e508ba 0x1c34383827b1b0e) (w 0x7741df83b9078a 0x361c22e88088077 0x7741dc83bf078a 0x1c0c03f870c85f3)))) (q (q (q (w 0xd9401d876d1cde 0x22dc5ba8bdf06d6 0xee41df83c505f2 0x26fa01dc70703ba) (w 0x11f416a82e516b6 0x1f1467a42d5891e 0x15e42ea86150c2e 0x189217cc64f18fe)) (q (w 0xb9635b854b05ca 0x9bc5a280591605 0x358c16a8ace877f 0x1dcc4a885470c16) (w 0x1de43b2877112ca 0xf1605a866285ab 0x1bac26a85330681 0xd063b889f30efa))) (q (q (w 0xaf445981ef097d 0x1c1a086731152 0x1dcc39f84d50006 0xc25f43418c06) (w 0x14cc60042bb8576 0x187c27544bf89aa 0xd040b484bf0576 0x27c36288f908de)) (q (w 0x1bac26a8d0b016a 0x27cc3b9873f0efa 0xea04fc6030ee2 0x6c15dcbf70022) (w 0x250a1a0c41d184e 0x387a237c42d153e 0x24144c04533818a 0x1f8c64b45e59af6)))))) (q (q (q (q (q (w 0xe6c6f5461f8526 0x7ec10283f88ecf 0x195c53043f983b6 0x914570476d8bda) (w 0x1f165068108848b 0x2e2a3f1c5b9159d 0x7cc339480981ea 0x13643d548b383f2)) (q (w 0x27a413a8da68f57 0x2a408f49058362 0xf4c5cd411f814a 0x2a7e099844c941b) (w 0x1a61cc80690761 0x1fea5bac3e912d5 0xb040944b8b84c6 0x139448541218242))) (q (q (w 0x19dc4a882871c6e 0x26643be877306da 0x31449380090c02 0x177c660412985b2) (w 0x19dc4a88e368583 0x2d425cdc77d0ee6 0x2f1626c8d51182e 0x1a025fbc64f1759)) (q (w 0x14ac30246818ab6 0x363457c844c9803 0x20a257cc0e9128a 0x2c7409f4829860e) (w 0x2a04312461d8c3a 0xd6c1ac82cb05f6 0x182c2a3861d045a 0x1e142dc8bf88c3b)))) (q (q (q (w 0x2b6e56d863e9503 0x2e1258ec56b0cfd 0x8a40f54c17866e 0x354673586b0984f) (w 0x114c7298ae51935 0x16c41038c269af7 0x163a613c2bf0b66 0x39726c2c5ab048e)) (q (w 0x63427a84f907b6 0x151c2928bae9bd7 0x18fc69483529c77 0x394e57083569a53) (w 0x212a6c2cd850b65 0x15f45314e5d8902 0x1d22179cae105e6 0x397419d47498936))) (q (q (w 0x39ae2ef8a448677 0x93a736c5631319 0x2632122caf1048a 0x309209acc59026a) (w 0x9e4057424f883e 0x1d9e2fa8766815f 0x21625bbc55716ed 0x2122737c8490846)) (q (w 0x17cc5f24e7788ae 0xa843538d789cf7 0x194463f4e7d8546 0x2260ab80889cff) (w 0x26fa740c1fb19d1 0x128c30d49299252 0x2bae2518aea8c37 0xaba0d2c04f0349))))) (q (q (q (q (w 0x109c64e444f889e 0x3a0e0308baa993b 0x1dfa2bac5750c5d 0x17c45f24e8582ae) (w 0x9dc07a82b09d0f 0x7d42784e898bf2 0x2c0630a8b0089e3 0x2e3a745c615021d)) (q (w 0xb147024e8d83e2 0x1cfc4a88a7a9d1f 0x3a46114858c94f7 0x1354107850f1a85) (w 0xd41ee8380841f 0xf1606083c4806b 0x29401680510e19 0x307660e88d49a87))) (q (q (w 0x381615f81fd1c09 0x6240d88d191465 0x34665a988de9467 0x38141478d4319b1) (w 0x6c41e387fd038e 0xedc1c14e939956 0x218c2c68bff00d2 0x2b8c06a85a5117a)) (q (w 0x291464b80a50e1a 0x17dc0d8826f0bc2 0x31bc0c581891956 0x87c749818313ca) (w 0x34643fe83c71c0a 0x50c4f288e1045a 0x3a4c0c18c6f1102 0x26d210fc3c70ffa)))) (q (q (q (w 0x2b8e36980c10046 0x346642680bd0fa1 0x1d5e06c80df0ead 0x36606c80df0cc9) (w 0x3a4e18482ff0d11 0x3a562fb83991071 0xad230cc4370c31 0x17dc0da816f0452)) (q (w 0x3a6615f89d29d2f 0x29c74c80ad1669 0x29459a40a78bc6 0x177416182c713a6) (w 0x9bc26c85f7014e 0xb7c3e740a78bc6 0x81c53742c79102 0x6d40f5819109ea))) (q (q (w 0x29c00c85e309b2 0x2cd41378a48966b 0x81c14b4a498bee 0x3a662f1819109ea) (w 0x292474c8b2d03d5 0x640538b350a36 0x29e13784d90bee 0x65466a880f1655)) (q (w 0x10e459d4a498bc6 0x15641e0829703d6 0x335427a839f101e 0x2cae2f1800b032a) (w 0x203c1bf8e990abd 0x335459584f909ea 0x5cc0dc8367032a 0x17dc28d851902de))))))) (q (q (q (q (q (q (w 0x29c2f1826f09b2 0x203c74a836482df 0x64474c84f90072 0x29c2f1826f09b2) (w 0x17dc0dc8d7e9657 0x1c1a59ac26f09b2 0x29240538b351552 0x31e2383c26f09b2)) (q (w 0x2d7440d8c5907f6 0x352c27a85a1070a 0x205c52088010ffa 0x1c1c0b8817303ba) (w 0x13f426e816f0ac6 0x178c13784d90bee 0xfee2f18c3682df 0x20e22d0c03b0e79))) (q (q (w 0x157a39ec5f7073a 0xdfc27a80110af6 0x178c26c83651782 0xd9447584f886cb) (w 0x6d459581eb14ce 0x147c67f85191a96 0x29c2f1826f0bee 0x29e26c816f0e7a)) (q (w 0x3c0b88ab118b5 0x5bc05383950e0e 0x205a053c5e309b2 0x53c732416f83ba) (w 0x31bc4ec8a7886cb 0x3dc4fe457b8bc6 0x2a2c4538b288e0f 0x3342d0481b84de)))) (q (q (q (w 0x6e43d548398196 0x177431c82b491d7 0x18e647585a0856b 0x118a475c9e515f9) (w 0x22f2520c39d0732 0x12343e14a498e3a 0x192c7354a79905a 0x117c2d086391482)) (q (w 0xf821cec399073a 0xe742d040338066 0xf7c1ee8666873b 0x2b940f2819887bb) (w 0xcf46dc8e4a8333 0x28ec375848b0f36 0x1b7a0f2c60b0e52 0x1dc44a2877d0db6))) (q (q (w 0xe4437e8d7887c3 0x35b41ea875a8c73 0x1bac234860b0c4a 0x25943b989510efa) (w 0x2c141f785ff0ee2 0x9cc01d43d59cc2 0xa3c2f181950526 0x5c464687e48dbf)) (q (w 0x1bf60ee881702e6 0x7760ee8b1b102d 0x13e237ec6fd063d 0x37ec2f182971526) (w 0x5c40ba8009085a 0x1204402417782ee 0x1fa40bb875508ae 0x3c00c82cb05b2))))) (q (q (q (q (w 0x18043b98987002a 0x1bac659862703ba 0x1ff43f886010efa 0x2ab42bb897282ef) (w 0x1d6e0ae8c748aef 0xa920bbc1770ff1 0x1b6c0748d9f0a06 0x35e415147e58efa)) (q (w 0x7cc31247e98542 0x263219ec2dd067a 0x10fa3f8c92d0432 0xbdc152481793b6) (w 0x5ba17bc42d01d2 0x370c0b749db97de 0x2a4e27e8bc49483 0x38fa558c2ef1c35))) (q (q (w 0xc842bd4afd8c2a 0x293e2f98a4e8af7 0x309a2dac29b0b69 0x13c31c4b1b9c0a) (w 0x2ca629b8bd88c73 0x37121f9c57107e5 0xf6c1eb4b2b83b6 0x27462f489d087af)) (q (w 0x2f2240dcd951035 0x3a409b4b35816a 0x2cee1818b48826f 0x8820eac1d5045d) (w 0x17dc71c417582ea 0x8be29582d48443 0x143a0eac1d50465 0x149c10742338a4e)))) (q (q (q (w 0x31bc4d987be841f 0x29040d883c7063a 0xc762118bf685ab 0x9545018c2519ad) (w 0x194c42488591cde 0x2ffc6e889988a1f 0x5bc05880cf138e 0x147a5a4c5a100d6)) (q (w 0x2d2430f896f0b8e 0x27a406a823f05d2 0x1c6c1cc81b313fe 0x242d0806b1b6a) (w 0x57c1a8461f82de 0xa9424682fb1222 0x3a4004877d0db6 0x276414781c10c02))) (q (q (w 0x29ac0b7819d035a 0xd46004871b05aa 0x36944b7c48d1221 0x25b45164b4982de) (w 0x1c6c16a8a6b1692 0x187c009800901de 0x25be4b7800881df 0x71c0d6848d1c51)) (q (w 0x5ac55889b303d6 0x32c4b785e30316 0x2430f827301de 0x20e41a840ef82de) (w 0x1bc0e58db512de 0x5bc077800b0312 0x15546ac85a081df 0x17dc67e8897014a)))))) (q (q (q (q (q (w 0x14843458a6b0362 0x2c438d89f109fa 0xec21a8c16f138e 0x1bdc20e8c131bea) (w 0x1bc36683771452 0x13741ae836d003e 0x41c3148c788c3f 0x18041e8877d0d32)) (q (w 0x1b3607186299332 0xf4430f80d30136 0xd4426e80b11332 0xd4600480ef01a2) (w 0x14ec29c8dc910e1 0xc1f486f28c3f 0x251463c86291262 0x38c4b7c6010ee2))) (q (q (w 0x36a453584dd145b 0x10fc1e888610012 0x3bc30f860108f2 0x32ba5a4c42d130e) (w 0x13c02382a50266 0x25a41f48bc59a62 0x30c05b80e915d2 0x246cc8529085a)) (q (w 0x1dc44a2877d0db6 0x3bc5a48a6d0c02 0xd9c0558cf29693 0x14140d88df91d2a) (w 0x14160b784d919fe 0xf428280c510b1 0x3664490852b1b3a 0x23e43794bc99442)))) (q (q (q (w 0xc13383e908d2 0x38c63c86291262 0xf443008771128a 0x216426e842d087e) (w 0x2ac58140038012 0x6c42828e9506ce 0x5bc26c8cff13be 0x2d245e489870006)) (q (w 0xe00480ef06a2 0x57c44b83490245 0x168405480ab19e6 0x14844ef81b11222) (w 0x5bc001871b091a 0x2407783511692 0x24140c28c6e8007 0x1bc01e871b19b2))) (q (q (w 0x5bc0048b490006 0x2f12001c99306a2 0xfa436d80c3016e 0x31e4574877d1b52) (w 0x218441180e90c02 0xc00488371866 0xf4423c8a2c807b 0x29c41080c51332)) (q (w 0x20dc61a84dd007a 0xe00480031852 0x31401ec1e71735 0x2c431440ab8c02) (w 0x29fc130826b0526 0x33d42f78587088a 0x25a412d8385107e 0x29c41180e915d2))))) (q (q (q (q (w 0x1f0c05588210bc6 0x1b6c0b7842d091a 0x18043b889450efa 0x30a461a84d909ba) (w 0x1802077c009104a 0x3574090403d807a 0xc077412389ae 0x3a641308a7081df)) (q (w 0x11e44458a2c83cf 0x13744cc803d07a2 0x25ba1a4c003018a 0xf4427286ef01ce) (w 0x2e4414382831332 0x38b416c80c508f2 0x19dc00489970692 0x18043b989510efa))) (q (q (w 0x32ac53543498006 0xd4638d80d701d2 0xec44b584250f6d 0x41402f804702a6) (w 0xdb41e88479020e 0x38b43be86991332 0xfa41c2871b09fa 0x18043b889451262)) (q (w 0xd244f8835118f2 0x135e001800901de 0x30c05b88731a61 0x31e449883e909ae) (w 0x1c6c4f884fd06a2 0x1df434c80091c5a 0x3bc3008771128a 0x345a1a8c3490006)))) (q (q (q (w 0x30c05b848b10e6 0xd7c3be86991332 0x1dc44a2893107d2 0x36a226bcc790c02) (w 0xdb46d88841087a 0x33fc300835f09ae 0x157a26bcc79070a 0x2c406180b703ce)) (q (w 0x36c46d484f506f2 0x210c63285e30316 0x1b6c27e84d909ae 0x18043b889450efa) (w 0xd7c1a8834901de 0x79e0018c79070a 0xd7c2458cb71a2d 0x2dc670892b07d2))) (q (q (w 0x1b6c00480b10186 0x25144988c790efa 0x25ba26bc6010ee2 0x266423484e587a2) (w 0x79c715885909ae 0x1dc44a280091262 0xd2400180ef0c02 0x1682001c35109ba)) (q (w 0xa0f3c27719d6 0xdb465d400381c6 0x9844868cc1052e 0x14a42f1818b0596) (w 0x245c42a8b9111f2 0x3bc1a483510006 0x18043b9877112a2 0xa52001c42d0012)))))))) (q (q (q (q (q (q (q (w 0xc1fd81750162 0x62c6d884d919aa 0x36c41b689990bc6 0x5d625586b281df) (w 0x2ed21a4c4b305f1 0x21e21a8cbf70382 0x1b320f1c85d03c6 0xa8a26bc0c509ba)) (q (w 0x12940ba45059362 0x21544208ae90916 0x1c0c282417590c2 0x26c06e82670eba) (w 0x78c0ba80c509ae 0x6740d981b110c2 0x13742c8852d0ea6 0xd440c680ef09fa))) (q (q (w 0x37600480030846 0x25944aa84ab1c8d 0x21c43008771128a 0x10b4430817503d2) (w 0x135e6378da683d3 0x14161c280e318f1 0x1d4c0f4852199fe 0x13742c8852d0df6)) (q (w 0x135a314c4fd0012 0x2f7444981eb04ea 0x18a442e81e30252 0x5e40c3835101ba) (w 0xc21185fb02e2 0x37607784d909fa 0x21740948c8d1125 0x335a0b8cb6d0362)))) (q (q (q (w 0x6742498c4714b2 0xbe463d8349070a 0x5c40f1891d176a 0x136427e85fb03ba) (w 0xc06e8aed01de 0x196c12a89ac81bb 0x2ac246885f0f8e 0x3bc0ba81ad02e6)) (q (w 0x1644296875301ba 0x13f400484dd0006 0x3740ba80c50d16 0x1644296875301de) (w 0x13f400484dd0006 0x122c015837682e3 0x3140b881e91332 0x1d4c37886fb02ea))) (q (q (w 0x137400185910a5a 0x37407784fd0012 0xcc57640dd8a42 0x94442240338aae) (w 0x5c61bc8b7681df 0x12bc0bace250099 0x122c31384fd03c7 0x1dc44a289650e12)) (q (w 0x7a623c842d0c02 0x5c00883671239 0x20fa17ccb870036 0x136400182f918f6) (w 0xbe60f481dd01ba 0xde40b885e30065 0x374001842305f2 0x193c30a892e8067))))) (q (q (q (q (w 0xd2616e8b8e85f3 0x32d44f683518286 0x224c3be86eb0a43 0x22e4001865b0c02) (w 0x18a643c80e9123e 0x7a401982f9107d 0x1802019c00301ba 0x2ba206ec9ed0fca)) (q (w 0xc2118e310926 0x2406e889318fa 0xcc6e6891510f2 0x36a41c68db681bb) (w 0x122c4458889076a 0x2ba40748c7907d2 0xc143f241e98c02 0xd22366c6010012))) (q (q (w 0x134409d8cb5060a 0xcc21186cd121a 0x12cc001864f10c2 0x1df437580e901ba) (w 0x1d1451043498c02 0x1f946d487c305f6 0x38c43ec87d70f82 0x1804246834903d2)) (q (w 0xcc00184230012 0x374259886108ce 0x2dec33289548693 0x32bc3be80630d32) (w 0x1d6c3d387a90c02 0x108c24687c71c62 0x12cc438800310c2 0x37463c8387071a)))) (q (q (q (w 0x38c1a4803310de 0xd2609d84d081bb 0x8b41268825134a 0x13464f28559189a) (w 0x25144b2870903c5 0x245430087710916 0x1bc62338033085a 0x1bce16585450779)) (q (w 0x12bc27fc4ff1319 0x18043b8894512ca 0x1bc6378842d0012 0x338405884e5087d) (w 0x38c4449812910ba 0x1f8407189310926 0x1dc44c38945091a 0x10b42fd86010ee6))) (q (q (w 0x119c26e80030846 0x1bc448f883f01ba 0xbec0bb84d0887f 0x2bf430a84b30c82) (w 0x37421f864f0be6 0x2d5206ec0030846 0xf442f443f93ca 0xe146388a6d1082)) (q (w 0xde412a81c30762 0x18a201ecaed0316 0x21720e1c0030c9e 0x1b3406288931a4a) (w 0x245448f87e11b52 0xc430803310f2 0x143a268c601091a 0x36a4397816b018a)))))) (q (q (q (q (q (w 0x4400b86cd03d6 0xf24623801b1b12 0x13444fb8a0319c6 0x93c43080dd0066) (w 0x108c00485b30ab2 0x13960e180030c02 0x7a643081e910bd 0x14b4287c6fb12a9)) (q (w 0x25a436683e9121a 0x2514216800915d2 0x1732296c6010ee2 0x15fc25b81531a0e) (w 0x7a42968c470f4e 0x218406e803309a2 0xc2c884dd08f2 0x51e0a389a489a3))) (q (q (w 0xf4268452d85f6 0x1394116825504ae 0xf60e180030846 0x30c05b848b0171) (w 0x180423c8c791b52 0x208c41a883701d2 0x2184019803d0387 0x70e43081c2807b)) (q (w 0x9542578e6d1631 0x201c0f444d18cb6 0x11e401981c309a2 0x18043b889650006) (w 0x124c682403d807a 0x35d407788888387 0x17cc21f40ef901a 0x15fc5768ce283d3)))) (q (q (q (w 0x214c0f48a510322 0x193c0e180ef0156 0xc211880d122a 0xce01e80dd0066) (w 0x9340fd8aed1861 0x15645288c4d0afe 0x5dc65340ab8846 0x7a47338cdf0792)) (q (w 0x2172055c29b0156 0x54c0948673192a 0x8b412a87bd1126 0xc2fd8b19193a) (w 0x322c53f8c7c81df 0x207c2fd812910ba 0x224c44b8c7c8793 0x2e1a21fc81f0792))) (q (q (w 0x3bc1218583049e 0x374001883f087e 0x5dc4f240ef807a 0x70c05541778dfa) (w 0xf406e800301de 0x3202019c0090066 0xf2442e82430352 0x196c41f88930252)) (q (w 0xc2fd80330c9e 0x13fc0ba4033807a 0x25144b28709095e 0x180423c87710916) (w 0x10b400480330c4e 0x124c6178d3e8067 0x12343eb8e31112e 0x37ec2118771128a))))) (q (q (q (q (w 0x2441980030cb6 0xa8201ec6010066 0x98c2d789b10ed2 0x34fc6ce885101d2) (w 0x1f540af88971a4a 0x149c48188a5091a 0xc32d8255007a 0xcc00488331bf6)) (q (w 0x41c1b68dec807b 0x18043be86991332 0xed2055cc79070a 0x11c6db8d311c2e) (w 0x11e42458143195e 0xfa405580c3016e 0x108c63c893106be 0x18043b889450006))) (q (q (w 0x24019803d1c4e 0x122c0f1403d81c6 0x13f421684790e12 0x1dc44b28945007a) (w 0x2fda055c6270c02 0xccc6b040dd968e 0x31f40ef815f112e 0x9542d98bf70ac2)) (q (w 0xb141ab40ef8afa 0x1f840af82f3024a 0x156c1ef81eb091a 0x16cc58c857d01de) (w 0xc211825517ee 0xce01e81dd0066 0x95458c85631a59 0x295c2e38cb081df)))) (q (q (q (w 0x146a0bac5f70fe6 0x17bc2ea8a53043a 0x31fc24983ca8387 0x15e43278bf70386) (w 0x1dc44a280030846 0xf405581dd0c02 0x224c0a387bc83bf 0x2c640198c9d045a)) (q (w 0x51e055883f0006 0x51c314850513c1 0x2ac0ef883f007a 0x282c69c414785f6) (w 0x18a42d288930362 0x18043be86990cb6 0x2ac0ef883f007a 0x25aa0a3c1470006))) (q (q (w 0x31e44988047095a 0x13f465580d71a72 0x1dc44a2877d0d32 0x4a442e891f0c02) (w 0xcc449832d0bf6 0x11e441f803d028e 0x51e05581df0916 0xcc07485211125)) (q (w 0x1df4375862910f2 0x2ac45c891f107e 0x196c01941e38c02 0x217409488930067) (w 0x20fc0a381e3078e 0xf400185fb03be 0xcc00141478156 0x1efc42e40338156))))))) (q (q (w 0x6c401988930252 0x17ec41f81e3049a 0x51c055803d0006 0x15e43278a508067) (w 0x108c01e81470066 0x10846c340038006 0x15e417c8a510836 0xc40e740338c9e)) (w 0x61c2d984210702 0x37f412685591ae2 0xce32780331056 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1013420425197838421),(4,66527433515093),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,9408663730893022838934),(25,77077913344496016823361641),(26,13423386765),(29,80273342496881),(32,3468379734762795900935),(36,761166618121920597),(37,500955133023741023770703984375091727613975),(38,6936846558568276579038940627583052),(42,963883583378350217),(43,13825794191),(46,74357719596934550942761128),(51,32040297616812779986280454),(52,8523332621290379026567),(54,8301940153461960220805),(59,210015244501051),(63,6235476935654773530676),(65,68915708509049480019157140),(66,279808000370424893023302664236),(68,262472607989657015175258497041),(69,136349106503713),(78,423374102791888915),(79,164713947643017702001692593162894440579091),(81,130869245464505973024653331),(83,127008962437301),(87,7748474768760792842387),(92,262474421489161483201370275844),(104,12080873621),(106,130857387475110),(108,218257487486980),(110,77077913371531360832331938),(117,14905541226988472623148),(118,1396163717401862163),(119,63477574016712327999128422053068136535),(121,103374594981762691779411975),(125,14362787991),(126,10470203527),(135,1126021967331434643),(137,8043501078399339872396),(139,38387564191836529467064349),(140,1441187619047448597),(143,6936696433976968110220),(144,58035080944075843199729804),(145,72544293798358784050176148),(147,846763051944345621),(154,1720444884764966935),(155,3468379729264097099796),(159,4685981958111746310192),(164,1585329197751713809),(179,51177428023221085793878941840464576518),(180,13134550210374361653293),(181,1031430430090764457),(182,9408924951217087725728),(183,1966243),(184,9003096602489420095689),(186,596756921707370948774153396372),(187,1148522920622260345),(191,9408961005853435420841),(192,1315106069726666756),(199,99517413433477),(201,1062975419295572101),(203,810742502202318980),(204,9372076524908358353095),(205,1026919682631049348),(210,32039153918684608174850087),(211,1324114368627269638),(221,8892199942172083364002),(222,1035925232349929606),(223,1035927981531652230),(225,77078282337941328869294242),(234,18611342099260499994968268333807779889),(235,846844688952788766475017158663),(236,1806001728584532012),(238,15503483006),(240,8707894637619850805385),(242,466888511202135414627397900016310880288816),(243,4949502224333780162829817136619654),(244,77380661380303427321823394),(245,102266259734690),(263,32704221404321027032063902597648055912538197606404),(269,468430991934283783),(271,8523220020303303614548),(272,72846304045466940819783846),(274,1842008532686258180),(279,933445177480570522626735751197),(281,886449697400281293001247162375),(284,15089724909611687182352),(290,77378373722796522057474193),(295,9445818459157327061168),(300,544988885588344880),(301,124830113842996195069796407),(310,1860040528281354290),(319,17614360195764928077432756408097587204),(325,136904298725440),(326,115465033918161135642271766),(327,103366241058964),(332,1107989974220185750),(341,104465886920854),(345,53332153073684),(346,42374132442593672587594867169939472534),(349,8855419053362740609158),(352,1121523316177797284),(355,105563585937469),(359,262463238002875734110222065670),(362,1040437629077069993),(365,1387141674538803220),(370,556765093087188887864281061295427529588765),(371,262462633392378466706752110620),(373,127004733988935),(379,3210116313280856645670),(380,1148550411634614491),(384,13208422760010325221414),(398,9408924972110761762992),(399,1148524020670759074),(405,1441205211435089973),(408,1035950524204638342),(411,13245334264205454123073),(412,134702926586022),(413,16711581748),(414,14020966714974589665325),(416,8855450585157538005193),(419,135802303979653),(420,1153045214564843553),(421,73753182891143742128226472),(424,299613528476544799993112223766),(433,218259904036963),(434,544992733879058461),(435,896305396087570564),(436,105563585945664),(437,124804368744580),(439,277331515939669825596911108140),(440,1387168612170891284),(442,391848905736118325),(443,1459221259950268420),(448,112163609419908),(449,125358017388676),(455,886463599641382996314285588558),(456,1468229558850871302),(459,7933005284632488460420),(462,631421964108148013731205496964),(463,963883583378350214),(464,1657386792662138957),(465,1035945575865442438),(466,2251609936497483573855380341899308),(467,1860039978256965687),(474,15053020595190753755202),(476,923326993851793540),(478,208915732987964),(479,1148524020133961863),(481,1441214007528112173),(482,1769950940997263366),(483,1040435979809628329),(487,1603343596663906340),(490,21103948881978190505996374731714445372),(491,76775681912113108056670382),(494,1121523316177870989),(496,13909236874982629384199),(504,68629144009654251201440942259461283910),(505,38387232159456451411697686),(507,1153061706366836926),(508,9445877012551230136485),(509,1085493419445756077),(517,15053052129185513480258),(519,616563963369094323335022846103),(521,277330608654923736974124138512),(523,9445818460256972906672),(524,8523328117690751852689),(532,34156213156237184156049425),(533,604187283170069174335345115336),(535,1540282755714834454),(537,1148538315932745878),(540,119861130453138),(545,108202919607636519708975187),(546,6288156113455150677474847945580594),(551,9076766474196212965554),(552,18777495598732707710884520403124232238),(566,208914457567291),(567,3210116313280722427957),(569,869294245496037512),(573,11843201538727830798343),(587,1720444883154198590),(591,14093884496543895789647),(592,1585320400517718048),(606,108211478896886720403791879),(607,886461786031288140784654999584),(608,544988887064780855),(610,1711434935388610605),(619,69822587350213886613987490),(621,74356059200793093166407842),(623,569517103277397695814928760966),(624,34155954870289456265691158),(625,136904500322404),(628,881501563393400308432514744324),(630,77077839584549018143350918),(632,107598382910851808959635501),(635,129757741613220),(637,130857387319462),(647,1625857745301913666),(649,1121523314164293729),(651,572004987136622614),(654,140204444623077),(657,1022608294668062850242652594198),(662,860254053643714577),(665,3468379745758248083488),(670,112163609419913),(671,8412530535465772695652),(672,544992735355478036),(673,136901412257846),(677,34156176199688194714189870),(678,1035927981732978822),(682,636375536251859229494211821730),(687,131957301805228),(688,130307430383788),(692,108203030288100962167349295),(695,572004987136565298),(698,945896811412547764048678862926),(699,60819442221795472521859221434713882694),(701,8449478085502700003490),(709,1080995317645164718),(710,1144046262788145326),(711,1144045712428351662),(716,500914421643819640010504582637496452988972),(718,8412679166899403399319),(719,69825498456117),(720,131951194325124),(724,75264635322567810335711382),(730,75264155630643656852258966),(731,124830114095222515898785879),(736,1896082519909613618),(737,207266465112117),(742,1153061708313116862),(744,116011228913830),(754,56830784629256405100430172050558476307),(775,14093884496544365289527),(776,4685981958111746310204),(777,4685968444562810036279),(780,74357940935341589365407891),(781,1720444884026662977),(782,77378373619194486019907685),(783,1878101112252096594),(792,1720444884026638383),(796,459410047710519335),(801,210015244443710),(802,1121499673590669476),(815,1751936540138848260),(816,1720444882952773703),(817,1769950938648330244),(818,1787965337157812228),(819,1121526065091354820),(820,129660319644891343849947155),(821,1823994134176776196),(822,636376444274583181753176203433),(823,75566866777478066511241399),(824,15384967400829044949012),(825,544971293066657824),(826,1585320400987488321),(827,3547445),(828,2213848007115335188500),(829,2435051291319650533380),(830,3252489),(831,32039670517597262464794668),(832,9445818445962918887597),(834,3800421137435417001991),(835,3547409),(836,1751958533056086060),(837,4464571480832150511636),(841,3449113),(842,900825487113904210),(843,3514649),(844,3547417),(845,15053020599039849775170),(846,3547423),(848,3252517),(850,3350821),(852,3252519),(854,14646976032994075500562),(855,14352044320389790793794),(856,1783483730447679532),(857,14499618272979467206722),(858,1819512527466643500),(859,1842030525603495980),(860,14794766178158820032578),(864,1720444884026351671),(865,14942340130748496445506),(866,1878068121400131634),(868,109961632456725),(869,3121461),(872,2150183032292206961375767593132052),(873,1261037034869424133),(875,3137847),(877,3547447),(878,1261083214357905428),(879,8449455562004655816817),(883,136354475212885),(885,3547457),(886,3252551),(887,8458012418422712550114701357514758),(889,208923115626623),(890,3689691126249694732292),(893,3252585),(894,140200686117036),(896,28412966863738020437475350),(898,14610298737421724516418),(899,1040449723704950919),(901,1121520012072370308),(902,80273342496852),(903,391859901187940405),(906,1121499673590669445),(907,136904298643510),(908,140754200338615),(909,1080990369707925609),(910,13423050837),(911,2398346971950310670344),(913,3449175),(915,9445818464106672947404),(921,846776247090651269),(922,102769025226775806978719749),(923,3514721),(924,1143994578694602878),(926,1040455773166428295),(927,3416421),(928,1153054011731583152),(929,544997684097597508),(931,4685981958111746293798),(932,572010484828979255),(933,13245334269153927553118),(934,3481959),(936,14905446628856175190060),(938,963850593599782998),(939,32038969482774016138862596),(940,33853944789819434383802372),(944,572008835561562167),(945,123155772080213),(946,3481969),(947,1085494519158989007),(949,1008886589873487968),(950,1121528813735911607),(951,1040435979809554582),(954,25569468520),(955,4169455102501000355844),(959,4464580475937112850464),(960,4686017987456105054240),(962,4501491978483175751712),(963,175930383802428),(965,28412966764657727915606036),(968,69827109330999),(969,1117012568181407864),(972,314473646385412919117069566022),(975,869295345141883030),(976,30830043577577798159638532),(977,756683909819277361),(978,140198672515126),(981,1040457421293019302),(988,38387564191824435174891568),(994,2029367048982287794184),(997,153937466794013),(1005,1441256888481579040),(1009,1711429987586244659),(1011,15033761877),(1012,93702598165046504173256710),(1013,9408924951217222000800),(1014,73753330465096333415481476),(1015,38387564200851427920691238),(1016,210015244501039),(1017,1040455772025577641),(1018,905320293467455633),(1019,4990064567660894311008860789604485),(1021,544971292596912164),(1023,1108012516289085603),(1025,69823804974946435258982534),(1027,69827109249089),(1028,9371914363979785339006),(1029,1261054628464869384),(1031,9003042556543166087317),(1032,77378373722800370482413725),(1033,12618969110134265028615),(1034,1099008066819874980),(1035,25692699239116721896062996),(1036,1441221704109490208),(1037,74357940782199410422628500),(1038,9187519006128783925417),(1043,123158187909184),(1044,38387564200831634429632560),(1052,1080963426908545158),(1059,1842008535035191302),(1067,9076667379610442629270),(1072,1491011),(1073,9372026958920956649616),(1085,8523413686082799534249),(1086,9408924972109419520162),(1094,9076883578784056729766),(1099,77379554359464781218594973),(1101,4464580473187864035348),(1103,4464580473187998277652),(1105,1031423831812767891),(1107,9408663734191759048854),(1108,4464580475937247166496),(1109,6752310062980900307046),(1110,140204444647649),(1111,572023677492101152),(1112,13208949690512576405571),(1113,544995482657988640),(1115,1116972980930379896),(1117,9445881516151260635312),(1124,9187564016281567674422),(1133,11363649248705133256724),(1141,77078097640790622163222690),(1148,227056332455986),(1159,1720444882952626235),(1164,4464580486932766097461),(1168,9408852893623184072861),(1172,3813571725788089097428966604677465285943738412),(1174,210015244501054),(1176,1540282755446382614),(1177,6383316631413488566420),(1178,63477573991950504935607605853692813374),(1179,34156213174254881670037540),(1180,3468379737510031573000),(1181,53332152991752),(1182,1121500773102297238),(1183,188022998622278),(1184,1387155418501308469),(1185,1387155418501275701),(1186,3383639),(1187,3383607),(1188,2287643984012358369288),(1189,2287643992258695577620),(1190,3136225745947647541270),(1191,210015244525623),(1192,3416445),(1193,1261055728110796820),(1194,1783483732259881026),(1195,3210102802479960997908),(1196,572004986935025684),(1197,1720545490481430583),(1198,8523538487),(1199,1540282755446104086),(1200,1396149973036736534),(1201,1396163717401862197),(1202,3383679),(1203,3137917),(1204,1540278906820018231),(1205,32040297760945562395926534),(1206,69824827531319),(1208,1387141674136125469),(1209,13208364209916567396422),(1210,25703686248),(1211,1720444884026662999),(1212,1441205211435089968),(1213,29319919505397767626555414),(1214,2271904730338006202848682145497134),(1215,1711434936193818669),(1216,1540282755446136851),(1217,7121298999746992775313),(1218,2548021),(1219,3416405),(1220,9076838540038265970854),(1221,1445688469291941924),(1222,210015244632158),(1223,140204444229813),(1224,9445818439365111021737),(1226,2531449),(1229,210015244632126),(1230,3456759802610970293228846919682433648594952196),(1231,572023679438299191),(1232,1720444882952658999),(1233,3137857),(1234,544971293200875552),(1235,8486529217774857560160),(1236,544971292596895776),(1237,12618144956902162350135),(1238,77379554359460933263442077),(1239,19647332212727234408218646),(1240,770030744659466993303550083092),(1241,869296994543542434),(1242,544965795038658580),(1243,9445818439364976648352),(1244,1387138925356941332),(1245,1441256895997812768),(1246,14130714927699797540944),(1247,262470492037476332793191841836),(1248,968374537145360519),(1249,134703597158452),(1250,1098981675319402643),(1251,9408852893622244491421),(1252,3088693),(1253,1148522370865455127),(1254,1878047778421571637),(1255,9150404785519161172053),(1256,631424684191034964569100369974),(1257,1098981675453816980),(1258,77077322936091818874650709),(1259,3416373),(1260,869298644079460514),(1261,140204443983974),(1262,9445854487954010316969),(1263,69822882498114117493244036),(1264,1071983718196240553),(1265,140204444623079),(1266,1148522920622260386),(1267,1085473624411111560),(1268,869296994006646920),(1269,3449209),(1271,1396163717603188789),(1273,3383655),(1274,6678428501746964791380),(1276,139654688678014),(1277,1531270607113969684),(1278,1040432131183132807),(1279,1040442026653720711),(1280,8892402623948336406704),(1281,9445881516149314232496),(1282,435607954930828453739312737378324975894534),(1283,9445818464102981640328),(1284,1085473624411127944),(1286,4021768548371941965830),(1287,210015244443713),(1288,169328750534692),(1289,4686022493256701952060),(1290,3121463),(1291,1855518784765788192),(1292,1157562001888280640),(1293,1783483730917580844),(1294,572024228724490305),(1295,1724930340168548422),(1297,153937466892308),(1298,1148554809681133743),(1299,9003092097790079762628),(1300,1080994216388403336),(1301,1387141674270367780),(1303,940942028424285317519381069860),(1304,208919893852268),(1305,9187518980838741319813),(1306,1540300898059345987),(1307,108210298305266000844955695),(1308,4686022490505305563183),(1309,3514711),(1310,73751559406503730701631636),(1311,126034501659974902866935813),(1312,12953395363),(1313,140754200477877),(1314,140754200461543),(1315,77380144655275139454468253),(1316,1638556),(1317,1080989267109191734),(1318,8215262291120861381497029038063620),(1319,9408924972108614131874),(1320,1153054011731607725),(1321,1148555905367113890),(1322,4501491978482571673632),(1324,3468379737511575330854),(1325,1144024262354051137),(1326,1711434936193916973),(1327,12987016787982039646225),(1328,140754200477925),(1329,9445818464106672685228),(1330,131956697792621),(1331,74357940935341591244529842),(1332,1085498366040080493),(1333,8855464076159304409142),(1335,1098981675453816996),(1337,5192893603971444565228516766138525),(1338,93098061459272188503171076),(1339,1026930671908069381),(1340,1376412),(1341,15385071003414905258044),(1342,38387564223371075929227312),(1343,851279847053607069),(1344,32643395485580735895830550),(1345,292764214899245064),(1346,153935319138324),(1347,2213857015963857371156),(1348,102770058244436240212721684),(1349,1098977826827509908),(1350,1387155418031472676),(1351,572003885611655200),(1352,1720444884228038718),(1353,1121527164602982526),(1354,73752924623201618802016388),(1355,1720444882952634419),(1356,900819989555765333),(1357,170432825581606),(1358,792728653515522181),(1359,12617964798072049639446),(1360,3210116313280386695188),(1361,26297162157928486757777430),(1362,9003042556543501901988),(1363,1720444884026400827),(1364,69822218352273219801628804),(1365,1107986125795016767),(1366,13208413748962578186278),(1367,170427993702438),(1368,9002880402216092803241),(1369,136902687916128),(1370,2398346971950310670356),(1371,170428664832038),(1372,819740900598652982),(1373,1396146124611698710),(1374,15089936610131060293671),(1375,103374594950228148538884118),(1376,1540278906014556182),(1377,10469777492),(1378,3210012724991399206932),(1379,933484170281939972124926591031),(1380,77378373754332164943773841),(1381,77380661164111952100982929),(1382,14093884496544566927454),(1383,1711434936194211900),(1384,1121530463808970977),(1385,139650863194285),(1386,1121523316177813670),(1387,14362534021),(1388,77380403053828803430449297),(1389,42540468498610616544782824195403022480),(1390,9150553435095270719608),(1391,9408965501208202059959),(1392,869298643609600157),(1393,10330721647072387530757),(1394,1144046262788087982),(1395,314470321470415540720478142508),(1396,544987237797503031),(1397,193522570109008),(1398,1085493418036633764),(1399,1148554810352263394),(1400,77378373722804218773110941),(1401,124826276807624029391740932),(1402,1153027619224346784),(1403,1387176310899925045),(1404,124830667713750492433276983),(1405,1040435979809603759),(1406,9445881507354026451127),(1407,135252682399907),(1408,633902378211994207992644591822),(1409,1148524020133937318),(1410,572023680109625406),(1411,103366240837765),(1412,1080990362929848404),(1413,126458199326803),(1414,103366241058837),(1415,1697924136976261173),(1416,544992735355183124),(1417,9408956494009484279928),(1418,124807187701924),(1419,124806717800596),(1420,9445818464106471563440),(1421,9445818447611515347106),(1422,2576145827664243226675270241337388),(1423,75264524470949539673817248),(1424,77380513828852892863684768),(1425,9445881518350417797303),(1426,125352446664771),(1427,9445818439364506919072),(1428,33854018585804027250196524),(1429,8412539555311223431337),(1430,1108016912255041711),(1431,1107986125795221654),(1432,314470925933311831188466696224),(1433,13208364209916567396390),(1434,391842307055550483),(1435,572023680109404210),(1436,1697919189308473421),(1437,4464404830053214715926),(1438,9445881521099398504543),(1439,13208413752811003355174),(1440,572004986935320598),(1441,8855301943827497287845),(1442,1148524020133961878),(1443,9408924972108614082722),(1445,1121500773102297223),(1446,1121527164602957921),(1447,9445881518900173586611),(1448,1121527164602982598),(1449,572023677492002848),(1450,633902378211998707192077582498),(1451,1035913683047817277),(1452,109961632292925),(1453,945897415875457571913424764975),(1454,140754199961781),(1455,1396163717603188774),(1456,1026930674324349033),(1457,1080989263015518292),(1458,109963377123391),(1459,1121523316176773159),(1460,5192928280801167231442936556495010),(1461,111225344864161882049978405),(1463,1747442840008957956),(1464,15384967400829514850324),(1465,1787965339640979460),(1466,32040297783470157602545670),(1468,170428463505427),(1469,153937332404243),(1470,1396161518378606614),(1471,207993875794555023565875363844),(1472,1823994134915096582),(1473,876630),(1474,13208440776058035019846),(1476,15385134050510079828018),(1477,544971292731154468),(1478,170428463505458),(1479,2454434025279855001540276064092182),(1481,1711437684973281340),(1482,1720444884831576111),(1483,1720444882952527919),(1484,102762421355449467036540948),(1486,77077913330981370322133154),(1487,13208337187766832357414),(1488,1396146124343336982),(1489,66521930039313),(1490,544994935452770340),(1491,9445881521099398504638),(1492,886471457437845056170932953120),(1493,544992731664138248),(1494,9445881516150924902576),(1495,13134568226422474448964),(1496,9445881489759759950000),(1497,210015244607582),(1498,1148550411634647206),(1499,544992731664121864),(1500,9445881521098123124919),(1501,1031424932129906845),(1502,115465402853049207104331808),(1503,1441221704109482016),(1504,108312969494662),(1505,175926223003680),(1507,1112515015465148580),(1509,968378385771700374),(1510,125357547167876),(1511,175926222905361),(1512,136349911810133),(1513,554009281599807508),(1514,9224493560170953719986),(1515,2271899778577775274351287710793772),(1517,11806488200064138600480),(1518,1085494518957400239),(1519,981902380337037398),(1520,9408947493957323702462),(1521,2398355985746635178004),(1522,77078097884006443927306402),(1523,1445725307562344510),(1524,1117003217701371920),(1525,1837515932202229766),(1526,2398355982999265476630),(1528,1085473625552068770),(1529,134153036538019),(1530,140204444647665),(1531,9408924972110761820336),(1532,19647332235249081641074710),(1533,74357461319984127709347974),(1534,1148550411433287887),(1535,1144046262788169902),(1536,206716307120229),(1537,1720444884026376243),(1538,633894518238582130567208517792),(1539,1010265461698437987236542169120),(1540,421967749342159459622661963987299036446724),(1541,13208337187768711651407),(1542,126033652911562739270451205),(1543,77380661294713593589498018),(1544,68916446482413364322566276),(1545,1842020080779714564),(1546,815248300919816325),(1547,4685981958111746375745),(1548,1148554809681158351),(1549,1711434935858372661),(1550,1693478812337889364),(1551,42207857236280210553584805673134260356),(1552,208914457518133),(1553,1544804499364626494),(1554,9445818459157528420528),(1556,1080989266169765993),(1557,3468379745756368781332),(1558,9150490364358582894712),(1564,7564052382712339865754),(1565,1099008066954502308),(1566,11812544675),(1567,75262642858011976906588310),(1568,572004987136352276),(1569,1121527164602982497),(1570,314473646385435442613838397520),(1572,66522601144340),(1573,123157516820534),(1574,9445818463006959935664),(1575,314473646274736963223181254703),(1576,1540353673946374166),(1577,135254293012643),(1578,1031423832416821381),(1579,13134590746619634556964),(1580,69827109437502),(1582,1121523315975774305),(1583,11363649242107861958661),(1584,1387141674270367764),(1585,544992733207724052),(1587,1261061226339942420),(1588,1441187618577842208),(1589,69824827531293),(1590,186922681524277),(1591,869299743725289634),(1593,544997684567384131),(1595,991299),(1596,544983389372465174),(1597,1148544913740783817),(1599,9445881521099398504670),(1601,3539065),(1602,9445881514501254799550),(1603,9445881516150522241214),(1604,1585320401457250321),(1605,1031427681043259561),(1606,1085473624411127972),(1607,170437120548914),(1608,36875853429412795251048468),(1609,170428463505461),(1611,9002857884217687482516),(1612,140754200461495),(1613,1071983717189468310),(1614,9445818464104860688529),(1615,1824004582758588422),(1616,9445746397715199697053),(1617,1720444884228038750),(1618,115457101791187840623108118),(1620,15385134050509878386741),(1621,1040432131384615062),(1622,572023680713678910),(1623,66522601144328),(1626,175926223011895),(1628,544983388030165045),(1630,3210003715043231006740),(1631,188022327394323),(1633,2150158270771006118243477641109550),(1634,572004987136565301),(1635,1071983719337238694),(1636,11437553318590417354774),(1637,9482774998797564321942),(1638,131957301805245),(1639,77380403125888047273132192),(1640,169328482099229),(1641,1932166842198655008),(1644,1040432130579267720),(1645,8523265057398552051848),(1646,1040432131183288470),(1648,1031424932129874068),(1649,1035947774888738918),(1650,4464621008333423632416),(1651,8855464099249048592480),(1652,9408879909722651959458),(1653,9003051565391755419781),(1654,119860593524820),(1655,1144046262788145329),(1656,96725429056282854917668884),(1657,1040435979809603750),(1658,1148548762367180998),(1659,1148550411634393254),(1660,2576128490155799620174094440783916),(1661,572023680109387824),(1663,1040457421293019305),(1664,1157565304919687264),(1665,1860038328989499447),(1668,1324087980348203017),(1669,544992731664138260),(1670,1540340480276619286),(1671,9076667379610442653865),(1672,188022797295635),(1673,1387144423049437204),(1674,66522601127944),(1675,262468980880201814504038776836),(1676,963869286773473301),(1677,1396163716931960851),(1678,1540285504695230486),(1679,1080989268317249641),(1680,175930383802416),(1681,117658213949526),(1682,8892344059559182409885),(1683,9408708777335999340706),(1684,42540468498610616544949466179386720444),(1685,14093884491596093415511),(1686,1720563082667606103),(1687,22951977047),(1688,3763487110841554223108),(1689,2576128491667288936085707345477676),(1690,77380661164108104280064160),(1691,153935990145032),(1692,153937466892296),(1693,1585320401457225760),(1694,30830043577577798159613956),(1696,58337644489923968843964578),(1697,83023128240212),(1698,1747451633954234372),(1699,1008892084880941089),(1700,76775645023141753464930473),(1702,1724914395572043808),(1703,876641),(1704,487302628465918862921509093492559708536876),(1705,3468379745757912367124),(1706,1008926177124515936),(1707,262470492037476332790507159556),(1708,96768366002309),(1709,10469416981),(1711,262472305868963647901279993884),(1713,113945944521174806136946767),(1714,423386199433150484),(1715,76775866424604137023193254),(1716,77380661164111952570761376),(1717,119687567288493311217205314),(1719,9003096601389706879145),(1721,188025011888210),(1723,7748194942240954458372908090081324),(1725,76775645023134057957351590),(1726,69827109249079),(1728,1387176309222187044),(1729,1071983720276615337),(1730,633902075796053849198806286529),(1733,1400689311288639550),(1734,1860038328989442086),(1735,1008905279020638229),(1736,112163609419925),(1737,1878099459092267090),(1738,134152566628500),(1739,13134550211474074664996),(1741,103374594950228149008785430),(1743,1697904892972613687),(1744,1121520016099434630),(1745,423386198091161620),(1747,1040435979809603753),(1748,113945169600282327396048916),(1749,13134590744420476813348),(1750,13134824936549104001092),(1751,13134824936549372452965),(1752,1040457421158785193),(1753,77077322904560024413290656),(1756,14093884496544566591535),(1757,11363685274753373192237),(1758,8892344059559316570269),(1759,74356280534697629862477956),(1760,8744783610621226983590),(1763,76775681952659249403863214),(1765,124807321936022),(1767,140204444524769),(1769,72543998668459206308331653),(1770,69824827506753),(1771,69824827531329),(1772,572004987136647190),(1773,1032535083926388641486963384340),(1774,1008892084881104917),(1775,12986944728737727643665),(1776,71939609054679745840807944),(1777,1148544913941913775),(1778,51081285320316933118812245),(1779,1062975419631042697),(1780,126034243319966938024804357),(1781,9003092097790079475845),(1783,1445707163271413815),(1784,29319919505389520752664624),(1785,15089945617330784911409),(1786,896282852139376662),(1787,9371981942711529709673),(1788,76775645023141754001875113),(1791,851282595832701090),(1792,1080990367828877417),(1793,135252212474006),(1794,105016045478050),(1795,571978473257269585834351525910),(1796,9224371949235441213587),(1797,4516322870451773115206901572833039801252888580),(1798,4464580493529634553916),(1799,30830043654138991824912388),(1800,1396207697397194774),(1801,76775866424604137023455430),(1802,1540300897656692758),(1804,743160466218213477),(1806,139650796011693),(1807,3468379732013882802196),(1808,1540353673946251286),(1809,108203030288100962368938063),(1812,8855473069064907989020),(1815,1540287703718486023),(1816,8892344075503913148573),(1817,572024230133637173),(1818,1261054628464951318),(1819,114859317089171247850758164),(1821,1603343596663906372),(1822,32039854985043497655132164),(1824,7379490355938111651974),(1825,1720444884832100399),(1826,1148544913740849359),(1827,945889561694751010234621943890),(1828,153933775552517),(1829,2576128491667288936085707815362606),(1830,1012731970867714610004028997638),(1831,7896071221203576725568),(1832,7121294488449843888156),(1833,633883637795466583818462560413),(1834,16711950420),(1835,16710893652),(1836,77379554359468629844836509),(1837,117657878831238),(1838,12080390196),(1839,7121294492297262678148),(1840,572023680512360510),(1841,269902968640612919904559448092),(1844,572023680512360542),(1845,140754200355045),(1848,1013428123457339524),(1849,1441214007528095761),(1850,15101255843),(1851,123709488005172),(1852,14020912666833674739757),(1853,77077913330981370322059426),(1854,118486167762956760960385030),(1855,9408965510005369061569),(1856,77077544220450713630974114),(1857,4464580457792620601351),(1858,4464580493529634537520),(1859,77077913330993465621053602),(1860,118209782268051),(1861,1148539965468287123),(1862,20106723535092572172644969163262263318),(1863,860284847150874779),(1864,1144046262788145343),(1865,1751958533525987372),(1866,1040455772226904199),(1867,8523427186985741443222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722680 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2fd844108c5 0x2ae3298ca0807b 0x20ac22088031531 0x247008d1f09b2) (w 0x36c40c58a948253 0x391a0a3c4d90bc6 0x259409481b3095e 0x233c3008771128a)) (q (w 0x24216882b1c02 0x182c17284908253 0x77e357872b076a 0x290a0f1c4811181) (w 0x268c3c342e58cae 0x7bc27542f3941e 0xcce2a384ee865b 0x220a1afcc6f0559))) (q (q (w 0xf264488881007a 0x25c21e5c65b136d 0xdf427c443f85c6 0xae415b82a088c7) (w 0x17d426c89888573 0xc1c6a6860e89a3 0x2dd422444e5829e 0x13fe074896909df)) (q (w 0x2d92282c7f913a9 0x15bc46745218536 0x78c290887f0a0a 0x148607482a11056) (w 0x34943e686c912b1 0x231446185251196 0x10b432c8a4513ba 0xf446688ad119e)))) (q (q (q (w 0x140461189688adf 0x2e8422845018a06 0xc1c07481e50916 0x7963b084a50956) (w 0x25a4027848b12d5 0x231456888cb03ca 0xa9425584a50a02 0x15bc43f83070ec2)) (q (w 0x231c03f88ad119e 0x16e4074842d112a 0x270c466884904d2 0x7962908263007a) (w 0x2062280c143115d 0xfa4330452197ce 0xf9c1f2898c8adf 0x9d46b781ea87cb))) (q (q (w 0x94c3fa457d8bb2 0x160e1cf8e128aff 0x2845bc82bd0d89 0x1a7c344865f04d2) (w 0x2ebc01381f709d2 0x28639f84d51b2e 0x62c0b589b3038d 0x16be284828c857b)) (q (w 0x2a72314c6571931 0x21ec110465f80de 0x35ec02a46618362 0x26cc4f483fd10f6) (w 0x176413a84fb0fe6 0x66a02ac1b102fe 0x2c0c6468d5907f2 0x6340e7417f84aa))))) (q (q (q (q (w 0x2da42ac86fc8d3f 0x1b3612a86511176 0x2fec1db800b0fd9 0x972378c4d91c26) (w 0xd540fe8adb1642 0x359212ec32306b2 0x61c0904703818a 0x48c33384f5006a)) (q (w 0xf82090c4d90bbe 0x19445d640438086 0xf860d88cda8247 0x301c24c84950d35) (w 0x8241ef85608933 0x15440b483bc8413 0x1d7a0b4c9510e7e 0x1abc5b743df957a))) (q (q (w 0x1c2624d87608d5f 0x1cae168826917f1 0x67c39b8e4d0931 0x8c44bc89af0dd2) (w 0x11ea0cfc15701d2 0xbdc064447b81d2 0x4240828045008e 0x16000800501d2)) (q (w 0xa94150804f1581 0x143478947128a 0x8c416f81d90d1a 0x11ec1e18343067e) (w 0x366a002c0e90e56 0x1ad20ecc947128a 0x32fc5bf43c3993e 0x27442298cfe8e5f)))) (q (q (q (w 0xef23a2c6270536 0x12bc68e47539166 0xf4425475b81c6 0x15f62e5857c8ebb) (w 0x78403980310325 0x71c66c824b03fe 0x33fc02d8ce9030e 0x294c33741938362)) (q (w 0x145432341e183d6 0x38c226424b88aa 0x344472480b88a2b 0x12740a2893f01c6) (w 0x1a7a337c4770c8f 0x1d74426469f80de 0x271c122825c8ebb 0xc0c34442458ca6))) (q (q (w 0x1a2624d899e84bb 0x48a3b4ce5d109d 0x3841a847a784aa 0x14c0df4351996a) (w 0x61c0e381cf0f53 0x39dc3b447b7849a 0x1da419d885b0eba 0x1d761e08b008677)) (q (w 0x195c1aa81bb06b1 0x9546028a628377 0x7c41d2476985de 0x125c03b8d3b0992) (w 0x1cdc40c861b172e 0x1dc43bd86eb12ca 0xc340a589a50efa 0x125e0b6833a874b)))))) (q (q (q (q (q (w 0x17bc2bc84d900b9 0x1ef64ec833a8c37 0xcea06ec42301b9 0x1bac1a8416b82d6) (w 0x31821a8c6010efa 0x2764570833b1a32 0x1aba3dfc2cb1002 0x13641fd40298052)) (q (w 0x17bc30a864087f7 0x122424087ce8f83 0x1f964ca89428fb3 0x2f5a161c2c303d5) (w 0x37e23fac9bf0462 0x6c46798cdd0326 0x200e18a87a08327 0xd4c406cae102c5))) (q (q (w 0x207e24088dc9033 0x314c58f882191f6 0x20ce2f6845d08b6 0x20cc46587f9163d) (w 0x20d62f582e49067 0x8a44ec483788be 0x9544ee83cb14c6 0x195c59388371056)) (q (w 0x1da44db43cb8376 0x1e6c31988310ac6 0x12bc30589311476 0x18ce47188d301e2) (w 0x1f3c17889b71059 0x18ce31984890902 0x23fc3b4c48111c1 0xbec0b68633106f)))) (q (q (q (w 0x219a0ddc6570376 0x210643586338902 0xf2c22e845b0376 0x2fcc72f8d948377) (w 0x17840dd8019001e 0xf2e24088fa8377 0x210e46588dd08ba 0x6ee19d88330376)) (q (w 0x37fa3aec4b90eb9 0xebc50489e70446 0xd641ad82bf1636 0x20ce32b82551482) (w 0x2342422c60b1425 0x120441648498902 0x213642188331097 0x2134427c4811179))) (q (q (w 0x20ce4198ab2909b 0x230446785051055 0x210c4268833117a 0x210c426883290a3) (w 0x22f466288be9067 0x230442881bb08b2 0x22f20ddc84d1066 0x291c524484d891a)) (q (w 0x20cc3fc81bb10ca 0x6fa0ddc8430cae 0x213c46042238446 0x21343e6815f1067) (w 0x1f9c416484d8376 0x2342428c84d08ba 0x214e09d8869151e 0x214c4ae86330a85))))) (q (q (q (q (w 0x1a6436e89e690a7 0x24c4637872907f2 0x1f4c07184af14e6 0x290409d80c50902) (w 0x32642e5817f0c4e 0x1b763b6865704f6 0x24fc08180c10171 0x1a64391809b00be)) (q (w 0x1e743cb870d13ce 0x31bc321865f07f2 0x29cc23b848505f6 0x234c46b87cf01c6) (w 0x117409d86dd11b2 0x6bc3138a4104aa 0x9ec64c85cb02fe 0x238a0bfc76d0cae))) (q (q (w 0x215646886dd8902 0x5fe22d845d02fe 0x21662d98dc70b59 0xebc2d18a070ac1) (w 0x15fc0b1485b883e 0x163c1db856107f2 0x45442c885b0b62 0x189c32b845d02fe)) (q (w 0x1db413d82551656 0x5fc2e3887a82ff 0x116c12a88531932 0x66c4f3417f8cae) (w 0x6ea1fcc00b00d6 0x5fe426885102fe 0x2ec22bfc45d106d 0x1c403581bf101a)))) (q (q (q (w 0xf6c1d8480d88ba 0x2f942b083f90662 0x89c40689e7040a 0x95442d8dc10b62) (w 0x179c32b845b1482 0x2062198c9e30a3a 0x150a18fc427063e 0xbec4a683f98902)) (q (w 0x121405c480d81c6 0x252452c8b3500c6 0x235c43387af093a 0x38c40688d911a6) (w 0x5c233885505f6 0x8045d88353037e 0x279c0ce8179063e 0x107c1d785811412))) (q (q (w 0xcc42d985ad084e 0x5fc2bf89e31406 0x117412a8a4108b6 0x6ec09d884d10a2) (w 0x298a0bfc27b0cae 0x12bc615431f8ac6 0xcc609d82930162 0x38c19882f10ec5)) (q (w 0x174c2f0845d0902 0x1f62198c6571486 0x21c26443af85e2 0x1a7439b81030272) (w 0x253c3ce879b0d32 0x4ec0ad87af0632 0xebc14980b11586 0x219c46980e90936))))))) (q (q (q (q (q (q (w 0x17845ae845d0662 0x20dc32b8a430ba6 0x21e19d898f08ba 0x57c3e686c91881) (w 0x4e622088bd08be 0x21c09c8bf5119d 0x6ec0bf833b0bc2 0x4e641a88be810f)) (q (w 0x6ee22d845d10a9 0x5fc19d80870272 0x180209cc843010f 0x2b8c5b9417f8b86) (w 0x34f424e80f28663 0x23b401e88dc875f 0x248c40f88fb08ae 0x1d6220fc8cb0272))) (q (q (w 0x85413f43d387a6 0x9fe13189610546 0xb22233c6db16f9 0x170e0f586fd14a6) (w 0xaf66458d410579 0x34c234ec2770b41 0x34ec1f180470c8e 0x127423b893f0992)) (q (w 0x1dec39b8771128a 0x1df434c8e490212 0xb5438d4647828a 0x35ac6ef47599852) (w 0x3d42d0480d876a 0x12d40f4481981ee 0x1dd63ba83bc906b 0x20b2421c2510d01)))) (q (q (q (w 0x2146417884d807a 0x2c03783e109bd 0x108c428837b076e 0x2c1c19d437b88ae) (w 0x23c401e88e089bf 0x196c077884c90a7 0x3be3b88965128a 0x313432f869f0ac1)) (q (w 0xdec428865b04aa 0x20021bdc41f08ae 0x1f3a001c7fd0006 0x234234fc7d1007a) (w 0x1a7c0778859891a 0x20ba077c8530c02 0xc32d80ef112e 0x196c0778897109a))) (q (q (w 0xf4676484d8006 0x2bf4643885b97be 0x213632d884d0646 0x217602980510555) (w 0x213622b884d083d 0x21ce473803d11ad 0x21cc42184d710a1 0x2142452c65b04ee)) (q (w 0xee4028887307c2 0x7a46c243b9914a 0xf861db83db1086 0xec2452cb9d0675) (w 0x108c32d84cb07c2 0x144504885087c3 0x1fac07748af80b2 0x2144077c65b112e))))) (q (q (q (q (w 0x13f41db83a307c2 0x40c05f8c1c8747 0x1e3c3c4869913d6 0x39ec1658853077a) (w 0x151463784cb06a6 0x3134421869f0276 0x95444b8c2501de 0x22bc1d1805f10a2)) (q (w 0x35c211865b0772 0x742c740ef8006 0x277c3cf8b191086 0x21441db865b04aa) (w 0x213422b80ef0006 0x20aa00ec41f06f6 0x1fe420f865b112e 0x7445e871d003a))) (q (q (w 0x3be61089be803b 0xa1a1bdc01d1065 0xb841de83a383ee 0xef61d584548773) (w 0x26fa1f0cc8b1059 0x5a4265c3130636 0x149c1f98773160a 0xb5446b84d5183a)) (q (w 0x38c1f088d5105a 0xfce251889911b2 0x149c07a8aab1609 0x1ccc4e088d70e1a) (w 0x9bc46a882d05aa 0xf8446885f905e2 0x1f3c17884a307e6 0x1214240848908ee)))) (q (q (q (w 0x136c41843e18676 0x269a2c7c80507e7 0x234c004883105aa 0x110423047eb8bc6) (w 0x20c412a8c1488c3 0x3d43b5858f160e 0xd7c02c846111c6 0x1daa02cc80504de)) (q (w 0x197c035828f014a 0xbbc12884730306 0x238c3f5829284a3 0xd7e13780f5014a) (w 0x16602c82511061 0x1dac0288a091061 0x946154834706be 0xaa63e9848d11a5))) (q (q (w 0xcec02c825105e2 0x20c415e89a680b3 0x17dc47188d30012 0xef2128c8050bf2) (w 0x1fac4718b050926 0x2ac423989a70b92 0xbec137885705aa 0x20c440282990af6)) (q (w 0x4e41f0805904a2 0xcec1bd801d083e 0x26445a381bc80b3 0x2c0c1f981bd86a6) (w 0x17cc1918d01077e 0x946137880511fe 0x5b40b184270b61 0xba45f882f10ca2)))))) (q (q (q (q (q (w 0x20fc0b989d9044e 0x5b60b989d90352 0x5b458184890fc1 0x5b6128826f05e2) (w 0x107c00e876904a1 0x2c0c57f81bc82e7 0x17cc1918651077e 0x107c02c816d02e6)) (q (w 0xcec137837b003a 0x5b6123835280b3 0x5ce73586591081 0xeb40e785a71451) (w 0xb0427a83db101e 0x6f673584d90bbe 0x94673586551081 0xdb4433842d102d))) (q (q (w 0x368214cc2d90162 0x373c70980d30026 0x17a4433848110d6 0xa6451383b709b2) (w 0x21a426c85df04a2 0xdc0bc817310be 0xde0de818b0676 0x34e32b864d0b19)) (q (w 0xe0427a81950695 0xe7c1db8a270abe 0x146c28c81db036e 0x1f1a02ec4d900ba) (w 0x51c0908173891a 0x19642678deb006e 0x116422e84d90bbe 0x39ac411886b10ce)))) (q (q (q (w 0xdc32a8a60806f 0x51a01bc5e910d6 0x48626c8db10cda 0x250201bc633006d) (w 0x15f43304147859a 0x2f7438c85a5187a 0x167c470419589b2 0xcec24084d915de)) (q (w 0x186400d41b7814e 0x94620785a8837b 0x2f5214cc4c308bd 0x30fa15ec615086e) (w 0x27940f08197015a 0xde433382c10aba 0x30646f182bd0036 0x9dc05384d90bbe))) (q (q (w 0xaf62af834a815b 0x130c0db865d1931 0x168405685df066a 0x5bc26c82991d2a) (w 0x144c22a40ad836e 0xedc2c682b50c6e 0x10d474b85dd0fda 0x1cf440c85a104ee)) (q (w 0x177c2f480ad08b6 0x2b60db84d9169a 0x7844f285db089d 0x13642ef85e91bc6) (w 0x295430588e08533 0x207c3d181570902 0x1634677822b0126 0xf740b78b4d0532))))) (q (q (q (q (w 0x130c2ef83b70856 0x15742a281b709b2 0xb040c6802f0cce 0x29c19d80ad06fe) (w 0xd142dc898a8457 0x1e8c0ab82d914aa 0xb040c681790a8a 0xdfc33380a70676)) (q (w 0xb040c6883b015a 0xa6605681b706fe 0x2d0c14c80570125 0x8ac1cf851f036a) (w 0x10ac160818d005e 0x17a41db83dd06fe 0xcd426184d90bbe 0x15e056800b036e))) (q (q (w 0x2f040188cd91095 0x177c26c8057144e 0x2b4005800d036e 0x15c675884a80af) (w 0x35ea02bc5df015a 0x6c467f82510e8a 0xda049c4d90bbe 0x654412405780ae)) (q (w 0x1db402b84d9169a 0x120444040ad806e 0x64a02bc057036b 0x160a02ac16f00aa) (w 0x8140cb83b70016 0x17a433382c1144e 0x212a0cbc4d90bbe 0xdc056805700aa)))) (q (q (q (w 0x39ac32c883080ab 0x15422c883080af 0x6de2dc8c1a815b 0x1f24115c2d905e5) (w 0x133c4168113091a 0x364401a800d1cd6 0x65c1db83c10702 0x29c19d845d1b42)) (q (w 0x146c0dc8a930a32 0x15c41884d90bd2 0x6e61fe8da080af 0x39ac267811314f1) (w 0xf043f68d91001a 0x177c2f48e13076e 0x29c0cb803509b2 0xf6c15e403588ba))) (q (q (w 0xd457281db0696 0x13642ef845d032e 0xd602b8831014e 0x20c202bc4b30f81) (w 0x2b42ef8035115a 0x2b4417803700aa 0x2b63058e32806b 0x22044418c6b0f91)) (q (w 0x20c42ef8ad0832f 0x79a01ac055006a 0x5bc04981931d2a 0xdc01a8d83032a) (w 0x336201ac5df09b2 0xff41d58cef1d02 0x17a43f9851b10f6 0x369a01bc1b102de)))))))) (q (q (q (q (q (q (q (w 0x106202ac5d915a6 0x15412f8ad70706 0xedc0d8816f0aaa 0x2cb46d386350b1a) (w 0x135c32e40558bb2 0x1f64154409382de 0x8041a7811f0327 0xdac0498ad30406)) (q (w 0x1546ac81c713fe 0x11742f481b10c6a 0x369c22d85a91932 0x24a02ac0370bb2) (w 0x33640e681fb19d2 0x176402a89e10756 0x5bc64c845d006e 0x171c01b40558362))) (q (q (w 0x114c207403780aa 0x171c2e587f319ba 0x1fcc229825080ab 0x18d415680938bb2) (w 0x32640d885e91996 0xab404982aa832b 0x1972049c1b10bd2 0x116440c8d590aaa)) (q (w 0x32640d8816f0bd2 0x2b943f985d919ba 0x1540ca80930452 0x22fa0f3c035006e) (w 0x155410f887f14b6 0x79c2f481b102de 0xdc02a8c99032a 0x47c38e41fb806a)))) (q (q (q (w 0x336402880911552 0x2b5c4318ad30336 0x38142f481b10aaa 0x3264267809302de) (w 0x176466e803700aa 0x7ec048c037117a 0x5bc2f485550cba 0x2b943f98c990362)) (q (w 0x1540ca80930452 0x47e0f38035006e 0x2b4c101834f0129 0x66c15f8c96812b) (w 0x2aa4052809503d6 0x71c0e6805100e6 0x6c40b7811f1ab2 0x3a442018bff1932))) (q (q (w 0x2b943f985d919ba 0x1540ca80930452 0x197208fc035006e 0x32640b785550122) (w 0x17a40d8803700aa 0x381407c80a513a6 0xdc02a809302de 0x233a048c05b08a6)) (q (w 0x21fc45e88bf1bb2 0x71c720809509ae 0x32640d8816f0122 0xffc1fa80d70126) (w 0xdc02a8453073e 0xdc22f409180b6 0x13ec2298091115a 0x47c4f0851b1936))))) (q (q (q (q (w 0x17a40d8803700aa 0x19345224037806a 0x1c5c01b884080ab 0xb7435b4037806e) (w 0x24e22e882a8123 0x24a04ac1b70505 0x57c122411f806e 0x6de53f8292832b)) (q (w 0x212a0f3c2250931 0x254451741fb806e 0x20c2100c5470e7e 0xde01b811f03f6) (w 0x238a08fc45b1181 0x23fc16c811f05e6 0x19820fdc03713c6 0x18a412a85c70b96))) (q (q (w 0xdc41881fb110a 0x169433041fb90d6 0x36fa101c1b10a36 0x38144f089d3014a) (w 0x32ac1e3826f0b4a 0x1e5c391844c843f 0x5d450784af070a 0x29407a8a3d11c6)) (q (w 0x87c0e6805106d6 0x28cc65580d70406 0x9bc40281b1078e 0x278c47f85e90bc2) (w 0x20c45ae8657110a 0xdc43581fb0676 0x6c422e8220814b 0x171c2e58aef107e)))) (q (q (q (w 0x232401b8655148a 0x3ea0bac03709fa 0x1f0a07dc0a508b2 0x37644128dbd18d6) (w 0x20bc06b845d117a 0x11642e3840f0ffe 0x5d407d8ad108ba 0x3ee2f480a5006e)) (q (w 0x380c22c85b51055 0x2942f480fb08ba 0x219422e80a481f7 0x3ee24080a581f6) (w 0x167466c417590ce 0x33741ca83ab049a 0x172c28f86610442 0x17a40d88c990b8e))) (q (q (w 0xdc0ba8b5d006a 0x7ee2c88086806b 0xd601a884b0149 0xd432b81b50149) (w 0xfac5944203806e 0x3ee07d88bc843f 0x294110c59f0405 0x94624480a48453)) (q (w 0x97e3e780cd13e9 0x29440d89fd0902 0x17a4128826f0cae 0xa660ba8037006a) (w 0x2d2c57d825f036d 0x6de3e787fd04de 0x402380c90205 0xf8c35c896b0d1a)))))) (q (q (q (q (q (w 0x1a3c3918d11089a 0x24b42db8e070f2e 0x11dc0db82fb054e 0x226424d8157090a) (w 0x35c24088d111b2 0x9ec22d82510532 0x80c0ba80a509fa 0x8a419d400181f6)) (q (w 0x88419d40018002 0x238405280010bc2 0x120401b80350c92 0x75c27f4001814a) (w 0x11e44a389450d2e 0x250c36386cf0916 0xb6421680e9018a 0xde1038560806b))) (q (q (w 0x10ba052c57f119d 0x11c27f40c9892a 0x319c1d3868e81f7 0x67a0bac00101d2) (w 0x218424c86b70606 0x207a0cfc1570536 0x179411241b793c6 0x251439b8499090a)) (q (w 0x1ba423d8021128e 0x8d41a2871f0dc2 0x13f40e982dd036e 0x4074829b10c2) (w 0xbf439541b782ae 0x224076867a83a7 0x204c724829b10c2 0x1cec36d86990212)))) (q (q (q (w 0x74c0cf8731128a 0x1d42044c0e902ae 0x204c04483031c16 0x1a644a281091c92) (w 0x67c39d87310db6 0x55c0e9829b10c2 0x427e8d4f01d2 0x278c0ba881f036e)) (q (w 0x297a044c0a5036a 0x35a40ad87af093a 0x120424487cf15c2 0x5447288d6882b7) (w 0x8543d041518276 0xa8c0848e49197e 0x251457c8963088a 0x1cec39886db0d32))) (q (q (w 0x120420f815102b6 0xcec4f18a2504c6 0x154326898f0b8e 0x21842f480e90112) (w 0x13f405289db0536 0x37ac09040558002 0x3ba044c60709b2 0x343456a40ef92fe)) (q (w 0x5464b680a48243 0x2b220adc5851909 0x31720bacacb1a4e 0x2a94160419f89a6) (w 0x75e0bc8a2a836f 0x1f4444182df09c9 0x5c15d42038c16 0x1fdc3f642218036))))) (q (q (q (q (w 0x34da114c4d900ba 0x2d9c4b4425181c2 0x1e5c36d8723054a 0x3a4183860f0f3a) (w 0x119c3ce42998002 0x3a4183860f0532 0x178456842998002 0x6da154c45f0676)) (q (w 0xa640cb41b789b2 0x2f5414481130406 0x6dc00981990872 0x6e42b183bb07ba) (w 0x182c378805d0452 0x22b426780a50112 0x17a422f82a91cd6 0xcec2f080010536))) (q (q (w 0x44e305829880bb 0xcec2f480891485 0x65e22e88310113 0x146c1c2819d05ed) (w 0xc1c089856316a2 0x238c0cb8aef014a 0x17422e88d3110a 0x17626c80010bd2)) (q (w 0x116422d881d1061 0x47a02ec33b00ba 0x143c298411388b2 0x1d8432e84ab0b22) (w 0x65e14d88610c4e 0xa94027846912d5 0x1e3c3c186db03b2 0x39341a1419981d2)))) (q (q (q (w 0xed41188143000a 0x11e4262846d0cfe 0x3a414d88610332 0x13f4256848b0a8e) (w 0x368a002c8fb11ee 0xb2c13082930162 0x1e0c36d8acf0542 0x144988d030e52)) (q (w 0x1647d80e90676 0x25a427f804704a1 0x1b6424586971476 0x142dc860d0542) (w 0x10b407488f709fa 0x65c05289e3060a 0x23cc418807f1486 0x17ec47b888511c6))) (q (q (w 0x178400085e909fa 0x16089805d0676 0x1ca436d81e51055 0x26fa03fc0e91262) (w 0x12942368db9098a 0x1e7430583070956 0x1b6c05289510916 0x20ac0f288ad0daa)) (q (w 0xa6c43088cb14ca 0x1fc463833b0bc2 0x1784568800108ba 0x117445f828b0676) (w 0x44c02e800509c6 0x263c0a840059cae 0xcec002800111a6 0x1fe08f88e280bb))))))) (q (q (q (q (q (q (w 0x1784522405d80ba 0xcec002805d0cb2 0x1764ae80a4800b 0x116c089c70911a1) (w 0x44f180a5117a 0x4e444088dd000a 0x12052c0050902 0x34a0a8c82d0902)) (q (w 0xe6406a823f183e 0xec0d989ff00d6 0xbc44e2873308be 0x164400284c30bc2) (w 0x17a419d8a43014a 0x224313865d0fb2 0x11040a88a4300aa 0x1644261833b0bd2))) (q (q (w 0x1201dc005014a 0x116c4244089909e 0x1601d80050112 0xee05b80c31a2d) (w 0x22645e845b11a1 0x19a052c2790379 0x25840838215008a 0xb4c39486db0d32)) (q (w 0x11bc2258aa305c2 0x234c07480c5085a 0x34e13188e311ee 0x546472833311d9) (w 0x10b429d85391921 0xd613180c5006a 0x1416c83750001 0x251c2228af8832f)))) (q (q (q (w 0x98c23789430d8e 0x1b143108ac48333 0xa8437c86d5078a 0x147c31c839109a6) (w 0x112c224838507d2 0xa6c43085e909fa 0x3a40ce800504c6 0xb4c03341b78002)) (q (w 0xf141428c6102f6 0x258c3f482150d4e 0x6dc39486db0cee 0x98c14d886109fa) (w 0x19e00080e9000a 0x182c4bb819f0d89 0x28ec416879b00aa 0x34c4b484810e42))) (q (q (w 0x116c22e826309fa 0x1c82069c001000a 0x13c0db80670c3e 0x9ec000829b01a6) (w 0x122c07d4067800a 0x314234861f020e 0x3ee074827b0536 0x234c416849b00a9)) (q (w 0x1b6434b8a3b01f6 0x19c15187010daa 0x13f40dd80e901a6 0x1174000800504c6) (w 0x34e4ae805480cf 0x6ec21688d3105a 0x19e22e800100ce 0x1c8c151819d0241))))) (q (q (q (q (w 0x25dc3ce87970db6 0x310c02a85630936 0x98c46988d5105a 0x3a4033845d000a) (w 0x14bc02440558002 0xb8416986b10df6 0x136415182150332 0x20c447989b10da2)) (q (w 0x154062848111ee 0x17a427e85fb01d2 0x4131829b10c2 0x2154033800508ba) (w 0x41a002c45b08ba 0x4ec542405581c2 0x3ee002884e80cf 0x48600284591181))) (q (q (w 0x4820ccc19d19ed 0x3ee00288bf01f6 0x55c070830517d9 0x18943658c608243) (w 0x406980fa833f 0x67a069c0051182 0x65c07d41b785c6 0x6de05e81b6832f)) (q (w 0x21fc45e850500b9 0x20ac00080fb032e 0x1441580d3000a 0xb846dd86248003) (w 0xa8c2818048800b 0x1b1c4a388f9006a 0x98c16c894308de 0x376a01ac42d01d2)))) (q (q (q (w 0x314511869113ae 0x22fc461804905b2 0x373c46388bd10fe 0x164409c845908ba) (w 0x192c2f38a430676 0x230c6f288be8093 0x2314463871908b2 0x232c32588bd0002)) (q (w 0x141443f40498092 0x22f422c88bf006a 0x290c19d804910ca 0xd622e864b0bce) (w 0x12665189671725 0x275c53d843d0505 0x164409c869480bb 0x22f422c88bf085a))) (q (q (w 0x38da069c035119e 0x375c45e40fb86da 0x26c40f24197919e 0x219419d80e9018a) (w 0x2254461871913ba 0x65c43f8659118e 0xd422c88bf117a 0x12340af87cc8373)) (q (w 0x21fc32c81b90c3a 0x22f406988cb032e 0x44628459117e 0x117401ac035119e) (w 0x25443f1805c81a7 0x268c548405d8a8e 0x25820cbc30d0f0e 0xbf412e41b981ae)))))) (q (q (q (q (q (w 0x6f6178833a8377 0x2a1a0bac1750675 0x79609e80bd05c6 0x24e41680930fcd) (w 0x6460c882ef0521 0x80e33586a314e9 0xcea114c64d1595 0x97616582f10fca)) (q (w 0x344430080e30c8d 0x9e63008771128a 0x20aa122c5f30489 0x20c401e882f08ae) (w 0x20b4049883d1096 0x6840d183c28127 0xa66586833a8513 0xaa6649898519a1))) (q (q (w 0x16f42dd8b991519 0x1dcc4c3877d0cee 0x2dac27542b5818a 0x128c1d242bb8a92) (w 0x3ae3a980ea857b 0xd4213cc49d04f1 0x154419642c1860a 0x994108892885d3)) (q (w 0x11dc19583450b7e 0x2514374828319e2 0x1a44347869713ae 0xcea178c15705b2) (w 0x121417842f3927a 0x9ce139833a85e3 0x3602196c7150675 0x22cc1a28c1b03de)))) (q (q (q (w 0xbd419d41ef85ae 0x60e0c1833a85eb 0xcea148c2910675 0x63c19d4295852a) (w 0xa4e149833a831f 0xcea177c2ef0675 0xa3c19d4297852e 0xcce399833a851f)) (q (w 0xcea066c0cd0675 0x178419d40cb8196 0xd2e2f1833a868f 0xcea0c4c1890675) (w 0x9c419d426f84de 0xbb6176833a84e3 0x66a0c5c18b0675 0x11cc19d419b84f6))) (q (q (w 0xd46537833a869f 0xcea1afc6450675 0x2d7419d437594fe 0xdfe5a2833a86f7) (w 0xcea1c8ca8b0675 0x2c5419d43a5965e 0xede58b833a8757 0xcea1ddc8a30675)) (q (w 0x2d2c19d43bd9796 0x20e041833a8783 0xcea1e1cbbb0675 0x338419d43c798aa) (w 0xf864c7833a87bb 0xcea068c27b01a1 0x9ec6c743e98a7e 0xfce26d833a87d7))))) (q (q (q (q (w 0xcea1faccab0675 0x36cc19d43fd9916 0x100e69a833a87ff 0xcea207cd250675) (w 0x271419d4419978e 0xefe1df833a8857 0x187a217c57b0675 0xb5419d427b84f6)) (q (w 0x10de41c833a85ab 0xcea21cc6df0675 0xb9419d40a7814e 0x11163ac833a85cb) (w 0xcea12fc25f0675 0x64419d43fb87f6 0xdcc4fd8c5e8323 0x940118a888677))) (q (q (w 0x21a40708c48804b 0x446b444f91de 0x273c493445391be 0x1364231445591de) (w 0x57c42c869e88c3 0x13542b2838e88c7 0x11e45ad80ee88cf 0x254430585471ac6)) (q (w 0x1d943b889650ee6 0x123434f446f8ef2 0x11bc4768dbd08e7 0x200447485fd0916) (w 0x125642988d1113a 0x125624a852b0039 0x132e25884a90995 0x11be295848b08dd)))) (q (q (q (w 0x2e8a267c17f10d1 0xd5c12987b101c2 0x133c4298653191e 0x98c3f280c50596) (w 0x1df436d886908c6 0x542267c8d10c02 0x10dc08383bb087a 0x69c01f80450eaa)) (q (w 0x26fc353862503ea 0x2a4425486b30a96 0x974207833311da 0x9a4246848b0d3e) (w 0xa9410b83ef0b7a 0x23a4316892d0542 0x1a6436d8869113a 0x1dcc4a8873f0efa))) (q (q (w 0x2344300877112ca 0x133c1ff88530c16 0x21a418c880108c6 0x118c26783ff10a6) (w 0x20bc43480e11002 0x31c606828682a3 0x69e3be86770ee6 0x20ba12ec1311259)) (q (w 0x123434f81511242 0x4bc12e433391a2 0x1b4c1998853025f 0x19dc4c38965004a) (w 0x1df43b987710d32 0x97630088d1018e 0x196c1ddc811105d 0x544231880111da))))))))) (q (q (q (q (q (q (q (q (w 0xffe468848d0d3e 0x4d2207c0d912a9 0x18043b889650ad6 0x23a4207413587fe) (w 0x4d412e88d1113a 0x202a09ac33310a6 0x1df434c81cd00be 0x1e7c0d480d70c02)) (q (w 0x9764688151047e 0x239c65181331521 0x239409a8d49020a 0x248412e8853092a) (w 0x1dc434c8965105e 0x54406286010efa 0x2344246869f0b22 0x2fc09e8c48826b))) (q (q (w 0x4f61fe882e817f 0xfd44fe84370105 0x2554376846711ce 0x239422285471ac6) (w 0x123434f81bd027a 0x9bc2c8889d11d2 0x27cc429860b08c6 0x4d41bf86010ee2)) (q (w 0x2142041c8d102a2 0x1bb423388e705aa 0x23a43058d6312aa 0x18143b889f3113a) (w 0x54409a85470a56 0x914429425d91a2 0x200405f869f04ba 0x118c0a8859111a2)))) (q (q (q (w 0x4f2122c08301ae 0x239405f869f037a 0x4d404180d7048a 0x1a7a041c15111a2) (w 0x23b432d848d0776 0x234423181510106 0x2e5466140839002 0x358c2cd8469056e)) (q (w 0x39843bc87650eea 0x2ce43b88965131a 0xd0205fc60b0bfe 0x2cb42c54135882a) (w 0x9c41768296827b 0x9161db84f882a3 0x252048c2d10121 0x328a04ac9d712a2))) (q (q (w 0x182c6bb425d92ea 0x107c44742b784d2 0xcce4ae88d085ab 0x17c430a84b90c79) (w 0xede46c82c08683 0x34ec38243bb9132 0x3fe06080ff0cca 0x1f7a1fac45710fd)) (q (w 0x4b415043ff8d3e 0x19445d8412b8256 0x20c471440f84aa 0x19440b644158902) (w 0x118e069882e82db 0x6ec6a2446791de 0xaf615e86008377 0x32341a981830df9))))) (q (q (q (q (w 0x11a612a86510f7a 0x26e46cb80b51419 0x13542938a8d09d6 0x53403a449584c6) (w 0x302c1f6808f011a 0x1bfc11d838f0766 0x199411286bf0d06 0x1ec43aa809b0cd6)) (q (w 0x17c037807100d6 0x5e40bd817d0392 0x68c45f8469092a 0x2cfc4b9819d0342) (w 0x19dc343873f13e6 0x17fc3be87730ee2 0x2274400852709aa 0x158c441825510d2))) (q (q (w 0x23b42bc88e70b02 0x1f440af885480eb 0x323c3df8357087e 0x23b432886db0cee) (w 0x236641886904c6 0x2340b587b703d5 0x15e42c0807511ca 0x23b444182551002)) (q (w 0x26440de8d2280eb 0x113a046c6510dfa 0x60c177828f0162 0x17ec04188e3011a) (w 0x200432884030276 0x1014644408d91da 0x22fc64e85b10f62 0x1cdc64785cd0926)))) (q (q (q (w 0x18043be877b0db6 0x20c471808d04c6 0x220c328825500ea 0x1d6417886911da) (w 0x2364008ae11a45 0x2342c08b4f1a1d 0x17cc471882f081e 0x194403a80830646)) (q (w 0x23ba03ac8ed1106 0x23b44418075010e 0xa0c2dc862480eb 0x26ac2d78af2810f) (w 0x251424d80e91b1a 0x173c5f0408d92ca 0x26e24e88ee811f 0x5ae4a289650519))) (q (q (w 0xaaa0becccd051d 0x20641de41c9885e 0x1cdc72481e68477 0x79e51d8e2f0d2e) (w 0x5ae24d856502d5 0xcfc3b9895101d5 0x3ae300877d0dd6 0x1da146c64f190d)) (q (w 0x3ec4e6438f8946 0x3ee4a882d9018a 0x1df433b80c506e1 0xdb40bc8a8886e3) (w 0xdb606284f309ea 0xef62b1831918b1 0x13c2063c0c70675 0x27244dc41f983f2)))))) (q (q (q (q (q (w 0x14a4631433b8c06 0x103e70e835287db 0x20aa11fc23f0125 0x46714035806a) (w 0x1d2c5c2442f8f26 0x2a9c1858d32889f 0x15945488ca31672 0x254452e877112ca)) (q (w 0x24a185c60b0ee6 0x12ac1f843dd87ba 0x25944a283e50ae2 0x61e0c3809287e3) (w 0x1242234c19d0fdd 0x172248c6b70e5a 0x8c40d2449585b2 0x24a0d2c50d0a16))) (q (q (w 0x6c404943fd87fa 0x133e0ce8aae8363 0x13f426bc48108a5 0x138e55c886689b7) (w 0x147a272c96d11dd 0x21a2276c51b09da 0x13c64358867007a 0x1df43b9867701f5)) (q (w 0x26f431640fb8c02 0xf0472d82f289e7 0x140e062867889ff 0x2f6a282cd830125) (w 0xed40758091172a 0x56424284770d86 0x25943be86eb0c16 0x355a075c6010ee2)))) (q (q (q (w 0x62404941598346 0x73e0e780928313 0x24a0c1c1830125 0x62c04941b38366) (w 0x171c2ec82928317 0x44608885c28a1b 0x91e32d824706b5 0x24a164c2710591)) (q (w 0x6b404941c5838a 0x17142eb8292835b 0x144e3ec88d28a1f 0x234a297c1830df9) (w 0xf445e4531893a 0x115622a88de8a73 0x112229dc9b30125 0xfcc0494449895a))) (q (q (w 0x14fe294800887e7 0x23fa069c0d30125 0x24a2a4c6590c9a 0x282404941cb8396) (w 0x39142ea8e7e8aab 0xf646aa84bb8976 0x20145a388bb0f4e 0x24c2bc86510682)) (q (w 0x17c09d8de087b3 0xbec402834f0806 0xd3e191886b0dfa 0x50409b81270fa5) (w 0x33dc0ce88e30552 0x1b6451d844d070a 0xbec049834f12c2 0xc8c43588e301e2))))) (q (q (q (q (w 0x16b426e80370412 0x48c21387b30af2 0x39fc23883d90926 0x194420b8d550c2a) (w 0x2014460887d168e 0x23cc366861a806f 0x20141928323006e 0x48c1fb8d54806f)) (q (w 0x18544028b470e82 0x15e42f780370c7e 0x67455f40378ca2 0x3a428c851b070a) (w 0xa941c28198824f 0x49c04782fb1b3e 0x1b6c2f7857901d2 0x49e3b889450efa))) (q (q (w 0x4de31f89bb0e81 0x2edc06d80e50cf5 0xfbc59440db9a16 0x16e454b860f01cb) (w 0xaa66c589608333 0x351a1a7c00111cd 0x270404943d982ae 0x55c3d943f784de)) (q (w 0x6be0d780928807 0xede43083b709e1 0x318a20bc4810ed5 0x108c09a4471828a) (w 0x100e0a98402826b 0x1d722aec5251c45 0xd2c0c845618be2 0x5b6192816c8323)))) (q (q (q (w 0xdba2bdc64f1069 0xd2c122436f8a6a 0x15f60a18c68848b 0x25f22bfc573189d) (w 0xd7435745838a6e 0xa61ae80288b0b 0x13b204ac2d90129 0x149c2bb435d8bde)) (q (w 0x92e2f7824a89db 0x1b421f8c38707e1 0x7cc3fa4577818a 0x9606180248b17) (w 0x229a119c4d50465 0x1636137829b0f4a 0x17141c882c30a1d 0x92404942c38bae))) (q (q (w 0x93612680928493 0x24a0c2c1850125 0x954049425384a6 0x95e12b809284ab) (w 0x24a0e0c1c10125 0x90404942438486 0x1c603880928483 0x24a035c06b0125)) (q (w 0x6ac04941a98352 0x6360c680928357 0x24a037c06f0125 0x73404941c7838e) (w 0x348474687868127 0x73618380e10286 0xe464d28e8d067d 0x18043be86eb0399))))))) (q (q (q (q (q (q (w 0xd2c0c584f88a1f 0x16760d8851e8b1f 0x1fec30085b9161d 0x17cc5a782ac8b3f) (w 0x16762fb859c8b4b 0x15e40ee83670a31 0x77639c836b0b42 0xdc427386231231)) (q (w 0x1204738876a86cf 0x14660d48ae086d7 0x20321b5c36b0e19 0x89435e823d090a) (w 0x30405a83c50cca 0x55c16c847702ce 0x7720b3c32b0422 0x1c2c3b541dd8bde))) (q (q (w 0x105a2d0c70d0902 0xdac3aa8417807a 0x168445b45a98e1a 0x6622d4c5a90b43) (w 0xa841528269042e 0x7760ee87388333 0xdac3aa84170b41 0x183c2628198882f)) (q (w 0xa120ccc60b060e 0x16be06081070046 0xbe0178e8906d5 0x1bc0bb81850395) (w 0x33cc0c28c6e86d7 0x448641858396 0x90c0f545b59236 0xdf46e945b7849a)))) (q (q (q (w 0x6c4581437d831a 0x171e12980988b87 0x31bc1cf805b0edd 0x2cc4493439f8b3a) (w 0xab40e285f3045a 0x2aea2e4c1af10ba 0x16ec07489690a0e 0x177601e83328a0f)) (q (w 0xac417d85d91269 0x6c429180d70556 0x148e4b289450bee 0x219425786010ee2) (w 0x9722efc8c512ba 0x9762ef84af0a52 0x71a2efc0270301 0x3dc15545e1831a))) (q (q (w 0x99c14240f7835e 0x4340574285816a 0xe640d980d4815f 0x8ee191823a821b) (w 0x1b6c4b28c031719 0x17fc18c877d0ee2 0x7ac13a81848bc7 0x72c124823f0336)) (q (w 0x6620c2c1b10126 0x1dc436d895112ca 0x72a0ccc77d0ee6 0x7aa0cdc1cf0a9a) (w 0x279413a82ab0352 0x9340e74275914e 0x17960d880928a9b 0xa0216dc2d305b5))))) (q (q (q (q (w 0x1dc433b89f3173e 0x23aa2f4c6030efa 0x27941e046078be6 0x16860c481830b42) (w 0x18661568e05038d 0x2ad4245830908a1 0x12b4253826517c6 0x38c2998503018a)) (q (w 0x5ec275426585b2 0x75c0e2417b8aa2 0x2d402f8c0905c2 0x4ec6318bab061e) (w 0x9540ce821506ae 0x258455d85af05f6 0x1a6436d88f71142 0x98c301877d0cee))) (q (q (w 0x75e01b88f501c2 0x318a228c25506a5 0x1bf409d81830532 0x201412a8353092e) (w 0xc8c22841d783ae 0xea61d484328533 0x3a1c02885591821 0xe5c00b84b90866)) (q (w 0x4e2d180130016 0x432028c32301ed 0x60c0e740f78af2 0x4360d5805303d6) (w 0x16921cbc183038d 0xa3a219c5810352 0x2232228c3530a5e 0x9342d94503835a)))) (q (q (q (w 0x62c27b45a38ab2 0x25cc1ef84ec8b4b 0x29440e143df955a 0x1ca0e1c57917ee) (w 0x5840ba4073805a 0x1ef4124835282c3 0x173430b858703d6 0x15c11041758c82)) (q (w 0x57c729405782b6 0x43608681c682b7 0x6c00b80110b51 0x1d0400bc41b0023) (w 0x15e417c82550246 0x3c00a85a88037 0x6fc0e3441b8032 0x3a1c42182050026))) (q (q (w 0x313420d80dd096a 0x9542d885811406 0x8140e740138846 0x393c44040dd83fe) (w 0x219c0048868840b 0x16ce6f983b489db 0xe42232c5fb08c9 0xa6c430830501c2)) (q (w 0x9b6235826c8723 0x9fa235c2e90ce5 0xbf43a881bb149a 0x2e2c16c81ef067e) (w 0x6a41ba87d28377 0x62c1fe8619091a 0x142a13fc26f100a 0x16f437780850716)))))) (q (q (q (q (q (w 0xa1c24581f70eee 0x51c48c80950506 0x19dc44a81a7018a 0x12543b889f30efa) (w 0x1dcc16c84791196 0x21fc4628e010bfe 0x12560a183908717 0x142e302877d0dd6)) (q (w 0x17361fb843707b9 0x2dec53d8a77041d 0x2994461823505fe 0x50c2e688a9068a) (w 0x1dcc46588c7112a 0x27cc3be86990dd6 0x12343e685fd0ee2 0x186c65a88648c37))) (q (q (w 0x38042fe877d0dd6 0xf445f887f0716 0xa3a30dc8c508ca 0x10dc53288c31c32) (w 0x21941fb83fd16b2 0x2314165803d117e 0x17f43be86eb092a 0xe2c43f88c70c36)) (q (w 0xe2e45e8e0108ca 0x69c04a836707a5 0x181406289190ee6 0x21942bd81ed0066) (w 0x11941c585910fca 0xf445f82d90836 0x1f4105436788ca 0x60c30a80110ab6)))) (q (q (q (w 0x193c1468b550c82 0xbec17a85f1096a 0x63c0658e7080fb 0x1f43e6420b851e) (w 0x9343fc848d1152 0xb2c1058b5880fb 0xfdc0a1818300fa 0x11943fc88650af6)) (q (w 0x219203ec3670716 0x1f401987f90af6 0x125203ec38b08ca 0x18043be86eb118e) (w 0x119401e88bf00fa 0x82e12f828e80fb 0x1f643f807d1179 0xbd612486fd06a9))) (q (q (w 0x4421aac19d038d 0xa3c0e784370492 0x3d40c484df0352 0xfcc1bf823b1606) (w 0x1440b785f104de 0x6f417a835a80a3 0x142088c65302be 0x185c29d40518ac2)) (q (w 0x324a17ac64106ae 0x19c17ac2f505f6 0x65438e40678596 0xb2c0af82f486cf) (w 0xd9c43289431492 0x50463142f58ca6 0x58436488650f5a 0x19dc17a811100a2))))) (q (q (q (q (w 0x38042fe877d0db6 0x12d403e86530be2 0x1f92028c4651cea 0x712033c0c500ce) (w 0x114407e822300e6 0xbbc0c1816106a6 0x95432988a50222 0x1b6c647407380fa)) (q (w 0x98c3e6877d02b6 0x74432848d0bfa 0x3a1c0ed803300e6 0x39d4028859104aa) (w 0x1f42328653096a 0x121431185988067 0xcc45e405188ee 0x20cc29c80828067))) (q (q (w 0x1282019c03300fa 0x2f3c3584073880e 0x2dec06f80d90cf6 0x51c636802500fb) (w 0x1a644c380c519e2 0x31243be87730dd6 0x50c06286011a2a 0x2214300877d0cee)) (q (w 0x3f62208b830902 0x342a111c19d0389 0x1a6414d88610662 0x1bd217ac6010efa) (w 0x2dc424581f709ce 0xb6404a81a7050e 0x3143be86770ee6 0xcc22b80fc83ef)))) (q (q (q (w 0xcc622b803281fb 0x312401180df00c9 0x1df433b8bb7050e 0x11c2f440658bfe) (w 0x83c5d581811a12 0x2d4060866b01b2 0x19f435086a900ca 0x1a6417f8a1b0d6a)) (q (w 0x17fc3b889f30efa 0x7bc73980658422 0x236416c832b1352 0x1df433b86eb1132) (w 0x55c2ff877312a2 0x234c46b88dd0a52 0x2672107c0fd1102 0x3a1444f82fd046a))) (q (q (w 0x339413186db1c1a 0x1df434c815715c6 0xbd21b3c5290bfe 0xb3460486b1016a) (w 0x3394571836705ae 0x1a640ab820f04c6 0x14a42ff877d0db6 0x220444c88d911ba)) (q (w 0x83e07e88d311ae 0x362166c2d91101 0xa1c62486b10046 0x1df433b8bb705b6) (w 0x3a0c33240238bfe 0x286c0328757050f 0x8c05a80c100cb 0xcac4d481ef0422)))))))) (q (q (q (q (q (q (w 0x1df433b86eb05b2 0x22642ff877312a2 0x6ea011c8d902ae 0x2b8c166889b016a) (w 0x27cc0ab802304c6 0x1b6c34c867712a2 0x1df43b987710dd6 0x220444c88d90bfe)) (q (w 0xb6c1b780948047 0x1a840c0859e812b 0x7bc5e18a1b06de 0x1bac3b989510cee) (w 0x25406086010efa 0x96419f8211090a 0x254433b815703de 0x18043be86eb0ee6))) (q (q (w 0x164446988d905b2 0x234c10780230a4e 0x115c07e88d71102 0x7dc30040238066) (w 0x2541e48826812b 0x19207ec0230bf6 0x26a472488a9016a 0x50c0718a2303de)) (q (w 0x1df433b86990dd6 0xb642ff877312a2 0x235c468889911b2 0x220444c88d90582) (w 0x8f2032c02301fa 0x3a4c10884090d76 0x26a45e1833f03aa 0x19d469d847703de)))) (q (q (q (w 0x226446c85310296 0x1df433b86eb11a6 0x1dec39b877312a2 0x220446882d90c02) (w 0x16dc0e086068303 0x12cc42d824f15da 0x168c0bb81e9051a 0x219a0bbc4230c9e)) (q (w 0x23540c081771972 0x194294852711ba 0x3f444088d711a2 0x8e019841b0046) (w 0x31241da86ab0095 0xdcc21e82250cd6 0x1354119874308f2 0x173447985470916))) (q (q (w 0x1a642c880091706 0x1d943b889f30efa 0x1d8c45085fd0ef2 0x21040a1848116f6) (w 0x17f43be86990046 0x19624088f48097 0x7b42c6404b8096 0xec62480d70cfe)) (q (w 0x8cc37584bf0916 0x27cc3be86990286 0x153207ec5fd0ee2 0x17c06b858d0306) (w 0x13a20c0cbb71892 0x6ee64f86a3087a 0x135411981810186 0x1204450827f11e6))))) (q (q (q (q (w 0x8c1e588410286 0x1df434c804b0be2 0x1dc44f987730e7e 0x12e41380650bfa) (w 0x1bac24088f70929 0x12c2fe81c18efa 0x2436e404b904e 0x23a4285404b8096)) (q (w 0x7b6198804a83ab 0xdd20fbc48d07fd 0x62c1fe86190352 0xaec35a420f84de) (w 0x1d9407e866b0ace 0x1a6411984d50ef2 0x1dc44f98143097e 0x151c236877d0dd6))) (q (q (w 0x1cfc71d837312a2 0x23945bd85ff0ee6 0x23a42f98143041e 0x17fc3be8699113a) (w 0x3742af40fd8012 0x163c27a8379075a 0x13b2108c34b0316 0x1a7c07e8225892a)) (q (w 0x1bac4748003091a 0x3f600485ff0efa 0x8cc06184d50375 0x5dc0a1818111ca) (w 0x1df434c889d0006 0x1dc44f987730e7e 0x23a411280090bfe 0x242ff877d0dd6)))) (q (q (q (w 0x81447380fd11da 0xcc004804b03da 0x70430040038046 0x3f624089a68097) (w 0x3f2025c04b1081 0x17c402581bb841e 0x105a0e0c0230006 0x3e00c800f002a)) (q (w 0x8b400ac05f039d 0xb2c05886730216 0x1a640c583fd07ba 0x3f400cc6010efa) (w 0xc0e083d90096 0x115c4138023001e 0x17cc10740fd8066 0x12c2f981ba8383))) (q (q (w 0x12e00780030046 0x23dc4718ddd1b51 0x21843008c4b0902 0x7b60a180188377) (w 0x6ec0f687d9134d 0x3f400180230096 0xb04278404b904e 0x149c47688e502ee)) (q (w 0x21cc474889d0a52 0x12c261803d0792 0x17ec001800f01fa 0xb0443340038066) (w 0x226446c8881001f 0x2ea42c2404b8006 0x2e944f987370056 0x11dc24287710ef6)))))) (q (q (q (q (q (w 0x17fc2a384d50e86 0x12c0a185cd11aa 0x14a446c88810046 0xc46988d711ba) (w 0x115c00188d30fb2 0x2fac1ef404b8066 0x23641c840918122 0x18143be86eb02ae)) (q (w 0xba424289be81fb 0x1dcc39f8e8508ee 0xb7404841778c0a 0x12fc1198ba902ee) (w 0x83c46a8bc309aa 0x27cc39b80fd10ce 0x1dc43bd86eb0d32 0x189c30281570efa))) (q (q (w 0x235c44c88d91102 0x12c2c885f10882 0x1f6400180230ffa 0x2204107800e8097) (w 0x1ff42f8889911b2 0x12c29388d50046 0x234c3ec800311ae 0x3e01984570006)) (q (w 0x2602025c1c110cd 0x39245bf8431013e 0x8cc4a280e912a6 0x1df434c877113e6) (w 0x205414b40918c0a 0xd142cd82cb0a8a 0x67428481c5045a 0x2dfc02f8d1b197e)))) (q (q (q (w 0x254c72481090162 0x1df434c86db0dd6 0xd2c0c587790eca 0x25144f984bd01d2) (w 0x12c29486050ee2 0x237444c87fd0286 0x27c688404b822a 0x15047248b7f0862)) (q (w 0x27cc119894501c6 0x18143be86990ee2 0x23542ae8143013f 0x18143b889f30096) (w 0x22644408023022a 0x2374294800f11a2 0x1612025c00311ae 0xac2ae860d091e))) (q (q (w 0x254410089f3159e 0x30743a187730ee2 0x235426a852911b2 0xa9c70281c481fb) (w 0x7441818b8e8377 0x14a407484bd140a 0x6407e41c1829e 0x27cc0e08867058e)) (q (w 0x1dc43758699128a 0x1f3c0a786050efa 0x8c46e85290096 0x235c44c88d91102) (w 0x66001800f11a2 0x2dfc2db82231a35 0x8436d811502a2 0x1f64058805f0086))))) (q (q (q (w 0x18046248caf0efa 0x22643fe818b0696 0x12e440815701d2 0x2ea401484870121) (w 0x27cc39b80a10192 0x1dec02186db128a 0x13543be87730ee2 0x2cec6248caf0a4e)) (q (w 0x55c02588d5183a 0x3a444c88d91102 0x12c1db88808097 0x1cba025c8d110ce) (w 0x38c04f8e49070e 0x25142938899022a 0x27cc3be86990466 0x23544688c1d0ee2))) (q (q (w 0x22a41748a1a8123 0x2ec16786650efe 0x12fc04887cf0166 0x1a6439f89f30466) (w 0x1dcc3b881810dd6 0x307429384d50efa 0x12c0a181ed11aa 0x226446b800f0032)) (w 0x8c001888111b2 0x7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,140203169153145),(2,14020912671778255814701),(4,66527433515093),(8,14631420108),(9,633902378027459205013391810742),(10,11812503561),(11,1085491219885859020),(13,9445881516150925041857),(14,1013416031312355440),(18,12545173125540526235653),(20,32039855012066195602448405),(23,7932924201697455186054),(25,140203169218681),(26,16711950536),(27,9408924972110694588512),(29,32039670517602760559599622),(30,123703179010133),(32,3468379734762795900935),(33,1697904891965546503),(36,4685981958111746572348),(38,6936846558568276579038940627583052),(40,61146779975914004382575879250378178604),(42,153935319040008),(43,77380661375804778315612350),(44,869295341517537332),(46,126034686127415642110263349),(50,126458870415445),(51,3456996664563666526716956253269321379117195317),(52,8523332621290379026567),(53,13490004103),(54,8301940153461960220805),(55,13490004101),(56,13490069641),(57,1585329197751590944),(58,1148535560240545856),(59,210015244501051),(62,3568500365629846266118971981404963024842858500),(63,136904230830166),(65,1013427576855535702),(66,279808000370424893023302664236),(67,14020912664082144206868),(68,16710811732),(69,136349106503713),(70,15237582615368918556676),(71,1148548762098712766),(73,11812520072),(74,66526158266421),(77,1117010363385913439),(78,423374102791888915),(81,130869245464505973024653331),(82,74357940935334443680751763),(83,127008962437172),(85,9408852909567780593821),(86,69826236653621),(87,7748474770410060284051),(92,262474421489161483201370275844),(95,314473344153989548355024126018),(99,12545173134338767101957),(101,86321663205428),(102,86321663090740),(104,10470203445),(105,2040033),(106,130857387475110),(108,218257487486980),(109,299612924013589940186824966148),(110,15906218120),(114,33854018585813373099032620),(117,314473343895676568032575496209),(118,1396163717401862163),(119,517249470738941896732370571442872218198062),(121,103374594981762691779411975),(123,1148550411634417799),(125,1031390840826110005),(126,564537232089604827140906778653),(127,3925075450783760369066426662858030248748007430),(134,6862981519125196628020),(135,1126021967331434643),(136,1148541612990898228),(137,7895778474032315768887),(139,38387564191836529467064349),(140,1441187619047448597),(143,136904231805024),(144,53330676473909),(145,9408924972109620846768),(147,113950667423650910275559479),(148,9372026963314304802901),(149,1396146124410331163),(151,210015244001303),(154,123709689569481),(155,53174312759680156719934250060452732960),(156,16711688304),(158,74357793419941843433873586),(159,4685981958111746310192),(163,1387155418836852789),(164,1585329197751713809),(168,9002853371271070253108),(172,17614360255192095367082411884791611396),(173,633893309312767016789217656989),(176,77380661308229888955785268),(179,263426904553538490277121220923014250298475591217020934),(180,15385156571807825543213),(181,124826276857168573766492182),(182,1148550409084174511),(183,1966243),(184,9003096602489420095689),(185,100066027806774),(186,5192928282312324474437675840192564),(187,1349339381516689889210861621840624846824226862),(189,13134550210374361587757),(190,8855504620653464682548),(191,69827108986933),(193,11611185204),(194,69823878667337790664015925),(195,15369347237),(196,11074052148),(197,15369281588),(198,15369281669),(199,95118292983860),(200,1031430429486719028),(201,1835164),(202,631423777828900811304695251101),(203,572019281995767868),(204,933445177148479586952867667990),(205,1035927980860309638),(207,4501491975733926862868),(210,3991987216445864941503620972687679548872335404),(211,1697903792789823493),(212,12282355879),(213,11745419399),(214,15503581351),(215,12282290311),(216,15503646887),(217,15503515783),(218,12885696576),(219,549498531858522141),(220,1396198901773951029),(221,57733181580107307937882248),(222,106115556941876),(223,1035927981531652230),(225,633902378396466152879324528802),(226,96768164659336),(227,11812520100),(228,69218124440399974285623348),(229,11141415048),(230,96718751587158889660424247),(231,11812503688),(233,292766415063351318),(234,7895751456282976460855),(235,42540468476321045011621599922476548151),(236,15237402456538739040278),(238,1040411787265081470),(239,4237314469940709847222841121073646036557709358),(240,5172618633494152180603390147264674),(241,15034024021),(242,30240126771222),(243,583943319131961328194944951292747061575698),(244,77380661380303427321823394),(245,102266259734690),(247,940931155286197499954991570976),(251,1117016417008582741),(252,13134550210372348387373),(253,16712081601),(257,6247229771624680451386450615779332),(260,15906668685),(261,6936714435726596800540),(264,1080989819818549300),(269,468430991934283783),(271,33854018585800178959499308),(272,131956026753228),(276,77078208348279410292686993),(277,69824827367477),(279,933445177480570522626735751197),(281,108209191577182775024025607),(284,15089724909611687182352),(285,77077876405968025511034932),(287,12953460911),(288,11879702673),(289,16174686383),(290,1031432077814431796),(291,8892344059559652221088),(292,12953460909),(293,5172633488774476053746941877870742),(294,16174686381),(295,9445818459157327061168),(296,153935990415368),(297,12953460881),(298,16174817457),(299,16174686353),(300,544988885588344880),(301,124830113842996195069796407),(302,900789752583561303),(303,671110017394835484),(306,279806488622832040882366488608),(310,227055728549938),(311,12282388532),(312,12550823988),(313,12013690932),(314,1148518521837469846),(316,66527567814743),(317,1878101107352944693),(322,169328347742227),(323,8052416225573726644658956463644676),(324,2150190459327278751542655389589525),(325,136904298725440),(327,103365100077108),(328,1098981675118133300),(329,1098981675118002228),(330,1098976176620339252),(331,9002857882567748780084),(332,9445881516148374601911),(340,38387896201690914952224790),(341,104465886920854),(345,53332153073684),(346,1697912591500353589),(347,7748194936497560645985243427659820),(348,1396149423549374486),(350,4686017988557764313153),(352,544993833457819703),(353,1130499174854459444),(356,9224227824150619832372),(362,16107044928),(365,169328750534676),(370,1121531563320287284),(371,262462633392378466706752110620),(373,127004733988935),(374,103916399468596),(375,106115557072948),(376,5699619573047866805023912954863636),(377,1121500773102043188),(379,3210116313280856645670),(380,1148550411634614491),(384,13208422760010325221414),(389,7646782891502723818705830657146945),(398,9408924972110761762992),(399,9445818458605624852591),(405,1441205211435089973),(406,1121499673590276148),(409,117656267685943),(411,13245334264205454123073),(412,134702926586022),(413,4464580470439084851220),(414,14020966714974589665325),(416,1153061708313092311),(419,16712114228),(420,1153045214564843553),(421,16443547700),(423,136903559790678),(424,1098981675453677620),(426,11812503591),(430,77077544414125840653402246),(431,1121499673590530100),(433,218259904036963),(434,544992733879058461),(436,105563585945664),(437,77076437451838386410135673),(438,841892323005242996769426153525),(440,1697916988607078436),(442,851275997957562420),(443,1459221259950268420),(445,140754199961652),(446,8855468590206104436869),(448,112163609419908),(449,125358017388676),(455,210015244525627),(459,96768634437684),(462,631421964108148013731205496964),(463,4685796232026425168583139261776034),(464,1657386792662138957),(465,11363685274753373151252),(466,1107986125392363572),(467,1860039978256965687),(468,9408825884121792848022),(469,124807187562548),(471,3813849396033343076308050141737610706688294916),(474,15053020595190753755202),(475,7896026185206766141505),(476,14020912674527034843156),(477,66526091157559),(478,131400163336247),(479,1148524020133584948),(480,1121500773101920308),(481,1031424931592904756),(482,1769950940997263366),(483,1031422181739896884),(484,1117016417008877632),(487,1603343596663906340),(490,21103948881978190505996374731714445372),(491,76775681912113108056670382),(494,125906363514932),(496,140204444229684),(498,210015244394575),(500,8412422444675662381108),(501,1008859098793811989),(502,4464621029224144437268),(504,1860056472005304399),(505,9076667382909312974900),(506,123709488103488),(507,118209782014004),(508,136901412167734),(509,1085494519158644788),(510,125906699345972),(511,1117016417008582684),(513,123154966519841),(517,15053052129185513480258),(519,77380624270623806024188077),(521,277330608654923736974124138512),(522,963876431250243669),(524,1112515015465009204),(525,163),(527,16107708528),(532,34156213156237184156049425),(533,1098981673708707892),(535,981897982155620454),(537,9445881516148173234351),(539,1080950232232017972),(540,8449455543861774262324),(543,169328347856925),(545,108202919607636519708975187),(546,72543961761470703555387444),(548,1540278906820091926),(551,38387896287281850947977286),(552,77380661164111953040408628),(553,8053899348),(554,1144050659156738168),(560,9003051565391755378821),(561,136904298905686),(563,123709420404822),(564,50477338950868879790555198),(565,7220837431825299726623496554782752),(566,208914457567291),(567,7646782893920833721358220549177397),(568,544992736026484756),(569,1013427574372507733),(573,1445703312832987143),(584,2150173129678550194590189508460572),(586,1441218408326111287),(587,9408924951215812640820),(588,1010265461698437987236072407072),(591,14093884496543895789647),(605,9408924972110090723521),(607,886461786031288140784654999584),(608,544988887064780855),(610,1711434935388610605),(613,38387305910391853193617452),(615,170435509936178),(616,1040457422434017446),(619,8053899361),(621,15503130721),(623,103363288014900),(624,34155954870289456265691158),(625,100066027905078),(626,9150548900707237011511),(630,963870383936438326),(631,56826647007790112698964401252586405894),(632,963870383936372790),(633,314473646385444452012183388222),(635,129757741613220),(637,130857387319462),(639,9187442423493500772404),(640,69827109068860),(641,1108018014988288175),(642,130857387729079),(643,103374595022301687643037749),(646,124807187431476),(647,4686017988555683930167),(649,15033663572),(650,188022797295686),(651,572004987136622614),(652,7121294493397982396573),(654,140204444623077),(656,38387896201692564689485856),(657,15238051037011849756759),(662,860254053643714577),(663,1148524020670701620),(664,123151678365780),(665,3468379745758248083488),(670,112163609419913),(671,544997684231725141),(673,136901412257846),(676,1157562006384918624),(677,34156176199688194714189870),(682,132504104517768),(687,131957301805228),(692,108203030288100962167349295),(695,210015244378183),(698,945896811412547764048678862926),(699,262473514684107295089815380021),(702,175926222970928),(703,38387896246749454301323311),(705,277332120254960645426268094510),(706,32039855012066195602448388),(709,18112881625602677411431079099828224049),(718,127008761233591),(720,631424682420066464851131564084),(721,1153054011127627949),(722,129757741613108),(724,9798992004),(727,11364455386441161293829),(729,2292174755704676234238833057022001),(730,8053940326),(731,132503634845858),(736,1896082519909613618),(737,1148544911525994674),(739,7674714817361918132360),(740,22655394198539126877038185515125629465855902842912),(744,116011228913830),(750,8301998673316664762423),(751,1315106069726666773),(752,125905893900421),(753,572023680512360503),(754,127005875372168),(775,14093884496544365289527),(776,4685981958111746310204),(777,4685968444562810036279),(780,74355911599816155940028578),(782,77378373619194486019907685),(792,1720444884026638383),(793,12214607926),(801,210015244443710),(817,1769950938648330244),(818,1787965337157812228),(820,129660319644891343849947155),(821,1823994134176776196),(823,103373488231170263646658636),(824,15384967400829044949012),(825,544971293066657824),(827,3547445),(828,2213848007115335188500),(829,2435051291319650533380),(831,32039670517597262464794668),(832,9445818445962918887597),(834,3800421137435417001991),(836,4686017983609290891319),(837,4464571480832150511636),(841,3449113),(843,3514649),(844,3547417),(845,15053020599039849775170),(846,1080964527896445060),(850,3350821),(854,14646976032994075500562),(856,1783483730447679532),(858,1819512527466643500),(859,1842030525603495980),(864,1720444884026351671),(869,3121461),(875,3137847),(877,3547447),(883,136354475212885),(885,3547457),(889,208923115626623),(894,140200686117036),(897,423386199433322528),(898,14610298737421724516418),(899,1040449723704950919),(900,572010484829003831),(903,391859901187940405),(909,1080990369707925609),(910,13423050837),(911,2398346971950310670344),(913,3449175),(915,9445818464106672947404),(922,102769025226775806978719749),(923,3514721),(926,1040455773166428295),(927,3416421),(928,1153054011731583152),(929,544997684097597508),(931,4685981958111746293798),(932,572010484828979255),(934,3481959),(939,32038969482774016138862596),(941,188025011986519),(944,572008835561562167),(945,123155772080213),(946,3481969),(947,1085494519158989007),(954,572023680378142780),(960,4686017987456105054240),(962,4501491978483175751712),(963,175930383802428),(965,28412966764657727915606036),(968,69827109330999),(969,1117012568181407864),(972,314473646385412919117069566022),(980,1035927981531652233),(981,1040457421293019302),(988,38387564191824435174891568),(990,869298643609600052),(994,2029367048982287794184),(997,153937466794013),(1004,1278049),(1005,1441256888481579040),(1009,1711429987586244659),(1010,544982288182992949),(1012,93702598165046504173256710),(1016,210015244501039),(1021,544971292596912164),(1025,252559717614778690169397649412),(1027,69827109249089),(1028,9371914363979785339006),(1031,9003042556543166087317),(1033,12618969110134265028615),(1036,1080982120351064196),(1039,16107044961),(1040,16107962480),(1043,123158187909184),(1044,38387564200831634429632560),(1049,1835208),(1051,17047486590),(1056,15033876534),(1058,572016532612694076),(1059,1842008535035191302),(1060,14362091606),(1063,1638497),(1065,1144038014772559993),(1066,15034138710),(1067,9076667379610442629270),(1069,8302016735549635264633),(1070,104465886683271),(1072,1491011),(1081,1035951623715627110),(1103,4464580473187998277652),(1109,6752310062980900307046),(1110,140204444647649),(1112,13208949690512576405571),(1133,11363649248705133256724),(1159,1720444882952626235),(1174,210015244501054),(1176,1540282755446382614),(1177,6383316631413488566420),(1179,34156213174254881670037540),(1180,3468379737510031573000),(1181,53332152991752),(1185,1387155418501275701),(1186,3383639),(1187,3383607),(1188,2287643984012358369288),(1189,2287643992258695577620),(1190,3136225745947647541270),(1192,3416445),(1193,1261055728110796820),(1195,3210102802479960997908),(1197,1720545490481430583),(1198,8523538487),(1199,1540282755446104086),(1201,1396163717401862197),(1202,3383679),(1204,1540278906820018231),(1205,32040297760945562395926534),(1206,69824827531319),(1211,1720444884026662999),(1213,29319919505397767626555414),(1215,1711434936193818669),(1217,7121298999746992775313),(1219,3416405),(1222,210015244632158),(1229,210015244632126),(1232,1720444882952658999),(1234,544971293200875552),(1235,8486529217774857560160),(1236,544971292596895776),(1238,77379554359460933263442077),(1239,19647332212727234408218646),(1240,770030744659466993303550083092),(1242,544965795038658580),(1247,262470492037476332793191841836),(1252,3088693),(1253,1148522370865455127),(1266,1148522920622260386),(1271,1396163717603188789),(1273,3383655),(1276,139654688678014),(1280,8892402623948336406704),(1281,9445881516149314232496),(1287,210015244443713),(1288,169328750534692),(1290,3121463),(1291,1855518784765788192),(1292,1157562001888280640),(1294,572024228724490305),(1295,1724930340168548422),(1297,153937466892308),(1304,208919893852268),(1306,1540300898059345987),(1307,108210298305266000844955695),(1308,4686022490505305563183),(1309,3514711),(1311,126034501659974902866935813),(1316,1638556),(1317,1080989267109191734),(1319,9408924972108614131874),(1321,1148555905367113890),(1324,3468379737511575330854),(1326,1711434936193916973),(1328,140754200477925),(1329,9445818464106672685228),(1330,131956697792621),(1331,74357940935341591244529842),(1332,1085498366040080493),(1333,8855464076159304409142),(1342,38387564223371075929227312),(1344,32643395485580735895830550),(1345,292764214899245064),(1347,2213857015963857371156),(1352,1720444884228038718),(1357,170432825581606),(1359,12617964798072049639446),(1360,3210116313280386695188),(1367,170427993702438),(1371,170428664832038),(1373,1396146124611698710),(1377,10469777492),(1379,933484170281939972124926591031),(1382,14093884496544566927454),(1388,77380403053828803430449297),(1390,9150553435095270719608),(1391,9408965501208202059959),(1392,869298643609600157),(1393,10330721647072387530757),(1395,314470321470415540720478142508),(1396,544987237797503031),(1397,193522570109008),(1400,77378373722804218773110941),(1402,1153027619224346784),(1403,1387176310899925045),(1405,1040435979809603759),(1409,1148524020133937318),(1410,572023680109625406),(1412,1080990362929848404),(1413,126458199326803),(1416,544992735355183124),(1417,9408956494009484279928),(1420,9445818464106471563440),(1422,2576145827664243226675270241337388),(1425,9445881518350417797303),(1426,125352446664771),(1430,1108016912255041711),(1433,13208364209916567396390),(1435,572023680109404210),(1436,1697919189308473421),(1438,9445881521099398504543),(1439,13208413752811003355174),(1440,572004986935320598),(1449,572023677492002848),(1451,1035913683047817277),(1453,945897415875457571913424764975),(1455,1396163717603188774),(1456,1026930674324349033),(1457,1080989263015518292),(1465,1787965339640979460),(1468,170428463505427),(1469,153937332404243),(1471,207993875794555023565875363844),(1472,1823994134915096582),(1473,876630),(1476,15385134050510079828018),(1477,544971292731154468),(1478,170428463505458),(1481,1711437684973281340),(1482,1720444884831576111),(1490,544994935452770340),(1491,9445881521099398504638),(1493,544992731664138248),(1495,13134568226422474448964),(1497,210015244607582),(1498,1148550411634647206),(1499,544992731664121864),(1500,9445881521098123124919),(1502,115465402853049207104331808),(1503,1441221704109482016),(1505,175926223003680),(1510,125357547167876),(1512,136349911810133),(1513,554009281599807508),(1521,2398355985746635178004),(1524,1117003217701371920),(1530,140204444647665),(1532,19647332235249081641074710),(1534,1148550411433287887),(1536,206716307120229),(1540,421967749342159459622661963987299036446724),(1543,77380661294713593589498018),(1545,1842020080779714564),(1547,4685981958111746375745),(1550,1693478812337889364),(1558,9150490364358582894712),(1564,7564052382712339865754),(1565,1099008066954502308),(1570,314473646385435442613838397520),(1572,66522601144340),(1574,9445818463006959935664),(1576,1540353673946374166),(1579,13134590746619634556964),(1580,69827109437502),(1585,544992733207724052),(1589,69824827531293),(1590,186922681524277),(1591,869299743725289634),(1593,544997684567384131),(1595,991299),(1596,544983389372465174),(1597,1148544913740783817),(1599,9445881521099398504670),(1601,3539065),(1608,36875853429412795251048468),(1609,170428463505461),(1617,1720444884228038750),(1618,115457101791187840623108118),(1620,15385134050509878386741),(1622,572023680713678910),(1623,66522601144328),(1630,3210003715043231006740),(1634,572004987136565301),(1635,1071983719337238694),(1636,11437553318590417354774),(1639,77380403125888047273132192),(1640,169328482099229),(1641,1932166842198655008),(1651,8855464099249048592480),(1655,1144046262788145329),(1657,1040435979809603750),(1658,1148548762367180998),(1659,1148550411634393254),(1660,2576128490155799620174094440783916),(1661,572023680109387824),(1665,1860038328989499447),(1669,544992731664138260),(1673,1387144423049437204),(1674,66522601127944),(1679,1080989268317249641),(1680,175930383802416),(1684,42540468498610616544949466179386720444),(1685,14093884491596093415511),(1686,1720563082667606103),(1687,22951977047),(1689,2576128491667288936085707345477676),(1692,153937466892296),(1693,1585320401457225760),(1694,30830043577577798159613956),(1697,83023128240212),(1704,487302628465918862921509093492559708536876),(1705,3468379745757912367124),(1709,10469416981),(1711,262472305868963647901279993884),(1713,113945944521174806136946767),(1715,76775866424604137023193254),(1721,188025011888210),(1726,69827109249079),(1737,1878099459092267090),(1745,423386198091161620),(1748,113945169600282327396048916),(1749,13134590744420476813348),(1750,13134824936549104001092),(1751,13134824936549372452965),(1756,14093884496544566591535),(1758,8892344059559316570269),(1759,74356280534697629862477956),(1765,124807321936022),(1767,140204444524769),(1770,69824827506753),(1771,69824827531329),(1779,1062975419631042697),(1780,126034243319966938024804357),(1783,1445707163271413815),(1784,29319919505389520752664624),(1786,896282852139376662),(1787,9371981942711529709673),(1792,1080990367828877417),(1794,105016045478050),(1796,9224371949235441213587),(1798,4464580493529634553916),(1799,30830043654138991824912388),(1800,1396207697397194774),(1802,1540300897656692758),(1807,3468379732013882802196),(1808,1540353673946251286),(1812,8855473069064907989020),(1815,1540287703718486023),(1816,8892344075503913148573),(1818,1261054628464951318),(1821,1603343596663906372),(1822,32039854985043497655132164),(1825,1720444884832100399),(1826,1148544913740849359),(1828,153933775552517),(1829,2576128491667288936085707815362606),(1834,16711950420),(1835,16710893652),(1836,77379554359468629844836509),(1837,117657878831238),(1840,572023680512360510),(1841,269902968640612919904559448092),(1844,572023680512360542),(1849,1441214007528095761),(1852,14020912666833674739757),(1854,118486167762956760960385030),(1859,77077913330993465621053602),(1860,118209782268051),(1861,1148539965468287123),(1863,860284847150874779),(1866,1040455772226904199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722680 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185452980810441 0x94c0e2400f82de 0x2abc0a0819d0f66 0x17f43be86db07da) (w 0xc131841f0a52 0x21ac1f589b502f2 0x17c02a40198902 0x12041f5886b0032)) (q (w 0x14a42fe877d0d32 0x660328003083e 0x38d403984751c79 0x1cdc3be8699028a) (w 0x14fc47140238ef6 0x115c041404b91ea 0x64040c03d00ab 0x260a00cc0030066))) (q (q (w 0x94011409184a6 0x2e0c0a2847f176e 0x1df433b80c50882 0x18143b9898718da) (w 0x172c1b64023883e 0x9d41578dcb01ba 0x342c5db80d700be 0x261c3be86770be6)) (q (w 0x24a04fc5fd0ee6 0x94c03880910a32 0x2840a087b28143 0x5bc01183eb013e) (w 0x1f643b140238646 0xc00c8023013f 0x14a403240198066 0x66001841f0032)))) (q (q (q (w 0x17413e8bd31711 0x151c3a18773174a 0xfac47984d50bfe 0x6438d848111ea) (w 0xcc22b8003083e 0x8e240804a8033 0x17600c8003083e 0x174059c03d0105)) (q (w 0x84200cc0030032 0x1760c581bd0756 0x94c05dc071039d 0xcc02e809e8193) (w 0x2420c0c0030032 0x19a20e0c1830dfa 0x10ec33d826b0256 0x342c083803f0282))) (q (q (w 0xa3c07080b1086e 0x1a6436d877b037a 0x5e43b185fd0efa 0x1d0c2a3837309d6) (w 0x23d443588f309aa 0x1dcc39f81810902 0xc00c841f0bfa 0x174714412b90c2)) (q (w 0x14a438d88f50906 0x64019841f0256 0x33404f405d8006 0xfcc11d8189051e) (w 0xc00c816f00ba 0x6601984570be2 0x176001841f0046 0x4ae2f983f307f9))))) (q (q (q (q (w 0xc00c80b300b9 0x2abc03981588033 0x21451b859a80bb 0x30417086231812) (w 0xcec1428a110502 0x1df433b86db04c6 0x1de43b2877113e6 0x36a042c5290bfe)) (q (w 0x144263840d15c6 0x1a6444f82db05c2 0x1de43b2877d0cee 0x172028c5290bfe) (w 0x71202ec26302aa 0x1ebc1298071099e 0x14406080b500ba 0x11dc242808502f2))) (q (q (w 0x1b6c131889911b2 0x17fc3be877b0e6e 0xcc001841f0a52 0x219c469801911ae) (w 0x272c62440518032 0x364143405d8506 0x2d40aa80730e0a 0x180c3bd87370182)) (q (w 0x345403180d8810b 0x1cc38280851892 0x1dec39b8477090a 0x226446c860302aa) (w 0x2843d788d70a52 0x107c00c816f0646 0x6446980330006 0x6446980511586)))) (q (q (q (w 0xd6411f8e5880a3 0xe846af408582be 0xa8c1c3850904da 0x23440748ac70a0e) (w 0x25143b2843f08ae 0x1dc43bc86db0cee 0x236413185ff0efa 0x107c46b85291132)) (q (w 0x14432984c30066 0x15206cc0190006 0x6543e78d5b1622 0x14406c88670be6) (w 0x6446b852902de 0x1460198003083e 0x5e40c583cf11a9 0x14400c88d7083e))) (q (q (w 0x2c423840558006 0x1f6406cc1bd051e 0x18143b9873f00aa 0x235c294805111a6) (w 0x156001841f0032 0x14c40a28d3b0cdd 0x1ef206dc8d311b2 0x66c14781cb0356)) (q (w 0x47407e41598316 0x2eac058805f02b2 0x115c46880e912a6 0x17fc0a6877d0d32) (w 0x4440b087cf0f5e 0x5bc43380550ca6 0xcc20f88d70a52 0x15600c800300a2)))))) (q (q (q (q (q (w 0xa3c2c2848704bd 0x315c23b81790056 0x2cfc2b385470e86 0x1dcc3b8873f13e6) (w 0x6741df88d9183a 0x235426a826f1606 0x303c25b8d2881fb 0x194c1a9824914a6)) (q (w 0x2c0c0d480fd11a6 0xc8c13783f30256 0x235c02880550be6 0xc0b7841f0032) (w 0xbec0dc83a88033 0x185474386410b46 0x280c12780110972 0x17c420d865104aa))) (q (q (w 0x71c03581be80a3 0x15612a816d039e 0x194424089a703ad 0x18043be86db00a2) (w 0xcc42087e50596 0x13c207ec0030032 0x10b4240827b1b52 0x18043b980fd00ea)) (q (w 0xc19a8861018a 0x17203ac0190b22 0x4ec06286011392 0xc8c14c83590596) (w 0x64328825500ea 0x74009405d8006 0x1644019805d0166 0x17600180190ca2)))) (q (q (q (w 0x149c26a817b1811 0xa8c46a8215061e 0x8405a80511926 0x32bc62486db0e7e) (w 0x3840a2877d0ee6 0xc00c80330c02 0x98c46b889911b2 0x14602e88d310ce)) (q (w 0x1a644a2873701b5 0x18043be87710ef6 0x17446b805111a2 0xbec0ad87ce80a3) (w 0x1b6c33b896319a2 0x23442c086010efa 0x14421180130b62 0x194412a803310ce))) (q (q (w 0x17420d80030032 0x234c5708ac28027 0xc8c00e82990866 0x164420d805d0026) (w 0x4e00180190ca2 0x9541a9852f00a9 0x1462c880590ca2 0x16c458c842702c5)) (q (w 0x194424b87bd0b02 0x4c12a8051037a 0x106c01980030032 0x2edc03e8d0a8007) (w 0x230c06388db0286 0x261c63680c5028e 0x1dcc37586990cee 0x3ec68f86050efa))))) (q (q (q (q (w 0xfd40f1803d1706 0x78c01e88bf03c6 0x660c684608027 0xf22019c095104d) (w 0x4c0198457012a 0x108400840138bf6 0x31fc2ea81c31c8a 0x14617c864f096a)) (q (w 0x106c028803d117d 0x18fc29687b080ab 0xc740e1822d04ae 0x15e42f780550846) (w 0xcc028803d0c9e 0xf2420d80030026 0x17ec009803300a2 0x1672009c0030836))) (q (q (w 0x1342019c5c30bb2 0x1b6c1318055899e 0xcc43586010efa 0x10ec654405d872a) (w 0x339c15a874317a6 0x18043b9805d11e6 0xcc240886b07d6 0xc0f18395083e)) (q (w 0x16c1ae405d8026 0x6c419182ab0066 0xc43285c30bb2 0x92404940758026) (w 0x161c0ee81e100de 0x176413b84fb0732 0x170c01983390ba2 0x1d431983230362)))) (q (q (q (w 0x4c001841b0c4e 0x35c6fa859c80eb 0x6c42e182ab0bb2 0x1d443588e30646) (w 0x1d602e80130006 0x12041f5868b11c5 0xc27e805d00ea 0xd0425d801080bb)) (q (w 0xda03ac5790ca2 0xc02e80378902 0x175c56f405d8026 0x115c432407d8b86) (w 0x4c02e80b300fa 0x1b6c033407d8006 0x1f4300877d0d32 0x106c2f78653096a))) (q (q (w 0xc009805d0166 0x203c1ed817c8027 0x62c1a584f509f2 0x12343ee405d89b2) (w 0x27940c7809e80cf 0x3a241fb8cf303ba 0x189c432826f0362 0x1f600980030836)) (q (w 0xfdc679836b03b9 0x210413781b11d12 0x4c001862700fa 0x7ac138829480fb) (w 0x62c1a58503101e 0x25620d84d907f6 0x77204fc2710521 0xb02063c06b00de))))))) (q (q (q (q (q (q (w 0xb0444240db90c2 0xa6c430848111ee 0xdd4286407d80fa 0x15e467b8cf5035a) (w 0xa3c0358e5a81f7 0x27940c186190396 0x9bc0d882b119e6 0x125443540fd8bde)) (q (w 0x339c3be80a70dd6 0x221447180090c02 0x4c001848111ee 0x2940ee412b80fa) (w 0x11842818c7b03d6 0xfec0c5834b02e2 0x3dc2f7862709b2 0x2ba42498126814b))) (q (q (w 0x180446080fd10d6 0x1f4095848111c6 0x1f600980030836 0x322095c26f0b85) (w 0x842064c1bd0382 0x1d0403a414789b2 0x1d612a86510af2 0x2c421e8dad051d)) (q (w 0x3243d9814118c6 0x1cfc24687d3037a 0x23cc67386010ee6 0x23ec43581e3028e) (w 0x1f409580750902 0x31a064c0030026 0x157c0c880dd04e6 0xd2c27a84f907b6)))) (q (q (q (w 0x1740a3c4d90316 0x1204471800919ce 0x1f400980030c4e 0xc03e80370192) (w 0x27940c7871c806f 0x3a241fb8cf303ba 0x189c432826f0362 0xc01b801308ae)) (q (w 0x35c125407d8836 0x1b6c14f82a305f6 0x176c0ce86010efa 0xa5c0e282610bae) (w 0x7fc10383810062 0x13e440783db0abe 0x13640c5834b09ea 0x125443f40318006))) (q (q (w 0x17f43be86eb118e 0x1f401884571a3e 0xdc00984b508ae 0x106c07e88be8063) (w 0xdc01e80130006 0x23a444e82c080fb 0xf2403e84c309e2 0xdc01e80310bf6)) (q (w 0x106c05280948063 0x494239407d8bde 0x1df437581370276 0x180432785fb0792) (w 0x2e9c10482c5057e 0x1d040e185ab0b6e 0x1f45fe80110842 0x15e417c864f00a2))))) (q (q (q (q (w 0xc2f7841b0062 0x2192008c0370026 0xd6c058813b18c6 0x1bf412482ef08a2) (w 0x115c0ba805d1a3e 0x194c059801b096a 0x4c01b80110256 0x4600185ef0836)) (q (w 0x1dec0bb873700e5 0x383430282ff0612 0x167446a8b6309a6 0x52c45e839509a2) (w 0x226446c80030362 0x1eba009c01111ba 0x964739822d0176 0x1df40bc86eb117a))) (q (q (w 0x4c43386011716 0x220446e88d305b2 0x151c2ef40138022 0x1adc2368a1105b6) (w 0x12640f782310d4a 0x19dc375815704b2 0x1cdc3b989510efa 0x234416c86010ef6)) (q (w 0x226446c88810026 0x4e00888dd11a6 0x17c45e84d10309 0x18143be86990212) (w 0xc60a281b10836 0xc45b184d11179 0x3e2018c0d70362 0x9dc01888bd1d2a)))) (q (q (q (w 0x6c42e182ab0bb2 0xc600880030646 0x392465780b51005 0x11c464980e1155e) (w 0x1a6436d8263028a 0xc27e86010efa 0x4c01888671132 0x22f201bc01111a6)) (q (w 0xc01b8b6300aa 0x18043be86db04c6 0x234c009803110ce 0x8541d740378022) (w 0x258c06080b51576 0xdc468868b01d2 0x1df43b886db128a 0xc443382630c02))) (q (q (w 0x234c44c800309fa 0x22f2009c0130022 0x4c2bc81b1198e 0x3842018c0110006) (w 0x8b435881c716e6 0x9640f7830305fa 0x5e401381570656 0x254416c8b8b1a26)) (q (w 0x1dcc37586db0cee 0xc443386010efa 0x226446c80751102 0xc009801111a6) (w 0x23c0738e20804f 0xcfc0f782fb02ce 0x19dc4a889450e6e 0x1dec4d482d90dd6)))))) (q (q (q (q (q (w 0x55c3be87730ee2 0x146c30088d5070a 0x6c44408bb519ee 0x23642f7841b149e) (w 0x15e42c888d31132 0x9c46880030026 0x3cc70740318022 0x124c06080b51576)) (q (w 0x49c34580e912c6 0x1df43b886db128a 0xc443382630c02 0x226427e802711a2) (w 0x4e00180130022 0x4c013c4571179 0x16fc3fd40318022 0x11c0e2844b02f2))) (q (q (w 0xd1402f867b045a 0x50c69c8e49016a 0x1a6444c80e31446 0xb647398771128a) (w 0x2374300877d0dd6 0xc446880030362 0x10fc1ff40378022 0xc8c581808504c2)) (q (w 0x19dc01b88810ca6 0x6c401886010efa 0x44001841b0bf6 0x2a7c65740378026) (w 0x85469e8813009e 0x3a406080b51576 0xc446889630d16 0x1df43b886db128a)))) (q (q (q (w 0x13f401b88670c02 0xc600888990006 0x17540a1813710b5 0x6c45da851b17fa) (w 0x1bac36d89ef10ce 0x234417c85790bde 0x193c00d888100a2 0x106c00180130062)) (q (w 0x1f62009cc830022 0xac44f28819031e 0x106c13781b119e6 0xc600980030bde) (w 0x234c01883bb10cd 0x4445e40318022 0x5e40148daa806f 0x144c06c8477090a))) (q (q (w 0xdc0a388d516c6 0x5140708073020a 0x1a6446e88d90c4e 0x1cdc3b9873f0efa) (w 0x4ac43386010ef6 0xc00980311102 0x2342014c01111a6 0x2364469802904f2)) (q (w 0xd943e740298022 0x29c5b18819031e 0x6c41378cf305f6 0xc407e88bc8063) (w 0x33cc158888113ca 0x106c13781b10256 0x4400980030bde 0x4401380288063))))) (q (q (q (q (w 0xa426183b6804f 0x15600880270062 0x1aac3f4811d0fc5 0x1b6c4a88b8111aa) (w 0x1df43b98043028e 0x18046578c49117a 0x53401388d101d2 0x4440b087cf0f5e)) (q (w 0x219c02a88810ca6 0x189c46e80290062 0x226400184fd0836 0x3ea013c0130022) (w 0xdc07b839504be 0x14446987d9022a 0x106c0018013004e 0x16dc1cb40298022))) (q (q (w 0x6c4679832713ca 0x1304468403184de 0x9c01888670052 0x234c20d80030026) (w 0x2cf44af40378022 0x1b6c4a282a10386 0x1dc407883050842 0x2ff4300885b0efa)) (q (w 0xdc17c864f00fa 0xc4433802911a2 0x106c0018013004e 0x334c09340378022) (w 0x101446986010ef6 0x125c091801b0276 0xdc44082550ca2 0xc4433802911a2)))) (q (q (q (w 0x106c0018013004e 0xeac40740038022 0x4e21b84388023 0x4a00dc27114cd) (w 0x162c3124013837a 0x1bc0c681ce804f 0x2d406f80fe8053 0xde0a2810b0212)) (q (w 0x73a021c07b0b8d 0xc4674051830e 0x1d65c182bc80ab 0x23e5738631137d) (w 0x116c04ac48111bd 0x116408f80a5909e 0x32622b88cc8177 0x29605d80a511fa))) (q (q (w 0x13ca05dc8271101 0x120446b40d98aca 0x24c17d846881bf 0x106c03882530142) (w 0x3c61708cf881cf 0x252c1698315137d 0x3841da8847150e 0x211c1708a8681e7)) (q (w 0x3ce07083b501e6 0xe6c2d48cef0bc1 0x167439e8e890a36 0x3de2fc84d90362) (w 0x2c7207cc41b0329 0x106c6de40fb8ada 0x2bc41248c6e81fb 0x15a46a840ff8836)))))))) (q (q (q (q (q (q (q (w 0x476037837c8223 0xdd208fc41b03d5 0x106c3de41238836 0x49e20d8ae0824b) (w 0x26b2095c41b13c9 0x106c63741478836 0x56620d8e048297 0x7a20adc41b1d1d)) (q (w 0x106c6df41618836 0x59e20d822882c7 0xb0a0b6c41b0391 0x106c1cf416f8836) (w 0x21620d808482e3 0x1682050c41b0141 0x106c0dd41758836 0x5ee20d818482ef))) (q (q (w 0x4320bec41b0b6d 0x106c0e1410d8836 0x61620d83f28303 0x9d20c6c41b0c31) (w 0x106c018418f8836 0xe540d880d48063 0x6462c0811e81ab 0x2120cac64d14c1)) (q (w 0x14f207fc15f01fe 0x61c0e784f707ae 0x61e0ed824d0ab2 0x6ae0e387a9039d) (w 0x146c0ed858902e1 0x13642fb81b11ace 0x10fc3658b9282e3 0x53408141ad85c6)))) (q (q (q (w 0x1e5c3918d728207 0x249c0a6c4af1946 0x237c05288ef085a 0xe1c255844e8373) (w 0x3c464841bb8c16 0x31430582630aee 0x364c39040f1885a 0x359c026832115f6)) (q (w 0x21dc0d885f7095e 0x22d4382836301e2 0x1374493860b1236 0x237c216891309b2) (w 0x21da026c0a511de 0x111c07483850b3a 0x26343cb87230892 0x122c026856b0956))) (q (q (w 0x23bc26c88df085a 0x244c4918927014a 0x2fa406b8102809b 0x1a640bd82b100be) (w 0x21dc3c781b10bee 0x6b40db8b9304c2 0x151c30580bd05c6 0x1b5c4cd40f19212)) (q (w 0xb8407d8cf912c6 0x314305819f05a6 0x24cc0e341038916 0x52c1a68e5b0152) (w 0x9dc0358cf30562 0x17dc0bd806f185a 0x57c05281b101fe 0x22d408188de833f))))) (q (q (q (q (w 0x29447789271236 0x40e49189090a8e 0x1c8c73c89310921 0xc5c188867712a2) (w 0xaa43ce87950f2e 0xecc2b584ab131a 0x67c43b80e90206 0x13448480f10fbe)) (q (w 0x182c05288ef1236 0x6e448988fd124e 0x248c4668891012a 0x13423c88de809b) (w 0x2bec014869c809b 0x3a546b38321047e 0xa62fb81b109b2 0x249a078c42d0299))) (q (q (w 0x13405288ef0456 0x26e052809a809b 0x25ac023804f0f89 0xf1436d8e7c809f) (w 0x101c1c4873b0566 0x3a4131804f00e6 0x101c079404f828a 0x296449d897b008a)) (q (w 0x11dc2428145009e 0x21dc074891b116a 0x248c04d80a511de 0xbec0a0894c809f) (w 0x2b6420e87bb00ae 0x194c07488cd0156 0x12343ef815f009a 0x224405288ef11be)))) (q (q (q (w 0x1eec5f4804280af 0x354c3ef813b0282 0x4d446f80c5091a 0x15c24984b31626) (w 0x13443b804f11fa 0x23bc48988cd1122 0x31c0bd4043814a 0x13e31385c304ee)) (q (w 0x1f7a02bc4db1225 0x4741ce40ab81f2 0xcc02780d104ee 0x23f42f780f90b86) (w 0x134489804300ae 0x3ca019c8cd1122 0x86c074814509c2 0x12b409980f28087))) (q (q (w 0x19dc2d78202809f 0x4b439480a30d32 0x15dc0278d531262 0x314074891b116a) (w 0x23bc131842d0d0a 0x22c079404f814a 0x22d424984ad15b2 0x237c24088fd1236)) (q (w 0x32a202bc0a511de 0x1ca4390867715ee 0x13c26a80571262 0x1a143ef865302be) (w 0x1234245847911fa 0x224446f8481085a 0x23bc01980e904c6 0x38ea019c04d014a)))))) (q (q (q (q (q (w 0x1a4439f8a3f0b0a 0x13e2708547020a 0x120424680ab11f9 0x21dc2f9889111be) (w 0x412019c04d0066 0x50c132404d85e2 0x248c01988df00af 0x294477891b116a)) (q (w 0x1b6451d8e2e8067 0x1435a8c090cd6 0x2d404687830d8e 0x126c30582630182) (w 0x22e3a48311062e 0x1b1c667894518a1 0x3a41ab82cb1286 0xcc46f82550cb6))) (q (q (w 0x38c2046c0a511de 0x95404685b10c76 0x57c01984230cb6 0x249c04a88fd1122) (w 0x7943ef88df198a 0x233405288ef01c6 0x1f7c24688de811b 0x21dc01980fd0147)) (q (w 0x25447e8891011a 0x1360ab804c811b 0x2ae3058e630c49 0x34605284af11dd) (w 0x58412680dd1899 0x211c34d40f98c9e 0x3a2c61640fd80c2 0x2ff4340806f0f26)))) (q (q (q (w 0x108c07c85a3049a 0x32f443b864f02c2 0x28c16c849311de 0x2340528033119a) (w 0x26c47e80d1124e 0xd22051c8df018a 0x26c47e864f0846 0x233424980d1124e)) (q (w 0x387a019c0a30066 0xcc05288ef0286 0x3f2019c08d05b2 0x11dc49c897b0812) (w 0xcc06288de811b 0x26e50f862a8067 0x3322051c2490df9 0x222068cb93142a))) (q (q (w 0x5ac34740898902 0x100409e40f9820a 0x17142e58b231772 0x220450c80fd8c12) (w 0x152a081c5ed0002 0x34ac36086250956 0x19dc4b2878f1946 0x98c51c82830d8e)) (q (w 0xca082c60b0aca 0x49a069c19301a6 0x16a208ec359064a 0x19ba037c06f00d6) (w 0x1cec3988699128a 0x65405d4127890a 0x23d2096c8370bce 0x294424413381be))))) (q (q (q (q (w 0x37a09ac0a511c6 0x2443d740df8002 0x3e416582fb02aa 0x3a444c81050e92) (w 0x14940a2804e8123 0x37c048812d11aa 0x1214074888111b2 0x1494021404f88ee)) (q (w 0x13c045812d11aa 0x236406f848508ee 0x14446a40439132 0x1c405080e70296) (w 0x1cdc0a487af04a6 0x182c24d8acd0f36 0x13c08188e0809f 0x37c440804310ce))) (q (q (w 0x20cc06980330902 0xe1c3cc4043826a 0x10b4245867f1a66 0x28e416982e10c16) (w 0x3ca045c60b020a 0x11e42458703095a 0x94c08e81668123 0x23fc09d81410f66)) (q (w 0x1a1404580910a92 0xfac47b88a104c6 0x22e216800111ea 0x24600080f111e9) (w 0x24447f854901f9 0x4045886b0bda 0x4d402188d3110a 0x132021c0d30066)))) (q (q (q (w 0x120444c88d901c6 0x2942988854809b 0xc04077408b8902 0x8c42c985950b2e) (w 0x1e343a78045068a 0x101c0f389390dd2 0x12642648c13108e 0x11dc05c808b024e)) (q (w 0x30416c8157090a 0x236444c804d016a 0x29442a80010266 0x13601980430902) (w 0x228447b805711a5 0x10c0528855009a 0x196407f40439042 0x10c01a8032809b))) (q (q (w 0xd6021803308ba 0x294019846310a9 0x164409c88808087 0xd202bc033006a) (w 0x209c045c03303f6 0xcc045828b00ae 0x22e021822b00af 0x219c02b812111a5)) (q (w 0x29472a8032814b 0x1141f38510814b 0x1c9433d84130e9a 0x113449c897b011a) (w 0x121406080b50172 0x14c407184770f16 0xb6422e88d302ae 0x236444c88bd09aa))))))) (q (q (q (q (q (q (w 0x17b453088d511ae 0x10c2c88001014a 0x11602b8033006a 0x114019870f07f1) (w 0x2e2046c04300ae 0x129c133848b1bd2 0x14cc33c89570d22 0x23cc052c0e31446)) (q (w 0x10b4000813311ee 0x11416c8481018a 0x17b453080570086 0x230a05ac033011a) (w 0x117446288c7014a 0x3142168001016a 0x15c021804505b2 0xcc04685ed14c2))) (q (q (w 0x20da021c0570286 0x10c32486550116 0x26a019c0350066 0xd62558571070e) (w 0x5c2021c17f0065 0x31b444c404581ee 0x22e0d482ac80af 0x21e2046c4af0a45)) (q (w 0x1764383409b8006 0x15540e3802f0e7a 0x2452017c1b104aa 0x8642c140a58006) (w 0x2634496847707ca 0x25942518aeb090a 0x18043bd87370ee2 0x39449640b58066)))) (q (q (q (w 0x14dc4bb88f68183 0x37e51a88a081a7 0x23fa073c0031125 0xc6c62c40ef8006) (w 0x108400b40f38ae6 0x3de001891e802f 0x21a07cc0031171 0x215a043c2e10746)) (q (w 0x3f62fc80f504ee 0xbe43f802f10c9 0x1ba07fcc770065 0x2392081c17b1d12) (w 0x140401940298052 0x121423b89be820b 0x1cc7218b8312fe 0x3fc05a8145071e))) (q (q (w 0x25943b989510c16 0x18043bd87370ee2 0x34c13c40738066 0x25942618073016b) (w 0x1ce01986010ee2 0x23c208ec0030fc1 0xc47041218006 0xcc096c481024f)) (q (w 0x184423407380e6 0xdc1da84130772 0x11dc2428ca3011e 0x15c2518aeb071e) (w 0x19dc34c860b093e 0x1dcc4a889870efa 0x1dec39b877112ca 0x1cc5c180330c02))))) (q (q (q (q (w 0xca01bc033025a 0x130c05a4057824e 0xcc300877112ca 0x1860198481024e) (w 0x25443be8677010d 0x257c2d740738ee6 0xde0308036810f 0x2312030c46f0065)) (q (w 0x21a2017c8bf005e 0x3bc01940298052 0x21fc00e8864816b 0xf442a78bae825b) (w 0x6c43d581028267 0x2214471886b072a 0x22f2081c8f51182 0x2fc17082d301f6))) (q (q (w 0x1145b08a650eea 0xcc462887f10ca 0x1162c880ff0c4e 0x220c014c02911cd) (w 0x35443340fb88ae 0x2fc2b188d711a2 0xcc07d85470a56 0x52a06ac5910c4e)) (q (w 0x94c03880a100a2 0x1463eb89010f6a 0xa62c884570051 0xa4050c3f51105) (w 0x11406a860100c2 0xdc01980430206 0x2802014c0ff0c4e 0x115c441404584aa)))) (q (q (q (w 0x7422b886880c3 0xbc081806180c2 0xcc01482d50086 0x132c5664029806e) (w 0x27cc4b2897f1162 0x1dcc3b88b3912a2 0x15942948cad0bfe 0xbe30580330b22)) (q (w 0x19c45d2848b06ed 0x940e7817906e2 0x1df433b803300be 0x960628773130e) (w 0x94083812f1a29 0x1cc16d86b70dee 0x19dc4b288d3018a 0x9543be87710d32))) (q (q (w 0xb54442860101e6 0x4b2012c033005e 0x18206ac03302fe 0xbc01280d50086) (w 0x9601b80330052 0xdc077808100ad 0xcc073803300aa 0x142012cb83004a)) (q (w 0x141444340298a46 0x50427880291112 0x15d4084874304ba 0x26fc1c6804707a2) (w 0x1ad42b7875f0cd6 0x21c2b180050d6e 0xc4c18d8bb30a2a 0x16fc1b085bb0862)))))) (q (q (q (q (q (w 0x190c257895d1a5a 0x38c220860b1ae6 0x25943b989510cee 0x34bc3be86990f96) (w 0xcc3008771128a 0x2d401e8126800b 0xdc01280050066 0x12a425880aa800b)) (q (w 0x1b8c29a852112a2 0x50c3c380ad061a 0x182c05e80c505b2 0xdc01980ff024e) (w 0x412012c0c5000a 0xcfa014c00505b2 0x1cc0d386eb0eae 0xcc3008c490efa))) (q (q (w 0xc470814305b2 0x9401480f701f2 0x220a002c033000a 0x16c28f40258106) (w 0x85c2c140298366 0xce4b688d6805f 0x2bc15781a9065d 0x17e413b84351d12)) (q (w 0x6e002801a806f 0x1252021c5650bc5 0x8fc08f404781ee 0x15e1d584f480a3) (w 0x217202dc1d9142d 0x6bc0e381cb02b2 0xbb4121810c80e7 0x16a2040c0050246)))) (q (q (q (w 0x141a580190366 0x7f406e80568033 0x140c581cf0696 0xc3c888e080af) (w 0x21c415e40838902 0x21e43080830136 0x1f6424481bd0415 0x73c02980ab800a)) (q (w 0x140c58255038e 0x14e04384811102 0x6f421584df0b51 0x15c02840ad800a) (w 0xa440358271039e 0x62c1a581bd0026 0x21d42718013800a 0x21c42f805310ca))) (q (q (w 0x1ac40740518106 0xa3c1d581cf015a 0x62c1a581bd04aa 0x14404a4053800a) (w 0x20e24187de80a3 0x27a043c5a7039d 0xa3a04fc00505da 0x44c47040118022)) (q (w 0x141a58bf508b6 0x18cc09c84811102 0x2b640f884f00a2 0x46002834b0021) (w 0x1ac1d684370489 0x42057c0050316 0x37c205ac0050316 0x14c40e78305045a))))) (q (q (q (q (w 0x140c584c3015e 0x116c2c888d10fb2 0x47a028c051015a 0x73c02b81cb043a) (w 0x62c1a5809f015e 0x120402840af800a 0x1463198481117a 0x22f42c880130fb1)) (q (w 0x2b402884811102 0x2b6002829280a3 0xa5a05ec00505dd 0x1414740c5800a) (w 0x376002834681ab 0x9ba071c0050695 0x1417640e7800a 0x3e6002835081e7))) (q (q (w 0xbca07dc00506bd 0x1409140ff800a 0x416002832c8207 0xdea083c0050249) (w 0x1426f4109800a 0x44e00283a4821b 0x1ab2091c0050755 0x145bf4125800a)) (q (w 0x4d600283c0825f 0xf1a09dc0050785 0x141f0413d800a 0x51600283e88283) (w 0x10620a4c00505cd 0x14215414b800a 0x29e00280a6829b 0x11120aac00505c9)))) (q (q (q (w 0x1402c4159800a 0x586002825e80b3 0x32a0b3c00507f5 0x140de40cb800a) (w 0x5c6002843682d7 0x542066c0050199 0x140b64151800a 0x5e6002818a82db)) (q (w 0x5ba0bdc00509fd 0x14164416f800a 0x626002818882ff 0xff20c1c0050305) (w 0x141ee418b800a 0x5d600281748327 0xfda0cac0050b49 0x140c2419f800a))) (q (q (w 0x176002805c830b 0x1f2018c0050061 0xb740724005800a 0xf545828e6105a2) (w 0x14447b80da80fb 0x234c029876281cb 0x14447d80e5110a 0x12c40f9867e81cb)) (q (w 0x14843c2805f0e3e 0x66c10680e103a6 0x218404081030286 0x5e402888d311ee) (w 0x1d8c165860b060e 0x2fd422d88ff016a 0x554442800101c6 0x23ec02888d30bd6))))))))) (q (q (q (q (q (q (q (q (w 0x20602880e511fa 0x252420180711181 0x73c0e3805f033a 0x27c47f817d060e) (w 0x3a4071817917ea 0x144469848d0fa6 0x1c409c888480e3 0x39447e808111c6)) (q (w 0x732038c05111f6 0x1df462c86eb0a6e 0x20618388610c02 0x203c2a28a310189) (w 0x38c2e785d309ea 0x116404080c8813f 0x3dc16040c580e2 0x39422c80c881cb))) (q (q (w 0x3160388861018a 0x47c2ab801b085d 0x1d9c2fa85031876 0x38c48984d902ce) (w 0x3342d4401b82f2 0x3960a18a82819b 0x214a0aace090b51 0x31403880030102)) (q (w 0x26c4245803a8337 0x3a417b82a5071a 0x189c22e84548077 0x19540a58a60834f) (w 0x139446f41ad82f2 0x3140cd81a7035a 0x1cd433241a780e2 0x9a419e86b10512)))) (q (q (q (w 0x1b6c5bc82a10b72 0x1e0c34787130e52 0x3a468189310dc2 0x6ce0d181a1085a) (w 0x2fe44d882dd0511 0x6de07481d30542 0x2e20dcc1a10cfd 0x1e1402d80c30aa6)) (q (w 0x12b40dc82dd17c6 0x16e413580e9094e 0x74c18281b3036e 0x5440c8405b81d2) (w 0x26c411680b11632 0x137402d82a5135e 0xc1432780e901c6 0x168c48983ff0286))) (q (q (w 0x249c3278005091a 0x117446f891b11de 0x2332002c1790846 0x66c0d38005035a) (w 0x160388861018a 0x1140d58227038d 0x1bcc2d6404584aa 0x21fc32d82550022)) (q (w 0x25440bc8c590ac6 0x115c18c86010ee6 0x2a6a008c071000a 0x18bc62c83ef005e) (w 0x44467402f8c16 0x46038800308ae 0x6ac02284cd15e9 0x196c12a84fd038e))))) (q (q (q (q (w 0x5e400888910036 0x460388459000a 0xc42985dd0049 0x11622e81ac8037) (w 0x7dc46f40c38792 0x6c061804500a6 0x1603880050022 0x4644480010791)) (q (w 0x6e00280c505a9 0x237421680e91681 0x30c6e789248187 0x23b401e892305aa) (w 0x1c400288dd0036 0x14422b886a800b 0x2b9a038c0050037 0x50c19e899b1786))) (q (q (w 0x1bac430860b061a 0x1dc44b289510efa 0x18043b9848b08f2 0x144435845910ee) (w 0x47a061c00510ce 0x59c281880f02a2 0x27c061886f09b2 0x182c24687c700e2)) (q (w 0x1dcc4a880e302f2 0x116443b88670c02 0x14028886b10ea 0x217c029817280e3) (w 0x14433887500e2 0x1c6022887680a7 0x21ac43a805309e2 0x1c2029c051000a)))) (q (q (q (w 0x21ac02988790006 0x16028800510ea 0x1d8a029c45b11f9 0x20444280718026) (w 0x1402888d30b22 0x144460805100a6 0x1f4c009888480a7 0x4a43b8848d04b6)) (q (w 0x234c313804b0c02 0x142c8805311c6 0x2bc0a5404b80a2 0x197424686090fa6) (w 0x189c002859101c6 0x27e0bc805111a6 0x23f404f807108bd 0x142c888d30096))) (q (q (w 0x172025c05300a2 0x115c025405388ae 0x1644700804280bb 0x174462805d000a) (w 0x12c22c805d119a 0x12c002859100a6 0x23a428780248087 0x12c4308333007a)) (q (w 0x117446f40538086 0x4c0fb405d917a 0x189c22a40718b22 0xd5204fc0530086) (w 0xc1c414803b045a 0xd4530865910fe 0x23140a5842d0596 0x117445f88c7016a)))))) (q (q (q (q (q (w 0x174305809f0002 0x218426e817900a6 0xd6021804b000a 0x2de201dc34f11dd) (w 0x10e07480b71362 0x23f2025c12711bd 0x123408e405381de 0x1bac02388930026)) (q (w 0xc02a86010efa 0x4e01a80050b22 0xa2433580630201 0x2de42dc8a5d0d6a) (w 0x251c4a886930542 0x1b8c37281a10346 0x8dc1a189af0dc2 0x322023c15303a6))) (q (q (w 0x144029804b0026 0x4844774013806a 0x4e01a801300ab 0x176001803d11fd) (w 0x26c41c680210cf5 0x16c55b82f701ca 0x246c02180e90286 0x246c43084dd008e)) (q (w 0x233407480710792 0x12c02e88fd000a 0x4c2208051006a 0x31c00c81c48043) (w 0x157c30a810f03fe 0x13d41bc8b130442 0x38c26c8c7b09f2 0x2a8200cc92702f2)))) (q (q (q (w 0x10e14481b9070e 0x6448983050041 0x1c41e4848d07fe 0x110402e88fd119a) (w 0x142c880510026 0xd6a009c0350096 0x5ac0af80850146 0x14446040198ca6)) (q (w 0x8405787628043 0x142c8805111a6 0x1445689f8800b 0x1601a80e30026) (w 0x6a009c00310a5 0x14432401b800a 0x150c43b401b8036 0x14028801b09e2))) (q (q (w 0x1bac3ed82ae800b 0x1804624877d01ae 0x2c40c582cb01ce 0x1400dc1430326) (w 0x142fc801a8043 0x237c22c85128037 0x1cc0b081150036 0x140c5819302f2)) (q (w 0xfc45df80268037 0x1dcc3b886eb12a2 0x19cc247847d0efa 0x1374093860b0c02) (w 0x234444c88d90286 0x9e00280a711ae 0x9c46f80450a25 0x1cc0b081150036))))) (q (q (q (q (w 0xb2c0c9817911ba 0x42a00dc0050316 0x1df41168699002a 0xb2c0bc86010ce6) (w 0x50c0c980b10316 0x1b9c00d4015800a 0x21c0ca4027802a 0x3d40678039005a)) (q (w 0x61c08f82bf01fe 0x9c084845b0a3a 0x39c0c681a90206 0x64c0c58179014e) (w 0x232a013c0050bf2 0x54013892308b6 0x6a40818bd0804f 0x17e40738179031a))) (q (q (w 0x9c22c80050316 0x6a013c0150036 0x6a408187630902 0x5437385ed031a) (w 0x62c07381790036 0x32c2d44015800a 0x140c980e7027a 0x5e403981f7005b)) (q (w 0x9c00a80050316 0x5c403340278036 0x54013804500e6 0x64c0c581790036) (w 0x6a40e34015800a 0x220400dc255020e 0x140c5817911ba 0xb41b44027802a)))) (q (q (q (w 0x17e40c2819f006b 0x9c00a80050316 0x221424080268073 0x140bc818b0036) (w 0x11e00a82d5002a 0x5e4022801b0791 0xe400a80050316 0x17b4491401b808e)) (q (w 0x23b4447803d030a 0x9c01c80470036 0x56002818b002a 0x140cf802d0a25) (w 0x8404188fc8037 0x140cf802d0bf2 0x116c0f140278036 0x5da00dc01b004e))) (q (q (w 0x6a408982ad1a86 0x64c0c5817901ce 0x840644027800a 0x142fc801b08b2) (w 0x1ebc12081c68037 0x5e4469849b0852 0x14a40d4801b11a2 0x17b4025856511be)) (q (w 0x1405388d7004e 0x81c6f34021802a 0x140c5817900ae 0x9c095817a804f) (w 0x8408187d8804f 0x86002818b11a6 0x12c294830b0bf9 0x234444c88d911be))))))) (q (q (q (q (q (q (w 0x1405388d70036 0x860108e55002a 0x6c00280a70045 0x843738021002a) (w 0x21cc0cb80128047 0x540c582cb014e 0xe6011801b000a 0x244c01080f10029)) (q (w 0x6c4778005014e 0x4ac2e440458072 0x5e4073813b02e2 0x16440c582cb0326) (w 0x29c4898143002a 0x249c00d88ef000a 0x8c0fb8039008a 0x117a011c0210036))) (q (q (w 0x16440c9865d004e 0x42400d8335002a 0x1c7200dc0050046 0x1cc016801b08ba) (w 0x62c0bc80210046 0xda4440401b800a 0x17e40cf8185005a 0x8600d80050316)) (q (w 0x6a40e28d4302d9 0x5e44408107047e 0x6c00281930316 0x220c20a88ee8047) (w 0x19429f86e6804f 0x5400280a7004e 0x5601180210036 0xf24059816b17a1)))) (q (q (q (w 0x6c002818b002a 0xd200ac0230042 0x542f6818500e6 0x5e40c5801b0046) (w 0x49459b4005800a 0x31dc03a4007800e 0x5644088d311be 0x2e544df401b8902)) (q (w 0x12a430582d10916 0x1e1c0f8892d0962 0x1bac450830d1a42 0x18043b889650efa) (w 0x209c00a801b1706 0x5600a86e7002a 0x5c42d4818901a9 0x62407e85a88037))) (q (q (w 0x2ac010c19f0306 0x543c88867033e 0x16440b8402391a6 0x67c010805901aa) (w 0x9e3ec816b0c66 0x3002016c0cb0199 0x1e440134035845e 0x149c0174027802a)) (q (w 0x122c4df81690a56 0x2e3413485bd0ee6 0x85c4ad84a90962 0x1dc44b280e1194a) (w 0x1df436d8a9b0632 0x228447980398c02 0x9c011800511ee 0x1f4c01a80588047))))) (q (q (q (q (w 0x61401080d5005a 0x8c43585f9033e 0x9c47988a111ee 0x2342011c005002a) (w 0x560118015082a 0x5600a809511f9 0x8e002848111a9 0x5403f80890029)) (q (w 0x3ac23b8412802b 0x37c0698bbd0992 0x25144b28737090a 0x55c30087710ef6) (w 0x6d430580150936 0x257400a4027812a 0x5438480ba806b 0x5f45968a68808b))) (q (q (w 0xb2c0798103108a 0x59461c404781ce 0x24c1c1825702b6 0x58c09a81af0762) (w 0x5340c1816100de 0x11c08280f9015a 0x1e6c39b84c9080a 0x37400a849b125a)) (q (w 0x143e785ed01ce 0x6a408180ac808f 0xbec09a82ad005a 0x39c06e87cf008e) (w 0x18cc24088bd0bda 0x207c0da848902ae 0x252013c027006a 0x16431940479afa)))) (q (q (q (w 0x9c00a8047012a 0x5a2013c0270272 0x243c24289bf0eb6 0x86429b8b9308ee) (w 0x39a44a8894512ca 0x1dcc3b88d63160a 0x126c5928c010a56 0x11e00285470c16)) (q (w 0x25b4440868911bd 0x39a42918b0880a3 0x14ac3b8800909da 0x164424d84411802) (w 0x540288023012a 0x4243194051804e 0x164432e8051008a 0x8e2022c627004e))) (q (q (w 0x29f4206840b03e2 0x124292857f188a 0x21b40ac800880a3 0x15e002890911aa) (w 0x257402b80470129 0x5401380450b22 0x236402888d6808f 0x126c14d886112da)) (q (w 0x8e01185470c16 0x20cc433804f0f9d 0x401184890902 0x9c0228335008e) (w 0x11c2fd84d7002a 0x31e41758c588047 0x33cc15882fb01ae 0x244d381b10bee)))))) (q (q (q (q (q (w 0x21ac073801511a6 0x9e0028023006a 0x10b43058a1d1109 0x4e4011801511a6) (w 0x9e011802711fa 0x23f201ac52b0011 0x234c01380350122 0x1400a802311e6)) (q (w 0x2394011c457002b 0x9e00288c3000a 0x25740134035900e 0x9c00e886c804f) (w 0x1400a8035110e 0x9c084886c808b 0x11448480150caa 0x4ca013c005120e))) (q (q (w 0x1f44df80458a4e 0x2c145ca83ef0952 0x1cfc18687811cc2 0x1bac5df877112ca) (w 0x1dcc4a884c50efa 0x11e013860b0bfe 0x6641508045056d 0x1df436d80470262)) (q (w 0x1dcc4a884c50e7e 0x25944d083070c16 0x13e01385ff0ee2 0x13a028c0bd081d) (w 0xa6c4308e610a6e 0x11e4017404f860e 0x1dc436d848b12ca 0x218418386010efa)))) (q (q (q (w 0x13c29383bb0536 0x1c358402f804e 0x33ec5e18047172a 0x25943be86eb0286) (w 0x1dcc4a884c50ee2 0x2e0c013860b0bfe 0xcf40604007805e 0x2d4c62c82131786)) (q (w 0x1bac3058143061a 0x25943b989510efa 0x1c29386010ee2 0xe2017c027000f) (w 0xa6c43085e30a6e 0x1441de8a628073 0x189c050865b04aa 0xbc002829b002a))) (q (q (w 0x54030812c808f 0x51a017c047005e 0x196c0af816b048e 0x8b42f2404784aa) (w 0x50c65789a500be 0xab417d82b101ae 0x13e07385f70362 0xbc013800705a9)) (q (w 0xbe01188cc800f 0x15e00a8459000e 0x2b7401bc0370b51 0x119a02cc19f005a) (w 0x1e00a800700ae 0x1c403895d10bd 0x16e403800680af 0x34b202ec95d000d))))) (q (q (q (q (w 0x1dc44b28945063e 0x196c02880070c02 0x189c02b8255002a 0x1dc0474051800a) (w 0x25944a284af1a5e 0x15e00386010ee2 0x34b202fc3611ae5 0x5a402b40618a6e)) (q (w 0x1cfc26a804507e2 0x2594030805f0ee6 0x9c3008771128a 0x1fc410f4045800e) (w 0x12bc696851500ee 0x16ec0b44057800e 0x1dcc0228d7300ae 0x18043b88965128a))) (q (q (w 0x2222022c027000e 0x149c00e84af0a46 0x1dc400a8051008a 0x16c01380070c02) (w 0x237c2168a1c803b 0x9e003801d0c16 0x11c3ef8c6b11bd 0x5400e80271122)) (q (w 0x424432401d800e 0x7432a845d00ba 0x375c46e401d802a 0x7416a801d000e) (w 0x1f5424688d4800f 0x19fc433401d800a 0x358c2b682d105ba 0x292c2ff80bf0eea)))) (q (q (q (w 0x1c2c88b8314d6 0x204002860b10c2 0x19fc45e4027805e 0xc347218b050962) (w 0x2efc3b88965164a 0x254452e877d0dd6 0x182c5b085ff0ee6 0x50c0118005000e)) (q (w 0x3400d40459706 0xb2c16f87df00b2 0x189c0cf830d0f0a 0x182c0a183350b22) (w 0x1400389090a8e 0x442006c027008a 0x116400a402787c6 0x14ac0ea400d801a))) (q (q (w 0x34472800711de 0xb440134045800a 0x4fc30880d9046a 0x149426a8c17066e) (w 0x11400088e70aca 0x2394003860b0a8e 0x14183800d11d2 0x2342013c00d10d2)) (q (w 0x15b416882dd0cfe 0x17fc05f87751ac6 0x182c474889d0a56 0x3447280070a8e) (w 0xb740d24045800a 0xbec3c2813f05a2 0xcdc599819d055a 0x17b42b2852509aa)))))))) (q (q (q (q (q (w 0x151c02288ef0076 0x23a447280070c16 0x50c073829b001a 0x230a006c005004e) (w 0x22f2013c0050046 0x1c29580390046 0x9e0118865004e 0x54017c459005d)) (q (w 0x54013802e8073 0x51424687d4804f 0x61401088d501aa 0x221c00285f9033e) (w 0xbe0028027001a 0x1f3201dc3f50029 0x8406a802d0046 0x1dd4165819f0076))) (q (q (w 0x8bc003852b0a8e 0x151c2958c730bfe 0x2e0c003800d005e 0x52010c039004e) (w 0x119c010800d004a 0x283c006c0150042 0x14ac2ff877112ca 0x21b2010c007006a)) (q (w 0x8e002800d12ba 0x77c0a483d103f1 0x5401e84c3045e 0x1dcc4a8873f1ac6) (w 0x182c3bc876516b6 0x1c295800d0a8e 0x32012c77112ca 0xae4012402780c2)))) (q (q (q (w 0x1dd401080e91c2a 0x25143be86db0a8e 0x1c29585ff0ee2 0x259401384ed001a) (w 0x14ac2ff8771128a 0x3422080070046 0xf446a402190c2 0x8e002800d002a)) (q (w 0x2fc2b2808d10e5 0x1dc44a28965004e 0x151c2958c730bfe 0x5422080070046) (w 0x45a010c021001a 0x8e00680070236 0x13ac388802b0cc5 0x1cfc20880ed1c76))) (q (q (w 0x1e5411b83cd0db6 0x183c09f80d90f3a 0x182c00a84c3060e 0x13542b281bb0a8e) (w 0x340038c17071a 0x21dc4ae800c804b 0x53c54040278042 0x92015c7d716ae)) (q (w 0x3a401580258a4a 0x1c2a3800d060e 0x9601280068057 0x1c46a80f11201) (w 0x14017c00d0002 0x1c8c4b58968806b 0x6c6dc803f0f2e 0x16441658e4b029a))))) (q (q (q (w 0x16d4183860b000e 0x12942558021004a 0x16ca00dc00d0ec2 0x6c3dc80d104d2) (w 0x1d8424584ab094a 0x942da88d71616 0x3422080e9006a 0x37400080070042)) (q (w 0x219c078886e8037 0x34003801b004b 0x6e013800110c2 0x74015817310cd) (w 0x218401380010036 0x27cc22185c08037 0x1d1c3c18789053a 0x765c986110092))) (q (q (w 0x1c25780230091 0x740064023801a 0x1c29285650c16 0x7d449b401d89aa) (w 0x184c246814903e2 0x7421685650afe 0x442a3852509aa 0x54443888b1102)) (w 0x1c305800d0882 0x11800a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,2089081),(2,229),(3,1040496),(4,66527433515093),(6,1040470),(7,77078282346933684381294735),(8,105561639616567),(9,123709420454009),(10,1835135),(11,132506252427473),(12,140202833617053),(13,12214853697),(16,1040505),(17,572013784303329309),(18,8486321998865147551798),(19,16644489343),(20,1108012517093990535),(22,10537312390),(23,136904499519588),(24,140203907670199),(25,1035897740129394743),(27,5152264411579608558181601334313092),(32,3468379734762795900935),(33,17614360247766570382583545565578321952),(37,16644030548),(38,1121520015226888349),(39,127005874921537),(41,136354475262048),(42,136353804173398),(52,8523332621290379026567),(53,13490004103),(54,8301940153461960220805),(69,1107989974220161199),(77,100064014835766),(78,423374102791888915),(82,126452293902438),(92,262474421489161483201370275844),(93,15033958464),(106,12617810068),(109,819721659748982839),(110,2040053),(115,1499315),(120,572019281995948117),(123,8456708203),(125,136901815623844),(129,12685000861),(132,17181909175),(134,12617588869),(140,1441187619047448597),(142,85770363674652),(143,12483674284),(145,15235252388),(149,140200551833772),(151,25389877308237277976117252),(155,53174312759680156719934250060452732960),(160,17114800321),(166,134153036341395),(170,75566055008136734421598340),(183,16845750420),(186,9408960974515474677880),(191,1126004373065261210),(192,77380661425349872177651920),(193,1417381),(196,1351813),(198,9076649365211933098148),(199,140200014872726),(207,14429905031),(215,12282290311),(216,15503646887),(229,11141415048),(233,292766415063351318),(236,15237402456538739040278),(281,108209191577182775024025607),(296,153935990415368),(325,136904298725440),(352,544993833457819703),(379,3210116313280856645670),(380,1148550411634614491),(411,13245334264205454123073),(467,1860039978256965687),(553,8053899348),(565,7220837431825299726623496554782752),(573,1445703312832987143),(607,886461786031288140784654999584),(619,8053899361),(631,56826647007790112698964401252586405894),(651,572004987136622614),(673,136901412257846),(702,175926222970928),(724,9798992004),(776,4685981958111746310204),(782,77378373619194486019907685),(818,1787965337157812228),(843,3514649),(844,3547417),(856,1783483730447679532),(883,136354475212885),(885,3547457),(910,13423050837),(915,9445818464106672947404),(927,3416421),(945,123155772080213),(1004,1278049),(1028,9371914363979785339006),(1036,1080982120351064196),(1051,17047486590),(1072,1491011),(1109,6752310062980900307046),(1110,140204444647649),(1186,3383639),(1273,3383655),(1309,3514711),(1316,1638556),(1344,32643395485580735895830550),(1352,1720444884228038718),(1390,9150553435095270719608),(1413,126458199326803),(1417,9408956494009484279928),(1433,13208364209916567396390),(1455,1396163717603188774),(1469,153937332404243),(1505,175926223003680),(1510,125357547167876),(1512,136349911810133),(1524,1117003217701371920),(1530,140204444647665),(1657,1040435979809603750),(1687,22951977047),(1745,423386198091161620),(1751,13134824936549372452965),(1770,69824827506753),(1783,1445707163271413815),(1787,9371981942711529709673),(1828,153933775552517),(1834,16711950420),(1835,16710893652),(1837,117657878831238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722680 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x3400380f111a9 0x8c3e6401d800a 0x5400e861d02be 0x117432c8033000e) (w 0x400680150022 0x1c0138001004a 0x2f32008c01b001a 0x3c43eb401b800a)) (q (w 0x7600680070f9e 0x237c00380f10019 0x145c00640238042 0xbec15880d711be) (w 0x17dc07381b1055a 0x4401080231226 0x8e002802f0043 0xb2c39f8daf01f5))) (q (q (w 0xbec54886110f2a 0xcdc599819d055a 0x17b407385650a4a 0x1c2a380110042) (w 0x945858dd4804b 0x400684410046 0x3c472a40238042 0x840068007002a)) (q (w 0x134246801c800f 0x8c00388d71112 0x840008011002a 0x1448182c0800f) (w 0x14430890910da 0x368c3708118801b 0x46182849d074e 0x1a3c04e8e49025d)))) (q (q (q (w 0x127400883a71b46 0x26a008c15701d2 0x5600380f701b6 0x762a882dd1501) (w 0x8600384810095 0x23bc010845700a5 0x2332011c007002a 0x12a011c023002a)) (q (w 0x8c00685270012 0x34bc05c4025800e 0x1a5c51d8e4916f6 0x2d7c17b86d90916) (w 0x3a40e9801d0086 0x218400ec3050286 0x21dc011804b1236 0x360038025001a))) (q (q (w 0x17cc07383290115 0xb44048036804b 0x11aa013c007033e 0x199406a86b10596) (w 0x2f0c013801f0312 0x123408e802d16f6 0x27cc0cf8233097e 0x23c437586990e7e)) (q (w 0x243be87730ee2 0x242c6fb860109aa 0x12c001891f1172 0x340a184fd066a) (w 0x63a004c005000e 0x249c0c1818915ba 0x40c06a401f800e 0xae5e88027805a))))) (q (q (q (q (w 0x9402a819f003e 0x3400489270096 0x6bc013401f800e 0x39c0c782b10306) (w 0x72a016c0250be6 0x1ac156812b0306 0x23342f980e7035e 0x1c004800d124e)) (q (w 0x4ac0bf811e805f 0x9c0b780a90306 0xb40178e5b0b52 0x249c22080250206) (w 0x1c00f8009001a 0x1c004804b17a2 0x2c0c4802a803f 0x249c0258025003e))) (q (q (w 0x26003800d0012 0xe9c347804104a1 0x135a005c49d0022 0x37ba006c0150012) (w 0x60431e81370926 0x5c18281430e4e 0x17bc2bc864f05f2 0x3447e89271226)) (q (w 0x54011800910ee 0x13ba008c007000a 0x25140ec848b1a5e 0x3a421686e108f6) (w 0x1a41c98154802f 0x6c0078b130762 0x25c04c807900f6 0x2fa4212815d00da)))) (q (q (q (w 0x15f411682370f76 0x249c48d88cd002e 0x1f7c00688fd1226 0x8c0048453091a) (w 0xc140a180111246 0x36003801510ee 0x432007c0070149 0x39c0c481cb031a)) (q (w 0x3a008c1b10bee 0x3e0068009009e 0x249c01880111031 0x39c48981b11156) (w 0xa472d4011800e 0x442f980d50246 0x33cc493812b0306 0x39c48981b11156))) (q (q (w 0x1c004800f001a 0x33cc0958183031a 0x249c48985f30362 0x2400680e7001e) (w 0x1c4704009800e 0x234c00588d0801b 0x219c45e845d08b6 0x1204005c00910c2)) (q (w 0x242c45688f2801f 0x46003800501ba 0x247c48a801d11e1 0x116c00588610002) (w 0x1c004800f0022 0x23dc00e88e2802b 0x4400a88ad11ea 0x218406e800108b6)))))) (q (q (q (w 0x46004800f0016 0x231c22c801d117d 0x4446088c3118a 0x3c00588610002) (w 0x242a180050012 0x2fd446e4001801e 0x120400480dd001a 0x3ec0a68174800b)) (q (w 0x2406e85fb0206 0x1f64005c001004a 0xcd432e8108801b 0x164400680010012) (w 0x22000c4c3000a 0x22002c0011cae 0x447f88cf08ba 0x11743b1400d800e))) (q (q (w 0x24006800b000a 0x2c002871d0002 0x1c0254001801a 0x4c22b88ce800b) (w 0x1c493802111fe 0x1400186e68013 0x645e8400b8012 0x14001800b1122)) (q (w 0x2ea001c0010012 0xc000828b0002 0xc0a088368003 0x2922002c0070002) (w 0x1422e88cf0032 0x380030002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h20 h28 h36 h44 h46 h58 h59 h62 h64 h79 h92 h106 h108 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3998,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z336,(R Z4068 u106 106),Z336,Z336⟩,(R (R Z1310 u28 28) u58 58),(R u62 (R u46 Z2341 46) 62),Z3372⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4141,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1557,Z2601,Z3661⟩,⟨(R Z906 u20 20),(R Z1760 u106 106),Z2841,Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4017 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),Z2051,(R u62 (R u46 Z3168 46) 62)⟩,⟨⟨(R u1 Z415 1),Z4085,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1364 u28 28) u59 59),(R u15 Z2391 15),Z3491⟩,⟨⟨(R Z719 u110 110),Z4161,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1584,(R Z2645 u116 116),Z3718⟩,⟨Z954,Z1814,Z2887,Z3899⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4034,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1214,Z2170,Z3260⟩,⟨⟨(R u12 Z473 12),(R Z4105 u36 36),(R u12 Z473 12),(R u12 Z473 12)⟩,(R u85 Z1481 85),(R Z2434 u79 79),Z3551⟩,⟨(R u15 (R u12 Z782 12) 15),(R Z1630 u64 64),(R u101 (R u85 Z2745 85) 101),Z3778⟩,⟨Z1016,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3942⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4051,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1235,(R u108 (R (R Z2272 u76 76) u106 106) 108),Z3318⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4123 u106 106),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,(R u62 Z1518 62),Z2548,Z3614⟩,⟨Z823,(R u37 (R u1 Z1677 1) 37),(R Z2804 u126 126),Z3826⟩,⟨(R u85 Z1064 85),(R Z1957 u110 110),(R u121 Z2976 121),Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),Z2020,(R (R Z3100 u92 92) u116 116)⟩,⟨⟨Z372,Z4072,Z372,Z372⟩,Z1322,(R u62 (R u46 Z2345 46) 62),Z3408⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4145,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,(R u15 Z1561 15),Z2613,Z3668⟩,⟨Z923,Z1783,Z2851,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4021 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1170 85),Z2057,Z3231⟩,⟨⟨(R u65 Z443 65),Z4090,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1387,(R u15 Z2398 15),Z3501⟩,⟨(R Z723 u110 110),Z1597,Z2652,Z3724⟩,⟨Z967,(R u108 Z1849 108),Z2905,Z3903⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4038 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1219,(R (R Z2193 u44 44) u59 59),Z3295⟩,⟨⟨Z484,(R Z4109 u36 36),Z484,Z484⟩,Z1496,(R (R Z2460 u44 44) u64 64),Z3564⟩,⟨(R u15 Z786 15),Z1636,Z2766,Z3786⟩,⟨(R Z1038 u116 116),(R u101 (R Z1904 u69 69) 101),(R u121 Z2933 121),Z3946⟩⟩,⟨⟨⟨Z174,Z4055,Z174,Z174⟩,(R u57 Z1248 57),(R u46 (R u37 Z2278 37) 46),Z3323⟩,⟨⟨(R u12 Z522 12),Z4127,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1527,(R Z2562 u58 58),Z3618⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),Z2813,Z3833⟩,⟨(R u85 Z1073 85),(R u37 Z1969 37),(R u121 Z3027 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),(R Z2033 u36 36),(R u57 Z3117 57)⟩,⟨⟨Z391,Z4076,Z391,Z391⟩,(R Z1336 u92 92),(R u46 Z2351 46),Z3433⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4150,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1566,(R Z2620 u59 59),Z3690⟩,⟨Z927,(R Z1788 u36 36),Z2859,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4025 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1191,(R u57 Z2080 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z459,Z4095,Z459,Z459⟩,(R Z1391 u92 92),(R u15 Z2402 15),Z3521⟩,⟨(R u15 Z731 15),(R Z1604 u79 79),(R (R Z2672 u20 20) u36 36),Z3758⟩,⟨Z971,(R Z1867 u116 116),(R Z2910 u116 116),Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4042,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1223,(R u108 Z2201 108),Z3299⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4114 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u62 Z1504 62),(R Z2485 u110 110),Z3570⟩,⟨(R u12 Z790 12),(R Z1653 u92 92),(R u62 Z2771 62),Z3792⟩,⟨(R u21 Z1044 21),(R u46 (R u37 Z1910 37) 46),(R u121 Z2937 121),Z3951⟩⟩,⟨⟨⟨Z186,Z4059,Z186,Z186⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3331⟩,⟨⟨(R u15 Z531 15),Z4132,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1538,(R Z2567 u58 58),Z3633⟩,⟨(R u85 (R u65 Z862 65) 85),Z1730,Z2823,Z3858⟩,⟨(R u21 Z1078 21),(R u37 Z1974 37),(R u121 Z3037 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1144 21),Z2044,(R u121 Z3150 121)⟩,⟨⟨Z405,(R Z4081 u106 106),Z405,Z405⟩,(R Z1340 u92 92),Z2387,Z3439⟩,⟨⟨(R u46 Z684 46),Z4155,(R u46 Z684 46),(R u46 Z684 46)⟩,(R u15 Z1572 15),(R Z2641 u116 116),Z3712⟩,⟨Z932,Z1801,(R Z2880 u64 64),Z3884⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4029 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1203 u20 20),(R Z2112 u106 106),Z3252⟩,⟨⟨Z469,Z4101,Z469,Z469⟩,(R u21 Z1452 21),Z2420,Z3540⟩,⟨(R u15 Z749 15),Z1609,(R u37 (R u21 Z2719 21) 37),Z3763⟩,⟨Z982,(R u101 Z1890 101),(R u57 Z2925 57),Z3913⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1229,(R u108 Z2255 108),Z3309⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4118 u106 106),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,(R u62 Z1513 62),(R u121 Z2516 121),Z3578⟩,⟨Z797,(R Z1657 u92 92),Z2792,Z3816⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u121 Z2943 121),Z3955⟩⟩,⟨⟨⟨Z287,Z4064,Z287,Z287⟩,(R u121 Z1280 121),(R u62 (R u46 Z2335 46) 62),Z3341⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4136,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R Z1550 u126 126),(R Z2591 u116 116),Z3644⟩,⟨Z883,Z1750,Z2837,Z3862⟩,⟨(R u21 Z1085 21),(R u101 Z1987 101),(R u121 Z3041 121),(R Z3994 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3999,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4069,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R Z1311 u28 28) u58 58),(R u46 Z2342 46),Z3375⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z4142,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,Z1558,Z2604,Z3663⟩,⟨Z920,(R Z1763 u106 106),Z2842,Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4018 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),Z2054,(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨Z429,Z4086,Z429,Z429⟩,(R (R Z1365 u28 28) u59 59),(R u15 Z2392 15),Z3495⟩,⟨⟨(R Z720 u110 110),Z4162,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1586,Z2646,Z3719⟩,⟨Z956,Z1817,Z2888,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4035,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1215,Z2181,Z3261⟩,⟨⟨(R u12 Z474 12),(R Z4106 u36 36),(R u12 Z474 12),(R u12 Z474 12)⟩,(R u85 Z1482 85),Z2435,Z3557⟩,⟨(R u15 (R u12 Z783 12) 15),(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3780⟩,⟨Z1027,(R u101 Z1896 101),(R u121 Z2930 121),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4052,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u57 Z1239 57),(R u108 (R (R Z2273 u76 76) u106 106) 108),Z3319⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4124,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,(R u62 Z1519 62),Z2551,Z3615⟩,⟨(R (R Z825 u76 76) u79 79),(R u37 (R u1 Z1678 1) 37),Z2806,Z3827⟩,⟨(R u85 Z1065 85),(R u37 Z1959 37),(R u121 Z2981 121),(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,Z2025,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z375,Z4073,Z375,Z375⟩,Z1331,(R u62 (R u46 Z2346 46) 62),Z3410⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z4147,(R (R (R u12 Z591 12) u28 28) u44 44),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,Z1562,(R Z2615 u59 59),Z3670⟩,⟨Z924,Z1784,Z2855,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4022 u20 20) u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1171 85),Z2058,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4092,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1388 u92 92),Z2399,Z3505⟩,⟨(R u15 Z725 15),(R Z1600 u79 79),Z2658,Z3742⟩,⟨Z968,(R u108 Z1853 108),(R Z2906 u116 116),Z3905⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4039 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1220,(R (R Z2194 u44 44) u59 59),Z3296⟩,⟨⟨Z491,(R Z4110 u36 36),Z491,Z491⟩,Z1500,(R u108 Z2468 108),Z3566⟩,⟨(R u15 Z787 15),Z1640,(R u62 Z2767 62),Z3787⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1906 37),(R u121 Z2934 121),Z3947⟩⟩,⟨⟨⟨Z177,Z4056,Z177,Z177⟩,(R u57 Z1251 57),(R u46 (R u37 Z2281 37) 46),Z3325⟩,⟨⟨(R u15 Z525 15),Z4128,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1529,(R Z2563 u58 58),Z3619⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),Z2814,Z3835⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),(R u121 Z3028 121),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),(R Z2034 u36 36),(R u57 Z3118 57)⟩,⟨⟨Z402,Z4078,Z402,Z402⟩,(R Z1337 u92 92),Z2382,Z3434⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4151,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u15 Z1569 15),Z2636,Z3707⟩,⟨Z928,Z1797,Z2869,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4026 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1196,(R u121 Z2102 121),(R Z3237 u59 59)⟩,⟨⟨(R u12 Z460 12),Z4096,(R u12 Z460 12),(R u12 Z460 12)⟩,(R Z1392 u92 92),Z2411,Z3522⟩,⟨(R u15 Z734 15),(R Z1605 u79 79),Z2700,Z3760⟩,⟨Z972,(R u37 Z1873 37),(R Z2911 u116 116),Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4043,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1225,(R u108 Z2205 108),Z3300⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4115 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u62 Z1507 62),Z2488,Z3572⟩,⟨(R u12 Z794 12),(R Z1654 u92 92),(R u62 Z2773 62),Z3794⟩,⟨(R u21 Z1048 21),(R u37 Z1911 37),(R u121 Z2938 121),Z3952⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4060,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u121 Z1271 121),(R Z2325 u110 110),Z3333⟩,⟨⟨Z532,Z4133,Z532,Z532⟩,Z1540,(R Z2588 u116 116),Z3635⟩,⟨(R u85 (R u65 Z868 65) 85),Z1732,Z2824,Z3859⟩,⟨(R u21 Z1080 21),Z1983,(R u121 Z3038 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1154,Z2045,(R Z3155 u126 126)⟩,⟨⟨Z406,(R Z4082 u106 106),Z406,Z406⟩,Z1341,Z2388,Z3465⟩,⟨⟨(R u46 Z687 46),Z4156,(R u46 Z687 46),(R u46 Z687 46)⟩,(R u15 Z1573 15),(R Z2642 u116 116),Z3713⟩,⟨Z934,Z1808,(R Z2881 u64 64),Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4030 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1204 u20 20),(R u46 Z2122 46),Z3257⟩,⟨⟨(R u12 Z470 12),Z4102,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u21 Z1456 21),Z2425,Z3545⟩,⟨Z777,Z1614,(R u37 (R u21 Z2720 21) 37),Z3764⟩,⟨Z983,(R u101 Z1891 101),(R u57 Z2926 57),Z3915⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1230,(R u108 Z2257 108),Z3310⟩,⟨⟨(R u12 Z515 12),(R Z4119 u106 106),(R u12 Z515 12),(R u12 Z515 12)⟩,Z1514,Z2537,Z3579⟩,⟨Z817,(R Z1658 u92 92),Z2795,Z3820⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),(R u121 Z2944 121),Z3956⟩⟩,⟨⟨⟨Z288,Z4065,Z288,Z288⟩,Z1288,(R u46 Z2336 46),Z3351⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4137,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,Z1553,(R Z2593 u116 116),Z3645⟩,⟨Z901,Z1751,Z2838,Z3863⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),Z3052,(R Z3995 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4000,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1109 85),Z2011,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z353,Z4070,Z353,Z353⟩,(R (R Z1312 u28 28) u58 58),(R u62 (R u46 Z2343 46) 62),Z3395⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z4143,(R (R (R u12 Z588 12) u28 28) u44 44),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,(R u15 Z1559 15),Z2606,Z3665⟩,⟨Z921,Z1765,Z2849,Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4019 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1167 85),Z2055,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4087,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1366 u28 28) u59 59),Z2394,Z3496⟩,⟨⟨(R Z721 u110 110),Z4164,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1588,Z2648,Z3721⟩,⟨(R Z957 u20 20),(R u108 Z1846 108),Z2894,Z3901⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4036,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1216,Z2188,Z3262⟩,⟨⟨(R u12 Z475 12),(R Z4107 u36 36),(R u12 Z475 12),(R u12 Z475 12)⟩,(R u85 Z1487 85),(R u46 Z2439 46),Z3559⟩,⟨(R u15 (R u12 Z784 12) 15),(R (R Z1632 u28 28) u64 64),Z2753,Z3783⟩,⟨(R Z1036 u92 92),(R u101 Z1898 101),(R u121 Z2931 121),Z3944⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4053 u36 36),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u57 Z1242 57),(R u108 (R (R Z2275 u76 76) u106 106) 108),Z3321⟩,⟨⟨(R u12 Z520 12),Z4125,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u62 Z1520 62),Z2557,Z3616⟩,⟨(R (R Z828 u76 76) u79 79),(R u101 (R u65 Z1692 65) 101),Z2811,Z3829⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),(R (R Z2998 u106 106) u126 126),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,Z2031,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z376,Z4074,Z376,Z376⟩,Z1334,(R u62 (R u46 Z2348 46) 62),Z3417⟩,⟨⟨Z650,Z4148,Z650,Z650⟩,(R u15 Z1563 15),(R Z2616 u59 59),Z3680⟩,⟨Z925,Z1785,Z2856,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4023 u20 20) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1182,(R u57 Z2067 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4093,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1389 u92 92),(R u15 Z2400 15),Z3517⟩,⟨(R u15 Z727 15),(R Z1602 u79 79),(R (R Z2670 u20 20) u36 36),Z3749⟩,⟨Z969,(R u108 Z1859 108),(R Z2907 u116 116),(R Z3906 u36 36)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1221,(R (R Z2195 u44 44) u59 59),Z3297⟩,⟨⟨Z502,(R Z4111 u36 36),Z502,Z502⟩,Z1501,(R u108 Z2479 108),Z3568⟩,⟨(R u12 Z788 12),Z1641,(R u62 Z2768 62),Z3789⟩,⟨(R (R Z1040 u92 92) u116 116),(R u46 (R u37 Z1907 37) 46),(R u121 Z2935 121),(R Z3949 u36 36)⟩⟩,⟨⟨⟨Z180,Z4057,Z180,Z180⟩,Z1256,(R u46 (R u37 Z2284 37) 46),Z3327⟩,⟨⟨Z528,Z4129,Z528,Z528⟩,Z1532,(R Z2565 u58 58),Z3620⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,Z2815,Z3837⟩,⟨Z1076,(R u37 Z1971 37),(R u121 Z3029 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1140 21),Z2042,(R u121 Z3143 121)⟩,⟨⟨Z403,(R Z4079 u36 36),Z403,Z403⟩,(R Z1338 u92 92),Z2383,Z3436⟩,⟨⟨Z671,Z4153,Z671,Z671⟩,(R u15 Z1570 15),Z2639,Z3708⟩,⟨Z929,Z1799,Z2875,Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4027 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1197,(R u121 Z2106 121),Z3246⟩,⟨⟨(R u12 Z462 12),Z4097,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1393,Z2414,Z3524⟩,⟨(R u15 Z743 15),Z1606,(R u37 (R u21 Z2710 21) 37),Z3761⟩,⟨Z980,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z3911⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4044,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1226,Z2222,Z3307⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4116 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R u62 Z1510 62),(R u57 Z2490 57),Z3574⟩,⟨(R u12 Z795 12),(R Z1655 u92 92),Z2776,Z3795⟩,⟨(R u21 Z1052 21),(R u46 (R u37 Z1913 37) 46),(R u121 Z2939 121),Z3953⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4061,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u121 Z1274 121),(R u46 Z2330 46),Z3337⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,Z1543,(R Z2589 u116 116),Z3639⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1734 u36 36),Z2829,Z3860⟩,⟨(R u21 Z1081 21),(R u101 Z1985 101),(R u121 Z3039 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4015,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1156 85),Z2048,(R u62 (R u46 Z3166 46) 62)⟩,⟨⟨(R u1 Z411 1),Z4083,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1352,(R u15 Z2389 15),Z3467⟩,⟨⟨(R u46 Z690 46),Z4157,(R u46 Z690 46),(R u46 Z690 46)⟩,Z1580,(R Z2643 u116 116),Z3715⟩,⟨Z936,Z1811,(R Z2884 u64 64),Z3886⟩⟩,⟨⟨⟨Z87,(R Z4031 u20 20),Z87,Z87⟩,(R Z1205 u20 20),(R u46 Z2135 46),Z3258⟩,⟨⟨(R u12 Z471 12),(R (R Z4103 u36 36) u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,(R u21 Z1462 21),Z2429,Z3546⟩,⟨(R u15 (R u12 Z778 12) 15),(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3769⟩,⟨Z985,(R u101 Z1892 101),(R u57 Z2927 57),Z3917⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1231,(R u108 Z2266 108),(R Z3314 u126 126)⟩,⟨⟨(R u12 Z516 12),(R Z4120 u106 106),(R u12 Z516 12),(R u12 Z516 12)⟩,(R u62 Z1515 62),Z2541,Z3598⟩,⟨Z818,(R u37 (R u1 Z1666 1) 37),Z2798,Z3823⟩,⟨(R u85 Z1061 85),(R u101 Z1938 101),(R u121 Z2945 121),Z3957⟩⟩,⟨⟨⟨Z293,Z4066,Z293,Z293⟩,Z1293,(R u62 (R u46 Z2339 46) 62),Z3353⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4138,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,Z1554,Z2594,Z3649⟩,⟨Z903,Z1754,Z2839,Z3864⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z3996 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4001,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1111 85),Z2019,(R u108 Z3090 108)⟩,⟨⟨Z360,Z4071,Z360,Z360⟩,(R (R Z1314 u28 28) u58 58),(R u46 Z2344 46),Z3399⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4144,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1560,Z2610,Z3666⟩,⟨Z922,Z1782,Z2850,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4020 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1168 85),Z2056,Z3211⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1384,(R u15 Z2395 15),Z3500⟩,⟨⟨(R Z722 u110 110),Z4166,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1592,Z2649,Z3722⟩,⟨(R Z959 u20 20),Z1848,Z2900,Z3902⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4037,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1217,(R (R Z2191 u44 44) u59 59),Z3263⟩,⟨⟨Z479,(R Z4108 u36 36),Z479,Z479⟩,(R u85 Z1488 85),(R u46 Z2450 46),Z3563⟩,⟨(R u15 Z785 15),Z1634,(R u62 Z2764 62),Z3784⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1901 101),(R u121 Z2932 121),Z3945⟩⟩,⟨⟨⟨Z173,(R Z4054 u106 106),Z173,Z173⟩,(R u57 Z1245 57),Z2276,Z3322⟩,⟨⟨(R u12 Z521 12),Z4126,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1521,Z2560,Z3617⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),Z2812,Z3830⟩,⟨(R u85 Z1068 85),(R u37 Z1961 37),(R u121 Z3026 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1130 21),(R Z2032 u36 36),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z378,Z4075,Z378,Z378⟩,(R Z1335 u92 92),(R u62 (R u46 Z2349 46) 62),Z3432⟩,⟨⟨Z651,Z4149,Z651,Z651⟩,(R u15 Z1565 15),(R Z2618 u59 59),Z3689⟩,⟨Z926,(R Z1787 u36 36),Z2858,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4024 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1190,(R u57 Z2076 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z455,Z4094,Z455,Z455⟩,(R Z1390 u92 92),(R u15 Z2401 15),Z3519⟩,⟨(R u15 Z730 15),(R Z1603 u79 79),(R (R Z2671 u20 20) u36 36),Z3756⟩,⟨Z970,(R u108 Z1862 108),(R Z2908 u116 116),(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4041,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1222,(R u108 Z2200 108),Z3298⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4113 u36 36),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1503,(R u108 Z2480 108),Z3569⟩,⟨(R u12 Z789 12),Z1642,(R u62 Z2770 62),Z3791⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1908 37),(R u121 Z2936 121),(R Z3950 u106 106)⟩⟩,⟨⟨⟨Z183,Z4058,Z183,Z183⟩,(R u121 Z1265 121),(R u37 Z2290 37),Z3328⟩,⟨⟨(R u15 Z530 15),Z4130,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1537,(R Z2566 u58 58),Z3632⟩,⟨(R u21 (R u1 Z849 1) 21),Z1729,Z2816,Z3854⟩,⟨(R u21 Z1077 21),(R u37 Z1972 37),(R u121 Z3036 121),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1142 21),Z2043,(R u121 Z3144 121)⟩,⟨⟨Z404,(R Z4080 u36 36),Z404,Z404⟩,Z1339,Z2385,Z3437⟩,⟨⟨(R u46 Z681 46),Z4154,(R u46 Z681 46),(R u46 Z681 46)⟩,Z1571,Z2640,Z3710⟩,⟨Z930,Z1800,Z2878,Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4028 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1202,(R u121 Z2109 121),Z3251⟩,⟨⟨(R u12 Z463 12),Z4098,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u21 Z1449 21),Z2416,Z3525⟩,⟨(R u15 Z747 15),Z1608,(R u37 (R u21 Z2716 21) 37),Z3762⟩,⟨Z981,(R u101 Z1889 101),(R u57 Z2924 57),Z3912⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1227,(R u108 Z2254 108),Z3308⟩,⟨⟨Z512,(R Z4117 u106 106),Z512,Z512⟩,Z1511,Z2511,Z3575⟩,⟨(R u12 Z796 12),Z1656,Z2791,Z3810⟩,⟨(R u21 Z1057 21),(R u101 Z1932 101),(R u121 Z2941 121),Z3954⟩⟩,⟨⟨⟨Z284,Z4062,Z284,Z284⟩,(R u121 Z1277 121),(R u62 (R u46 Z2332 46) 62),Z3339⟩,⟨⟨Z558,Z4135,Z558,Z558⟩,(R Z1548 u126 126),(R Z2590 u116 116),Z3641⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1735 u36 36),Z2830,Z3861⟩,⟨(R u21 Z1083 21),(R u101 Z1986 101),(R u121 Z3040 121),(R Z3993 u36 36)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4016,Z35,Z35⟩,(R u85 Z1157 85),Z2049,(R u62 Z3167 62)⟩,⟨⟨(R u1 Z414 1),Z4084,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1363 u28 28) u59 59),Z2390,Z3488⟩,⟨⟨Z718,Z4160,Z718,Z718⟩,Z1583,(R Z2644 u116 116),Z3716⟩,⟨Z953,Z1813,(R Z2885 u64 64),Z3898⟩⟩,⟨⟨⟨Z88,(R Z4033 u20 20),Z88,Z88⟩,Z1213,(R (R Z2141 u44 44) u58 58),Z3259⟩,⟨⟨(R u12 Z472 12),(R Z4104 u36 36),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u85 Z1475 85),(R Z2430 u79 79),Z3550⟩,⟨(R u15 Z780 15),(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3776⟩,⟨Z988,(R u101 Z1894 101),(R u57 Z2928 57),Z3941⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,Z1232,(R u108 (R (R Z2271 u76 76) u106 106) 108),Z3317⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4121 u106 106),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,(R u62 Z1516 62),Z2547,Z3613⟩,⟨Z819,(R u37 (R u1 Z1672 1) 37),(R Z2803 u126 126),Z3825⟩,⟨(R u85 Z1062 85),(R u101 Z1941 101),(R u121 Z2974 121),Z3958⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z4067 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1296,(R u46 Z2340 46),Z3359⟩,⟨⟨(R u12 Z566 12),Z4140,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u15 Z1556 15),Z2600,Z3651⟩,⟨(R Z904 u20 20),Z1757,Z2840,Z3866⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

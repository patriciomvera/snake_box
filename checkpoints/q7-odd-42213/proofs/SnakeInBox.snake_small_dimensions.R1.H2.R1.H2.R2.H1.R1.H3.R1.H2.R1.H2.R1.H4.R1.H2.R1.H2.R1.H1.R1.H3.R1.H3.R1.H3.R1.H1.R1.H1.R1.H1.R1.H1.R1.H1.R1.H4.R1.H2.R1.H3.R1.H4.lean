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
private def s2721405 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125357211287616) (lf 57349) (lf 57349)) (lf 4228243495) (lf 132506252353743) (lf 141304358969585)) (node (node (lf 918828891648401540) (lf 16644923512) (lf 918828891648401540) (lf 918828891648401540)) (lf 9002857884217955877012) (lf 69825364451415) (lf 3424565)) (node (lf 153933775552520) (lf 8523341879) (lf 909419) (lf 3441009)) (node (lf 125906229436549) (lf 127008023044231) (lf 2007267) (lf 1335363))) (node (node (node (lf 1409359877) (lf 15436636262) (lf 1409359877) (lf 1409359877)) (lf 62126769446957) (lf 14430134419) (lf 3227907)) (node (lf 1812111379) (lf 4228358203) (lf 1144036915530088654) (lf 3178821)) (node (lf 6375858199) (lf 35738356162593) (lf 130307497500845) (lf 3391869)) (node (lf 127005875364007) (lf 1925325) (lf 16712114357) (lf 16107462768))) (node (node (node (lf 1543577607) (lf 16107765872) (lf 1543577607) (lf 1543577607)) (lf 106114751733905) (lf 1843415) (lf 3277077)) (node (lf 10182836931262867980292) (lf 35738221977645) (lf 13134568224772871192612) (lf 3277139)) (node (lf 6509830173) (lf 1597507) (lf 132507192058031) (lf 13422952464)) (node (lf 876591) (lf 15906480325) (lf 25233924200) (lf 16107503728))) (node (node (node (lf 13356032135) (lf 136354475212896) (lf 13356032135) (lf 13356032135)) (lf 12282388627) (lf 794715) (lf 3227943)) (node (lf 3691175943) (lf 864795044787617948) (lf 131407143526599) (lf 3375461)) (node (lf 1368227) (lf 15369609413) (lf 132507192107185) (lf 125354795368476)) (node (lf 4094009381) (lf 14966989007) (lf 892989) (lf 12214362166)))) (node (node (node (node (lf 9518817198302440767492) (lf 131954281152576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 123709085524113) (lf 141304358904001)) (node (node (lf 44531361898505) (lf 139654083887216) (lf 44531361898505) (lf 44531361898505)) (lf 1396149973036711958) (lf 6376054863) (lf 3424567)) (node (lf 119859250946194) (lf 140200686117051) (lf 1958123) (lf 3391859)) (node (lf 1368103) (lf 13490512069) (lf 2023651) (lf 14362001443))) (node (node (node (lf 4630683653) (lf 16107044931) (lf 4630683653) (lf 4630683653)) (lf 11216124835161333678124) (lf 1613973) (lf 3318163)) (node (lf 14161191059) (lf 12819341499) (lf 1585320401457250336) (lf 3227975)) (node (lf 1318945) (lf 1441187618913386528) (lf 69826572574823) (lf 3359103)) (node (lf 8486322024707295297670) (lf 1794243) (lf 17114800375) (lf 17046986878))) (node (node (node (lf 2617434119) (lf 125358687682646) (lf 2617434119) (lf 2617434119)) (lf 8855234388183685070992) (lf 16711950551) (lf 3424537)) (node (lf 99516339626117) (lf 4362575901) (lf 1062975421309026468) (lf 3473751)) (node (lf 6510092321) (lf 811075) (lf 140203773452463) (lf 131951059927056)) (node (lf 1417379) (lf 1695823) (lf 140754200477940) (lf 105565196386356))) (node (node (node (lf 1188959098322862084) (lf 15772450916) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 33538661720085) (lf 794653) (lf 3195179)) (node (lf 47832446984211) (lf 69823350956091) (lf 1108016365720846534) (lf 3539301)) (node (lf 55528894341157) (lf 1630279) (lf 1085498367919390896) (lf 131951865233436)) (node (lf 12685025453) (lf 16040714439) (lf 1720444884832075870) (lf 123157516910646)))) (node (node (node (node (lf 1597573) (lf 1638595) (lf 1597573) (lf 1597573)) (lf 11745419407) (lf 8855446076609906966672) (lf 141303419248833)) (node (lf 6493974569610265067656) (lf 105015642742935) (lf 140202833862871) (lf 3211583)) (node (lf 88521223397525) (lf 140200551866551) (lf 7584194661) (lf 3424633)) (node (lf 10846928735012479320070) (lf 14027399305) (lf 2056403) (lf 15301640227))) (node (node (node (lf 13221568645) (lf 17046683715) (lf 13221568645) (lf 13221568645)) (lf 106114751783057) (lf 1540282755446358086) (lf 3449251)) (node (lf 12013756563) (lf 12550824091) (lf 15504023779) (lf 3195211)) (node (lf 270353) (lf 141300197744817) (lf 69826572574767) (lf 3473791)) (node (lf 96768366002340) (lf 5436448837) (lf 17114783975) (lf 1376323))) (node (node (node (lf 10134560903) (lf 131955757547606) (lf 10134560903) (lf 10134560903)) (lf 3557187603) (lf 2040009) (lf 3326235)) (node (lf 810733704834072708) (lf 95507501207548606221221916) (lf 1892455) (lf 3318163)) (node (lf 123708011454609) (lf 1859779) (lf 1974385) (lf 10940022812)) (node (lf 1925295) (lf 5436465167) (lf 1007675) (lf 117659824472116))) (node (node (node (lf 110512261111941) (lf 15435915366) (lf 110512261111941) (lf 110512261111941)) (lf 11363464594523139899412) (lf 53332690034775) (lf 3326251)) (node (lf 118209782145171) (lf 4362592303) (lf 1108016365720617126) (lf 3457383)) (node (lf 99517413531813) (lf 12027664488512300269574) (lf 1007699) (lf 1376419)) (node (lf 15906218149) (lf 1712209) (lf 141304358887615) (lf 15772074038)))) (node (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 12470404365078690807826) (lf 1157561459784024256)) (node (lf 7674638256168252850312) (lf 1107989974220161174) (lf 9371954918371161194702) (lf 3440961)) (node (lf 846764701413179532) (lf 1144019321196298414) (lf 7315693613) (lf 3539321)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 1728691) (lf 1925155))) (node (node (node (lf 13221798021) (lf 15302459492) (lf 13221798021) (lf 13221798021)) (lf 132503030833321) (lf 14967038151) (lf 3178761)) (node (lf 3556941843) (lf 35738222026781) (lf 59930430971973) (lf 3342667)) (node (lf 6509830161) (lf 1153027620231151776) (lf 110620845065368920025317422) (lf 9663963152)) (node (lf 96768365985928) (lf 7315497029) (lf 16577781943) (lf 15033761888))) (node (node (node (lf 11208351879) (lf 126458870415456) (lf 11208351879) (lf 11208351879)) (lf 12282405043) (lf 745555) (lf 3195173)) (node (lf 5838659603) (lf 106115557138605) (lf 13208364209916567371846) (lf 3473761)) (node (lf 319523) (lf 125907840344261) (lf 13577312605488510992432) (lf 13087506460)) (node (lf 1417261) (lf 7449862223) (lf 17114816699) (lf 15772057652))) (node (node (node (lf 86321394720901) (lf 139653412798566) (lf 86321394720901) (lf 86321394720901)) (lf 846776247694688404) (lf 6510338135) (lf 3326257)) (node (lf 2214780937) (lf 69823216705591) (lf 66528037642343) (lf 3285391)) (node (lf 125906229469349) (lf 127008023060679) (lf 679987) (lf 12215148598)) (node (lf 1433647) (lf 62128917192721) (lf 9445881521099733975230) (lf 13087801408))))) (node (node (node (node (node (lf 155655) (lf 126456722931776) (lf 155655) (lf 155655)) (lf 7449468967) (lf 132505178579145) (lf 141304358969569)) (node (node (lf 1171471) (lf 17046683755) (lf 1171471) (lf 1171471)) (lf 1098981675319459988) (lf 6376087639) (lf 3506485)) (node (lf 153933775536136) (lf 8523341871) (lf 876643) (lf 3457393)) (node (lf 6641602578041397330052) (lf 7896134315035445444742) (lf 2007251) (lf 1597603))) (node (node (node (lf 2483101701) (lf 1925187) (lf 2483101701) (lf 2483101701)) (lf 62125695672337) (lf 14698569875) (lf 3252619)) (node (lf 5570207763) (lf 4094124083) (lf 1843297) (lf 3227973)) (node (lf 10551960966120767406094) (lf 1441187619047702576) (lf 1080994218401956012) (lf 3416479)) (node (lf 127005875298439) (lf 1695939) (lf 2007269) (lf 16643981347))) (node (node (node (lf 2617319431) (lf 16644636792) (lf 2617319431) (lf 2617319431)) (lf 132504104607913) (lf 1761481) (lf 3293461)) (node (lf 99516339626131) (lf 4362575925) (lf 13134568226422339960868) (lf 3359063)) (node (lf 53330676293661) (lf 565315) (lf 140203907735759) (lf 117657408552976)) (node (lf 876603) (lf 13758931085) (lf 3080313) (lf 16644374648))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 6863008549520194945170) (lf 745501) (lf 3309863)) (node (lf 5838659591) (lf 1564735) (lf 127008828350631) (lf 3391845)) (node (lf 1466531) (lf 125907840311429) (lf 141303419363505) (lf 126454307012636)) (node (lf 7315234853) (lf 16040730831) (lf 208915397443644) (lf 13087719478)))) (node (node (node (node (lf 1106053) (lf 136352327729216) (lf 1106053) (lf 1106053)) (lf 11879702671) (lf 132505178546321) (lf 141304358772929)) (node (node (lf 44533509398537) (lf 139654620758136) (lf 44533509398537) (lf 44533509398537)) (lf 1396146124410372118) (lf 8523604055) (lf 3506487)) (node (lf 2214830101) (lf 106115691372719) (lf 1925347) (lf 3252619)) (node (lf 30239724199943) (lf 110514274869385) (lf 2023635) (lf 14362632278))) (node (node (node (lf 4630814725) (lf 16107724912) (lf 4630814725) (lf 4630814725)) (lf 11216124826914795126800) (lf 134154513055892) (lf 3326211)) (node (lf 10403111059) (lf 16845873339) (lf 15101206689) (lf 3293511)) (node (lf 270365) (lf 106115691421873) (lf 62129856897103) (lf 3383707)) (node (lf 97318121824421) (lf 1925339) (lf 16712130791) (lf 12080971828))) (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 16711868617) (lf 3490073)) (node (lf 10537312389) (lf 4094074925) (lf 1099004218327990436) (lf 3490135)) (node (lf 53330676293649) (lf 1614019) (lf 131407143362735) (lf 136349106503696)) (node (lf 1532077) (lf 5436465223) (lf 2056315) (lf 12080144436))) (node (node (node (lf 92918464454791) (lf 131956697071716) (lf 92918464454791) (lf 92918464454791)) (lf 1387141674136125476) (lf 630813) (lf 3244331)) (node (lf 5838659591) (lf 35738356211759) (lf 1108016365720846502) (lf 3359079)) (node (lf 55528894275589) (lf 56630687948871) (lf 1153054011731607728) (lf 136349911810076)) (node (lf 15906250925) (lf 16040845519) (lf 1720444884832075838) (lf 125356540198966)))) (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 1728595) (lf 1157564758855909600)) (node (lf 7674566190327676371080) (lf 135801968320663) (lf 140202833862863) (lf 3350935)) (node (lf 103914654638229) (lf 140200551833775) (lf 7584194637) (lf 3449251)) (node (lf 10847144907794593103878) (lf 936859236700815496) (lf 2056371) (lf 15302156388))) (node (node (node (lf 11074117765) (lf 17047249022) (lf 11074117765) (lf 11074117765)) (lf 132504104607919) (lf 1540282755446358038) (lf 3514795)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 8634112179769926238370) (lf 3244363)) (node (lf 532513) (lf 141300197744801) (lf 69826438291535) (lf 3506559)) (node (lf 792726454291169416) (lf 663629) (lf 17114783959) (lf 1597608))) (node (node (node (lf 11208302727) (lf 136353804124246) (lf 11208302727) (lf 11208302727)) (lf 3959873587) (lf 16711950537) (lf 3490079)) (node (lf 1237015) (lf 106115557187765) (lf 57731273252903) (lf 3375457)) (node (lf 123156108116112) (lf 1613893) (lf 62129722695761) (lf 11275567132)) (node (lf 1532067) (lf 6375989319) (lf 8523833435) (lf 123157382692916))) (node (node (node (lf 110512261177481) (lf 15772467302) (lf 110512261177481) (lf 110512261177481)) (lf 1387141674136010772) (lf 69825498701915) (lf 3178801)) (node (lf 118209782145159) (lf 69823350956079) (lf 9076870067985174806694) (lf 3178861)) (node (lf 95119098552453) (lf 12027736546106338197510) (lf 1007667) (lf 12080021539)) (node (lf 15906349229) (lf 62128917192783) (lf 140204578824383) (lf 131953610063926)))) (node (node (node (node (lf 1597587) (lf 15301640259) (lf 1597587) (lf 1597587)) (lf 35737416622097) (lf 1761491) (lf 3162371)) (node (lf 7674638256168252833928) (lf 1107986125593821334) (lf 1008928926708973774) (lf 3506497)) (node (lf 4228128791) (lf 1581121) (lf 110016382146554406048989228) (lf 3187075)) (node (lf 100616656707719) (lf 1695949) (lf 9224480056518695862450) (lf 1335403))) (node (node (node (lf 7231862348606289805445) (lf 15436677222) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751766673) (lf 14967038103) (lf 3227913)) (node (lf 1946329093) (lf 4362575931) (lf 13134568226422340206660) (lf 3359055)) (node (lf 6510092321) (lf 9445602264933595480224) (lf 110621361578709332567638062) (lf 10939924496)) (node (lf 385069) (lf 893005) (lf 16577650871) (lf 15302197348))) (node (node (node (lf 13355835527) (lf 15033262176) (lf 13355835527) (lf 13355835527)) (lf 12550840499) (lf 1007707) (lf 3227941)) (node (lf 188423) (lf 106115557138589) (lf 13208364209916567371814) (lf 3490145)) (node (lf 417827) (lf 15369576645) (lf 13577312605488242360368) (lf 13423050780)) (node (lf 3288703013) (lf 7449731087) (lf 1144052309766652090) (lf 136351522422836))) (node (node (node (lf 95118293082253) (lf 16107044971) (lf 95118293082253) (lf 95118293082253)) (lf 1098981675319574692) (lf 69825498701903) (lf 3227955)) (node (lf 1261025489326342152) (lf 8523341883) (lf 66528037642341) (lf 3309935)) (node (lf 125905424130181) (lf 127007083520135) (lf 1666398938913718322) (lf 12885426211)) (node (lf 3288719399) (lf 12396644407632502292496) (lf 9445881521099197104318) (lf 13423345728))))) (node (node (node (node (node (lf 548871) (lf 12885778496) (lf 548871) (lf 548871)) (lf 7449600047) (lf 132506252353741) (lf 141304358969537)) (node (node (lf 113261375774854) (lf 17047576702) (lf 113261375774854) (lf 113261375774854)) (lf 1499191) (lf 8523604059) (lf 3522869)) (node (lf 1269787) (lf 96114251527134608856891438) (lf 1007723) (lf 3482023)) (node (lf 8412490009117514285188) (lf 8486430125394151096454) (lf 2007219) (lf 1638435))) (node (node (node (lf 4630585349) (lf 1597547) (lf 4630585349) (lf 4630585349)) (lf 62126769446929) (lf 1728661) (lf 3260675)) (node (lf 10134659219) (lf 4228341811) (lf 6510338081) (lf 3342661)) (node (lf 10551960982613844508694) (lf 1441187619047702560) (lf 1067481769849749676) (lf 3441021)) (node (lf 6715398561535624495238) (lf 1794255) (lf 16443547829) (lf 16644333688))) (node (node (node (lf 4764803079) (lf 17047289982) (lf 4764803079) (lf 4764803079)) (lf 132503030800529) (lf 2040023) (lf 3375385)) (node (lf 10537312403) (lf 35738221912093) (lf 1099008066820260036) (lf 3408215)) (node (lf 4362346513) (lf 581699) (lf 140203907735727) (lf 123154966773776)) (node (lf 10994736881380318609442) (lf 15906480269) (lf 25233924200) (lf 17047027838))) (node (node (node (lf 1140924423) (lf 126459138850916) (lf 1140924423) (lf 1140924423)) (lf 1482805) (lf 794701) (lf 3326247)) (node (lf 5838921751) (lf 35738356244535) (lf 131407143297191) (lf 3457381)) (node (lf 1859747) (lf 15369543813) (lf 132507057660081) (lf 10469859356)) (node (lf 7315365933) (lf 14027448463) (lf 2089087) (lf 13423263798)))) (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 8855446076609906966728) (lf 141303956250849)) (node (lf 82209907429028706310520840) (lf 1396149973036613654) (lf 8523604047) (lf 3522871)) (node (lf 4093911069) (lf 140200686117047) (lf 2056427) (lf 3375481)) (node (lf 56628540203047) (lf 13490512009) (lf 2023603) (lf 15033172003))) (node (node (node (lf 10000343173) (lf 16643981379) (lf 10000343173) (lf 10000343173)) (lf 106114751783081) (lf 1761367) (lf 3350935)) (node (lf 12013723795) (lf 12819325083) (lf 1153045214564843680) (lf 3342663)) (node (lf 4362346525) (lf 141300197744829) (lf 62129856897071) (lf 3408255)) (node (lf 97318121808009) (lf 1053962173398220994) (lf 16712130775) (lf 12215189558))) (node (node (node (lf 4765048839) (lf 14362173526) (lf 4765048839) (lf 4765048839)) (lf 3691421747) (lf 1843401) (lf 3522841)) (node (lf 12147990677) (lf 4094074909) (lf 9003074083391570215076) (lf 3539287)) (node (lf 106113677893777) (lf 1630403) (lf 8855513644349823500462) (lf 139647641436176)) (node (lf 1925293) (lf 6376005711) (lf 1040507) (lf 13087703092))) (node (node (node (lf 110512261111943) (lf 136354743648356) (lf 110512261111943) (lf 110512261111943)) (lf 1387141674136125460) (lf 1567305452923486236) (lf 3260715)) (node (lf 5838921751) (lf 4362592311) (lf 1071983720075411622) (lf 3408231)) (node (lf 10773132750418740527108) (lf 47834057990151) (lf 1153054011597390000) (lf 139648446742556)) (node (lf 12684992677) (lf 16040714383) (lf 1720444884831944766) (lf 126456051843126)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 6107619411) (lf 1157564758855778496)) (node (lf 7674638247921714299016) (lf 855784546461073558) (lf 140202699612375) (lf 3375425)) (node (lf 846764701413228684) (lf 864796144299327662) (lf 7584194605) (lf 3473785)) (node (lf 100617059377319) (lf 647245) (lf 1859795) (lf 15435874339))) (node (node (node (lf 13221601413) (lf 14362935382) (lf 13221601413) (lf 13221601413)) (lf 106114751766697) (lf 1540278906820018198) (lf 3547567)) (node (lf 1220629) (lf 1548349) (lf 1876069) (lf 3260747)) (node (lf 794657) (lf 869299194305052832) (lf 69826438291503) (lf 3539327)) (node (lf 92919873962120) (lf 7315529805) (lf 17114783927) (lf 1638568))) (node (node (node (lf 13355786375) (lf 139652339056726) (lf 13355786375) (lf 13355786375)) (lf 3691405331) (lf 136354475983048) (lf 3522847)) (node (lf 188435) (lf 106115557187741) (lf 56631493189671) (lf 3408225)) (node (lf 1335331) (lf 1459208065340948484) (lf 62129454063665) (lf 100066027552796)) (node (lf 1925307) (lf 7449731143) (lf 8523833403) (lf 126455917625396))) (node (node (node (lf 900799099506311300) (lf 131956831289446) (lf 900799099506311300) (lf 900799099506311300)) (lf 103915996881045) (lf 53332690001999) (lf 3211569)) (node (lf 117657878806662) (lf 8523358271) (lf 62129454243941) (lf 3309933)) (node (lf 125905692598437) (lf 127007486189767) (lf 811091) (lf 12080930868)) (node (lf 15906218125) (lf 53331750412305) (lf 9445881521099734106334) (lf 136351656640566)))) (node (node (node (node (lf 873787397950718084) (lf 15302418532) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446959) (lf 1794259) (lf 3187075)) (node (lf 1204243) (lf 1107989974220062870) (lf 1144037465621479638) (lf 3522881)) (node (lf 6375612439) (lf 35738356260913) (lf 132507057823949) (lf 3219847)) (node (lf 127005875314855) (lf 1679555) (lf 16712114405) (lf 1925283))) (node (node (node (lf 1105927) (lf 1638507) (lf 1105927) (lf 1105927)) (lf 132504104607917) (lf 14430036119) (lf 3244301)) (node (lf 3557007381) (lf 4094124085) (lf 13134568226422340206628) (lf 3178833)) (node (lf 2214830097) (lf 1153027620231053472) (lf 140203907735783) (lf 11275468816)) (node (lf 483373) (lf 14027432133) (lf 2039929) (lf 1376363))) (node (node (node (lf 11208417415) (lf 15772418144) (lf 11208417415) (lf 11208417415)) (lf 12148170899) (lf 14967070875) (lf 3309861)) (node (lf 450583) (lf 106115557073053) (lf 13208337187768711561254) (lf 3514795)) (node (lf 811043) (lf 13490495621) (lf 13577312604388730732592) (lf 117658213859356)) (node (lf 4094042157) (lf 100949364644900102929432590) (lf 1007725) (lf 139650057355316))) (node (node (node (lf 112710479126669) (lf 16108052592) (lf 112710479126669) (lf 112710479126669)) (lf 1098981675319574676) (lf 6510338127) (lf 3375413)) (node (lf 153933775552532) (lf 4228309039) (lf 1925227) (lf 3342703)) (node (lf 125906229502117) (lf 127008023109831) (lf 2023669) (lf 12886237248)) (node (lf 4228259887) (lf 12396716465226540220432) (lf 9445881518900173848766) (lf 117660629778496))))) (node (node (node (node (node (lf 548883) (lf 15772155968) (lf 548883) (lf 548883)) (lf 11879702695) (lf 132506252353737) (lf 141304358904033)) (node (node (lf 1187857) (lf 136355548954736) (lf 1187857) (lf 1187857)) (lf 1396149973036711974) (lf 69825364418639) (lf 3359031)) (node (lf 10404369013426366930962) (lf 106115691405495) (lf 1941739) (lf 3359091)) (node (lf 8412526040113556504708) (lf 8486466157489704943750) (lf 2056439) (lf 1638563))) (node (node (node (lf 2483200005) (lf 1925315) (lf 2483200005) (lf 2483200005)) (lf 11215908654132681342992) (lf 14161584277) (lf 3293443)) (node (lf 10403094675) (lf 8254906427) (lf 6510223393) (lf 3211591)) (node (lf 10551960982613844475918) (lf 1441187619047604256) (lf 1957999) (lf 3473789)) (node (lf 8486285992611741450374) (lf 1925327) (lf 2007221) (lf 17046683683))) (node (node (node (lf 4764852231) (lf 123159664394326) (lf 4764852231) (lf 4764852231)) (lf 8855301943827497320616) (lf 15101255881) (lf 3408153)) (node (lf 12147925139) (lf 4362575917) (lf 1099008066820260004) (lf 3424599)) (node (lf 6509830161) (lf 680003) (lf 140203773452495) (lf 15771762704)) (node (lf 1433773) (lf 1062963875027648652) (lf 25233924200) (lf 100067638165556))) (node (node (node (lf 1140924421) (lf 15301697636) (lf 1140924421) (lf 1140924421)) (lf 29140480991253) (lf 6510190621) (lf 3162411)) (node (lf 5838659603) (lf 4362592315) (lf 135805189808295) (lf 3506533)) (node (lf 1351717) (lf 8412634141899923931268) (lf 1153054011731837104) (lf 15771861020)) (node (lf 11879686309) (lf 14966972615) (lf 69826438225983) (lf 117659958689846)))) (node (node (node (node (lf 1335429) (lf 1638467) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 8265082710607389065360) (lf 141303956250817)) (node (lf 82209907429036952849072136) (lf 100617327796375) (lf 140202833862875) (lf 3178813)) (node (lf 4093878293) (lf 140200686117039) (lf 1941613) (lf 3408249)) (node (lf 56628540137479) (lf 13490495625) (lf 2056419) (lf 15033720928))) (node (node (node (lf 11074084997) (lf 16644595832) (lf 11074084997) (lf 11074084997)) (lf 132503030849705) (lf 52232641372183) (lf 3416479)) (node (lf 14161207443) (lf 16845889723) (lf 6913040483) (lf 3162443)) (node (lf 6509830173) (lf 106115691323553) (lf 69826572574799) (lf 3441023)) (node (lf 792726454291169416) (lf 1679437) (lf 16712130743) (lf 12886278208))) (node (node (node (lf 9597689991) (lf 15772336214) (lf 9597689991) (lf 9597689991)) (lf 3959857203) (lf 2040033) (lf 3277083)) (node (lf 12147925125) (lf 4094009373) (lf 1099008066820014244) (lf 3178845)) (node (lf 123708011454621) (lf 1728707) (lf 9372026984762365821102) (lf 10469269532)) (node (lf 1532079) (lf 7449747535) (lf 1007707) (lf 13423247412))) (node (node (node (lf 92918464454789) (lf 139653278580836) (lf 92918464454789) (lf 92918464454789)) (lf 1387137825643986964) (lf 1826911) (lf 3309867)) (node (lf 47832446984199) (lf 69823350956087) (lf 1108012517094375590) (lf 3424615)) (node (lf 10773348923200854310916) (lf 56630687883271) (lf 1007715) (lf 1376291)) (node (lf 11611185293) (lf 8781650092566125265038) (lf 1720444884026638398) (lf 12214689846)))) (node (node (node (node (lf 1597575) (lf 15033172035) (lf 1597575) (lf 1597575)) (lf 8781505959783715618958) (lf 5839151123) (lf 1157564758318907584)) (node (lf 7674638256168252850316) (lf 1107989974220161190) (lf 140202699579599) (lf 3408193)) (node (lf 846763051944411276) (lf 1144019871287689390) (lf 7315693645) (lf 3506553)) (node (lf 96218610196615) (lf 876621) (lf 1859763) (lf 15436374118))) (node (node (node (lf 11074183301) (lf 15034024032) (lf 11074183301) (lf 11074183301)) (lf 97318390276241) (lf 1540282755446259734) (lf 3383707)) (node (lf 1946329107) (lf 35738222026805) (lf 59930162520101) (lf 3293515)) (node (lf 4362346513) (lf 1153027620231151792) (lf 69826438094895) (lf 85771570872336)) (node (lf 96768366002312) (lf 630853) (lf 16577781975) (lf 14362673238))) (node (node (node (lf 10134610055) (lf 125359358771296) (lf 10134610055) (lf 10134610055)) (lf 92484965266054652776169490) (lf 778331) (lf 3178789)) (node (lf 3691175955) (lf 103916399665309) (lf 61029808136231) (lf 3440993)) (node (lf 303139) (lf 13758963909) (lf 13577312605488510992464) (lf 105563585773596)) (node (lf 1053944579064430754) (lf 5302181903) (lf 17114816731) (lf 12080472116))) (node (node (node (lf 9887797121271134789636) (lf 136354877866086) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 134702322458773) (lf 69825498701911) (lf 3309873)) (node (lf 2214780949) (lf 4228341815) (lf 66527500755045) (lf 3211631)) (node (lf 99517145063557) (lf 113812943986823) (lf 811059) (lf 12214255651)) (node (lf 8707709976289488437388) (lf 62128917192781) (lf 9445881521099734106302) (lf 139650191573046)))) (node (node (node (node (lf 1089541) (lf 15435874371) (lf 1089541) (lf 1089541)) (lf 62125695688721) (lf 1728659) (lf 3195139)) (node (lf 1543675923) (lf 9076653868811560468630) (lf 1144037465621446862) (lf 3547567)) (node (lf 6375858209) (lf 35738356260897) (lf 132507057823917) (lf 3375485)) (node (lf 127004935774343) (lf 1794253) (lf 2040053) (lf 16107044899))) (node (node (node (lf 1006706695) (lf 1925320) (lf 1006706695) (lf 1006706695)) (lf 132503030833297) (lf 9076798001593970114710) (lf 3522833)) (node (lf 3556941829) (lf 4094124061) (lf 13134550210374361710628) (lf 3227987)) (node (lf 4362346525) (lf 1153027620096835744) (lf 132507192058063) (lf 13087408144)) (node (lf 876589) (lf 15906513101) (lf 25233924200) (lf 1925288))) (node (node (node (lf 13355901063) (lf 131956428636256) (lf 13355901063) (lf 13355901063)) (lf 12550856883) (lf 1126021967331868826) (lf 3211559)) (node (lf 712727) (lf 103915996946589) (lf 13208364209366475784230) (lf 3539297)) (node (lf 1351843) (lf 125907571875973) (lf 141303419363565) (lf 123155772080156)) (node (lf 7315267629) (lf 14027448519) (lf 1007677) (lf 105565330604086))) (node (node (node (lf 112711552966797) (lf 16643981419) (lf 112711552966797) (lf 112711552966797)) (lf 1098977826827436180) (lf 8523620447) (lf 3391797)) (node (lf 153933104447496) (lf 69823216672815) (lf 893035) (lf 3375473)) (node (lf 125905692565637) (lf 127007486173319) (lf 2056437) (lf 1597475)) (node (lf 7449485359) (lf 132505178595529) (lf 9408965512754617893054) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x223609682ed0649 0x223e1b584750861 0xa5614a858d0539 0xa7632487130dad) (w 0x9e613c85850505 0x9e236bc2590531 0x17b2448c0c902ee 0x225618088938b9a)) (q (w 0xc26184830f03ad 0x1b8a44bc5710bd9 0x1b0c21b46e38e46 0x40444cc6450c6e) (w 0x20244ec4791137 0x11e421b40818786 0x228639586c2913f 0x1914451c72b0d0d))) (q (q (w 0x93407e8289114b 0x22a623f8894914f 0x133a455c7230e41 0x5ba264c4c90b02) (w 0x2430d861d0cae 0x16342cb84ea899f 0x22be07280fc915b 0x1912458c5290bd5)) (q (w 0xa22459c4331142 0x1a2c45ac5ed0ae6 0x1b2c31886330e5e 0x15e421948b78d8e) (w 0x22ee12682889173 0x1cac39448bd81da 0x10d2460c71f117f 0x15f413e48c381da)))) (q (q (q (w 0x231e05e826c918b 0x136244fc0df113d 0x11443e748c9895e 0x233622887fa9197) (w 0x1cac38648cf9016 0x234e2e188d18e52 0x1c1e31b87070af5 0x1ac246ac7230d2d)) (q (w 0x1cac36948d78e3a 0x1a06389868091b3 0x12a246dc4f90ab5 0x1a6c46ec6330db6) (w 0x1bc438286c891bf 0x238e451867c91c3 0x239631887110b85 0x13ba46cc8d90d85))) (q (q (w 0x1b7436d48e786f2 0x23a646a867e8db7 0x17a2475c5bb0531 0x15c42f448ed8b9a) (w 0x170a478c43111df 0x18be31788f38e1e 0x75a46fc8df0651 0x57c0b8817910d2)) (q (w 0x23de17785ec91eb 0x1cac34a48f98b9a 0x23f6472869891f7 0x13dc42b48ff864e) (w 0x240e34a83269203 0x75a482c8a30d29 0x8d40eb490782e2 0x18be317867e9213))))) (q (q (q (q (w 0x9ba485c24d04de 0x1cac37f490d849a 0x19bc36886b6921f 0xa6a488c1c50732) (w 0x97413e49138336 0x7248bc0c7122b 0xf6c4784919818e 0x90c19b43db87ae)) (q (w 0x714316867091e3 0x19fc391870e8ce3 0x24762da82989237 0x225c218491f861a) (w 0x248e2c2829a9243 0x75a492c25904f9 0x1c8c33f492783ce 0x1e94417801c9253))) (q (q (w 0x24ae36e8682905f 0x13c2496c2610039 0xa52497c19d0b72 0xc440eb4931832a) (w 0x23ee47d87289267 0x24d60af81610369 0x1a6449bc7130e21 0xc9c49dc5c11273)) (q (w 0x1bae39586ea927b 0xa6a49fc5d30bd9 0xa6a4a0c58b0b32 0x19bc0e249438b6a) (w 0x18a60ec86290cdf 0x17ac487c90f0e51 0x251e0cf81b6928b 0xa6a4a4c0cd04f9)))) (q (q (q (w 0x6742dc837b125a 0x8d40b881b8925b 0x2536121833c9297 0xa6a4a7c8970865) (w 0x90c0db49518b76 0x2556482832492a7 0x255e31b86870515 0x1c92340c6810e49)) (q (w 0x33c48c49598e26 0x256e46085e29233 0x132a390c8d50e41 0x11e421848d586b6) (w 0xe6446b86f692bb 0x1b1a46bc5390def 0x1c4c344495f8e26 0x17b414386898e5e))) (q (q (w 0x19ac385862092c3 0x1ca445449638012 0x132c0f885228e53 0x7c40dc4965898a) (w 0x1ca24b3c52303d6 0x241c13f47298c6e 0x25a61b28964920f 0x1aca4b5c24d04d5)) (q (w 0x15bc25e496d8e16 0x25c612c827e92df 0x75a4b9c4770861 0xbbc193497584b6) (w 0x25e6126828692ef 0x18aa108c2110109 0x30c00e462b8c5a 0x25ee12f859a8c5b)))))) (q (q (q (q (q (w 0x1a2c4bec6dd0d95 0x2456061891492ff 0x17224c0c25f03ad 0x16ac2e449838b42) (w 0x11fc1808960930b 0xc1c19c49878b9a 0x15fc21c85f49313 0x167c2e4498b8b92)) (q (w 0x75a4c7c5ab131b 0x1c842f149918bb2 0x264e16183290e43 0x10dc4bfc97f0515) (w 0x1ed24cac0e5049a 0x14542f1499788a2 0x227606f889c9333 0x45a4cdc2190651))) (q (q (w 0x18d4326499d816a 0x261e12689868c9b 0x17224cfc3f90951 0x188400449a18b3a) (w 0x6244c346218c46 0x261e2ce84c48c47 0x159c2b583bf0a49 0x20e428888409347)) (q (w 0x269e33886fc934b 0xa624d4c50f0ad1 0x26ae0b081a11302 0x1a324d6c25904f5) (w 0x97400e468d8c6a 0x26c60cc81d6935f 0x14443e0860f0f5d 0x18d434249b38f76)))) (q (q (q (w 0x1a1612083348c6b 0x7124b1c9630389 0x15bc25d466b8cd6 0x1ace3598398936b) (w 0x75a4dbc2d303ad 0x26ba16fc2df05ae 0xa0e141827d02ee 0x14342c982ab120d)) (q (w 0x1c0e3828702920f 0x1c8c32346d98db2 0xdc13e467f8cfe 0x26e60f6827c935f) (w 0x7da058c0b104c5 0x15cc47b426380f6 0x26f61fc87409377 0x1d5a4dfc0dd0519))) (q (q (w 0x17b24e0c1490282 0x229408049c38ae6 0x187430d8008914b 0x187605a827c8c37) (w 0x18b24e2c301137d 0xb7c4d6827d006e 0x2bc2cd462d84b2 0x272615a8334938f)) (q (w 0x394126897f0869 0x272e18685f692ff 0x26424e6c0d3086d 0x37414549918a1a) (w 0x5840d0862c939f 0x227609a889c8c5b 0x1a64324c7130c91 0x274e176828c93a3))))) (q (q (q (q (w 0x81429c82e9134d 0x227a4d3c5e90bda 0xa2a4eac6370d86 0x11e442a49d7849a) (w 0x10ac018801c93b3 0x9fc0dc859904ba 0x2464141817103d2 0x5dc20f801c93b7)) (q (w 0x25d448c827f0b36 0x11441c183a713b6 0x6641418907088a 0x24642d084e30b56) (w 0xa0e1a6816100c2 0x69431684690ea5 0x16840308161069a 0x23dc4d9462d8f7e))) (q (q (w 0x18c438f872f0bc6 0x1b0c36381810c6e 0x25cc00e85cd08ee 0x17fc209841f0f8a) (w 0x16841b4834d0b36 0x18cc34589d291ef 0x227c319c0e50d96 0x23dc2ed86050f5e)) (q (w 0x24642d0836904fe 0xad43d687bf069a 0x18c439788a88d97 0x1f1423b84370d8e) (w 0xda436585930bfe 0xd341c183e7074a 0x18c63db87ad01ca 0x97400e80390855)))) (q (q (q (w 0x18c413e82790b32 0x18b40e7820f0342 0x13940c485ab088a 0x18448c85a109c6) (w 0x263c228834d02c2 0x15e414542838506 0xd94265462d886a 0x1a1c361862c8c63)) (q (w 0xca44e881008d0f 0x1b1e05f81028d87 0x1f92365c95512f1 0x11441c147ad86ea) (w 0x1841a687ad11ef 0x1841a688f69233 0x1114311891891ef 0x246623c84a88c47))) (q (q (w 0x1eb447bc44511ed 0xd3422283828f5b 0x1b2e16186ca92eb 0x1f0426385110f75) (w 0x59c10c850f0372 0x9ac19485e300c6 0x19f434a871f0202 0x39434386370c8a)) (q (w 0x25e61618149049a 0x66435b86291321 0x1e2442687b70732 0x119423089791026) (w 0xbac17285ff0b96 0xda430086cb05c6 0x13940c481610b56 0xf240a4859f09c6))))))) (q (q (q (q (q (q (w 0x26a21e4c3e706fa 0x1c7c19485e30432 0x15c434386370d2a 0x215430b897f01ca) (w 0x23dc1ef837d0792 0x13940c484a306d2 0xb0c0a487ad0c46 0x192c495826c8793)) (q (w 0xdd43fd44e381fa 0x21121e4c3c911ee 0x1814314c8f706ea 0x12a21e4c6230792) (w 0x265a311c43711b2 0x166a31bc3c9033a 0x1eaa343c41f04c2 0x1f3a31bc2830c6e))) (q (q (w 0xa0c31b819d0792 0x167c2d585c906ea 0xa0e228806112ea 0xf2628a82cb0bc5) (w 0xb8231bc2d9136d 0x243c2ac46cb83da 0x241414647ad8bd2 0x6743dc48d9864e)) (q (w 0x24144ca87e8920b 0xe0c22988470fa6 0x16842fa846f07ce 0x6242e4898b0afe) (w 0x1841a683690b56 0x218a482c28309ca 0x24161418905089e 0x24ae26583c1098d)))) (q (q (q (w 0x25d6164813f0651 0x180c41b837511ed 0x180e14189050c52 0x18a624582f50bd9) (w 0x159a47bc5770979 0x26fa482c56b077e 0x25142ac48a5914a 0x25e62ba84d8928b)) (q (w 0x8c431b497f886a 0xc224c5c33d0672 0x26a619c833f0476 0x1cba4d9c5290bd1) (w 0x72c18b49b78e26 0x12c427749bf838e 0x2c07a49d18b56 0x15240eb49db801a))) (q (q (w 0x8340f4824893bb 0x26b2106c33d0672 0x20ba4d7c259135e 0x12442fc49df81e2) (w 0x75a4f0c5bb061a 0xa6a4f1c2d505ba 0x153a4f2c05f00c2 0x14d448849e787d2)) (q (w 0x15d426e49e98a66 0x27b625884ea93d7 0x69a380c7130e01 0x16644a08299041e) (w 0x27c6119833c93df 0xcf419f830b13c5 0x75c4f1898893e7 0x26264f9823d0466))))) (q (q (q (q (w 0x1bc24dbc9b70ddd 0x14442f146f18e0a 0x27de1b484f293eb 0x1b2a372c7050dc9) (w 0x1b2e13f827d0552 0x75a382c2070679 0xcfc183830b047a 0x68414b49f98672)) (q (w 0x27f6209843493f7 0x10d24acc9590e21 0x228438649eb93d6 0x234646885be93ff) (w 0x28062df89ff0865 0xa5a501c30703ad 0x224a502c5b5061a 0xbc13c4a0791a2))) (q (q (w 0x182c4f04a09805a 0x249e104892693c3 0x9ea505c05509dd 0x9fa506c5810b2e) (w 0x15aa507c5810b2e 0x18ac0044a11880e 0x284e2d884ea8c57 0x18da50ac9590b7d)) (q (w 0x1c1414b4a178466 0x15f44e547058616 0x68c14d4a198afe 0xcf418586369437) (w 0xaa418b4a1d867e 0x24ce1898932862f 0x9fa50fc1cf05c1 0xa5a510c5a50302)))) (q (q (q (w 0x83c14d4a238426 0x136a512c2590dae 0x16e44fd4a27895e 0x28a62dc86d693f7) (w 0xc5e36b8a25062d 0x1c424dcc9b904fd 0x1c3c2df47018e02 0x28ae29485588e23)) (q (w 0xa5a34ec69f0d39 0x24cc36b4a2d85c6 0x28c625784dc945f 0x9f2123c1e7048d) (w 0x28ba18bc259062e 0x16d436b4a2f8b6a 0x26442fb4a33861a 0x28de054859a946b))) (q (q (w 0x1bba51cc05d052d 0x164c2fb46ef8e26 0x195634f86548e27 0x18a24adc95b1125) (w 0x15144c846298b9a 0x17e251dc5fd0bf2 0x15cc2e5828905c6 0xe644b686a2947b)) (q (w 0x287450b89f892db 0xb6411e833e93f3 0x17ec2c385fc942f 0x17ee24588928b0f) (w 0x842040c0350101 0x14342ed405980b2 0xe1e1a683868423 0xe122a6c5090a99)))))) (q (q (q (q (q (w 0xd442594385869a 0xe0e1a683828967 0x6921b3c34b06cd 0x5840d441a582c2) (w 0x69e0b081a68353 0x148a2a7c5090a9d 0x141c29245238a0e 0x6160af81848a4b)) (q (w 0x61a0c1c15f0305 0x16844d6418782be 0x17f62d786d68bb7 0x2c24b8c5a112e1) (w 0x16bc4c140b18562 0x249e0af89268563 0x146a4f3c50913cd 0x1634462451b89fe))) (q (q (w 0x6460ac8190918b 0x95a0c9c1590325 0xd1c20c425782b6 0xdc61a283708833) (w 0x5b21b9c34506e5 0x140429d416d82ae 0xd561a183548a77 0x5ba29cc5010a71)) (q (w 0x1b44a3416f82ae 0x23562d188d4928f 0x274a318c5a30c61 0x16e44d549d381da) (w 0x241e2bf89069357 0x27ba4b3c50712cd 0xd3449649ef8b16 0xf6e24383da925b)))) (q (q (q (w 0x27a24b4c5a312d1 0x55c26749e98a02 0x189e3138008899f 0x2230fc61f0011) (w 0x199c0e240098c4a 0x199e33481c48c4b 0x95a0e2c66d0389 0x1abc1cc42578cf6)) (q (w 0x19b635883988cd3 0xe6233dc6b50731 0x1ae41cc46af8d6e 0xf7635d83dc8733) (w 0x1062358c6bf0831 0x1c242bd44198d82 0xf7639583dc8af7 0x192a2bdc7230af5))) (q (q (w 0x1b74329464b8dba 0x18fe34f863e8ca7 0x19a2312c71b0c49 0x1c7432c46698e36) (w 0x187e38e861e8cb3 0x19b2333c71d0ccd 0x1c2c31d466d8e3a 0x196e385865a8c77)) (q (w 0x1a8a330c70b0cc1 0x1c2c354469f8e16 0x95e38582568d47 0x22354c70b0d61) (w 0x1be40e240098df2 0x19ee37c867a838b 0x1aaa321c6d10c85 0x1b4431346ab8da2))))) (q (q (q (q (w 0x1abe36886ae8c4f 0x1992328c6930ca1 0x1a4c33c46658d26 0x1a4e413801c8cf3) (w 0x721d1c3a30039 0xd2c00e434f869e 0x1ac63bf801c8697 0x7235ac8250039)) (q (w 0xd3400e43418682 0xd461a8801c869b 0x721cec39d0039 0x1ecc00e43a98752) (w 0x1ae640e801c8d6f 0x7235dc8110039 0x20cc00e46bf8ff2 0x1b46415801c8d83))) (q (q (w 0x7236ec8150039 0x208400e46f98fc6 0x1c2e40c801c8e13 0x7238dc7cd0039) (w 0x1d6400e471d8e7e 0x6e00d83ac803b 0xeb2391c7830759 0x5c1d640118022)) (q (w 0xeb63ce8722802f 0x12ca349c79d0d25 0x58c05844b382ca 0x1ac60aa86b08163) (w 0xd0235ac79b0d69 0x5941a843418f02 0x1c8e2d089ae86a3 0x1ae235bc7710d6d)))) (q (q (q (w 0x1e1c35d46b98f26 0x1afe3be86be8d77 0x1b42360c7a90d81 0x1e2c36e46d18f42) (w 0x1be63bc86f88dbb 0x1c2a384c7970e11 0x1dd438d470b8f1e 0x1c7639d871c8e37)) (q (w 0xa5200ec7510039 0x15dc137472b9356 0x1cfe49d83288e77 0x258a3acc2f51279) (w 0x20ba3bfc251049e 0x220400880170036 0x1ece07682888f07 0x16e427747cd85da))) (q (q (w 0xa223fcc19d0fc7 0x61a408c7350d1a 0x67c4a381b503ce 0x26e4170827c902b) (w 0x9b22ecc5930bb2 0x247240cc5c11236 0x24e4192481d9266 0xbd4412c5c31043)) (q (w 0x208641085c0904f 0x1aba415c53d0acd 0x1fda419c4890906 0x1f3248dc2f505da) (w 0x5dc13f4939849a 0x222249ec2591277 0x20e24d5c86f09f6 0x15fc2ec49af89f6)))))))) (q (q (q (q (q (q (q (w 0x13dc27d88748bb3 0x28fe17687e4943b 0x223616488fd1119 0x1c062df87010ab9) (w 0x13ac28f81991321 0x16c429e882b0bee 0x6742754a418962 0x280a522c53d1487)) (q (w 0xcfc19c82310476 0x291e12582889407 0xd52524c03704f5 0x8c40eb4a4b8d42) (w 0x35c310423b8476 0x24fe239893e949b 0xfde1f983f70731 0xa224b1c25312c5))) (q (q (w 0x294606b8a4f84aa 0xa22529c3d90731 0x243204a558af2 0x190605b86268013) (w 0x12bc52bc52909b1 0x296e17d85ec94b3 0x55c0ae84bd0f21 0x3860708a4c94bb)) (q (w 0x22d2526c0dd0511 0x1b7c369868d117e 0x206c28884ba916b 0x27d252fc3430692) (w 0x1a3c1684a618b9a 0xcd4186861285a3 0xc342ff468f867e 0x2996171833a94c7)))) (q (q (q (w 0x10ac1e1803506cd 0xd62d380cd0232 0x277a533c5b30bfd 0x7fc2f549df81e6) (w 0x7fc2f74a6983fa 0x19a435e4a6b83fa 0x1a921fec3fd0d7b 0xd0c01483550c56)) (q (w 0xa9412b866a94db 0xcdc16c8a3a854b 0x1372537c609061a 0x19e41cc4a718aee) (w 0x7f40fd828c94e7 0x2600480c094eb 0x289a53bc04b09b9 0x1c520fdc1ff03f6))) (q (q (w 0x171425e8a798dca 0xf6426c4a7b895e 0x12453b4a7d87a6 0x29de32687188093) (w 0xd5253fc5c50202 0x14f42b543b18762 0x2a0e25784ba9503 0x130a542c30d066d)) (q (w 0x17a2543c3b70776 0x17b2544c5050a02 0x171a545c2e90baa 0xde42744a8d94ee) (w 0x2a462578048951f 0xe4a549c41b0855 0xf3c2f44a958816 0x178a54bc47b0952))))) (q (q (q (q (w 0xc9254cc51903ba 0x12dc3834a9b85d2 0x26d42f145dd8bba 0x2a7601c834a936b) (w 0x2a7e15d82e70649 0x2a6628c896f1531 0x4400d80170d71 0x17fc29e86189543)) (q (w 0x192c07e4aa38bf2 0x2a9e2dd86d6954b 0x2aa620d80cd0855 0xc9a54ec15f1539) (w 0x140c25d4aab85e2 0x17542f54aad89fe 0x2ac63788714955f 0x1bd635786f50a35))) (q (q (w 0x2a6a559c6fd0a71 0xbcc1934a9b8576 0x15040d084ea956b 0x29bc11e8a3a956f) (w 0x29be30485b5061a 0x6c00880170db9 0x163c2ff4ab9909e 0x2a2e54589109577)) (q (w 0x2af632486990649 0x228c45f89bb0511 0x18241848a3a9377 0x8cc1848a349477) (w 0x249251ac609047a 0x169c16d8abf819a 0x2b0e45f85ec9583 0x14f451a853d1209)))) (q (q (q (w 0x1a244544ac58c12 0x2b262a084f0958f 0x75a390c7210649 0x2212565c23d0466) (w 0x9ea566c50d0bea 0x2b32567c16302be 0x164c13f4acd8a12 0x334067801c95a3)) (q (w 0x2b4e16d8278803b 0x2b5634a88a30511 0x7256bc0c70699 0xbbc4dd401d818e) (w 0x12ce28584b29377 0x240e17789bb1205 0x9f2524ca4904f9 0x153a56cc0cd05be))) (q (q (w 0x86c5554adb87c6 0x37417682889557 0x29f653e84a895bb 0x49a56fc04d06e1) (w 0xa1a570c0dd05da 0xa2a571c2eb031a 0x189c0708ae5831e 0x1362573c66f0cd6)) (q (w 0x29f4574c3cf0796 0x2bae10c81b694fb 0x2bb60ca8313052d 0xa5a23ec47d0951) (w 0x78c0b64aef832a 0x24de49b85be95e3 0x1794274860309d5 0xb0c2f14af38b52)))))) (q (q (q (q (q (w 0x2bde1ad818495eb 0x1eb629485cd0f59 0x2be639688ab13e9 0xe1a02bc0570109) (w 0x17344a243e787ce 0x16e450d49458a22 0x2bee37187109437 0x28d62d8853d1469)) (q (w 0x282a57ec50f0991 0x14742b64a0b80a6 0x2c062b8843295ff 0x1eee3dd84fb0f81) (w 0xce2581c3f90ab9 0x2bda582ca170612 0xfc41c9435d86ba 0x9fc4dc818495ef))) (q (q (w 0x2c1e16e8334830b 0x2c2628f817d098d 0xa0e274828309d5 0x131a48cc13b1231) (w 0x18042e44b0b8962 0x261e2588986961b 0x2742511c2151445 0x28e42fe4b0f8346)) (q (w 0x153251cc2590b5e 0x1740d343eb87d6 0x16ac25882829623 0x2c5629785e89627) (w 0x13621edc3db07b9 0x155a1eec43711c2 0x14a44d988e1921e 0x17e45118990921f)))) (q (q (q (w 0x25fa58bc9330b0e 0x249a4bfc8a10dd6 0x81c0d34b19860e 0x2c6658c89ac834f) (w 0x12f258dc9b70bd5 0x17aa58ec4af09ea 0x258a58fc5cd11a6 0xa341448a51031a)) (q (w 0x27fe4ff85c292c7 0x2c861a383451186 0x206c27d8afb14bd 0x2c8e451870c94bf) (w 0x166a592c2890b86 0x2ca62ce8b278962 0x1a0a595c24d04d9 0xc040924aa5954a))) (q (q (w 0x22a423f87350caa 0x2cbe32680fc965b 0x9e413e825d1539 0x2cce05e80fc9663) (w 0x10aa59ac14901f9 0x2cc606682db1662 0x2cde23b82ef116d 0x267a59cc5450b0d)) (q (w 0x11fc46e4b3b8272 0x1c342e148dd8e2e 0x2cfe5908812967b 0x203a5a0c0dd1665) (w 0x29e425d4b438886 0xd0c27d8b458b82 0xdd42744b478692 0x16c429e85f486eb))))) (q (q (q (q (w 0x2d2e38c85c29693 0x10d2547c5b7151d 0x161a5a6c347068a 0x12fa249c5430926) (w 0x170a5a7c5c514f2 0x15ec3884b518e2e 0x7c40c147118b9a 0x2d5612181b096a7)) (q (w 0x1f844078443167d 0x37417182888fc3 0x2660a68098967f 0x13225abc4b111a9) (w 0x9345264b5986b6 0x20b4228880e96b7 0x2b5419247e18fc2 0x4025aec2c315ab))) (q (q (w 0x16745864b5f8112 0x2d8e1808b5a96c3 0x4ec1934b658d1a 0x194e329868a96cf) (w 0x37456e82ed024a 0x2b762908182824b 0x15aa5b4c35b0989 0x17344d94b6b848a)) (q (w 0x170c394870c96db 0x2c962b98b248e53 0xc045b7c8d31125 0x2dce2948b1e96e3) (w 0x4045a8c64b16a1 0x2dde099832496eb 0x3745974b7985da 0xca2597c5c50e32)))) (q (q (q (w 0x7d42914b7b91fa 0x2dfe25884ca96fb 0x161a5c0c2ef0645 0x1c421f0c3e107c6) (w 0xa221f1c349068e 0x7cc291471185de 0x2e16161826a9707 0x15aa5c3c1670371)) (q (w 0x9344634b8987fe 0x15962b281b89717 0x16542658b530989 0xb0c1924b8d8b06) (w 0x2e460ce81b4971f 0xa7a5c9c2e30645 0x80c29d4b958b76 0xd1c1a2895c8a77))) (q (q (w 0x2e5e0ce829a92bb 0x2e6617182190645 0x2e6e12c85a504fd 0x295a5cec4910be9) (w 0x10d21a4c349068a 0x170c38688a101be 0x2d0c4098345068e 0x2d0e0bc8b9a94af)) (q (w 0x251a214c4290995 0x1c40da49478486 0x2e7e45c828a9737 0x2e860bc825b04f5) (w 0x6da484c22d1211 0xa5a5d1c199045e 0x16c42744ba58b72 0xeec22b8398974f))))))) (q (q (q (q (q (q (w 0x25ee2dc897a9753 0x2eae29e85b109e1 0x2eb617c82ff1221 0x136426e82030321) (w 0x2ebe25887f88407 0x9fa5a2c5111689 0x2ec62cf8259019a 0x3945d9c8b90511)) (q (w 0x2cca5dac8a11146 0x1dfc1364b338256 0x1c162c987048eff 0x2284145804d0869) (w 0x3bc38c870d0d1a 0x2ee61e58372976f 0x2e160ab815b1709 0x2eee2d785a1062d))) (q (q (w 0x27fc21988d3112d 0x3f2469c48b05ea 0x34c5dd49ff951a 0x2eee0818101016a) (w 0x2ef61b383bd0ad1 0x28da5dfc4510f09 0x75c35884b3055e 0x5540b8819b033a)) (q (w 0x16bc2d082590f32 0x34c55e80fc946f 0x1d3c1648133016a 0x2af651c82e3019a) (w 0x29455e80cf0d61 0x2f062298784957b 0x6dc32480631775 0x24cc19289270d32)))) (q (q (q (w 0x55414b82e30552 0xc6c2d782590f32 0x12cc4e34927856a 0x6743588907138f) (w 0x5dc493805d032a 0x16bc0aa876f1686 0x9f45e0878d0292 0x2af44b885a11372)) (q (w 0x2c640db492784b2 0x1ac451c805100ba 0x1e64391827d014a 0x2bba51cc5a104b2) (w 0x28e431b8abd8616 0x554493877b0ede 0x249e2d782590f32 0x17f416f80c70d95))) (q (q (w 0x55451287990c6e 0x16bc12c89270b42 0x1ac401681b89473 0x1b2c14d819b1472) (w 0x168431b825905be 0xaa40eb81ed03d2 0x249c51281550bfa 0x28e63b787990b5e)) (q (w 0x9ec3b78179146d 0xa6c51c872304fa 0x96449385fd144a 0x12f22fec5af0b42) (w 0x33c49d47238a22 0x3cc48949278b4e 0x24ee0cd86b09227 0x136a1d8c96d0761))))) (q (q (q (q (w 0xb24412496d9562 0x29dc0814825827e 0x249c3584a378b86 0xa6c0cd80c71473) (w 0xb40da4a7784b2 0x234c3d34ab182ee 0x5c458c89330ef6 0x6d40db827704ea)) (q (w 0x1ac407980510f12 0x1e640aa82911562 0x29406985fd0f46 0x9de5a880fc84eb) (w 0x9d414b805d1471 0x9d612c8a77014a 0x1e7c294896d0b7d 0x1e443bd84f70486))) (q (q (w 0x6d40db817911a6 0xa4c55886b100a2 0x5740ac80d3014a 0x16e43ca85b50f4e) (w 0x1e8c13a85bb0f12 0x51c254496d8bfa 0x1ce43c6847714ef 0x15a41f8840b080e)) (q (w 0x149c294879f0486 0x297426d850f0f0a 0x1c5c37186eb0db6 0x5642df870f0e1a) (w 0x1ce63c884f702ba 0x1e9c2fe87a302f2 0x1e542dd87890b6a 0x24c23c6c2750b72)))) (q (q (q (w 0x9ec31b8aef8616 0x9643cc81550f1a 0x1e364b682750afa 0x1dec469c0df11a5) (w 0x16ec3d387890f1a 0x17f43d182750b6a 0x169c4e380f484eb 0x247414b805d033a)) (q (w 0x1c6434e832505c6 0x55415a89070b86 0x10b413a8b4304b2 0x234c3d385b50266) (w 0x3d23c6c5fd0f46 0xa5c159819b0156 0x5c4517893303ae 0x1e3413e82790afe))) (q (q (w 0x9d412c879902aa 0x234c3d385b5085a 0x16d457685fd0f46 0x1e8c12c88d30f4e) (w 0x5dc0d8478d8bfa 0xa5c07882090d62 0x16ec4898195144a 0x3c451c490784b2)) (q (w 0x1e2412c85bb1226 0xb7c3a7496d8f1a 0x5dc3a7c279104a 0x17f43d1879902aa) (w 0x1b5c171890704ea 0x1e343c485bb12da 0x75c0b8874e904b 0x1ac421080b3055a)))))) (q (q (q (q (q (w 0x25b436b82e3104a 0x1e242dd8913120e 0x9643cc81550f1a 0x2ce13a85fd0f46) (w 0x1b5c14b80ab1275 0x5c40eb83070566 0x9e42be857f02ee 0x1e640aa863704fa)) (q (w 0x2cc3bd827504b2 0x1e5439c87a682ab 0x241c5d28a050f12 0x1dec0aa830b032a) (w 0x96413a8b430166 0x10ca059c5fd0f46 0x11bc500415588de 0x6844f642758bfe))) (q (q (w 0x2ce059876e855b 0x9fa210c8ef0865 0x39414545fd8b32 0x1ce62e187a28d63) (w 0x13862cd84e1087d 0x6c220cc67b0831 0x1a242f5467b82e2 0x173423b85e88d13)) (q (w 0x1e3630289828e9f 0x1e120ccc1991591 0x1a3435847998886 0x56c0ac85c30e32) (w 0x2efc3d180b30eee 0x2972059c7990f12 0x268a3d3c7910a22 0x2e82412c6090a7a)))) (q (q (q (w 0x27c2477c5a505a6 0x2c1450b86370612 0x24ee186894c920f 0x253627583e90705) (w 0x25b60598b850ee5 0x271e2d1835b0855 0x178452e49ed8826 0x5742bd86e313da)) (q (w 0x24a4137826b016a 0x2cc3b9815702b6 0xe344a945e18f0a 0x1e543b7819d0ff2) (w 0x16042d1879109ee 0xe3c4a949ed8856 0x13dc3ca876f033a 0x17844f6835b0f22))) (q (q (w 0x1dec0ae857b0826 0x24a413780b512da 0x2cc3b9815702b6 0x17865df87a30f0a) (w 0x271c3c884fb0f4d 0x1b8c3c285e10f3e 0x2d40ae857b0826 0x24a45df87a304de)) (q (w 0x2cc3b9815702b6 0x17865df87a282bb 0x1c343c284510e71 0x1ddc072828b1146) (w 0x5660ad815902ba 0x55c0ad85df04d5 0x2e22059c0b30ee6 0x2cc0ac41578a86))))) (q (q (q (q (w 0x5cc0dc40b39252 0x2ce05988f282b3 0x17820adc3bf0989 0x4d425440b38166) (w 0x178629e8af282bb 0x9aa39cc25f052d 0xbd4192476f8c5e 0xab62dc82ac8ee7)) (q (w 0x14f42e4858115e5 0xf0c1b347778c02 0x2cc3cc87888ef7 0x1e164db89b28167) (w 0x1e323c4c3c516f9 0x16c43bb478d8b52 0x1e462d38aa88eef 0x289a3cac4f71461))) (q (q (w 0x13dc548479989ee 0xa0e2d582828f3f 0x2ca23d1c5b11489 0x16ec48947a78b56) (w 0x244e27f8ba891e7 0x29ea4b6c4f514b1 0x4cc57049b789ee 0x4de09b8aaa93db)) (q (w 0x2b1240ac00b1029 0x169c56c49f18b62 0x241e3048906944b 0x2cc2092c1330249) (w 0x13ec5a24a2f8b4e 0x28e60ed8a989463 0x1382522c5b5162d 0x16c455144e18b6e)))) (q (q (q (w 0x12741d2849e94b3 0x13b42c484f0893b 0x13b62d48b60893f 0x27c2278c06d1029) (w 0x1cc3a548158742 0x1b441749f18f86 0x2ec3204a5d8f86 0x5ac13746418166)) (q (w 0x2a462d785c894f7 0x2a6645188a1173d 0x2a8e20b80d90869 0xa240c682a115cd) (w 0x3fa554c0b30516 0x21a45504aab81ca 0x2b1602181909543 0x40c080809f14d9))) (q (q (w 0x364219409f8166 0x186c23884151593 0x2cc1aa86a10cd2 0x1714591828895b3) (w 0x18444314ae181ba 0x2b5e0678ad695db 0x2c1656b83890855 0x2c5e07482550515)) (q (w 0x10ca4ecc47f13b1 0x26bc4204b198aea 0x144457d8b1c935f 0x2cc6234876a9653) (w 0x3b42458301129d 0x25be4b789f4968b 0x11a43ae4b618a22 0x4bc09c873696fb))))))))) (q (q (q (q (q (q (q (q (w 0x13cc28489dc825f 0x8ec3a041398b62 0x210211dc3f9107e 0x6c38e49dd87f2) (w 0x2e163a380170022 0x2e262d98491087d 0x281258ac5711629 0x12042f44ba1833a)) (q (w 0x122c2104ba98ba6 0x120c2194bbb81be 0x1ab41b94bbf81be 0x120424389109783) (w 0x16542154bc38166 0x4cc0804bc58b02 0x12a25e4c0df178f 0x2cc4d34bcb8766))) (q (q (w 0x27a605989e8934f 0x187a30dc0b30c35 0x2cc315461f8166 0x188605986208c57) (w 0x19ba313c0b30c4d 0x2cc338466f8166 0x19ae059866a8ce3 0x199a312c0b30c49)) (q (w 0x2cc0e246678166 0x2a2e0598a8a838b 0xa92488c0b31221 0x2cc53642a58166) (w 0x26059800894db 0x2b9a070c0b301c1 0x2cc4b14ae78166 0x2eb60598bac92c7)))) (q (q (q (w 0x2dda059c0b30efd 0x66c0db477f85ea 0x189c3318192979b 0x23a6474826a979f) (w 0x20d44248b571095 0x2f4e23f889297a3 0x189c3374bd585ea 0x3ae075843297af)) (q (w 0x290a5ecc8ad0535 0x1a741924bdb8962 0x4ec17a8bd50e6a 0x7c40f3856897ab) (w 0x1a430d863883e3 0x17242d487f697bb 0x19840c84bdf9522 0x5c38541918cd6))) (q (q (w 0x2f8642e801b0022 0x6c25f1c62b0731 0x26c25f2c1b7005e 0x2f9e24f89b182c2) (w 0x2fa633486cf08d9 0x9ac1368027099d 0x5fe0bf84c8899f 0x14bc2f483cd0aad)) (q (w 0x1c54381870d117e 0x11d423886b297d7 0x2fbe0ff853897db 0xa644c0c1951301) (w 0x20725f8c5af052a 0x17fa4c0c2951302 0x16e45cb4bf39266 0x169c067842a972f))))) (q (q (q (q (w 0x122c06f843297eb 0x2fe6229883e97ef 0x2fee28585090505 0x2fe65fd8bf910b9) (w 0x1efa5fdc19d09e5 0x2ffe43e8bfd8486 0x16e45ed4c0189f6 0x141c2d18b689807)) (q (w 0x27644494b698a16 0xb8c1868885180b 0x22f43f84c07885a 0x1c3434688bf180e) (w 0x301e17185bf0e32 0x132202ac0550705 0x13ac27481ab0712 0x302628585070a12))) (q (q (w 0x13140d58389093d 0x1424604857d098e 0x1efc604c50b0a0e 0x30066008869107e) (w 0x1fc418684a10959 0x1c0c2ae88bd07e2 0x217438c87150d1a 0x213c2888c070b7e)) (q (w 0x302443e8a8f1542 0x142410c87bf0486 0x142c1d583a70742 0x2204600832f05c6) (w 0x290a197c33117f2 0xcbc41f4a438b72 0x301e05a890c865f 0x26b412587b30fe1)))) (q (q (q (w 0x10942cd47b384f6 0x96449285b91813 0x302e2d3850b0a1a 0x1c8a606c44d107d) (w 0xa240b38aa10aee 0x115407287b316d2 0x1c6434685a7109e 0x22042df870f0dc6)) (q (w 0x1c8e1d083a70756 0x1ece43488f5098d 0x8ec2ae87bf0a22 0x1e7410c87230886) (w 0x142c28381d503a2 0xb8c6068be10b4e 0x1c0c1d583a1074e 0x302c3f885bf0e2a))) (q (q (w 0x2ff443e832f0fb2 0x2fe44408c010656 0x13ac03084e88477 0x1a4a195c50b0a12) (w 0x292413e859b0152 0xdca197c50b0a1a 0x2922391c6b30d46 0x2b32550c57d0b1a)) (q (w 0x2fe61d583a70936 0x22c25fec4f917fd 0x2d44ff4c018b9a 0x303e6008bfe9817) (w 0x59c47a85150979 0x18c03381b512c6 0x2e1443e81310202 0x6240c782410486)))))) (q (q (q (q (q (w 0xa343ec85770f7e 0x19343718b5b149a 0x171438c870f0d1a 0x74418687f101ba) (w 0xb8c41184fd03aa 0x21cc1d083a70756 0x22fc60749638476 0x258c44285bf0e1a)) (q (w 0x258e11d887305c6 0x258a4a2c5291289 0x258e11d887317fa 0x22042d483311319) (w 0x8644a2888512c6 0x2ffc11d887305c6 0x263427a8bfe931b 0x22f24c6c23b10e6))) (q (q (w 0x213c2e685290d12 0x16a42d687d9110a 0x131c2e487f111ea 0x7441218a9110fa) (w 0xb8c285850703aa 0x1674198823b10e6 0x258c440898d10d2 0xa5c3f8423b8f7e)) (q (w 0xed435e83fa8d13 0x156c5d48477090e 0x13f42948a2b0842 0x193407f43fb9046) (w 0x145448846bd8e32 0x18142d485f692c7 0xa5c5888298931b 0x2ffe228883e9623)))) (q (q (q (w 0x1c0c21b84d70ab1 0x1c3438a88a11532 0xfe43804c0f8b8a 0x2e1410c860b17c2) (w 0xe841d583a70482 0x8ec4c6888117fa 0x21f4288850d0a12 0x303a380c7bf0486)) (q (w 0x11bc42787f101ca 0x17dc2c385b30b6a 0x21f410c85110e02 0x22045fe87bf0486) (w 0x1434284823b131a 0x1c065b4883e8477 0x126c2ff498d90d2 0x8ee11d898c981f))) (q (q (w 0x21742238bbb109d 0x22fc38188db07f2 0x16fc38687151142 0x2ff45ff88810a52) (w 0x8ec4428bff1102 0x9045c2824310fa 0x1efc1d083ab074e 0x217211dc83f0432)) (q (w 0xcac14183830892 0x142c1d3850909d2 0xe8611d88730b56 0xe84141845310b9) (w 0x8ec439850b0a12 0x228445f8b448743 0x2e162e1870d11b7 0x2a625fec5b10bed))))) (q (q (q (q (w 0x39421b4c1181ca 0x2f063158bc09827 0x273614f83691399 0x305643e85110ab1) (w 0x1c3434688a10c59 0x1fc407285c30e32 0x13a40c4819d06d2 0x142c547884f09d6)) (q (w 0x236c4424c178a12 0x305c2dc87f10b62 0x213c1d088810f7e 0x1424285883f151e) (w 0x220459e823b10e6 0x105c2bd423b8742 0x236e07484328743 0x143420985a70b35))) (q (q (w 0x3944814a8f8a16 0x10da481c4770292 0x1d6259ec477166e 0x7443d94c198266) (w 0x1ece285850703aa 0x290e28585091485 0xbbc60dc13b11fd 0x22044428a430fe2)) (q (w 0x86428585090506 0x1efc11d880710ba 0x22fc4e18286983b 0xa1e38c870d0d1a) (w 0xb8c60d49c38b86 0x220460e85b10bfe 0x1424286885d0506 0x8ec40382190a16)))) (q (q (q (w 0x32406186929837 0xad416482790ece 0x16c42ff82e30646 0x201c10c85090a1a) (w 0x1efc0d5819f0476 0xc9c08e828c8193 0x32444282ef050e 0x8ec40382190312)) (q (w 0x32638c868d0d3a 0x39408eca551185 0x1c3445087190d1a 0x22145a2884e850f) (w 0x32427585b10b6e 0x22fc450850b0a12 0xb0c19140c98e1a 0x8ec403821914ab))) (q (q (w 0x16c42ff4b458d3a 0x143417182ef110a 0x2d143ec4c1d8a12 0x30742e180c90e32) (w 0x1d9a064c23b100e 0x114c1c1412d825a 0xcac2748b458892 0x142406488810b56)) (q (w 0x32660d850b074e 0x1efc0648a430fe1 0x228445f89208193 0x220417785c30e1a) (w 0xcae2d885ab110a 0x2fea490c2ef1385 0x270e28585090b72 0x22025fdc509093d))))))) (q (q (q (q (q (q (w 0x2e9c2d588851242 0x1fc45fd818909d2 0x201c28585091386 0x32423787bf0476) (w 0x24845a288809387 0xeac1d385e50932 0x126652187f108de 0x12643018c171101)) (q (w 0xde41bd818909ce 0x1efc4e1883f0192 0x13aa24cc23b100e 0x213c3f884990656) (w 0xda441f83791486 0x1efc064846f1386 0x8ec403850b0a12 0x2ba457189108193))) (q (q (w 0x15bc2e983b503ca 0x28ac2ad8aaf0ae6 0x13f427c85291162 0x32443982191046) (w 0xbbc45f86eb1146 0x1d1a195c23b100e 0x21f412283b5828a 0x2e04193832b8656)) (q (w 0x8ec403821905de 0x1c5438187190d3a 0x136421783fa8933 0x14a445885ef0ade) (w 0x1d1c122887d09f2 0x228406488730432 0xc9a1fdc8bf0dd6 0x8ec4038219028a)))) (q (q (q (w 0x1c0c38c869d07f6 0x1fc42dd884f0e2a 0x8ec40382f50932 0x39430e80fc87f7) (w 0x8ec40382b5063e 0x126617687f0863f 0x1c341fd88850b6a 0x139e11d88070b86)) (q (w 0x1d1c26b82451829 0xa1c0728145051a 0x1ecc27b84e7064e 0x1a7406488730432) (w 0x1c5438187190d1a 0x16d43f885b3109e 0x170c38683fb110a 0x139e11d88070afa))) (q (q (w 0x1a3411d8939100d 0x1fc427387d90e32 0x22142d985b5109e 0xfee2e1870d07f6) (w 0x9ac125824d0d11 0x168c26344e782ce 0xc8c17184e70ba7 0x201c10c850b0a0e)) (q (w 0x1a741fd82c30476 0x201c2e187190c6a 0xb0c40344e78476 0x12442ff46038476) (w 0x221230ec5090a1a 0x4ec42e861d05ea 0x180c191832905c6 0x1c6434e83fb0432))))) (q (q (q (q (w 0x180e11d88070b86 0x1a2611d82f5100d 0xca42b8811b0865 0x21f423782c313ea) (w 0x22142fb86070bfe 0x142428682e30d12 0x22ac38c869d0432 0x170c38688a10e1e)) (q (w 0x86452a823b100e 0x201c2e187190d3a 0x8645b3411b8476 0x201c2e187190d3a) (w 0x248608d885d0476 0xb8c3448c0f1109 0x180c427811b1242 0x142428684e710d2))) (q (q (w 0x46e1fd83ab074e 0x18aa273c1770d25 0x9d4075839901ce 0x173c01583b7079e) (w 0x2c742ae85590ae2 0x21f42888a3113ea 0x17fc237849b0c0e 0xe9c284850d0bee)) (q (w 0x86441184fd0756 0x1b8c257884f07f6 0x1c34450870f1156 0x13dc2df87150e06) (w 0x8645c980c910e6 0x1c6434e823b100e 0x32443984f70b7e 0x8ec5cc880681cf)))) (q (q (q (w 0x173e12c829681d7 0x22140758b810fe2 0x16fc38c869d01ce 0x8ec403821909ee) (w 0x1f641fd80c910e6 0x16943d940e78236 0x18a440340eb90d2 0x3b413a46038476)) (q (w 0x142428687f1062a 0x13dc11d81d503a2 0x1a2644280c910e6 0xa5c171813311fd) (w 0x161454786030d12 0x1f6411d88070432 0x13dc2df870d117e 0x2492301c0c910e6))) (q (q (w 0x142c28682591812 0xe4c1a98a308d13 0x914039840910fa 0xda43a3885d107e) (w 0x23fc14381450292 0x19342578219063e 0x3ac27b85bf0e32 0x8ec40380c910e6)) (q (w 0x5b6013816c863f 0x1fc418f824b0f99 0x39c15a86030d12 0xfec11d8807109e) (w 0x13dc2df87190d1a 0x21cc08d87d901d6 0x79425e40e78192 0x187442e431f83c2)))))) (q (q (q (q (q (w 0x74444283150276 0xbb447f828503aa 0xcac11d88070432 0x201c10c82ed11fe) (w 0x1c54381870d0476 0x32443984f70b7e 0x23cc27381b48657 0xcac191440984b2)) (q (w 0x8ec403821905da 0x13dc2df87190d3a 0x1022195c0c910e6 0x1fc412c829b01e2) (w 0x1f6407583fb0656 0x2f1a073c0e70236 0xcae12c829b01a6 0x30c349806b0769))) (q (q (w 0xad45048279025a 0x1fc4176832311fe 0x39c03181ad0656 0x16fc38c869d0c9a) (w 0x46c3ec80eb09ee 0x8ec403821907f6 0x2632061c0c910e6 0x16cc5ce40e789ee)) (q (w 0x2202075c5090a1a 0x30e061811b97fe 0xa5a096c4f51289 0xb1c48841ad8b0a) (w 0xdbc07789ea8657 0x30e06187be876b 0x9ec3f8824b0d61 0xb0c3ec85a7135a)))) (q (q (q (w 0x213c0a4873f056a 0x20fc0c482190886 0x16fc38c868d0356 0x1efc073823b100e) (w 0x217406488730186 0x1841c240c3981a 0x8ee1618b7a8193 0x2dea1fdc16704d5)) (q (w 0x30c08d44098276 0x46e4aa88bc8187 0x2b62273c5cd0bc5 0x20442f746038056) (w 0x3941778b371172 0x59c0d8468988ee 0x1ece1618bd48d63 0x2cf445c84d712c1))) (q (q (w 0xbbc3448477166e 0x11844f4492181ca 0x25161718c009273 0x14a42e68af90bd5) (w 0x156418e88b092ab 0x22ac37f873113ea 0x144437686eb0de2 0x17ba18ec5cd0a52)) (q (w 0x22e440846ed85ea 0x39447c88b70dff 0x14242b3473185de 0x1824408c0c30a0e) (w 0x14342da89ca9163 0x2e457348f98a12 0x21f24e1c0bf12c3 0x38433548119022))))) (q (q (q (q (w 0x272e01b818281c3 0x170a4f5c4771825 0x102c3a3814711ba 0x15a41f88bff1102) (w 0x20fc28385090186 0x184442e88b1110a 0x12ea458c87d100e 0x9aa46ec4bf15e2)) (q (w 0x14cc2f44a2b849e 0x22c44084a5588f6 0x1bce31286f29023 0x1e7c21780e50405) (w 0x2e4578442f895e 0xd5431584bf0976 0x4044ff802100ca 0x1a7c221884f085e))) (q (q (w 0xe64359865d0cc6 0x21a42578a7d0d5e 0x118423280e716d2 0x1b8c37586db0952) (w 0x1c3c38687170c9a 0x208c27e85c30e32 0x2ffc4408149107e 0x21cc2d88c1681cf)) (q (w 0x217430a874701ce 0x15a41f884070816 0xc6c06185070a12 0x1efc41f8bff1102) (w 0x14242b3881110fa 0x39e43e80c30a0e 0xfda203c5b30c39 0x141e254842f88c2)))) (q (q (q (w 0x1d1e06c80e30c55 0x17462e882bd0bc5 0x13e4408ca4310e5 0x1efc0738bff1102) (w 0x22c60ee891090fb 0x11420b80210011 0x27fc547c2c30592 0x37c19484370866)) (q (w 0x208c43e81331792 0x228438c864d0d3a 0x2ffc44085c30e1a 0x8431044998932) (w 0x27fc0228aaf882e 0x37c33584370866 0x13f443e8bc9153e 0x1c64326869d1046))) (q (q (w 0x22042e1870d1142 0x39c10e822117fe 0x2aba56cc4990642 0x40407e866b009a) (w 0xb945cf84370866 0xc8456c87f101ca 0x13f424c8221043a 0x1c64326868d1046)) (q (w 0x39c2e1870d1142 0x3f224ccbff1102 0xc9421b8433151e 0x12640998bc901be) (w 0x1c3434e864d1142 0x220441185c30e32 0x182c47c449997fe 0x21cc5b6888511f3)))))))) (q (q (q (q (q (q (q (w 0x16fc38688bf1486 0x39c42e87bf10fa 0x12644038bff1102 0x26cc24f88728933) (w 0x15c40c480e70a12 0x7740158aa89487 0x27d451884bd0ab2 0x1c0426b88690a22)) (q (w 0x221409c887309f2 0x15c42ba84171486 0x10cc45c818906d2 0x22fc54c8703086e) (w 0x1a3437188ab1142 0x1c64387870d0e2a 0x12643f880e50b86 0x13f40ea879d039a))) (q (q (w 0x220407388230a16 0x26cc408449997fe 0x1efc2df870d117e 0x2ffc440887d01ce) (w 0xb8c30e88850b9a 0x1264427885d0b76 0x2e245cb83848c3b 0x1a4c2c180f1088e)) (q (w 0x96444888f3065e 0xb0c16487d90ece 0x1c6434e8325056a 0x278440381330b8e) (w 0xe9c2868a07110a 0x2ffc440885d0f7e 0x21f424c884f0b76 0x2dc43f8432f8c3a)))) (q (q (q (w 0x22145ff8881065e 0x213c42e82e3080e 0x182c18a43858932 0x224c44280eb080e) (w 0x7442e1870d117e 0x1264427885d03aa 0xe145ff8881065e 0xc5660b883e81d7)) (q (w 0x2ffc44087bf0b72 0x21cc2948bba865f 0x1c3445f88a1065e 0x2204073887d0b8e) (w 0x134301438597fe 0x12bc51384bb09b2 0x220441184fd136e 0x16dc18a440797fe))) (q (q (w 0x2db41c28873109e 0x171c38688bf0f7e 0xc560738bff1102 0x17fc1d583a70935) (w 0x143444285b505c6 0xe1607584a30a12 0xe141d3c443107d 0x16d45fc4315862a)) (q (w 0x3dc13a4385910a 0x1f642b985711032 0x1d9c15a8ac10bc6 0x143409481410d1e) (w 0x128c2a880c30a12 0x22042da80eb01ce 0xec213ac30d17fe 0x12a45e58a7d08c2))))) (q (q (q (q (w 0xac1c2861904ea 0x14442578b1d1462 0x21cc41f8b6910d2 0x208c27e884f065e) (w 0x22ac37184a30aa2 0x1b6c38686eb0e1e 0x281c44285c70e2e 0x220407380eb062a)) (q (w 0x5245c7402b97fe 0xae1d3802a84eb 0x21a42888465080d 0x21cc38084d706d6) (w 0xda452188850272 0x2a6421b84330312 0x7543ce81cd01ca 0x228438786e30a16))) (q (q (w 0x171c38688bf0dd6 0xac3f880e701d6 0x2662015cbff1102 0xe9c42740eb856a) (w 0x13ec4c6402b8056 0x39c5ff8881039b 0xc56245802b8056 0xc845f483b30ab5)) (q (w 0x39c41184fd027e 0xecc1dd85568643 0xca41108bc3065f 0x179c17982e90642) (w 0x1a74073882309fa 0x171c38a87030e32 0x12042438bff1102 0x122c44243218056)))) (q (q (q (w 0xe9e0958766870b 0xeae02280430c59 0x11e401543b181ca 0x126623c884e880f) (w 0x2d8224dc0df01f9 0x9fc15a886902ce 0x1efc12c89251686 0x12ee45586e301ce)) (q (w 0xb8c5d680eb0669 0x39c061882309fa 0x1340c940eb8b9a 0x300458f828d0a62) (w 0xe6433280eb050e 0x2204073882309fa 0x22ac38c868d17fe 0x121c38688bf0e1e))) (q (q (w 0x291a075c02b0902 0x142e19a827d05c6 0x169c25d80cd074d 0x142c06687668ab7) (w 0x144c2f182b5021a 0x39c06185cd01d6 0x1c3c45587190d1a 0x3ae07281290b4e)) (q (w 0x182c19f82db074d 0x4cc40380eb110a 0x30c094855b0fe2 0x22042e3870f10ba) (w 0xb8c19240eb97fe 0x34c164819b052a 0x31c07e87670d26 0x12ec49380b5019a)))))) (q (q (q (q (q (w 0x1a7438787bf04b2 0x22042e387190c9a 0x22086c5a717fe 0xbb41928a510592) (w 0x3f408080210762 0x208c08687f101ca 0x1c64326868d0d3a 0x22042e3870d1142)) (q (w 0x4363ec80eb17fe 0x1c3c25d80b50935 0x22042e387190c9a 0x23d21d3c5a717fe) (w 0x9fc59282b513ea 0x161c2c682e304fa 0xc54442860b159a 0x1fc407280fd016a))) (q (q (w 0x3ac0868807074e 0x74428487d90b4e 0xac23787bf03aa 0x22ac38c864d10ba) (w 0x39c42785c70e1e 0xe12075cbff1102 0x2174015810d91f2 0x7460998807109e)) (q (w 0x75638a8703065d 0x179c0ea83c91759 0x13f42e684870902 0x22ac073802b1046) (w 0x1c6434688bd0e1e 0x22143058586862b 0x1fc445e82e3062a 0x1424099880703a2)))) (q (q (q (w 0x1a3442e802b08de 0x220442785c70e32 0x17fa0e8c0eb17fe 0xb8c19088850b6a) (w 0x142428682c3064a 0x1c6434e802b08de 0x2ffc440884f0b8e 0x201a190c1d101d6)) (q (w 0x21740158321021a 0xfec0d7410d909e 0x161c30588070586 0xb8c442818900c6) (w 0x22f418a828b0202 0x4343f8824d01ca 0x193431a80eb03a2 0x213c2e387190d1a))) (q (q (w 0x11bc3df80c30a12 0x21745ff88810056 0x2174223883e8187 0x11fc01540c38186) (w 0x30a086c0c301d7 0x169c13e41d1880e 0x3f412580b5062b 0xc343f880dd149a)) (q (w 0x186419682e3026a 0x213c2d985f50bfe 0x1434086888503a2 0xac23785510a12) (w 0x1c64326868d0946 0x220407380c30b8e 0xba433741d197fe 0x16cc24c432185e6))))) (q (q (q (q (w 0xb8c07588850bfe 0xac23785090a1a 0x16d453140eb8186 0x1fc21c2c5090a1a) (w 0x434442838516b6 0x1f640758275100e 0x1c6434e868d03a2 0xac23780c30b8e)) (q (w 0x39c0e68bff1102 0x2442015cbff1102 0xe2c26440c38a32 0x3ae1e7891081cf) (w 0x11e407688b90f99 0x63c1da410d9142 0x4dc1fa8910839b 0x18ac1b78434826f))) (q (q (w 0x116c38341d18e8e 0xe2e1ea88ec870b 0x178a1d3c4870862 0x60435b43b58a32) (w 0x16e42da887887f7 0x5a413944078536 0xb1c1da44998582 0x12ee0d184ee8937)) (q (w 0xc1c185816103ad 0x13f601582990536 0x140e28285030e0d 0x155a284caad10cd) (w 0x296a285c3cb07aa 0xa842f6450d8baa 0x16d414f455b8baa 0xc343be89328bab)))) (q (q (q (w 0xaf451545e78056 0xb9c178866a8c07 0x58c0b082968c3b 0x199629e8bfc8c5b) (w 0x17e62da830d0bf1 0xc92074c0e9149d 0x1312085c10f0216 0xac184468f8962)) (q (w 0x75e01581d68613 0x1caa349c02b12d1 0xac4d147018056 0xb7e01582de8e0f) (w 0x18da395c02b12c9 0xac4f146378056 0x1e7601589f28ecf 0x24ca3dfc02b13f1))) (q (q (w 0xac4c547cd8056 0x1fc6015881c8fb3 0x280a008c02b0021 0xac4d448078056) (w 0x5e01580169023 0x28ea00dc02b0035 0xac512481d8056 0x20fe0158aca9047)) (q (w 0x28d2427c02b120d 0xac4c4485d8056 0x21ce0158a4490d3 0x209243ec02b1211) (w 0xac5f848258056 0x22160158bf29103 0x26c2448c02b17cd 0xac4c048f58056))))))) (q (q (q (q (q (q (w 0x1d7c16d89248057 0xbac33748f98fd2 0xb4631282d0920f 0x2426305860910bd) (w 0xcfc499c2d90611 0xc2419c4965867a 0x259411682350c6e 0x25a60ca863692cb)) (q (w 0xce419f82350611 0x5d428f84c69303 0x5d428f84c89313 0xc2443e833c9317) (w 0xce4183887c931b 0x1e401d4999867e 0x268e2b9826a80f3 0x26a60b1815f04fd))) (q (q (w 0x161a4d8c4af097d 0x4ac4ff49e18a4e 0x27ce12281b693c7 0x26324fcc5110985) (w 0x182c4c082d505ba 0x2606032810085ab 0x2636117823903ad 0xb52501c0df1665)) (q (w 0x37c4f142d5829e 0x16940bc89ac93c7 0x28ae4f1876c944b 0x28d60158235160d) (w 0x215a015c7cd0055 0x1de251dc7d31686 0x250e0b181611286 0x75a521c3bf0725)))) (q (q (q (w 0x9645cb4a45860e 0xbac10e88fe948f 0x2e5c2cb87f8949f 0x298e100819294b7) (w 0x2e92547cb1701d2 0x1b44a94aa9833a 0x2abe4c681b6955b 0x5e4477887d0371)) (q (w 0x2b360cd89529597 0x17aa522c30b1489 0x28ec3f44ad98a62 0x2ebc4f38bda9477) (w 0x97c5574af18b72 0x67452d8b97071a 0x2be60f1826a955f 0x2c1e2f58bef0645))) (q (q (w 0xc8a434c61110d1 0x14c42ac432394d2 0x58c5cb87968a63 0x24b64968a5a964b) (w 0x26643ce822d0ecd 0x25364a684ee9333 0xea59ec9d910c5 0x1e26264803b8f12)) (q (w 0x9644dc84fd062d 0x2da655e8636968b 0x2da25b8ca451261 0x1540db4b6984b2) (w 0x75c11c8aaf1703 0x1fe410a89e707d2 0x97c2cb8295115a 0x27ca557c5af0536))))) (q (q (q (q (w 0x53419a49f380e6 0x14c653485309713 0x75a5c7c6e11639 0x9f413c825b02e2) (w 0x4025ccc2df1727 0xdac3114b9d8762 0x136a5cfc47507e6 0x258a296c52d031a)) (q (w 0x19345e445138a26 0x2eb610e832692c7 0x26625e1c043179d 0x66c4174bd5829e) (w 0x2c362d48b0c97b7 0x1d9c16e85450e0d 0xfa44c68b8097cf 0x2e5c52d825f115a))) (q (q (w 0xbcc191498d833a 0xc8e09980fc85e7 0xf7252dc527093d 0x13221eec48706d6) (w 0x9b25c0c17b06be 0xec5c04bef9172 0x253201dc17b06be 0x16242654b81833a)) (q (w 0x17c44564bf18afa 0x2fce0ce8b97052a 0xd3258dcb1b144d 0x81c0d44bf993ca) (w 0x2fee379851a840f 0xcc643e83310e71 0x2a425c0c5af1701 0x19845f64bfd8b3a)))) (q (q (q (w 0x28640ca83ea97ff 0x16142bf8a050bf2 0x57c0b081b087d7 0x1fe41c681b69433) (w 0x2e841f54c09833a 0x2f8a1f5ca910b0a 0x2f5a5d0c36f06d6 0xda452d4c0d831e)) (q (w 0x2c0e1128b0294b7 0x3f2483c2e5120d 0x37c1914c0f8c8a 0x155c36c84a88647) (w 0x304e052829a8db3 0x15aa60ac2130529 0x6042654c178a7e 0x97c5d24c1b86be))) (q (q (w 0x24d443e81b6983b 0x217c27d8856926b 0x30862a484ea983f 0x308e1af817b16fd) (w 0x30965f2805100e9 0x6c00880170d75 0x30a61218a18984f 0x9ca532c12914c9)) (q (w 0x13e44324c2b8cfe 0x23d4610486590d6 0x305a610c5b103ae 0x16e45ec4c1787fe) (w 0xdd629f837497b3 0x296a616c13f0ebd 0x19341914a5b8312 0x30c61fa84a8985f)))))) (q (q (q (q (q (w 0x1912619c1ed0999 0x15241564c35976a 0x237e0a588de986f 0x29b261cc259124d) (w 0x169460d4c3b876e 0x2ade2dc8ab69837 0xc725dfc415177d 0x16d4442431d89ea)) (q (w 0x2f061a28bc0910b 0x24ea434c14f10d1 0x26a45cc493b8c12 0xee038803a9733) (w 0x2cea1f5c60507d5 0x2b3c5c94c3d88fe 0x2c162d38b049727 0x144a391c3450e45))) (q (q (w 0xd145d0451389fe 0x30fe05e89e29743 0x2f9a001c003151d 0x2a244d34a8f8c12) (w 0x2f9e09f80fc934f 0x2bca4abc9570c89 0x2e72579c4b10a8e 0x1a6445188a10c92)) (q (w 0x8743384b9d8d2a 0x20408c4c418442 0x16242cb82988103 0x21bc27b88789887) (w 0x24064808858988b 0x149c14f82e30bdd 0x34c277849f0b2e 0x22fc4b9843306d2)))) (q (q (q (w 0x311e23b85b91142 0x1e5e3c984f70f2d 0x20e4624c4f71075 0x1ea429e8a129897) (w 0x2242509c16102ca 0x73c2a08ba300aa 0x219650e8864839f 0x2e942cb825f1841)) (q (w 0x2bc2448c19d0f9a 0x13e441d4a1d842a 0x22cc07e4af19082 0x364552826e9167) (w 0x2a5c4d34aa584a2 0x105c06c88b2934f 0x226644c80fc9167 0x1264139816b0165))) (q (q (w 0x246461786de8933 0x12a414e80fc9843 0xa7609a847901be 0x40a617c14d0f39) (w 0x18ac1fb4a8d951a 0x313e1e98bc0989b 0x31460f181db0ab9 0x13445f98b25155d)) (q (w 0x17c3fc4aaf833a 0x8240eb4b259702 0x127c45689cc8413 0x225c2f482e30a4e) (w 0x16e423b8c470ae2 0x1fe24e6c8bf1142 0x300a5c0c351069a 0xb143374a1d943a))))) (q (q (q (q (w 0x9425f42b98572 0x1f3412f829e858b 0x314e127826c988f 0xb8c27985971749) (w 0x108444b83690a4e 0x228445f8433086e 0x27dc21844f38b72 0x27de2f788970a4e)) (q (w 0x197c20b85030ccd 0x7841508193179e 0x2cac10080230762 0x228445e828b1556) (w 0x1c34346864d0c6a 0x93448585c30e32 0x64e07282850fc2 0x27ac54c8a5b0841))) (q (q (w 0x9cc0ed832894b7 0x22fc52d4c558582 0x296e23b80e51142 0x46e17681330235) (w 0x3bc145804d086d 0x189c330800281df 0x234c4004c578cd6 0x6c1a54c5990da)) (q (w 0xd941b083ad002e 0x27360ce89cc98b7 0xa5262ec1491041 0x2abc5484c5f80be) (w 0xd141a38972955f 0x27f61b489fc98c3 0x1204631c4150865 0x236e20b88da98cb)))) (q (q (q (w 0x2aca39ec2250e79 0x19fc5954ab38ce2 0x2f42714c6781fa 0x50612680e50282) (w 0x191449488a117dd 0x2f4271c0fd0c8e 0x166414b4bef81be 0x22845d94c698b16)) (q (w 0x171438c870d0d1a 0x31ae0b8827a9767 0xc62086c8a30219 0x166a18cc1c70396) (w 0x2840924c6d883a 0x15e44b940a184aa 0x30ae6158102824b 0x2fba607ca99181d))) (q (q (w 0x10aa5f7c48b0256 0x2d224e5c4cd1396 0x4a46054c6f891e 0x31c60728c669817) (w 0x2d4639c0df09c5 0x25fc17189e098eb 0x2786072870d050e 0xd3a63bc0a501a1)) (q (w 0x30d419143ad875a 0xda408e4c3585da 0x191424f88a31142 0x39445281010312) (w 0x22842378436823b 0x2296072870d13c2 0x3b445b86ff129d 0x29f24a7c3010dff)))))))))) (q (q (q (q (q (w 0x2b3c3ba49e1895e 0xc941108906959f 0xdac4644c798652 0x81429c4c7b8a56) (w 0x15c444b85398bd2 0x10cc0258722912f 0x9040d7404b8862 0xc0c2f74c7d8e3a)) (q (w 0xae41758bac8bdf 0x31e25d6c6af18f2 0x119c5d642b98572 0x2fc05c862a88cf) (w 0x31fe3558662975b 0xb12640c35b0725 0x130a162c6c702d6 0x1312641c023004a))) (q (q (w 0xef620683bf077a 0x228454c84d3086d 0x202427c88029533 0x24d41838c1c990b) (w 0x321e1778820983b 0x253a4e5cc331395 0x2e44594c338916 0x38c1b784369167)) (q (w 0x2b2620b8ac89913 0x4fc5f386410571 0xd261a488288573 0x173a320c12b0201) (w 0x2c022e7c19d0b72 0x11dc0728921166e 0x2c061718ba49243 0xcda2a6c3e90a99)))) (q (q (q (w 0x22ac57a4c8b8ece 0x248c5ef4c8d8e1e 0x27fa491c19d17e6 0x2bd44024bdf826a) (w 0x2134221883c991f 0x28860678a209923 0x1f5a472c8e50e49 0x48407e4c8f991e)) (q (w 0x6ac19b4121823e 0x6541218c8a9927 0x32562878af49917 0x14fc21e89e50705) (w 0x325e27584ef0536 0x2c6e17f818d1635 0x13ac27480610349 0x326657d8a82834b))) (q (q (w 0xe6406a80db0c55 0x3276030829e9937 0x17e20d6c57d0359 0x1af42e2448f891e) (w 0x24a435882728bf3 0x2b62358c0fd0c8e 0xb340a046bd8606 0x151c1be8ba68283)) (q (w 0x3cc078834a86fb 0x2e2e1668b8a95b3 0x2e9e080802101f9 0x228c3248a510c56) (w 0x274a64fc6950d32 0xfc02189ed0ca6 0x40404584a8807f 0x3945da86450da6))))) (q (q (w 0x274e23283988ca7 0x86c338865308ea 0xc9419382c70576 0x10c5f1421b88c2) (w 0x11d45d3810108ca 0x2ed43248a51051a 0x86c34a86991146 0x26a10dc0e508c2)) (q (w 0x18c211fc40b047e 0x1372324c181141e 0x1e7c0808043008a 0x170c5918a7489bb) (w 0x10c5eb465391fe 0xa345d3810104a6 0x294432686530512 0x1a662e187190d1a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,11438305440071300866067),(4,19949194611137382822494212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,99515802632220),(21,9408663730893022838934),(26,68916520251368112685056157),(29,8855468590207513821317),(31,3468379734762795900935),(36,13208337187768711176199),(37,6936846558568276579038940627583052),(42,963883583378350217),(43,113261375840399),(44,13825794191),(60,59243416400319521383055493),(64,59546533366499309020938384),(76,62871263855893024783581320),(79,10330518992784327770118),(80,423374102791888915),(88,100067639189659),(89,51177427936563469212387987540404125700),(97,2211045120615058287353740191547438),(100,1035941177416278183),(112,262463237744594295481530769412),(115,8707894637619850805385),(116,1396163717401862163),(117,2251609936497483573855380341899308),(119,103374594981762691779411975),(133,1441187619047448597),(134,1860039978256965687),(141,391848905736118325),(142,71939609054679745840807944),(144,153938003746836),(146,12618144956902162350131),(150,4685981958111746310192),(151,85771571437601),(155,435579043897361968613270922097335309008913),(156,631419243840446821342454792354),(160,436896996302168093),(170,1540353673946349590),(171,9445881516149314232496),(172,792728653515522181),(173,9003042556543770403012),(174,193520556818512),(182,1315079681447600149),(183,1315106069726666756),(191,1062975419295572101),(193,810742502202318980),(194,73752887527039391577047172),(195,1026919682631049348),(200,32038674285319895036256262),(201,4464571480832150511636),(204,9076883578782177681577),(210,74357719596934550942761128),(211,1035925232349929606),(212,1035927981531652230),(214,134702926586022),(226,1806001728584532012),(230,108211478896886720403791879),(231,596756922297770352370051809449),(232,1012738319093439253098075930628),(234,1697919189308473421),(235,102266259734690),(248,1085498366040055973),(253,13208337187768912715823),(257,886453928013460644046087569414),(259,1035927981732978822),(260,860289795288826018),(262,633897844481704544924962390160),(264,139654822838458),(269,2150175604651270268315717607882769),(285,544971292596895776),(287,72845197002109745213046920),(291,8855301943827497287845),(299,14646976032994075500562),(305,71333560125763489279221905),(314,1441205211435089973),(315,66522601144340),(316,103366241058964),(321,1121527164602957921),(323,1697904892972613687),(330,104465886920854),(334,53332153073684),(338,262462330902642123870004674578),(342,1071983720276615343),(344,140754199961781),(348,435607954930828453739312737378324975894534),(354,881497936615941464543983828997),(360,262462633392378466706752110620),(362,9408852893622244491421),(367,851279847053607069),(377,115464222261428487545389103),(388,1148524020670759074),(394,103366241173652),(395,628947897897755379059177734292),(396,139650796011693),(398,13245334264205454123073),(399,13134550210374361653293),(400,14905541226988472623148),(401,153937466892308),(405,2150158270771006118245676865765422),(407,1657386792662138957),(408,636375536251859229494211821730),(416,80273342496835),(420,13208949690512576405571),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(426,178125984538628),(430,905331838540906661),(435,1026932878649892996),(440,1468220762757849094),(441,1468229558850871302),(442,9076883578784056991945),(446,1148544913740849359),(449,963883583378350214),(450,1860040528281354290),(451,1035945575865442438),(453,1720444882952773703),(460,15053020595190753755202),(462,923326993851793540),(464,15385134050510213890067),(465,932334193106534532),(467,14094852773211485651023),(468,986377388634980484),(469,103374594950219899986845703),(470,65894242622850078675615876),(472,12618969110134265028615),(474,1711434935388569645),(478,604187283170069174335345115336),(484,1711434936193818669),(493,68629144009654251201440942259461283910),(494,314470019275912684101796749334),(496,1153061706366836926),(497,572023680109404210),(499,1035950524204638342),(501,9408961005853435420841),(507,123314603042287727034376258),(509,8449424029661579591814),(510,277330608654923736974124138512),(515,6752310062980900307046),(516,544988885588344880),(524,262470492332655769768214151186),(528,115465033918161135642271766),(532,1099004218327728277),(535,15053052129185513480258),(563,435580207154417300728231623177097183494173),(574,1585320400517718048),(583,77380661420837475651690679),(585,9445881516150522241214),(588,51177428023221085793878941840464576518),(589,1711434935388610605),(590,139653010940118),(591,130857387475110),(601,15436906723),(605,9076838540037124972679),(612,129757741613220),(615,6247229765882061438279230744051718),(622,7261795921103141254763217124851719),(624,5071206587893929989214439466221718),(625,28412966764657727915606036),(627,208915732987964),(630,140204444623077),(632,8523422693281852891271),(633,1022608294668062850242652594198),(638,9076667379610442629270),(641,227056332455986),(643,1010265461698437987236542169120),(644,1603406818850963524),(645,13577312604388730724423),(646,210015244501051),(649,34156176199688194714189870),(653,13429734148748914294828),(657,131957301805228),(658,130307430383788),(662,108203030288100962167349295),(664,945897415875457571913424764975),(668,7748786679091591283086777245089855),(669,13503584177088541343783),(678,1080995317645107374),(679,1144046262788145326),(685,1720444882952626235),(690,8892398111549998530696),(701,1878068121400131634),(707,1153061708313116862),(743,1040435979809628329),(744,208914457518133),(745,129757741858980),(746,9408695262138332397718),(748,9408969986663605567636),(749,1121499673590669476),(750,15237501552774313558053),(752,1148554810352263394),(755,1148522920622260288),(759,1720444884026638383),(764,544992730993033224),(765,210015244443710),(766,1098994319703179412),(769,169328750534692),(781,1751936540138848260),(782,1783483730917580844),(783,1769950938648330244),(784,1787965337157812228),(785,29319919505397767626555414),(786,1751958533056086060),(787,1823994134176776196),(788,210015244443713),(789,1842008532686258180),(790,135252682399907),(791,2531449),(792,125909249327237),(793,1544782505306415142),(794,3547445),(795,869298644079460514),(797,3252489),(799,3547409),(800,153933574225928),(801,3318037),(804,125906229297285),(805,3514649),(806,3547417),(808,3350811),(809,36572404399325531397685270),(810,3547423),(812,3219749),(813,3252517),(816,3252519),(818,9445881521099398504638),(819,1769972931565568044),(820,14352044320389790793794),(821,1783483730447679532),(822,14499618272979467206722),(823,1819512527466643500),(824,1842030525603495980),(828,3350833),(829,815248301188522150),(831,2531609),(832,3121461),(834,7121298999746523037841),(835,9224480056518695641235),(836,4685968444013389815863),(838,3547447),(839,1099008066954502340),(841,1080989819818573957),(844,2454434025279855001540276064092182),(846,3547457),(847,3252549),(849,3252551),(852,1787978535861379090),(853,3318087),(855,14942340130748496445506),(856,435805977068921852435542229012),(857,14610298737421724516418),(858,80273342496875),(859,92368775725188),(860,1026900988382969956),(861,109960961769604),(862,1720444884832100399),(863,864771401797632064),(864,1143994578694602878),(865,2398346971950310670344),(867,1261037034869424133),(869,73751559406503730701631636),(872,1080944183911415920),(875,1107989974220185750),(876,279807698323500492044639010848),(877,3514721),(878,963850593599782998),(881,3416421),(882,3481957),(885,3383655),(886,1720444884026638401),(887,3449191),(888,3481959),(889,1643872141999194156),(890,2271899778577775274351287710793772),(891,13540387581146570522690),(892,819735405523927094),(895,572008835561537591),(896,1040435979809554582),(897,3481969),(898,77380513828852892863684768),(899,9445818464106672685228),(900,1035908187637710950),(901,1008886589873487968),(904,11437553318590417354774),(905,9445881518900173586611),(909,810728206269186100),(910,657604719426961424),(912,4501491978483175751712),(913,32040297760945562395926534),(916,69827109330999),(917,9003092097790079762628),(920,572008835561562167),(924,1107989974488637606),(925,1387163114612752404),(926,756683909819277361),(927,4464580475937112850464),(931,1842020080779714564),(935,1720444884026662999),(940,4686017987456105054240),(947,869298643609600157),(951,544968543817842724),(953,1441221704109490208),(955,140204444623079),(957,1026930679424852100),(959,175930383802428),(961,1117012568181407864),(962,13245334269153927553118),(964,72543998668459206308331653),(966,140204444229813),(968,118210654806173),(970,13208413748962578186278),(971,1035953269560516713),(972,13208413752811003355174),(974,77378373722804218773110941),(977,9408924972110828724393),(979,9224493560170953719986),(982,38387564223371075929227312),(985,69825498456117),(989,1080989266169765993),(991,77380144655275140729553056),(998,1148522920622260386),(1004,77378373754332164943773841),(1008,1491011),(1009,1040455772025577638),(1016,9408663734191759048854),(1020,1040455772025577641),(1027,77378373745326065200660625),(1032,77380661164111952100982929),(1034,9408924972109419520162),(1036,4464580473187864035348),(1038,77078097884006443927306402),(1040,4464580475937247166496),(1041,815249400767201437),(1042,77077913371533009093001388),(1043,572023677492101152),(1045,9445881516151260635312),(1047,1116972980930379896),(1049,14942340133497879494722),(1055,1085473625552068770),(1063,9408924951217087725728),(1070,9408924972108614082722),(1074,1080990369707925609),(1076,8892344059559316570269),(1081,77380661294713593589498018),(1086,869296994543542434),(1088,75262642858011976906588310),(1090,77078245444448234050519202),(1094,66524816007197),(1095,12618036870511105556559),(1096,9408879909722651959458),(1097,210015244501054),(1098,210015244501047),(1099,945896811412502722554310058062),(1100,3468379737510031573012),(1101,3468379737510031573000),(1102,53332152991752),(1103,188022998622278),(1104,3383639),(1105,3383607),(1106,933484170281939972124926591031),(1107,2287643992258695577620),(1108,210015244525623),(1109,3416445),(1110,130857387319462),(1111,1261055728110796820),(1112,2150158270771006118243477641109550),(1113,423386197285666835),(1114,13023973324872827199510),(1115,12655038443398636167190),(1116,1540282755446104086),(1117,1396149973036736534),(1118,1396163717401862197),(1119,3383679),(1120,3137917),(1121,1540278906820018231),(1122,135802303979668),(1123,1387141674136125469),(1124,13208364209916567396422),(1125,16711581748),(1126,16711680064),(1127,12885884992),(1128,25703686248),(1129,69827109249089),(1130,125909249630372),(1131,2271904730338006202848682145497134),(1132,19647332212727234408218646),(1133,1540282755446136851),(1134,881501563393400308432514744324),(1135,29319919473864323226796049),(1136,14130714927699797540944),(1137,2548021),(1138,3121273),(1139,9076838540038265970854),(1140,1445688469291941924),(1141,968378385771675798),(1142,210015244632158),(1143,1031430430090764457),(1144,9445818439365111021737),(1145,968374537145360519),(1146,1040433780048076967),(1147,13134568226422339821604),(1148,604182446138422438739300499484),(1149,3137857),(1150,2629753),(1151,544971293200875552),(1152,8486529217774857560160),(1153,4685909891719199383600),(1154,1153054011731583152),(1155,14905446628856175190060),(1156,1157565304919687264),(1157,544965795038658580),(1158,1387138925356941332),(1159,314473646385435442613838397520),(1160,262470492037476332793191841836),(1161,1837528577726857282),(1162,1098981675319402643),(1163,134153036538003),(1164,1585320400987488321),(1165,139650191073343),(1166,1148522370866495638),(1167,1148524020133937302),(1168,4685936918815998222391),(1169,5172631017428201203796847507783734),(1170,1098981675453816980),(1171,99517749076101),(1172,3416373),(1173,1099004218328064164),(1174,69822882498114117493244036),(1175,1071983718196240553),(1176,855784546259771542),(1177,9408708777335999340706),(1178,869296994006646920),(1179,28253823080),(1180,314470321470447065917869735980),(1181,9408924951217222000800),(1182,9002835366219214913669),(1183,1720444883154198590),(1184,116010759012502),(1185,140198672515126),(1186,1720480069539733607),(1187,8892371085555798450311),(1188,1098981675319574685),(1189,869294245496037512),(1190,74357461319992925010313350),(1191,69825297309751),(1192,968374537145335958),(1193,1085473624411127944),(1194,4685981958111746310204),(1195,1265541735216627734),(1196,3121529),(1197,4686022493256701952060),(1198,188022998622275),(1199,3449175),(1200,3456759802610970293228846919682433648594952196),(1201,238050106417160),(1202,77380661164108104280064160),(1203,1080994216388403336),(1204,58337644489923968843964578),(1205,1387141674270367780),(1206,13208440776058035019846),(1207,940942028424285317519381069860),(1208,1121496924677243028),(1209,12618144956902162448454),(1210,175926222913565),(1211,11806488200064608370720),(1212,13208364209916567248966),(1213,75566866777478066511241399),(1214,3514711),(1215,124825649627337670324174870),(1216,1261025489326317575),(1217,140754200477877),(1218,140754200461543),(1219,1121526065091354820),(1220,9003096601389706879145),(1221,1085493417432424617),(1222,596756922297743321426036015254),(1223,17181909223),(1224,1148555905367113890),(1225,4501491978482571673632),(1226,3468379737511575330854),(1227,2039976),(1228,77378373722800370482413725),(1229,1441249191900184608),(1230,846763051944345621),(1231,12987016787982039646225),(1232,140754200477925),(1233,1387176309222187044),(1234,131956697792621),(1235,520009945263176619357478466196269366083616),(1236,134152566628500),(1237,9372026978707803414633),(1238,1098981675453816996),(1239,1080989268317249641),(1240,13134550211474074664996),(1241,14093884496544566927454),(1242,114861087431616193937047612),(1243,544994935452770340),(1244,1098977826827509908),(1245,15237582613718174720022),(1246,900799097895395409),(1247,139650863194285),(1248,105563586043937),(1249,421967749342159459622661977500297076244501),(1250,170432825581606),(1251,125908175888532),(1252,869299193499615293),(1253,4949492320208892330055405242056872),(1254,124830114095224165166227543),(1255,170427993702438),(1256,1121523316177813670),(1257,15053020599039849775170),(1258,227055661408326),(1259,1396146124611698710),(1260,139652338819167),(1261,14362534021),(1262,1080973868241920017),(1263,9150553435095270719608),(1264,886471457437845057820200394784),(1265,544992735355183124),(1266,1107994922022486151),(1267,1144046262788087982),(1268,314470321470415540720478142508),(1269,12618144956902162350135),(1271,69521019978091384634785926),(1272,1117003217701371920),(1273,1085478022457639057),(1274,1711434936194211900),(1275,63477573991950504935607605853692813374),(1276,13134590744420476813348),(1277,1040435979809603759),(1278,1540347084392816662),(1279,544992731664138260),(1280,4464580491881843671062),(1281,153937466794013),(1282,1148524020133937318),(1283,572023680109625406),(1284,103366240837765),(1285,1108012517093875847),(1286,124807187701924),(1287,124806717800596),(1288,9445818464106471563440),(1289,132506654630014),(1290,25569468520),(1291,9445818439364506919072),(1292,11812544675),(1293,1040432131183132807),(1294,76775645023141754001875113),(1295,864795044049420444),(1296,125906229543045),(1297,1108016912255041711),(1298,1031427681043259561),(1299,13208364209916567396390),(1300,1040435979809628310),(1301,76772545497200030456143892),(1302,1107986125593821247),(1303,945862036767875206),(1304,544997684097597508),(1305,1148524020133961878),(1306,5172492351217068816115931840487574),(1307,66522601127944),(1308,14021128834667986165805),(1309,67706081564503874487107636),(1310,767600205018338591858888204310),(1311,109963377123391),(1312,5192928280801167231442936556495010),(1313,8744680039376146169992),(1314,869299743725289634),(1315,1040432131384615062),(1316,1098981675319574661),(1317,213310356627460),(1318,170428463505458),(1319,4464621008333423632416),(1320,170428463505427),(1321,123314529255310332684501058),(1322,14093884496543895789647),(1323,991299),(1324,631424987049895369756034728126),(1325,15238051006223510855735),(1326,9150490364358582894712),(1327,125352446664771),(1328,1711437684973281340),(1329,1324114369768120326),(1330,9445602263833277620257),(1331,9408965508355497582782),(1332,1720444884831576111),(1333,1720444882952527919),(1334,342311506240749574),(1335,77077913330981370322133154),(1336,13208337187766832357414),(1337,11252991316006586122306),(1338,1396146124343336982),(1339,1585320401457250321),(1340,3088741),(1341,11363649242107861958661),(1342,886471457437845056170932953120),(1343,544992731664138248),(1344,9445881516150924902576),(1345,13134568226422474448964),(1346,9445881489759759950000),(1347,1603338648727167012),(1348,210015244607582),(1349,519972560299795235629690440237428496515116),(1350,544992731664121864),(1351,631422266228760317861628756125),(1352,140754200461495),(1353,134154848600212),(1354,8892235975917911023752),(1355,115465402853049207104331808),(1356,124825465155388385798840342),(1357,1441221704109482016),(1358,108312969494662),(1359,175926223003680),(1360,135802303979653),(1361,188022327394323),(1362,3209972179399069564947),(1363,968378385771700374),(1364,1040435979809603753),(1365,1261055728110698504),(1366,8892235973167320187015),(1367,75264635322567810335711382),(1368,815244452427899013),(1369,277332120402588641210264829996),(1370,11806488200064138600480),(1371,1085494518957400239),(1372,981902380337037398),(1373,9408947493957323702462),(1374,9076667379610442653865),(1375,1098981675453816989),(1376,106115154485405),(1377,1860056473280430142),(1378,1324087980348203017),(1379,170982581739575),(1380,188022797295635),(1381,8449478080004202184840),(1382,8892199938872742838407),(1383,134153036390452),(1384,1130537659036631188),(1385,869294244891959444),(1386,19647332235249081641074710),(1387,896315842521899142),(1388,7932987261437885997188),(1389,1144046262788169902),(1390,71637304344289428509073540),(1391,1468220762757849127),(1392,544992733677674546),(1393,11437445232199360462895),(1394,11437445226701466550279),(1395,421967749342159459622661963987299036446724),(1396,13208337187768711651407),(1397,92919873732657),(1398,9482770500696165826656),(1399,869295345141883030),(1400,1080990367828877417),(1401,1148554809681158351),(1402,1711434935858372661),(1403,905332389907071057),(1404,11363685274753373192237),(1405,23958855784),(1406,125907236061293),(1407,9445818459157528420528),(1408,1040432131183263807),(1409,111225344855152483302383633),(1410,7748537843896668143750),(1411,520012275326686678888104799910442517905468),(1412,9003096601389706944685),(1413,1099008066954502308),(1414,140204444647665),(1415,9187519006128649724039),(1416,74357424264358147099312296),(1417,1121527164602982497),(1418,14093884491595489370191),(1419,1396163716931960851),(1420,1540285504695230486),(1421,314473646274736963223181254703),(1422,13134590746619634556964),(1423,69827109437502),(1424,66526292500535),(1426,616563963369094323335022846103),(1427,75566940623003906559590578),(1428,4464621029777122041892),(1429,1387141674270367764),(1430,4685909874124798509078),(1431,544992733207724052),(1432,136349911810145),(1433,153935184896022),(1434,1261061226339942420),(1435,103670074941846170930438166),(1436,9445881516150320775343),(1437,1585329197751713809),(1438,1144037465016746079),(1439,170437120548914),(1440,1261038135790534685),(1441,1031424932129874068),(1442,76775866442592144233513108),(1443,544997684567384131),(1444,9445881521099398504670),(1445,3539065),(1446,188022327369750),(1447,4464580495730872451108),(1448,2302073),(1449,1067452079008948356),(1450,1085473624411127972),(1451,127008962584740),(1452,129757741654180),(1453,170428463505461),(1454,19647332212729983992594454),(1455,10330541490440828493839),(1456,114861087454134192073834532),(1457,170432825581621),(1458,238052790689845),(1459,1441205211435089968),(1460,74356059200793093166407842),(1461,9445818464105330450577),(1462,1720444884228038750),(1463,69827109306430),(1464,58337423092961339508015254),(1465,572023680713678910),(1466,66522601144328),(1467,175926223028284),(1468,175926223011895),(1469,544971293066657824),(1470,117658213949526),(1471,1099005318040944804),(1472,69822218352273219801628804),(1473,131957301805245),(1474,69827109249079),(1475,96768365756453),(1476,7121298999746992775313),(1477,169328482099229),(1478,8449559153044570308740),(1479,15200626082875104337956),(1480,1040432130579267720),(1481,9002857884217687482516),(1482,7932955736241568268438),(1483,1040432131183288470),(1484,9002826355171669549204),(1485,905316444975431813),(1486,11843201538727830798343),(1487,34155954870289456265691158),(1488,262474421489161483201370275844),(1489,1085494515534733448),(1490,1040435979809603750),(1491,153933775552517),(1492,1720444884026613847),(1493,1148550411634393254),(1494,1842008535035191302),(1495,1040457421293019305),(1496,1121496924677243037),(1497,36573843389496062011432982),(1499,13909236889828251287559),(1500,1468229559052197894),(1501,1720563082667606103),(1502,596759038729710496407606395012),(1503,22951977047),(1504,3763487110841554223108),(1505,30830043577577798159638532),(1506,15235317908),(1507,153935990145032),(1508,153937466892296),(1509,1585320401457225760),(1510,824255500174557319),(1511,30830043577577798159613956),(1512,963860487056687190),(1513,210015244525630),(1514,77379554359464781218594973),(1515,262463237744553761983627837444),(1516,1071983717189468310),(1517,74960153085638142573183096),(1518,2435051291319650533380),(1519,544992736026214420),(1520,1008926177124515936),(1521,262470492037476332790507159556),(1522,96768366002309),(1523,1261043631737978900),(1524,32040076400016677881266204),(1525,113945944521174806136946767),(1526,119687567288493311217205314),(1527,572004985458827293),(1528,135805055565988),(1529,9482774998797564321942),(1530,115461875736709),(1531,188025011888210),(1532,74356280534697629862477956),(1533,277331515939669825596911108140),(1534,140754200338615),(1535,89162190343223924555874370),(1536,1720444884228038718),(1537,1071983720276615337),(1538,14094456504275717333054),(1539,1387190602537803812),(1540,8523413686082799534249),(1541,725161461743943702),(1542,17614360195764928077432756408097587204),(1543,28412966742131483441545236),(1544,1860038328989442086),(1545,9076622340864584360083),(1546,1076464776828543126),(1547,9445818460256972906672),(1548,572023680109387824),(1549,1031448572972146821),(1550,8523265057398552051848),(1551,8855464099249048592480),(1552,436896997979987988),(1553,9003051565391755419781),(1554,60452784995845011122815113),(1555,119860593524936),(1556,132504104542371),(1557,2213847999418753777672),(1558,1008892084880941089),(1559,77378373722804218773086353),(1560,12986944728737727643665),(1561,8523538487),(1562,423386198091161620),(1563,1148544913941913775),(1564,100617462030469),(1565,37934560591878),(1566,1585336895406874641),(1567,544992735355379741),(1568,15089945617330784911409),(1569,124807321936022),(1570,9371981942711529709673),(1571,631423775873356776761120276630),(1572,1035937873579024485),(1573,1035953272043544681),(1574,2292174757820739162940198124306436),(1575,3763563672035219521540),(1576,13577312602188096577573),(1577,1387141674538803220),(1578,96725429056282854917668884),(1579,4516322870451773115206901572833039801252888580),(1580,9150611986836617986135),(1581,125908712800453),(1582,4464580493529634553916),(1583,896320791733649543),(1584,1540300898059345987),(1585,1540282755714834454),(1586,1540300897656692758),(1587,2213857015963857371156),(1588,116011228913830),(1589,9002857884217955950761),(1590,9224480056518695936178),(1591,77380661420846272550281435),(1592,3210003715043231006740),(1593,3468379732013882802196),(1594,5497553120163201982496),(1595,810733704968315012),(1596,1000352269977598010409483690016),(1597,108203030288100962368938063),(1598,3914923527414523554018344265875472),(1599,2679079),(1600,1031438677367636104),(1601,13134568226422339477509),(1602,8855473088856117289024),(1603,38387859353240413409828896),(1604,1540287703718486023),(1605,5192893603971444565228516766138525),(1606,1697924136976261173),(1607,14020390286111949029483),(1608,876630),(1609,77378373754336013704290469),(1610,1711498158716493877),(1611,609139345632452562191188902054),(1612,4464598511778985189444),(1613,32039854985043497655132164),(1614,74356280566225577106915463),(1615,1012731970867714610004028997638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721405,get4 s2721405 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721405 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24dc3928afb1369 0x1e7e56186948e4b 0x684380821517b1 0x1d9c19c4701838e) (w 0x29407a4937829e 0x15cc64a84c893db 0xb0c139826d02ce 0x1dbe161876e9587)) (q (w 0x15a257dc6371725 0xd9c2154b238a4a 0x341f48b13176b 0x114402f83830736) (w 0x36057859f014a 0xde40b0816509dd 0x1ada589c78b0b6e 0x325600a800f0032))) (q (q (w 0x32862e688d10bd5 0x5940b080151299 0x5940af85d2929b 0x57c46a87868ba7) (w 0x57c46a4ca382ca 0x23444764ca582ca 0x5940af892a994f 0x57c0e484c70a46)) (q (w 0x19d4113492b82ca 0x15742ab81ff0cce 0x89a654c511057a 0x7414046798cf2) (w 0x2b7c26c4cab8eea 0x169c13f4adf89b6 0x1dd405a815f02c6 0x32be5f68a00995b)))) (q (q (q (w 0x1a9434f878b0e8e 0x11942ba83550886 0x1e6c3c084c3097a 0x32ba658c6e30f0e) (w 0xd543c5869f01c6 0x15c42328c3b0886 0x32c4134872513ea 0x2e42e3870f1156)) (q (w 0x13ec2888cad017e 0x20bc3c3879b0f02 0x32b600a8019001e 0x223c0e884610731) (w 0xebc45089c70826 0x13342e185230e1a 0x168c1ad878b0e12 0x2fc05c844316ae))) (q (q (w 0x5400780190392 0x1e6c3c0816502be 0x16944954165816a 0x32b43c981650eea) (w 0x3c41787870aa2 0x20620b2c0150032 0x1e4a266c5730bbe 0x25143d445df9946)) (q (w 0x291c3848943052a 0x5400780190df2 0xb8c13a479382c2 0x1be43c98b950e36) (w 0x2f7406c80d70dba 0x34c0208c831606 0x22fc38180fd0206 0x1c5434e864d0dc6))))) (q (q (q (q (w 0x171c38c870f0e1a 0x1e040b081630292 0x5942ef84fb0a22 0x5400c800f105e) (w 0x57c63e40d9992a 0x5400c800f02c2 0x18c06c877d192a 0x1e4c0a389fe8f27)) (q (w 0x5942ef84fb01aa 0x5400c800f105e 0x177c27d80d50bf2 0x64007882f02ca) (w 0x18c63e45f9802a 0x644ff80ff028e 0x5840af8015001e 0x20662e387190c9a))) (q (q (w 0x12a42ab846114a5 0x18ac3c983f908ca 0x1e6c3c0804101f2 0x1c5438187170db6) (w 0x1df42fc88190b8e 0x13ec2888c9501b2 0x3c41781650bbe 0x40a06cc0150032)) (q (w 0x193406c80f9826a 0x177c27d85c70e32 0x64007882f02ca 0x320c07c40d9802a) (w 0x1c64387864d0dc6 0x13ec28885c701b2 0x6441781650bbe 0x29ea06cc015001e)))) (q (q (q (w 0x5ac49486e311ee 0x596228878681f3 0x33417040d981b2 0x58c0e48acf04fe) (w 0x7263ba81d302be 0xad416182c91955 0x74e0af801502c6 0x1aea2efc4430d75)) (q (w 0x144439245f9888e 0x8940a283288f03 0x1e3c22687868f27 0x113435d40d981b2) (w 0x20665b287188f37 0xe8c1d48443184d 0x24ae06c88f7873a 0x1aea4a1c24d16b9))) (q (q (w 0x324c4d649458896 0x294e12c8b69052e 0x1caa53dc6a315bd 0x2a32567c3510b46) (w 0x10440a3839300c6 0x308411344118e3a 0x28e40ff86670cea 0xe4c1f885570aba)) (q (w 0x1544208808700e6 0x1adc1a6834b0d6a 0x1c5438186e317c2 0x171438788ab0ba2) (w 0x24ac55c851109f6 0x3641d4839d0746 0xea41ce83a3184e 0x2442043c82f01b2)))))) (q (q (q (q (q (w 0x87c111822788ea 0x11942ae84a908c2 0x89a10fc14707f2 0x12a40ff846508c2) (w 0x2bda111c5570aba 0x1c74039834d0696 0x1c3c45585d1043e 0x1c5c36d87150e06)) (q (w 0x2ae427d85110b8a 0x309c35a83411256 0x3641ce83a30752 0x28e411142278d6e) (w 0xd0435a82270aba 0x1c0c38b86db0dc6 0x1c3c45585d10e2a 0x2ae428884fb0b8a))) (q (q (w 0xea41ce83a31256 0x5a44d1422381b2 0x9aa113c3c90596 0x12f425385771952) (w 0x22ac11386e30a22 0x129407b8a00844f 0x22ac4fa8571099a 0x104627d85c50e1e)) (q (w 0x89c2088269010d 0x174410f82230292 0x18d445586db0e06 0x1c3c38b87150a22) (w 0x2f8427d85c50e32 0x1ad4228844d105e 0x309c4958ab90682 0x3641ce83a30752)))) (q (q (q (w 0xd2c2a88acf0d72 0x10aa043c0d9073a 0x87e2d38469003a 0x1c6c2268be1069e) (w 0xea4613834b010e 0x21e06c839d0746 0xafc16785311221 0x10d2111c46b08c6)) (q (w 0x175c63642278ae2 0x71c18782e084d3 0x56c39542bf8552 0x144c16785e282b7) (w 0x17450242cf8ce2 0x27d2170c2591466 0x14442e68beb0446 0x1c3445f870f1156))) (q (q (w 0x187a111c7150e06 0x22f4004439d8172 0xea614287e101d2 0x10460018bff11b5) (w 0x222c266c4511089 0x26c1f280908aaf 0x26822aec14d07cb 0x19fc080461f8c1e)) (q (w 0x187a33fc0e512d6 0x1474262461f8b5e 0x8c611887669257 0x27d2519c9570201) (w 0x18d4393826b0ae6 0x144458e86e90dca 0x1ba605c8bce8dcb 0x222443789ab16c1))))) (q (q (q (q (w 0x27d60bd87c48e4f 0x21e462284af169d 0x2bde2218844959f 0x2222567cacf10dd) (w 0x77c5bd4b039652 0x66c3604b2983ca 0x2da414b8b4f922e 0x2d7612c85a70f52)) (q (w 0x2c0c53f806312a5 0x21e462282930256 0x21bc52285cf16ba 0x1ea40bc817102ee) (w 0x2b043b680d302ce 0x2d8605b8a6c96bb 0x2d762ab8b5d0f89 0x294422841f138d))) (q (q (w 0x12c43f14b658d82 0x13e44a98888972b 0x17c5ca88790f8a 0x2d925ffc05d00a2) (w 0x2dd24facbff13ea 0x27cc031874d0262 0x26ac622819d12a6 0x34c4fa87c5108a)) (q (w 0x2aa405686c093e7 0x5d45d78a4500be 0x27d63e280ad8f52 0x2d9605e82cd04e5) (w 0x7bc048855d00ad 0x60a02bc1c703ce 0x1d3402b8a450d0a 0x4a403189db0262)))) (q (q (q (w 0x34c3d489ff01fe 0x18d45b2876d0c9a 0x1f744f985c50e32 0x204215405782ce) (w 0x9040d583310b16 0x2065228999066a 0x218c2328ba1113d 0x27d443c8081029e)) (q (w 0x1ea40c381830b46 0x18d45b2876d1106 0x22845df81670e32 0x2463ee85c50e1a) (w 0x188425483cb0d65 0x1944ec8465113e 0x53453f88630e9a 0x20c44418129029e))) (q (q (w 0x7bc08c8855177e 0x1c3445080d30122 0x2d943b687170db6 0x27cc2e287190c6a) (w 0x2e405a816710aa 0x276c3ee8057017e 0x22ac48985e280af 0x9440e888788123)) (q (w 0x7e42898889156e 0x10d41e9809108ae 0x22e45e287670bc6 0x1db42b98579049e) (w 0x22ac4508b6504d6 0x1c64387870d0c6a 0x7c01c80370b86 0x21540b388310f52))))))) (q (q (q (q (q (q (w 0x15c15a87dd01a6 0xe62ab8af716ba 0x10d40e883d30121 0x15e412888b9017e) (w 0x228413582730ae6 0x1c64387870d0c6a 0x60c05688790b86 0xad40f68039030e)) (q (w 0x34c5ae87dd00ae 0x2bdc42a81671062 0x2d7c09340398aae 0xb8c3a680df0952) (w 0xcdc617812913b2 0x218c12188551332 0x21e202bc7a910d2 0x2f2c0ce8ba71742))) (q (q (w 0x37c5df889f1592 0x4a419989d9052a 0xff2048c8551106 0x2f2c09383cb0112) (w 0x4d444f81010952 0xb8c06f8bbf08f2 0x218c02b8091066a 0x1ea42a8824310d2)) (q (w 0x15e42a88311106 0x5344ec899f0e99 0x128c30989990252 0x202048c8890f52) (w 0xcc0f781870b46 0x2c0c43740338232 0x101c52284f902ea 0x1b04125819b052a)))) (q (q (q (w 0x2d401b80c504de 0x244431814f0066 0x16f43d480571112 0x1c3445086550c9a) (w 0x2d943b687170db6 0x1f742e187190c6a 0x2dc43b3403382ce 0x1db43d4803303da)) (q (w 0x170c38c863516ca 0xce3e281670fba 0x24c414a8637169d 0x1f140b88177148a) (w 0x1ea401c80330b4e 0x2e4a019caf70aae 0x65c19a8c451816 0xe60bc81ab033e))) (q (q (w 0x15e4228aad1355 0xcd4066822d1725 0x27fc4f181290eda 0x2cf456440818b4e) (w 0x20c43b68009029e 0x2c0a048caf710aa 0x24405b8bcf12a6 0x4a453f8ba700c6)) (q (w 0x7e4116828b066a 0x2d413e8b930496 0x1a3432688a10102 0x15c2e287190e1a) (w 0x3940b388310072 0xcc3fb8af710aa 0x5e443782650aae 0x169c48b86c1007a))))) (q (q (q (q (w 0x334515403982ee 0xa24125827d016a 0x3942e287190d1a 0x251c62240578b4e) (w 0xb8c02b88451356 0x155c48b86c10072 0xcc3fb8af710aa 0xe60bb81790b4e)) (q (w 0xe6202bc7071355 0x1b8c022862b150e 0x122424180bb016e 0x278c53f870f050e) (w 0x4ac02b85c51766 0x220c171832d042a 0x15e43780e51062 0x26dc040c3b914d9))) (q (q (w 0xec45d18879159e 0x27fc53f80b700c6 0x1a3443780e502ce 0x171438688a10e32) (w 0x2462ab8af710aa 0x4a409a8aed0679 0x1b8c45587270122 0x15c15a85c50e1e)) (q (w 0x18dc11682db0eda 0x5e40b880390f52 0x2bdc42a80330fee 0x127a02bc1670aae) (w 0x23d45d18541071a 0x15c42289ab188a 0x5c401c863705a6 0xe62ab87a902f2)))) (q (q (q (w 0x8045e7804d113d 0x1a3445088bd0516 0x218c05c87190e1a 0x20c4226890b0b86) (w 0x2b9c422824d01ca 0x2e405f82cb057a 0xa2c486896b0402 0x220c3468635117a)) (q (w 0x2d2c12680e51062 0x10da02bc7dd02ce 0xe402b4091823e 0xcc3fb8af710aa) (w 0xf4c39140338aae 0xce01987c48073 0xe202bc24d0edd 0x116c1138433176e))) (q (q (w 0x12e42f183b70ae2 0x1c34450870f1156 0x178c2b784c08073 0x4fc00180c0815b) (w 0x41d881011556 0x199c321865f14c6 0xbac172828b120e 0x2b2001c0e50512)) (q (w 0xc16385190072 0x1b8c38c864d0d1a 0x1c34450870f1156 0x13dc02b80e50b86) (w 0x241c09a86528073 0xb243578be91222 0x130422b83b7058e 0x1b8c41888830bc6)))))) (q (q (q (q (q (w 0x5e4437870f1156 0x1f140b380570fba 0xf4c12985770ae6 0x39445c8579086a) (w 0x21542e1870d1142 0x155c019880d15ee 0xb244a4876c815b 0x1f742d3880d056a)) (q (w 0x220c01c824b16f2 0x21bc2e187190d3a 0x203402b87dd02f2 0x155c57b88550066) (w 0x29b201cc7c502ce 0x95405684bf0a2e 0x21bc38786e30aee 0x193459a87dd02f2))) (q (q (w 0x1f1409a8a7f0762 0xe4072816700ae 0x1c3445087190d1a 0x203457b88550b86) (w 0x2f3a056c5570066 0x1a344db8a870822 0x228438786e30e32 0x244205dc5c30e1a)) (q (w 0x146428b800313c2 0xa2c17282eb0176 0x2e9c1d880ad0512 0x220c09a846114fe) (w 0x1c64326868d1062 0x1b6c38686eb1142 0x21bc07285c30e2e 0x203402b87dd02f2)))) (q (q (q (w 0x155c57b88550066 0xe01c87c502ce 0x2114001844d10c5 0x208c164876c8007) (w 0x1ea410c822f16f6 0xfc44ec84a88073 0x185409a80390ada 0x1b6c2de844d10c6)) (q (w 0x1f7440685c30e2e 0x2b612588450073 0x19d407189810455 0x7f433786670c4e) (w 0x4cc05dc329064a 0x9441278273017e 0x220c3e280ad0586 0x193434e81671062))) (q (q (w 0x21542e187190c6a 0x144428c8889101a 0x143c2ab803315ee 0x38c41988b8815b) (w 0xc940fe866f0c4e 0xeec0998b290652 0x9441278273017e 0x1f140bc87dd0586)) (q (w 0x20c444180ad10de 0x1c6431a869d02ce 0x21542e1870d1142 0x155c019880d15ee) (w 0x1db42d38abe815b 0x2bd415a82c90fba 0x22ac2b980ad0bc6 0xcc40685c30e1e))))) (q (q (q (q (w 0x2b600187f70aae 0xad41648abf0ed9 0x1f742d380030fee 0x20340b380ad0ede) (w 0x2dea060c5570066 0xcc40680c10266 0xad449240c18aae 0x3342d380030fee)) (q (w 0x59c056876f0fba 0x38e2ab8033101a 0x1f140bc80390e4d 0x1c3c45586e3108a) (w 0x1dbc3ee82590b86 0xcc4068167015a 0xc3fb855715ee 0x2e8a01cc0e30a1e))) (q (q (w 0x1c9c5e4887900c6 0x21bc41182b5136e 0xe43e28179124a 0x1c6432687a9019a) (w 0x170c38788ab0dc6 0x1dbc3ee82590b4e 0xcc4068167015a 0x1fdc2ab8af710aa)) (q (w 0x28e405d40398006 0x21bc3938c450aa2 0x20c444181790b9e 0x22ac371864d02ce) (w 0x1a7419282e30e1e 0x2dc3e285c30e32 0x37c54f8323174e 0x170c38c864d0d3a)))) (q (q (q (w 0xe43b682c9027e 0x2b43b787dd0182 0xcc40680030fee 0x155c57b885502ce) (w 0xce2ce8b7e8007 0x1c3c31a88ab1585 0xd9403c40398e32 0x2b627d85c680f3)) (q (w 0x25b2060c20d0bed 0x29ec33540e3863a 0x1c044f38bd8823f 0x2c06841ab887a) (w 0x144427a8a8281a3 0x7b63b3833a83a3 0x83617c82ff05a1 0x1bfa196c5410e0d))) (q (q (w 0x16744c2438d88ee 0x1e741188806886b 0x116e2018afe8463 0x1f3a241c147146d) (w 0x5ec46a44b98886 0xa2432f8a62897f 0x18245a444c18516 0x836177820c8aaf)) (q (w 0x1a3a10dc1490435 0x223c488455d8a3e 0x1260248ae48c87 0x572342c47f0dd9) (w 0xa3c21f415d88fe 0x1340c8428f8b32 0x1bb62058b6a8d1f 0x17b237fc06514fd)))))))) (q (q (q (q (q (q (q (w 0x52464345398a72 0x984078829a8e03 0xddc64047278b76 0x314215474d80da) (w 0x1e762d1835b083e 0x3420f0c1e10985 0x77419340d18026 0x52417786990e02)) (q (w 0x130e2e387190d3a 0xcaa380c1dd0d31 0x2a7c5b3832905e2 0x22ac4da432b8292) (w 0x8542a748078dc6 0x7ec26e8bd69067 0x2fc1ce41fb895e 0x17fc2c98296873b))) (q (q (w 0x7a410445ff8b6a 0x2ac44b842098552 0x242a434c177033a 0x1b1e36380bf0046) (w 0x23d63e880bd0eb9 0x73c1cd83df1645 0x165c411822f0332 0x16ac22884450506)) (q (w 0x960128354839f 0x35606a80db0c41 0xd5617882e70c49 0xf7e2dc837b0975) (w 0x6841568215053d 0xaa449242ad8b72 0x244c0578a289227 0x28a2054c5a50152)))) (q (q (q (w 0xaac1578925014a 0x12c42dc80a90b36 0x26b2054c5a504b2 0x75c0be84c703e6) (w 0x642d284b10342 0x96460942ab8152 0xa02489c5b90556 0x16940be84c703e6)) (q (w 0x251c51181d6928f 0x2a415584eb1226 0x96425885b90032 0xaae5c086b68153) (w 0x2c22489cca51299 0x24ac00b49498b4a 0xabc2cd841d18b6 0x13941c1805f053e))) (q (q (w 0x25240eb85a504b2 0x16e448984b1156e 0x18c41a542af8a7e 0x2ebc35b44e58996) (w 0x13bc0d184e50302 0x12c42d280a9055e 0x1392157c5b91226 0x13a40d1834d0302)) (q (w 0x2a42d284b109d6 0x1b4229fc5b91226 0x13940c086d1810e 0x109c26541818b4a) (w 0x1f342cd817d128e 0xab414f89e70be6 0x6040d187e300be 0x2a42d282590962))))) (q (q (q (q (w 0xab629f85b91226 0xabc1ef8c1b0555 0x16e4489853f055a 0xfea155c0a90962) (w 0x12c405484e502f2 0x6c435b42ad8b4a 0x1e842e984eb0ac2 0x3c0af816101b2)) (q (w 0x16e425880a9055a 0x16e41c084ba8153 0x12c415580a9055b 0xaae06c87a08153) (w 0x84610883a50a9d 0x9a62a38269002d 0xc5a157c0f31435 0xc5e12c89b90fe2))) (q (q (w 0x2e521d2c13316e9 0x1ce21fdc6d10346 0x316c26244278f9a 0x5d462381d68977) (w 0x13962dc8b7f186e 0x1fc08a84ab078d 0x42429080d11396 0x250412f87cd0856)) (q (w 0x316c27289e5052a 0x2a425885b90b46 0xaac0d1801700be 0x261a03fc6d107f6) (w 0x2abc62d803316a6 0x2a403f84550b3a 0xfec02f837b0702 0x168c25d407f8da2)))) (q (q (q (w 0x34456e803281a3 0x261a084c4b118b6 0x15721e1c3c50786 0xeaa1e3c5a306b6) (w 0x1c3445087190d1a 0xdcc63f8a628757 0x2c1c1dd86f686e7 0x1a7422b85cd0bc6)) (q (w 0x22fc38788ab0e32 0x281c1ec85c10e1a 0x2d543b843fb9942 0x3643d0816102be) (w 0x36450987a08957 0x12ae255830881b3 0x74c25dc5a70ee9 0x12ea272cc5d04ea))) (q (q (w 0x23220e9c1d30586 0xea225dc7950a76 0x22bc1468ba7009a 0x193434680e5050e) (w 0x168c59342878e32 0xe961d287c8851b 0xea6449820511d9 0x245a29dcc290555)) (q (w 0xb64635453f8b4e 0x157606786488a8f 0x1e2247c5d7091d 0x1341b940798196) (w 0x15862808ab286e7 0x248a1eec53307b9 0x26a418b459b8b56 0x174e05c8aa4862f)))))) (q (q (q (q (q (w 0x194a324c0e5181d 0x16e464b465385d6 0x88e27d82228d6f 0x1ac226ec4f709b9) (w 0x50c23346b1817a 0x7ee27b81fa8287 0x26c049820b0109 0x291443e867a810b)) (q (w 0x14ec0ce85cf060e 0x98461186d08127 0xc1e27f8c8e8417 0x119e30385d718dd) (w 0x181e09982c70d31 0x1fe40cc85811731 0xb3c23641998b72 0x19a436783990b9a))) (q (q (w 0x11b60e38a1e859f 0x1dfa33dc60f1305 0xa5a367c62911f6 0x12ac4784739948a) (w 0xb3446347718c12 0xa8c15082888eff 0x16dc25888e68513 0x1e8609988268547)) (q (w 0x1e7e17a879f0ee5 0x23b21c5c3d30715 0x132a1e6c3cf079a 0x168c0bd8365178a) (w 0x1f8e4c481d687a7 0x1f8a3f8cc431262 0x1fc23f1c59704be 0x223f8c29904be)))) (q (q (q (w 0xeac5d380fd11b6 0x1c64386864d1142 0x11e409a85c316ea 0xa9c2bd482788d2) (w 0x186c12980a314a2 0x78c46e86570c4a 0x12bc4d88a83004e 0x21f40d840a38dc6)) (q (w 0x2a42153c17911de 0x1c40ac461b8c1e 0x67460486b682b3 0x30240d580548c4b) (w 0x1fe443e893507d2 0xfac2cb825f115a 0x5ec0dc4055833a 0x290428f84aa87d7))) (q (q (w 0x195e12186091056 0x7a406087050491 0x306186833d0672 0x2a020f4c0410755) (w 0x290c26242498c12 0x15fc568433986b2 0x15fe2c185fc8757 0x130a2c1c25912a1)) (q (w 0x130e14287e101ba 0x29322fec4f71931 0x67460e46b78602 0x11d423889d28e0b) (w 0xf1429245078a0e 0xc7c27343c583ea 0x21f645586e30a32 0x1f3a456c4770751))))) (q (q (q (q (w 0x19a452548c7889a 0x1cc623b873091b7 0x239e15d825315a9 0x62c36d8c9f0a0d) (w 0x8745b388d90d36 0x2e720c5c14901ca 0x1a7454d48d981ca 0x23ee54589110e6a)) (q (w 0xa142cd843d175d 0x5cc5cd459b8bca 0x245e59484e69227 0x41c09180471771) (w 0xe6435986510d46 0x2b2444f8a9702ba 0x195445088bf0db6 0x11dc38c870d0e2e))) (q (q (w 0x134417d85c301be 0x1f2c46587db0b9a 0x11a423284610fae 0xf4402387228247) (w 0x12a406f8127113e 0x1ccc32a895f0db6 0x48c2f687350e5e 0x1734268846108ca)) (q (w 0x1f7409a87d708ee 0x37c2458b18808f 0xf4646387d28247 0x12e43e84047808e) (w 0x1f8a023c0470973 0x244c49646518b0a 0x1dd401587cf033a 0xc40bf402b808e)))) (q (q (q (w 0x8dc0f580e700ea 0x22440ba81b11722 0x39e0ce8baf00be 0xe9447f806315d5) (w 0x2aa43e482e30266 0x244c38d8261140a 0x39c3e784f11122 0x1f6c3ba802b01a6)) (q (w 0xae0ce80471196 0x11e0eb899112f5 0x10da015c02b0f55 0x2e9c5d0417f81be) (w 0x227c06f8ac903d7 0x118411bc479026a 0x2284278c465074b 0x1c64386864d0e37))) (q (q (w 0xac3ea87d70b86 0x3202015c8cb0fb6 0x12e23bac40b00e6 0x194414c402b8056) (w 0x1c41f547ab95de 0xb5411880c087d7 0xac1e840c18c16 0x8c623985128057)) (q (w 0x1f2c16ac0e5104d 0x232c3ed802b0f8e 0x922015c4b90fa6 0x37430343d18486) (w 0x14c0d4447396f2 0x5d40d881b90353 0x231c01544b98472 0x181e2938b1e8057))))))) (q (q (q (q (q (q (w 0x2f2c25481dd01d5 0x1a14535893f0a1a 0x1a7445f86db0ee6 0x23fc38c870d0e2e) (w 0xaa075c2f50276 0xbdc4b0413b909e 0x14f425881a48d0b 0x18dc01541a58b62)) (q (w 0x1f1e477802a8ee7 0x170c38c869d08e5 0xac47a8b2a88e7 0xad43c586370ece) (w 0x35e06b8ae68f93 0x9e2014c02911b5 0x10a62d38a0d0852 0x2cdc23b88b915a9))) (q (q (w 0x295c41647cb8292 0x2e5c0738a1c8f9f 0x2f0a073c19d174a 0x176401547d185fa) (w 0x1f4e22888408bb3 0x20d23eac5cd12b5 0x211417185ad071a 0x90c586833d0b92)) (q (w 0x186c3f2860f132e 0x16b622887d30b3e 0x16b42e4c44f106d 0x167c54845ad88a2) (w 0x2cac3edc7e50faf 0x1f7605e860f059a 0x1f6c341864b1681 0x1f7630781290fba)))) (q (q (q (w 0x27643f2894f1089 0x11145488b0d106a 0x1d6c0a788370b3e 0x2d8a3eec60f0fba) (w 0x1f742d647e3958e 0x11945d045ad88a2 0x209e29387068fbb 0xb6c06688c50cf5)) (q (w 0x224647887b48cf7 0x19ec462c4690eb5 0xac228844f106e 0x19ee3e985ad8b5a) (w 0x170a463c167180d 0x113442f48199032 0x105423282369197 0x1c34450864d0866))) (q (q (w 0x11e407285c30e32 0x21d422188511196 0x19ec443887b1082 0x2f3c23c80ee91df) (w 0x64c05c80bf01df 0xa2c100870d1142 0x1a3445e824d01ca 0x134441485c30e32)) (q (w 0x244e221884091eb 0x221c47a892390a2 0x210446588ef0cf6 0xa2c1008c0c9197) (w 0x2102477c24d1176 0x20a416a48f5889a 0x23d442f88511196 0x1da216ac67b110e))))) (q (q (q (q (w 0x244c16a48cb88d2 0x12ac4c882b285ab 0xa9a088c11103ae 0x2f02159ca2512d2) (w 0x2f2c1e58045046e 0x10dc56482378952 0x193445086db174e 0x2dd438c870d0e2e)) (q (w 0x11e406f85c308c2 0x221c094891310a2 0x23d642f887b0cf6 0x11e42308237113d) (w 0x1c5c36d870d1142 0x1c643268ba70202 0x110c4284237826a 0x210407e80b9046e))) (q (q (w 0x1c64326813510f6 0x21ec0698a3490f7 0xaac4cc8613061a 0x1da447a82d50fe6) (w 0x1f0433d885f08d2 0x184e33d88870b86 0x24e3dd809310c9 0xb543f98ac11195)) (q (w 0xb5642f86130056 0x184e1cc8bed1861 0x1b421d0c2510741 0xb52079c0f301e2) (w 0x139a16ac841089a 0x124c00847bb942a 0x1fce308830d091e 0xa52432ca090055)))) (q (q (q (w 0xaa43dc05300a2 0x21f448848cb94de 0x118c38782fb11eb 0x122c1ee85bf140e) (w 0x18dc2da81f9108a 0x151c52288f114a6 0x30fc01582590b4e 0x2bfc41c8c4b095e)) (q (w 0x1d6c06f87b50486 0x203c3c38611029e 0x20ec20283af107a 0x128449d87b49227) (w 0x184448984a1895a 0x10141cf839b106a 0xe6c30884a0895b 0x3092202c405073e))) (q (q (w 0x2634250c705033a 0x10140a887b50486 0xb542268787095a 0x1e1c4c687b4880b) (w 0xac1668bee895b 0x1fcc42287b51872 0x1c1641a814f0eb6 0x2fbc328891f1089)) (q (w 0x1e1c61f82cd1896 0x291447847f395de 0x9642d385470c6e 0x1e1c57787f30056) (w 0x11ac23188f48fe7 0x16fc1ee82fb0e1e 0x312c1eec4af140e 0x211424582a71072)))))) (q (q (q (q (q (w 0x18dc2da829303f2 0x151c522833714a6 0x203c3c382590b4e 0x23d6121883b107a) (w 0x1aec24784930035 0x2fbc0cd8291108a 0x23d401582cd0d62 0x18443da82430fe6)) (q (w 0x90c250448f81be 0x1c1424787b5095a 0x4a40a781510eb6 0x2f543da448f906a) (w 0xb543088a030eb6 0x170c38c864d0f0e 0x123c3df802b106a 0x1e1c16a8611080a))) (q (q (w 0xaa202c441089a 0xb8c5b7448f9582 0x124e186884508fe 0x2242250c5a31525) (w 0x2b62256c8370926 0x31a4215845517ca 0x322c5778113035a 0x8cc24987b51332)) (q (w 0x11a43ad87870ece 0x19ec16a84ad106e 0x93c3794233880a 0x12b6273826d0a36) (w 0xaf44888135152d 0x1c6431a85cd095a 0x1c3445f870f1156 0x12b62e187170db6)))) (q (q (q (w 0x146e23d853711d9 0xb2c27381e304e5 0x188428d86b28a6f 0x9cc128816b0166) (w 0x19c64d40b384da 0x40c07e8a970e82 0x20f44078129029a 0x1ac612187b484a3)) (q (w 0x1b6c12884931391 0x173438688bf0e2e 0x119423084690eb6 0x170c38c864d0d62) (w 0x20dc1198609108a 0x1bd2128c2d5080a 0x1c3445f84ad0a36 0x18d438788ab0a6e))) (q (q (w 0x17a2256c5c30e32 0x20ec26e89e9094a 0x12b405987b51552 0x9b41258577049e) (w 0x203c29b825109ce 0x11842328493107a 0x1c6431a864d0b9a 0x22fc375870f1156)) (q (w 0x182442285c30e1a 0x101441b82d50466 0x137423b88968167 0x12dc133857b0d52) (w 0x137441d42518172 0x9ac12585771552 0x2b64475425184a2 0x1aec20f842b08aa))))) (q (q (q (q (w 0x168c13583d30496 0x94437a883903c6 0x18d4326878709ce 0x1bac38788ab0e32) (w 0x1abc37d86b3016a 0x2a5c1cc862b007a 0x1c5c36d8493026a 0x17342e1870d117e)) (q (w 0x20f41198609108a 0x101441b846508c2 0x2fc407867b05aa 0x2dd20f1c0b30172) (w 0x5343a080db00ca 0x18ac0f182b5066a 0x90c09a8a970732 0x1194249883d101e))) (q (q (w 0x1734234875b08c2 0x1c5c36d870d117e 0x8cc30488450b86 0x2fc202883705aa) (w 0x2ce3da80b30172 0x2cc0158ac11189 0x2442059c405106e 0x2d120f1c2fb0606)) (q (w 0x169c2c5841f01ea 0xd740ca895281eb 0x18dc07a821f071e 0x744dc827d04fe) (w 0x11a422185a704b2 0x9460368acc8467 0x2b043a882330ea6 0xac05982d508d2)))) (q (q (q (w 0x2da43dc42338bca 0x174385853f04cf 0xcd612c878f0e72 0xcd41aec9270f71) (w 0x294385433584b2 0x5c40ac806d04f2 0x56616c823d1296 0x8f612c80a50629)) (q (w 0x56619a81590f71 0xc5602889530f71 0xa4c550823d0e16 0x28ec48083dc847b) (w 0x1c2c05287b90566 0x205c142848b062a 0x7e442c80d310b6 0xb6c3af878f0c6e))) (q (q (w 0x211c11e835d0056 0x5642dd85b90526 0x1ee20acc02b04b2 0x8f63c7863715de) (w 0x14fc38582510f71 0x13f42d3854684a3 0x942149c7b904b2 0x2a841494251847a)) (q (w 0x8cc0ac823d04a2 0xac059840505aa 0x23c442e81a682b3 0x281413381a7866e) (w 0x16d4186890905c2 0x8ce12c878f10c6 0x213c0a9840b0ad5 0xb4c41f82db0c12))))))))) (q (q (q (q (q (q (q (q (w 0x1f140b086370426 0x8f60b08637032a 0x2814128c4690ed9 0x8cc12c82db047a) (w 0xc2d389ac8467 0xb5420280b30466 0x281431681a6847b 0x16d4186860905c2)) (q (w 0xb540ac8233047a 0xac12c80b3080a 0x26c41dc80248167 0x119449c4159936e) (w 0x8ce22887e4834f 0x8f630786050a9d 0xcc26383610a45 0x99e0c184b10b3a))) (q (q (w 0x158c50c86510c49 0xa4e2588ab717fa 0x68e0d18c5f161d 0x157c26387b30005) (w 0x12c414185e10b3a 0xace21a80a90056 0xc5625882ad0f6d 0xcd613680b9099d)) (q (w 0x1ec419a89d50cf9 0x2aba19ac2c3096a 0x42400d435d964a 0x1a1c10885d715e6) (w 0x71c258859d0b56 0x42605482670396 0xe7c134824b0669 0xc541b489e700fe)))) (q (q (q (w 0x1b4401e8b0f06fe 0x99c0e381d90212 0xac2ce85ab06ba 0xacc25882830152) (w 0x175c21187a680ff 0x60c05788808397 0xcc29087cd008e 0x72c00d8359130e)) (q (w 0x12c42ce8af3186e 0x2a42057c2610152 0xc6c25182b30c2e 0xf7c36880af0b3a) (w 0xacc15584b100fe 0x15cc474407f888a 0x52416189930652 0x5ec0b3850f0e7a))) (q (q (w 0x261c054802b0066 0x5ec3e0807f06c6 0x1fc15983630066 0x2bc02c8094815f) (w 0xe0c27781a1048e 0xcc0bd802f088a 0xe6c1e18363077a 0x128c258859d0b56)) (q (w 0x1fc00582b30636 0xcc1b2872a8067 0x1fc159859d0962 0x16661b80468067) (w 0x6aa019c4510065 0x6745d7835d0b36 0x8ca03fc4b10b3a 0xa4c3d740338066))))) (q (q (q (q (w 0x187c01984b10506 0x1fc3d740958466 0xcc119809508a2 0x1a4c08483a28067) (w 0x8f44f3839b161e 0x10d430282ab0962 0x27440d18382815f 0x2bc0d0854b042a)) (q (w 0x12c4141844508a2 0x2be0198233012a 0x2bc155805501cd 0xce11980950066) (w 0x1b3a02ac57315e9 0x113c3dc40958586 0x1a0457a40338066 0x39c1ef820a815f))) (q (q (w 0x300c14982ab00fe 0x167425882330066 0x2e5c21e8b248067 0x1fe2c085850ff2) (w 0x165c3fc843d06b9 0x2fcc2f8829701cf 0x426548819d0b56 0x16ac14b80e70529)) (q (w 0x113c30b40e7833a 0x16ac0ce82ab0662 0x114403f8a910212 0x7bc19980968343) (w 0xaa45c941a3937e 0x2940d181d7030e 0x6dc02880751702 0xaac0d08be50362)))) (q (q (q (w 0xfb456d8a91033a 0x1fe42cb8b971066 0x424073821513ce 0x39e019845100fe) (w 0xe0c1cd807f1769 0x276c1a680a508a2 0x2f6402f843d0b2a 0x674073892f09d6)) (q (w 0x1fe15580330b56 0x8ca073c6051309 0xd4c215407f80fe 0x68616386708213) (w 0x15e42b880af04d9 0x15413640af8586 0x3060a780c080ab 0x141a0d1c30b13f5))) (q (q (w 0x1fc4cb41ab8c56 0x1b8c455896e80ff 0x112c41b41cb8a22 0x82c36788468417) (w 0x1fc3bb88630586 0x16042c286248417 0x82c3ff861b0486 0x82e3f4807f0f72)) (q (w 0x67427585630c49 0x24940528bf88423 0x9642b18209125e 0x10da10aca470b9e) (w 0x122c1b4872f12be 0x1b2c42381990c52 0x1441a880a501e2 0x34c1088215036e)))))) (q (q (q (q (q (w 0x6742e78869148e 0x16ac2d082590f1e 0x183c3ff877710c6 0x82c01587b90562) (w 0x296227807f0fd2 0x6120e7c541039d 0x964066831713b6 0x82e1ea8560830b)) (q (w 0x1fc4c7860f1199 0xabc1a88210847b 0x1fc2d5825910d2 0x8cc0ce8727131e) (w 0x91e22287b68423 0x31c00681990d95 0x8540db80511702 0x173c52382110f16))) (q (q (w 0xac2d0825910d2 0x263c30780a50b56 0x1ecc119819d00fe 0x36123823d014a) (w 0x66605287b30479 0x2ec44118171039d 0x183c0528033030a 0x8cc12c894d131e)) (q (w 0x1d6c03f85ab0b42 0x34052842d08d2 0x3622881990056 0x91402889db00e9) (w 0x11140d88b91131a 0x67406c800308a2 0x263c300800d0f8a 0x1492006c23300fe)))) (q (q (q (w 0x31c140403383e6 0x11c4631407584ba 0xac0668ad280ff 0x2cd40868644814b) (w 0x62a0c2c00d01ca 0x1f84283867105d6 0x1f4a0c5c149050a 0x104431541998eee)) (q (w 0x228436d850708ca 0x1a6c46c80211146 0x88419486c30d2a 0x13440df82c70332) (w 0x3407282850fc2 0xb9447341bf8292 0x86c0748bdc839f 0xec45d382850fc2))) (q (q (w 0x1b7c346864d0202 0x73c0c586d31142 0x241a074c0e50292 0xec407482eb18ae) (w 0x19344508101174e 0x62c36f86d30d1a 0x5240e782850fc2 0x114441e40e981ca)) (q (w 0x6fc00684d101d2 0x133446681850332 0x3a42cf80e681d3 0x89446f40e7899a) (w 0x204449987d881d3 0x62e00883ac830b 0x6663fe82c90eb9 0x20da0dfc0dd178d))))) (q (q (q (q (w 0x27743a441f388a2 0x62e00b818a8423 0x20d210ac4510eb5 0x10ca10dc451088a) (w 0x30cc073423d989e 0x114441b800d0436 0x2be42f1400d889e 0x230453040e78596)) (q (w 0xb6c015424596da 0x6160c2802a848f 0x99e0be82d904f5 0x8da10fc21f0055) (w 0x228456485c301be 0x1ef411bc5c30e1a 0x9a623c89970f86 0x1ed413484430f6d))) (q (q (w 0xa0e524802a84d3 0x9a43dc844d0f69 0x2d6c4718b8a84d3 0x3ae23f80ea8527) (w 0x8da154c9170641 0xbb4239423788f2 0x336066802a855f 0x15e412781fd0c85)) (q (w 0x315423082750652 0x24a4450869b04da 0xb0c32386450c96 0xace23282b18292) (w 0x40a12ec25d0055 0x268a158c1490562 0x2ca41948af503b6 0x27044ff42c98582)))) (q (q (q (w 0x5c60b8802a85b7 0xaa13dc27b0055 0x1b5c015427f84fe 0x9f613e802a862b) (w 0xaa169c2d30055 0xa0401542d985b2 0x9e613c802a8503 0xaa063c0c70055)) (q (w 0x168401540cf819e 0xcc62d3802a8643 0xaa199c5a50055 0x964015417782ee) (w 0x96e12d802a84b3 0xaa16bc2d70055 0x5f4015417982f2 0x60e132818282fb))) (q (q (w 0xaa0c3c265030d 0x26b401543359296 0xd8e2ed802a86bb 0x2c216fc2df0055) (w 0x285c01540b184ca 0xdfe4dc802a86cb 0xaa1c1c6cb0055 0x283c015439b941a)) (q (w 0xe8e553802a873f 0xaa1d6c7910055 0x208c0154035806a 0x7600e802a8773) (w 0x2e321deca2f0055 0x2d0c01543c384ca 0xfb6582802a87bb 0xaa208cad70055))))))) (q (q (q (q (q (q (w 0x30e401544238f1a 0x10f65fa802a886b 0xaa225cb450055 0x2b2c015447396d2) (w 0x1296512802a8927 0xaa256c9650055 0x245401544b791f2 0x13f660d802a899f)) (q (w 0xaa28dc55d0055 0x99463b452195f6 0x14fe29f802a8a4b 0xc1a170c2e10055) (w 0xc5c015426584ca 0x6060c0802a860f 0xaa18bc9490055 0x2a401545419442))) (q (q (w 0x151e2c1802a8153 0xaa1d5c3ab0055 0x24f4015454b8afe 0x24e049802a8a9f) (w 0xaa214c4290055 0x3d4015407580ea 0xa9e153802a81eb 0x9da015c2670055)) (q (w 0x99e42987e701ba 0x78e246848503c5 0x28444a982130a41 0x20d403180b50662) (w 0x1e2c08080fd1666 0x3745a882430c22 0x2144094814f0eba 0x2122290c4050fce)))) (q (q (q (w 0x121412983bb0186 0x225452682a7091a 0x83c42a8b6309ce 0x22fc3e481f9061e) (w 0x1c3434686351156 0xad42e187190e1e 0x148419e833f05c6 0x1844409878b109a)) (q (w 0x214412184050fce 0x29a445840c38f6e 0x2fac2ac84570542 0x328438a87030f76) (w 0x75438688bf11da 0xa020fcc5cd0b82 0x132a107c25b05ae 0xaec0d04253873e))) (q (q (w 0x24a445580548343 0xa064688b6c80ab 0x17d2150c2d51011 0xa9e2d985d7092a) (w 0x3dc3108bcb0d65 0xde449740f7817e 0x15f42c6827e85af 0xd661ac892a8777)) (q (w 0x115e12186091509 0x1322246ca971221 0x113c429452182f2 0x4e612d81388ab3) (w 0x12aa075c0eb0b85 0x1dcc5aa833702e2 0x2022aec2430c12 0x12f448689b10172))))) (q (q (q (q (w 0x1da040c4af09ee 0xf5c047808d027a 0x8a456f839515d2 0x18ac33b863d0d5a) (w 0x1b7404e86270c42 0x1c4039806d0e86 0x5a40b581b300c6 0x20d42ae808102ce)) (q (w 0x23240c4818d031e 0x18fc37186eb0f32 0x1c64387870d0c6a 0x1e2c27b84af0b82) (w 0x1ff412187e71026 0x14f442585450a4e 0x10744e3407790a2 0x9dc22d80b51572))) (q (q (w 0xcec09480dd106a 0x1a3431a8b3f0f92 0x1f9c12688510c12 0x12e40eb40819696) (w 0x1dc42480810f8e 0x1e2c2a1853d0a8a 0x1de42887fd0486 0x12ac478824716f9)) (q (w 0x2d413340818c12 0x2040b882d904f2 0x4a42de80c3108e 0x21443c58609095a) (w 0x1d0c1f88a768103 0x11bc41a86ed0ad6 0x1a3436d8b3f0b0e 0x9342e187190e2e)))) (q (q (q (w 0x1dc06188470102 0x21443fe86090486 0x2df203bc7b70fce 0x2af2040c78b0ece) (w 0x115c04085450e26 0xc342da88470f6e 0x1ff43048077080a 0x16b4429407790a2)) (q (w 0x1de42887fd00ee 0x29141f585250f55 0x90c1ad898b194a 0xd3c1ff874c8103) (w 0x329420f818b0786 0x3344e3408d86b6 0x2761a7821e811f 0x170c38b86db02b9))) (q (q (w 0x201411b422987e2 0xe5605a89c684cf 0x9ca1e1c35b1586 0x1dc413343d7872a) (w 0xf0c03b83d7056a 0x15442e187190c6a 0x59c221835b1316 0x8a4001826902f2)) (q (w 0x1594264422991ca 0xd6c13483910452 0x107c20e818a8453 0x242c0cd87e88317) (w 0x6e41f581670e16 0xe43ff824312a6 0xe441ad839507af 0xffc0c582290b86)))))) (q (q (q (q (q (w 0x148222bc44d0806 0xd6c22b81790aca 0x23c3af44578722 0x62c11487b8811f) (w 0x12e6226840307fe 0x2d92292c0c5138d 0xe43ff8243170e 0x18d4226835b072a)) (q (w 0x31c4e3455d8e32 0x1d7c1c885c30aba 0x8a425c84570a4a 0x113420183ff0316) (w 0x1c2c03683d68453 0xe5429289c70196 0xe46226835b0b86 0x15cc0b38afd0bc5))) (q (q (w 0x1d7c166877f16ca 0x1c3c31a88ab0722 0x11341ad85c30e32 0x6dc10c89748723) (w 0xe4c24980610ffe 0x10f4063870b00da 0x11341ad8ca5138e 0x8a42e187190d3a)) (q (w 0x11341c8808f0722 0x12fc0468178811f 0x165420e88d506b2 0xa7a047c5a3011e) (w 0xa7e1c9805300a2 0x23e226808f0f71 0x13221c8c05f1939 0x23a0bec51f02fa)))) (q (q (q (w 0x1ef411b43d78e52 0x100e22187b7011e 0x1da21ec5891575 0x15444268855055e) (w 0xf5c14287e10886 0x9dc05a8bc487af 0xf5c1ad80ed026a 0x107404643d7811e)) (q (w 0x59c1ca890a811b 0x12fc46a8179011a 0x168c1eb83590806 0xf5e3f78236872b) (w 0x1f9a201c5f11621 0x23c1ca844307ae 0xf9c2a1843c872b 0x7c4201856c87af))) (q (q (w 0x1314264859703ce 0x71c4c583c70a3e 0x16d4114835b0b46 0xe4414f41e7872a) (w 0x85c02d839283e3 0x1514117819500da 0x97c46a81d70306 0x8a41ad81f10b2e)) (q (w 0x32940f387cd0b6a 0x1fc40c1405b872a 0x79c3e685b50b46 0x16c4f68395194a) (w 0xf5c1c342178886 0x85c62188d4853f 0x1f34221805b13da 0x16e1ca8ca503ce))))) (q (q (q (q (w 0xb446a829f0725 0xd6c02d800b006e 0x79c3e682290886 0x16202dc395194a) (w 0x32940f3805b0962 0x16621283950b46 0x9ba02dc4830e39 0x1c3431a88a1024a)) (q (w 0xda4092c5c30e32 0x4bc51b41e796fa 0x79c1c9877500c6 0x110c05a8229018a) (w 0x23c02c800302ce 0xd6c262851f0306 0x4be2d188d5006e 0xe4c3ba806300b5))) (q (q (w 0x8a4652812f069a 0x147c0c1808f016a 0xdc2d1835b098a 0x254c3fe405b91aa) (w 0x1c3c31a88ab0786 0xda42e181250e32 0x16c0cd806d0726 0xdc001851f0306)) (q (w 0x168c46a84c502ce 0xe54047822906b6 0x110c02c8425016a 0x7c41718c0480b7) (w 0x8a45be80c50dba 0xdc2cb8589072a 0xc2e1870d117e 0xd6c2218059011e)))) (q (q (q (w 0x34c621403780b6 0x11dc2f688b905c6 0x22fc1378573006e 0x1c6438686351142) (w 0x16c05a83950b86 0x23c02c800302ce 0x14dc0d3874e806f 0x11a42e8876d0ec6)) (q (w 0x1c3c45587190c6a 0x2df42e1870d117e 0x4be05a80cb024b 0xb8c5228c051019) (w 0xd4406281248307 0x4bc01c818303e2 0x1f3c2e1870d117e 0xdc264850f0a3e))) (q (q (w 0x16c2c485970962 0xd6c65280b500b2 0x23c11484510886 0x25cc3db4037872a) (w 0xc2e1870d1142 0xda41f383e9110a 0xdd4005802f0726 0x62c046817b0a3e)) (q (w 0xd642c585910826 0x2f144e388d5098a 0xd6c2d18ca5006e 0xe5404782290886) (w 0x13c30383ee806f 0x1f341c98003093a 0xd3c0f8837705c6 0x13f42c5841f0316)))))))) (q (q (q (q (q (q (w 0x2f144e388d506b2 0x8a422685a3194a 0xdc12c835b02fa 0xa01cc443072a) (w 0x16617187cd180a 0x270452a82c711f5 0x1d8c3ab88ad08ee 0x11a423281990eca)) (q (w 0x143c2e684e708c2 0x16242da84c50006 0x1c3445f870f1156 0x270413b405b8b86) (w 0x16402d831501a6 0x32942e1870d117e 0x2a41ad817d0b46 0xe406680b50886))) (q (q (w 0xdc059808f0f9e 0x16622883950aa2 0x1c3445f889304a1 0xb8c3e689d90b86) (w 0x2fc446a835103e2 0x33406380cf00b2 0xdc0be82590072 0x3294114808f072a)) (q (w 0x124a01bc44306b6 0x334598403980da 0x113443085a304a6 0x1661ad8451006e) (w 0xf7421a80c7105d 0x23e063827e80b7 0x164054c1790f85 0x214a02cc03708a2)))) (q (q (q (w 0x2184221812588f2 0x4be2268451006e 0x271c5e283590315 0x27ba0bec35b0b46) (w 0x23400584bf13b6 0x5f42c5835906ea 0x4bc63a89c7178a 0x214c1ad85a3194a)) (q (w 0x114443081490886 0x233c02c82c3089a 0x11945f6412f806e 0x19c36d86210952) (w 0x9cc615868300ca 0xffc3a5817d016a 0x21fc41683f10816 0x233c0a485d30586))) (q (q (w 0xdc429844d10c2 0x5f602c844308a2 0x271c1c988a113f9 0x25ac05a80630cfa) (w 0x1fd40728c670cfe 0x524221885306b6 0xb0c226845110c2 0x5f401b88cf00b2)) (q (w 0x5f60b3812f825e 0xcdc19e81131661 0x4d46384113948a 0x299407e4183816a) (w 0x1a0c451864b117a 0x60c13782b50cfa 0x44c3fa80e5049a 0x116c04689c7016a))))) (q (q (q (q (w 0x214c2268861194a 0x114401b81670886 0x5ec1ad898b00b2 0x2f32046c17d0486) (w 0x1fd2089c82f14ba 0x1dac3ce81131866 0x234304888b08d2 0x1134430817b0486)) (q (w 0xdc0be844310a6 0x114401b87c308a2 0xdc09a8860811b 0x1f0a089c44d08a2) (w 0x1d1a0bec451006e 0xac407e83990046 0x119415986c5111e 0xb0c02a80af08c2))) (q (q (w 0x21fc41688cf025e 0x110c429844d10c2 0xdc5ab887700b2 0x2d4264850f08a2) (w 0xd6c04688d5178a 0xfac3ce8bda815f 0x32945228081052e 0x2fc402c803708a2)) (q (w 0x147c46a8bc50b2e 0x90c1ad808d0992 0x6244ab408182fa 0x32c52e81b301fa) (w 0x31c4166876b0f3a 0x2043fa80e5049a 0x214c02c80af0486 0x2d422880370886)))) (q (q (q (w 0xd6c04688d5178a 0x218201bc11302fa 0x22fc2104059889a 0x4d402c40819142) (w 0x2be0658a5c811b 0x2f12089c3f90539 0x2be1ad879d015e 0x2354017879d14b9)) (q (w 0x44c4f8402f815e 0x221c017876b017a 0x394361402f806e 0x297403a87f5056a) (w 0x1c40bc805b044a 0x168c3e189f100da 0x18c0468037110e 0x94a02dc02f1016))) (q (q (w 0x1c40bc882f018e 0xbc02d82690072 0xbe1ad85a3194a 0xbc01cc44310a5) (w 0x3cc1d1402f80b2 0x329424987c280b7 0x2a42a54075805e 0x1a6c0a140af884a)) (q (w 0x22643b5864b08e2 0x271c05a80cd01fa 0x20b40728b9f015e 0xdc443808d10fe) (w 0x110c42980751016 0x2fc203ac44d10c2 0x1fd412c8bf90152 0x2c1bd887700ea)))))) (q (q (q (w 0xda41ad8ca50026 0x2f1420f81808017 0x3294005841107da 0x259a005c03706b6) (w 0xdc1ad8521077e 0xbc1ad83930f86 0xf4c3e1400b8016 0x1dac3ce86d10196)) (q (w 0x1cac19c837b08d2 0xbc1ad85a30962 0x10c2009c059006e 0xdac45086eb12f2) (w 0x6aa03ac4750a56 0x2a632586db174e 0x20bc065803b0f85 0xee3ce8037007a))) (q (q (w 0x226431180211899 0xf623c80df113a 0x2be4be8c890151 0xee02c803b1661) (w 0x2fc14e83f11901 0xec01e862106d2 0x21fc41684650d66 0x2e7c230800b005e)) (q (w 0xdc443808d01be 0x21dc02c844310a6 0x2c04688b30026 0x110c429805908f2) (w 0x11dc29480808027 0x1c3c45582a8805f 0x170c38c869d064a 0x77)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17047003262),(4,19949194611137382822494212),(5,1117018615159128116),(6,2040039),(8,119860593524869),(9,136354811420792),(11,119860593524871),(13,119860593524883),(14,81922609283100),(18,178125984538633),(20,32039854985043497856811029),(21,9003042538399747907636),(23,124826276857168573766492182),(25,130307430383805),(26,68916520251368111275745332),(27,16175112393),(28,136352931709014),(29,122106193799066102262104096),(31,3468379734762795900935),(35,5172618633494152180603390147264674),(36,886458763716739102561779728391),(37,6936846558568276579038940627583052),(42,15385070981971676930068),(43,544971292731154468),(44,136352931709024),(45,8855405533766356074548),(58,124825760307802113252712527),(59,1148535560240545856),(60,8449347462419258081413),(63,1540284404982276118),(66,62871743399174749788635270),(67,80273342496881),(71,1098976176620331060),(72,12617964798072049639446),(73,72543961761470703555387444),(74,69824827367477),(76,62871263855893024783581320),(78,59243342563795933189644340),(79,10330518992784327770118),(80,423374102791888915),(81,38093843182739435180031860022050821613761566253062),(82,106113879220276),(84,71282143448723934312881556677560778758),(86,206716307120229),(87,583943319131961328194944951292747061575698),(88,100067571884085),(89,869295341517537332),(93,29233155003409967067571156671931067075946933796868),(96,631423777828900811304695251101),(97,8301998709600548683862),(99,10000425012),(100,1035941177416278183),(102,10537312308),(103,10000310324),(104,1062975421309206734),(106,218257487486980),(107,421967749342159459622661963987299036487684),(108,15503483006),(112,262463237744594295481530769412),(113,4685981958111746375745),(115,14020912671778255814701),(116,34155733495845923638968337),(117,4686017988557764313153),(119,3813849396033343076308050141737610706688294916),(121,1080982120351064196),(122,76774685702352636904259636),(123,3925075450783760369066426662858030248748007430),(124,126034501659974902866935813),(132,134154512662597),(133,1441187619047448597),(134,1860039978256965687),(136,42373057336216956611718152084358668437),(141,391848905736118325),(142,71939609054679745840807944),(143,487302628465918862921509093492559708536876),(144,153938003746836),(145,188025011986519),(146,1117010363385913439),(150,4685981958111746310192),(155,435579043897361968613270922097335309008913),(156,5172586445540940328912192267370548),(157,9408924951215812640820),(160,436896996302168093),(170,1540353673946349590),(171,9445881516149314232496),(172,881511235427160037521912791049),(173,9003092097790079803588),(174,193522570109008),(178,2039971),(182,1315079681447600149),(183,1315106069726666756),(184,95119098552372),(187,92919806599220),(188,125905424130100),(191,188022797295686),(194,77380661164097658315481140),(195,1026915284114505781),(200,32038674285319895036256262),(201,4464571480832150511636),(204,963875883843239997),(208,1842030526073380910),(209,1040437629077045423),(210,77077913371533558110601384),(211,38387490413872932180148268),(212,1035927981531652233),(214,134702926586022),(223,153935990415368),(226,1806001728584532012),(228,134153304825908),(229,15385093521413042044964),(230,108211478896886720403791879),(231,292766415063351318),(232,1603343596663906372),(233,10939277373),(234,1697919189308473421),(235,102266259734690),(240,107598382910851808959635501),(241,38387305910391853193617452),(244,1697904891965546503),(245,46525130042932894762503632736051445778),(246,633883637795466583818462560413),(248,609129370887500983591545225351),(249,16711942240),(252,314473344153989548355024126018),(253,32704221404321027032063902597648055912538197606404),(257,886453928013460644046087569414),(259,1035927981732978822),(260,105016045478050),(261,33854018585800178959499308),(262,314468808837270880602240155676),(263,9002853371271070253108),(264,8855337954478413062225),(266,16711385116),(269,2039894),(271,945863682880708660),(273,933445177480570522626735751197),(275,1540298698364862486),(280,2576145827059448320517222762496046),(281,16711598134),(283,66527567814743),(285,544971292596895776),(286,6936836650514047664979981656702980),(287,72845197002109745213046920),(290,4685981958111746572348),(291,106115556941876),(292,9408924972109620846768),(297,9003042540048075620404),(299,14646976032994075500562),(300,12282388532),(301,12550823988),(302,12013690932),(305,71333560125763489279221905),(306,1711473419705212981),(307,864757655418888256),(308,168),(314,1441205211435089973),(315,66522601144340),(316,103365100077108),(317,1098981675118133300),(318,1098981675118002228),(319,1098976176620339252),(320,4686017992406525075550),(321,1098981675117879348),(323,13909236878833134862364),(324,1396149423549374486),(326,9224480049372071608498),(327,74357129229051205103542439),(329,34088551882781),(330,104465886920854),(334,53332153073684),(336,16107044928),(337,1040457422434017446),(338,262462330902642123870004674578),(339,1153061708313092311),(341,1966243),(342,1040455773166428295),(343,544993833457819703),(345,5699619573047866805023912954863636),(348,435607954930828453739312737378324975894534),(351,1148522921024938140),(354,881497936615941464543983828997),(356,940931155286197499954991570976),(359,517250301506434307522319445764612360192046),(360,262462633392378466706752110620),(361,106115557187636),(362,16107708528),(363,8781690628810659520681),(364,106115557072948),(365,58034195270645933792215060),(367,851275997957562420),(368,1148524020133584948),(377,115464222261428487545389103),(387,74357940782199408342237236),(388,1148524020670759074),(395,1085493419445690420),(396,139650796011693),(398,13245334264205454123073),(399,13134550210374361653293),(400,16712114228),(401,153937466892308),(405,6490633545776634927191981038247984),(406,77380144826436665245819052),(407,1657386792662138957),(408,2007092),(409,16443547700),(410,869289847180820532),(416,80273342496835),(420,13208949690512576405571),(421,887298196832829572),(422,896305396087570564),(424,124804368744580),(426,1751958533525987372),(430,1098981675453677620),(433,1121499673590530100),(434,9445818439363969941556),(435,1026932878649892996),(440,1468220762757849094),(441,459410047710519335),(446,1148544913740849359),(447,1098976177224319028),(449,73751559406502079957729332),(450,1860040528281354290),(453,210015244378183),(454,572010484828979255),(460,15053020595190753755202),(461,124807187562548),(462,1769950940997263366),(463,124805576818740),(464,15385134050510213914643),(466,103373488231170263646658636),(467,14094852773211485651023),(468,210015244501039),(469,137999716352052),(470,118210654609460),(472,12618969110134265028615),(474,1711434935388569645),(476,801736402056486964),(477,135800693096500),(478,945862035157073972),(482,15906668685),(484,1711434936193818669),(486,210015244394575),(488,9408924972109620846761),(493,68629144009654251201440942259461283910),(495,1040455772226904199),(496,1153061706366836926),(497,572023680109404210),(498,7637744768020833730696),(507,123314603042287727034376258),(509,21103948881978190505996374731714445372),(510,277330608654923736974124138512),(514,1013416031312355440),(515,6752310062980900307046),(516,544988885588344880),(520,896305396288897076),(524,262470492332655769768214151186),(529,140204444229684),(531,77078097640790622163222690),(532,125906699190324),(535,15053052129185513480258),(542,1148548762098712766),(549,76775866442592142153121844),(563,1148550411634614491),(566,105565801275548),(569,74356059200793092361044020),(574,1585320400517718048),(582,34897276695313963834733950632306899248481648869408),(583,106115154288692),(588,51177428023221085793878941840464576518),(589,1711434935388610605),(591,130857387475110),(592,125908511391892),(594,1031427681043161140),(597,140200686117036),(598,77380661164101506740518964),(601,15436906723),(603,604182446138273791361476362268),(605,60819442221795472521859221434713882694),(608,118486167762956760960385030),(609,38387859362269055624421431),(612,129757741613220),(614,17047691390),(615,1098981673708707892),(622,886449697400281293001247162375),(624,5071206587893929989214439466221718),(625,28412966764657727915606036),(626,96720079752731099316887614),(627,208915732987964),(630,140204444623077),(632,12618834012594026324055),(633,1022608294668062850242652594198),(641,227056332455986),(643,1010265461698437987236072407072),(644,1603406818850963524),(645,13577312604388730724423),(646,210015244501051),(649,34156176199688194714189870),(653,15369019444),(657,131957301805228),(662,108203030288100962167349295),(664,945897415875457571913424764975),(667,14020912674527034843156),(668,945896811412547764048678862926),(669,12953395363),(671,12617670708),(672,125906027847732),(675,968374536339898420),(678,1080995317645107374),(679,9002835359620735737908),(683,9408965510005369061569),(684,123709420404822),(685,1720444882952626235),(688,33854018585804027250196524),(701,1878068121400131634),(740,16711745632),(744,208914457518133),(746,9408695262138332397718),(748,9408969986661927780404),(750,15237501552774313558053),(751,118207298977924),(755,1148522920622260288),(759,1720444884026638383),(764,1013428123457339524),(765,210015244443710),(766,544994935452770372),(767,9408911456361728368806),(769,169328750534692),(777,555406626740433578801424519068819323617297),(782,1783483730917580844),(784,1787965337157812228),(785,29319919505397767626555414),(787,1823994134176776196),(788,210015244443713),(789,1842008532686258180),(791,2531449),(792,125909249327237),(793,1544782505306415142),(794,3547445),(797,3252489),(800,153933574225928),(804,3468379729264097099796),(805,3514649),(806,3547417),(809,4464404830053214715926),(810,3547423),(811,77077913371533558848757922),(812,3219749),(813,3252517),(816,3252519),(818,9445881521099398504638),(819,1769972931565568044),(820,14352044320389790793794),(821,1783483730447679532),(822,14499618272979467206722),(823,1819512527466643500),(824,1842030525603495980),(828,15089724909611687182352),(829,16711688304),(834,3456759802610970305608247312536236397586194436),(835,9224480056518695641235),(836,4685968444013389815863),(838,3547447),(839,32039153918684608174850087),(844,2454434025279855001540276064092182),(846,3547457),(847,3252549),(849,3252551),(853,3318087),(855,14942340130748496445506),(857,14610298737421724516418),(858,80273342496875),(859,170432825581618),(860,1026900988382969956),(861,109960961769604),(862,1720444884832100399),(863,864771401797632064),(864,1143994578694602878),(867,10330721647072387530757),(872,131951194325124),(876,279807698323500492044639010848),(877,3514721),(878,963850593599782998),(881,3416421),(882,4169428086949341995044),(884,252559717245803276298761584644),(885,3383655),(887,3449191),(888,3481959),(890,2271899778577775274351287710793772),(891,13540387581146570522690),(892,819735405523927094),(895,4464580457792620601351),(896,20106723535092572172644969163262263318),(897,3481969),(899,9445818464106672685228),(900,1035908187637710950),(901,1008886589873487968),(904,11437553318590417354774),(909,15238271671060782653527),(910,657604719426961424),(912,4501491978483175751712),(913,32040297760945562395926534),(914,4464598511778850701372),(915,118209782268051),(916,69827109330999),(920,572010484829003831),(925,1387163114612752404),(927,4464580475937112850464),(931,1842020080779714564),(935,1720444884026662999),(940,4686017987456105054240),(947,869298643609600157),(951,544971292596912164),(953,869298643609600052),(957,1026930679424852100),(960,4464621029776987553852),(961,1117012568181407864),(962,13245334269153927553118),(964,72543998668459206308331653),(969,1441214007528095761),(970,13208413748962578186278),(971,1035953269560516713),(973,123704857116804),(974,125907571548307),(975,4686022485558174384160),(976,69827109068860),(977,9408924972110828724393),(982,38387564223371075929227312),(985,69825498456117),(989,572023680378142780),(997,314466089639638481471992684566),(998,1148522920622260386),(1000,252559717614778690169397649412),(1001,16712073328),(1002,572016532612694076),(1003,17181909175),(1005,140754200100918),(1006,262474421747429417079500062724),(1008,1491011),(1009,69825498374197),(1027,15385071003414905258044),(1034,9408924972109419520162),(1036,69827108986933),(1038,77078097884006443927306402),(1040,4464580475937247166496),(1042,77077913371533009093001388),(1043,9445818458605624852591),(1045,9445881516151260635312),(1047,1116972980930379896),(1070,9408924972108614082722),(1074,103363288014900),(1081,77380661294713593589498018),(1085,104465886683271),(1086,15385156571807825543213),(1090,77078245444448234050519202),(1094,66524816007197),(1097,210015244501054),(1101,3468379737510031573000),(1102,53332152991752),(1103,188022998622278),(1104,3383639),(1105,3383607),(1106,933484170281939972124926591031),(1107,2287643992258695577620),(1108,210015244525623),(1109,3416445),(1111,1261055728110796820),(1114,13023973324872827199510),(1115,12655038443398636167190),(1116,1540282755446104086),(1117,1396149973036736534),(1118,1396163717401862197),(1119,3383679),(1121,1540278906820018231),(1122,13423050849),(1123,1387199404939075637),(1125,77077913330981370321977396),(1126,16711680064),(1129,69827109249089),(1130,125909249630372),(1131,2271904730338006202848682145497134),(1133,32039854985043497856811012),(1134,881501563393400308432514744324),(1136,14130714927699797540944),(1142,210015244632158),(1143,421967749342159459622661977496996930535428),(1145,968374537145360519),(1147,968362990125498500),(1150,2629753),(1151,544971293200875552),(1152,8486529217774857560160),(1153,4685909891719199383600),(1154,1153054011731583152),(1156,1157565304919687264),(1159,314473646385435442613838397520),(1160,262470492037476332793191841836),(1164,1585320400987488321),(1165,139650191073343),(1166,1148522370866495638),(1168,4685936918815998222391),(1169,16107044950),(1172,3416373),(1175,1071983718196240553),(1179,77379554359468629844836509),(1185,2398355982999265476630),(1186,1121514514514231428),(1190,1108012516289085603),(1193,1085473624411127944),(1194,4685981958111746310204),(1196,3121529),(1198,188022998622275),(1199,3449175),(1201,238050106417160),(1205,1387141674270367780),(1206,13208440776058035019846),(1210,175926222913565),(1211,11806488200064608370720),(1214,3514711),(1215,124825649627337670324174870),(1225,4501491978482571673632),(1226,3468379737511575330854),(1229,1441249191900184608),(1230,846763051944345621),(1232,140754200477925),(1234,131956697792621),(1235,520009945263176619357478466196269366083616),(1237,9372026978707803414633),(1239,1080989268317249641),(1240,13134550211474074664996),(1241,14093884496544566927454),(1245,15237582613718174720022),(1246,900799097895395409),(1248,105563586043937),(1249,421967749342159459622661977500297076244501),(1250,170432825581606),(1251,125908175888532),(1254,124830114095224165166227543),(1255,170427993702438),(1257,15053020599039849775170),(1259,1396146124611698710),(1262,1080973868241920017),(1263,9150553435095270719608),(1264,886471457437845057820200394784),(1265,544992735355183124),(1268,314470321470415540720478142508),(1269,12618144956902162350135),(1270,117657878831238),(1272,1117003217701371920),(1275,63477573991950504935607605853692813374),(1276,13134590744420476813348),(1279,544992731664138260),(1280,4464580491881843671062),(1281,153937466794013),(1282,1148524020133937318),(1283,572023680109625406),(1285,1108012517093875847),(1288,9445818464106471563440),(1297,1108016912255041711),(1299,13208364209916567396390),(1302,1107986125593821247),(1304,544997684097597508),(1305,2029367048982287794184),(1307,66522601127944),(1310,767600205018338591858888204310),(1311,109963377123391),(1314,869299743725289634),(1318,170428463505458),(1319,4464621008333423632416),(1320,170428463505427),(1322,14093884496543895789647),(1323,991299),(1324,631424987049895369756034728126),(1325,15238051006223510855735),(1326,9150490364358582894712),(1327,125352446664771),(1328,1711437684973281340),(1331,9408965508355497582782),(1332,1720444884831576111),(1334,342311506240749574),(1336,13208337187766832357414),(1337,11252991316006586122306),(1338,1396146124343336982),(1340,3088741),(1342,886471457437845056170932953120),(1343,544992731664138248),(1345,13134568226422474448964),(1347,1603338648727167012),(1348,210015244607582),(1349,519972560299795235629690440237428496515116),(1350,544992731664121864),(1351,631422266228760317861628756125),(1353,134154848600212),(1354,8892235975917911023752),(1355,115465402853049207104331808),(1356,124825465155388385798840342),(1357,1441221704109482016),(1358,108312969494662),(1359,175926223003680),(1361,188022327394323),(1365,1261055728110698504),(1370,11806488200064138600480),(1378,1324087980348203017),(1380,188022797295635),(1392,544992733677674546),(1393,11437445232199360462895),(1395,421967749342159459622661963987299036446724),(1400,1080990367828877417),(1402,1711434935858372661),(1407,9445818459157528420528),(1408,1040432131183263807),(1413,1099008066954502308),(1417,127007083225174),(1418,14093884491595489370191),(1419,1396163716931960851),(1421,314473646274736963223181254703),(1422,13134590746619634556964),(1423,69827109437502),(1424,66526292500535),(1429,1387141674270367764),(1430,4685909874124798509078),(1431,544992733207724052),(1432,136349911810145),(1434,1261061226339942420),(1436,9445881516150320775343),(1437,1585329197751713809),(1443,544997684567384131),(1446,188022327369750),(1451,127008962584740),(1452,129757741654180),(1453,170428463505461),(1456,342311506777645062),(1462,1720444884228038750),(1465,572023680713678910),(1466,66522601144328),(1467,175926223028284),(1469,544971293066657824),(1471,1099005318040944804),(1473,131957301805245),(1474,69827109249079),(1476,7121298999746992775313),(1479,15200626082875104337956),(1482,1040457421293019302),(1487,34155954870289456265691158),(1488,262474421489161483201370275844),(1490,1040435979809603750),(1491,153933775552517),(1492,1720444884026613847),(1493,1148550411634393254),(1494,1842008535035191302),(1501,1720563082667606103),(1502,596759038729710496407606395012),(1503,22951977047),(1506,15235317908),(1508,153937466892296),(1509,1585320401457225760),(1511,30830043577577798159613956),(1512,963860487056687190),(1513,210015244525630),(1518,2435051291319650533380),(1519,544992736026214420),(1520,1008926177124515936),(1521,262470492037476332790507159556),(1523,1261043631737978900),(1524,32040076400016677881266204),(1525,113945944521174806136946767),(1528,135805055565988),(1531,188025011888210),(1533,277331515939669825596911108140),(1536,1720444884228038718),(1537,1071983720276615337),(1544,1860038328989442086),(1546,1076464776828543126),(1547,9445818460256972906672),(1548,572023680109387824),(1551,8855464099249048592480),(1558,1008892084880941089),(1561,8523538487),(1562,423386198091161620),(1563,1148544913941913775),(1565,37934560591878),(1566,1585336895406874641),(1568,15089945617330784911409),(1570,9371981942711529709673),(1572,1035937873579024485),(1573,1035953272043544681),(1576,13577312602188096577573),(1577,1387141674538803220),(1578,96725429056282854917668884),(1580,9150611986836617986135),(1581,125908712800453),(1582,4464580493529634553916),(1584,1540300898059345987),(1586,1540300897656692758),(1587,2213857015963857371156),(1593,3468379732013882802196),(1596,1000352269977598010409483690016),(1597,108203030288100962368938063),(1602,8855473088856117289024),(1604,1540287703718486023),(1606,1697924136976261173),(1608,876630),(1616,572023680512360510),(1617,1876131),(1619,572023680512360542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721405 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11840ef8a9b0919 0x5241798b7b08ca 0x1a742e682c315ea 0x1b6c38688bf0e32) (w 0x143201ec5c30e2e 0x7940f0408188fe 0x2f618c8336811b 0x214a089c22d04d1)) (q (w 0x1e144b640c38186 0x50e17b88bc825f 0xf34299848707b5 0x9a20bec8bf1142) (w 0x874347417582ea 0x9a20c0c4db09b2 0x6741344183894a 0x6760c489ce8317))) (q (q (w 0x9a20d5c8e10bd5 0x29a455a41e19806 0x1abc1cc803b0342 0x17340a5846508c2) (w 0x1c3445f87190d3a 0x63c5f1403b8b86 0x5de0bb82688297 0x9a20dcc1b904d1)) (q (w 0x67c13441e582e2 0x5e60bc8268833f 0x79e2c0859704f9 0x9a2108c9bd0421) (w 0x84e10981af835e 0x21b210bc1e50955 0x122421942258026 0x8b623982688453)))) (q (q (q (w 0x9a2128c00d1075 0x254c13441b5836a 0xdf42c78556853f 0xefc5f082a9892e) (w 0x1e3c42e882b07a2 0x9a429e8609054e 0x18c094811c8563 0xb8c3c78335095a)) (q (w 0x47618687e90956 0x4c4324899d0ebd 0x2eac0c488470526 0x1a2c4be843706d2) (w 0xb8c134811d1176 0xc343f4884701da 0x159c25a8033078a 0x92420587450a7a))) (q (q (w 0x155c22e82b108de 0x182460b8be10bae 0x1e3c41b881510ba 0x215c32b81a48067) (w 0x1e3c187830d0066 0x9241f08be08067 0x175c3c7885d120a 0x14f42d880330bee)) (q (w 0x216c15740338c12 0x218401987ff102e 0xb9407040ed801a 0x3b43f440e185d6) (w 0xb0c0b8835c81db 0xb5c41b411d856a 0x2dda0b8c0ed0a7a 0xb8c2e187190d3a))))) (q (q (q (q (w 0x1e3c442843d023a 0xcc3ff858f0a7a 0x1e8c2c0800d10c2 0x22840bf403381da) (w 0xcc23785c30e1a 0x24bc1b48171108e 0x34430853d01da 0xc2419d403384d2)) (q (w 0xf642b040ed8c12 0x5c6006884a823b 0x9a20d2c1491859 0x1d12149c25911e6) (w 0x153c13442cd8292 0x66e0cd826885af 0xbce28b83b70bf9 0xd9a184c3570d75))) (q (q (w 0xd2c6518309089a 0x1e1c58987968613 0xc662ef86dc862b 0x11dc54b84611515) (w 0x14ec1a543358b9a 0x17543bc433984d2 0x5840b180d301ca 0x2dd403181b282c7)) (q (w 0x145c19a87a902c6 0xb8c10c81df03fa 0x74c27284090e4a 0x1b6c19c877d0292) (w 0x1c3438b869d117e 0xd0435a85bf0e32 0xd2c0b08a9d06a6 0xc64184870b0d72)))) (q (q (q (w 0x114435d416384d2 0xd2c0b187a50367 0x1e5c0b287a482c7 0x27343bc416581b2) (w 0x9a42e1870d14b6 0x5940d9882f0f2e 0x1c2c1a5831902c6 0x58e1a58ca30612)) (q (w 0xb320b2c135165d 0x13d463d4145828a 0x72619881c883a7 0x9920efc58d051d) (w 0xccc01542658a0a 0xa3e27f8bfa8057 0x2962129c33304a5 0x14d458d42cd801a))) (q (q (w 0xc6628088d68613 0x236a19ac4ff0de9 0xbbc3e543398686 0xa61a180288677) (w 0x12ea02ac2c300a9 0xfe4074434389ee 0x5f61b5817c81d3 0x137207ac41b01e9)) (q (w 0x8d4134434b895e 0x8e611c8268846b 0x9a20b9c17304d1 0x90c13442418482) (w 0x8be11782688487 0x9a2039c07304d1 0x1ac134406f80de 0x1b6036826880d7)))))) (q (q (q (q (q (w 0x9a20cac19504d1 0x5ec1344197832e 0x1c6038826882f7 0x9a20d8c1b104d1) (w 0x1c0419241b7836e 0x5e4265426991fe 0x62c277434f8666 0xd5e0398a9486a7)) (q (w 0x32321acc5a30995 0xd9e3b785c30ae6 0x2721bac1b3105d 0x1b7204ec70b02c6) (w 0x57c35a88f7046e 0xd4a1bbc82f0e16 0xc5447b43538b72 0xd342744315885a))) (q (q (w 0xd44368853d01b2 0x17e438540d98d82 0x57c0b081b0870f 0x57e368824311ee) (w 0x1afa0b0c1950ecd 0x256401e415f82be 0x11945f1403d8b86 0x29f416284990172)) (q (w 0x36438484af0696 0x1b8c37586db08c2 0x1c5c0fe864d0c6a 0x317438c870f0e1a) (w 0x1ae418a85c70e7e 0x1b042d9837706b2 0x57c0a482c3007a 0x58c35a83410946)))) (q (q (q (w 0xe1c4a2882f06a2 0x1b7435a823682bf 0xc563cd870b02be 0x1afc18a867b105d) (w 0x11943094315810e 0x188431586750456 0x126405f80b9073a 0x7f40a482c308c2)) (q (w 0x16c406c438784ea 0xe1c1a5870901b3 0xddc16483590d72 0x18d445586eb0db6) (w 0x1c5c360869d0c9a 0x8ec38c870f0e1a 0x6cc41785c3007a 0x1ad41a083150292))) (q (q (w 0x1c2c1a88163010e 0xf60af86dd0f36 0x1b7206cc0d90d81 0x57e1ba85df170a) (w 0x2cc1a981c90699 0x3640afc15f0df2 0xd4404384f70e12 0x57a0d9c375007a)) (q (w 0xdd401e8351010e 0x25341a6415f81b2 0x177c1a885b906a6 0xd3619c88dc862b) (w 0x1be405981330d7d 0x8c54683599556 0x193401e808702da 0x177c36e85c50e32))))) (q (q (q (q (w 0xd6404f416d86ea 0x5b44d881590052 0x1974350834d0002 0x1ad41a086af0cd2) (w 0x1c64326803d010e 0xbcc257887d0dc6 0x57c384817d0e1e 0x1b740d985c50e1a)) (q (w 0xa92000c3750bbe 0x10cc4498ac901ca 0x2ea4240857b0a6a 0x173443e8001082a) (w 0x2284387803d0d6a 0x57c38484af117e 0x1b740d985c50e1a 0x1b72000c3750bbe))) (q (q (w 0x1c3445085df177e 0x51c17981ea813f 0xd5c38e844d0e16 0x15e412a88c306d2) (w 0x1c6432681630d6a 0x27c36886bb1142 0x1714386815f0e12 0x1b7407283750366)) (q (w 0xa4051416d8bbe 0x1c2c0a388af08ca 0xdac1ab844d0e3a 0x58c35a834106d2) (w 0x1aec326870f007a 0x1bac0e6809f0da2 0x5b4145818d1142 0x1c2438c868d01ca)))) (q (q (q (w 0x6cc2e2870d02be 0x28e1ba85df0dba 0xf6417986f70685 0x394051897f086e) (w 0x228404386b50682 0x1c24000809f0dd6 0x6cc2e2870d02be 0x61ba85df0dba)) (q (w 0x2cc0e4844d0139 0x21c35d80010df2 0xd3c35c8375007a 0x60b18351007a) (w 0x9ba01ec2430371 0x21e05f80ff0046 0x6d45d281731489 0x8e411781d6813b))) (q (q (w 0x5ec1af8788813f 0x3fe0c58a048147 0x57e28e83610991 0x11040b1c44d1069) (w 0x26c027809682db 0x230c26a89d6809f 0x211204bc57501ca 0x30cc3f241b38c16)) (q (w 0x2c2a0d9c8350366 0x165c4fb41c98b46 0x34c14a829b05c6 0x22842dc818b09e6) (w 0x170c38681eb917e 0x20ec61987e50916 0x122c27c828084df 0x9c0b7426f84de))))))) (q (q (q (q (q (q (w 0xaf4127860304da 0x2013c6590cce 0x1e02065c0cb018a 0x9b642b885f183e) (w 0xa061bd819f093d 0xa96258817b0c61 0x27202dc30d00b5 0x44c0c381d704be)) (q (w 0x62c0db81b5046a 0x6e410381b4813b 0x97e11c81b8840f 0x314a179c18b036d) (w 0x29c41354341857a 0x1c6438686350dd6 0x16d4213426b8b8a 0xa5c10481b08687))) (q (q (w 0x14640b484bc869b 0xd5e23b8c8886a3 0x218c3ff82b110b1 0xdc41b42b190be) (w 0x240427c835990be 0x110c41b435f90b2 0xc34121833686eb 0xdee29e828086ef)) (q (w 0x14c0eb81e50371 0x7940d84053832e 0xcdc10b8278870f 0x147c11c856c842f) (w 0x14740bc84c88473 0x5440c2439198b6 0x7b60a781ec830b 0x2029c0530361)))) (q (q (q (w 0x4600d80170022 0x90c12489050802 0x6ba00bc53d08ce 0x5dc13f401b90f6) (w 0xe5662083988493 0x29f448843a38656 0xbb406e82688787 0x35a134c2850fc2)) (q (w 0x11641c240d798aa 0x19b44f08026870b 0x11840fe822b0cea 0x52413a823b0592) (w 0x22ac38c86350d3a 0x1b6c38686eb0e1e 0x9a2013c5c70e2e 0x1c6434e83c58266))) (q (q (w 0x20f41e243c78b8e 0xf462e187190d3a 0x1a21e9c3f308f9 0x9cc13b802301b6) (w 0x170438c8635151a 0x2b14022826a84e7 0x3540fd8a7f02de 0x9cc05c80bf0c4e)) (q (w 0x19bc31d865b0cc2 0x1c6432682e70c3a 0x7f42e0870d0dd6 0xdc439d820283f7) (w 0x1e4c0fd40238046 0x9ae37f862083f7 0x9ce1a0828f00a9 0xa3c32d816f06cd))))) (q (q (q (q (w 0x18d41648a9f0c3a 0x1c6434e870f1156 0x119413980bf0b86 0xb24204832503fa) (w 0x1c3c45586350292 0xb0c2e187190d3a 0x24641d983a482df 0x1c3445087190c9a)) (q (w 0x9ce2e087170db6 0x12bc1a583710405 0x97e0f2825e8407 0xa3e33186a30405) (w 0x6ba173c84d078d 0x1a62148c2910412 0x73415c81bb05d6 0x6ee09f84f901ca))) (q (q (w 0x1860da8061040d 0x6da103c2411711 0x904039820702c2 0x90403981b882c3) (w 0x273c1e9814a80e7 0x6760ce81ae8297 0xf4c35980d504d5 0x2fc05c826b828e)) (q (w 0xae62e287170db6 0x53c19e8113126d 0xe141978be885d7 0xd2e1b5832f89ae) (w 0x1a34570868502c9 0xd9e12685bf0e32 0x15ac508840b02a5 0x182409d87730a8a)))) (q (q (q (w 0xefc2064371848e 0x1ec04d83e503ee 0x3fc2cb83528137 0xa9c154801083ef) (w 0x362153c53d0c12 0xaba06cc06d00e2 0xf143f442a98fc2 0x14f448282a686a7)) (q (w 0xc92153c2430c12 0x204c1574385947e 0x2e43e843b3909a 0x273c5d38b75078f) (w 0x4d40b28b5b01ba 0x1c64326868d049a 0xf6e26883d78b86 0x2e44eb820101dd))) (q (q (w 0x3be07288bd017e 0xc443e6809f070d 0x80612c818b174a 0x71c1898c151109) (w 0x299c2a681de8623 0x164c1888295123a 0x2b8c06b8b3483bf 0x1b4206bc149049a)) (q (w 0x1f92037c06b00de 0x1a7441e8295878a 0x1fec57885c70e32 0xe1e54f83948623) (w 0xf1654f84610745 0xc421eec0b504ed 0x7ec19543118886 0xb0c23282750592)))))) (q (q (q (q (q (w 0x20ec40783d308c2 0x1a7421682851922 0x1c3c45587190c6a 0x5242e387170db6) (w 0xdfc234801c8657 0x964198829310e6 0x16f430c88410656 0xaae57883110556)) (q (w 0xf12195ca9f0745 0x12a45e583f3101e 0xc1a1d1c14908de 0x1da419880cd0876) (w 0x20a443a8469004e 0x2f2c25489dd0746 0x16cc0a482ab08de 0x1c6434e842d1922))) (q (q (w 0xc442e387170db6 0x74183402795e2 0x1fec0138836803b 0x1a741c240278886) (w 0x52416185c30e32 0x2cac15b80d68557 0xd4a06bc1490d8e 0x1a7445582650556)) (q (w 0xaae2e187190e1e 0x176064805d087d 0xa52064c179035d 0xa562e187190d3a) (w 0x540004311907a 0x3ca007c019001e 0x1104013401585ae 0x8b4141805a8033)))) (q (q (q (w 0x11940a5405b84b2 0x4d404380b908c2 0x193434680dd02ca 0x1c5c36d87190c6a) (w 0x20f43f2824d0b8e 0x2bc442088371076 0xa6216bc4410fc2 0x77e00785b303be)) (q (w 0x1d0441c817b00f1 0xce4135806303a2 0x11841e9810108ca 0x2f7c09a875b0172) (w 0x20dc41d880f08d2 0x1b8c38c864d1082 0x171c38b86db0e1e 0x34c2168c9115e2))) (q (q (w 0xc340ef80f3003e 0x1e622082d70032 0x59c0bc81cb10ad 0x97429f827f056a) (w 0x16a0bdc331018e 0x52a02dc00f0b66 0x9fc3ad824b016e 0x74441c8179014a)) (q (w 0x11945d380b50672 0x3740b283d308c2 0x1a3441e8331026a 0x1c3c37187190c9a) (w 0x52e2e387170db6 0x210441b883b0fca 0xcc4220805b0fc2 0x110c578801900f2))))) (q (q (q (q (w 0x1e642d83528033 0x620e5c4430fc9 0x77e3f081cb07b6 0x316c25088c70995) (w 0x110c0ef883684d7 0x117c058828c83bf 0x106c2d9826b0bae 0xdf43f284b10b46)) (q (w 0x110c0ef89af0962 0x2c6220862f0032 0x17541c082610629 0x62c2d980f3087e) (w 0xa944d28af483bf 0xb8c16681df0b96 0x64221841b04ea 0x1c3c45587190d3a))) (q (q (w 0x110c3fd80b10b8e 0x6ba135c443106e 0x2a4a146c21900c6 0x5cc0d7802d0062) (w 0x165c2a48047046a 0x3fc0ef85ff035a 0x110c20d826b061a 0x3c05880190316)) (q (w 0x984270402d8882 0xab427583150be6 0x168c25880f303be 0x62c01689af054a) (w 0x110c20d85b30162 0x1a7403c402d8032 0x1fec22183108063 0xe0409c40798886)))) (q (q (q (w 0x79413e81e7033e 0x29412380cd077a 0x2c600783310836 0x231209cc02d0032) (w 0x110c41b81390886 0x33c00a413980f2 0xa4c3938547062a 0x4e200ac3310316)) (q (w 0x110c01680150882 0xbf41b340198032 0x20f409a8b5b0d8e 0x1a34326802d9076) (w 0x1f843f285c10e32 0x642d9881d03b2 0x1e41ba8443001e 0x1f841eb87e48273))) (q (q (w 0xac20b9c44309a2 0x6b642d87e9055e 0x1f842a885e502e6 0x4e600c813909a2) (w 0x1ac2a1805d035d 0x33c2c980010bea 0x85c052827b02a6 0xb640f283650a7e)) (q (w 0x1e41218609103a 0x110c198841b0b66 0x17600781390032 0x1c6434e82690ff5) (w 0x72c41e81350b7e 0x6402e8443054e 0x1f842a885e5035a 0x17602e801909a2)))))))) (q (q (q (q (q (q (q (w 0x1e622182ab0ff5 0x11a43ad876704c5 0x159c0af8543081e 0x312c28f81750472) (w 0x71c304824306be 0x3c00c85b3103a 0x17403c84430273 0xb641cd831680f3)) (q (w 0x5e418887fb103a 0x16cc03c84431896 0x176007805d0032 0xa9c3fd883d055d) (w 0x17422187e500f3 0x5ba02ec0190fc2 0x54e2168c91096a 0x206c3ca8a9f0321))) (q (q (w 0x5ce1a28005103e 0x2a7c25784650785 0x54c0b9883b1072 0x1bac36d82c908c2) (w 0x7f434e86351156 0x1c64387870d0e2e 0xb0c2e3873f1042 0x324400c85510266)) (q (w 0x54e02e842d050a 0x5ce0de83350ba1 0x207418682dd066d 0x1fec3ad82430c12) (w 0x642d9815308d2 0x110c41b800f00ba 0x1a7413a87fa82a7 0xb8c2e380330e32)))) (q (q (q (w 0x110c0c584eb087a 0x16cc0a9853d054e 0x1fea0a9c05d0032 0x110c624813902de) (w 0x324400c855106be 0x9d209cc153085a 0x10f4171803311fa 0x110c0c584eb0ff6)) (q (w 0x16cc09c853d054e 0x922019c05d0032 0x3c44ff8001016a 0x4e6149825901a6) (w 0x106c1838411087d 0x9220a9c00f0662 0x54c0788001019e 0x232c19882590526))) (q (q (w 0x642d9805d0066 0x190200cc441001e 0x5d4023403381ba 0x168c2588c5b0996) (w 0x11e00789af186e 0x40405c80db01ed 0x312a02ec1350206 0x441c887e500f2)) (q (w 0x1f8400c8497092a 0x124400a802680f3 0xfdc11540158032 0xbc41aa86710ce6) (w 0xb2409b873f1042 0x18d434e82c3153e 0x118438788ab0e32 0x1c5c36d84a90b8e))))) (q (q (q (q (w 0x441d7846f0b8e 0x203c00c8497092a 0x11c14a4027907a 0x125424b841b15e2) (w 0x5ba023c83d0032 0x2eaa06dc83d1892 0xa5406d80f78316 0x10e401380470aa2)) (q (w 0x110c3fd883d0032 0x18c0278084804f 0x1d6c02e814d00fa 0xf4c120846908c2) (w 0x125400882d50422 0x20f44078027092e 0x12a41f887190c9a 0x6423787170db6))) (q (q (w 0x1acc016828e809f 0x12bc53e83510d5e 0x20ec2308aff1072 0x13c3048243054e) (w 0x1bac36d84a907e2 0x1c5c346864d0dc6 0x171c38c870f0e1a 0x441d7846f085a)) (q (w 0x640138497092a 0x170a016c83d101e 0x4445e2404f809e 0x3440ba80ed0b2e) (w 0x14740af875b0ece 0x312c234854518b6 0x182412182a7120a 0x1254008802d009e)))) (q (q (q (w 0x3c0138019092e 0x5418840278886 0x5609a80270ff6 0x11a441d80b10eb5) (w 0x5402d87e50296 0x4d401383311082 0x11a400e4015901e 0x1fec14a82930272)) (q (w 0x9c41e83310b66 0x91c10b401d826a 0x59423480b50eb6 0x182412180b30fca) (w 0x9c00a8551003a 0x8046254015826a 0x440238391052a 0x4d40138497092a))) (q (q (w 0x3c00a883d0032 0x5e462d8b7e8023 0x761988af1135e 0x742a880b300f1) (w 0x125400a80110ff6 0x6409a8027092e 0x6424883750886 0x3aa00ac8450023)) (q (w 0x17bc48840199922 0x894421401d93d2 0x210a013c87709ea 0x6aa016c4450886) (w 0x29c08c40478a52 0x26c03d806f022a 0x9041038a4502ea 0x2442027c00f029a)))))) (q (q (q (q (q (w 0x319c45382bd05fa 0x16e06e8399175a 0x16c5d682cb18cd 0x30202dc0dd0732) (w 0x14b408f406f801e 0x1ee03880a280f3 0xb7a03ec00f03ad 0x3c3b94085801e)) (q (w 0x28e00787668137 0x2052053c00f0f99 0x3c1dc40b1801e 0x346007813a8183) (w 0x2a3a06dc00f1489 0x3c10440ed801e 0x44600782ea8207 0xdc208ac00f02c1))) (q (q (w 0x3c0f64119801e 0x4de0078290823f 0x27a04ec00f0139 0x3c029409f801e) (w 0x4e6007818480a7 0xd3209dc00f0459 0x3c1a1414b801e 0x3e007820082a7)) (q (w 0x6e20afc6051341 0x18aa0b0c1b10352 0x193437183a1058a 0x1cb41b784a707ee) (w 0x4bc257890f0e6a 0x20b443b80271366 0x118423b85cd10fe 0x144401688531116)))) (q (q (q (w 0x1b4c59d89f082cb 0x4c23b81eb013a 0x61601688531116 0x5940c287e30fe9) (w 0x221c445801310da 0xdac243812e82cb 0x59402c412f8b9a 0x222a0b2c8431016)) (q (w 0xb44298185812a 0xb4092416582ca 0x1140268a328353 0x1a3426041ab8e46) (w 0xdb436f829d073a 0x9340d583d307e6 0x16a0d5c13501ca 0x2274311804307e6))) (q (q (w 0x119409a81ab132a 0x39443f882d08c2 0x6a401688530fea 0x113442141ab910e) (w 0x6ae0d581ad90c2 0x98406cc0d90139 0x4c07fc5e501fe 0x21dc421880b02ca)) (q (w 0xce40e841658356 0x3f432386e301f2 0x2a0a0d5cb9f0a22 0x2e401480af0dce) (w 0x6ae5cf85110356 0x1b8c07d802503a1 0x9636f86d50c9a 0x37c09a84790355))))) (q (q (q (q (w 0x21fc416846108ca 0x4c436802710a6 0x210c0b284d1110e 0x5964218059005a) (w 0xa440386970655 0x1b620d7c5110292 0x6bc1f9862307aa 0x258a0d7c5110292)) (q (w 0x12a431186df008a 0x228402541bd8292 0xca44c986950ae2 0xe645d681bd0aaa) (w 0xb0c0a484e308c2 0x1b7c5ee89628097 0x12c1f983d3037a 0x138c05f80b9035e))) (q (q (w 0x1444230887f105a 0x3a40a4801310da 0x221c01688530586 0x214c232812501be) (w 0x12e4218165005a 0x6aa074c2b301f9 0x21fc41681a908ca 0x524016885308c2)) (q (w 0x6ae2328028824b 0x1b4c403805500ea 0x4943a385070daa 0x1444372846102d6) (w 0x210c009886d0586 0x221c43f882d004e 0x13440a4802d10a6 0x4e0d681650096)))) (q (q (q (w 0x2b9c28b80bf01f1 0x6341a8836b00b6 0x227c0e68bbf1592 0x1bac6088a990286) (w 0x191437188a31142 0x11e409a80df0c8e 0x1c6c013c4af049a 0xb2c0b4896a8097)) (q (w 0x50c45e82fd15ce 0x19f427886cd0d1a 0x3f45d380b90096 0x93401b886d004e) (w 0x37c009887f105a 0x214c43b8843026a 0xc344454027805a 0x9c43a782b5066e))) (q (q (w 0x2e842b5816b0a4e 0x21fc2548bcb07e2 0x72025c02d10a6 0x222c13880810596) (w 0xdac416804b0c12 0x11e45e58ba102d6 0x2fc016885310fe 0x2efc5648bcb1742)) (q (w 0x22fc36f889f1172 0x191432689291142 0x4d406f887f0c8e 0x214c43b824308f2) (w 0x4c01387f51016 0x8fa025c86d005a 0x1d2c0c3814d03de 0x3ec03180670372))))))) (q (q (q (q (q (q (w 0x11945d0801f017e 0x227c5df8ac91662 0x11e409a80df10fe 0x202c42988770486) (w 0x210c01b804b005a 0xb2c1da401f8026 0x17343a7808113d2 0x182407683768097)) (q (w 0x11845e5804b1116 0x22ac36987331662 0x7c36288a112fa 0x4d4416803710da) (w 0x214c43b824308f2 0x210c01387f51016 0x229a00fc02d0026 0x155c171845d133a))) (q (q (w 0x159c0fa85d70cca 0x55c41280ed0f06 0xdc30480b10a7a 0x1f8c0a0888b0ed6) (w 0x210c09a80df0fea 0x7c009880b0486 0x45a013c02d10a6 0x28c06d80ab03de)) (q (w 0x68c5d2829b018a 0x297423482610ed6 0x62c17981b100e2 0x90c00f80270b72) (w 0x164421880b0026 0x524074401f9086 0x1945d689d2804f 0x210c0d480588097)))) (q (q (q (w 0x214c0998c7280b7 0x7c161805b005a 0x188c1fa804a80eb 0x214c0c2801e8097) (w 0xe245e240ab805a 0x14f40c58bab09d6 0x12c44d40b18b6a 0x1f7443b404b88c2)) (q (w 0x118443f836901ee 0x21dc25784de818b 0xf3c02186f10162 0x2f74364846507fa) (w 0x226c21b86230096 0x154443f882d018a 0x2ac05c80bf016a 0x21b40a4805b08c2))) (q (q (w 0x4c4218075006e 0xb0c08d87f501be 0x1640168853003e 0x8d403e40139086) (w 0x10e11a84aa803f 0x6e426382350a45 0x16646288368097 0x16602c84510025)) (q (w 0x4a016c02d1069 0x16602c805b889e 0x1d600984510059 0x2e82055c2510025) (w 0x3944f5808700fe 0x31623b8ac9049a 0x62407d8063036d 0x15d41cc84db175a))))) (q (q (q (q (w 0x10cc03f813507a6 0xd5c377880f01be 0x1ccc36d847708ca 0x1cd4326872f12be) (w 0x3a641e85290e9e 0x20e42f182b5009d 0x3a40ae84f50aa6 0x1d0412080c50fca)) (q (w 0x257c36d84651676 0x1ccc32686351156 0x20f439a872d0e5e 0x173423b87fb0e9e) (w 0x16405588370a52 0x13e009845100ea 0x31600684511075 0x1d2051c30f0145))) (q (q (w 0x1a7c01240e988f2 0xe64359836f175a 0x12a43118b9f08c2 0x37c09a84651072) (w 0x211441e85a902be 0x13c06280e9101e 0x963fd801300ea 0x181419f80a30679)) (q (w 0x1fec422814d0482 0x16400980250422 0x1b40004025809e 0x1144012404f80e2) (w 0x9600981f30026 0xe9202cc4790059 0x1b7c369864d1142 0xe1c194407188ca)))) (q (q (q (w 0x9c05c80af0d36 0x1c425483f301be 0x1184055880f107a 0xb0c016846500b2) (w 0x4c22880250292 0x21040098451106e 0x4c227801308a2 0x154433d88cc804b)) (q (w 0x254013c013004a 0x28fc4a1402d80ea 0x4c22888370292 0x8cc013807501ca) (w 0x4c3eb805b0026 0x180401684cc804f 0x4e0128013004e 0x96422803710dd))) (q (q (w 0x13b4013c4511071 0x20640094025804a 0x14bc23d85e8805b 0x16e0ca829680b3) (w 0x7a037c5b500dd 0x1dc42a401f8226 0x1f9c00887f680e3 0x21e4008884a80eb)) (q (w 0xf34102831880ef 0x1194476889308c2 0x1c3445f847f02ba 0x4c2e187170db6) (w 0x28e20c85dc812b 0x2ae165851909cd 0x2be280874f10b5 0x1ff2062cc61102d)))))) (q (q (q (q (q (w 0x218a074c80d0022 0x216207bc8470022 0x270a07cc871046e 0x28c0b940fb849a) (w 0x93c30185d108c2 0x14d41818b1e8147 0x213400888828237 0x204c0088830824b)) (q (w 0x3f40208a8c8283 0x1062e387190c9a 0x212206cc72701b1 0x20a6c86f0022) (w 0x4a0abc2a50f3a 0x1c9c027415f94ae 0xf7c0ab409d813a 0x32c05841578962))) (q (q (w 0x36c14b40b186f6 0x36e3d080128197 0x3fc0a98c3700f9 0x29f410141538316) (w 0xadc07d4165895e 0x2b8c14287e10582 0xb9407d416b849a 0x2dec192896b03b6)) (q (w 0x193434e80d702d6 0xa143f081490c6a 0x1c64346824d15c6 0x244206bc0130b86) (w 0x32441e4846508c2 0x4d404083d30d7a 0x22ac2e6815f012a 0x1b6c38688bf0e1e)))) (q (q (q (w 0x25600985c30e2e 0x2540b5c0af046d 0x170c38688bf0946 0x5441a40958026) (w 0x1db4008875c802b 0x9dc1e3810082e7 0x3744e78a4d0d8e 0x1c64346864d026a)) (q (w 0x57c009824d0b86 0x62c15180d8830b 0x21540ab80fe81b3 0x3a40c2807501b2) (w 0x2540b9801500ee 0x40206cc01308d2 0x18c13a86c701c2 0x76c0dc869d0c9a))) (q (q (w 0x10240b387190432 0xb0c00980570b86 0xf4c01440578292 0x1c5c02a86db08c2) (w 0x13ec2e387250e1e 0x21440a684650a22 0x110c42a80b102ae 0xb0c0a4805700ea)) (q (w 0x49400a817301b2 0x4c234815f00ee 0x2c840774055812a 0x1c64346824d0326) (w 0x4c2e1870d1142 0x3fc0ba8b5680af 0xda40fb407782a6 0x227c13287ef1106))))) (q (q (q (q (w 0x128c02b823701f2 0x1c3c38688a11156 0x4c04a80550b86 0xc6c132823680ab) (w 0xfdc024862a80af 0x9340738c510ade 0x4c27c82850fc2 0x53401b82a08093)) (q (w 0xb2c4b581690092 0x9dc0c680fb0172 0x293417b84610d8e 0x1a3409a80dd139e) (w 0x22ac38c86350c9a 0x1c0c38686eb0e1e 0x1f8412685c30e2a 0x1f8c00a8125050a))) (q (q (w 0x1945d640498026 0x1741cc83fd0a6e 0x11842328b6d003a 0x203c23f815d0102) (w 0x22ac38c86350c9a 0x324438b86db0e1e 0x170c38688bf14aa 0x1e5202ec5cd0026)) (q (w 0xd14002881b0322 0x90c2b44065803a 0x2ac27388010a1e 0x149c01b80650596) (w 0x2db447683f10542 0x574040846108ca 0x1c3c455811b08fe 0x324438b86db0dd6)))) (q (q (q (w 0x1c3445f8a550092 0x1742e680130b86 0x8c06a405d80aa 0x18d413b8a370082) (w 0x170c38686eb0e32 0xc3408a40238026 0xae422188550e86 0x1acc33186a70046)) (q (w 0xf4c23286af0cda 0x5cc00a814109f2 0x4d4230807508d2 0x170c64887170db6) (w 0x110c03840238026 0x17400a80e90046 0x8e00980550092 0x12bc2888a7d0145))) (q (q (w 0x143c5ac814d09ee 0x174405c846502ce 0x1c6431a83410c06 0x1c34375870f1156) (w 0x5042e187170db6 0x13e40fd40418026 0x4c2e187190d3a 0x5bc27b81648093)) (q (w 0x199c355865f0092 0x50400a80410cde 0xb2406b81fd0f66 0x52413a82650812) (w 0x1a74011831b0586 0x22ac38c86350c9a 0x1b6c38686eb0e1e 0x4c02a85c30e2e))))))))) (q (q (q (q (q (q (q (q (w 0x22fc251816a8047 0x10600985c30e1a 0x2d453689c70a11 0x22bc2698ac90826) (w 0x11e41cb883d0a06 0x63c11b8135113e 0x1a3412680e513ae 0x228437187190c9a)) (q (w 0x4c2e1870f0e1a 0x17645c80868093 0x2243488305024d 0x2b242548bdd073a) (w 0x4045d3827706de 0x257423c81c30382 0x8dc06f8135113e 0x1c6432a864d0092))) (q (q (w 0x1c5c36d870d1142 0x8c02080130b86 0x22ac011805700aa 0x8e00985c30e1e) (w 0x10642380c30ff9 0x1ffc43180770fd1 0x1f92024c859106e 0x2a0a02ac7fb080a)) (q (w 0x1d6a02bc3b70a2e 0x1fec42287e500de 0x1be02a883680cb 0xde40c58b950139) (w 0x20dc3ff88470fd2 0x110441a407790b2 0xb40b680768103 0x111c3fe40778046)))) (q (q (q (w 0x101422387e68113 0x78c4d940898112 0x1bac45f83c90692 0x1c3c38681d51156) (w 0x14a427c8b730b82 0x2562e680130aa2 0x15204ec375108d 0x22202ac0131032)) (q (w 0x25404e8055005a 0xb6011801300ee 0x15607b844d0029 0x324401680230026) (w 0x1fa40f08856805b 0x28c4137844d10b2 0x24441b783b70a72 0x19bc1c586fd0c4e))) (q (q (w 0x17429380e70ce2 0xbec1818a8902fe 0x15e41a38575082e 0x17ec2458c331776) (w 0x18d406f85cd17ee 0x193445f870f1156 0x1c344508bbf0e32 0x19202ec0130b86)) (q (w 0x15440248065889a 0x193450180648093 0x4c2a885c30e32 0x40ad81f080cb) (w 0x10ac3ce8bc50b32 0x154403d85a306b6 0xa203bc0b50ebe 0x215c0e981d1076e))))) (q (q (q (q (w 0x1bac38786e300ee 0x2efc38c864d1406 0x4c2e1870d1142 0x1d12014c83710b6) (w 0xa413b8131022a 0x1d7c3f485b5061a 0x19441b87ff10c6 0x193450180df0092)) (q (w 0x17400985c30e32 0x13404881008053 0x64a024c0df0762 0x1360098b210dd2) (w 0x4840988ac917b9 0x2292032c8af1556 0x1fec42281b30696 0x1c0c216844d107a))) (q (q (w 0x93459082850e2a 0x1c64346809709f2 0x4c2e1870d1142 0x89c285832e80ef) (w 0x216c47783c90a2a 0x25c03280b900ee 0xbf4024804d09f2 0x22f40a189cf010e)) (q (w 0x37c014824d1642 0x1c3c45586350d1a 0x1c54381870d1142 0x170c38c864d1406) (w 0x1ba014c05d0026 0xdc0764077889a 0x90c1868909066e 0x1ffc431875f0fd2)))) (q (q (q (w 0xa84009806f00ee 0x15c40aa8b3880df 0x3ec12180e7023e 0x1fec42281b30eb6) (w 0x18d4216844d107a 0x934142870f1156 0x1a3445e82e31642 0x170c38688a10e32)) (q (w 0xd4442b40778026 0x20dc1af80fb006e 0x134404b807710b6 0xbf4024804d00ca) (w 0x22f40a189cf010e 0xa84037824d1642 0x2284501805d0052 0x1a3432686350dc6))) (q (q (w 0x170c38c870f0e1a 0x8c009802d01be 0x12242898af48053 0x140228437044e) (w 0x8741aa863900d2 0x8411d82c9064a 0x2a7c19180df177e 0x18d43268bc90266)) (q (w 0x22ac132870d1142 0x1a743c9831b0e1e 0xb0c00985c30e32 0xb245a680ba800b) (w 0xb0c0998a9f01be 0x1c6431a864d0d3a 0x22ac132870d1142 0x4c18d85c30e1e)))))) (q (q (q (q (q (w 0xa400280b9017e 0x170c38c864d0646 0x36a002c0290026 0x1402a80290586) (w 0xe9a002c0130046 0x1fea009c487162a 0x17c2774021889a 0x282c0004023833e)) (q (w 0xf045c1804b0a7e 0x12c40e482a5069e 0x140bc83330b6e 0xb639488368053) (w 0x8bc0cb806b0191 0x24843f24045800a 0x20da024c83b106e 0x22fc01b80151152))) (q (q (w 0x12e49185c30e1a 0x20dc0fc80590461 0x7e2026c5cd107a 0x2d64221850f109a) (w 0x2db417c82ff009a 0xa143f08b730a52 0x1fea026c00502f2 0x20dc41d84c30052)) (q (w 0x1345e88443107a 0x1c3445f8179096a 0x1402585510b86 0x2f44221802c8053) (w 0x5e425a802909f2 0x9fa014c0050096 0x1409a8b2f016a 0x23545e8859709f2)))) (q (q (q (w 0xa400a80f70886 0x5e419984b50096 0x9740474015800a 0xb600280a48053) (w 0x3243ad820f013d 0x140bc8333006e 0xd6c5f88a3c8097 0x12c42088890c32)) (q (w 0x11bc1b984d50af6 0x2b2455182290312 0x2412a8417162e 0xa1c05a80630762) (w 0x11a459a8b75174e 0x5e414287e10292 0x1c64326868d0e1e 0x3942e1870d1142))) (q (q (w 0x12e00280151866 0x12c15080370ff5 0x13641e82368097 0x5402582d5006e) (w 0xdcc608403786b2 0x11dc017838d13d6 0x39445f88a10026 0x1abc0d08c788097)) (q (w 0x105c28182290a0e 0x2e9c1d8800904aa 0x2cd4527846516ea 0xa143f0814908d2) (w 0x1c64326868d0d3a 0x228403f87170db6 0x1407285c30e1a 0x140668bc480ab))))) (q (q (q (q (w 0xb6c05b80a880b3 0x73402c89c10eae 0x2d5c46a8c851006 0x1f8440287fb06b6) (w 0x228438b8179050a 0x3942e1870d0dd6 0x15600280550aa2 0x1cdc05a8147115d)) (q (w 0x1d6c1ad807304a6 0x1540028179005a 0x11a42e187190c9a 0xe4a02ac037002a) (w 0x148c02783bf00c2 0x6ec3ff802b02f6 0x21642cb80590ebe 0x2d645ab88d506be))) (q (q (w 0x5e414287e106b6 0x20dc002885b0aa2 0x1bac00a803700aa 0x1c3434e864d1142) (w 0x562e187190e1e 0xae09982ed050d 0x44c0ce4037911a 0x9e413f809b0496)) (q (w 0xcc5978063016a 0x170a02ac0050256 0x11341e8402b8056 0x17e619816c80bb) (w 0xafc2fb81130425 0x9e41d583bb0136 0x22bc5ba80b500c6 0x4e43ad8741027a)))) (q (q (q (w 0x21143fd860b005a 0x4e2030c00501ca 0x17c03040658c16 0x170c38c864d00ba) (w 0x5e400a844d02da 0x140144015800a 0x5400588428053 0x14032400b800a)) (q (w 0x1762348754802b 0x5e41ad88d500b2 0x2c3f487e5000a 0x17e22687e480b3) (w 0x21ea005c0590016 0x66c0d881b50206 0x25d41468a8c80b3 0x170c38c869d0266))) (q (q (w 0x150402c800080cb 0xccc0bc81830052 0xb3a02cc00504b2 0x17ec23186bd05f6) (w 0x1a6455846b0b9a 0x1e7a005c0590015 0x2e0c263406b88fe 0xccc129839f06c2)) (q (w 0x86c005406f800a 0x26c089805280e7 0x114037405385a6 0x6940a280cd010a) (w 0xccc0bc80290002 0x92022c0050a36 0x266a012c00b096a 0x11b432581610d36))))))) (q (q (q (q (q (q (w 0x1bc05a80cd01fa 0x340728049004a 0x11415a845100e6 0xc6c0bc8429089e) (w 0x11443f280050016 0x29446240258016 0x11440bc80250ff6 0x1ffa022c0050016)) (q (w 0x146c227800100a6 0xccc0bc80290852 0x9402280050016 0x960c48a2c8017) (w 0x9da005c0590015 0x9ea022c0dd026a 0x1413f4049800a 0x166002827c80a7))) (q (q (w 0x9e2037c00505b1 0x140664073800a 0x1ee00280c680ef 0x97203fc005019d) (w 0x141904085800a 0x2260028330810f 0x96a047c00504b1 0x141ae4091800a)) (q (w 0x25e0028362812b 0x219204dc0050135 0x141bf409d800a 0x28e0028382813f) (w 0x1762052c0050735 0x1412b40a9800a 0x2c600283ac8157 0x2201ac0050069)))) (q (q (q (w 0x140604009800a 0x2ee00280d08173 0x108a05fc0050505 0x1422540c1800a) (w 0x31e00284b68187 0x133a064c00505a1 0x1410640cd800a 0x346002821e819f)) (q (w 0xb8206ac0050a7d 0x1418340d7800a 0x24e002809281b3 0x3d2059c0050165) (w 0x1424740db800a 0x39e002824681c3 0x792074c00502ed 0x1408c40ed800a))) (q (q (w 0x3d6002825e81df 0x4ea07cc0050525 0x1400740fb800a 0xaec163811c800b) (w 0x3e1fd8a071942 0x1c6207ec0e700b1 0x214a018c5c30062 0x10c19f40ff82e2)) (q (w 0x182c073814f0222 0x1c05583e28087 0xad40b38096800f 0x179448d8bd2812f) (w 0x2ae2e1870d117e 0x7143278461020d 0x1a344bb8a5114ea 0x26ec39a82c70d2a))))) (q (q (q (q (w 0x1ac2348b2d039e 0xbbc06e847f1152 0x173405587f510fe 0x1ca4405406b8292) (w 0x1ca442940ab8fbe 0x1ae03580aa8207 0x1ac43080310ffd 0x35405f80008063)) (q (w 0x295c00c406b8112 0x1ec03f80008033 0x1fc07480528157 0x1ec06c40bf8112) (w 0x3e405f89df0002 0x23c2dd80190112 0x3ac42940198062 0x6664880191026))) (q (q (w 0x403d80f101b1 0x22404780f9017e 0x64423807b8b76 0x1ec3fe40198062) (w 0xc7a00cc0310032 0x22c08040318dc6 0x1a5432284a9064e 0x52417789bb116a)) (q (w 0x22e074807280f7 0x65c14f40d98002 0x3ec03540eb80da 0x3c604785bb01f2) (w 0x1fe000807f0115 0x22e07887290395 0x6206cc0d501b1 0x1dc07e408b8116)))) (q (q (q (w 0x18c14f40f98112 0x1d7c111803310be 0x2714125818901f2 0x1a3442d88170d6e) (w 0x215c2e187190c9a 0x35403f40338016 0x3c401987e880ff 0x2b2019c0190116)) (q (w 0x211a045c0b30446 0x22a06ac0330206 0x2c42688491026 0x3543f380e10eba) (w 0x1f2019c0330032 0x364076809101d6 0x1dc01680e701f2 0x45c074877a8117))) (q (q (w 0x1dc01684430162 0x4d406e8b2d020a 0x2cc4430800b01ce 0x3c43fa40b190c2) (w 0x6401988530162 0x1d2c12080988033 0x57461e808307e2 0x1ccc32a86db024e)) (q (w 0x37418085ed0e6a 0x6610d80188067 0x2f2c63283cf14e5 0x22d445b84a90456) (w 0xcec03d81dd03fe 0x240c34482ef0292 0x1f8423b887f1016 0x645c280e5050a)))))) (q (q (q (q (q (w 0xba443e81a680f7 0x16fc5038ca70e1e 0x20e23b84f7095e 0x22fc36d849b134d) (w 0x1c3c38687171156 0x1fac0a480830b86 0x173423b87e10fbe 0x11841fe40838016)) (q (w 0x2bc54b84a90076 0x22fc36d8465018a 0x170c38687171142 0x173400c84770292) (w 0x27c11787068077 0x1d5c29380770172 0x11dc27b8469194e 0x2c0448801011e))) (q (q (w 0x27c117832c8133 0x11a43ab80770172 0x6404480991006 0xec404800b011e) (w 0x185400c807b0106 0xe3c068403b8bca 0x6dc511806d0b16 0x23c044809f0e0e)) (q (w 0x1154005822f032a 0x6421680770172 0x1fd4234876b011e 0x1ec30a803b110e) (w 0x30cc00c403b8bca 0x20e2d787e480f7 0x36c068850f1779 0x6dc17180510faa)))) (q (q (q (w 0x30c0ca8a23052e 0x16411782b50fca 0x1dc2f280bf0172 0x1f9204cc00b08ee) (w 0x21c0418099011e 0x6422888c508a2 0xee03d803b0fa6 0x221c3b5808b08a9)) (q (w 0x642168b8508d2 0x2cc02e40838076 0x22c59882d50116 0x10b4041845505aa) (w 0xec33d80190076 0x15d401880ce8077 0x281c50087bb0e1e 0x11a428880ad09f6))) (q (q (w 0x39440088051016 0xec00c84770e62 0x2c62c40318016 0x2444091887c80bb) (w 0x2984230855b08ca 0x228445f82050a02 0x2fac5038ca71156 0x2b427d870f0e1a)) (q (w 0x14442e6847714be 0x2c0443b40838016 0x16415a82450faa 0x1dac05c8077032a) (w 0x20c3fa8469011e 0x11dc018805d0a22 0xc6044803b0032 0xe52013c00b004d))))) (q (q (q (q (w 0x4bc3d6883d0576 0x11dc407824509ea 0x1194230883b0a22 0x3401384510ff6) (w 0xc6018803b0032 0x12e2e1804b0e19 0x33402781350065 0x12c234876b01ce)) (q (w 0xec2e6808908ee 0x10b422a80310032 0x11a43b040338032 0x12e00587eb01c2) (w 0x20c3fa80e11661 0xec00c80330096 0x77433c40338062 0x243c3d683f9085e))) (q (q (w 0x1d8c12284f50612 0x1f842e684770eca 0x2e3a025c511050a 0x59c228883b005e) (w 0x1444234804b005a 0xc6c072800d004e 0x8540708232804f 0x64019802708d2)) (q (w 0x1ffa013c0310076 0xbe00c802711a6 0xbc430802703e5 0x2cc3f44031804e) (w 0xc4013886100f6 0x322018c0310cf6 0x28c404685770e22 0x319414482cf076e)))) (q (q (q (w 0x216c40b822301ca 0x1b8c38c868d17d6 0x1c3c4558a611142 0x144438688bf0a62) (w 0x642df87150e06 0x9c42b803109f6 0xba00cc00b0b9a 0x1d7c03b8019018e)) (q (w 0x205c27d85bf0446 0x215c018808910b6 0x300200cc00b004e 0x1bac45f8a27004a) (w 0x3442c84f50a52 0x16bc047803110ae 0x64430807b0fd2 0x2c72012c00b004e))) (q (q (w 0x1c7c3708a61012e 0x216403d87e9004a 0x144400c8861001a 0x2c01388570062) (w 0x2124012c4470033 0x9e00588390016 0x30cc013402f91a6 0x9c20287ea804f)) (q (w 0x2c00c802f1002 0x9c3eb87ea8063 0xc443680190c1a 0x15a013c00b10d6) (w 0x3c488803189ee 0x281c53483d9090a 0x1b8c17a87591942 0x1a7454d870d117e)))))))) (q (q (q (q (q (q (w 0x1c3c455849b0e32 0x3e01385cd0b82 0x62019c06f0179 0x1c335403b8882) (w 0x306454f800f14d2 0x22fc38c869d0266 0x1c3c455849b0e1a 0x1e01385cd0b82)) (q (w 0xec3fe803b0765 0x10618d8040801f 0x16f400c84a3001e 0x2134003400f8076) (w 0x1e01d87fd001e 0x23fc031821905e5 0xa6c069813316ea 0x16e40c5829705c6))) (q (q (w 0x13dc425804b811e 0x3c3f38027000e 0xec020803b0ffa 0x1e2de80190946) (w 0x112400380251085 0x6400385590032 0x234c61987de800f 0x59c0ac400f800e)) (q (w 0x15e46980068083 0x2eea02ecc33000d 0x1c3445f88a1104e 0x184401980070b86) (w 0x179400782430032 0x143400e400f8016 0x22fc450848b177e 0x7600385c30e1a)))) (q (q (q (w 0x2eea019c34717ed 0x21f400e40638a02 0x1b8c257803102fa 0x22fc03180330e1e) (w 0x9c2e1870d1142 0xea4105401d800e 0x122c5dd817f0a1a 0x15d443e4031800e)) (q (w 0x1c3c00e8bf70062 0x170c38688bf1142 0x200a00ec027000e 0x13dc202848b03d6) (w 0x1c3400c800f003a 0x15c01380070b86 0x210c2268018801f 0xd2007c00f003b))) (q (q (w 0x1743ed40278b32 0x64007860d08a6 0x1c4698886801f 0x9c07c4007801e) (w 0xa82013c00b01ce 0x1f4a003c00f000e 0x162003c007001e 0xf2c03c400f80ee)) (q (w 0x214c27d82e68063 0x2c01d8849000e 0x88415d80308067 0xc740968955008e) (w 0x14a427a84af01c6 0x1444019800d1096 0x213442480070b9a 0x1f9c00582ef0076))))) (q (q (q (q (w 0x22400740318076 0x13ec3dd82b50332 0x1444018808f0636 0x2c01d8849000e) (w 0xaec1638180801f 0xa5c1718721025a 0x12bc18e8a270312 0x3fc2d7852909ea)) (q (w 0x1734288800f10a6 0xec4268849000e 0xc4099808f050a 0x20400c400f8016) (w 0xa040134025804a 0x1d74013c14f00fe 0x149c29482231096 0x1eec0fc85c1056a))) (q (q (w 0x2134409801909f6 0x2124288800f0ffa 0x15640058007004a 0x18a4007c019004a) (w 0x13ec2e0870d117e 0x1faa012c007005e 0xbe005800f1866 0xb3c06483b70119)) (q (w 0x2fac00c84a30446 0x14c438788ab0dc6 0x14442e687150e06 0x1c3445f800709f6) (w 0xce031800e8063 0x39463282890061 0x1a3428887bb004a 0x170438688a10e32)))) (q (q (q (w 0xc6007800709f6 0x1f7c3aa80270fd9 0x88c29385290062 0x228445f803303f2) (w 0x1eec2e082b50e1a 0x64017851109f6 0x9e3f08025000e 0x228445f801300d1)) (q (w 0x17043b0870f0e1a 0x219c400809301c2 0x1c2a884a31036 0x9c012800f0032) (w 0x16e4065400f8016 0x3b403b87570ec6 0x1ac02480590336 0x7e4294808f0112))) (q (q (w 0x228445f80330446 0x1eec2e082b50e1a 0x3c28884fb168e 0x1e0138025000e) (w 0x1fa007c44f0031 0x1c00e401381f6 0x219c1574007801e 0x1f8443687eb0016)) (q (w 0x1a54085400f8016 0xbb423c810d186a 0x2845d380088033 0x640868c350c8a) (w 0x260a480e508f2 0x1c09282a900e9 0x210a00ec0390033 0x170200ec01d0032)))))) (q (w 0x9ca012c4f7006e 0x9e01287ef09ee 0x94013805f0fd1 0x3222007c01d001e) (w 0x2423c818f0c66 0x1fd43f0844d10c2 0x3c421801d001e 0x1f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9798992004),(1,17047003262),(2,140203907670199),(3,127),(4,3579060199755480489990),(5,229),(6,2040039),(7,136351656501313),(8,17114521721),(9,135252883726470),(10,140202833617041),(11,9445881516150925041857),(12,100063679004737),(13,7010587003509603074183),(14,136351656362049),(15,12953534641),(16,15101067328),(17,1108012517093990535),(20,16375906451),(21,544983388030165020),(22,12953354397),(30,132504104501384),(31,3468379734762795900935),(32,881511237050550077751909195785),(33,140202833617053),(34,66526963490836),(36,134153036513444),(37,127005874921537),(38,109959283744855),(39,13490077833),(41,134152365310100),(42,6288240297305613822739289274245149),(45,1107989974220161199),(47,15100985398),(48,5679631822492488220136649775382583),(50,50176472591056021362024468),(54,13490004103),(56,963839597006733376),(57,12617810068),(58,819724409534857270),(59,1286293),(62,12483674284),(63,1540230),(66,1466515),(68,245),(71,1499315),(72,1532083),(74,134153036554404),(77,12953559214),(78,12617588869),(81,9002875904114023432340),(82,15235252388),(83,140200551833772),(84,1148555906574942356),(85,1220742),(86,206716307120229),(92,11946803357),(93,140203907358880),(95,1458309),(96,17114800321),(107,140200686051463),(115,12953559197),(116,1351813),(118,1417381),(119,9408924955615939764400),(121,1080982120351064196),(122,16174653576),(123,1008875593884500054),(124,12953469085),(132,134154512662597),(134,1860039978256965687),(137,12953460911),(146,69277353599062),(155,7047507517102942773384),(165,9076649365211933098148),(166,1026889992394014806),(177,15101247574),(185,702630819223224348),(197,15503646887),(203,11745419399),(205,12282290311),(213,3911146642273538187285),(214,16643981408),(218,11141415048),(219,11812520072),(223,153935990415368),(244,1697904891965546503),(283,66527567814743),(286,6936836650514047664979981656702980),(289,16174817457),(307,864757655418888256),(310,72543961901048205465387068),(315,66522601144340),(336,16107044928),(489,1585329197751590944),(494,81921736704022),(515,6752310062980900307046),(597,140200686117036),(601,15436906723),(614,17047691390),(740,16711745632),(755,1148522920622260288),(789,1842008532686258180),(806,3547417),(809,4464404830053214715926),(835,9224480056518695641235),(838,3547447),(877,3514721),(881,3416421),(1008,1491011),(1104,3383639),(1121,1540278906820018231),(1156,1157565304919687264),(1237,9372026978707803414633),(1265,544992735355183124),(1270,117657878831238),(1276,13134590744420476813348),(1340,3088741),(1347,1603338648727167012),(1432,136349911810145),(1456,342311506777645062),(1466,66522601144328),(1490,1040435979809603750),(1491,153933775552517),(1511,30830043577577798159613956),(1523,1261043631737978900),(1551,8855464099249048592480),(1565,37934560591878),(1570,9371981942711529709673),(1573,1035953272043544681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721405 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x9600080a90d0d 0x16d4047831300b5 0x960558024804f 0x2ac3b6819b00c9) (w 0xc02980b500ee 0x1c044808f188a 0x224012402f8016 0xf7405140258b6a)) (q (w 0x66c14d829701a6 0x16d401380b9004a 0xc6c04480bf005e 0x4cc04784d10966) (w 0x252017c00b001e 0x14405380ed026e 0x940cd829b052e 0x23c04480bf0172))) (q (q (w 0x222c012c0270b6a 0x1344259800f005e 0x3e00580070636 0xa2c2bc823d1185) (w 0x2e9c05b81e9179e 0x4fc5f381010ca6 0x1f84072802b004f 0x228438c864d0d1a)) (q (w 0x1fa2017c5c30e1a 0xbc3f7844d046e 0x62017c019001e 0x3c07280270056) (w 0x1c64326868d0fc2 0x642e1870d1142 0x6fa00cc02f0fca 0x240868645007e)))) (q (q (q (w 0x1fd400e800988f2 0x640d680190fc2 0x12cc01288788033 0x27200ec00b000e) (w 0x23c07481b50296 0x72013c18b0b72 0x6418d800f0096 0x1401380f2803b)) (q (w 0x21dc0c584071116 0x4da002c007011e 0xa4024800100a2 0x27b2013c08f0112) (w 0x16d403980a50046 0x222c05380ed000a 0x21dc0c58407174a 0x3c00e8019011e))) (q (q (w 0x29c076814b000e 0x21dc2da818b174a 0x64047801d1116 0x1334002c007001e) (w 0x2441a400f800e 0x11443f287e1088a 0x1422885c9000a 0xc6c012800e8013)) (q (w 0x24002800d0966 0x26ac02a40058016 0x224014804f007a 0x2034001802d0eda) (w 0x21140058007000a 0x170c38c864d0d1a 0x26003888b0fee 0x66c089830b0035))))) (q (q (q (q (w 0x25401480010136 0x20340018089017e 0x1c004808f000a 0xe00282668003) (w 0xcdc03680f50955 0x90c30480ef00fe 0x1c4001804d0013 0x1415080010022)) (q (w 0x244214003800e 0x1415080031016 0x99c3fe40038002 0x360008011000a) (w 0x1141e981ab13f1 0x4940168167026a 0x118438b86db0dc6 0x53427d85c70e1e))) (q (q (w 0x5ca007c00b000e 0xc03a800f08d2 0x8da007c007001a 0x27e200cc00b10ce) (w 0x1dc2cc81670212 0x13ec04480f9005a 0x11a43b282368037 0x2b438786e30036)) (q (w 0xc006800f0032 0x1f40cb81b68007 0x1fc076804f003e 0x39c01680850122) (w 0x210c002880b01f2 0x1ffa001c0031662 0x102006c0050042 0x1b8c31580610d4a)))) (q (q (q (w 0x1c6438780b70c9a 0x170c4f1806703d2 0x312c41d875b0e82 0x53c0a880df16ea) (w 0x20e43f280170252 0x2448480bb106e 0xc3f082a1001a 0x14000801100e2)) (q (w 0xc0d6800b000e 0x36001800c8013 0x307c2df8a790035 0x42a8804310ae) (w 0x43c136400f8016 0x9dc0f480b71876 0x170c072855116ea 0x4ac003800b01ee))) (q (q (w 0x3400787e90ebe 0x58a00bc0030012 0x113441c40118022 0x11343ad40198016) (w 0x2a1c0f48b608037 0x59c5ba827713f2 0x11343a08061027a 0x1c3c32686e30036)) (q (w 0x13ec07285c30e32 0x1400a80110032 0x3c00b805f000e 0x40048003001a) (w 0x2400181ac8013 0x179c07680268007 0x140c58ba50536 0x2604780bf0b6a)))))) (q (q (w 0x12cc01280d70025 0x400185b50012 0xe22880018016 0x2112002c0050ff6) (w 0x12001c0070006 0x180010182 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721405 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4071,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1140 21),Z2045,Z3295⟩,⟨⟨(R Z296 u69 69),Z4157,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1339,Z2394,Z3566⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u15 Z1572 15),(R u37 (R u21 Z2716 21) 37),Z3828⟩,⟨Z929,Z1811,(R u121 Z2932 121),Z3991⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4090,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1197,(R u121 Z2106 121),Z3321⟩,⟨(R u1 Z411 1),(R u21 Z1449 21),(R Z2434 u79 79),Z3632⟩,⟨(R u15 Z743 15),Z1614,Z2798,Z3874⟩,⟨Z980,(R u101 Z1892 101),(R u121 Z2976 121),Z4010⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4110 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1225,(R u108 (R u106 Z2250 106) 108),Z3417⟩,⟨(R Z484 u42 42),Z1511,(R Z2566 u58 58),Z3703⟩,⟨(R u12 Z790 12),Z1659,Z2839,(R Z3906 u36 36)⟩,⟨(R u21 Z1052 21),(R u101 Z1937 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1277 121),(R u62 (R u46 Z2332 46) 62),Z3501⟩,⟨(R u12 Z520 12),(R Z1550 u126 126),Z2632,Z3775⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 Z1755 106),Z2889,Z3953⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),(R u62 (R u46 Z3178 46) 62),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4075,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1157 85),Z2055,Z3299⟩,⟨⟨Z360,Z4164,Z360,Z360⟩,(R (R Z1364 u28 28) u59 59),(R u15 Z2400 15),Z3575⟩,⟨(R (R Z670 u69 69) u79 79),Z1583,(R u101 (R u85 Z2742 85) 101),Z3835⟩,⟨Z936,(R u108 Z1846 108),(R u121 Z2936 121),Z3997⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4095,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1204 u20 20),(R u108 (R u106 Z2158 106) 108),Z3326⟩,⟨(R u65 Z441 65),(R u85 Z1475 85),(R (R Z2460 u44 44) u64 64),Z3645⟩,⟨Z777,(R (R Z1632 u28 28) u64 64),Z2811,Z3880⟩,⟨Z988,(R u101 Z1898 101),(R u121 Z3026 121),Z4016⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1231,(R u108 Z2255 108),Z3434⟩,⟨Z502,(R u62 Z1516 62),(R Z2590 u116 116),Z3721⟩,⟨(R u12 Z796 12),(R u37 (R u1 Z1678 1) 37),Z2850,Z3914⟩,⟨(R u85 Z1061 85),Z1958,(R (R Z3100 u92 92) u116 116),Z4035⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4143,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1305,(R u62 (R u46 Z2345 46) 62),Z3519⟩,⟨Z528,Z1557,(R Z2641 u116 116),Z3783⟩,⟨Z901,Z1765,(R Z2908 u116 116),Z3957⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),(R (R Z3232 u59 59) u64 64),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4080 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1167 85),Z2061,Z3310⟩,⟨Z400,Z1384,Z2414,Z3608⟩,⟨Z698,Z1592,(R u62 Z2764 62),Z3860⟩,⟨(R Z957 u20 20),(R u108 Z1862 108),(R u121 Z2940 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4101,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1216,(R (R Z2191 u44 44) u59 59),Z3333⟩,⟨(R u65 Z449 65),(R u85 Z1490 85),(R u121 Z2516 121),Z3663⟩,⟨(R u15 (R u12 Z782 12) 15),Z1641,Z2815,Z3884⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1906 37),(R u121 Z3036 121),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4129,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1245 57),(R u108 (R u106 Z2263 106) 108),Z3449⟩,⟨(R Z506 u76 76),Z1521,Z2594,Z3756⟩,⟨Z823,(R u101 (R u65 Z1704 65) 101),Z2859,Z3942⟩,⟨(R u85 Z1068 85),(R u37 Z1962 37),(R u62 (R u57 Z3112 57) 62),Z4040⟩⟩,⟨⟨⟨Z183,Z4148,Z183,Z183⟩,(R Z1313 u58 58),Z2383,Z3525⟩,⟨Z554,(R u15 Z1561 15),(R Z2645 u116 116),Z3789⟩,⟨Z920,(R Z1787 u36 36),(R u57 Z2924 57),(R Z3982 u20 20)⟩,⟨(R u85 Z1109 85),Z2011,Z3246,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,(R Z2086 u42 42),(R Z3316 u126 126)⟩,⟨Z404,(R Z1390 u92 92),Z2429,Z3616⟩,⟨(R Z723 u110 110),(R Z1605 u79 79),(R u62 Z2771 62),Z3864⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4106 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1221,(R u108 Z2201 108),Z3351⟩,⟨(R u12 Z462 12),Z1503,Z2553,Z3670⟩,⟨(R u15 Z786 15),(R Z1655 u92 92),Z2829,Z3898⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1911 37),(R u121 Z3040 121),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1265 121),(R u46 (R u37 Z2281 37) 46),Z3489⟩,⟨(R u12 Z516 12),Z1537,(R Z2615 u59 59),Z3761⟩,⟨(R u21 (R u1 Z842 1) 21),Z1750,(R Z2881 u64 64),Z3948⟩,⟨Z1076,(R u37 Z1972 37),(R u121 Z3144 121),Z4045⟩⟩,⟨⟨⟨Z284,Z4153,Z284,Z284⟩,(R Z1335 u92 92),(R u15 Z2389 15),Z3551⟩,⟨(R u12 Z570 12),Z1566,Z2652,Z3823⟩,⟨Z924,Z1799,(R u57 Z2928 57),Z3986⟩,⟨Z1129,Z2031,Z3260,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4072,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1142 21),Z2049,Z3296⟩,⟨⟨Z300,Z4160,Z300,Z300⟩,(R Z1340 u92 92),(R u15 Z2395 15),Z3569⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u15 Z1573 15),(R u37 (R u21 Z2719 21) 37),Z3829⟩,⟨Z930,Z1813,(R u121 Z2933 121),Z3992⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4092,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1198,(R u121 Z2109 121),Z3322⟩,⟨(R u1 Z415 1),(R u21 Z1452 21),Z2435,Z3635⟩,⟨(R u15 Z746 15),(R (R Z1628 u28 28) u64 64),(R Z2803 u126 126),Z3875⟩,⟨Z982,(R u101 Z1894 101),(R u121 (R u106 Z2980 106) 121),Z4011⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4111 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1226,(R u108 (R u106 Z2251 106) 108),Z3418⟩,⟨Z491,(R u62 Z1513 62),(R Z2567 u58 58),Z3716⟩,⟨Z793,(R u37 (R u1 Z1666 1) 37),Z2840,Z3908⟩,⟨(R u21 Z1057 21),(R u101 Z1938 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4031 u20 20)⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,Z1282,(R u62 (R u46 Z2339 46) 62),Z3505⟩,⟨(R u12 Z521 12),Z1553,Z2636,Z3776⟩,⟨(R u85 (R u65 Z873 65) 85),Z1757,Z2894,Z3954⟩,⟨(R u21 Z1083 21),(R u101 Z1987 101),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4076,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1158 85),Z2056,Z3300⟩,⟨⟨Z372,Z4166,Z372,Z372⟩,(R (R Z1365 u28 28) u59 59),(R u15 Z2401 15),Z3578⟩,⟨(R u46 Z684 46),Z1584,(R u101 (R u85 Z2745 85) 101),Z3854⟩,⟨Z953,Z1848,(R u121 Z2937 121),Z3998⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1205 u20 20),(R (R u106 Z2168 106) u110 110),Z3327⟩,⟨(R u65 Z443 65),(R u85 Z1482 85),(R u108 Z2479 108),Z3649⟩,⟨(R u15 (R u12 Z778 12) 15),Z1634,Z2812,Z3881⟩,⟨Z1016,(R u101 Z1901 101),(R u121 Z3027 121),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,(R u108 Z2257 108),Z3437⟩,⟨(R u106 Z503 106),(R u62 Z1518 62),(R Z2591 u116 116),Z3722⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z2851,Z3915⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),Z3105,Z4036⟩⟩,⟨⟨⟨Z173,Z4144,Z173,Z173⟩,(R (R Z1310 u28 28) u58 58),(R u62 (R u46 Z2349 46) 62),Z3521⟩,⟨(R u15 Z530 15),Z1558,(R Z2642 u116 116),Z3784⟩,⟨Z903,Z1782,(R Z2910 u116 116),Z3958⟩,⟨(R u85 Z1106 85),(R u101 Z1998 101),(R (R Z3233 u59 59) u64 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),Z2064,(R Z3311 u126 126)⟩,⟨Z401,Z1387,Z2416,Z3613⟩,⟨Z709,Z1597,(R u62 Z2767 62),Z3861⟩,⟨(R Z959 u20 20),(R Z1867 u116 116),(R u121 Z2941 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4102,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1217,(R (R Z2193 u44 44) u59 59),Z3337⟩,⟨Z455,Z1496,Z2537,Z3665⟩,⟨(R u15 (R u12 Z783 12) 15),Z1642,Z2823,Z3885⟩,⟨(R Z1038 u116 116),(R u46 (R u37 Z1907 37) 46),(R u121 Z3037 121),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1248 57),(R u108 Z2266 108),Z3465⟩,⟨Z512,Z1527,Z2604,Z3758⟩,⟨(R (R Z825 u76 76) u79 79),Z1712,Z2871,(R Z3943 u20 20)⟩,⟨(R u85 Z1069 85),(R u37 Z1969 37),(R u57 Z3117 57),Z4041⟩⟩,⟨⟨⟨Z186,Z4149,Z186,Z186⟩,(R (R Z1314 u28 28) u58 58),Z2385,Z3545⟩,⟨Z558,Z1562,Z2646,Z3810⟩,⟨Z921,(R Z1788 u36 36),(R u57 Z2925 57),Z3983⟩,⟨(R u85 Z1111 85),Z2019,Z3252,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4087,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1190,(R u121 (R u106 Z2093 106) 121),Z3317⟩,⟨Z405,(R Z1391 u92 92),(R Z2430 u79 79),Z3618⟩,⟨(R u15 Z730 15),Z1606,Z2776,Z3866⟩,⟨Z970,(R u101 Z1889 101),(R u121 Z2945 121),Z4007⟩⟩,⟨⟨⟨Z87,(R Z4107 u36 36),Z87,Z87⟩,Z1222,(R u108 Z2203 108),Z3353⟩,⟨(R u12 Z470 12),(R u62 Z1504 62),(R Z2562 u58 58),Z3680⟩,⟨(R u15 Z787 15),Z1656,Z2830,Z3899⟩,⟨(R u21 Z1044 21),(R u46 (R u37 Z1913 37) 46),(R u121 Z3041 121),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1268 121),(R u46 (R u37 Z2284 37) 46),Z3491⟩,⟨(R u15 (R u12 Z517 12) 15),Z1538,(R Z2616 u59 59),Z3762⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 Z1752 106),(R Z2884 u64 64),(R Z3949 u36 36)⟩,⟨(R u21 Z1077 21),(R u37 Z1974 37),(R Z3155 u126 126),Z4047⟩⟩,⟨⟨⟨Z287,Z4154,Z287,Z287⟩,(R Z1336 u92 92),Z2390,Z3557⟩,⟨(R (R u12 Z587 12) u44 44),(R u15 Z1569 15),Z2658,Z3824⟩,⟨Z925,Z1801,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3987⟩,⟨(R u21 Z1130 21),(R Z2033 u36 36),Z3261,(R Z4067 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4073,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1144 21),Z2051,Z3297⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4161,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1341,(R u15 Z2398 15),Z3570⟩,⟨Z618,Z1575,(R u37 (R u21 Z2720 21) 37),Z3830⟩,⟨Z932,Z1814,(R u121 Z2934 121),(R Z3993 u36 36)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4093,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1202,(R u108 (R u106 Z2147 106) 108),Z3323⟩,⟨(R u65 Z434 65),(R u21 Z1458 21),(R u46 Z2439 46),Z3641⟩,⟨(R u15 Z747 15),(R (R Z1629 u28 28) u64 64),(R Z2804 u126 126),Z3876⟩,⟨Z983,(R u101 Z1895 101),(R u121 Z2981 121),Z4012⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4113 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1227,(R u108 (R u106 Z2252 106) 108),Z3432⟩,⟨(R u106 Z492 106),Z1514,(R Z2588 u116 116),Z3718⟩,⟨(R u12 Z794 12),(R u37 (R u1 Z1672 1) 37),Z2841,Z3909⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4141,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1288,(R u62 (R u46 Z2343 46) 62),Z3506⟩,⟨(R u12 Z522 12),Z1554,Z2639,Z3780⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z1758 106),Z2901,Z3955⟩,⟨(R u21 Z1085 21),(R u101 Z1988 101),Z3211,(R Z4053 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1159 85),Z2058,Z3307⟩,⟨Z376,(R (R Z1366 u28 28) u59 59),(R u15 Z2402 15),Z3579⟩,⟨(R u46 Z687 46),Z1586,(R u101 (R u85 Z2746 85) 101),Z3858⟩,⟨Z954,(R u108 Z1853 108),(R u121 Z2938 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4097,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1213,Z2170,Z3328⟩,⟨(R u65 Z446 65),(R u85 Z1487 85),(R Z2485 u110 110),Z3651⟩,⟨(R u15 Z780 15),Z1636,Z2813,Z3882⟩,⟨Z1027,(R u101 (R Z1904 u69 69) 101),(R u121 Z3028 121),(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1239 57),(R u108 (R u106 Z2260 106) 108),Z3439⟩,⟨(R u106 Z504 106),(R u62 Z1519 62),Z2592,Z3724⟩,⟨Z817,(R u101 (R u65 Z1698 65) 101),Z2855,Z3917⟩,⟨(R u85 Z1064 85),(R u37 Z1960 37),(R u62 (R u57 Z3106 57) 62),Z4037⟩⟩,⟨⟨⟨Z177,Z4145,Z177,Z177⟩,(R (R Z1311 u28 28) u58 58),(R u46 (R Z2351 u42 42) 46),Z3522⟩,⟨(R u15 Z531 15),(R u15 Z1559 15),(R Z2643 u116 116),Z3786⟩,⟨(R Z904 u20 20),Z1783,(R Z2911 u116 116),Z3960⟩,⟨(R u85 Z1107 85),(R u101 Z2000 101),(R (R Z3234 u59 59) u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R Z3313 u126 126)⟩,⟨Z402,(R Z1388 u92 92),Z2420,Z3614⟩,⟨(R Z721 u110 110),(R Z1600 u79 79),(R u62 Z2768 62),Z3862⟩,⟨Z967,(R u37 Z1873 37),(R u121 Z2942 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4104 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1219,(R (R Z2194 u44 44) u59 59),Z3339⟩,⟨Z459,Z1500,Z2541,Z3666⟩,⟨(R u15 (R u12 Z784 12) 15),(R Z1653 u92 92),Z2824,Z3886⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1908 37),(R u121 Z3038 121),(R (R Z4022 u20 20) u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1251 57),(R u108 (R Z2274 u76 76) 108),Z3467⟩,⟨(R u15 (R u12 Z513 12) 15),Z1529,Z2610,Z3759⟩,⟨Z830,(R (R Z1734 u36 36) u42 42),Z2878,Z3945⟩,⟨(R u85 Z1073 85),(R u37 Z1970 37),(R u57 Z3118 57),Z4043⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4150,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1331,Z2387,Z3546⟩,⟨(R (R Z560 u76 76) u79 79),(R u15 Z1563 15),Z2648,Z3816⟩,⟨Z922,Z1797,(R u57 Z2926 57),Z3984⟩,⟨(R u85 Z1112 85),Z2020,Z3258,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4088,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1191,(R u121 (R u106 Z2096 106) 121),Z3318⟩,⟨Z406,(R Z1392 u92 92),(R Z2431 u79 79),Z3619⟩,⟨(R u15 Z731 15),Z1608,Z2791,Z3868⟩,⟨Z971,(R u101 Z1890 101),(R u121 Z2974 121),Z4008⟩⟩,⟨⟨⟨Z88,(R Z4108 u36 36),Z88,Z88⟩,Z1223,(R u108 Z2205 108),Z3375⟩,⟨(R u12 Z471 12),(R u62 Z1507 62),(R Z2563 u58 58),Z3689⟩,⟨(R u12 Z788 12),(R Z1657 u92 92),Z2837,(R Z3900 u20 20)⟩,⟨(R u21 Z1046 21),(R u101 Z1932 101),Z3052,(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4136,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1271 121),(R u101 Z2317 101),Z3495⟩,⟨(R u15 (R u12 Z518 12) 15),Z1540,(R Z2618 u59 59),Z3763⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z1753 106),(R Z2885 u64 64),Z3951⟩,⟨(R u21 Z1078 21),Z1983,(R u62 (R u46 Z3166 46) 62),Z4049⟩⟩,⟨⟨⟨Z288,Z4155,Z288,Z288⟩,(R Z1337 u92 92),(R u15 Z2391 15),Z3563⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R u15 Z1570 15),Z2700,Z3825⟩,⟨Z927,Z1808,(R u121 Z2930 121),Z3988⟩,⟨(R u21 Z1131 21),(R Z2034 u36 36),Z3262,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4074,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1156 85),Z2054,Z3298⟩,⟨⟨Z353,Z4162,Z353,Z353⟩,(R (R Z1363 u28 28) u59 59),Z2399,Z3572⟩,⟨(R Z643 u5 5),Z1580,(R u101 (R u85 Z2736 85) 101),Z3833⟩,⟨Z934,Z1817,(R u121 Z2935 121),(R Z3994 u36 36)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4094,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1203 u20 20),(R u106 Z2152 106),Z3325⟩,⟨(R u65 Z437 65),(R u21 Z1462 21),(R u46 Z2450 46),Z3644⟩,⟨(R u15 Z749 15),(R (R Z1631 u28 28) u64 64),Z2806,Z3877⟩,⟨Z985,(R u101 Z1896 101),(R u121 (R u106 Z2982 106) 121),Z4015⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4124,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1230,(R u108 Z2254 108),Z3433⟩,⟨(R u106 Z495 106),(R u62 Z1515 62),(R Z2589 u116 116),Z3719⟩,⟨(R u12 Z795 12),(R u37 (R u1 Z1677 1) 37),Z2849,Z3913⟩,⟨(R u85 Z1060 85),(R Z1957 u110 110),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4034⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4142,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1296,(R u46 Z2344 46),Z3517⟩,⟨(R u15 Z525 15),(R u15 Z1556 15),Z2640,Z3782⟩,⟨Z883,Z1761,(R Z2907 u116 116),Z3956⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),Z3231,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4079 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1166 85),Z2059,Z3308⟩,⟨Z378,Z1381,Z2411,Z3598⟩,⟨(R u46 Z690 46),Z1588,Z2753,Z3859⟩,⟨Z956,(R u108 Z1859 108),(R u121 Z2939 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4098,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1215,Z2188,Z3331⟩,⟨(R u65 Z447 65),(R u85 Z1488 85),(R u57 Z2490 57),Z3661⟩,⟨(R u15 Z781 15),Z1640,Z2814,Z3883⟩,⟨(R Z1036 u92 92),Z1905,(R u121 Z3029 121),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4128,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1242 57),(R u108 (R u106 Z2261 106) 108),Z3446⟩,⟨(R u106 Z505 106),(R u62 Z1520 62),(R Z2593 u116 116),Z3742⟩,⟨Z819,(R u101 (R u65 Z1703 65) 101),Z2856,Z3941⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),(R u62 (R u57 Z3111 57) 62),(R Z4038 u36 36)⟩⟩,⟨⟨⟨Z179,Z4147,Z179,Z179⟩,(R (R Z1312 u28 28) u58 58),Z2382,Z3524⟩,⟨Z532,Z1560,(R Z2644 u116 116),Z3787⟩,⟨(R Z906 u20 20),Z1785,(R u57 Z2923 57),(R Z3981 u20 20)⟩,⟨(R u85 Z1108 85),Z2009,(R (R Z3236 u59 59) u64 64),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4085,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1180,(R u57 Z2080 57),(R Z3314 u126 126)⟩,⟨Z403,(R Z1389 u92 92),Z2425,Z3615⟩,⟨(R Z722 u110 110),(R Z1603 u79 79),(R u62 Z2770 62),Z3863⟩,⟨Z968,(R u37 Z1876 37),(R u121 Z2943 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4105 u36 36),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1220,(R (R Z2195 u44 44) u59 59),Z3341⟩,⟨(R u12 Z460 12),Z1501,Z2548,Z3668⟩,⟨(R u15 Z785 15),(R Z1654 u92 92),Z2826,Z3896⟩,⟨(R (R Z1040 u92 92) u116 116),(R u46 (R u37 Z1910 37) 46),(R u121 Z3039 121),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4133,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1256,(R u46 (R u37 Z2278 37) 46),Z3488⟩,⟨(R u12 Z515 12),Z1532,Z2613,Z3760⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1749 106),(R Z2880 u64 64),Z3946⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),(R u121 Z3143 121),Z4044⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4151,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1334,Z2388,Z3550⟩,⟨(R u12 Z566 12),(R u15 Z1565 15),Z2649,Z3820⟩,⟨Z923,Z1798,(R u57 Z2927 57),Z3985⟩,⟨Z1128,Z2025,Z3259,Z4064⟩⟩⟩,⟨⟨⟨⟨Z35,Z4089,Z35,Z35⟩,Z1192,(R u121 (R u106 Z2100 106) 121),Z3319⟩,⟨(R u1 Z408 1),Z1393,(R Z2433 u79 79),Z3620⟩,⟨(R u15 Z734 15),Z1609,Z2792,Z3873⟩,⟨Z972,(R u101 Z1891 101),(R u121 (R u106 Z2975 106) 121),Z4009⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4109 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1224,Z2222,Z3399⟩,⟨(R u12 Z473 12),(R u62 Z1510 62),(R Z2565 u58 58),Z3701⟩,⟨(R u12 Z789 12),(R Z1658 u92 92),Z2838,Z3905⟩,⟨(R u21 Z1048 21),(R u101 Z1934 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4137,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1274 121),(R Z2325 u110 110),Z3500⟩,⟨(R u15 (R u12 Z519 12) 15),Z1543,(R Z2620 u59 59),Z3764⟩,⟨(R u85 (R u65 Z862 65) 85),Z1754,Z2887,Z3952⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),(R u62 (R u46 Z3168 46) 62),Z4050⟩⟩,⟨⟨⟨Z293,Z4156,Z293,Z293⟩,(R Z1338 u92 92),(R u15 Z2392 15),Z3564⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1571,(R u37 (R u21 Z2710 21) 37),Z3826⟩,⟨Z928,Z1810,(R u121 Z2931 121),Z3990⟩,⟨(R u21 Z1133 21),Z2043,Z3263,Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2601279 : Store4 := (node (node (node (node (node (lf 57349) (lf 6107619411) (lf 3457353) (lf 57349)) (node (lf 810733704834072708) (lf 15101321423) (lf 3441023) (lf 810733704834072708)) (node (lf 8781505959783715618958) (lf 69826572574767) (lf 2031851) (lf 8781505959783715618958)) (node (lf 1630403) (lf 141304224751841) (lf 1630403) (lf 1630403))) (node (node (lf 4630814725) (lf 136904298930389) (lf 3408215) (lf 4630814725)) (node (lf 10478020865789331144716) (lf 1876069) (lf 12080971828) (lf 10478020865789331144716)) (node (lf 33538661834789) (lf 9445818464107209818288) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834057990151) (lf 3449251) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 92918464454791) (lf 51132995575837) (lf 3424613) (lf 92918464454791)) (node (lf 1351717) (lf 7047274597) (lf 14362787926) (lf 1351717)) (node (lf 1548349) (lf 1761463) (lf 1548349) (lf 1548349)) (node (lf 7315497029) (lf 3490077) (lf 7315497029) (lf 7315497029))) (node (node (lf 7674638256168252833928) (lf 139103322218653) (lf 3359091) (lf 7674638256168252833928)) (node (lf 1417261) (lf 68727060930637) (lf 16107044931) (lf 1417261)) (node (lf 12819325111) (lf 1153060608667254972) (lf 12819325111) (lf 12819325111)) (node (lf 7583965263) (lf 3391797) (lf 7583965263) (lf 7583965263)))) (node (node (node (lf 1597573) (lf 1531274456545771540) (lf 3260747) (lf 1597573)) (node (lf 12282159251) (lf 9371954918371161194702) (lf 16644177936) (lf 12282159251)) (node (lf 62126769446957) (lf 132507192058031) (lf 16913465468) (lf 62126769446957)) (node (lf 5704818693) (lf 141303956250849) (lf 5704818693) (lf 5704818693))) (node (node (lf 4764803079) (lf 14967070875) (lf 3539287) (lf 4764803079)) (node (lf 8117288054694580748428) (lf 130307497435301) (lf 15033761888) (lf 8117288054694580748428)) (node (lf 1387137825643986964) (lf 1007699) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 4765294601) (lf 3211535) (lf 4765294601) (lf 4765294601))) (node (node (lf 86321394720901) (lf 105180088500219139439820828) (lf 3424615) (lf 86321394720901)) (node (lf 125905692598437) (lf 136904835915945) (lf 1491051) (lf 125905692598437)) (node (lf 35738221977645) (lf 8389615707) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906513101) (lf 3309861) (lf 15906513101) (lf 15906513101))) (node (node (lf 1220629) (lf 139103053652125) (lf 3187075) (lf 1220629)) (node (lf 7315234853) (lf 110016382146554406048989228) (lf 16644735060) (lf 7315234853)) (node (lf 1581121) (lf 1720444884831944766) (lf 1581121) (lf 1581121)) (node (lf 7584096337) (lf 3350935) (lf 7584096337) (lf 7584096337)))) (node (node (node (lf 1335443) (lf 120960776315028) (lf 3457359) (lf 1335443)) (node (lf 18790662152) (lf 193520556802128) (lf 16644276252) (lf 18790662152)) (node (lf 132503030849705) (lf 1974385) (lf 132503030849705) (lf 132503030849705)) (node (lf 97926681115943859833552900) (lf 3187075) (lf 97926681115943859833552900) (lf 97926681115943859833552900))) (node (node (lf 13355835527) (lf 68725987057755) (lf 3318163) (lf 13355835527)) (node (lf 999903581619568790) (lf 127558718357668) (lf 16912810108) (lf 999903581619568790)) (node (lf 16711688375) (lf 679987) (lf 16711688375) (lf 16711688375)) (node (lf 1477237857751449608) (lf 3424537) (lf 1477237857751449608) (lf 1477237857751449608))) (node (node (lf 9731956871) (lf 123709890977949) (lf 3244397) (lf 9731956871)) (node (lf 100617059377319) (lf 893035) (lf 16912924796) (lf 100617059377319)) (node (lf 68723570810925) (lf 1711436586065690716) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449731143) (lf 3309863) (lf 7449731143) (lf 7449731143))) (node (node (lf 3557007381) (lf 53332690001999) (lf 3416479) (lf 3557007381)) (node (lf 1433647) (lf 139104396091565) (lf 15301697636) (lf 1433647)) (node (lf 1441187619047702576) (lf 141304359002353) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123709085573265) (lf 3473729) (lf 123709085573265) (lf 123709085573265)))) (node (node (node (lf 2483101701) (lf 1540282755446358086) (lf 3473749) (lf 2483101701)) (node (lf 10537361555) (lf 9445746397716005126304) (lf 1490979) (lf 10537361555)) (node (lf 132503030800529) (lf 13577312605488242360368) (lf 132503030800529) (lf 132503030800529)) (node (lf 5839118407) (lf 3293443) (lf 5839118407) (lf 5839118407))) (node (node (lf 73735) (lf 68725987057749) (lf 3514795) (lf 73735)) (node (lf 15100813457) (lf 13208364209916567142438) (lf 12886392896) (lf 15100813457)) (node (lf 136352328237236) (lf 2040023) (lf 136352328237236) (lf 136352328237236)) (node (lf 1053962173398220994) (lf 3244315) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 13892968591) (lf 139103322218709) (lf 3408241) (lf 13892968591)) (node (lf 8560081976655523119240) (lf 1941613) (lf 16644571200) (lf 8560081976655523119240)) (node (lf 9298023808194401697964) (lf 140754468831452) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 14966989007) (lf 3326251) (lf 14966989007) (lf 14966989007))) (node (node (lf 29139004465157) (lf 69825364418639) (lf 3539325) (lf 29139004465157)) (node (lf 4228243471) (lf 9298240007368015970476) (lf 16644882534) (lf 4228243471)) (node (lf 581699) (lf 141304358969569) (lf 581699) (lf 581699)) (node (lf 132505178579089) (lf 3227973) (lf 132505178579089) (lf 132505178579089))))) (node (node (node (node (lf 9518817198302440767492) (lf 5839151123) (lf 3490121) (lf 9518817198302440767492)) (node (lf 1237015) (lf 17114603743) (lf 3473791) (lf 1237015)) (node (lf 35737416622097) (lf 69826438291535) (lf 17046683755) (lf 35737416622097)) (node (lf 1613893) (lf 141304224751809) (lf 1613893) (lf 1613893))) (node (node (lf 13221601413) (lf 136354006221012) (lf 3424599) (lf 13221601413)) (node (lf 10478164998020038606868) (lf 13134568226422340206660) (lf 1491112) (lf 10478164998020038606868)) (node (lf 29140480991253) (lf 9445818464106941382832) (lf 29140480991253) (lf 29140480991253)) (node (lf 56630687883271) (lf 3514795) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 92918464454789) (lf 68725718556701) (lf 3457381) (lf 92918464454789)) (node (lf 55528894341157) (lf 7584161895) (lf 15033876576) (lf 55528894341157)) (node (lf 35738222026805) (lf 2105593) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315628109) (lf 3522845) (lf 7315628109) (lf 7315628109))) (node (node (lf 1812127763) (lf 139103053717709) (lf 3391859) (lf 1812127763)) (node (lf 3288703013) (lf 68727060930605) (lf 2031683) (lf 3288703013)) (node (lf 12819292335) (lf 2089087) (lf 12819292335) (lf 12819292335)) (node (lf 62128917192783) (lf 3424565) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 1204359) (lf 1531270608053633044) (lf 3293515) (lf 1204359)) (node (lf 12282159239) (lf 1843297) (lf 12215091228) (lf 12282159239)) (node (lf 62126769446929) (lf 140203907735727) (lf 17047683198) (lf 62126769446929)) (node (lf 6778560517) (lf 9482770506747171700928) (lf 6778560517) (lf 6778560517))) (node (node (lf 1543626759) (lf 122060556427418) (lf 3178845) (lf 1543626759)) (node (lf 8117414157133615890572) (lf 129757943210180) (lf 1376363) (lf 8117414157133615890572)) (node (lf 1387141674136010772) (lf 1007667) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 5436399625) (lf 3457297) (lf 5436399625) (lf 5436399625))) (node (node (lf 95118293082253) (lf 105181121531399715726917660) (lf 3457383) (lf 95118293082253)) (node (lf 125905424130181) (lf 132506789388457) (lf 1925302) (lf 125905424130181)) (node (lf 35738221977629) (lf 8523833435) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906480325) (lf 3326245) (lf 15906480325) (lf 15906480325))) (node (node (lf 1946329107) (lf 1826911) (lf 3219847) (lf 1946329107)) (node (lf 15906218149) (lf 110016824868412175078228012) (lf 16644751446) (lf 15906218149)) (node (lf 35738356260913) (lf 1720444884026638398) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510223377) (lf 3375425) (lf 6510223377) (lf 6510223377)))) (node (node (node (lf 1597587) (lf 990910679573102740) (lf 3375445) (lf 1597587)) (node (lf 18790645768) (lf 9445746397716005191888) (lf 139648446742556) (lf 18790645768)) (node (lf 132503030849681) (lf 62129856946225) (lf 132503030849681) (lf 132503030849681)) (node (lf 125908377182341) (lf 3195139) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 13355901063) (lf 53332555816989) (lf 3375457) (lf 13355901063)) (node (lf 999903581619536014) (lf 13208364209916567371846) (lf 17047027838) (lf 999903581619536014)) (node (lf 16711606441) (lf 1666398938913718322) (lf 16711606441) (lf 16711606441)) (node (lf 647245) (lf 3473689) (lf 647245) (lf 647245))) (node (node (lf 11745239183) (lf 139103053766869) (lf 3309933) (lf 11745239183)) (node (lf 96218610196615) (lf 876643) (lf 17047142526) (lf 96218610196615)) (node (lf 68723570810909) (lf 1711436586065690684) (lf 68723570810909) (lf 68723570810909)) (node (lf 5302181903) (lf 3162411) (lf 5302181903) (lf 5302181903))) (node (node (lf 5704491029) (lf 69825498701911) (lf 3441021) (lf 5704491029)) (node (lf 4228259887) (lf 139104127590605) (lf 16644866148) (lf 4228259887)) (node (lf 175926223028272) (lf 141304359002337) (lf 175926223028272) (lf 175926223028272)) (node (lf 132505178595473) (lf 3506497) (lf 132505178595473) (lf 132505178595473)))) (node (node (node (lf 4630585349) (lf 1540282755446358038) (lf 3490133) (lf 4630585349)) (node (lf 12550643867) (lf 9445746397715736690848) (lf 1491107) (lf 12550643867)) (node (lf 3959857203) (lf 141303419363537) (lf 3959857203) (lf 3959857203)) (node (lf 6912925767) (lf 3326211) (lf 6912925767) (lf 6912925767))) (node (node (lf 1140924421) (lf 68725987057741) (lf 3539297) (lf 1140924421)) (node (lf 123705863938193) (lf 1071984270166769830) (lf 1491011) (lf 123705863938193)) (node (lf 4228341787) (lf 2039991) (lf 4228341787) (lf 4228341787)) (node (lf 1679437) (lf 3293467) (lf 1679437) (lf 1679437))) (node (node (lf 10035244958226898321416) (lf 123709890928797) (lf 3441009) (lf 10035244958226898321416)) (node (lf 385069) (lf 68727060930661) (lf 138551351017536) (lf 385069)) (node (lf 1564735) (lf 140754468831420) (lf 1564735) (lf 1564735)) (node (lf 16040714383) (lf 3522863) (lf 16040714383) (lf 16040714383))) (node (node (lf 46732801187861) (lf 140202833862875) (lf 3359103) (lf 46732801187861)) (node (lf 91277957943850287122137102) (lf 1957999) (lf 139653412798566) (lf 91277957943850287122137102)) (node (lf 680003) (lf 141304358969537) (lf 680003) (lf 680003)) (node (lf 132506252353681) (lf 3375433) (lf 132506252353681) (lf 132506252353681))))) (node (node (node (node (lf 1106053) (lf 1744981) (lf 3162443) (lf 1106053)) (node (lf 5838659603) (lf 17114587355) (lf 3539327) (lf 5838659603)) (node (lf 62126769446959) (lf 69826438291503) (lf 16644964464) (lf 62126769446959)) (node (lf 5704884293) (lf 141304224686305) (lf 5704884293) (lf 5704884293))) (node (node (lf 13221666949) (lf 136354476007638) (lf 3473751) (lf 13221666949)) (node (lf 10478164998020038557708) (lf 13134568226422340206628) (lf 12886278208) (lf 10478164998020038557708)) (node (lf 1387141674136125476) (lf 9445818463007429755056) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1035945575865442498) (lf 3547567) (lf 1035945575865442498) (lf 1035945575865442498))) (node (node (lf 1155085) (lf 68725718491165) (lf 3359079) (lf 1155085)) (node (lf 55528894275589) (lf 7584161893) (lf 15302312036) (lf 55528894275589)) (node (lf 68723839311931) (lf 2040025) (lf 68723839311931) (lf 68723839311931)) (node (lf 14027432133) (lf 3178789) (lf 14027432133) (lf 14027432133))) (node (node (lf 10403094675) (lf 121510330736797) (lf 3252619) (lf 10403094675)) (node (lf 7315267629) (lf 68726792429645) (lf 2031811) (lf 7315267629)) (node (lf 17114325175) (lf 1720444884832075870) (lf 17114325175) (lf 17114325175)) (node (lf 7583965261) (lf 3506485) (lf 7583965261) (lf 7583965261)))) (node (node (node (lf 1335431) (lf 12544200348022960848916) (lf 3342667) (lf 1335431)) (node (lf 18790662164) (lf 193520556818524) (lf 126454307012636) (lf 18790662164)) (node (lf 11216124826914795126800) (lf 132507191861423) (lf 139654889193596) (lf 11216124826914795126800)) (node (lf 55531042086981) (lf 9482770504547611443392) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 2617434119) (lf 1810525) (lf 3277149) (lf 2617434119)) (node (lf 855771900466610318) (lf 129757943210148) (lf 1925288) (lf 855771900466610318)) (node (lf 12282405033) (lf 811091) (lf 12282405033) (lf 12282405033)) (node (lf 1477237857751449668) (lf 3375385) (lf 1477237857751449668) (lf 1477237857751449668))) (node (node (lf 112710479126669) (lf 123709890978005) (lf 3506535) (lf 112710479126669)) (node (lf 1324083581831888902) (lf 136904835899561) (lf 16107618416) (lf 1324083581831888902)) (node (lf 68723839311925) (lf 8523833403) (lf 68723839311925) (lf 68723839311925)) (node (lf 5436465223) (lf 3211559) (lf 5436465223) (lf 5436465223))) (node (node (lf 3556941843) (lf 53332690034775) (lf 3375485) (lf 3556941843)) (node (lf 15906349229) (lf 139104396091621) (lf 126458870415456) (lf 15906349229)) (node (lf 1441187619047702576) (lf 1153061708313116862) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7583965201) (lf 3408193) (lf 7583965201) (lf 7583965201)))) (node (node (node (lf 873787397950718084) (lf 1761367) (lf 3391829) (lf 873787397950718084)) (node (lf 1269787) (lf 8302034753247350751392) (lf 1376291) (lf 1269787)) (node (lf 97318390276241) (lf 13577312605488510992464) (lf 97318390276241) (lf 97318390276241)) (node (lf 954875284410613892) (lf 3227907) (lf 954875284410613892) (lf 954875284410613892))) (node (node (lf 7305658333200028598407) (lf 68725718605909) (lf 3408225) (lf 7305658333200028598407)) (node (lf 10805813393) (lf 13208364209916567371814) (lf 12215287860) (lf 10805813393)) (node (lf 16711590057) (lf 2089209) (lf 16711590057) (lf 16711590057)) (node (lf 12175328519692063703106) (lf 3490073) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 13892722831) (lf 121510733455517) (lf 3285391) (lf 13892722831)) (node (lf 127005875314855) (lf 1941739) (lf 126456722931776) (lf 127005875314855)) (node (lf 139100906021021) (lf 1711436586065559612) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449731087) (lf 3244331) (lf 7449731087) (lf 7449731087))) (node (node (lf 3556941829) (lf 69825498701903) (lf 3473789) (lf 3556941829)) (node (lf 7449485359) (lf 139104127590573) (lf 15435915366) (lf 7449485359)) (node (lf 175926223011888) (lf 141304359002305) (lf 175926223011888) (lf 175926223011888)) (node (lf 132506252353741) (lf 3522881) (lf 132506252353741) (lf 132506252353741)))) (node (node (node (lf 2483134469) (lf 1540278906820018198) (lf 3539285) (lf 2483134469)) (node (lf 14698127515) (lf 9445746396616225063072) (lf 2031651) (lf 14698127515)) (node (lf 3557187603) (lf 9445818464107210014928) (lf 3557187603) (lf 3557187603)) (node (lf 5839052807) (lf 3350935) (lf 5839052807) (lf 5839052807))) (node (node (lf 73733) (lf 53332555702301) (lf 3375461) (lf 73733)) (node (lf 303139) (lf 1908841) (lf 1597622) (lf 303139)) (node (lf 12685107355) (lf 2089143) (lf 12685107355) (lf 12685107355)) (node (lf 6241787981) (lf 3391773) (lf 6241787981) (lf 6241787981))) (node (node (lf 10035389090457605734408) (lf 139103322218701) (lf 3457393) (lf 10035389090457605734408)) (node (lf 10994736881380318609442) (lf 62129722662989) (lf 139650862661696) (lf 10994736881380318609442)) (node (lf 69823350956091) (lf 140754468700348) (lf 69823350956091) (lf 69823350956091)) (node (lf 1712209) (lf 3211569) (lf 1712209) (lf 1712209))) (node (node (lf 117108525670547) (lf 15101321435) (lf 3383707) (lf 117108525670547)) (node (lf 16040452263) (lf 69826572574823) (lf 16107044971) (lf 16040452263)) (node (lf 811075) (lf 141304358904033) (lf 811075) (lf 811075)) (node (lf 1080978823360118928) (lf 3408201) (lf 1080978823360118928) (lf 1080978823360118928))))) (node (node (node (node (lf 1335429) (lf 1531274456545771588) (lf 3244363) (lf 1335429)) (node (lf 5838659591) (lf 17114587343) (lf 12214992912) (lf 5838659591)) (node (lf 35737416605713) (lf 132507192058063) (lf 139654083887216) (lf 35737416605713)) (node (lf 6778691653) (lf 141304224555201) (lf 6778691653) (lf 6778691653))) (node (node (lf 7231862348606289805445) (lf 6376104027) (lf 3490135) (lf 7231862348606289805445)) (node (lf 103914654638229) (lf 13134550210374361710628) (lf 1597608) (lf 103914654638229)) (node (lf 1387141674136125460) (lf 1007715) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 963883583311200390) (lf 3383707) (lf 963883583311200390) (lf 963883583311200390))) (node (node (lf 42333143965709) (lf 105181121531399715726983244) (lf 3408231) (lf 42333143965709)) (node (lf 10773348923200854310916) (lf 132506789404841) (lf 15436529766) (lf 10773348923200854310916)) (node (lf 68723570860085) (lf 8523849851) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832771277) (lf 3227941) (lf 14832771277) (lf 14832771277))) (node (node (lf 84672462880915) (lf 139103053717661) (lf 3449251) (lf 84672462880915)) (node (lf 3020201997) (lf 68726792429613) (lf 17046683715) (lf 3020201997)) (node (lf 17114325167) (lf 1720444884832075838) (lf 17114325167) (lf 17114325167)) (node (lf 62128917192781) (lf 3522869) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 1597575) (lf 120960776315076) (lf 3359055) (lf 1597575)) (node (lf 153933104447496) (lf 193520556818512) (lf 131951865233436) (lf 153933104447496)) (node (lf 97318524493969) (lf 9372022478413690945710) (lf 97318524493969) (lf 97318524493969)) (node (lf 55531042021381) (lf 3162371) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 4764917767) (lf 53332555817045) (lf 3342685) (lf 4764917767)) (node (lf 999887088542466190) (lf 1062977070777794724) (lf 2031784) (lf 999887088542466190)) (node (lf 12953510057) (lf 811059) (lf 12953510057) (lf 12953510057)) (node (lf 1477237857080344584) (lf 3408153) (lf 1477237857080344584) (lf 1477237857080344584))) (node (node (lf 1216014783430647814) (lf 139103322218715) (lf 3178861) (lf 1216014783430647814)) (node (lf 1324114368157466630) (lf 136905372803241) (lf 2031798) (lf 1324114368157466630)) (node (lf 68723839311917) (lf 2072701) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449747535) (lf 3227943) (lf 7449747535) (lf 7449747535))) (node (node (lf 1946329093) (lf 69825498701915) (lf 3391869) (lf 1946329093)) (node (lf 8707709976289488437388) (lf 139104396091597) (lf 16644833376) (lf 8707709976289488437388)) (node (lf 175926223028284) (lf 141304359002361) (lf 175926223028284) (lf 175926223028284)) (node (lf 132506252353743) (lf 3440961) (lf 132506252353743) (lf 132506252353743)))) (node (node (node (lf 872488965) (lf 52232641372183) (lf 3424597) (lf 872488965)) (node (lf 1270064576834265106) (lf 9445746397716005191840) (lf 1376419) (lf 1270064576834265106)) (node (lf 132503030833321) (lf 13577312605488510992432) (lf 132503030833321) (lf 132503030833321)) (node (lf 1026932878448541828) (lf 3252619) (lf 1026932878448541828) (lf 1026932878448541828))) (node (node (lf 1122313) (lf 53332555767885) (lf 3440993) (lf 1122313)) (node (lf 15100813469) (lf 13208337187768711561254) (lf 16644472884) (lf 15100813469)) (node (lf 16711688361) (lf 2040039) (lf 16711688361) (lf 16711688361)) (node (lf 1695949) (lf 3522841) (lf 1695949) (lf 1695949))) (node (node (lf 11745222791) (lf 123709890928845) (lf 3375473) (lf 11745222791)) (node (lf 11342749833) (lf 1958123) (lf 131954281152576) (lf 11342749833)) (node (lf 139100905906333) (lf 14020088513050138345532) (lf 139100905906333) (lf 139100905906333)) (node (lf 100949364644900102929432590) (lf 3309867) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 5704687637) (lf 69825364451415) (lf 3506557) (lf 5704687637)) (node (lf 7449468967) (lf 8855504637150434525356) (lf 131956831289446) (lf 7449468967)) (node (lf 565315) (lf 141304358969585) (lf 565315) (lf 565315)) (node (lf 123709085556881) (lf 3547567) (lf 123709085556881) (lf 123709085556881)))) (node (node (node (lf 2483200005) (lf 1540282755446259734) (lf 3359063) (lf 2483200005)) (node (lf 1286173) (lf 6913040483) (lf 2031779) (lf 1286173)) (node (lf 1482805) (lf 8892402629997261095088) (lf 1482805) (lf 1482805)) (node (lf 56630687948871) (lf 3416479) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 139273) (lf 68725718556749) (lf 3391845) (lf 139273)) (node (lf 319523) (lf 62129454243941) (lf 14228570196) (lf 319523)) (node (lf 104466222637210) (lf 1892535) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241755205) (lf 3440925) (lf 6241755205) (lf 6241755205))) (node (node (lf 7674638256168252850312) (lf 123709890863261) (lf 3482023) (lf 7674638256168252850312)) (node (lf 1053944579064430754) (lf 62129722662957) (lf 15435874371) (lf 1053944579064430754)) (node (lf 69823350956079) (lf 139104060407996) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510223439) (lf 3375413) (lf 6510223439) (lf 6510223439))) (node (node (lf 117108525670533) (lf 140202833862863) (lf 3408255) (lf 117108525670533)) (node (lf 16040452239) (lf 69826572574799) (lf 2031723) (lf 16040452239)) (node (lf 1614019) (lf 141304224751857) (lf 1614019) (lf 1614019)) (node (lf 5839167571) (lf 3424585) (lf 5839167571) (lf 5839167571))))))
set_option maxRecDepth 65536 in
private def p2601279 : Prog := (q (q (q (q (q (q (q (q (q (w 0x862287c19b0431 0x10da288c19f04e2 0x86a289c3b108ce 0xca4103451583fe) (w 0xca41b4451786a2 0x1164238843e8a33 0xe9c20f821e887f 0x1476048851b875a)) (q (w 0x107a28fc077024d 0x11c4237452188fa 0x31a292c4350a47 0xc1c78391078a) (w 0xe4617e8366871f 0x86c1e2c5210759 0x14a6198821a8a4f 0x11ea295c1ff0411))) (q (q (w 0x1c4093452d88fa 0x14c6198814b0a5f 0xcca1dec4710779 0xfb2230c3a708c2) (w 0xdbc26d453388e2 0xe0c26e437b86f6 0x10ca1bdc37b0a1a 0xa3c23d838388fa)) (q (w 0x142c1ba84d888f7 0x10921bac37b0a12 0x10521bdc44b08be 0x136e21a842588e2) (w 0xf821c1c383083d 0xd1c1b2450d8a66 0x14de23384168a6b 0xefe052820d077e)))) (q (q (q (w 0x14e610c832906c9 0xf0229dc34706cd 0x10c420543c18746 0x14f606e81b507ae) (w 0x7560e981d50a71 0xf6606e839d07b1 0x84229cc2fd06d5 0x11c41f0453f84ce)) (q (w 0x127c27280148a83 0x106c21c83e489cb 0x110c22f84188a87 0x1516153820b0887) (w 0x106a033c09900cd 0x11f422245478872 0x1526198820a888b 0xc921ebc3d701b9))) (q (q (w 0x49a178c2f1022e 0xfac0b7454b8a1a 0x14ce299846e8a9b 0x8a4144454f82de) (w 0xa2623384228453 0xffa211c2190902 0xa3c0d8843708ce 0x15462328394886f)) (q (w 0xbe22a9c00307aa 0x3ae15582b101d6 0x6d40018551080d 0x1496292835485f3) (w 0x8622a8c465080d 0x55c06f455584e6 0xe741cd415582aa 0xe7621c84268737))))) (q (q (q (q (w 0x107c1d384330519 0xd1c1aa43a78432 0x155e0f4828e884f 0x128a0d3c181034d) (w 0x5ba2acc4b9026e 0xa42286c1270a1a 0x1494146455b83d2 0x14ce29983528a4b)) (q (w 0xd4a2aec1310945 0x10e4201455f85c6 0xede1d283b68807 0x11ca103c187040d) (w 0xca410445378a6e 0xe8c239841b06aa 0xe8e1f183e50742 0xe561cb83950005))) (q (q (w 0xcc41d084170411 0xe8c1aa812708e6 0xe861d78092872f 0xe5a058c09b0161) (w 0x13121f1c077029a 0x7041a84417830e 0xe961d283e686a3 0x6b220dc55301b9)) (q (w 0xe8c093455387fa 0x1dc2b0c32b0747 0x3721f1c3e3029a 0x101c0da43d587aa) (w 0x117622f845c880f 0x158e0c382c50359 0x4a22b2c09d0455 0x117c200456780ee)))) (q (q (q (w 0x26e04d813e8803 0x8240468425075d 0xec623383b0827f 0x15ae046856987de) (w 0x24a2aac1ff0aa9 0x15be03a856d807a 0x24a2aec1370ab9 0xcac1aa457180ea)) (q (w 0xf842378573824e 0xe0c147439f873e 0x84a1f0c21f0707 0x1f403342138326) (w 0x134409984b080cf 0x12d409984a088df 0x11dc1f285728943 0xc8e1bf832288ef))) (q (q (w 0xe8e0a9807b0745 0x546171815106a5 0x5d209ec13d02b1 0x90c1d141598ad6) (w 0xe8e23e843c85c7 0x1104094832f0549 0x11cc1fb846707ce 0x14dc1aa43e788f2)) (q (w 0x54c03d82430a56 0x87419682b28883 0x12c6029805e88e7 0x111a2b5c2fd06c9) (w 0xcb415b457388e2 0x116e233845a8aeb 0xd5a21fc43f062d 0x634172820d0a6e)))))) (q (q (q (q (q (w 0xa8e22182a2841b 0x1052172c45f0895 0xb6c1a943578ae6 0xffe22d83fe882b) (w 0x87415383a3083d 0xa9e14f819b030e 0xae21cdc39b0005 0x14c05943a38336)) (q (w 0xc641ff81b0883f 0xfd20f6c1ed05fa 0x7ec03043f587ee 0x112623384488887) (w 0xfe2225c2590421 0xc3a1fcc1b50aa2 0x6040d242d785ae 0x6560bf81948303))) (q (q (w 0xbda0cbc17f032d 0xb4417541a585aa 0xba616882e885ab 0x332067c0bf019d) (w 0x5dc0c840bf817e 0x31e05e80c6819b 0x7520c8c23f0419 0xb0c0f641d584f2)) (q (w 0x2f605e838e83db 0xa106c3990005 0xf4c06e40038726 0x3ee1ed80fa81bb) (w 0x6d2175c4050369 0x102c0da42f78812 0x6d620681b4861f 0x75a1c7c40f03ad)))) (q (q (q (w 0x118c19941d78822 0xe3e23e838e8667 0xeaa199c4710665 0x117c0eb439388be) (w 0xe6621c83b483af 0x3ea1d5c3f70785 0x11a406e40fb87ee 0xbae23482ea81bb)) (q (w 0xf1a001c46b0005 0x11941e743b588ca 0xbde22a82f68787 0x8321ddc4310775) (w 0x10c4187420d8862 0xf1e1f483ca861f 0x520bfc17f0029 0x12f400a43cb894e))) (q (q (w 0x4e00981b8802b 0x6e2004c0090371 0x125c1e5400f801e 0x5624d80148373) (w 0x106a153c2c1054d 0x13921e5c11d0236 0x1404004800f0026 0xf4e1768358879f)) (q (w 0xd640d280ed06b9 0x10942a4812681db 0x15841cb41a58a82 0x78c0f381b4872f) (w 0xc3c22982d483c7 0x8cc137828c83cf 0xb56035820c84df 0xa7c1edc2fd0565))))) (q (q (q (q (w 0x3cc07a836687d3 0xb401782b681eb 0xbe0ef8406805b 0xd9a1fbc15d02dd) (w 0x5141fb434d869a 0xfde2b48092828b 0xda20c5c18b035d 0x153c21344058a5a)) (q (w 0x102e1a385248813 0xa3a206c53302dd 0x822207c0930a26 0xd62208c28d09b6) (w 0x65a131c2ef04c6 0x5dc0d641cb8396 0x41c0ba441b82f2 0x10e60a683528863))) (q (q (w 0x7b2229c38506b1 0xb6415741ed8336 0x11562908514855f 0xd9222dc5750a1d) (w 0x7541c7445f85fe 0x14b429082ff0332 0xdee1bd82b283ab 0x7b204ac0950145)) (q (w 0x111423941ed807e 0x11541d6438f8a42 0xa8e151820a88ab 0xafc1524463830e) (w 0x941084465853e 0x150c0934467841e 0xc2e185836c88d3 0xe141b6c1fb0531)))) (q (q (q (w 0x16602c80b288d7 0x162238c07b024d 0xf1404640598502 0x112e110844a878b) (w 0xacc22684030835 0x11ce05c829a8837 0xab223ec0770415 0x2dc14b449785da)) (q (w 0x5dc0bd847c8937 0x5ee140829282ef 0x83a234c4690415 0x53c2af41c5838a) (w 0x11ce141847288fb 0x5f40bc82c30835 0x134030441b85fa 0x48c19941f983f2))) (q (q (w 0x5f40bc83da8247 0x5f60a6816e82f3 0xcce0e182270369 0x2fa1edc37f07a5) (w 0x3de15982b701ee 0xa9a15bc3cb024d 0x4cc24a42a783fe 0xa721e5c499093a)) (q (w 0x150c104449583b2 0xbbc0fa83248933 0x7160e381c4893b 0xfa20e3c2d10665) (w 0xb440f34333857e 0x78413c81d483cf 0x8bc11b81b483ab 0xf2c03782d4846f))))))) (q (q (q (q (q (q (w 0x48e091820a80df 0xdb216ac0c50251 0x150c095436d86fa 0xd6c11681410412) (w 0x21410e435b86b2 0xa5a1f4c19b0406 0x115404644a78446 0x12f60cd82b288ab)) (q (w 0x21410d44db853e 0x2140cf82f88437 0xbe61e585150432 0xd2299c19b0439) (w 0xd607f830d0302 0xa6207fc495052d 0x117a0c0c1f504be 0x11ec2b5430d8652))) (q (q (w 0xd2c13b836488bf 0x150e05c80ae892b 0xf2c13b82790a79 0x147e08d851e8a93) (w 0x153e0fb81f10011 0x154614781bd0519 0xe6a001c3cb0005 0xf2c1ca439b8796)) (q (w 0x8361e5820c872b 0xf621ebc3cb07ad 0xf2c1ea43d98796 0x3761e580dc87ab) (w 0xada29ec3cb0a79 0xbdc21642b78796 0x157e09984d08797 0x15861ea83c3017d)))) (q (q (q (w 0xdaa2b4c33509a5 0x8bc208436b84f2 0xcdc27d422f84da 0xe6c0da4573866a) (w 0x77c0cc81ac8aeb 0x110419582e28aef 0xbac215824885c7 0x49c00f80bc8493)) (q (w 0x9b4203401f824a 0x52c23842eb84e2 0x11c60c285748857 0x6b22bcc32f0979) (w 0x96c14c457b8336 0x15fe19384bc8afb 0x143a1c8c15f0721 0x1466290852d0a32))) (q (q (w 0x116a11cc23907c5 0x116e29084450336 0x12b626581330959 0x10cc19384450979) (w 0x7a4161828f08be 0xf4222fc27305fa 0x4aa265c0f7041a 0x1dc0d245818182)) (q (w 0x16161fb81748b07 0x15aa103c537040d 0x112425e44238846 0x15ac2118481065a) (w 0x82a224c19b05fa 0x162603b8587830e 0x9d613a830306c9 0xc0e03b81870349))))) (q (q (q (q (w 0x19a06ec0dd089d 0xc1ee40678112 0x436086803d0072 0x8621a6c15d0699) (w 0xe6a186c1cd061a 0xc521eec085010e 0xf5a227c31901ca 0x84a2c5c15f02ba)) (q (w 0xc9c15a421380fe 0x2ba15ac2fd0ad6 0x12b428040318062 0x8640e88534815f) (w 0x10b412541d184f2 0xa0c1b642f785ee 0xb9e173835286db 0x23a11bc3dd046d))) (q (q (w 0x7fc105821d0352 0x524061812a885b 0x14060ff8588895b 0x15d2173c14f05cd) (w 0xa3a2b5c1890332 0x8d420341cd839a 0x3e40274589847e 0x3e61768452809f)) (q (w 0x15ae0c2819d0ad5 0x37a090c12108c1 0x2bc0aa40df815e 0x3ae05780ea82ab) (w 0x3a004c0af0011 0x2bc009400f815e 0x2be057854e8027 0x118600480130029)))) (q (q (q (w 0xc2a0e0c1c10629 0x1dc25a416782ce 0xb601680f68617 0x872013c049004d) (w 0x5241eb40298052 0x424063454f8286 0x58c0b080de8b1b 0x15ae2b582188b1f)) (q (w 0x52405e45918416 0x63c2ba45938042 0x165e21285868b2b 0x82c238c18908e1) (w 0x166e0de81ac8b33 0x162c1b3831302d9 0xd1c0a6835302a2 0xe140f782988627))) (q (q (w 0x163c05880de8b3b 0x3d607a816c8163 0x13920b6c301062d 0x1242180c08b0112) (w 0x6fc17b407380e6 0x63402383be8b3f 0x4b425b40478482 0xfc24443bf8266)) (q (w 0x168e12883ce8b43 0xa6c14b818103de 0x40e08181708b4b 0xbda0b8c281079d) (w 0xa042ce45a7831a 0x1ce039813e8b3b 0xab209fc285079d 0xd52142c2ed0596)))))) (q (q (q (q (q (w 0xcc0184207840e 0xf3c15d809d034e 0x2dc0f7831b03ea 0xefc09a84ce8063) (w 0x69e20081b08067 0x126a075c1f701d5 0xefc25a42bb84c2 0x97c2d140338066)) (q (w 0x9ec13f83ce84bf 0x4fe143813e84f7 0xa9c21084250245 0xa7c0c381ff0a66) (w 0x9ac01882948247 0x88c18184210a2a 0x2dc16384cf01aa 0x854102812309f2))) (q (q (w 0x81c11684410922 0xdf42858347029a 0x57c07a403183fe 0x12b406282b701ab) (w 0x11fc20e83a50256 0x3d6181820b07da 0x61c0188077010e 0xd1c0a684e303fe)) (q (w 0x13cc019837d0a16 0x47c19e81388063 0xc41c5803302d2 0x5b2018c1690a12) (w 0x68410c4123820a 0x48c15b85490a7a 0x23a0d0c1270236 0x3d41d780870072)))) (q (q (q (w 0x81e0ff81870606 0x68213fc0770065 0xf9c2568235018a 0x117413f83970322) (w 0x11b423a83a50a42 0x7fc1a3841508f2 0xb6c25d8033029a 0xde409984cd09a6)) (q (w 0x66c19941918712 0x151409084128343 0xf740da41218416 0xc40c8855e854f) (w 0x64409984c48323 0x60c15740318062 0x53429185830872 0x10a421083a50b02))) (q (q (w 0x154a0c8c077029a 0xa5423881dd0b06 0x864043826b04f2 0x7fc0cd853307d2) (w 0xb1e19f84f8855f 0xb2c0c880b7055e 0x5a4285838b068e 0x8b40a684e30062)) (q (w 0xf8c1218491046a 0x85411185090066 0x49a157c33d040a 0x47c09c431b8a52) (w 0x10b209cc03302d2 0xf9429083990a8e 0xabc09c433387be 0x82c29b84388273))))) (q (q (q (q (w 0xac4156818305b2 0x6941d7808e855b 0x862ba80210032 0xccc09580c10559) (w 0xabe1a3814d03fe 0xf940ea85470b31 0xab4060812b07be 0x8d41578085010e)) (q (w 0x47c0ff830b07c6 0xd1c25d8033029a 0x134c16684cd055b 0xe241bc80310266) (w 0x57c2b040318272 0x4e4018855e855f 0x142411c84ee8063 0x4e609980310066))) (q (q (w 0xcc11c80310986 0xc409c84d08063 0xb419781268063 0x69420e8447074a) (w 0x4bc26741398416 0x12e21cbc4d90617 0xc41cb43e78266 0x37606e82e88853)) (q (w 0xc425c81330851 0xdea018c429026e 0x11240cd850f064e 0xdee0f783ce864f) (w 0x10a601f810b0b09 0x7d40fb85050912 0xa5c07f827d079e 0x2dc216c223053a)))) (q (q (q (w 0x8b412184910883 0x85410284ef07c6 0x1dc284814d0062 0x136411c803309b2) (w 0xa72121c5090066 0xf3c12f844783ea 0x97e2d2827d0502 0x5ba121c30b0485)) (q (w 0x4cc12143f787ee 0x16241e181388a53 0x864043827908e2 0x7fc0cd853307d2) (w 0x4e611a803300ee 0x4e41e1c337098d 0xf8c10384c50322 0xd1c25d82cf029a))) (q (q (w 0x90c25c803300ee 0x4e629484d30a52 0x157c09c83350485 0xcbc23441398486) (w 0x133416d81870546 0x126a0c8c07703fe 0x5340c842a38506 0x27405441918066)) (q (w 0x65401180af004a 0x10a424380eb03ee 0x134c14180b70532 0xb8c156822d0916) (w 0x133426282cd07c6 0x1dc1218031040a 0x12e40c88033029a 0x81a011c1390a52)))))))) (q (q (q (q (q (q (q (w 0x1dc0ff84690656 0x90c011855e804b 0xcc11c84c28047 0x14a425c85290046) (w 0x13da011c2430abe 0x8a018c2cf0592 0xc52011c243026e 0x61417b40af87fe)) (q (w 0x31a075c20b0412 0x4a609381290292 0x10ac10585a70411 0x165209cc541084a) (w 0x9cc277418d831a 0xd3c26c8375070e 0x65610b808c8323 0x2dc14a81dd0ac6))) (q (q (w 0x12441db840104c2 0x82c0a5841d0832 0x8141118187004a 0x1dc27181ff042a) (w 0x1414019819104d6 0x8c1b9850b070a 0xcac09080f4804b 0x4740c680f5865e)) (q (w 0xf5416e81228243 0xb541cd8395036a 0x10740a48143074a 0x48e0c6820b08d2) (w 0xebc2108029011d 0x942774029810e 0x23e29982c6804b 0x23c210842501d5)))) (q (q (q (w 0x138c1a781ff099e 0x9dc13c803300ee 0x8c27783730a16 0x474120802081d7) (w 0x52c21580730256 0x3ac03b84e3013e 0x64403b81ff0666 0x142c13b82790066)) (q (w 0x8601184ef06e6 0x159a075c20d0b15 0x63603b81270b26 0x6bc0f2803d054d) (w 0x82c20c8401035a 0x7de04281ff08e2 0x1dc2718021042e 0x9e41c285050066))) (q (q (w 0x13bc1b9850b04ee 0x16340ac40218046 0x6d40a583c70256 0x82c10481bf0b3e) (w 0x21c0148333084a 0x9dc01280210002 0xe14285850504f2 0xd3c0ff84ef06e6)) (q (w 0x8c0c8807709c6 0x63c11b40018066 0x860ff820b0412 0x96285833d099d) (w 0x1082000c00104e6 0x1dc0ff85150b2e 0x116409141598066 0x5d2090c1210272))))) (q (q (q (q (w 0x15042c583ed0212 0x92c0a5842b0a1a 0x63c1ee820d085e 0x1dc0ff820b0412) (w 0xc62091c087010a 0x49c186836b02d6 0xe94290852d08ba 0x48c20e84130832)) (q (w 0x21c09082ff0366 0xd3c03b8159010a 0x48e0ff80330046 0x74c067810501f5) (w 0x86417c83d70b16 0xe9414483cd095a 0x12142408003041a 0x46c07a8365031e))) (q (q (w 0x6cc17f81230656 0x8c1a781ff0242 0x21c042803300ee 0x3ac1b440cf82b2) (w 0xe9429684ad05aa 0x1dc280841d0826 0x3ae1a58087010a 0x3ac07dc18701e9)) (q (w 0x7fc0ac8087019e 0x1152067c03300ee 0xabc15a40eb80ee 0x14b419f84f90a72) (w 0x5240a18413088a 0x7fc0c681270416 0x1414067803300ee 0x142c1c384d9070a)))) (q (q (q (w 0x401184ef06e6 0x133c043808509c6 0x14842a385908247 0x138c0ff83df07ca) (w 0x112427c413980ee 0x48c1958159867e 0x3ac04284cf0272 0x142c1c285050066)) (q (w 0x401184ef06e6 0x4e619f84ce8247 0x48c1a58159099d 0xdcc1c2850b0a0a) (w 0x48e000802309de 0x10d416a82370519 0x8420e8425074a 0x1404019402180ee))) (q (q (w 0x10d40e6855482b3 0x56420984250a42 0x115428584e30042 0x48c000802306e2) (w 0x21c07d803300ee 0x14141b8850b08aa 0x4271802303fe 0xe3207dc03300ee)) (q (w 0x133c07d8311067a 0xe5c091828b02d2 0x15540d5828e81f7 0xedc29084350126) (w 0x56620e8413084a 0x56410581830555 0xdc416582ed0a16 0x10d42ab416b83fe)))))) (q (q (q (q (q (w 0x78c1c1418d884a 0x6c0d483dd0432 0xeb4290856a831f 0x138c0ff818f0126) (w 0x14140c6820b010a 0x1dc117816b031b 0x5ae07584f303fe 0x5aa097c12f09b1)) (q (w 0xcc000812301f6 0x76c05940018046 0x7bc178831d0b1e 0x10aa07dc2cb05da) (w 0x984248807b0932 0x88c15d407b845a 0x854102826b0247 0x63e27780230002))) (q (q (w 0x64605b822304bd 0x63c0c880cf0a09 0x854102833d0a16 0x63e277800109c6) (w 0x147c2c5810307b1 0xe642a083f3095a 0x40e0a58077075e 0x234049803b07b9)) (q (w 0x11c0da830f0206 0x9e40a5807703fe 0x2542a1403b84ee 0x20c20e80550756) (w 0x9740398209079e 0x2e4253822d049e 0x814135803b0912 0x1dc27181ff042a)))) (q (q (q (w 0xa7201dc4910296 0x9f41e781f50446 0xa6a023c4a70b3a 0xf3c14081ef0446) (w 0x814023824f04ba 0xfc1d04047842a 0x52c03b81870b06 0x141402380b90912)) (q (w 0xcf4285803b019e 0x13bc00084e30046 0xee0c784910066 0x106401084010aed) (w 0x7fc0c3820b01ea 0x1dc1398455010e 0xec01984e30043 0xcf4285403b899e))) (q (q (w 0xee267803b008f 0xbcc1b081410881 0x48c140827d079e 0x1dc0008215040a) (w 0x98401d84f30066 0x23a04ac4ef0046 0x7fc04683ad0a42 0x7dc282408f80ee)) (q (w 0x13cc03b84e301f2 0x9dc0478217010e 0x8c19e850b04f2 0xcc267803b09de) (w 0x25c1ca83b8819f 0x24c05280a3002e 0x46c20e83b70756 0x33c116807b0412))))) (q (q (q (q (w 0x9dc0478085010e 0x52c03b84e303fe 0x142c04a84910066 0x133c2778023067a) (w 0x10a405c8488802f 0x81407c8505085a 0x13bc0a584f3042a 0x2f203dc0770922)) (q (w 0x4ac052801901ce 0xedc1d283ab0126 0x1ec1168209083a 0x5c22a8085010e) (w 0x4271802303fe 0xcc0a5803b00ee 0x11a00bc0950922 0xf4c0c6401984e6))) (q (q (w 0x3ac03b81ff045e 0x8b4208407b89e6 0x1dc0ff801900f6 0x133c01d80170033) (w 0x601980010046 0x8142534017825e 0x5e00b84ce8077 0xe04261807b8266)) (q (w 0x134a047c0170046 0x9cc1b780958266 0x2f600b808f0046 0x5c1bf81330999) (w 0x5dc2cc40cf8046 0x10d4219842503aa 0x7fc11781e9051e 0x21404380cf01cf)))) (q (q (q (w 0x23c05e807708aa 0x8c1b780950066 0xbf4193408f802e 0x33e09984c6817b) (w 0x82420b822d01f1 0x1182075c4250416 0x1274127830700a2 0x464235832300be)) (q (w 0xdc01f84870172 0x11c40d681af03ba 0xa40468085042e 0x130c07583af07fa) (w 0x33c09984bb099a 0x8c00b81ff0062 0x9e4135827f011e 0xf14299403184ee))) (q (q (w 0xa7c094405183fe 0xf241e880f7065e 0x10040d7803d041a 0x104c20c83a5088a) (w 0x3d6238820b083a 0x3d207bc1330975 0x66c0288085010e 0x9fc01981ff0062)) (q (w 0x9dc13c801701ee 0x33e19b80ce8063 0x4cc26680eb0985 0x33c0cd82190842) (w 0x5c01181ff0062 0x3041ad403184fe 0x8426282ed050a 0xcc0ff8133099a))))))) (q (q (q (q (q (q (w 0x5c07b827f011e 0x232010c0310046 0xedc0148121010a 0x61c105841d084a) (w 0x9dc13c834f03fe 0xcc011827f0042 0x7dc10e40318976 0xedc2908029032a)) (q (w 0x7fc20e8413084a 0xccc09540298976 0x6d40a580c107ba 0x6140c4859f0562) (w 0xa410582090306 0x131c1648031098a 0xd3c0ff807b0976 0x9fc010827704f2))) (q (q (w 0x8e0198023002e 0x3d40bb835702f1 0x66c0288085010e 0x7fc13c82770046) (w 0x8e010827f0066 0x8c05e807b0785 0x8e010801703fe 0x1154042808701cd)) (q (w 0xcc011802984e6 0x15a2010c02104fe 0x5c01080238266 0x860aa835c802f) (w 0x1562018c13707cd 0xc601884a50262 0xc2a028c46309e1 0x1ee01884af0062)))) (q (q (q (w 0x1362047c1190649 0xc6018807b80f6 0x1042060c1130961 0xcec25140e780ee) (w 0x10fc23240f5895e 0xbcc134835881ef 0xd640e480ec8207 0x44e082854e81db)) (q (w 0xdb2090c2610041 0xc2401a41238172 0x4a61618448806b 0x3da05ec2c30179) (w 0xb0426d40f7857e 0xd607e8034825f 0x5c16882d300a1 0x8e01180f480a3))) (q (q (w 0x33a07ec03f0125 0x33e01880170582 0x39c266822d07b5 0xa60ff82730052) (w 0x3f424381fb011d 0x23e07582ed075e 0x23c26682c30785 0x131401484c30702)) (q (w 0x5c0ff8133096a 0x132200bc0cf0062 0x14200bc0170266 0x5c0ff82bd059a) (w 0x4d407a80230062 0x9f40b8401781ea 0x161c0b580188047 0x13bc023827302b2))))) (q (q (q (q (w 0x13fc07a84b703fe 0xb041634019802e 0x5c27f80310002 0x2e407e84888053) (w 0x20c20e80fb076e 0x1cc2958023079e 0x3e4116824f04ba 0xb0c28283850322)) (q (w 0xa4279833f09f2 0x7fc10a82050032 0xc407a8001093e 0x5c267801709fe) (w 0x660b380208003 0x133c257812d0001 0x107c0584001802e 0x52c24840178b1e))) (q (q (w 0xc60f882988053 0x14605b80230531 0x403b803301e9 0x42408283d88003) (w 0x214293808c8067 0x146c04640738406 0x4ac06282b6811f 0x162c0b740c5895a)) (q (w 0x39e03e853e819f 0x5ca075c5130119 0x3e62c5816f0226 0x17a07dc0550165) (w 0x41602a80b303b2 0x44e19f8337099d 0xeca096c1e50629 0x4242c54137834e)))) (q (q (q (w 0x4b20a0c16f02ea 0x4b624a81b505ba 0x3e40a080db0a9d 0x3e608d812681b7) (w 0x52409580e302e9 0x59e05c846a82b3 0x21c01c819d0a39 0x5c6133856482d7)) (q (w 0x13320bbc37b00a1 0x9bc01741798262 0x83a017c551051e 0x148418d418384a6) (w 0x2341d783ad0a82 0x2b411480b2830f 0x83a059c053020a 0x4161ac84670396))) (q (q (w 0x41209bc1370125 0x7bc0bd4105868a 0x3b612c80ec82f7 0x2f20c6c25906b9) (w 0x65a05ec1290652 0x8cc0f141298092 0x3320c7c28f051a 0x6e0d881ad0036)) (q (w 0x33603a806d0735 0x62a00cc3710031 0x80c10d418b807a 0x66c1f484ca8323) (w 0x21c0d1838e832b 0x14b42bf8366832f 0x15b20cec2fd088a 0xf341e8800300de)))))) (q (q (q (q (q (w 0x1bc2b6820c8347 0x135a0d3c3d700df 0x6a613984d5017a 0x10cc29084450329) (w 0x10dc1478039007a 0x4cc25541958336 0xcec25f41ab8992 0x6be161857a835b)) (q (w 0x6c62608001097d 0x10da0d9c40507d5 0x100c0c541c983d6 0x14c4299418b889a) (w 0xebc1d685410a42 0x166a0e5c071011a 0x70c12441cd837e 0x6e609981b883a7))) (q (q (w 0x440dc41d5802a 0x127c00a800d000e 0x1e00680070022 0x360c282e10a2d) (w 0xd52008c24d052d 0x7542724015846a 0x3611f800c830b 0x12f20dcc25b041d)) (q (w 0xca410e41d585fa 0xe036800283b3 0x14f20edc3790545 0x77c1f041e3848a) (w 0x25425941f184e2 0x7de12b8446812b 0x2ae054813d0155 0x20209ec2730815)))) (q (q (q (w 0x42c0f64005800a 0x3ae07582908103 0x42e01e80390729 0x1592101c5110a79) (w 0x2c002420784aa 0x2e1b88262800b 0xc3a104c10b080d 0xd5413c858b0386)) (q (w 0x125429a836706a6 0xf7c1d2852d08f2 0x1d4001420b868e 0x864196802c8007) (w 0x8562228521043e 0x85e274800109d5 0xf3a10dc0710125 0x63210ec24d04ae))) (q (q (w 0x8840dc42298702 0x75616181d48373 0x41200bc0b5002d 0xb0c0ce41058686) (w 0x7c60cc81f0833b 0x10c2096c2c50259 0x240c2414f829e 0x38e07182a48013)) (q (w 0x76a0a9c1530a5d 0xf520edc25b0442 0x9f4008422f8216 0x274128822a8023) (w 0x8ce2378508813b 0xe9a09ac1350941 0xd42100c26d0402 0x1f40c241bf837e))))) (q (q (q (q (w 0x9f404e407d80fe 0x49c036801e80ff 0x49c1958438803f 0x130c09984a8813b) (w 0x8e601f840e846f 0x3b612c80ed0539 0x26009800f0011 0x119c115806502fd)) (q (w 0x5e426b400f841e 0xb7c06180f68027 0xb8400d40658212 0xa1c07d401b85b6) (w 0x3de0cd82148187 0x80207dc3e90411 0x3cc10141798462 0x5f40ba83310236))) (q (q (w 0xfcc09381590462 0xe642a0839f0a42 0x5f60a683af075a 0xebc0be823b073d) (w 0xd24118852482fb 0x80628c854c82ff 0x2aa101c07102b1 0x47c00240ab823e)) (q (w 0x47e01f821a800b 0x272035c06b00e5 0x60204ec5410a46 0x3940714181816e) (w 0x6000823281c7 0xd5421c81c305d1 0x740954209829a 0x761de85410142)))) (q (q (q (w 0xe94105847902a1 0x3a418b40a1868e 0x4260a48109024a 0xc82018c2810061) (w 0x104272412585de 0x3d20a8c0f50086 0x32407a420b877e 0x83e16580f48193)) (q (w 0x3d200ac3490029 0x85626081338266 0x3d209ac13501e9 0xb0c27c421b859a) (w 0x36606c80f48457 0x372018c0b90061 0x53404e40dd85a2 0x7603c801c813b))) (q (q (w 0x3d203cc34701a9 0x45c07a40d5822a 0x45e08c80f4822b 0x3d2088c11101e9) (w 0x10c07a410f821e 0x10602080f48087 0x3d2068c0d101e9 0x32c07a40d381a6)) (q (w 0x35e06b80f48197 0x33a07ac14d02f9 0x2ec22140cf829e 0xb2024c049022e) (w 0x83c18f402d8346 0x45408880de8233 0xfa4016808c81bf 0xfbc29084450762))))))))) (q (q (q (q (q (q (q (w 0x282016c19b07d6 0x51c07c411585fa 0x3760e180dc81f3 0xf741ec81d90721) (w 0x115c241812d069a 0x113422282e5073a 0xbf40cd81a100ca 0x14ea032c0bd04f2)) (q (w 0x22096c15f060a 0xa04004414783ee 0x35407740118022 0x6d2064c0c90096) (w 0xed422840338066 0x22063c209018e 0xbd4064405580aa 0x12c06a80608193))) (q (q (w 0xfc086404b816a 0x1040218184807f 0x26604c818481ab 0x13402080430152) (w 0x13608b81f904ca 0x2d40fc805500bd 0x1540f9800880ab 0x56202fc11703f2)) (q (w 0x17a054c3f5074a 0xbb41af405f816a 0x3be003815509e6 0x133a086c3d30989) (w 0xfd406d414f8682 0x53e19c814e82fb 0x16120d0c1330999 0x47408d810b0066)))) (q (q (q (w 0x4762a5811b880e 0x31a064c1570191 0x6cc0b740c78312 0x626099848a82af) (w 0x9d20d9c1eb0471 0x7220ecc1df08f6 0x8ba0e4c4890b42 0x24c079813b00c6)) (q (w 0x80c051817501d6 0x18e0a5807102de 0x2c2051c00702a9 0x1c09040b1800e) (w 0x86003802081d7 0x3a00bc007002d 0x1c00c400f800e 0x1e00380de8033))) (q (q (w 0x18e1d283ab00c5 0xcdc06fc133098d 0x6f405781cc81e7 0x9e421140af8386) (w 0xf2c1234121833e 0x2f4057822704f2 0x13fc271845f0336 0x8ac17e84eb0002)) (q (w 0x142c0a7811309f2 0x1c408d81528277 0x2dc01d411b829a 0x89c08d84910492) (w 0x2f427780af04d6 0xbf408a845f0336 0x13fc27184f90456 0x53c275814d045a))))) (q (q (q (q (w 0x5a41a7838b0272 0x1414285807b0276 0xac198801e8077 0x7840eb821f0432) (w 0x53c27584e30332 0x148c144847d082a 0x14d423f84810906 0xec17f82790142)) (q (w 0x1ec09d814d068e 0x142c28284ff09c6 0x36a00fc14f09d6 0xae1878071023a) (w 0x1f40c980cb004d 0x19c06a808b0602 0x9c0648016804f 0x12240158491004f))) (q (q (w 0xbf41a6803303da 0x1ec10b84cf04d6 0x13e428280bd04f2 0x53c27585090226) (w 0xae27184ff0a16 0x1ec015817d0909 0x141405e8279061e 0x53c275811309f2)) (q (w 0xae27184ff0a16 0xcc0b6819d08ad 0x50c2a781e70b16 0x138c187802b0292) (w 0x9e403d822b09fe 0x44c27c8505017a 0x13cc285814f09d6 0x115c0e081ae8057)))) (q (q (q (w 0x79422684450806 0x2fc1cc81a28067 0x49c043808507ca 0x138c24880710396) (w 0x143201dc14f09d6 0x124401d807102be 0x85c267826b004e 0x13e40408489017a)) (q (w 0x53c27585050226 0xacc19780270052 0x13cc01580330572 0x133c135819b05fa) (w 0x122405e82170456 0x44c27c807b0102 0x13ac282850b0a12 0x62c0324027829e))) (q (q (w 0x138c0cd8027025e 0x13e417e822b09fe 0x14140a784eb0226 0x2f2013c07b0a16) (w 0x44c27c802704ee 0x53c275850b0a0a 0xcbc0848560804f 0x7541a681970746)) (q (w 0x4e411584f905fa 0x11141d2850509fe 0x14b403c847508ba 0x109c23c83f508da) (w 0x142c013814d003e 0x7e0a784eb00f6 0x7c40da80cd030d 0xcf400f402782d6)))))) (q (q (q (q (q (w 0x3dc219401f899e 0x834175818f07a2 0x4dc01e810b07ba 0x72c11e8087010a) (w 0xa60cd81e900e2 0xae0db81ef00a1 0x150429085310a1d 0x1462019c3af075a)) (q (w 0x10ec21980a90b16 0x24c037810b005e 0x21c03882730066 0x11c017c1cb010a) (w 0x1ec26784ff09c6 0x125a019c14f09d6 0x15c080803501ae 0xc040c2816301a2))) (q (q (w 0xa84107821301de 0xd610b826701ce 0x1840fc81290305 0x2d40ee815100aa) (w 0xb0414f81c9032a 0x66c271803509e6 0x133c10b80e709d6 0x28c0b0809a806b)) (q (w 0x133c01a8111000e 0x62003c4eb04e6 0x1c285800b027e 0x1e284821704ce) (w 0x33401e80f50ae1 0x8ec0da802707ba 0x9cc09e81d902d6 0x17a005c14d068e)))) (q (q (q (w 0x2c012401982a2 0xcc248800702f2 0x89400f84ff09c6 0x13e40cd807b09de) (w 0x1e09c814f09d6 0xeec10680970039 0x142c2c5827702ba 0x15041f9833d0406)) (q (w 0x2141d78399099e 0x72c08f83f7010e 0x13fc271814b00e2 0x1684275811309f2) (w 0x96413581670912 0x7c003814f042e 0x6040bb401d80f6 0x96400e849102e2))) (q (q (w 0x1c1c2814f042e 0x76284826b003e 0x150429085310431 0x8a013c3af075a) (w 0x59c06082d7024a 0x2e40fd8031022e 0x47c0498489006e 0x1c4267833d004e)) (q (w 0x85c12c807b0922 0x66c00f8007070a 0x13ac284811309f2 0xf3a00ec01d029e) (w 0x114a018c02302e2 0x74015803105de 0x1c1c2821704b2 0x760a78509003e))))) (q (q (q (q (w 0x109c03c820303c5 0x148c0a6827704f2 0xe641f983ad0a5a 0xebc2a0807101f2) (w 0x13fc27180470057 0x53c2758491099e 0x292018c07b003a 0x101c12284770782)) (q (w 0x11c0a6827704f2 0x45c0858061008a 0x21401b80b903f6 0x47c04680930912) (w 0x7c27f84e30062 0x124403884cf000e 0x1ec00e814f09d6 0x71c07283d88063))) (q (q (w 0x58c02c403382ea 0x10240e3840c806b 0xd405880e10b16 0x6d40dd8207079e) (w 0x21c1ee84e9041a 0x15c403b806d0106 0x13fc27180930122 0x133c00380b7029a)) (q (w 0x7403d834704d6 0x53c275827904ee 0x51403c8032806b 0x14b41f9842706a6) (w 0xebc1d683990a46 0x138c1a38279006a 0x5340a784eb09fe 0x2c2019c07b003a)))) (q (q (q (w 0x7ec02580c10602 0xcc01b85a10092 0x7c267833d0a16 0x1c01880b704d6) (w 0x19c10380188063 0x6600f807709d2 0xce14d857d0445 0xd1c21381d306a5)) (q (w 0x14c428782c6806b 0xebc1d685410a42 0x12440388093099e 0xc403d814f09d6) (w 0x56406280dc8077 0x15041cf809d07e6 0x53404983af0732 0x1740e7804e808f))) (q (q (w 0x14b41c9853500b6 0x33c08383eb07e2 0x55c0ae815f07ae 0x134011404f868e) (w 0x11402784890032 0x96c1eb80e10156 0xc274820d0752 0x1a403b807500da)) (q (w 0x55c0af815d008e 0xc4427f84e302d6 0x5341a78169003e 0xd1c003803b016e) (w 0x1ec00e8031099e 0x12200cc14f09d6 0x8e044830102a2 0xc0c09580e9018d))))))) (q (q (q (q (q (q (w 0x1504291809d034a 0x64012403b829a 0x13cc17d81188033 0xd4c173853505b2) (w 0x162c0548479090a 0x1c40358157041a 0x53427f84e30922 0x7ec01e80390062)) (q (w 0x7c2d08117000e 0xd1c0a784eb0032 0x5a012c01d00f6 0x17c025802304fa) (w 0x7ec01b84cf004a 0x7c00380190b42 0x30c10e8222802f 0x2e4091847302ca))) (q (q (w 0x1c40c384cf0106 0x5340a784eb0922 0x7ec018807b003a 0x142c1be80190b42) (w 0x76003801f002e 0x2ec0fc827b0065 0x5c285837d003a 0xdc2d081fb022e)) (q (w 0x7c0a780070032 0x3400a830e800f 0x11d420c84830626 0x124a006c14d07e2) (w 0x56247848d08be 0x12ec264802f098d 0x130c00a84d30352 0x1c19b814f042a)))) (q (q (q (w 0xfd41db8062802f 0x4cc00340198876 0xcdc22f80de803b 0x7e003814f042a) (w 0x138427e802f0025 0x85419b801f09ee 0x85400a8007029e 0x4e0038337029e)) (q (w 0x5e003855d002d 0x137401480190ab5 0x7a416180170262 0x13ec27385030a0e) (w 0x85419b80150026 0x1a009c007029e 0x1a009c013046e 0x1a009c013066a))) (q (q (w 0x156400340158312 0x130200bc0070266 0xf0c0034019829e 0xa740e28010803f) (w 0x2e41108259052e 0x52c21484870362 0x1c1c0814f00e2 0x1c009801708de)) (q (w 0x1bc01681408023 0x2f40a9802b065e 0xb0c038814b022a 0x15a40e58087010a) (w 0x131c00384bb0992 0x1c19b80190022 0x5400e84cd002e 0x6442b7820c8023))))) (q (q (q (q (w 0xfd41db852101b6 0x5ac147843b0866 0x137c2b981e904e6 0xcdc276833709ea) (w 0x4c22f82368027 0x8408780d88027 0x4c2b440158436 0x5c0a78007042a)) (q (w 0x1c0d080070266 0x63405380ec8027 0xaa406a80148033 0xa7408181b903fa) (w 0x29c069835901fe 0x98400c822901d6 0x1f411080e70702 0x1c23780110896))) (q (q (w 0x85400081ad0026 0xfe200ac14f000e 0x6bc18a801b037e 0xb0c0cd82fd068e) (w 0x11b405e827904ee 0x1a00cc45707f6 0x158200dc14f042a 0xae4096834d089e)) (q (w 0x1114296819708ba 0x66c01a801908ea 0x9e413b82fd0586 0x77420d81ab017a) (w 0x2f405b826b052a 0x1a00cc28b013e 0x6c0798019012a 0x81412d8017029a)))) (q (q (q (w 0x1c00982210022 0x4400981db002a 0x4600381a1000e 0x4600881ad000d) (w 0xb0c09382e50af1 0x48426480a1001a 0x7fc0a6834705fa 0x4cc03b85690976)) (q (w 0x5c003801101e6 0x1c0d0801b002a 0x9641e98104801b 0x24c0ac803e8023) (w 0xfac1d683df02e6 0x262009c2730a32 0x2cc05680430082 0x2d4029801302b6))) (q (q (w 0x6cc0398083090e 0xd8c188814f011e 0xbc245819b04e6 0x130c0038337098e) (w 0x5c25d801b0992 0x4e006811101e2 0xfac21e80e302e9 0x43414f82c108b6)) (q (w 0x153c05f82010b16 0x1b4001820d079a 0x84078801300ea 0x5ac017848b04ce) (w 0xcdc26384bb001a 0x9cc00380170992 0x13442b4801b0986 0x2a001c007097e)))))) (q (q (q (q (w 0x6c25d827302fe 0x1c2648337098e 0x1c2b48017029a 0x1a001c4c30006) (w 0x51a008c00d0022 0x96c05b807f02f6 0x121c01380fc8027 0xa7414980b904d6)) (q (w 0x2a40d3401580e2 0x11e40af815d075e 0x5342138409073e 0x9f4007401980e2) (w 0x5400281f50012 0x64116821102f6 0x66c0e58085010e 0x4c24584c90976))) (q (q (w 0x442378337098e 0xcd426980170036 0x12fc00680070442 0xe00381330006) (w 0x11fc04981d101f5 0x7fc01d83af0842 0x8d411f834700ee 0x131c264800107c6)) (q (w 0x341888007066e 0xc25d80170036 0x1c09980070ad2 0x66c0bc800a8003) (w 0x134425d84c90986 0x34000837f0712 0x7c00b80070036 0x1c000837709a6)))) (w 0x60038133001a 0x409a40038416 0x3099e 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2601279 : (runProg 5 (evenMask 217) (s2601279,get4 s2601279 0) p2601279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h20 h27 h28 h36 h44 h58 h59 h64 h79 h92 h100 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601279 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z2076 57),Z3656,(R u1 Z3 1)⟩,⟨(R Z506 u76 76),(R u79 Z2417 79),Z3883,(R Z506 u76 76)⟩,⟨Z1180,Z2815,(R Z4157 u60 60),Z1180⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3302,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u1 Z45 1),Z2261,Z3718,(R u1 Z45 1)⟩,⟨(R Z692 u16 16),Z2541,(R Z4017 u20 20),(R Z692 u16 16)⟩,⟨Z1293,Z2909,Z1293,Z1293⟩,⟨Z1783,Z3333,Z1783,Z1783⟩⟩,⟨⟨Z173,Z2347,Z3778,Z173⟩,⟨Z883,(R u36 Z2650 36),(R Z4055 u27 27),Z883⟩,⟨Z1500,(R u123 (R u121 Z3041 121) 123),Z1500,Z1500⟩,⟨(R u37 Z1911 37),Z3456,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z405,Z2371,Z3833,Z405⟩,⟨Z1076,Z2767,Z4095,Z1076⟩,⟨(R u79 Z1591 79),(R Z3210 u122 122),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u36 Z2017 36),Z3564,(R u36 Z2017 36),(R u36 Z2017 36)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z2140 u44 44) u58 58),Z3666,(R u65 Z23 65)⟩,⟨(R u79 Z550 79),Z2429,(R Z3915 u60 60),(R u79 Z550 79)⟩,⟨Z1197,Z2839,(R Z4165 u60 60),Z1197⟩,⟨(R u36 Z1727 36),Z3307,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z2317 101),Z3724,(R u1 Z92 1)⟩,⟨Z719,Z2586,(R Z4025 u20 20),Z719⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z2924 57),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u36 Z1822 36),Z3384,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩,⟨⟨Z284,Z2351,Z3787,Z284⟩,⟨Z922,Z2682,(R Z4059 u27 27),Z922⟩,⟨Z1511,(R u57 Z3111 57),Z1511,Z1511⟩,⟨(R u101 Z1934 101),Z3495,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z459,Z2375,Z3866,Z459⟩,⟨(R u21 Z1083 21),Z2776,(R Z4121 u60 60),(R u21 Z1083 21)⟩,⟨Z1606,(R (R Z3234 u59 59) u64 64),Z1606,Z1606⟩,⟨(R u36 Z2028 36),Z3613,(R u36 Z2028 36),(R u36 Z2028 36)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2166 u105 105) u122 122),Z3684,(R u65 Z31 65)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z3958 u60 60),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1215,Z2859,Z1215,Z1215⟩,⟨Z1737,Z3318,Z1737,Z1737⟩⟩,⟨⟨(R u65 Z127 65),Z2332,Z3756,(R u65 Z127 65)⟩,⟨(R u79 Z773 79),(R (R Z2591 u113 113) u122 122),(R Z4032 u20 20),(R u79 Z773 79)⟩,⟨(R u92 Z1427 92),(R u57 Z2928 57),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R u36 Z1843 36) u44 44),Z3434,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩⟩,⟨⟨(R u79 Z331 79),Z2359,Z3813,(R u79 Z331 79)⟩,⟨Z967,(R u37 (R u21 Z2710 21) 37),(R Z4063 u27 27),Z967⟩,⟨Z1518,(R (R Z3179 u58 58) u64 64),Z1518,Z1518⟩,⟨(R u37 Z1970 37),Z3505,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u12 Z471 12),Z2387,Z3875,(R u12 Z471 12)⟩,⟨Z1129,Z2794,Z4142,Z1129⟩,⟨(R (R Z1630 u16 16) u64 64),Z3292,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2046,Z3617,Z2046,Z2046⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z2191 u44 44) u59 59),Z3712,(R u1 Z38 1)⟩,⟨(R u79 Z645 79),Z2485,(R Z3985 u27 27),(R u79 Z645 79)⟩,⟨Z1227,(R Z2884 u64 64),Z1227,Z1227⟩,⟨(R u36 Z1770 36),Z3325,(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z2341,Z3763,(R u36 (R u12 Z150 12) 36)⟩,⟨(R u79 Z812 79),(R Z2619 u59 59),(R Z4050 u27 27),(R u79 Z812 79)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R u123 (R u121 Z3028 121) 123),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3445,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u79 Z346 79),Z2367,Z3827,(R u79 Z346 79)⟩,⟨Z1038,Z2753,(R Z4076 u60 60),Z1038⟩,⟨Z1548,(R (R Z3205 u122 122) u125 125),Z1548,Z1548⟩,⟨(R u101 Z1986 101),Z3525,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z476,Z2399,Z3879,Z476⟩,⟨(R u21 Z1143 21),Z2803,(R Z4151 u60 60),(R u21 Z1143 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3296,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2053,Z3635,Z2053,Z2053⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2080 57),Z3658,(R (R u1 Z18 1) u5 5)⟩,⟨Z512,(R u79 Z2418 79),Z3884,Z512⟩,⟨Z1190,Z2823,Z4160,Z1190⟩,⟨Z1712,Z3303,Z1712,Z1712⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z2273 u76 76) u100 100),Z3719,(R u65 Z68 65)⟩,⟨(R Z694 u16 16),(R Z2562 u58 58),(R (R Z4018 u20 20) u27 27),(R Z694 u16 16)⟩,⟨Z1296,Z2910,Z1296,Z1296⟩,⟨Z1785,Z3337,Z1785,Z1785⟩⟩,⟨⟨Z179,Z2348,Z3780,Z179⟩,⟨Z901,(R u36 Z2653 36),(R Z4056 u27 27),Z901⟩,⟨Z1501,(R u123 (R u92 Z3085 92) 123),Z1501,Z1501⟩,⟨(R u37 Z1913 37),Z3458,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u1 Z417 1),Z2372,Z3835,(R u1 Z417 1)⟩,⟨(R u21 Z1077 21),Z2768,(R Z4097 u60 60),(R u21 Z1077 21)⟩,⟨(R u79 Z1596 79),Z3211,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2019,Z3566,Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2141 u44 44) u58 58),Z3668,(R u65 Z25 65)⟩,⟨(R u79 Z555 79),Z2435,(R Z3945 u27 27),(R u79 Z555 79)⟩,⟨Z1202,Z2841,(R Z4166 u60 60),Z1202⟩,⟨(R u36 Z1728 36),Z3312,(R u36 Z1728 36),(R u36 Z1728 36)⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z2325 u105 105) u125 125),Z3742,(R u1 Z99 1)⟩,⟨Z723,(R (R Z2588 u113 113) u122 122),(R Z4028 u20 20),Z723⟩,⟨(R (R Z1314 u28 28) u58 58),(R u57 Z2925 57),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u36 Z1825 36),Z3395,(R u36 Z1825 36),(R u36 Z1825 36)⟩⟩,⟨⟨Z287,Z2353,Z3789,Z287⟩,⟨Z925,Z2686,(R Z4060 u27 27),Z925⟩,⟨Z1512,(R u57 Z3117 57),Z1512,Z1512⟩,⟨(R u101 Z1937 101),Z3496,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u12 Z460 12),Z2382,Z3868,(R u12 Z460 12)⟩,⟨(R u85 Z1109 85),Z2778,(R Z4130 u60 60),(R u85 Z1109 85)⟩,⟨Z1608,(R (R Z3236 u59 59) u64 64),Z1608,Z1608⟩,⟨(R u36 Z2029 36),Z3614,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2169 u122 122),Z3707,(R u65 Z32 65)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z2482,Z3960,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1218,Z2863,Z1218,Z1218⟩,⟨Z1758,Z3319,Z1758,Z1758⟩⟩,⟨⟨(R u65 Z129 65),Z2333,Z3758,(R u65 Z129 65)⟩,⟨(R u79 Z775 79),(R Z2615 u59 59),(R Z4033 u20 20),(R u79 Z775 79)⟩,⟨(R u92 Z1429 92),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u37 Z1873 37),Z3436,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨(R u79 Z334 79),Z2361,Z3816,(R u79 Z334 79)⟩,⟨Z968,(R u37 (R u21 Z2719 21) 37),(R Z4064 u27 27),Z968⟩,⟨Z1519,(R (R Z3180 u58 58) u64 64),Z1519,Z1519⟩,⟨(R u37 Z1971 37),Z3517,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u12 Z472 12),Z2388,Z3876,(R u12 Z472 12)⟩,⟨(R u21 Z1131 21),Z2796,(R Z4145 u60 60),(R u21 Z1131 21)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z3293,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2047,Z3618,Z2047,Z2047⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2193 u44 44) u59 59),Z3713,(R u1 Z39 1)⟩,⟨(R u79 Z647 79),Z2486,(R Z3986 u27 27),(R u79 Z647 79)⟩,⟨(R u57 Z1242 57),Z2893,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z1773 36),Z3327,(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨(R u12 Z152 12),Z2343,Z3764,(R u12 Z152 12)⟩,⟨Z818,(R Z2643 u113 113),(R Z4051 u27 27),Z818⟩,⟨(R u21 Z1461 21),(R u123 (R u121 Z3029 121) 123),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z1905,Z3447,Z1905,Z1905⟩⟩,⟨⟨(R Z374 u16 16),Z2368,Z3828,(R Z374 u16 16)⟩,⟨(R u21 Z1044 21),Z2764,Z4077,(R u21 Z1044 21)⟩,⟨Z1553,(R (R Z3206 u122 122) u125 125),Z1553,Z1553⟩,⟨(R u101 Z2000 101),Z3543,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨Z478,Z2411,Z3880,Z478⟩,⟨Z1154,Z2806,Z4153,Z1154⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3297,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2057,Z3652,Z2057,Z2057⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2117,Z3661,(R u65 Z19 65)⟩,⟨(R u12 Z516 12),(R u79 Z2424 79),Z3886,(R u12 Z516 12)⟩,⟨Z1191,Z2824,(R Z4162 u60 60),Z1191⟩,⟨(R u36 Z1723 36),Z3304,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z2274 u76 76) u100 100),Z3721,(R u65 Z70 65)⟩,⟨(R Z697 u16 16),(R Z2563 u58 58),(R Z4019 u20 20),(R Z697 u16 16)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2911,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R Z1812 u100 100),Z3339,(R Z1812 u100 100),(R Z1812 u100 100)⟩⟩,⟨⟨Z247,Z2349,Z3784,Z247⟩,⟨Z903,(R u36 Z2659 36),(R Z4057 u27 27),Z903⟩,⟨Z1504,(R u123 (R u92 Z3088 92) 123),Z1504,Z1504⟩,⟨(R u101 Z1932 101),Z3488,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u65 Z437 65),Z2373,Z3854,(R u65 Z437 65)⟩,⟨(R u21 Z1080 21),Z2770,(R Z4098 u60 60),(R u21 Z1080 21)⟩,⟨(R u79 Z1598 79),(R (R Z3232 u59 59) u64 64),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u36 Z2023 36),Z3569,(R u36 Z2023 36),(R u36 Z2023 36)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2142 u58 58),Z3670,(R u65 Z26 65)⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3954,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1205 u20 20),Z2842,Z4167,(R Z1205 u20 20)⟩,⟨Z1729,Z3315,Z1729,Z1729⟩⟩,⟨⟨(R u1 Z102 1),Z2329,Z3746,(R u1 Z102 1)⟩,⟨(R u79 Z771 79),(R (R Z2589 u113 113) u122 122),(R Z4029 u20 20),(R u79 Z771 79)⟩,⟨(R u92 Z1422 92),(R u57 Z2926 57),(R u92 Z1422 92),(R u92 Z1422 92)⟩,⟨(R (R u36 Z1839 36) u44 44),Z3432,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩⟩,⟨⟨Z288,Z2356,Z3791,Z288⟩,⟨(R (R Z957 u20 20) u27 27),Z2688,(R Z4061 u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1513,(R u57 Z3118 57),Z1513,Z1513⟩,⟨(R u37 Z1959 37),Z3500,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R u12 Z462 12),Z2383,Z3873,(R u12 Z462 12)⟩,⟨(R u85 Z1111 85),Z2790,Z4134,(R u85 Z1111 85)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z3261 u125 125),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u36 Z2030 36),Z3615,(R u36 Z2030 36),(R u36 Z2030 36)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2170,Z3708,(R (R u65 Z34 65) u69 69)⟩,⟨Z618,Z2483,(R Z3981 u20 20),Z618⟩,⟨Z1220,(R Z2880 u64 64),Z1220,Z1220⟩,⟨(R Z1760 u100 100),Z3321,(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩,⟨⟨Z139,Z2335,Z3759,Z139⟩,⟨(R u79 Z805 79),(R Z2616 u59 59),(R Z4034 u27 27),(R u79 Z805 79)⟩,⟨(R u92 Z1435 92),(R u123 (R u121 Z3026 121) 123),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3437,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u79 Z335 79),Z2362,Z3823,(R u79 Z335 79)⟩,⟨Z971,(R u101 (R u85 Z2736 85) 101),Z4072,Z971⟩,⟨Z1536,(R (R Z3181 u58 58) u64 64),Z1536,Z1536⟩,⟨(R u37 Z1974 37),Z3521,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R u12 Z473 12),Z2390,Z3877,(R u12 Z473 12)⟩,⟨(R u21 Z1133 21),Z2797,Z4148,(R u21 Z1133 21)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z3294,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2051,Z3619,Z2051,Z2051⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z2194 u44 44) u59 59),Z3715,(R u1 Z41 1)⟩,⟨(R u79 Z648 79),Z2487,(R Z4011 u60 60),(R u79 Z648 79)⟩,⟨(R u57 Z1245 57),Z2906,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u36 Z1774 36),Z3328,(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z2344,Z3775,(R u36 (R u12 Z156 12) 36)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2647,(R Z4052 u27 27),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1481 85),(R u123 (R u121 Z3038 121) 123),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u37 Z1907 37),Z3452,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R Z379 u16 16),Z2369,Z3829,(R Z379 u16 16)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2765,Z4078,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1557,(R (R Z3207 u122 122) u125 125),Z1557,Z1557⟩,⟨Z2011,Z3546,Z2011,Z2011⟩⟩,⟨⟨Z492,(R u79 Z2412 79),Z3881,Z492⟩,⟨(R u85 Z1168 85),Z2811,Z4154,(R u85 Z1168 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3298,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2060 u100 100),Z3653,(R Z2060 u100 100),(R Z2060 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2138 u44 44) u58 58),Z3665,(R u65 Z22 65)⟩,⟨(R u12 Z521 12),(R u79 Z2428 79),(R Z3902 u27 27),(R u12 Z521 12)⟩,⟨Z1196,Z2838,Z4164,Z1196⟩,⟨(R u36 Z1726 36),Z3306,(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨Z87,(R u37 Z2278 37),Z3722,Z87⟩,⟨Z709,(R Z2565 u58 58),(R Z4021 u20 20),Z709⟩,⟨(R (R Z1311 u28 28) u58 58),(R u57 Z2923 57),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R Z1813 u100 100),Z3341,(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩,⟨⟨Z262,Z2350,Z3786,Z262⟩,⟨(R Z906 u20 20),Z2680,(R Z4058 u27 27),(R Z906 u20 20)⟩,⟨Z1507,(R u57 Z3106 57),Z1507,Z1507⟩,⟨(R u101 Z1933 101),Z3491,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z2374,Z3861,(R (R Z455 u89 89) u105 105)⟩,⟨(R u21 Z1082 21),Z2771,Z4101,(R u21 Z1082 21)⟩,⟨(R u79 Z1599 79),(R (R Z3233 u59 59) u64 64),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2025,Z3570,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z2164 u105 105) u122 122),Z3680,(R u65 Z27 65)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3957,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z1214,Z2858,Z1214,Z1214⟩,⟨Z1732,Z3317,Z1732,Z1732⟩⟩,⟨⟨(R u1 Z103 1),Z2330,Z3749,(R u1 Z103 1)⟩,⟨(R u79 Z772 79),(R Z2590 u113 113),(R (R Z4031 u20 20) u60 60),(R u79 Z772 79)⟩,⟨(R u92 Z1425 92),(R u57 Z2927 57),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R (R u36 Z1842 36) u44 44),Z3433,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z2358,Z3810,(R (R Z326 u5 5) u15 15)⟩,⟨(R (R Z960 u20 20) u27 27),Z2691,(R (R Z4062 u27 27) u60 60),(R (R Z960 u20 20) u27 27)⟩,⟨Z1515,Z3158,Z1515,Z1515⟩,⟨(R u37 Z1961 37),Z3501,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u12 Z470 12),Z2385,Z3874,(R u12 Z470 12)⟩,⟨Z1128,Z2793,(R Z4138 u60 60),Z1128⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z3291,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2045,Z3616,Z2045,Z2045⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2188,Z3710,(R u1 Z36 1)⟩,⟨(R (R Z644 u5 5) u15 15),Z2484,(R Z3982 u20 20),(R (R Z644 u5 5) u15 15)⟩,⟨Z1221,(R Z2881 u64 64),Z1221,Z1221⟩,⟨(R Z1761 u100 100),Z3322,(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩,⟨⟨Z141,Z2340,Z3760,Z141⟩,⟨(R u79 Z807 79),(R Z2618 u59 59),(R Z4047 u60 60),(R u79 Z807 79)⟩,⟨(R u92 Z1438 92),(R u123 (R u121 Z3027 121) 123),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u101 Z1889 101),Z3439,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u79 Z343 79),Z2366,Z3826,(R u79 Z343 79)⟩,⟨(R u92 Z1029 92),(R u101 (R u85 Z2742 85) 101),Z4075,(R u92 Z1029 92)⟩,⟨Z1546,(R Z3183 u58 58),Z1546,Z1546⟩,⟨Z1983,Z3524,Z1983,Z1983⟩⟩,⟨⟨(R u12 Z475 12),Z2394,Z3878,(R u12 Z475 12)⟩,⟨(R u21 Z1142 21),Z2802,Z4150,(R u21 Z1142 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3295,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2052,Z3620,Z2052,Z2052⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z2195 u44 44) u59 59),Z3716,(R u1 Z43 1)⟩,⟨Z671,(R u57 Z2490 57),(R Z4012 u60 60),Z671⟩,⟨Z1288,Z2908,Z1288,Z1288⟩,⟨Z1782,Z3331,Z1782,Z1782⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z2346,Z3776,(R u36 (R u12 Z159 12) 36)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2648,(R Z4054 u27 27),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u123 (R u121 Z3040 121) 123),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u37 Z1910 37),Z3454,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z404,Z2370,Z3830,Z404⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2766,Z4089,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1562,(R (R Z3209 u122 122) u125 125),Z1562,Z1562⟩,⟨(R u36 Z2016 36),Z3563,(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩,⟨⟨Z503,Z2416,Z3882,Z503⟩,⟨(R u85 Z1171 85),Z2814,(R Z4156 u60 60),(R u85 Z1171 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3301,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2067 57),Z3654,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2601279 ok2601279)

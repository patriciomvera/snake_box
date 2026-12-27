import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2601279 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288702993) (lf 68725718556749) (lf 141304359002337)) (node (lf 42333143965709) (lf 12819292335) (lf 8634112179769926238370) (lf 3211569)) (node (lf 12282159251) (lf 1679555) (lf 69826572574767) (lf 3424615)) (node (lf 8412490009117514285188) (lf 5704933395) (lf 16712114389) (lf 1597603))) (node (node (lf 1409359877) (lf 6863008549520194945170) (lf 1135028616763703500) (lf 3252619)) (node (lf 97317584773257) (lf 1630403) (lf 61029808365639) (lf 3547567)) (node (lf 10268893321) (lf 14027432133) (lf 62129856946225) (lf 3424627)) (node (lf 11879653543) (lf 121510330671253) (lf 16577650871) (lf 1376363))) (node (node (lf 7231862348606289805445) (lf 9076653868811560468630) (lf 140202833862863) (lf 3391763)) (node (lf 12013723795) (lf 125907840311429) (lf 909419) (lf 3293521)) (node (lf 1318945) (lf 7449862223) (lf 132507057660081) (lf 3473791)) (node (lf 1417261) (lf 999917328870719638) (lf 2072701) (lf 15033876576))) (node (node (lf 1122313) (lf 12685107355) (lf 1585320401457250336) (lf 3490077)) (node (lf 117108257235091) (lf 8486466157489704943750) (lf 110016824868412175078228012) (lf 3318163)) (node (lf 1351843) (lf 12396644407632502292496) (lf 2007267) (lf 117657945423896)) (node (lf 3288719399) (lf 14698569883) (lf 1720444884832075838) (lf 16644751446)))) (node (node (node (lf 1106053) (lf 97318524493969) (lf 105181121531399715726983244) (lf 141304224751857)) (node (lf 112159850864772) (lf 4228259873) (lf 59930162274341) (lf 3473717)) (node (lf 14429642887) (lf 1925327) (lf 140203907735783) (lf 3211631)) (node (lf 1324114368157466630) (lf 14698586323) (lf 16443547861) (lf 16107462768))) (node (node (lf 4630618117) (lf 169328347856932) (lf 69825498701915) (lf 3326211)) (node (lf 7674638256168252850312) (lf 55531042086981) (lf 13208364209916567142438) (lf 3211591)) (node (lf 14698111123) (lf 15906480325) (lf 62129722499121) (lf 3219847)) (node (lf 11879653513) (lf 1098995421161226388) (lf 8523849851) (lf 16912810108))) (node (node (lf 4764917767) (lf 16711606441) (lf 14967070935) (lf 3375385)) (node (lf 1220629) (lf 56630687948871) (lf 1958123) (lf 3424597)) (node (lf 53328528777233) (lf 16040730831) (lf 1085498367919390896) (lf 11275468816)) (node (lf 7315234853) (lf 1794139) (lf 208915598770268) (lf 1925302))) (node (node (lf 9731907719) (lf 139100906021045) (lf 141302345490641) (lf 3326245)) (node (lf 117110136283269) (lf 14027366537) (lf 139104396091597) (lf 3473761)) (node (lf 1351717) (lf 14027448465) (lf 2023651) (lf 1376284)) (node (lf 7449468967) (lf 53332555817045) (lf 141304358985951) (lf 16108052592)))) (node (node (node (lf 1204359) (lf 1466419) (lf 139103322218715) (lf 1157564759124410608)) (node (lf 11745239183) (lf 175926021586976) (lf 130307497435301) (lf 3277119)) (node (lf 1253401) (lf 5436448837) (lf 140203907735727) (lf 3408241)) (node (lf 127004935774343) (lf 14698569875) (lf 16712130791) (lf 1491112))) (node (node (lf 11074084997) (lf 12148170901) (lf 69825364451415) (lf 3514795)) (node (lf 5570224147) (lf 11953940561512599404548) (lf 1108016365720846534) (lf 3162443)) (node (lf 10478164982626875768844) (lf 15906480269) (lf 13577312605488510795824) (lf 3441021)) (node (lf 10994736881380318609442) (lf 52232641372183) (lf 8523833403) (lf 117659824472116))) (node (node (lf 11208302727) (lf 16711590041) (lf 17114587351) (lf 3490073)) (node (lf 29139004497941) (lf 14430101703) (lf 68727060930661) (lf 3408215)) (node (lf 6509830169) (lf 16040845519) (lf 1007699) (lf 16644177936)) (node (lf 11879686285) (lf 6241869851) (lf 9445872513900345131228) (lf 17047142526))) (node (node (lf 9731907717) (lf 138551150149804) (lf 1153045214564941984) (lf 3326247)) (node (lf 1237015) (lf 13289160840) (lf 139104127590573) (lf 3228003)) (node (lf 10773348923200854310916) (lf 14027432081) (lf 2056403) (lf 16107044892)) (node (lf 16040468655) (lf 51133398294557) (lf 9445881521099734106334) (lf 17046683755)))) (node (node (node (lf 1597587) (lf 12148170899) (lf 139103322218701) (lf 3162371)) (node (lf 26939175837705) (lf 581699) (lf 1099004218327990436) (lf 3440961)) (node (lf 1261025489527685128) (lf 6241755205) (lf 8855513644349823500462) (lf 3506545)) (node (lf 6715398561535624495238) (lf 1531274456545771540) (lf 17114783959) (lf 14362673238))) (node (node (lf 13221601413) (lf 12282388647) (lf 15101321435) (lf 3293449)) (node (lf 10403094675) (lf 15369674949) (lf 1108016365720617126) (lf 3293515)) (node (lf 999887088542466190) (lf 7449747535) (lf 132507192107217) (lf 3359103)) (node (lf 1532079) (lf 1540282755446259734) (lf 17114816731) (lf 1491011))) (node (node (lf 11208417415) (lf 136351522816152) (lf 53332690051153) (lf 3293467)) (node (lf 46732801155093) (lf 14430036103) (lf 68727060930605) (lf 3539287)) (node (lf 123156108083344) (lf 62128917192781) (lf 679987) (lf 98966247473176)) (node (lf 15906218149) (lf 16846135515) (lf 9335178535360133824700) (lf 2031811))) (node (node (lf 11342651529) (lf 1432213954964701230) (lf 1859683) (lf 3309867)) (node (lf 1252047976952643590) (lf 745549) (lf 1957999) (lf 3506533)) (node (lf 125905424130181) (lf 16174948497) (lf 1728691) (lf 1376419)) (node (lf 16040452239) (lf 53332555767837) (lf 9445881518900173848766) (lf 16040452239))))) (node (node (node (node (lf 155653) (lf 7583703085) (lf 51132995575837) (lf 141304358969585)) (node (lf 24740957888517) (lf 140200551833775) (lf 1876069) (lf 3375413)) (node (lf 14429642899) (lf 1794253) (lf 69826438291535) (lf 3506535)) (node (lf 8412526037914533249156) (lf 6107619411) (lf 16712114357) (lf 14228414548))) (node (node (lf 2483101701) (lf 1482805) (lf 1135030266232471756) (lf 3260675)) (node (lf 7674566190327676371080) (lf 1728707) (lf 13208364209916567371846) (lf 3178821)) (node (lf 10805780629) (lf 14832771277) (lf 62129856913457) (lf 3252619)) (node (lf 11342766217) (lf 1098999269653364932) (lf 17249018101) (lf 1925288))) (node (node (lf 1543577607) (lf 12282405033) (lf 15101321423) (lf 3211543)) (node (lf 14161207443) (lf 125908377182341) (lf 876643) (lf 3342673)) (node (lf 2214830105) (lf 6375989263) (lf 141303419117745) (lf 3506559)) (node (lf 3288703013) (lf 1108007568553951382) (lf 1711436586065690716) (lf 15302312036))) (node (node (lf 13745036271623) (lf 12550824091) (lf 1585320401323032608) (lf 3522845)) (node (lf 117110136283283) (lf 14027382981) (lf 139104396091621) (lf 3375457)) (node (lf 1368227) (lf 12396716465226540220432) (lf 2007251) (lf 126454038577176)) (node (lf 4228259887) (lf 16846119067) (lf 1720444884831944766) (lf 16644833376)))) (node (node (node (lf 1204357) (lf 132503030849705) (lf 105181121531399715726917660) (lf 141304224751841)) (node (lf 112161729937549) (lf 175926021586976) (lf 13134568226422340206660) (lf 3506485)) (node (lf 14429905047) (lf 1794243) (lf 132507192058063) (lf 3285391)) (node (lf 100617059377319) (lf 14295916691) (lf 16443547829) (lf 2031651))) (node (node (lf 4630683653) (lf 169328347856916) (lf 53332690001999) (lf 3350935)) (node (lf 7674638256168252833928) (lf 46734412128261) (lf 13208364209366475784230) (lf 3227975)) (node (lf 14698373275) (lf 13758931085) (lf 62129454063665) (lf 3375485)) (node (lf 792726454291169416) (lf 9003002017000365523092) (lf 8389615707) (lf 17047027838))) (node (node (lf 4765048839) (lf 16711606425) (lf 17114587355) (lf 3408153)) (node (lf 15944596496403) (lf 56630687883271) (lf 1925347) (lf 3490133)) (node (lf 6509830173) (lf 14966972615) (lf 1153054011731607728) (lf 12214992912)) (node (lf 11068532859376786243596) (lf 6376104027) (lf 141304224768237) (lf 16107618416))) (node (node (lf 10268778631) (lf 103916332548268) (lf 141302345474209) (lf 3211559)) (node (lf 810731505810817156) (lf 13960265924) (lf 139104396091565) (lf 3490145)) (node (lf 29140078338053) (lf 132506252353743) (lf 2023635) (lf 12080021532)) (node (lf 7449600047) (lf 68725987057755) (lf 141304358953199) (lf 2031723)))) (node (node (node (lf 1335431) (lf 3959857203) (lf 139103053766869) (lf 1157564759124345056)) (node (lf 13892722831) (lf 175926021586976) (lf 1099008066820260036) (lf 3350935)) (node (lf 10330320810210796666888) (lf 6241787981) (lf 140203773452495) (lf 3441009)) (node (lf 127005875364007) (lf 8043744303020015894674) (lf 16712130775) (lf 1376323))) (node (node (lf 13221568645) (lf 12685058213) (lf 69825364418639) (lf 3547567)) (node (lf 3422773267) (lf 14295867589) (lf 1108016365720846502) (lf 3195211)) (node (lf 10805797015) (lf 1695823) (lf 13577312605488242360368) (lf 3473789)) (node (lf 1433773) (lf 1540282755446358086) (lf 17114833147) (lf 16644472884))) (node (node (lf 13355786375) (lf 16711491737) (lf 17114587343) (lf 3522841)) (node (lf 46731190542357) (lf 15503843527) (lf 62129722662989) (lf 3424599)) (node (lf 6509830161) (lf 16040714383) (lf 1007667) (lf 10200776728)) (node (lf 15906250925) (lf 6376087635) (lf 9445872513900345131196) (lf 14228676692))) (node (node (lf 10268778629) (lf 1564735) (lf 9445746397716005126304) (lf 3195179)) (node (lf 47830433718291) (lf 13960265864) (lf 8855504637150434525356) (lf 3391845)) (node (lf 95119098552453) (lf 132506252353741) (lf 2056371) (lf 2031644)) (node (lf 11745419407) (lf 68725718605853) (lf 9445881521099734106302) (lf 16644964464)))) (node (node (node (lf 873787397950718084) (lf 12550856883) (lf 139103053717709) (lf 3187075)) (node (lf 44532435656713) (lf 680003) (lf 9003074083391570215076) (lf 3473729)) (node (lf 1261025489527668744) (lf 7315497029) (lf 9372026984762365821102) (lf 3539313)) (node (lf 8486322024707362447522) (lf 1531270608053633044) (lf 17114783927) (lf 15033761888))) (node (node (lf 11074183301) (lf 12282388631) (lf 123710025162959) (lf 3178765)) (node (lf 12013707411) (lf 14295801989) (lf 9076870067985174806694) (lf 3342667)) (node (lf 999903581619568790) (lf 6375989319) (lf 141303419363537) (lf 3383707)) (node (lf 1925295) (lf 118211661586583) (lf 17114816699) (lf 1597622))) (node (node (lf 13355901063) (lf 4228341787) (lf 1585320401457348688) (lf 3326235)) (node (lf 46731190509573) (lf 15503777927) (lf 68726792429645) (lf 3277149)) (node (lf 303139) (lf 53331750395921) (lf 1666398938913718322) (lf 12215058456)) (node (lf 15906349229) (lf 14832853147) (lf 9445872510601273245884) (lf 15772319828))) (node (node (lf 6198790635083801870468) (lf 12819325111) (lf 6913040483) (lf 3326251)) (node (lf 14429659287) (lf 745551) (lf 69826572574823) (lf 3539301)) (node (lf 125906229502117) (lf 1728595) (lf 9224480056518695862450) (lf 12080930868)) (node (lf 1450033) (lf 68725987057741) (lf 9408965512754617893054) (lf 1450033))))) (node (node (node (node (lf 155655) (lf 7583703057) (lf 68725718556701) (lf 141304358969569)) (node (lf 42333143932933) (lf 17114325175) (lf 55531981545509) (lf 3391797)) (node (lf 118209782145171) (lf 1695939) (lf 69826438291503) (lf 3539303)) (node (lf 1368103) (lf 5839151123) (lf 16980549861) (lf 14362632278))) (node (node (lf 4630585349) (lf 29140480991253) (lf 1826911) (lf 3293443)) (node (lf 7674638247921714299016) (lf 1859779) (lf 13208364209916567371814) (lf 3227973)) (node (lf 1269787) (lf 15906513101) (lf 62129856716849) (lf 3449251)) (node (lf 97318121808009) (lf 990909030104334484) (lf 140754200477940) (lf 16107503728))) (node (node (lf 4764803079) (lf 16711606453) (lf 17114603743) (lf 3277079)) (node (lf 14161240211) (lf 8412670172895966150788) (lf 1007723) (lf 3375445)) (node (lf 53328528777241) (lf 14027448519) (lf 1153054011731837136) (lf 3539327)) (node (lf 7315267629) (lf 1108003719927611542) (lf 208915598884972) (lf 15436529766))) (node (node (lf 13745036271621) (lf 16845856923) (lf 141302345490653) (lf 3178789)) (node (lf 117108257235077) (lf 13356277897) (lf 132507057823949) (lf 3408225)) (node (lf 1466531) (lf 15101206735) (lf 2007219) (lf 16644243480)) (node (lf 7449485359) (lf 9224371956933029675162) (lf 1720444884026638398) (lf 16644866148)))) (node (node (node (lf 1335429) (lf 97318390276241) (lf 105181121517887267174711324) (lf 141304224686305)) (node (lf 112161729912964) (lf 21475344432) (lf 13134568226422340206628) (lf 3522869)) (node (lf 118209782145159) (lf 1053962173398220994) (lf 132507192058031) (lf 3342703)) (node (lf 127005338443943) (lf 14698602707) (lf 16443416757) (lf 2031779))) (node (node (lf 4630814725) (lf 1387137825643986964) (lf 69825498701911) (lf 3416479)) (node (lf 1543675923) (lf 55531042021381) (lf 127008828350631) (lf 3293511)) (node (lf 10477894764999764770828) (lf 15906611405) (lf 13577312605488510992464) (lf 3391869)) (node (lf 483373) (lf 1098999269653250196) (lf 8389615675) (lf 12215287860))) (node (node (lf 9597689991) (lf 12148088985) (lf 140202699579599) (lf 3424537)) (node (lf 29138736029715) (lf 12027664488512300269574) (lf 2056427) (lf 3539285)) (node (lf 2214797329) (lf 16040714439) (lf 1153054011597390000) (lf 13087408144)) (node (lf 11879686309) (lf 6241869907) (lf 141304224768221) (lf 2031798))) (node (node (lf 11342520455) (lf 138551150198964) (lf 1153045214564942032) (lf 3227943)) (node (lf 954862087250813074) (lf 114362498449544) (lf 132507057627309) (lf 3514795)) (node (lf 55528894341157) (lf 15101206733) (lf 2023603) (lf 1490972)) (node (lf 91277957943850287122137102) (lf 53332555816989) (lf 141304358887647) (lf 2031851)))) (node (node (node (lf 1597575) (lf 3557187603) (lf 123709890928845) (lf 1157564758855909600)) (node (lf 927837190414786694) (lf 21475229728) (lf 1099008066820260004) (lf 3375425)) (node (lf 1261025489527685140) (lf 7315529805) (lf 140203773452463) (lf 3457393)) (node (lf 127005338427527) (lf 1744981) (lf 16712130743) (lf 1597608))) (node (node (lf 10000375941) (lf 12148056213) (lf 123710025195735) (lf 3383707)) (node (lf 82814444134824463330082835) (lf 15369609413) (lf 1071983720075411622) (lf 3244363)) (node (lf 12819112087) (lf 5436465223) (lf 13577312604388730732592) (lf 3506557)) (node (lf 1532077) (lf 1540282755446358038) (lf 16980599003) (lf 138550545711156))) (node (node (lf 11208351879) (lf 100067639099544) (lf 9371954918371161194702) (lf 3162395)) (node (lf 29138736029701) (lf 13893165191) (lf 62129722662957) (lf 3473751)) (node (lf 15100813465) (lf 1712209) (lf 811091) (lf 10939990040)) (node (lf 12684992677) (lf 6376087579) (lf 9445872513900345000124) (lf 16107724912))) (node (node (lf 11342520453) (lf 8523341883) (lf 1153045214564843680) (lf 3244331)) (node (lf 47830433718279) (lf 13960249480) (lf 9298240007368015970476) (lf 3424613)) (node (lf 125905692598437) (lf 16175079633) (lf 1859795) (lf 17046683676)) (node (lf 16040452263) (lf 53332555767885) (lf 9445881521099733975230) (lf 16913465468)))) (node (node (node (lf 1089541) (lf 12282388627) (lf 1135030266232520916) (lf 3195139)) (node (lf 44533509398537) (lf 811075) (lf 1099008066820014244) (lf 3506497)) (node (lf 84122774184073) (lf 5167947789) (lf 9372022478413690945710) (lf 3359091)) (node (lf 8486285992611741450374) (lf 12544200348022960848916) (lf 16577781975) (lf 15302197348))) (node (node (lf 13221666949) (lf 12819292327) (lf 140202833862871) (lf 3293453)) (node (lf 14161191059) (lf 15369543813) (lf 62129454243941) (lf 3178833)) (node (lf 999903581619536014) (lf 7449731143) (lf 141303419347153) (lf 3408255)) (node (lf 1925307) (lf 122609976533143) (lf 16846119099) (lf 14228570196))) (node (node (lf 13356032135) (lf 12819341499) (lf 1585320401457348640) (lf 3391773)) (node (lf 46732801187861) (lf 127008023109831) (lf 68726792429613) (lf 3293533)) (node (lf 319523) (lf 62127843418129) (lf 2023669) (lf 10201096216)) (node (lf 15906218125) (lf 16846151899) (lf 2089087) (lf 16644735060))) (node (node (lf 1155085) (lf 140200551866551) (lf 106993846205060452603936802) (lf 3440941)) (node (lf 118207768879239) (lf 12175328519692063703106) (lf 62129856897103) (lf 3359079)) (node (lf 125906229436549) (lf 5839167571) (lf 16980582645) (lf 1490979)) (node (lf 3288719377) (lf 53332555702301) (lf 141304359002361) (lf 3288719377))))) (node (node (node (node (lf 9518817198302440767492) (lf 11216124826914795126800) (lf 68725718491165) (lf 141304358904033)) (node (lf 9887797121270329483268) (lf 17114325167) (lf 57731139018789) (lf 3424565)) (node (lf 12282159239) (lf 1794255) (lf 110620845065368920025317422) (lf 3309933)) (node (lf 1324083581831888902) (lf 14430150867) (lf 16980549845) (lf 1925283))) (node (node (lf 2483134469) (lf 1387137825643986964) (lf 53332690034775) (lf 3318163)) (node (lf 7674638256168252850316) (lf 1613893) (lf 13208337187768711561254) (lf 3342661)) (node (lf 1270064576834265106) (lf 14832738501) (lf 62129722695729) (lf 3187075)) (node (lf 11342749833) (lf 1098999269653364884) (lf 2056315) (lf 2031784))) (node (node (lf 2617434119) (lf 12282306713) (lf 140202699612375) (lf 3293463)) (node (lf 7748434236364146507923) (lf 1630279) (lf 1941739) (lf 3391829)) (node (lf 2214830097) (lf 14966989007) (lf 1153054011731837104) (lf 10939924496)) (node (lf 3020201997) (lf 1108007568553853078) (lf 208915598884956) (lf 1491051))) (node (node (lf 1188959098322862084) (lf 9224227824150620029082) (lf 123710025212065) (lf 3227941)) (node (lf 117110136316053) (lf 14027382921) (lf 132507057823917) (lf 3440993)) (node (lf 1859747) (lf 16174948559) (lf 2056439) (lf 139648178307096)) (node (lf 4228243495) (lf 1810525) (lf 141304358985967) (lf 16644882534)))) (node (node (node (lf 1597573) (lf 132503030833321) (lf 123709890978005) (lf 141303956250849)) (node (lf 9731956871) (lf 21475344416) (lf 13134550210374361710628) (lf 3211583)) (node (lf 7896026202252887867526) (lf 1679437) (lf 140203907735759) (lf 3375473)) (node (lf 127005875314855) (lf 14430134419) (lf 17114800375) (lf 12080971828))) (node (node (lf 10000343173) (lf 169328347742228) (lf 69825498701903) (lf 3449251)) (node (lf 1812127763) (lf 11953868503918561476612) (lf 131407143297191) (lf 3342663)) (node (lf 10478164982626875818004) (lf 14832738445) (lf 13577312605488510992432) (lf 3416479)) (node (lf 876591) (lf 1761367) (lf 8523833435) (lf 13087703092))) (node (node (lf 10134560903) (lf 16711590057) (lf 14967038159) (lf 3473689)) (node (lf 46730922074131) (lf 12027736546106338197510) (lf 1941613) (lf 3359063)) (node (lf 53328528744465) (lf 13893165199) (lf 1007715) (lf 126453501706256)) (node (lf 12685025453) (lf 8255152219) (lf 141304224653533) (lf 16912924796))) (node (node (lf 92918464454789) (lf 138551150198956) (lf 1013431976714698912) (lf 3309863)) (node (lf 954862087250813060) (lf 114362498449544) (lf 139104127590605) (lf 3539297)) (node (lf 55528894275589) (lf 16174948557) (lf 2056419) (lf 14227767324)) (node (lf 11879702695) (lf 68725718605909) (lf 140204578824383) (lf 16912449643)))) (node (node (node (lf 1335443) (lf 12282405043) (lf 139103322218709) (lf 1157563659344281824)) (node (lf 1187857) (lf 565315) (lf 1062975421309026468) (lf 3408193)) (node (lf 1261021641035644936) (lf 5436448781) (lf 9372026984762366017742) (lf 3482023)) (node (lf 127005875298439) (lf 1531274456545771588) (lf 17114783975) (lf 14228455508))) (node (node (lf 11074117765) (lf 9002857884217955877012) (lf 140202833862875) (lf 3178761)) (node (lf 10134659219) (lf 13758931077) (lf 1108012517094375590) (lf 3260747)) (node (lf 14966595735) (lf 6376005711) (lf 141303419363565) (lf 3539325)) (node (lf 1433763) (lf 1540278906820018198) (lf 16980598971) (lf 139650057355316))) (node (node (lf 13355835527) (lf 136351657132184) (lf 1843297) (lf 3244315)) (node (lf 46730922074117) (lf 15503909063) (lf 68727060930637) (lf 3490135)) (node (lf 15100813457) (lf 62128917192783) (lf 811059) (lf 11275534360)) (node (lf 11611185293) (lf 14967087323) (lf 9445872513899808129212) (lf 2031683))) (node (node (lf 11342585993) (lf 8523341871) (lf 1153045214430625952) (lf 3260715)) (node (lf 1252013892092182534) (lf 647245) (lf 9298226494919463764140) (lf 3457381)) (node (lf 125906229469349) (lf 15101206673) (lf 1859763) (lf 1376291)) (node (lf 16040583343) (lf 68725987057749) (lf 9445881521099197104318) (lf 17047683198)))) (node (node (node (lf 872488965) (lf 12550824083) (lf 1135030266232520908) (lf 3227907)) (node (lf 82209907429036952849072136) (lf 1614019) (lf 1892455) (lf 3522881)) (node (lf 10805780631) (lf 7315628109) (lf 1974385) (lf 3391859)) (node (lf 11342766245) (lf 1531274456545656852) (lf 16577781943) (lf 15436415078))) (node (node (lf 13221798021) (lf 12282290327) (lf 15101321431) (lf 3457297)) (node (lf 10403111059) (lf 125908377247941) (lf 893035) (lf 3211601)) (node (lf 999903581216882830) (lf 5302181903) (lf 141303419347121) (lf 3441023)) (node (lf 1053944579064430754) (lf 1108007568553951430) (lf 9372081034554964132026) (lf 14362787926))) (node (node (lf 7305658333200028598407) (lf 12685107379) (lf 12986944728738600452128) (lf 3440925)) (node (lf 46732801122309) (lf 127008023044231) (lf 110016382146554406048989228) (lf 3342685)) (node (lf 811043) (lf 62128917192721) (lf 2056437) (lf 13087473688)) (node (lf 8707709976289488437388) (lf 14967070875) (lf 1720444884832075870) (lf 123159664394326))) (node (node (lf 15944059559941) (lf 17114325179) (lf 15504023779) (lf 3522863)) (node (lf 118209782161559) (lf 1695949) (lf 69826572574799) (lf 3408231)) (node (lf 6641602578041397330052) (lf 6107603027) (lf 16712114405) (lf 1491107)) (node (lf 7583703087) (lf 68725987057693) (lf 141304359002353) (lf 7583703087))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fe6164842b0765 0x1b9e32687250dcd 0xed23fdc5a90bc5 0x15442f147fd86fa) (w 0x1bce39786f28fff 0x1b3c1dc48018e22 0x175a401c6490c6a 0x8aa2ebc5db0abe)) (q (w 0x11341df45db81b2 0x1cec36748058b32 0x2026397872c900f 0x11742e1880b8dca) (w 0x125c2b0849c901b 0x186c3328170892f 0x12ca24ec0070c32 0x17822b6c56d0aee))) (q (q (w 0x15c42f8466589f6 0x201c324480f8ad6 0x15641da4811876a 0xeb42b183a49027) (w 0x17442b883a6874b 0x16cc2e843ad8b0e 0xe6240bc587102b 0x16641e1481986fa)) (q (w 0x1ce240ec0fb1037 0x2086395881f8e76 0xf061e0856b078d 0x44a1e3c43b05a2) (w 0xea2411c14301a6 0x209e07488258576 0x170c414c8090e21 0x344115482b8a5a)))) (q (q (q (w 0x2052417c559105b 0x174240ac57d0bfa 0x11ec25148318ace 0x1976397865c9067) (w 0x1cec36248358dca 0x20e61d988378d9e 0x4c434387250cbd 0x1c742ad4227844e)) (q (w 0x1cbc34b471d8c6a 0x20f639486b29077 0x1ce441fc73b0dc5 0x1692421c4611083) (w 0x16042d248458afa 0x93412887a6908f 0x21262fe85a4849b 0x1182425c7250d0d))) (q (q (w 0x1bac230484d8dc6 0x214634e884f8c62 0x1b94429c72f0d8d 0x20fe41f86ce90ab) (w 0x1b1c31686e508c5 0x216637686ea90af 0x20ec342485b8d3a 0x217e16b83c490bb)) (q (w 0x1b22430c5a90bbd 0xe7432f88638e4a 0x15442ef48658262 0x21a61a382f290cf) (w 0xe8a435c72f0dc9 0x94c3d9486d8566 0x174a437c24d0f1e 0x214414a48718b66))))) (q (q (q (q (w 0x21ce16c83c090a3 0xa4a43ac73b0d29 0x21de39c86350d2a 0x1cec39548798bc2) (w 0x3de32180f690f7 0xe92321c84b045d 0xdd423b487d8566 0x84c2ef827890ff)) (q (w 0x1cec38748818aa6 0x175a442c6fd1107 0x189c323488789c6 0x191e31886608c4f) (w 0x22262be85870fb9 0xbf433c86e10d71 0x160c3c7488b8362 0x223e071801a911b))) (q (q (w 0x197a448c2d90035 0x19ea321c12d0c86 0x207232fc1b10c56 0x13ec2f2467b88a2) (w 0xbc419082f2903b 0x224e39786848643 0x1f663c687d90035 0x1a2a44ac24b0f21)) (q (w 0x226636588978dda 0x6fa44dc2d90789 0x21d439c427d84fa 0x21de43b85e490eb) (w 0x134427d84bd1055 0x1bb4365489d8b52 0x22461508890913f 0x1bf2450c5790789)))) (q (q (q (w 0x16d41f2473b8e76 0x229620c846c9147 0x6c2453c5590735 0x111423a46798cf2) (w 0x220e44187389153 0x1472455c3db08e1 0xca42a248ad869a 0xf5c193830c915f)) (q (w 0x22c623a84770696 0xbd2459c5650ba1 0x83c2a648b58566 0xffc09848b789d6) (w 0x22ee42587309173 0xffc2e388bd8456 0x1c9439848bf81a2 0x230e45d85c69183))) (q (q (w 0x3a444748c5845e 0x223e0c787be81d3 0x1e62463c3ff0b8d 0xc411b488f911e) (w 0x106c191826f05ea 0xc3400d82b3074a 0x9be2bc83890716 0xc3410c83d90af5)) (q (w 0xe9c15d82b30036 0x6e4074826f0752 0x93c12281990366 0x9be42e822a81d3) (w 0x23260fd81410529 0x117a465c18f0f31 0x17a42df48cd8292 0x6ee0dd81b907ba)))))) (q (q (q (q (q (w 0xa3c2f4c83b0e59 0x233e0c787969077 0x23462bd85cd074d 0xc32469c2b90931) (w 0x9243ab48d58712 0x16040b180e891af 0x235e46b875a81d3 0x1c2246cc5590455)) (q (w 0x9dc28382fd107a 0x1b4e39286d28e13 0x17c241ec3b30e7e 0x1c8c30f48db8b66) (w 0x237e003867511bb 0x124c24c81d909e9 0x1c46e86b491c3 0x1cb42e348dd85fa))) (q (q (w 0x202c2e348e38c5a 0x239e16188e091cb 0x1232474c7230d69 0x10b41d948eb8a9e) (w 0x23be277849291db 0x31a314c62b0c51 0x86c2bd42198432 0x23c642c845a8c57)) (q (w 0x1b5a479c6e508b9 0x1cac2e346d78dda 0xdf41d986cf0c6a 0x15ea47ac3f70b52) (w 0x3741cc48f78b6a 0x16a42e348f987f2 0x21ae435868491f7 0x169247ec80b08c5)))) (q (q (q (w 0x160c3d648ff8b22 0x1172480c5910b4a 0x54422e490390aa 0xfdc363862d0dca) (w 0xe641be87be8d8f 0x36421283f70d8e 0x8aa363c90108a2 0x13443e5486b90d6)) (q (w 0x157c2d249018f86 0x235a483c5f3120b 0x20ec2e346c78d8e 0x8ac42e828e9213) (w 0x1b1c48285f090bb 0x2062363c4af0b22 0x239422e490b81b2 0x241e11e890691cb))) (q (q (w 0x24362a581d30a89 0x1b1a487c83f08b9 0x1b1e2578591120e 0x1ef2488c24f0f2d) (w 0x157c2c085f3050a 0x244e2c884af11fe 0x13da48ac8cf0f79 0x662486c545121a)) (q (w 0x244a0d0c1ef0342 0x16ec0df41ef8d8e 0x244e2f485c48d8f 0x13642e24917852a) (w 0x194e31986529233 0x245647f85811229 0x1efa48dc35f08c1 0x24761cc837d05ae))))) (q (q (q (q (w 0x1eb23b5c0d30ed5 0x218c398491f831e 0xa9c2e1839f1243 0x248e24a8499099e) (w 0x1b2c2e385510731 0x1a2c31786310e62 0x227c48e49258d0e 0x1f442d485c70e6a)) (q (w 0x247c06c818f07ee 0x187c003491d849e 0x1b241cc461f8c42 0x8ac39885590c5e) (w 0x124a310c9250b8e 0x24743d5491f8afe 0x249e48a88d703de 0xe64494c83711d9))) (q (q (w 0xb5c3cc492b86fa 0x364493892b125b 0x245448e83f7058e 0x1692493c8d703de) (w 0x245448e8927111a 0x7be46b859103de 0x1c32446c0d90c41 0x133c2a4470d8cbe)) (q (w 0x170a48ec355122b 0x5dc3c8431b8636 0x6360c681be924f 0x6c2319c6330d19) (w 0x2494115468d91be 0x223406c855311bf 0x6c2492c78f111b 0x24841cc46758cea)))) (q (q (q (w 0x1f42497c5c31257 0x122a498c7ab031e 0x1ad417e49338a9e 0x17a62f485c88d6b) (w 0x1ba438ac7170e29 0x24de030811a926b 0x192a49cc57f0b49 0x8b249dc6850e5e)) (q (w 0x3643b5493d81b2 0x24fe27884948ed7 0x192a4a0c5530bc5 0x1864003494390a6) (w 0x63c3d446198c36 0x201c34149458f9e 0x25261fc845c928f 0x24924a5c14508b9))) (q (q (w 0x23d24a6c58307ee 0x3c41dc48f5885a 0x25360c7894c929f 0x22324a8c6331279) (w 0x25343d6895387ee 0x154c2e3494d8b06 0x2404493849492ab 0x34c3b64927899e)) (q (w 0x1cc431786c90732 0x1eb449385c906fa 0x1b2630183f7095a 0x1e3a363c4cd0d8d) (w 0x2534364818f048a 0x1edc12287d08d93 0x250c08a46c98d92 0x23d436447b78732))))))) (q (q (q (q (q (q (w 0x235a364c953058e 0x93c3d8492792a6 0x25140f786c9124e 0x23ca3d8c8d705ae) (w 0x1e62479c62d084a 0x25140f786c90f62 0x19a0f7c8d705ae 0x1eaa30dc61b0c6e)) (q (w 0x1c9432646c9831e 0x4543d8c6990c9b 0x1db40c78768924f 0x10b448788ec9287) (w 0x250c1fc8931128b 0x17f40a882c706fa 0x232c4a1c8d703de 0xb5c4a187bf05ae))) (q (q (w 0xbf430d86b09197 0x250e2d985f28c37 0x16920d0c1630341 0x16440f7857d1196) (w 0x232e1be88ec83df 0x1c324a6c5530bbd 0x178c0f5850704ea 0x15f447f45078bbe)) (q (w 0x233c0f787bc8e1b 0x6f418648cf83de 0x30420981bd8442 0xea446883a7064e) (w 0x104c0de857a91a3 0xf41d185cd0836 0xf0c46880b70036 0x164415082dd070e)))) (q (q (q (w 0x15f4256805d02c6 0x6f62168425111e 0x10b40de818f1259 0x1734436830c837b) (w 0xbd2468c57b0b6a 0xbc230892d86aa 0xacc31a83a50dc6 0xc3400d86cf07ce)) (q (w 0xe241c588ed128a 0x1e8c0a888d106f6 0x23424a2c2c70542 0x25143cc48d191aa) (w 0x63c11c82d705a6 0x12b402e81630b22 0x1c3446781bd0afa 0x149423048d591ae))) (q (q (w 0x18b434b86e5052a 0x154441785df0d0a 0x1ce6367873911da 0x8441aa88b511a1) (w 0x1a0c371822b08c2 0x1f2c06887390c6a 0xb1c150876d0f5a 0xb4c3e4888f02a2)) (q (w 0x15f4256859105ae 0x9540d181bd0c12 0x235c38688d5119e 0x18b4342822a837b) (w 0x6f42fe87d08e73 0x17f40de86c90e1a 0xb4c07441bd8e1a 0x12b402e85910542))))) (q (q (q (q (w 0x6f4074c24f0f46 0xb0c24c41bd919e 0x223e31887348e1b 0x3a60f780e91221) (w 0x46a0f7c2850bf5 0x7ec48e48b581aa 0x1cac14a84610b8a 0x1712468c6950dc6)) (q (w 0x1cac15c891f099e 0x1db246ac8cf095a 0x1b3c4768559117e 0x1efc2d482c70d9f) (w 0x235448085c49223 0x147c48886350e56 0x235c0de87cf0b52 0x18d436748d585ae))) (q (q (w 0x23543e5815111a2 0x1f3c2d487bf085a 0x235c25782c705ae 0x25541154635837a) (w 0x18b4342872d0d9f 0x217246ac6e511a3 0x15ec2fd821104e6 0xa3a488c3890b72)) (q (w 0x17ec31682730d2e 0x22fc11585a70d0a 0x1d2a48ec0d102a2 0x7ec1aa807d014a) (w 0x118c45c8061013a 0x1b94330811b052a 0x18b4318864b0d2e 0xffc0a8872d0e6a)))) (q (q (q (w 0x2474479868480fb 0xffc06881510456 0x18ec3938654814b 0xd641ea8087024e) (w 0x22e409780230406 0xa54231845d045e 0x1a1c33080970236 0x25432586970dca)) (q (w 0x18b4317863103e6 0x1cb4398873500fa 0x154c10a82130b8e 0x54406883ff014a) (w 0x180c3e582d30eda 0x1742c887cf0fa2 0x18d40de88d7095e 0x194444b822a80fb))) (q (q (w 0x20fc23040a5822a 0x6f43d443d58772 0x1eaa316c07d031e 0x15ea317c799085a) (w 0x1e3a318c38b043a 0x1f43d646358492 0x233c2c8884701d2 0x924074878e80fb)) (q (w 0x1a2c367463b80fa 0x244431746558e6a 0x109417a82b3061a 0x118c22e806106aa) (w 0x1bb432886eb0236 0xa8406883ff0caa 0x92416b84af095a 0xb4c46b815100fa)))))) (q (q (q (q (q (w 0x18ec46785810b22 0x1e8c03e82490ed2 0x1ed203ec07d0492 0x233c423807d0c5a) (w 0x1f62c881bd01d2 0x18242a540e98496 0x12b61298790837b 0x23e203ec07d01d2)) (q (w 0x3a61be83f910ae 0x4e2316c0dd11bd 0x13442e1463b8172 0x1a161c383c28cc3) (w 0x98e13282630af5 0x252132c5290529 0x92c256409583e6 0x9b40da827083e7))) (q (q (w 0x241422285f084db 0x1f43e084af0b22 0x1a1e45e85c484e3 0x12bc2c8890704e1) (w 0x9c436487d104e3 0x1b2621f846e84e3 0xa52375c9270529 0x63c3e0472d8286)) (q (w 0x24c4302807d0f36 0x1014316427184e2 0x188620286208c5b 0x128a3dac5570919) (w 0x20fe1db85558aaa 0x206606984051031 0x177a048c0910151 0x10141cc485789f6)))) (q (q (q (w 0x220e4418532912f 0x12da45ec7250e7d 0x1bd2467c59108fe 0xe3c1e248c19182) (w 0x23ce2d0810511bf 0xe62482c1050fb1 0x17d241bc7fd106e 0x21ec37e4907888a)) (q (w 0x11ec26884a50b8a 0x101449585c68dfb 0x2446069887b8b52 0x146a48ec42108d9) (w 0x14144454927869a 0x11fc25945058a06 0x14bc39287129257 0x1bf2389c4a50e02))) (q (q (w 0x14ba498c5a909f6 0x153c25149459002 0x255e1b6847692ab 0x1c9437a49598832) (w 0x22f645e87008deb 0x12ea4adc4d10b89 0x1bda25dc4f9058e 0x1ec17946f78e2e)) (q (w 0x257e0eb80aa92bb 0xea24b0c053096d 0x165c25b40e781ce 0x25961ba854a92c7) (w 0xf02314c629000d 0x10f41e04967886a 0x25ae2ce84b692d3 0x153213ec28304f9))))) (q (q (q (q (w 0x11ec252428386ea 0x206e21e881a92db 0xbca34fc6a10d3d 0xdf4488496f86ea) (w 0x25c645e85e49223 0xe9a380c7250e01 0xad42494973882e 0x37444b497589ca)) (q (w 0x20de1be883692ef 0x1b2e365888f0b91 0x17e42fa85110d8d 0xbf447486a4911f) (w 0x9fc2fa48e98562 0x17e213fc6c7037e 0x2522fbc5f70ace 0x58c0cd405580aa))) (q (q (w 0x5960b28220812b 0x14720cdc4cd0b7d 0x132428b42218992 0xb8615082e0899b) (w 0x120228bc4c90a31 0xa8c1c94481854a 0xb1614f82c48727 0x6720ccc1630331)) (q (w 0x132428d419d82c6 0x13ce26384f28a33 0x13da27ac4c709e9 0x5840c044c7898e) (w 0x5fe0b0817e8303 0x22b20c1c1610305 0x164c42344f78992 0x132626489268a37)))) (q (q (q (w 0x137a270c4bf09c1 0x5740c444df897e 0x5760ae81868313 0xb320c3c2970561) (w 0xa6416742b18532 0xabe14b82ae859b 0x5c2167c4c308f9 0x1624469417182b6)) (q (w 0x130e2c2893e88fb 0x39a28ec5890e19 0xa7c45840e78b1a 0x17e606e86208b7f) (w 0x239a310c4bd1261 0x1304282470d8b12 0x1bf625e86fc8a0b 0x1a0adc15b0939))) (q (q (w 0x1874003449d8c4a 0x1e31180068c3b 0x6c205ac6410169 0x19dc0d846238ce6) (w 0x72e33e81ca8363 0xbf20f6c67f03d9 0x1acc17e46258d62 0x19ce35b82fc8c83)) (q (w 0xbf233bc6b905f9 0x1bc416742fd8d76 0x19f638f855a859f 0x2d22adc7210ab5) (w 0x1cbc33e40b58e5e 0x18fe38b863e8cfb 0x19422adc7250ab5 0x1a8433146518dda)))))))) (q (q (q (q (q (q (q (w 0x7b635081ec8cc7 0x1872312c7270c49 0x1ca4311461d8e52 0x190639486408c47) (w 0x19b2333c7230ccd 0x1c8c352466d8e46 0x1a8639186aa8cff 0x1a167c723059d)) (q (w 0x1c2c0d840078e16 0x19ce38586728363 0x18f231cc6e10c71 0x1b8432c463d8dc2) (w 0x1a9637086ac8cb3 0x1b72355c6e10d81 0x1b8424e46ad8dc2 0x19de3708676893b))) (q (q (w 0x196a334c6930cd1 0x1a4c338465b8d26 0xc16182801a8ce3 0x6a151c2a30035) (w 0xa8400d429f853e 0xa96152801a8543 0x6a180c3010035 0x1e5400d430b8616)) (q (w 0x1ac63e9801a8d27 0x6a359c7d50035 0x1d7c00d46b78f76 0x1aee3d7801a8d73) (w 0xc3200dc74d0035 0x1e0418640198032 0x3e007830c8d83 0x1b0200ac0150619)))) (q (q (q (w 0x59c240430d8f0e 0xa960b382a48903 0x1a4a0afc15f059d 0x1e0c35842cf8ef2) (w 0x1ac63c486b28d27 0x1ae2359c77f0d6d 0x1dec35d46b78eaa 0x6e3a3801a8d73)) (q (w 0x1a3610a82130d19 0xdd435dc2b905e9 0x5400c87d88d83 0x1a5a36ec7ed001e) (w 0x374202829511a2 0x1bb62cf84b68dc3 0x83c13546f1831e 0x175c2e8854d0b6e))) (q (q (w 0x1752385c58509c6 0x15c4279c4f303b6 0x161c1d383a50652 0xb3a1d6c417075a) (w 0x174238bc0e101ca 0xdac23644f389e6 0xab403f88648e3f 0x1c860c784b280ff)) (q (w 0x1bdc24647238a12 0x1a8c15746898d12 0xe041bf88dc8e4b 0x214c453822a86ff) (w 0x16cc2fa43819126 0xd5c1ac82fc8e4f 0x1cbe269852c8e53 0x19123a3c5710789))))) (q (q (q (q (w 0x1382003c0f9000e 0x1172270c6770e0e 0x1d361f486458852 0x1b723afc5990e4d) (w 0xfb4322477b888e 0x1e0619685d48c8b 0x21b23c1c2d11009 0x112436e47878836)) (q (w 0x42c1e18789889e 0x1e561c387870b42 0x1ebe23d84fb0945 0x118a3ddc4890a69) (w 0x42443947d386b2 0x13142e287ee8fab 0x16a44ad47ef897e 0x22b626285c290e7))) (q (q (w 0xf0244dc1091135 0x16b42e348b1889e 0x209e2c6882691a7 0x239e08181090fb1) (w 0x1782482c10d1209 0xe5a493c1e303ca 0x1af2498c29b052e 0xefa1b1c3630c4a)) (q (w 0x236a35ec59d05ae 0xa14393493f8bfe 0x22b625f88ac92f3 0x25b24bdc049094d) (w 0xdfa0f2c1e503c2 0x24c41cc839f0552 0xcec1a084a29263 0x11e023897a92fb)))) (q (q (q (w 0xa142cc84510be9 0xb5c4b5497b8b66 0x25fe23d848a92d7 0x177a4c0c387074d) (w 0x12c2260c4c50982 0xce42ef44c585ae 0x17124c1c42f08c2 0xfc14f49339266)) (q (w 0x33c0588398930b 0x33e0e285c88163 0x26124c3c38710bd 0x42c120498582c2) (w 0x16c62d885e09313 0x262e1d48327083d 0x137a4c6c0190541 0x12ca26fc6770e0e))) (q (q (w 0x9e2383c50d0326 0xffc3b942798d22 0x168448283c2931f 0x193434c828e9323) (w 0x1a663d8811a8c9b 0x1ec647387890781 0x122a473c5b50db9 0x136c18885c31182)) (q (w 0x170e1c386bc89b7 0xbca35ec4f90bbd 0xdbc36e48c185ae 0xc1c20f499386ce) (w 0x20ee41d88fa932b 0x23922e9c5b70ba5 0x544c249978b52 0x17c42b784b29333)))))) (q (q (q (q (q (w 0x12c24cdc6030a12 0x142403e85f10ade 0x223a4cdc6031336 0xffc484499d850e) (w 0x244e489828e9213 0x267e21784290ced 0x268621784290d69 0x21c242dc85b08b9)) (q (w 0xd6c23148718bfa 0x268e1ff845c86b7 0x1b9e08d86e708c1 0x263616882d91319) (w 0x1fa400c80150d61 0x170c2f684b8934b 0xe1c41349a785ae 0x26ae15b82f49353))) (q (q (w 0x17a414a49ad86e2 0x113c1df49af89b2 0x1bbc23149b185a2 0x12c40fa81989367) (w 0x1c44d64199896e 0x1206265848080e3 0x132e179803305d5 0xea24d6c2c505d5)) (q (w 0x21541cc49b581c6 0x145a4dbc45d10ab 0x1d7c46d89b983ee 0x1e063c088708ebf) (w 0xf02438c04f05d9 0xa8a4ddc2d9021a 0x21042ef49bd871e 0x143c486484188ba)))) (q (q (q (w 0x13a420d8816937f 0x144414385f2902f 0x163c30185a48a23 0x270e1a485189383) (w 0x11820f2c1e50525 0x12c158429392fa 0xce419a84a28563 0xefa149c2930673)) (q (w 0x35c1cf497d888e 0x9c425949c5855a 0x271e2c785dd0962 0x107621183030839) (w 0x25220c0c2b90301 0x10143b444238296 0x110c1b284749293 0x272e404895a9393))) (q (q (w 0x74401a832f0119 0xb8201ac0a30152 0x16041d4432f8696 0x273e16b88f2939b) (w 0x17424e8c59b1285 0x138c2e849d38c1a 0x275e43d876893ab 0x1da2028c05112c1)) (q (w 0x201c1da496181ba 0x202c22f49d98dc6 0x1da41ff87a893b7 0x27664ec845c93bb) (w 0x238e2d488e30e79 0x1740fa84af0339 0x277e40387fc895f 0x14d24f0c053059d))))) (q (q (q (q (w 0x1ac151453586be 0x279621287d493c7 0x279e472855113b1 0x61a0c0c2bb0301) (w 0x1722351c6190d46 0x27a61af88fd91fa 0x12ca074c14b01d1 0x232a4f5c4b100fa)) (q (w 0x11fc48f49ed858e 0x27c61c383c493df 0x233a0c0c1810749 0xb5c17549f3832e) (w 0x27de1c383a293eb 0x4ba4fcc58f0e4d 0xae41d149fb824a 0x201c39d883e93fb))) (q (q (w 0x277e4ef8648907f 0x12324ffc10d13e1 0x1722500c47b097a 0x33c14a480b9016) (w 0x280e1ba8474819f 0xf4e1e583d30731 0x15fc502c47f0af5 0xe8c01e83a6940f)) (q (w 0x118a505c5811413 0x10b42114a0d828a 0x283e44c822a8847 0x11b2508c1f90279) (w 0x55c2374a1386ea 0x285e16984b0942b 0x28662cb85090be1 0x8aa50dc2b90751)))) (q (q (q (w 0x16741e24a1d81ba 0x28860ec817e943f 0xbc242fc59d10bd 0x132c4d64a2385ae) (w 0x28963338170935b 0x125a513c47f08f9 0x18cc37d4a298572 0xf0c1a583c49457)) (q (w 0x28be2c983c2945b 0x8aa424c58f1091 0x1692518c71d0d06 0x27e2519c57d0c16) (w 0xf9c1ce49f98bfa 0x25ce2be8972946b 0x28de1d383270751 0x6aa4c5c98b074d))) (q (q (w 0xc8251cc16903f6 0x10541d2432185ae 0x28f60ab84749477 0x28fe1df805b0785) (w 0x1462520c593070e 0x12dc258819506a2 0x164c30785a4832b 0xf042b181951487)) (q (w 0x12dc02c8969078a 0x12520cac59305be 0x2004296496989c6 0x3641cd48018916) (w 0x1252522c2970536 0x110c2364a478466 0x292e2b585a49493 0x26e62f889b90be9))))))) (q (q (q (q (q (q (w 0x286a526c0c90455 0x161c3c34a1b8b12 0xe9a527c3870f0f 0xbc2528c3e107b6) (w 0x16144ea4a5385b6 0x11fc0c8896293ab 0x10fc3ea496385b6 0xf7e1ef88aa8fab)) (q (w 0x11b2455c2b90749 0x138c2e94a55887a 0x295e0ee84f48ba7 0x286a52cc41107c9) (w 0x11fc24c4a5b8716 0x228e21a88a294bb 0x28f252fca0f0735 0x210c2f24a3d888a))) (q (q (w 0x298e0d382f094c3 0xd9c532c2b905d5 0x5a424b4a6785a2 0x29ae16982f294d3) (w 0xbb2536c14b051d 0xae44fb4a6f868e 0xe3422483c294e3 0x29d61c683c294e7)) (q (w 0x124a53bc2470f25 0x28842494a798aea 0x28862b185750932 0x296a53dc37505e9) (w 0x16841204a5b81c2 0x7be2cd81ee94fb 0x1ee253fc2110455 0xa141204a7794ee)))) (q (q (q (w 0xca41624a818b36 0x26fa541c2eb0996 0x26fe30382ff06d6 0x5400780190d25) (w 0xb7c4de47db8fb6 0x26f62ce83c10786 0xbd41a6805305c1 0xe841624a8585d6)) (q (w 0x165c2584a87807a 0x261e2ce89869513 0x5fa315c59f0c55 0x247c0ea8a8b807e) (w 0x221c2e8856f092a 0x1bc2546c60909c6 0x16a44204a8f88fe 0x18ee05b863a9523))) (q (q (w 0x228e208838d1145 0x2a4e1b2836d0029 0x6fa4e8c27d13a1 0x17542e881db04ba) (w 0x1fa400789a4952b 0x2ec11881648fd3 0x8c6346822a82cb 0x25f2346c58914e1)) (q (w 0x231a4bec599071a 0x8340d548c78b52 0x21b2037c06f02e6 0xd4c28b486d882a) (w 0xcd416641f983f2 0x156c39f85e2934b 0x23961ff88e48ab7 0x24aa326c64d0229))))) (q (q (q (q (w 0x219c1da492b8326 0x29c61c38a1a90cf 0x2a5e28485971285 0x1292262c47f0989) (w 0x10b42ef497192e2 0xae41d54a998b52 0xb6c25b4a9b8b12 0x9243bb4a9d8322)) (q (w 0xbd23bbc77d0f16 0xc94249477d864a 0x271e28489c68f17 0xbaa3e9c3f50fa5) (w 0xa9c54fc2c706aa 0x2a8e16388ec9543 0x242552c6330e09 0xc4c20640918412))) (q (q (w 0xcd42a888ec8413 0x167c4954aa79306 0xee425d88669257 0x219e44c83988977) (w 0x232614188c908ed 0x2aa627483730a99 0x1d7245ec8bd10ad 0xa740af475d94ee)) (q (w 0xa761988a5682bf 0x260252bc327150d 0xe1c5174a778b02 0x2916522875c945f) (w 0x266a543c5ff152d 0x16444f5499b8b2e 0x1c8e2cb872293d7 0x174a4fec58913f9)))) (q (q (q (w 0x164450345d38b0a 0x27fe2d089fe940f 0x1e023d7c4bd0f5d 0xc244df47818b66) (w 0x1e562c387948613 0x2422270c4bf09c1 0xc4c26d49098296 0x1d7e2cc875e89b7)) (q (w 0x2a324d3c59d134d 0x36c03f49bf8afe 0x36e17f899480ff 0x3ba4cac203135d) (w 0x12e2076c0ed0016 0x1e02077c4b50ad2 0x1dc3a844b58bfa 0x2dc46f44b98f4e))) (q (q (w 0xfa41fa82fc8f03 0x266600c899891bf 0x1a8a4d7c16f0459 0x180446d46a38eee) (w 0xe6444c822e951b 0x15ea44cc5d107ce 0xdd42394a978902 0x25e62cd89789557)) (q (w 0x225a4efc9df0229 0x154c2ac85c71242 0x248607983b4912f 0xecc07982c911b9) (w 0xe5a46ec7770ffa 0x202442984010636 0x17ac2f3857a8637 0x2ab628a85fa8bd7)))))) (q (q (q (q (q (w 0x236a475c8eb12b5 0x7a42994aaf8bfa 0x71427041e183c2 0xf020e2c52d0a66) (w 0x17920f4c04f00a6 0x10c42ef44e19106 0x55c09c45338b5e 0x2ac635782cc9107)) (q (w 0x1ddc21884331115 0x2ad610985da9567 0x174255bc60112f1 0xeaa55cc4f309e2) (w 0x117255dc5610aea 0x211255ec4610626 0x2afe2c988458c12 0x1412283c7770a0d))) (q (q (w 0x1ddc30c45058eee 0x18763bb861c8c33 0x18a21bfc77706fd 0x1ddc30f46298eee) (w 0x12763bb849c8c3f 0x197a33cc7770cf1 0x1ddc33a465f8eee 0x188e3bb86228ceb)) (q (w 0x24c20d8c7770361 0x1ddc00349318eee 0x222e3bb888a800f 0x1f12118c7770461) (w 0x19cc36d47778b22 0x19e2104c2091583 0x8044454ac3893a 0x11fc390420186c6)))) (q (q (q (w 0xb5c11f80ee8e43 0x7342a44ac5930e 0x12f44b84ac783b2 0x18da564c47b09f6) (w 0x26bc565c0670c32 0x2b34011815a959b 0x572566c0d9127a 0x2aba567c6750cda)) (q (w 0x10cc2f24aaf8b1e 0x109c1f489b695a3 0x13a41b7854487d3 0x2b5631482fc95a7) (w 0xf0a4d1c14b1345 0x2b5e1c785a1020a 0x2b661ba84e30a99 0x1dba459c5731165))) (q (q (w 0x2b6e06c876f81a2 0x3da0c6c1630319 0x6e413540f78c3a 0xb7c25b4add8366) (w 0x1ad20c8c59d0322 0x1b3a56fc42b084e 0x2024449840501ba 0x22e0ee808a8d9f)) (q (w 0x77615d80e50749 0xaec1d2802f05d9 0x2b8e2cf872095c3 0x2b9635a86a10599) (w 0x222a573c5a90cc9 0x23c438c4ae989b2 0x23c64a6822a8e33 0x253a4a6c6291561))))) (q (q (q (q (w 0x124a4a7c241058e 0x2932545c4951516 0x2e41504a4d8ab2 0x5341b0403d807a) (w 0x9cc07882409563 0x2bb6142890695d7 0x67404a805d13fd 0x6761398290812b)) (q (w 0x16923d1c2490f45 0x1e8c3e44aef8b1e 0x1f262a988568f47 0x8ba282c3eb0a09) (w 0x10b422d4af182d2 0x16a44e586fe88b7 0x216e42d82949397 0x2bce26a84d31115))) (q (q (w 0xa3241ec83d10ad 0x2bde5738af590ea 0x2be62d0810b0d09 0x140e21785030bbd) (w 0x16c24c0c5871301 0x2c400345b184ea 0x11841f58728800f 0x3d43144afb88ba)) (q (w 0x16b42e24afd81e6 0x2bfe1ab888a8b5b 0x215a580c3770155 0x5441474b038b52) (w 0x252e1ff894a960b 0x11ca583c42515f1 0x9d433c4b0986ee 0xdf418d4b0b84ee)))) (q (q (q (w 0x215c2a784a48637 0xfec1ad4b0d89f6 0x79c0f584a486b7 0x28742ac88f883d7) (w 0x2c4602b8138961f 0x2c3e3198853161d 0x2ada3d1c7a30fd9 0x180439347ed888a)) (q (w 0x18a416583b6956f 0x2c2c5684b1395fa 0x1db4540877495a3 0xecc19e8860962b) (w 0xddc177433d8866 0x19cc36d840a962f 0x1b6e0ab84768ce7 0x1da226ec4dd0b89))) (q (q (w 0x2bf446f4b1981a6 0x2c7618c86a29637 0x23a258fc0250d45 0xedc08b833b004a) (w 0x2c86012811a8677 0xc643fe83d30675 0xcee1be83990736 0xa6407a80f30d45)) (q (w 0x2c8e0b6822e87a7 0x14cc16684a10e39 0xb3640f82fb079e 0x17a250c197096d) (w 0xfbc35a405f811e 0x138c24b408f8802 0xe6458e839a8e3b 0x2c962b78492963b))))))))) (q (q (q (q (q (q (q (q (w 0x124a278c4f102fd 0x1e8c0df4b2788fe 0x16fe3d185be837f 0x2382386c7a30e19) (w 0x1e8c48648e18f46 0x9f63d1827c921b 0x3a13fc7a304fd 0x1e8c00a400f8f46)) (q (w 0x663d18018802b 0x2a524c6c7a31319 0x1e8c4e84a958f46 0x2a4e3d18a9293a3) (w 0x6324ccc7a31331 0x2b407b418d8f46 0x6435940ad8eba 0x3743a940f7801e))) (q (q (w 0x12523acc76b0eb2 0xb3a3aec17509ce 0x9fa3d1c00f0032 0x3643ad45118a22) (w 0xeda595c7ad1653 0x154c1144b2d808a 0x2cc603c82f0965f 0x2ab2597cb2f0b8d)) (q (w 0x462143c597050e 0x83c0df406380c6 0x80c0b84aad8416 0x2cd63f687909667) (w 0x9ee140827b037d 0x17c2056c0df0159 0x37e170834b069a 0x2b259bc6d70765)))) (q (q (q (w 0xa32056c04901b2 0x83c2a34b3983fe 0x543d145478a12 0x3de00a80f68f47) (w 0x2c8259dc2ad15a9 0x14042f04b218286 0x2a3c2648720967b 0xdac23947218b3e)) (q (w 0x249c1464b3f8c1a 0x13241408a10851b 0x2c92493c6f10966 0x28464ea84e30b0a) (w 0x1a8a5a0c1e702b9 0x8b418c802d090a 0x4043ec44858736 0x34c3b246a3820e))) (q (q (w 0xc6433940d38ee6 0x108c1fc88549687 0x204432442386fa 0x130a42ac4030552) (w 0x90c3d944c382ea 0x20a44ad4b458492 0x143628684b29053 0x1b72148c1fd0521)) (q (w 0xaa43394b478886 0x2cfe2218b3e9693 0x1dcc06981430f6d 0x112c36e4b4b8eca) (w 0x2d2c1fc8772969b 0x2d460a1864c969f 0x27525a9c4050ee5 0x13ec4aa4b558c1a))))) (q (q (q (q (w 0x2d5e30f8ade92ab 0x14ba38dc69f0e35 0x1b445894b598386 0xd5c16483d49627) (w 0x135c5744b5b8856 0x2c4602d8b1095d3 0x1f325a8cb510ee5 0x13ca5aecb45049e)) (q (w 0x18142d24b5f86da 0x267413f4b618b1e 0x2d745a287ac84ff 0x139415a8496933b) (w 0x10dc22086dc96bb 0x2d362298b4c96c7 0x2d960df818d0a19 0xedc219804515c9))) (q (q (w 0x192c36881170ffa 0x9dc1464b6786fa 0x2c8c0b78231051b 0x1cf43668633045e) (w 0x2da61cd83810d2e 0x1b2e4bb84050d95 0xb825b5c2c70765 0x2db617882f5068a)) (q (w 0x17ea5b7c2490f9d 0x125a09ec13d03f2 0x22325b8c179057a 0x1b725a9c76516a6) (w 0x204c1154b7386da 0x1fd41238b529027 0x227c19d4b75933a 0x1a0c34588070ca2)))) (q (q (q (w 0x2de62ba88e096ef 0x1db25bacb750f99 0x192c08b4b7b90f6 0x2df601680230702) (w 0x2ca45bd4b7f95aa 0x1f444ce837d04a6 0x2dd430282491653 0x1dca5c0cb7516de)) (q (w 0x15a424c4b8381ba 0x91c3e64b858aba 0x1f8c4a98b878eca 0x2e265c0899d0fea) (w 0x2e043e08b8b8492 0x2e3606e84229703 0x1d6a5c7cb770455 0x2e044a98b9184a6))) (q (q (w 0x2e065c4899d1716 0x2e065c08b8b0f9d 0x53e0a7835f08c5 0x23e41fc81451205) (w 0xa06140824091f3 0xa0a481c18f0e42 0xdcc23b4b89899e 0x2e4e1b7854c9717)) (q (w 0x21fa5cac24916e9 0x26743ad888d07ce 0x2e545ba82531702 0x1d6443d8752972f) (w 0x26741be87670446 0x1f425cccb7504a6 0x3641be8b9516f6 0xa0a5ccc99d1732)))))) (q (q (q (q (q (w 0x2e543ad4a839506 0x6725cdcb7504a6 0x46c09889070132 0x1a7c32986630abe) (w 0x25dc20286cd1382 0x3642c7876d0e96 0x504124815706fa 0x26745cb8b991736)) (q (w 0x2dd20cecb751702 0x6760ce890796de 0x13444bbc6cb0ed9 0x2e064ce837d0f96) (w 0x1f0c2bf8b611651 0x6745ca8b751702 0x2dd20cecb7516de 0x254c3e04b299722))) (q (q (w 0x6744ce8b2916eb 0x1d9a0cec907172a 0xb2456a490784a6 0x2e343b94ad58596) (w 0x2c74016839a9653 0x2e064498853045a 0xe6400183f511d1 0x2e564298b810736)) (q (w 0x28741cd8b490731 0x2cea5a4c89310a6 0x2e5e52f8b3b8552 0x297c15482ad0c35) (w 0x192c08a8117029a 0x2da230dc0d91692 0x85459d8b498aa6 0x186c0798b969677)))) (q (q (q (w 0x6742e0837d1676 0x45a30dc99d01b2 0x3d432586d1165a 0x50c585864c965b) (w 0xe6415486730cee 0x224c4298b230736 0xdf430d80f5165a 0x2e1c06c87d70b82)) (q (w 0x1fdc2188433133a 0x19ce0ce87e30c02 0x8bc10a840316fd 0x4443eb8a1d1696) (w 0x2d0c1cc4b7f81b2 0x2dfc3b94b998736 0x3643eb837d16ee 0x10c4219899d170e))) (q (q (w 0x6743f186010fee 0x12745854b7f8ce6 0x2e7606c8a5e9737 0xe6458e8b211685) (w 0x2e742ed868b113e 0x17041be8b810c96 0x10cc4ce80d90fae 0x1f8c30087f70862)) (q (w 0x2dfc0798673033a 0x167c4814b21970e 0x2c74016822e9207 0x18cc5cec8530736) (w 0x13ec25187050dfe 0x8442ab89030fce 0x3cc1d887cd1642 0x1f5c1be8b7f01e2))))) (q (q (q (q (w 0x1fcc4ce8b8701b2 0x1f8c30087f70c1a 0x2c8633987e5033a 0x19a41178b330dd5) (w 0xc645a182fd0286 0x2ddc429839b0732 0x2c8400080f5165a 0x1fcc21984310ce6)) (q (w 0x1f8c300860d0fee 0x3643eb85c106fa 0x64ce8b87033a 0x2d5a334c111169d) (w 0x18cc37289af0fa6 0x2c6a339c6cd10a6 0xdf41cd8399055a 0x2a040c787e69643))) (q (q (w 0x19cc39d82111066 0x17ec27c8b210d8a 0xec43e6859b050a 0xdf433480f101e6) (w 0x267421280d90fae 0x16cc5c381510856 0x10b43fb85ff0fe6 0x2d3a334c19d0002)) (q (w 0x4441be866901ea 0x1f32334c001170e 0x1c540e284f903de 0x1edc32783f508b2) (w 0x1f5c2e0837d022a 0x10ac4ce842501b2 0x16cc5c38151084e 0x10b43fb85ff0fe6)))) (q (q (q (w 0x193e334819d0002 0xe6401189510d99 0x71456f84590c3e 0x1b94388811b0fa6) (w 0x17041be8b950c96 0x10ac4ce80d9033a 0xd3417941c5884e 0x62c0c785170692)) (q (w 0x7141088a810346 0x3d43e681ef09f2 0x19a432780f101e6 0x1fdc2d985ff0fe6) (w 0x1094000842d02a2 0x65c387d7033a 0x102c27f86ad15a1 0xd843dd41c59686))) (q (q (w 0x2c2c14486ab045e 0x71417d85af0bc6 0x1d0c591839b0552 0x53431988530e2a) (w 0x1b4436a86d70286 0x1ff441b89df0db2 0x3640ce85c106fa 0x2cec5cb41c5933a)) (q (w 0x1a5c10182948513 0x287442e88931616 0x127436f840b0286 0xe6c1cc82ad15fa) (w 0x3d407980d906fa 0x3d414482f7141e 0x170406c81c501e6 0x102e1be899d033a))))))) (q (q (q (q (q (q (w 0xcfc0c481ff03d9 0xecc46e86791616 0x18cc369866b1646 0x1d1439f861d093a) (w 0x84c5a485df055a 0xbdc27f840b0aa6 0x267406c837d0512 0x6260e280f501e6)) (q (w 0x2c8c2428b0b0ab5 0xe6c156849d0732 0x201c16683b283db 0x2bf435781ed0d06) (w 0xdf41cd8399055a 0x16bc07a80f301b2 0x26bc5cd85e283db 0x1b14319881f1646))) (q (q (w 0x3cc06c81ed0d9a 0x13820f6c5af01ea 0x7fc28088771562 0x1a22166c6791616) (w 0xb34591816d09aa 0xab457e849d0d86 0x7b42ab82131692 0x3d40c482fb05f2)) (q (w 0x3641be81c501e6 0x13fc4784189933a 0x214c3a1839b1686 0x2ddc36886d70286) (w 0xdf43fe883713be 0x176c4ce41c581b2 0x50c45a41ed970e 0xb3618c8b4311d2)))) (q (q (q (w 0x2c7c16682c90fcd 0xe641638319151e 0x194444f83b30736 0xdf4341868b100e) (w 0xbee3f280d90fae 0xe6458e80250599 0x1cf432988530736 0x20f442b82c90e8a)) (q (w 0x8442a989030fce 0x3d43e682fb03da 0xdf40e280f101e6 0x1f944ce80d90b82) (w 0x1fdc30687f30312 0x40ce87e30c02 0x1f320f6c7d7170e 0x215c27c87e715c6))) (q (q (w 0x2c5a166c5af0a66 0x46c0a687510972 0x3cc07a82c7163e 0xe6c19d83b3054e) (w 0x1cfc32988530da6 0xbe416687450e7a 0x1fcc0c487e503da 0x1f8c300860d0fee)) (q (w 0x3643eb819d06fa 0x7b6000899d170e 0x1b944d78b1b08b9 0x2c8436688530c66) (w 0x118219dc15101b2 0x36419d835710d6 0x5444ef433f82a2 0x23e43b9440b81b2))))) (q (q (q (q (w 0xbca270c37d090b 0x1184030835516d6 0x194c40386e50236 0xdf436686c510a6) (w 0x3cc58f450181b2 0x2a7c230455b81ea 0x194c40386ef0766 0xdf42ad811b0c92)) (q (w 0xe6418c82a70fae 0x3640a885010736 0x12140f6450186fa 0x26741be8b870002) (w 0x104420c86dc8003 0x12163f687e283db 0x2d3229ac2050a69 0x16cc50c850915a6))) (q (q (w 0x187607487728bc7 0x16145aa856f12d1 0x3744338a1c8c9f 0x197a334c3e70ee6) (w 0x2c8c55a8b0b0522 0x192c32888930d3a 0x2bf2148c14301b2 0xa4408a811b00ca)) (q (w 0xdf442a82fd0cee 0x10c4219814301b2 0x198c4fd88828cd7 0x1b7407886cd0126) (w 0x104420c8b4b0732 0x1d440ab8b0907ce 0x1f5c1be84250cd6 0x1dcc0a180d90222)))) (q (q (q (w 0x167c0c782408d13 0x22dc110827b0d57 0x175c4598add15a6 0x10e436e837309d2) (w 0x1fb43c68aab167e 0x4ec45b827a8d5b 0xdac331812f024a 0xe6436e86cd0886)) (q (w 0x1ab41f384110832 0x4ee3b9878d06fa 0x2bf414880651169 0x50c42a82fd0cee) (w 0x902148c37d01b2 0xf9409f856b00aa 0x156135821b04c2 0xf940c5812b037d))) (q (q (w 0x15742b185650482 0x9ec2da80550baa 0x82c355822080ab 0x13a45698aa91166) (w 0x1b7421c80548317 0x22dc13d87ed0316 0xa2a0c5c78d06ea 0x2c8c09880991616)) (q (w 0x194c31986630236 0x1fc366849d0d3e 0x1fe0a180d90732 0xfc40c583330521) (w 0x55c3a8807f07ce 0x3cc07a87f30276 0x1a244ef818901e2 0x88c1be87ed0fee)))))) (q (q (q (q (q (w 0x36400087d7033a 0x1dcc0a1899d0fc6 0x210c2ef4099970e 0x154c59d84ff06ae) (w 0x3d41be83e9067e 0x3640a8842d13be 0x86c28681be8317 0x167c13d82410aee)) (q (w 0x25e421288f88417 0xdf43b98b8d0fee 0x2644ce8001033a 0x61a04ccb870f9a) (w 0x1ad41c08b7d0cfe 0x2ddc201864b045e 0x1f5c1be8b4b022a 0x1dcc0a180d90222))) (q (q (w 0xdac1b98998830f 0x193c3858a110b6a 0x2ae402a428b96aa 0xd941b686dd0b6a) (w 0x1563c68b0908e6 0x1a5c19fc8931739 0x1d441028473852a 0xa2c3f9805502ae)) (q (w 0x43eb822306fa 0x50c3f2858501b2 0x3cc07884250ee6 0x10cc218818701ea) (w 0x1f8c0ce87ed0fee 0x26745c387cd0132 0x49c30f865680ab 0x46c098812f003e)))) (q (q (q (w 0x84c36686530cc6 0x1541f386690732 0x10c40c380f301ea 0x3643eb837d0866) (w 0x1dcc0a1899d0132 0x6743f687f7170e 0x174202ac7cd0fc6 0x161427782b5164a)) (q (w 0x8c4011822e8a1b 0xb3413b820305f6 0x1cf414782950236 0x1fcc19f86970c96) (w 0x1704111837d0516 0x3cc3fb87e50fae 0x1f8c3f689df01ea 0x193e06c87730286))) (q (q (w 0x4c401181c702b5 0x18cc331811b045e 0xf9c1cc86cd0ca6 0x277c07980f50c9e) (w 0x1f5c0ce837d00aa 0x2643e680d90002 0x2e1c3b98143133a 0x10b44bc87f680ab)) (q (w 0x1404205415b884a 0x1f3404c805502b6 0x26745c38001033a 0x2aca02ac2490003) (w 0x26613b82030806 0x67430580550f81 0x9243e841c78002 0x71c21685fd0817))))) (q (q (q (q (w 0x1dc2280c19d0002 0x193e0ce80010c12 0x195e3a982530001 0x241c4ce81c7171a) (w 0x19a6000819d0bfa 0x14041be88f90c9d 0x193e4ce8669038e 0x2b945868b411039)) (q (w 0x2af439483570ce2 0x207c37288cb08c2 0x1b1442988070e76 0x46c19f864a8ce3) (w 0x19c41cd8b1d004a 0x193c1be83e90316 0x5444ef80f301ea 0x71c280866901b2))) (q (q (w 0x20e4522464f933a 0x26741be864f0532 0x6742fe87750a02 0x140433488f90002) (w 0x71e1be899d038e 0x267406e80d90cad 0x193e12487c48a03 0xb1232bc2490f71)) (q (w 0x69c0d489691552 0xdd44b784cb05d6 0x19fe1248b908cd3 0x23fc32746ab8002) (w 0x18cc57889688d5b 0xe6433586cd0f86 0x55c3b683e70e96 0xdf42128a0308da)))) (q (q (q (w 0x15f42d2856906ea 0x2a140d481bc8d5f 0x214c1cd82a705ea 0xb1c35783b30da2) (w 0xdd42d285690cd2 0x1ab424f87cb0f82 0x15f41be83af072a 0x1aac0dec2490cae)) (q (w 0x428081c7133a 0x9243b64657833a 0x267432b8001171a 0x1abe12487ca8caf) (w 0xb2c41f86490229 0x2ad404c46c381ea 0x2ddc32686eb0f6e 0x2b3a04cc14306fa))) (q (q (w 0x1b5613a82770406 0x1bfc14782950952 0x3cc1d8833f0d2e 0x50c361861b0132) (w 0x10c402a87b90eda 0x19fc280837d0866 0x71c35684fb133a 0x195c000819d0afa)) (q (w 0x1b5c3a185328133 0x2e12254c7fd038a 0x154c52f461b94c6 0xe6c362881f10ae) (w 0x154c5c086d08dbf 0x186c163883d0766 0x3cc07a86df054e 0x6243e185a50952)))))))) (q (q (q (q (q (q (q (w 0x13ec04c80550f72 0x26741be867f0d5a 0x674000857d0b82 0x15632b8501038e) (w 0x1924467880713d9 0x156c24c811b033e 0x1f0c1cd847f054e 0x1ee43e2818b0ce2)) (q (w 0x674000857d0492 0xfd44ef80f507d2 0x195c3558151136e 0xdf44ce8501085a) (w 0x207c3e4409980aa 0x46c32586491702 0x1b7c14b818b0ab6 0x3cc07a83f50132))) (q (q (w 0x1aac0a889df136e 0x26741be8055085a 0x1f4202ac6570a02 0x2662be824915de) (w 0x626225845301ed 0x40e380550131 0x24d42304055833a 0x1af44f540998a5a)) (q (w 0x85456a883c8317 0x155c251419d8aa6 0x17cc1a88726838f 0x10e407b45018b66) (w 0x10e41ef8a588ab7 0x124c278849887bf 0x5f424c44f18b0a 0x16425b417d857a)))) (q (q (q (w 0x17ce28a84b280b3 0x186e15e817914b9 0x8ba32bc93b045d 0x1b443198381090e) (w 0x13ac2a346718db2 0x6fc0c685f28a8f 0xad4477418d8b2e 0x142628489d08be7)) (q (w 0x1c1c2eb84eb037d 0x13ae2ea856f0b6e 0x26da2ebc50b142d 0x2502355c0d902a2) (w 0x2d344bc46bd90ea 0x2a2c0e684948dbf 0x18242ca85a4839b 0x251c3fc47078afa))) (q (q (w 0x3641be833b0456 0x1c2e5c687688677 0x1c1c3c847278f56 0x62a3b8c7a70e0f) (w 0x250a0c5c56f0b4e 0x251450047758a2e 0x1e4421289788f77 0x52c21189b70f56)) (q (w 0x108e1be876907f2 0xccc40f85330511 0x1edc3d186c501e6 0xf9c20c84110732) (w 0x1e6c3c987a106fa 0x8140c287128513 0x4dc12f87490482 0x2a54135846d02ae))))) (q (q (q (q (w 0x133c0ed832512b2 0x17542e884f315ba 0x1e7425e847b0ef2 0xd94524425f8f4a) (w 0x6741f8807e8e27 0x11b40ab84250e92 0x1c4c3d1836d12b2 0x2da410a82ad0552)) (q (w 0x97c2d385b51462 0x1e4436185950512 0x1e4c3d0837d0286 0x1eac27d84bd08f6) (w 0x1e943ce8769166a 0x15f43cd88ff0f3e 0x97e44a8756833b 0x1dc44b08423033a))) (q (q (w 0x2c2c3198b22833b 0x13fc23088770dde 0x2bf424e88df0e52 0x3d41be83e90d56) (w 0xa260a889df01e6 0xe6c366869f0529 0x5441be8289055a 0x17f4393879a8513)) (q (w 0x22620cec19d0c16 0x1434277832714d2 0xa5c1c086968847 0x3cc239c473052a) (w 0x14361be86eb01ea 0x1eaa225c44b0f45 0x2912361c57d1092 0x1c9e1be82991252)))) (q (q (q (w 0xa3c230827515fd 0x7fc10186970dca 0x3d4079850d067e 0x1aac4ef83e907ea) (w 0x120c3e4c37d02a2 0x97c3d08727085a 0x2d436848338f4a 0x20dc0e283b507a2)) (q (w 0x95205ac21501e6 0x2e3a0e2c5a50b2a 0x1e8a41bc21501e6 0x108c0aa89c907be) (w 0x16940e285670ad6 0x1dc41be88330f36 0x2584361819d0afa 0x1c9c21687c8833b))) (q (q (w 0x17041be80b4838b 0x182c385879a816b 0x6763c786c3033a 0x1dd21efc32509e5) (w 0xf7c2e844238a02 0xa060c9828087bf 0x1f32280c5151255 0x214228ac7e30fda)) (q (w 0x1af442e415382a6 0x1b0e0ce87a68d7b 0xe4a140c59f0501 0x18ac13380c507c2) (w 0xcc404540c58436 0xe4e2be84b48117 0x23fa1f0c59d0989 0x183455444b58afe)))))) (q (q (q (q (q (w 0x1c2e3078a02898b 0x2b620bec58b02f9 0xa6c1bf47278c1a 0x1dc614c894c86ff) (w 0x23a23bac405112d 0xa6457247c9852e 0x20e625f8ae89067 0x2b5241ec4bf15e5)) (q (w 0xe0c1f448438532 0x1eee25e87ba87d3 0x19a2283c4c10a0d 0xdf446e46698c1a) (w 0x676122819c90a3 0x21562be860b11fd 0x11b20cec19d0f21 0x1e422adc7130ab6))) (q (q (w 0x21243e84867848a 0x21d60ce857d0492 0x46c2ef85531599 0x1b8c3298633103e) (w 0x14ac29184610dde 0x71414482050406 0x5444ef80f501e6 0xab45b441c5885a)) (q (w 0x19c419d88510aa6 0xdf435583f507d2 0x10b40a889df01ea 0xcee5c6876c8513) (w 0x55c17985bf05e9 0x8143a5807706ee 0x12f43b681430a1a 0x1f0430586ad037a)))) (q (q (q (w 0x1eb43e380550676 0x15f412982490eb6 0x6741278875033a 0xcee5b087aa837b) (w 0x17421f4c2a71469 0xdbc2748a85064e 0x178c14286df1286 0xebc2cd85b30bfe)) (q (w 0x2ca21fac1bd0f9a 0x6f41fa87f7037a 0x2a04108867287eb 0x3c407980f51642) (w 0x6f427045238856 0x224c55a865e89c3 0x192c46f820303fe 0x148c08a87b70dd6))) (q (q (w 0x148e0a8837d0856 0x40e287f709c2 0x1fac3e6818f0fae 0x87458a44e1837a) (w 0x14ac15086a301d2 0x1434547861b12c6 0x1e340c784e10fca 0x7143fb87cd02a2)) (q (w 0x6f43f587d70002 0x1434295861c81d3 0x1fcc07487e7097a 0x1fac0a8800107ea) (w 0x2a8c3fb40e9837a 0xbca1fac7230de2 0x13a4163854d0352 0x56c36f83b306de))))) (q (q (q (q (w 0x1f9c14487f70bfe 0x1f5c1be867107ea 0x15843f587cd0002 0x6f407485850fca) (w 0x3c429189de8513 0x1fdc3f3818f1502 0xa243f981c5097a 0x1f340a880010fae)) (q (w 0x16143f285650fd6 0x1d943f181bd01d2 0x1a243f240e9837a 0x1a8c0a189df0c36) (w 0x1fdc105877301e2 0x63c1ba88b70f1a 0x1d943f5860d0f9a 0x1e3428481bd01d2))) (q (q (w 0x18343e68375116e 0xa420e2c1bd01d2 0x55c3a8807f07e2 0x3cc07a82c90276) (w 0x19c44ef83b301e2 0x43eb837d0d12 0x50c3f387eb0f9a 0x1d94361860d0ee6)) (q (w 0x4fa03fc1bd0f66 0xd4c1a885d304c2 0x151455686dd0d46 0x1c9c208841916e2) (w 0x1fc3f2828b09c6 0xdd445b878d04f6 0x1b0c074860d0f9a 0x1fda03fc1bd0f66)))) (q (q (q (w 0x71403fc07f0a2a 0x1ecc36180e908ae 0x50c4ef413b837a 0x82c344877301e2) (w 0x1e340c787230fee 0x1d943f5860d0f9a 0x16143f2807f037a 0x183445b813b0ac2)) (q (w 0x1b0c074845706ea 0x249a03fc1bd0f66 0x1dc209dc18f0b3e 0xab41c041c5842a) (w 0xccc2f287710e7a 0xa04120851904e6 0x1bc4077857709f2 0x3c407980f5058e))) (q (q (w 0x127c1be87fd0766 0x6aa130c18f0b3e 0x90413d820d12be 0xddc0ab813b0aee) (w 0x1dcc33584b90ea2 0x1d943d9878d0fae 0x63c2cf87f70fd6 0x714115413b884a)) (q (w 0x1b344298633165a 0x2d9c449822e838b 0xe6c5cc8403090e 0xedc00e81c50732) (w 0x10cc09d80f10d46 0xdf433882610862 0x115c3f580010fae 0x1fc24f86c301d2))))))) (q (q (q (q (q (q (w 0x1ecc3fb85c10f9a 0xa8209dc1bd0eca 0xb6c3518281043a 0x1f94547861b0e42) (w 0x1b0c3c687cd0276 0x115c28a807f037a 0x6f43d986c301d2 0x159c2b982408277)) (q (w 0x83621c8b46838b 0xb342a982fb0455 0x3d419f873d10ae 0x1f5c1be84a9016a) (w 0x425e87e508ae 0x17043e684fb0fd6 0x21443240b5837a 0x2acc24e84030556))) (q (q (w 0x80c0ff82751616 0x1dcc0a18473051e 0xdf407a833f0d2e 0x61c0de87eb0fae) (w 0x2d42188433106e 0x425e87d70fee 0x14540de87f30fd6 0x3a422b813b0fce)) (q (w 0x1fc3d987650d86 0x19c41db4085837a 0xb1c264828101e2 0x1f340c786f10966) (w 0x12f43f3837d0a2a 0x6f43f987eb0002 0x15842b285850fca 0x115c03f80850aba)))) (q (q (q (w 0x6f436187b301d2 0x412386c28003 0x1e9a000c1bd0f9a 0x50c3b9407f837a) (w 0x90c03f40858eca 0x600081bd0f9a 0xa3a03fc1430229 0xaf417840b58d7a)) (q (w 0x4ee58c875681d3 0x20c3c19d0f4d 0x182447f419d8eb2 0x90e2be8848837b) (w 0x93c0c382530339 0x2e0c3d94187830e 0x34a0cec1870002 0x6740c38001049a))) (q (q (w 0x80c0ff865e8003 0x61e50e876881a7 0x9f20cec2db0541 0x9362ff8a870a8e) (w 0x93612681670e45 0x13e412082730bc9 0x3c425b80ef0aee 0x207c47683b5058e)) (q (w 0x986216859f100e 0x5400c800f0549 0x15bc2b085d48503 0xa2e5af82f48513) (w 0x1e9a148c6090f4d 0x42cf88890b4a 0x1c22148c2910557 0x13043ff85df1306))))) (q (q (q (q (w 0x15443778745157a 0xa4412a42ad8536 0xb3640881148523 0x1ca442742fb81e2) (w 0xe1407982cc8667 0x1144018114859b 0x5bc118404581ea 0x222a19fcb23045e)) (q (w 0xd5c29282030a66 0x1a5c55e8461052a 0x1a2c449881f10b2 0x9d413b833f0d06) (w 0x1e4c0a88045016a 0xebc31787ab0f42 0xf341d940458f4a 0xede3528677134a))) (q (q (w 0xedc1e680f50769 0x2c2c05a43b78cee 0x11841ab83b707e3 0x1bbc591845d157a) (w 0x19243298893100e 0x1e94022811b0c96 0x1e843ce87ab0c5e 0x127c1d785fd0f26)) (q (w 0xaac3c787a702a2 0x182c42340458522 0x1e9c3cb879b0523 0x1162cf8001008a) (w 0x1d5a155c5b509e5 0x602022c791008a 0x13c40ec85cf0076 0xae423e85a5123e)))) (q (q (q (w 0x104c20d87a28303 0x1e5c2c88180876f 0x11fc00088890f4e 0x1a402f4045808a) (w 0x1a631e867880bf 0xb0c28e803b0749 0x100e28985fa87eb 0x1182239c273051d)) (q (w 0xb6c02f44a9954e 0xddc36d405f832e 0x412487dc89c3 0x56e124815a8a13) (w 0x100e3fb84730805 0x9243fb81510169 0x63c07881c504e6 0x207c25d44738b66))) (q (q (w 0x54408a8649100e 0x16cc23982490fee 0x222414485d502b6 0xa260c7859f0002) (w 0x9e2156c3830559 0x11ce0ff82798362 0x106c36e44bb8386 0x2d43fb450d8826)) (q (w 0xbec1208a8104e6 0xbee11582110ab2 0x3c437584bb0c99 0x1fdc1268a810fe6) (w 0xbec1088213085a 0x8bc0c7859f0456 0x11412481510fd6 0x22cc0ed826a85f7)))))) (q (q (q (q (q (w 0xa3c13982410436 0x117407883e70512 0x167c0ad8151022a 0x10b4201415b831e) (w 0x1734286845d084a 0x982144c59f07ce 0x1fdc30a851f055a 0x1f62156c18f093e)) (q (w 0x1d4402f818d00de 0x15dc10d821d06be 0xab41268a810fe6 0x17e3c6818f08c2) (w 0x63c0ec81d30355 0x73c0ea81aa80df 0x86c0df806f0bb2 0x1fdc2d98a81050e))) (q (q (w 0xa2402f8425085a 0x46c08a806101e2 0x56c124878d02a2 0x18cc32888590d2e) (w 0xbec341868b1126 0x14240c780011112 0x9243f1405f808a 0x1eca02fc04500be)) (q (w 0x17e022805f0492 0x18cc14a81ff067d 0x1f0c23086ef0d3e 0x67c1798a2706aa) (w 0x1f1c3dc807d0346 0x80c04181ca80df 0x9d4585884b107a 0x5bc05a822f04ee)))) (q (q (q (w 0xbf433b876d0c52 0xacc07b87c30792 0xbcc17a82d30572 0xd541ab874b00ee) (w 0x1ee455e84611236 0x20e3e587d10f8e 0x18414a8a39045d 0x1a7c32986330236)) (q (w 0x3d403780830dde 0xb343e580010f7a 0x1be3e8842d02a2 0x192444988071025) (w 0x1bc041c1150c96 0x17f430487d1085a 0x1eb43e0815111fe 0x2224022805f0f9a))) (q (q (w 0x1e1c36e405f8002 0x9aa037c5710b6a 0x76c13d82410436 0x1c4c03785d50ba2) (w 0x9243c6818f0b3e 0xdac473415b882e 0x83c45b85d1098a 0x167c275820b03b6)) (q (w 0x636124878d031e 0x63443f81371425 0x222412487dd082e 0x1d414541378002) (w 0x1a8c03782bb0c36 0x105c124815b0e26 0x222412487dd026e 0x28240ce406f8002))))) (q (q (q (q (w 0x15dc2bc821d0de2 0x224c59e833e826f 0x1a5434b8553103e 0x1dcc0a1828f10ba) (w 0x240c12087e504e6 0x63c2cf80f101ea 0x1fcc3fb87d70fd6 0x1e343ee8417026e)) (q (w 0x56e00088890492 0x167c120827316a1 0x1e3420b8137031e 0xb4c5b941378492) (w 0x282417882f50712 0x4dc35182bb00ea 0x9243ee841702b6 0x18043d980011112))) (q (q (w 0x1be03782490c1a 0x1f343de85910521 0x114000805f00de 0x1fc575828e80bf) (w 0x80c585406f8286 0x1be53f806e826f 0x56e23f81790a39 0x13e4077856d129d)) (q (w 0x15443ff85df04e6 0x201c2cf842d04c2 0xa84378418d903e 0x4dc14a419d854a) (w 0x942474137851e 0x1e1c2b889d28397 0x84c11541cf89d2 0x17c33f876483ab)))) (q (q (q (w 0xddc17a4045808a 0x8bc0e1829480bf 0x86e2fe88fe8417 0x22ac1d6424d8b0e) (w 0x3443b94261882e 0x1da2143c04504f7 0xa2e022828981a2 0xc3400a8019053d)) (q (w 0x1eca148c2c3057e 0x1db41248287850e 0x1ef2022c04501a2 0xa6c47642ad8492) (w 0xc34150429b8532 0xaec159838b0712 0xbd41d382d305b6 0x58c15142fb85e6))) (q (q (w 0x15d41c584b700a2 0xe9c1d2803305ca 0xa2a17dc59105f6 0x15f40de4045808a) (w 0xa2e31a87ac837b 0x7ba022c045050e 0xcc051428789f2 0xe0c1da40338072)) (q (w 0x100e1ab8676875b 0x11446b80450ec9 0x131610287488977 0x286a275c21d0481) (w 0x161c27182b914f2 0x104c1c483a28a13 0x34404145158b0e 0xa8c07583aa8a3b)))))))))) (q (q (q (w 0xc3400c800f002a 0xeae2c384ef0522 0x1dda291c55911d9 0x195c08d45478b2a) (w 0xaba2b6c0d10acb 0xd9423645cd8d4e 0x174e05b80ea8ba3 0x291a2ecc36d08d9)) (q (w 0x275444389bf0ade 0x292c4b9456f89c6 0xc3415145e38b0e 0x112e229844a8c2b) (w 0xd2229c3fd08c5 0x52c3b440358126 0x96611182588c3b 0x1032229c35908a5))) (q (q (w 0x201c254440d9582 0x13043f844a9903e 0xed402488328983 0xfb439440498766) (w 0x14ca31ac46108ba 0xda4535465789f6 0x35406686288cd7 0xbbe15c82ee8ce3)) (q (w 0x72e45a816f0395 0x1ba339c00f0545 0x59c23e406f81a2 0x161c0e7468982c2) (w 0x14c17541cf882e 0x6ab85ea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(3,6896247072203837819571025601413124),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(25,7674732831760427630725),(26,66800826311576018872311944),(30,7342691439533838475398),(34,9335092931777203462169),(35,13208337187768711176199),(36,6936846558568276579038940627583052),(40,1108012517093875847),(42,761166618121920597),(44,9076838540037124710535),(47,123708212650120),(49,10330320810210796642311),(52,1211526577771626540),(55,6491133728866618325270760431788057),(56,13758505093),(62,1121523314164293729),(63,1261023840260243476),(65,28412966733120985182158868),(66,16644243489),(69,15905980557),(71,119688268305299409180672066),(72,7674633757517434462344),(74,8486470664935945076903),(76,279807698323500492044639010848),(82,1955580069388444942356),(86,382845004546236437),(88,12544200348019135275027),(90,4685896367175616430100),(98,41543324348218522390642658449754120375),(103,14020966716625668907040),(105,1842034377115516977),(109,138553499295951),(111,633902378359595182179548192902),(115,959382182505652377),(116,125907370049669),(118,116560313385109),(119,130857387475110),(123,119860593524918),(155,14906410433264648798240),(157,92369177976853),(158,5172633493308612027649046307143830),(167,12987016787981905371153),(169,436900846270545937),(173,1040457422299537541),(174,161631296610310),(175,218259904036963),(178,102266796662933),(184,1315106069726666756),(190,125909249466501),(191,810742502202318980),(192,5132066198221377685491792622289064),(193,1026919682362613892),(195,1387201049911533618),(196,140202699489462),(197,115461677160245397711233118),(198,124830114095222515898785879),(200,1040455773166313607),(202,9187519004481194483847),(204,74357461319984127709347974),(205,1144052860663316666),(206,69822218352273219801628804),(208,100067437764742),(216,1806001728584532012),(221,1157563659545469103),(222,139104932995303),(223,102266259734690),(226,1130507972356915350),(227,13208364209916567142451),(229,7221231096757792477544315527307269),(230,73753182891143742128267432),(231,1139543211977121997),(234,169328750534676),(238,120960574496901),(240,13577312602188096593959),(242,886461786031288140784453672992),(244,122060220211335),(245,13208337187768711503919),(246,1139547060267884750),(247,1148555359906676919),(249,2039961),(252,131957436235919),(256,18611342099260499994968268333337944110),(260,20605184100368234344513846969725632540),(261,11807303344999421444116),(262,136354543165644),(268,7748447747163028619411),(269,1148557009912496359),(272,1144045712428351662),(275,227796987340456418969676578828),(280,6247244621162274576897000062631940),(289,17114833145),(294,1148557009912389845),(300,136350717378613),(303,16711483416),(304,9445872508401511735444),(305,9076897086833086128283),(306,1441214010481057824),(310,16912982196),(311,176475173437460),(312,1121523314164293758),(316,4649056922773817245740),(317,136342998818837),(318,1148522920622260386),(319,77380661402831873436385442),(320,124809201172684),(321,1153054011597529264),(323,1148555358832615535),(324,92362533707797),(325,16711581748),(326,1720550988039798831),(328,1031444175731146949),(329,886471457437845056170932953120),(333,1540300898059345987),(334,138554573168781),(335,887298196832829572),(336,896305396087570564),(337,950348591616016516),(338,124804368744580),(341,633901773675297423283573186764),(342,136903426121812),(343,1459212463857246212),(344,1468220762757849127),(354,1026937276964839556),(358,3468379716618840866835),(359,92368775725188),(368,1035945575865442438),(375,1031441426616467592),(381,75264635322571110884180116),(382,15053020595190753755202),(384,923326993851793540),(386,932334193106534532),(388,9408974517204422500559),(389,986377388634980484),(390,119860593524899),(397,15385147574503235821645),(400,127008023093384),(407,1035950524204638342),(409,8702163913194689032935436039241760),(412,13208337187768711651407),(413,1121530462734712958),(414,115465033918169381509677135),(415,762603104460553606615871422470),(429,12987070831176427241489),(433,277330608654923736974124138512),(447,32039670540121858879045636),(448,1878047778421514260),(457,1148557009912176828),(466,120960574849172),(469,5132036482521614609740739795910808),(470,1540282755714834454),(475,1139532216055480488),(480,122060220711062),(483,123709488226454),(489,247614304797877565876598923268),(490,29319919505397767626555414),(495,633901773896676373164203933905),(496,130857387729111),(500,12544781373947744239636),(504,1000293939048493137726198251540),(506,1031448574247477381),(513,1002765587886708778216215642178),(517,139654688219262),(518,2515281262251981731506388558430236),(526,138553499295956),(529,633902378470275652120437309614),(549,140202699489448),(553,12987016787980898795549),(557,12987079838376689066064),(569,38085332759437676372172844),(574,125909249728676),(576,15436906723),(578,1148557009844887648),(587,129757741613220),(590,1823994134176776196),(592,9076838540037124972679),(596,1022644862607760090003017424928),(598,16711598233),(599,131404995559591),(602,140754200355045),(604,16644120592),(605,1139537711398584407),(608,210023767433310),(609,1139536614974136489),(610,92368641335345),(611,1135037413527748780),(612,1144046262788087982),(613,13960265861),(614,1144046262788341966),(621,37783433336941040001228877),(622,1711436586065633325),(623,2271899778577775274351287710793772),(624,140752589652113),(629,9076653868810755031187),(632,76473007717332334281031812),(633,633901773896676373164203933900),(634,1135039063399170220),(635,1144045712428294318),(640,1148544913941913775),(641,14093884496543895789647),(642,21104030009139818081447655068085469228),(643,945824577910313307724025806892),(644,1139543212245557396),(646,1139547059999383758),(648,633902378359595188227398795426),(650,139102919499972),(651,1080995317645164718),(652,1144046262788145326),(653,140754200223957),(654,28412966733120985450618902),(657,12618144956902162350131),(665,1720444884026613847),(666,13577312604388730871825),(675,16712130662),(682,13208364209916567248966),(685,9445746396615688159414),(690,1955517018993661739016),(694,1955517018993930215432),(695,633901773859782885566607753384),(726,208915598770235),(728,210015244632123),(735,9445746390018014355616),(737,127008492937429),(742,1837514832556367876),(744,1153045214564942031),(745,810731505945059460),(747,1108018014988288207),(748,1153045214564942029),(749,1387155418031472665),(753,9445872513349314060436),(756,176480005750876),(757,77682892848727232232439986),(761,1139544861513105613),(763,1153061708313116862),(764,563017029335293981),(778,65894242622850078675615876),(780,1751936540138848260),(781,1099005318040723589),(782,11275083809),(783,1787965337157812228),(784,4686036006804967432230),(785,1769972931565568044),(786,14352044320389790793794),(787,3318039),(788,1842008532686258180),(789,75566866777478066511241399),(790,562996686222671901),(791,1144031964371361887),(792,75566940623001156706558099),(793,3547445),(794,8276094662233603991441753449431069),(796,3318025),(797,999887088206897294),(798,3318029),(799,3481873),(800,14499618272979467206722),(801,16019595419598276392026124),(802,12987079838376621506589),(803,3514653),(806,279240770760917012),(807,136904634081382),(808,3514649),(809,3547417),(810,1927609366165757972),(811,14093884491596093415511),(812,3318043),(813,3350811),(814,3416349),(815,1842030525603495980),(816,14020088513050473963612),(817,3547421),(818,14093884496544566927422),(819,3252517),(820,626471413245747492231690371241),(821,127007485730952),(822,3252519),(824,15089733919008555704326),(825,65894242622850079749456006),(826,1783483730447679532),(827,14942340130748496445506),(828,1819512527466643500),(829,140202162667673),(830,1878068121400131634),(831,16711491608),(834,1108007568553975958),(835,4612235516959112183828),(836,15369674915),(838,125908847091925),(841,954843394345042004),(844,1445673074249859080),(847,3547457),(848,3252551),(849,136351724003460),(850,3318087),(853,13960249479),(855,136905305170032),(856,1080944183911415920),(857,100065357119620),(858,14610298737421724516418),(859,684627416702812184),(860,810728206269186100),(861,125908377272456),(864,1085493419378909320),(867,1148555905367113890),(868,1013430876867526816),(869,4612172453921891459101),(871,1878069769794920477),(873,3449175),(874,38387564214341333061787654),(875,3514711),(878,136354073264332),(879,9445881522749135487159),(880,4612068853535994019869),(883,29319919473846178935898120),(885,216190375977730068),(886,1040455772025577638),(889,3416421),(890,3449189),(891,3481957),(894,37783433377478384785596454),(896,3449191),(899,139104932995240),(901,1121528813467713696),(902,76171182104325592368906373),(905,140752589652175),(906,3481969),(907,959359089875525766),(908,1661881595122647120),(909,3023169),(910,1139543212245418148),(911,9445818456959444811983),(914,1747442840008957956),(916,123314603042287727034376258),(918,175925081907225),(919,111225344864159682825683021),(924,229251731570708),(925,3383655),(931,1130538760830238870),(934,12987079838376621940768),(942,9003096601389706879145),(943,633902378470248625024578281678),(949,98961750958101),(951,954809304047886357),(954,562996686088282132),(957,9408956492909435797708),(958,130305886814344),(960,1108003719121903763),(961,140202162667727),(963,139102516822221),(964,136354408882380),(965,9003042556543770403012),(970,1139547059596730551),(977,119860593524904),(983,13208440776058035019846),(984,1117010918779699332),(986,13134568226422339821604),(989,34156213174254881670037540),(996,32040223973969267557703684),(1001,12987016787981436035104),(1002,15101255815),(1004,136349240836228),(1005,981901280825409620),(1012,1080983771162443888),(1014,140204712927415),(1015,25503432811),(1020,12618036870511105556559),(1021,1720444885033271358),(1022,1540282755446382614),(1024,279807698323500494243930701892),(1026,1148536116574019782),(1027,3383639),(1028,3416445),(1029,194072191795292),(1030,37783433354953239219109920),(1031,1153061708313116883),(1034,1148557009912430812),(1035,9445881522748665798861),(1036,12544348967910376710169),(1037,1148541614467727510),(1038,14093884491596093440062),(1039,3383679),(1040,3137917),(1041,10330559503190271901704),(1042,1098995421160833157),(1043,117112082702469),(1044,1661896990164656229),(1045,309521886228302930912586989648),(1046,1387137825643929625),(1047,1387154318519672857),(1048,9445872512251077689564),(1050,2892061),(1052,309519165997544756919495245870),(1053,572025878327312416),(1055,124825649627337670324174870),(1056,38387896273767753061204000),(1057,262474421489161483201370275844),(1058,139104933036273),(1059,140754200477909),(1062,1855536379099480096),(1065,3416405),(1066,139104932913377),(1067,14093884496544566927454),(1068,3514721),(1069,436900847075852320),(1070,279252317310812180),(1071,127008023134358),(1072,1720444885033402462),(1073,3449173),(1074,227806659927749071908561387532),(1075,16711590056),(1076,122609439654024),(1077,194067359481876),(1078,1099002018432434381),(1079,1253428),(1080,936857587298787463),(1081,1711437685778686053),(1083,4685968442362444513312),(1084,4686022494354065981472),(1085,4686035991410394767380),(1086,120960574922900),(1087,1153054010859290784),(1088,945882303675396962261567692846),(1090,3023207),(1092,16980549716),(1093,262470492037476332793191841836),(1094,563000536660877337),(1095,633902378211998707192077582498),(1096,968383332164452484),(1097,3416373),(1098,16711483545),(1101,135254360342663),(1102,38388006967746293205270608),(1103,3514709),(1104,1108003719122149526),(1105,1139534415481462938),(1106,9445872500154973159629),(1107,1531270607113969684),(1108,1153061707440586912),(1109,125908847075476),(1110,208915598762076),(1111,9445818464105330745541),(1112,118211393142934),(1116,85838345315523856779345932),(1117,3121461),(1118,13245334269153927553118),(1119,37783433305389451108917273),(1120,127008023117960),(1121,169882936098908),(1122,4612235508163019046932),(1123,1711437685778554909),(1124,96723511387633340936585424),(1126,106389051217826614903808017),(1127,1121523316177813670),(1128,1878069770264682516),(1129,208915598639163),(1130,1589839394112970772),(1131,16711352344),(1132,169330361147412),(1133,9445881522749001547998),(1136,76171329727819428086251716),(1137,210565000568924),(1138,4612235510914549547037),(1141,940942028867029695485772079140),(1145,118210789040275),(1146,4686035998007800537158),(1147,76473634987712128990462130),(1149,208915733127260),(1150,4612172460519632535584),(1151,140754200461543),(1152,1080989267109322861),(1154,1117010917370028164),(1156,563017030140674077),(1157,12544200349122673680409),(1158,77380550699847784177729740),(1159,1544788004811014176),(1160,4686035992510107721753),(1161,563017030878871584),(1162,1085498366040080493),(1163,563017030878756896),(1164,1711436586065731629),(1166,633901470742785174533928779980),(1167,1121526064957112516),(1168,12617996332616565071891),(1169,4949474988139360190908788021829652),(1170,6641584539998488272921),(1173,1071983720276615343),(1174,13154451537),(1175,37783433354950489835978772),(1176,6896281739058667973788143892611076),(1177,114861087508179586827198532),(1179,1261083214357930004),(1180,140754200477925),(1182,11363577184513824161817),(1183,9408979023553701462238),(1188,92367366103125),(1189,12987070831177568067609),(1193,563003285439946777),(1194,108203546882508916916019270),(1195,1153045214430601376),(1197,1711436586065731685),(1198,62871448287302216013889668),(1202,1153054011731746992),(1203,1013430327111630998),(1205,127008761372838),(1206,13208364209916567396390),(1207,132506252263560),(1208,314470019275912684102266372134),(1210,1099010815599329485),(1211,6715177852163030925365),(1212,1153061709319749815),(1213,1153061709319692471),(1214,140202431144134),(1215,13134568226422474448964),(1216,1139531666433941652),(1218,108312969494662),(1219,127008023158934),(1220,9076766462650871070886),(1221,76171329655755785862004884),(1222,8043748802220791185540),(1223,136347831246941),(1224,9150584977888808198276),(1225,136355616866513),(1226,563012082002665504),(1227,4686035998008270356512),(1229,9408961006405741690977),(1231,122408425186410819356295234),(1232,119688342092277903713206338),(1233,1585335794821480477),(1235,9482774998799712166054),(1236,118211795656837),(1237,114362967720069),(1238,1026937277233332422),(1239,11363649242107861958661),(1240,135254360342735),(1241,1945608371512672288),(1242,9002970490152766840979),(1244,633902378359595187678180262094),(1245,122060220588167),(1246,8523395679379461947524),(1248,140204444647665),(1249,1144046262788169902),(1250,12544240884268098854917),(1251,1148554810352263394),(1253,1616862093603905637),(1254,1121513419298078868),(1255,127008022913171),(1257,76473782561672966145056988),(1258,9445872513900143747292),(1259,6198678034644267057172),(1260,29319919527919614859411478),(1261,14056855885013754445856),(1262,138549740183645),(1264,896308694622478468),(1265,7785255666367503343748),(1266,14429511775),(1267,37782510954696409709019158),(1268,37783101313559912312471569),(1269,1121527164602957921),(1271,1121526065091354820),(1272,1108003720128938134),(1273,9187519006128649724039),(1274,127008023118020),(1275,1098999269787607236),(1276,1148557009912316094),(1278,125908847075538),(1279,968391031162069127),(1280,13134590746619634556964),(1281,1153054010859307168),(1282,75566940623003906559590578),(1283,9224493560170953719986),(1284,1098999269653364869),(1285,1121517267790217349),(1286,12986944727638283100185),(1289,1153054010859307228),(1290,1013431976714698897),(1293,125908377288852),(1294,1387155418031472669),(1295,1040449725517054102),(1296,8449559153044570308740),(1297,127008023019656),(1298,1787984030600568836),(1299,127008962683044),(1300,129757741752484),(1301,2924853),(1302,1108003719927685270),(1303,1121518367436087446),(1304,4501446951832146821140),(1305,139104933036257),(1307,1098995421161300116),(1309,1013427027905642644),(1310,1153061707440586897),(1311,1108007568553951367),(1312,1121518367436087431),(1313,1121530463808921815),(1318,169334790578229),(1319,139102651064525),(1320,1098998719897100436),(1321,127006747459719),(1322,9445881507354093740240),(1323,125359158239381),(1325,125908376821907),(1326,1099005318040944804),(1328,38387453493361538668937248),(1330,125908377272518),(1331,1085493418707820751),(1334,175928370511901),(1335,1004416529646256264),(1336,125908511531156),(1337,135254628819094),(1338,1108007568822427798),(1339,1121517267924459668),(1340,1099008066820137156),(1341,132506252247176),(1342,7932955736241568268438),(1344,1148518522240155798),(1345,633898146307475206246034358448),(1346,1076486769141743812),(1348,1148548762367180998),(1349,73753182891143742128226472),(1350,9408979023553500029150),(1352,38388006954232195318513696),(1353,123709689569415),(1354,633901773896676362166604251298),(1355,75566940623003356736667826),(1356,14093884498193632993367),(1357,1031445275242807444),(1358,1108012517094137991),(1360,5436399685),(1362,2941237),(1366,1085469776657326242),(1367,1148557009912447198),(1369,2576128491667288936085707345477676),(1370,1387155418434150425),(1371,9408979023552627589310),(1372,633901773896676373163666931885),(1373,1022438075987951764),(1374,1585320401457225760),(1375,139104932995287),(1376,12876304794493026664514),(1377,262463237744553761983627837444),(1378,1071983719337337015),(1379,1085498366040055973),(1380,38387564200851427920691238),(1381,2435051291319650533380),(1383,3910970977696532979718),(1387,122060220588179),(1389,116551789518869),(1390,12685050031),(1391,119687567288493311217205314),(1392,990909029970133125),(1395,14093884498193834369086),(1398,9445881521099733999799),(1402,25703202864),(1403,4686036006804967112752),(1404,122060220833975),(1405,8276094665860639745236720700375072),(1406,15089828501747556081668),(1408,8301827554674377588872),(1409,14093884498193834369118),(1410,175928370511897),(1411,118211795673183),(1412,9445746397716004733073),(1413,1819524075560099884),(1415,15976758422209103831069),(1416,999908529421893767),(1417,8438495061204280295303905735229444),(1425,1387164214124453908),(1427,1099008066954502340),(1429,819754098429173781),(1431,14020912673430140526628),(1432,108864805871769),(1435,1932095923027591238),(1436,175929444253743),(1438,14093884496544566591535),(1442,12282306612),(1446,140204377366732),(1449,1116976278860898357),(1451,2150175607069896720337864199553028),(1452,111225344864161882049978405),(1453,34155954870289456265691158),(1454,132506520756388),(1456,140204444647649),(1457,1148554259522642124),(1458,609139345632452554493869236386),(1462,1035945575193837702),(1463,138555176591484),(1466,8264961068879241977881),(1468,76171329727819427079618756),(1469,6715186868708134502420),(1474,135805055565988),(1476,1153054010858930285),(1477,9445818456959310471328),(1481,1153054011597365424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601279,get4 s2601279 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601279 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab607a82cb0771 0x20fa35ec3851241 0xbd2361c0f50596 0x15ac54e46db834e) (w 0x8d40d546f18aea 0x1c8612487a08e13 0x170c56285ed11fd 0x42c1e047238b02)) (q (w 0x1d662b183be8e4f 0xe62390c7210fd5 0x36408a477191b2 0x1c8639087c68eef) (w 0xbfc1b78221158d 0x103c23747ad8366 0x18043af47b78872 0xf7c0be87d88ebf))) (q (q (w 0xf7a3f8c3750faa 0x10442da837513fa 0x2ae43f8826a8fff 0x29d42ae85690baa) (w 0x228c09981290256 0xdd423885b50606 0x1ffa095c41108da 0x4ce3ee88890712)) (q (w 0x4cc000812b0fc1 0x14c2095c41108da 0x16543df41338e36 0xdd41ef89390b26) (w 0x14c62da84110afa 0x15ac2ca87ff0f79 0x41ba83df1272 0x16d4095857d0a62)))) (q (q (q (w 0x12ca095c41108da 0x1a404343df847e 0x14c60ab8b0880d3 0x2a2a38dc2d1077d) (w 0x1e620ebc49503ae 0x10ec38d47f18002 0x2b5c26582a28e37 0xd94168871b1376)) (q (w 0x1e5a3ffc43b0b42 0x15d41df47f18fe2 0x200e2c28499170a 0x20c2408c5991519) (w 0x10d409548138aba 0x1d662ae87589063 0xa7a3a3c5670e8d 0x452419c10d020a))) (q (q (w 0x2ada010c1190042 0x24c241bc599087a 0x271408a811b0086 0x10c012837e907b) (w 0x45408d839f0732 0x7f40ff836286ff 0xa8415183be83fb 0x212612982ce907f)) (q (w 0x212e3df80010f79 0x1e5a397c3590e5d 0x1654576484f8492 0x109443048518c0a) (w 0x58c0b384b690eb 0x59e3c2859d05ae 0x1e323c2c60f11fd 0x5c00680131092))))) (q (q (q (q (w 0x163c2fe84229093 0x1d5642487548847 0x1722408c43d1021 0xa9c24483a507ce) (w 0x220e45d88c69093 0xb3a443c41512ad 0xac425148978492 0x5c3ec42b1894a)) (q (w 0x26ba44cc013001a 0x5bc44986f30f6a 0x225e44b86b28f6b 0x2264009800d002e) (w 0x12cc5b084c8801b 0x4e2c8857f119e 0x13ec2d488290a5d 0xa52414c4d1097a))) (q (q (w 0xc3244cc205029a 0xf12186c415081e 0x3415182a10216 0x228e3ec86b30b26) (w 0x22ce150829f05e1 0x12dc25881f50a31 0x1ad435082b0916b 0x232e2c683a2916f)) (q (w 0x2b2a46cc57f11c1 0x16043ec48dd81e6 0xea459880ea91bf 0x88c15182a1053e) (w 0x237e00688df059e 0x36444c814d0d31 0x1e403b86b70036 0x237c34982f100c2)))) (q (q (q (w 0x34150829f059e 0x15625e80548037 0x1f6400d824f0d71 0x10ec51f401b859e) (w 0x1a6621a8a3e8d27 0x238235bc6010255 0x171235cc2eb0f16 0x3941d4478b9072)) (q (w 0x11ec0f581e481cb 0x1fa4007801a83cb 0xdb4549801903d7 0x237e16989ac8fd3) (w 0x239e4498809165d 0x118a474c4071115 0x18417948ed87f6 0x15b60a1856c91df))) (q (q (w 0x23c650d82b91441 0x1ccc114855312b5 0x280437d86f70c66 0xe1c4e646f789a2) (w 0x23e620587aa8df7 0x40c53949038fee 0xfc01d89cc920f 0xc8c17a491b870e)) (q (w 0x29bc1e049218746 0xf5c1a58290924f 0x16741c389bd078a 0xd341a883c09253) (w 0x16602c81989263 0x2e2a0ccc58d1369 0x3441174935882a 0x6661c581989277)))))) (q (q (q (q (q (w 0x1a0407a8063040d 0x78c33c8623093a 0xa52031c295051e 0x10d453a4147828e) (w 0x1a062bf8a5c840f 0xe9a072c2bb01c9 0x38e2c6838b01c6 0x16363778b0f0dc9)) (q (w 0x250601d80bb0541 0x265a276c4ed1725 0xb440074943885a 0xd2446f4945931a) (w 0x251e25888b505fe 0x14ae530852b10ed 0x236243bc2bf1475 0x15a42bf886d0572))) (q (q (w 0x17a40a3494d8ad6 0x253e4e587ae8bd3 0x2546498813508e9 0x19044d085af10ad) (w 0x902350c6a90d42 0x128c0c282c71142 0xa4c45b46a9894a 0x40c41f42938fa6)) (q (w 0x3aa084c9bd0212 0x42c12a483f8012 0x15844e340fb81f6 0x26e245bc8ff1143) (w 0x1d642af82d105ae 0x164c302843d16c2 0x256616f89fe92af 0x13444afc4bd12fd)))) (q (q (q (w 0x258e2c088fe92c3 0x207c350c6a10561 0x1740d049698e76 0x15ea0d0c4b10966) (w 0x2dc05d83c307ba 0x24a4060857a92e7 0x25cc1d383a907b2 0x11fc2ce8589070e)) (q (w 0x13962728b268183 0x2012174c2e90749 0xa2c3d94805901e 0xd241a288048f67) (w 0x203e2c78938900b 0x24a62c98387077d 0x286c15c857511b1 0x23361af88cc91b3))) (q (q (w 0x6a4c1c02b0f91 0x7d425b498d8206 0x14642ce82d708fe 0x1ac17644cd899a) (w 0x12e0258ace932f 0x1d7a4ccc3771479 0x1cc4f1475f887a 0xa4e3a6829280e7)) (q (w 0x143c2268599127d 0x267616f8a1e927f 0xa82442c8850a59 0x24a45208a2f016e) (w 0x20fe008883e9343 0xf61d1803d07c9 0x26e24d2c55f07c9 0x16041d149af8b72))))) (q (q (q (q (w 0x205e2ff8816936b 0x17d454a81f711b5 0x268453b48db8b66 0x236a4dbc3871416) (w 0x23924dec5870bfe 0x202449949bf8b52 0x7dc28c49338de6 0xaec4198986938b)) (q (w 0x12dc17286809393 0x164423f81a3034e 0x2c2c18f867693a3 0x17842e285c70866) (w 0x207c39b853310c2 0x277e2d486830c66 0x152c2f885bb1559 0x12a621684a88b77))) (q (q (w 0x1282472c14b11c9 0x12ca4f1c59f05b6 0x31411e827d138a 0x8fc10c49ed8b3e) (w 0x24ac0fb82408433 0x27b20fbc59f0326 0xd3412e801912ea 0x11fc2cf86ed0482)) (q (w 0x6d400b858b042e 0x30c1c7838b0ae2 0x175c00c40c38722 0x126424a832909ea) (w 0x314134823304bb 0x6d42c5847f0b3e 0xe441c7838b0ae2 0x8f406184b2818b)))) (q (q (q (w 0x30e23f859f018a 0xd3426489750031 0x1b1c2de86ed0966 0x11fc10b80c30af6) (w 0x6e400b858b0b3e 0x8d412e40c5836a 0x16dc2de80c50432 0x6d4061857b04c6)) (q (w 0x162c10b847f0b3e 0x63c12287a68187 0x125427389c4818b 0x15ec0df82350bde) (w 0x2dc05e81f70482 0x30c00b858b042e 0x31425986ed069a 0x8da062c59f08fe))) (q (q (w 0x162c0bd849503b6 0x6fc08081f682f7 0x5c06180c502f6 0x278a061c21708fe) (w 0x67416740c588fe 0x11fc0be80c3018a 0x30c122878c8187 0x31600d86b08187)) (q (w 0x5ee2cf82df0941 0x14620cec38d11ed 0x9e20edc19b060e 0x1e620fbc1ff0406) (w 0x3743ba42178216 0xa4424942198c5a 0x43f042338b12 0x20fc1d442378fba))))))) (q (q (q (q (q (q (w 0x10543d142418712 0x15d44e6425d881e 0x14ec03d802f13d6 0x98e17582f106f2) (w 0xbd2134c0e10fb1 0x222a148c2b306de 0xa3c2e481e3062a 0x33e06788d3052a)) (q (w 0x281218ac1411151 0x105436e44a18b12 0x180c45b4571881e 0x167e21f8af88b17) (w 0x25022dbc4370d6d 0x16142f945d782c2 0x176620a85d88b0b 0x178a2f7c38d0d31))) (q (q (w 0x113440245e38c16 0x18b62d089888be7 0x15ba17dc58105f5 0x1674084456f8afe) (w 0x4e23f80128213 0x8222cec2ff11bd 0x6bc0fe42098626 0x6062bf8180835f)) (q (w 0x251a0d7c1af0401 0x168435441fd8b22 0x33e45680ce8403 0x1a663c782190ed1) (w 0x260a354c2190ed9 0x1ac61cb8399115a 0x223a272c2b509c9 0x243235bc59b04fa)))) (q (q (q (w 0xf2c2e3478f915e 0x1d6446d48058b56 0x1982447c43d0c02 0xaf424c48a98b52) (w 0x1f444a787c2915b 0x6cc11048af8f9e 0x24341418351098e 0x23fc4b78a650352)) (q (w 0x15ac2c0886d06ea 0x4d440d48b7908e 0x28bc1038420826b 0x2dbc3d448d38b26) (w 0xbac19389ac91bf 0x24ae2df8a7a91ef 0x27f24a0c6051331 0x12a24a3c389081e))) (q (q (w 0x260e32486530dde 0x1fd24c4c2490f51 0xa2a4ccc7a916de 0x2b7c31a428b849e) (w 0x27b621f8108938b 0x109c17e872911d9 0x284a476cafb0856 0x8140a349fb8c0e)) (q (w 0x27fe1bb8a14828f 0x24643c58b0b1679 0x1a5434b881f1012 0x101c2d48677026e) (w 0x18ec07543f387e6 0x189631287248c77 0x16c2392c1a90505 0x133c40f854509f2))))) (q (q (q (q (w 0x16a414789130d2a 0x1c9453d478b84ea 0x290a392c327065a 0x1d417a4a058afe) (w 0x1d44d54a0f857a 0x2884018847c9357 0x13742834a118aea 0x7160e285fa942f)) (q (w 0x18aa2fdc3ff1419 0x2382315c1bf0d8e 0x1a12363c493065a 0x28362cd810b08a2) (w 0x28661ff80cf08c5 0x129c27c81850389 0x28620e2c59b0946 0x1d745b244a78296))) (q (q (w 0x16f623f855f0b7a 0x141a183c307135d 0x52283c5af0852 0x18922f7c5ef0d26) (w 0x1834452402b8056 0x222c59e84de8d27 0xd063fd85e10682 0x215a2f0c44d0ef5)) (q (w 0xcf4024477b92aa 0xcbc0298a7a8ff7 0x24ea452c3750b7e 0x1f5406248839106) (w 0x16642238a7492ab 0x286620288c2935f 0xf1a43ec41510f9 0xb541754a1f8206)))) (q (q (q (w 0x288601782f485ab 0x28d608681050189 0x132a51cc43d0d6d 0x1dac3b74a3b85ae) (w 0x12bc4ae476b8f66 0xa8417544af832e 0x41608681051066 0x64086c29f05d5)) (q (w 0x4141038945002a 0x222a082c5a10ffe 0xbc182476f8b5a 0x14161fd85048fff) (w 0x22643a581571601 0x17140d187370d3e 0x1f4430985a90026 0x1f2c0d9867f096a))) (q (q (w 0x74c267875d053a 0x1f3c2bf8175092a 0x1ef20e9c47f0986 0x2d843e0895308fa) (w 0x5d426187cf03a6 0x1ecc33f847f0afe 0xafc27a4175849e 0x11fc2bf8681092a)) (q (w 0x12443be84f483a7 0xa7415c891e853b 0x254c3de81d3034e 0x2d8412187c10f9e) (w 0x1ecc33f847f0afe 0x1efa14ec175049e 0x1cdc4db891913be 0x8bc25086330376)))))) (q (q (q (q (q (w 0xe241d380c902ca 0x1dfc3dc857f081e 0x13e40b487cb0f8e 0x164425984c90372) (w 0x184c0cf88cf08fe 0x16a412787b3096a 0x59614e87d10f9e 0x6ee2e288bb045d)) (q (w 0x8cc43b84cf0192 0x184c2d4816501ee 0x93c3d984b50f9e 0xd340b4829d0fa2) (w 0x16440cf84b3119e 0xcb41d5416588fe 0x6c06080f70466 0x59425d87bf0322))) (q (q (w 0x67c46784b3069a 0x94c3bf847f0b22 0x3060ad87cb049e 0x29dc00d80bb0af5) (w 0x12ec3df8191070e 0x12540e985cb0b9e 0x15fc2c8815b0182 0x93c12984b508fe)) (q (w 0xefa05dc7cb02ea 0xb5c266838f10d2 0x6442c8801b13a2 0x1f044f5861b08fe) (w 0xca427a860b1096 0x11fc2bf8681092a 0xa743e58175096a 0x25ac425401b8176)))) (q (q (q (w 0x11fc00d819f0176 0x277c4f687be8183 0x8bc31987371232 0x3043e786130b52) (w 0x5e40cf84b309f2 0x1ef4595801b02d2 0x1f2c14e87d10176 0x1dfc3dc847f0b22)) (q (w 0x1ecc12984b50f8e 0x2a643df401b849e 0x1acc34182df103e 0x15ec108821f0452) (w 0x67c2de8389119e 0x1254119815b02d2 0x13e429b850b0f7a 0x1f3c3e089eb12a6))) (q (q (w 0x18243078b650fa2 0x1ecc0ba801b0c06 0x15fc2c8824f0cfe 0x1e4425a877f08fe) (w 0x19fc4a987b28037 0x254c3ad40bb849e 0x4ce09982948183 0x18cc36985230451)) (q (w 0x56e54c87450e7e 0x2a643b088750211 0x1d4a084c8e70e7a 0x1ecc3b3810907fe) (w 0xfc0b481610186 0x137a084c47f092a 0x1fbc2e28461066a 0xfac1fd880910b2))))) (q (q (q (q (w 0x250c39e87430532 0x16a454c842d02b6 0xf0c1ee819a82b7 0x261410e838f140e) (w 0x56c3cc817b1066 0x70408481511206 0x5840b4803f036a 0x14dc48f84951516)) (q (w 0x2624124824b096a 0x120c2c8851f138e 0x13e406187b30afe 0x27ba084c47f13d6) (w 0xfd438682c3065a 0x9243cb815b88fe 0x30c3d989530212 0x1ecc4a9879682c3))) (q (q (w 0x278c06241658186 0x16440b081650c62 0x27ac2f382490afe 0x42425a861308fe) (w 0x56c062410988ae 0x11fc2bf85910c62 0x92408487a882b7 0x426124824b0eae)) (q (w 0x1d5a0b0c4f51515 0x1e5c3d9816592a6 0xc451187f082eb 0x4242bf82bd115a) (w 0x273c3f8419188fe 0x278c0848191018a 0x24c20c8c24908fe 0x64400d41d3847e)))) (q (q (q (w 0x64412481808323 0x42423f80c30b22 0x6c08481bd0036 0x8741c78a068213) (w 0x60623f817b130a 0x1eac06c85a90375 0x92c46f87570f2e 0x246c0b484cf0f66)) (q (w 0x30c4f781d902fe 0x182c41841918d02 0x13bc007879b0377 0x30c4f781d902fe) (w 0x29f210ec2dd0d02 0x9f413885790776 0x6442ee85010c56 0x3423f857f043a))) (q (q (w 0x6464f7868103b2 0x12d42f6823f0781 0x11fc2c884b1096e 0x8740e988b4843b) (w 0x16440c884b70962 0x6cc0b0419188fe 0x3c2f5819d0992 0x8fc46782dd0776)) (q (w 0x15fc2c884b50476 0xf7c51a80c308fe 0x11fc2c88a350582 0x179c264419d8322) (w 0x2a2c0c081b30e8e 0x30c23f857f092a 0x6cc2644181896a 0x182c5b08161116a)))))))) (q (q (q (q (q (q (q (w 0x24c40c083290f36 0x6440ce83e1096a 0x30c23f857f0b22 0x1ce20c0c01b0212) (w 0x64648b86970aa6 0x1ecc3cb86cb0ed1 0x8e40ad857b06f6 0x132400981db13e6)) (q (w 0x237c0b081b3036a 0x11fc2bf85910c16 0x58626784b50186 0x6763ef84bb0c25) (w 0x15920b0c32902c1 0x5043ab87b30ed6 0xbcc2578061014e 0x76c4f9835302b6))) (q (q (w 0x132400985191386 0x5a401f81b3036a 0x73424a8a8b03ae 0x15fc0ce860b02c2) (w 0x30c12584b508fe 0xfe2a985c48027 0x12d400986050f35 0x15fc3be88e08027)) (q (w 0x7640bf803108fe 0x29e34080c313de 0x56e25d860b0fbd 0x281c1f180ed018d) (w 0xb4c15080190722 0x3415c82b5057a 0x12c40cb823f0472 0x56c05380130966)))) (q (q (q (w 0x11fc2c8824b096a 0x6c08481810186 0x4c3c2879a8027 0x6c12481090afe) (w 0x6e48783b88027 0x4da053c3ff0ed9 0x2ec3e040c3933e 0x118205dc2490f9e)) (q (w 0x4dc3e9874d0806 0x1944329869d0dde 0xefc0788425022a 0x7f40a8857510be) (w 0x93c16b867f1656 0x90c42582530fa2 0x1ee400985910176 0x9243e087cb0f8e))) (q (q (w 0x3443b640bb872a 0xbcc03b874a8213 0x228a0adc35506be 0x260450487811136) (w 0x194c377845f07ce 0x56c2e18425070e 0x112407b416185ae 0x44c03082f3068e)) (q (w 0x170c078810902c2 0x1efc4c382d7149e 0x1d6c0a887cb0976 0x1ecc3e0859104a6) (w 0x2ec3de8581049e 0xc8407b41098492 0xe1c3c181a312fa 0x160447f89a705ae))))) (q (q (q (q (w 0x56c05388fc82c3 0x295c49688fc814f 0xc0c0c4803d07ce 0x5bc57e415b8b72) (w 0x194c3198115045e 0x1db439b872901a2 0xe9c1f385c911fa 0x1f1c3dc83c902b6)) (q (w 0x56e3e184d102a2 0x56c07b82b31241 0x1d2c1f389e882b7 0x56c17280770746) (w 0x56e3e184d102a2 0xd543a582050265 0x3dc4d5807109f2 0xe2c1c482a313d6))) (q (q (w 0xb6c169815b0aea 0x13440b087bf014e 0x1ecc08487cf0c26 0x23fc3ad824f02a2) (w 0x2ec3de858104a6 0x4c3e1800d0f82 0xb12053c2490f96 0xe419582a10716)) (q (w 0xddc17982f50156 0x68201cc6f100ee 0xe404882f30992 0x1d2c0ab807706ee) (w 0x171439b869f1132 0x1f443e785a909a2 0x23fc5b0867f0c16 0x342c885630aea)))) (q (q (q (w 0x9243e580130f86 0x1edc07b4039814e 0x1db448887bd10da 0xb5c2df87bf0b46) (w 0xddc17982f505a6 0x22643a5815700ee 0xe443987370d3e 0x1f3c3e580130f86)) (q (w 0xe612480a710aa 0x1efc3de837d12ed 0x1f445b089570b02 0x134412787b30072) (w 0x21543e780130f86 0x19fc12487cb014e 0x246416876c8073 0x29e2d584271019))) (q (q (w 0x92c055c0390f21 0x1a1a05dc0390eae 0x8aa084c5590aa2 0x18cc39a803f807e) (w 0x2aa0adc6cd113e 0xacc3d14161848a 0x18417982f505a6 0x1e643db80f50226)) (q (w 0x194c3198377067e 0x13140ff859f02ae 0x16a443989170e6e 0x3440a18b610f56) (w 0x1e4c3ce876909a2 0x2ac00985810f42 0x5843d980bb0072 0x1da410c87968303)))))) (q (q (q (q (q (w 0xe40b087b30302 0x58442a88de82c3 0x1e920b0c0390f4a 0x11cc48b41818072) (w 0x2c8c2a982131226 0x34a0cec4d10456 0x1cdc47682950b5a 0x224c31988590d2e)) (q (w 0x6720d0c1510d16 0x184c2ee81a10512 0x254c268879712c6 0x1e640a880450f52) (w 0x1e843c9879d0eae 0x6040b080390026 0x2ac12287b30496 0xf9c1aa82fa8303))) (q (q (w 0x23b20cec45d08c2 0xb5c0fe41a18c52 0x736085885e836b 0x6d20e9c57d0435) (w 0x4c0e981cd0aea 0xb3a0dac1810156 0x2d4505827309d6 0x2674212807d076e)) (q (w 0x3ec51783c5145a 0x16443b487ab01a2 0xe1c12287b30072 0x2ec0c081b502a2) (w 0x6d60da824d0156 0x1ea44a987230f2d 0x60412287b30072 0x60605581b50176)))) (q (q (q (w 0x1ea44a989630f2d 0x2ec0da81810c26 0x2ac01c82450f66 0x17f44bd40ab82c2) (w 0x5260a489be8177 0x1344379880911d5 0x584055879a8303 0x9243cd40398072)) (q (w 0x290c08740ab8f82 0x24005858304a2 0x43e1ba892a8017 0xe20b0c57d0f09) (w 0xdf44eb41b58f0a 0x1e5c0b088df0f32 0x42c2c8860f108e 0x9243ab879701b2))) (q (q (w 0x1ecc2c888470496 0x73601c860f048a 0x2c3d985f90ed9 0x237c2d481cd0f7a) (w 0xe4307884702c2 0x22843e8400b8b22 0x58600580390f0a 0x15844e382490f55)) (q (w 0xe430788ff039b 0x1eca005c1610016 0x1ef40da85830d52 0x164401c860f108e) (w 0x183c423884b11be 0x5862c880ab0072 0x654081c1030d65 0x2c0b08a430ac2))))) (q (q (q (q (w 0xb3a0b0c0ab0072 0x1bb402d82490202 0x23fc11f800b0ac2 0x2ac0b080390c1e) (w 0xf9c26788c88017 0x1a5c39b88fb0b8a 0x16a41ba88930c66 0x1e5c3ba87688203)) (q (w 0x1ecc080876b0456 0x215446f8591108e 0x23fc0e680390c1e 0xe4055860f048a) (w 0x92412587570492 0x6561be8b7a82c3 0x1f4442f8b2b0f7e 0x237c2c585630b06))) (q (q (w 0x1ef4005885511fe 0xe4307884702c2 0x2e08885910156 0x2c0dac4ad0eb5) (w 0x23943b6400b82c2 0xd9c1b780f682c3 0x40e027810281ef 0x15d41c780510d65)) (q (w 0x230451d8103078a 0xb5c2c8844901ee 0x2302028c0390f7e 0x1644b580f70346) (w 0xf041df8575071a 0x16443df82d700a2 0xcf450b40518072 0x227c403881f0e6a)))) (q (q (q (w 0xfdc1be83970d8a 0x58202cc42d0b52 0x266c3e8842d0b52 0x40e01c800b00a2) (w 0x1b8c403881f0ff5 0xaa44d6835508b6 0xdf447a8059058e 0x1f0c3e387bd07ee)) (q (w 0x5840054059885a 0x1f442d48103084a 0xe42c888470c06 0x162c2ce845482c3) (w 0x2c22b80390026 0x1441d7803901ee 0x1f4207bc1610206 0xf24181858b00b2))) (q (q (w 0x127c028816101ee 0x2c01c851f0026 0x1440de87ce80a3 0x16612480518072) (w 0x164028824502e9 0x15f42c089990016 0x1d5a07bc0510496 0x3dc47f41038496)) (q (w 0x58602c879881ef 0x27d202cc0590f55 0x92c0284175856e 0x7361228050837b) (w 0x23d41cc80ad0769 0x1d82056c3f706fa 0x10b405641d38496 0x1cc4403886303a6))))))) (q (q (q (q (q (q (w 0xfdc4a985c70e56 0x2b64cc85a9109e 0x1ea40de81650015 0x92401c80f70c12) (w 0x5960e687b300a2 0x1f6c29d81750545 0x15d422789eb02f6 0x42c42f8a730782)) (q (w 0xb5c0b388f302ca 0x2c2c880ad075e 0xe407b860900a2 0x98a056c1cd0f66) (w 0xb5c4ac81671392 0x92c07b800b075e 0x58402880390492 0x32449b4161815a))) (q (q (w 0x1b8c29d819d05e6 0xb6c0c680ef0c92 0x2b407b8051032e 0x5840a8842d0072) (w 0x1bc3b440ef8016 0x1a5432486830f66 0x164412481cd031a 0x596005816100a2)) (q (w 0x3241aa88ef0235 0x1924371819d08c2 0x77c0df41678016 0x2e4136808904ce) (w 0x22452880c68113 0xde42a1853d0032 0x262a044c38b06ce 0xe2c22b80c714a2)))) (q (q (q (w 0x92413182bb053e 0x8fc11c824b01de 0x3dc304816300a2 0xe4005816500fa) (w 0x9d40d740c7815a 0xa3c14a8abd0a0e 0x6fc34e86ef0382 0x99c32886531306)) (q (w 0x2e408d86e704da 0xbcc03080c70192 0xa6c260818b0112 0xa7c0b38807103e) (w 0x98c15d82b30306 0x1f411e823f0472 0x3bc0b281630326 0x147c009849f02a2))) (q (q (w 0x73407b86030c12 0xe405682490496 0x584005842d00a2 0x14412582490eae) (w 0x180c02c80f70b46 0x2662005c03901ee 0x1952009c00112a6 0xeb201cc1130ca2)) (q (w 0x16044fb4051884e 0x1f6102815280b3 0x602044c9190edd 0x202426889331092) (w 0x31e2fe88da815b 0xdb41b28a930ce5 0x3de007861481df 0x2a405181d10119))))) (q (q (q (q (w 0x6400a81ea811b 0x2a600a80f68147 0x3de209841b0145 0x17d2089c425145d) (w 0x157c21e8a03026a 0x2406f41358ac6 0x2a1447b8725058a 0x11141ba85bb08da)) (q (w 0x24e44e0855f026a 0x163c423800b0efe 0x1efa06fc2490c0a 0x1f1c3e587c300aa) (w 0x255c12487c50f7a 0x2c42380df1272 0x254202ac6050b1e 0x10f43af88110be6))) (q (q (w 0xbfc1a4891c81bf 0x4d618389b90be2 0x1ef415c8a7913f9 0x171c26783e7080a) (w 0x215c39e88090b8a 0x1f2c3b687d10b52 0x2c2bf82490f8a 0x92443987c282a7)) (q (w 0x22643a741618816 0x58e03c80770ec6 0x207c2058b030c9d 0x237c0a981610e56) (w 0x1abc0058055084a 0x2c0c410887282a7 0x27f43c384f282c3 0x43de8165882e)))) (q (q (q (w 0x159c2b585930f7e 0x15f430582490b4a 0x110c110415382a6 0xcbc4b781a912ca) (w 0xe9c2ea883f15ba 0x13a41624167882e 0x1b44e989d514f6 0x229417084670012)) (q (w 0x15ac0b386690696 0x2afc2d285670ad2 0x93c129800b0afa 0x16a448b41678c1e) (w 0x5ee21c801482eb 0x1e3c2a681f109ed 0x25bc0bd82b50652 0x183c005806d14f6))) (q (q (w 0x1540a9816706ea 0xa7c21c801882f7 0xa0c1108329036e 0xbac26581a912ca) (w 0x2c0bd832f12de 0x183c521837500aa 0x6a44b2417b82a6 0x6061a5835112de)) (q (w 0x5ee0a9860f02f6 0x7c40d984c70505 0x26b448684f70307 0x10fc542418b86ea) (w 0x13dc0f882830652 0x59c0bd857f0316 0xdd400580550c1e 0x6a453d419382a6)))))) (q (q (q (q (q (w 0x65e1ba854b0f1e 0x8840f881931505 0x6040bd857f032e 0x59c1ba860f0016) (w 0x8820bdc05502a6 0x1b436081970306 0x15ac197834b10da 0x1604423851b116e)) (q (w 0x154005816702f6 0x2c2a0a9c1530c1e 0x280429786a50386 0x1bd438a82b115ce) (w 0x1cc43998339103e 0x11ec454882b0e56 0x12f426884fb1396 0x1c940c541678b52))) (q (q (w 0x182c095417b9426 0x26dc20789448257 0x60e02a840a8303 0xddc23783e905e9) (w 0x58e0b1874f02ae 0x12f44af8aa10a59 0x1bd40b184fb129e 0x2264084815b0e62)) (q (w 0x16a406c84d112b6 0x1abc084c6970e22 0x183c0bd415b8016 0x122445341638016) (w 0x2024117822b0b8a 0x3640ad889310a6 0x9243e1415b8b52 0x237c2bf816302b6)))) (q (q (q (w 0x11bc1f3888c82b7 0x27a0bdc37702ae 0xcdc1a181710046 0x8bc40282fd0cce) (w 0x18fc32f867510c2 0x9dc40f88931012 0x1a6c26c84d704ea 0x5d457b86950d2e)) (q (w 0x1d2c0a682051132 0x36427d87c702f6 0x1f2c00587c50f72 0x256c4048108813f) (w 0x54c005809f0f96 0x27e0c185a90cfe 0x15a41f381691245 0x58c49c846d045e))) (q (q (w 0x27c30783750202 0x237c2d4815b0492 0x3640c1815300aa 0x164c425409f8cfe) (w 0x15f430582490b4a 0x230c416409f813e 0x27c1454109880a 0x340c0409f855a)) (q (w 0x16041c3892910da 0x2364507863a82b7 0x2c3e587c5115e 0xd942e081110492) (w 0x103c051834f058e 0x54c33f8055082a 0x1f2a0b1c24f013e 0x211c4a68547115e))))) (q (q (q (q (w 0x154163816308d6 0x58e04f85c10492 0x5c63e588990e95 0x1dc47d87370d3e) (w 0x58c1f3824905e6 0x105420780a306ca 0x58e04f81830cfe 0x1f143a582051051)) (q (w 0xe2c4fe87c30f96 0x1d403b806d018a 0x244c16586d482f7 0x240445786211052) (w 0x1f2c2d485c10f86 0xe2c07741818f8e 0xae44a389fd05ea 0x1db40a181808317))) (q (q (w 0x62c00587c50f7e 0x56c124800b02f6 0x19fc02a8163001a 0x1560a9809f0306) (w 0x1a3c55984f91101 0x7ec311808112ca 0x1cb40e181310e96 0x207c49d80d102ae)) (q (w 0x1efc3b6869f0cc6 0x24439b872b0f8e 0x1e2c08085c704ee 0xdd42d487b91076) (w 0x93c1f387b30282 0x154307870b1426 0x56c12481830cfe 0x28a02ac153013e)))) (q (q (q (w 0x4ac2ec85d11426 0x15446f860b082e 0x2d7202ac153013e 0x2461b782b50db6) (w 0x20ac395835912d1 0x13ec26884bd0cc2 0x1a8204fc5a908f6 0x27c1fd8459110a)) (q (w 0x12f423d8b030a06 0x27e27d84d10b52 0x1eea0a9c2a712bd 0x56e10184d502da) (w 0x1e6a0b1c55310d5 0x51c3d2417b8676 0x6061bb83750e92 0x104c2c3803d074d))) (q (q (w 0x42c3c841838b6a 0x65e58882e08327 0xc1a0cec3030555 0x6a6005858f086e) (w 0x27e04f88211151 0x194c39d86ef0525 0x6720dbc4fb0c92 0xb644cb419d8826)) (q (w 0x262c1d187170646 0x9720dec2b3070e 0x6fe23a84770882 0x9743d1843708e1) (w 0x6fe49a81bf06d6 0x70626a8b590919 0x33a0e1c0d906fd 0x2c3d340cf900a))))))))) (q (q (q (q (q (q (q (q (w 0xfd44f041cd8f3e 0xe2c2ba82eb05ea 0x7462c482b90746 0x21fc1ba810f11ed) (w 0x47c09081bf1272 0x214412a410f8b1e 0x47e4e0855f0b06 0x1d5a090c3730d25)) (q (w 0x158c2c189250cf6 0x9fa0dfc3f71382 0x6fc3cb41d388a2 0x6fe2c98603108e) (w 0x16426e82bf0f39 0x23ec2ef83e70a0a 0x1e7c3c987370e8a 0x2d413a85a90016))) (q (q (w 0x1e440858a2f084a 0x16041c38a370192 0x2d740cd8a9683af 0x84453e80950372) (w 0x18cc117822b02d2 0x109405a827303ae 0x2c3c8810b145e 0x6fc3d585930606)) (q (w 0xe1c51b80c90f52 0x97a04ac61d0b02 0x1ea404a879712a6 0x66e43387b2812b) (w 0x9144924095812a 0x1ea43cb879107ee 0x10c00f8aca837f 0x4bc08a811b015e)))) (q (q (q (w 0x2be32986631172 0x1ea43cb82510d31 0x6f20dfc1bf0eae 0x6fc2c0830308ae) (w 0x22fc40f8880837b 0x172434885ab0e56 0x14a429281b11116 0x2c1414a825b03fe)) (q (w 0x117c1ab8151132a 0x21c00e89a1084a 0x96c0ff86790c7a 0x1a5c5828899052a) (w 0x216445c812f11a2 0x19544ca87690c8e 0x1e4c159805907ce 0x32418787790f42))) (q (q (w 0x5442c08387146e 0x6fc0de87570336 0x21e3d480950f4a 0x3cc56f801f0c3d) (w 0x46c4a588b901ea 0x192c3728647022a 0xffc06888d10caa 0x1e4c0a88769012b)) (q (w 0x1e6412f830f0f42 0x21e04387a90336 0x1cda0d8c2450f65 0x1b94253835b015e) (w 0x25446882f90d2e 0x22c2057c15107fe 0x1de453987a3128a 0xd6426b88fc837b))))) (q (q (q (q (w 0x164c0c981bc837f 0x113c3d14087810e 0x2344068825e83af 0x76c37289a283b7) (w 0x76e3d4876913ba 0x10ac12f80d1015d 0x1e643d0879303b6 0x66c3d480870ed2)) (q (w 0x7c12d8ac2815f 0x4c40f180f301ea 0xa5403f811b025e 0x1a5c3258647051e) (w 0x3444688655132a 0x1e4c3ab88670f66 0x21720edc7690f42 0x77e484814b0aa6))) (q (q (w 0x7ae2ca860f108d 0x7c60a180d10415 0x7f60ff825b04f1 0x1eca075c22301d5) (w 0x160c3d9421b846a 0x87e111826a843b 0x9520bbc1770f65 0x88c12b42218446)) (q (w 0x5fe111817e8453 0x1eca073c0e70f65 0x26a43d94235904e 0x3b611180ec8473) (w 0x1eca11dc22309e1 0x88c022417d82fa 0x91611184ba808b 0x3ea126c2230ba5)))) (q (q (q (w 0x38c3d940fb8446 0x93e46587b281c7 0x9020ccc1990f65 0x88c41f42418446) (w 0x94e1118a1084a3 0x1eca111c22311e1 0x156449e42558e12 0x95e01280230736)) (q (w 0xe9a12ec0770cd5 0xe2c2078129134a 0x1d9402a87568253 0x178c02a87f084c7) (w 0x37c41b426791be 0x2c30288df04ce 0xb5c0f6888e84cf 0x37c40885990a26))) (q (q (w 0x18040068237106e 0x99c3fa860104c2 0x16245bc8a1a81bf 0x21f406f85c10572) (w 0x23401982f484c3 0x1f9c0a982ec8067 0x1fcc019825d069e 0x51c3a840338fca)) (q (w 0x1a7c37a87a70066 0x15c42e487370e62 0x134443e846f07ce 0xce3b987f30fca) (w 0x1dcc0568697028d 0x22cc09486dc815b 0x1f9c15d82d305b6 0x2b425e82f505e6)))))) (q (q (q (q (q (w 0x55c43e8b630ea2 0x2d8c3f9800d0066 0x37c13087e510fa 0x4a604b84b88067) (w 0xf9c2a9882d01c5 0x224c40485c90b8a 0x1b43ec81470d2e 0x4a43a887a700ea)) (q (w 0x4a63b987e509a2 0x1f9c54484f90265 0xb8c1d384bd0ac2 0xe941c48205015a) (w 0xddc2b886dd0ea2 0x4a4019835506ca 0x21f413187730286 0x1fcc13087e509a2))) (q (q (w 0x13142f4403381be 0x1da43a4879d09a2 0x17441f380550f4a 0x21f40d480a30882) (w 0x98401989410c0a 0xd943f4403381be 0xbb40308038815b 0x2a04078810705c2)) (q (w 0x17dc28b81f50c5a 0x50417f8327050a 0x11b423a83e70842 0x2c2e081350ae6) (w 0x2b6c0d480ad0b1e 0xe622286050362 0x11b41f381db0f49 0x2b402a8799088a)))) (q (q (q (w 0x41e06f86050352 0x1a7c0a389410e91 0x1e743b486610e6e 0x11b42d383e70f4a) (w 0x1704083843d026a 0x2b402a858f0016 0x37c01986050352 0x18140d480ad062a)) (q (w 0x8140c8889881bf 0x5b437b4107829a 0xf5c19186dc8253 0xffc4ed88c6826b) (w 0x134440588cc828f 0x264c1b887f30ea2 0x51c3fb89af0bc2 0x10941aa83ff028a))) (q (q (w 0x10d453d80ac828f 0x1d940ee826882a7 0x1dcc0a987e3028e 0xe8c3f288890fea) (w 0xef409a868d074a 0xb4416c8387072a 0x32c166413585e2 0x224c404803e8197)) (q (w 0x94401782a0807f 0x22ac1c580ef05d6 0x251c4fe82b90316 0x51e2c08a4281df) (w 0x54e16c887113e1 0x77407087550541 0x1d54180416d8222 0x62e08881dd01c2))))) (q (q (q (q (w 0x10fc3428a210499 0x15740a9818b049e 0xdb4159838710da 0xf400c415390fa) (w 0x3ac1e383c1002e 0x15742b38a09049a 0x1f6200bc153070e 0x5201ec0c5028e)) (q (w 0x62e16c83c712ce 0x6421a801714e9 0x4407180b7078e 0x8e401e401182a6) (w 0x282c11440178faa 0xe1c008801701d6 0x47417840118b3e 0x17bc0b6829f13e2))) (q (q (w 0x3840ee8153070e 0x62a00bc1110eaa 0x15741d1829f01fa 0x7740708755002e) (w 0x440a983870222 0xaec53b87d88023 0xe9c2ae85ef074a 0x5e0a983870022)) (q (w 0x10d453a80bf07c9 0x157c38d80170032 0x54c00883a70aba 0x287c00c4011870e) (w 0x5e0088415081e 0xe8417681e90ffd 0xea415d8954807b 0x251421d8759007a)))) (q (q (q (w 0xe1c00680a3015a 0x5c0088415081e 0xf44128304816f 0x1e341688759070e) (w 0xdd400b80110faa 0xf621d80b7028e 0xc3400782a10219 0x2dc1ba803d002a)) (q (w 0x442078415002e 0x104420c89448023 0xf610e8a42802f 0x1dc2000c0011331) (w 0x5fa05bc89310a6 0x247c4e6803b03b2 0x2fe2b4856b170a 0x3863cc82490f7d))) (q (q (w 0x2d82071c177092d 0x1cc35d40fd8afe 0x107a086ca5b0d12 0xffc468411d8646) (w 0xc941a280a8828f 0xae42c4849305e2 0x1a2403983890aea 0x4e2039c10d14b6)) (q (w 0x28c1eb83db0246 0x286c1a2805b00ae 0x16240728a5b018a 0xbc403989fd0646) (w 0x39452d80c500d6 0xbd415c80730b12 0xae452d80c500d6 0x15e039858901ca))))))) (q (q (q (q (q (q (w 0xbd4175806b0541 0x286c091819680b7 0x541ed83d714a6 0x39402d83670646) (w 0x27f43448a5b0b12 0x1ac17882d900e6 0x8ea035c2b900ae 0xa94178841f00f2)) (q (w 0xdd403582a10616 0x39402b805b0646 0x296c03980e713fa 0x15e15c85890d12) (w 0x107c14084e30465 0x1ae0d3847c80b7 0x1dcc3a8842d0291 0x17c442387f70fea))) (q (q (w 0x1ce1bc85390a7a 0x1ce03981a71451 0x1f0203cc0e10fc1 0x1e403987e30492) (w 0xf04035856906ea 0x286c017807b049a 0xe241eb841307b2 0xdd41bc836700b6)) (q (w 0xae417882eb0646 0x145402d406b80ae 0x1ce53382b9149e 0x152a03cc46b0271) (w 0x286a050c4750142 0xae403a802f04a6 0x3860d2817e818b 0x14f428d810b0f99)))) (q (q (q (w 0xbd45c284970d0a 0x29c415c802f0076 0x268456b87cc805f 0x29c4344802f0542) (w 0x2d740b48882805f 0x394228890281cb 0x4403983d7083e 0x1eb4048817e81cb)) (q (w 0x1f8a048cb5d1382 0x1d943fa877301ca 0x2d7417a80310122 0xbc1eb841f023a) (w 0x162400882d700e6 0xbe03580570572 0x1ce17f84e505c1 0x152439b84cf0b91))) (q (q (w 0x5fc49d81a50c66 0xb9c062834d158e 0xf9c15c8b6d05c2 0x15c3b2802f00d6) (w 0x2463fa81690ee6 0x175c48185970941 0xf640a28a1b1286 0x15c402d87e30712)) (q (w 0xf9c3fa809105a6 0x1d942c4806b00e6 0xbc3f0877300ae 0x2b1c070854880e7) (w 0x264c01d834d16da 0x1424271850d008a 0x1ac15c80730a2a 0xbc3f080570eca))))) (q (q (q (q (w 0x5d42dd87f68077 0x1ec26781fb0a7e 0x50c03c854b0142 0x286c150824d0172) (w 0x3141a780db069a 0xb843fa857505ce 0x11f424b8b6d065e 0xec5c28a270e3a)) (q (w 0xae434487650ee6 0xee017806b00ae 0x15430780bf108d 0x18242a240558572) (w 0xd3402a80db09c6 0x2c5b682e105ce 0xae4035802f0076 0x25d4360841e805f))) (q (q (w 0x1424111857500da 0x2412882411436 0x15c15c8589005e 0xe2c1fa80ea8013) (w 0x241d183a50aea 0x2602b82b90b12 0xbe00a836705a9 0xbac127837500b5)) (q (w 0xa8418083050546 0xae400481990d12 0xbc1b786aa8077 0x5f42ba8234805f) (w 0xae4017803a80ab 0x125a017c00900aa 0xee2d2853d0436 0x1e9c071854104a9)))) (q (q (q (w 0x15a401d805300ba 0x1a2402a830b0d56 0xbc1c48a1b0332 0xee2c482b90012) (w 0x1e6a029c1410271 0x14c08d86531366 0x13c02683550eae 0xec178806100da)) (q (w 0x286c064894700ae 0x93c1ed83d707ce 0xbc18586ab0712 0x240cc868900aa) (w 0x86c23e403b8572 0xbc1c48a1b0076 0xe2405440098012 0x6bc14a402f8716))) (q (q (w 0x13602b80848077 0x194434e88990971 0x18402680d10236 0x1fcc02b87650ee6) (w 0x2d143e6404f8012 0x13e02780538f4e 0x1563f3847f0d8d 0x16e21684fb1521)) (q (w 0x1f8c4a380ad05e9 0x17602780090572 0x1ae176897d0239 0x4d408e8617060d) (w 0xae42cc82d705ea 0x17422b804f0012 0x1ce0df809480db 0x1cc3f0806d00d5)))))) (q (q (q (q (q (w 0x1f5c00487f30572 0x1343f580570eca 0x17422b8053009e 0x1ae3b983e70fea) (w 0x1b61a6834905dd 0x1f8203cc2d105e1 0x15402d8b03160e 0x231c395881f0f9a)) (q (w 0xf9c03587f70ee6 0x243f982b90b12 0x1563fa805d009a 0x1d943eb80730ee5) (w 0x263c3fa87f30fd6 0x14c3fa8009009a 0x17402a868d0fc2 0x15541d9405580ae))) (q (q (w 0x13f416488070e76 0x840d0405b8856 0x1ab4035c65110b2 0x20bc1d940738dae) (w 0x11841aa82ef058e 0x194c44988070dde 0x13c026864b0c92 0x15c3b2805300ba)) (q (w 0x49c12d8a6c80f7 0x4c431a83d10cb6 0x191c42c8697025a 0x7c117868b1126) (w 0x1f5c03d811b0046 0x1dcc06a80030fd6 0x134029805d0eca 0x1ee02b80090fe6)))) (q (q (q (w 0x1174048c835025d 0x4b4013822e812b 0x190a013c65d1126 0x192c08d8023003e) (w 0x7e409f8125004e 0x1f3435181ef050a 0x13400480d5003a 0x15c3b28053008a)) (q (w 0x10b43fb85b3084a 0x1dcc02a805d00f6 0xb441268926804f 0x1f84538868d0a1a) (w 0x15c15c801d004e 0x9e02a8053009e 0xae434680790a19 0x8ba03cc055009e))) (q (q (w 0x1ee22986b5144a 0x1f5c241820b0ee6 0x1fcc5ad80270fd6 0x192c44987e70012) (w 0x194c37786510d3a 0x454324880700a2 0x114078805d009a 0x15c3b2805500a6)) (q (w 0x14c13d80790fc2 0x2372050c0570eca 0x45408d889901ea 0x1343eb877301a2) (w 0x15c3b2802700a6 0x243f980790fc2 0x452054c6490d2a 0x1ea05cc63515fa))))) (q (q (q (q (w 0x194c10188930dde 0x34403f86eb0c96 0x201c028807b8ee6 0x1143f38b5b0152) (w 0x9c03c87e100aa 0x1fac026805300ba 0x1fcc3eb80570eca 0x114a05fc4830012)) (q (w 0x1b9a048c3fd0122 0xfb439480c580ce 0x25c0488adf012a 0x1f5c064877302b2) (w 0x4943b284570fd6 0x9640cf847c8123 0x2a6c55d85791502 0x143204ac0570572))) (q (q (w 0x4fc048809500da 0x7bc14281f9027a 0x243f985b30b36 0x11402e804f009a) (w 0x2bf4050805500a6 0x186431b87cd0c3e 0x3d43eb802701e6 0x1d9403c87e1017e)) (q (w 0xccc34e406d80ae 0x24627d81370a66 0x127403687f7085a 0x2fc07a80f315fa) (w 0x1fac3eb80a9103e 0x1fcc02e8027009a 0x1f8402287e70012 0x1d9402a805300f2)))) (q (q (q (w 0x29343fc406d80ae 0xc3c20d82fd012a 0x18cc07887cd169a 0x18a439484610dde) (w 0x1f9c35680270d7a 0x1f5c02a8053008a 0x1f8402b87650fd6 0x13400487f300f2)) (q (w 0x25e036842500ba 0x120c04b8b5b00f5 0x243f9804d0fd6 0x1143f387d7004e) (w 0x17403c87e100aa 0x1ee02b876500a6 0xbba04bc07d0189 0x254064809706aa))) (q (q (w 0xb1c3e68b4d0836 0xe0c02883b301e2 0x1fac04887f700f6 0x243f9804f009a) (w 0x18dc24e8629103e 0x1f5c01386bd0c32 0x1143f388070d5a 0x1b4212805500a6)) (q (w 0x1d9402e80790fc2 0x34405c404580ae 0x14c3f587d70ee6 0x1143718649004e) (w 0x1e43f080090fe6 0x1b421280570eca 0x1e9a013c04d00ba 0x20b40d84045815e)))))))) (q (q (q (q (q (q (w 0x210437785530c66 0x13627d814b08ba 0x6e41c9821f0361 0x27e4211844b0366) (w 0x112a027c2850f4e 0x2c4fc804f102e 0x13e14287f10f4e 0x14e303859b108d)) (q (w 0x6c402985f90f2d 0x181c2fa85a70f52 0x1143cd84450b36 0x1163d38285009e) (w 0xefa029c44903ad 0x226c02980a30306 0x1de442287871362 0x14e3d38593070e))) (q (q (w 0x14c04380110f35 0x2cc09340538f4e 0x195c09786590456 0x191c58589df04ea) (w 0x19544ca883b0e7a 0x1e643c987a111a2 0x2c3cf84fb00a6 0x71a02ec7690f4e)) (q (w 0x1c0414a822b0a4e 0x1cfc34f8633007e 0xb2442b87450e7a 0x1b627d85a90866) (w 0x6b410989df1059 0x34402e806d07e6 0x1da40a187910362 0x14c3cc87930f42)))) (q (q (q (w 0x1e9c005879f09f6 0x277c39b891880bb 0x1d5a036c5a90c66 0x22543d3405d80ba) (w 0x284a02ec05d00f3 0x211a03dc7a70c1e 0x1e9c30787910b2a 0xcea02ec05d0f4a)) (q (w 0x17602e87a70b02 0x1ec048c0ad08d9 0x237c30584170256 0x2ba02ec7a700ba) (w 0x1e9c02e879b0486 0xd5c33b813680f7 0x52c34a86e308c2 0x3441378136812b))) (q (q (w 0x15443fc81b10cee 0x201c40f88570aa6 0x1341fe83ed012a 0x1e442ca88450f4a) (w 0x2c3cf87930f42 0x52c05780530f32 0x18bc081804d8f4e 0x1743cd80530f4e)) (q (w 0x1763c8807b0f56 0x1da203dc58f018d 0x1343b4405d80ba 0x10942ca8a330f36) (w 0x1eac02b875700ba 0x15e3c887a70486 0x14c026804f0f55 0x40c3b4805d084a))))) (q (q (q (q (w 0xa8a026c7910f4e 0x1e1c197838b15c2 0x1de438987a304a2 0x182c02e80530016) (w 0x67405684170f4e 0x182c2f1824b0362 0x15c3c8804d0f36 0x13628f87a70b02)) (q (w 0x1e9c02687070f49 0x1e6c222805c809b 0x13e02687a7015e 0x1eac0b081eb0f49) (w 0x1e74027c791009e 0x174212800b0f3e 0x134057879b0f52 0x165449c40538f4e))) (q (q (w 0x14c3d380578f22 0x119423481d080a7 0x134057879b00a6 0x1e6a029c05d0f4e) (w 0x17421280af009e 0x2c3cf804d0f52 0x14c3ce404d8f4e 0x252447d404d809a)) (q (w 0x1e5c581873d1012 0x1cec100404f809a 0x42c13988570a9e 0x1e6427d85e50f22) (w 0x14c341818680a7 0x215c2a987910362 0x1343cb80010f4e 0x25613b8b3880bb)))) (q (q (q (w 0x40c04bc5570bb5 0x1e5c00087990402 0x1e9c27d81b1009a 0x1cfc38087450c66) (w 0x85a050c04f00ba 0x28e02687970002 0x12e4b8804b0945 0x18cc3d380970361)) (q (w 0x1cfc380804b0e8a 0x1e5c3d084fb00ba 0x12e3d38103009a 0x6c204bc24b0f4d) (w 0x1e5c04b8757156a 0x12a04bc7a7009a 0x28413980971672 0x1d14319869f0146))) (q (q (w 0x40a025c04f00ba 0x7240d8822f01b2 0x13ec02582030a5e 0x1c543a286330f4e) (w 0x1343cb805d0e82 0x182c49c404b809e 0x12c3c8405d8b26 0x8bc55284aa8097)) (q (w 0xf140b48185058e 0x15d423c849714fa 0x161427782b50aee 0x6c406c810b037a) (w 0x54429582730f22 0x164c519879b09f6 0x43cc87a90f4e 0x12c0268797009e)))))) (q (q (q (q (w 0x15ba025c7a704be 0x1e43ab404f8c12 0x2814043879a80f3 0x15e3078056810f) (w 0x1e9c02780af0f36 0x1e8a025c04b0f4a 0x2054226844709de 0x15fc057807b0fe2)) (q (w 0x1eac02687790f4e 0x3f43d3407b8096 0x12c3d5807b0f36 0x1ee21f87988097) (w 0x21a025c04b0399 0x1834509404f809e 0x164c0c983c2810f 0x1e9c02584250aea))) (q (q (w 0x3ec0be898c812f 0x12c21283c3147e 0x1e9c2c9804f0f4a 0xc440140a1812e) (w 0xaf42bf80e90d72 0x2514018877c8147 0xaf448f80a30932 0xe3c1c689e50546)) (q (w 0x15fc02780970142 0x12c21287790f4e 0x2bc07e879a8063 0x13401887f10f4e) (w 0x5540c0846e809f 0x1a7c43188190eae 0x10142e387370e62 0x13c3d585a90ed2)))) (w 0x43d380af0f36 0x109401887990fe2 0xc602687970096 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(3,6896247072203837819571025601413124),(4,16175112405),(5,2040039),(6,163),(7,119860593524869),(8,15101255893),(9,436896998315434009),(10,119860593524871),(11,9335065932723656384674),(12,119860593524883),(13,29319919527919614054105110),(16,1261025489527685125),(19,16644874453),(21,262470492258846274375257702421),(23,117112150016204),(24,15369732264),(25,9408920465211793801364),(26,66800826311576018872311944),(28,631424684523265532721936441369),(29,53171391723742736051405574436156817440),(30,1121528813467656244),(31,1878069771338424340),(34,9408924962762094084125),(35,13208337187768711176199),(36,6936846558568276579038940627583052),(38,1745064),(40,1540284404982276118),(41,8377581003277724321393324686295126),(42,138555109974229),(43,1121528813736173736),(44,1121517267924459716),(45,124825760307802113252712527),(46,1139547610292166871),(47,123708212650120),(49,3568500366627193245553119452602596415521308676),(52,262466260059102798556430442500),(53,4783680005045774749157731231672740740323229702),(54,765085332285332760029490241602),(55,6491133728866618325270760431788057),(56,13758505093),(57,39187906601334986866819359137068886097504411762706),(60,1376280),(61,123710024777814),(62,508960090515701777),(63,1261023840260243476),(65,28412966733120985182158868),(66,16644243489),(67,1139543211977195740),(68,517249969381994382514134057650763080417326),(69,15905980557),(70,62871669612198455084646532),(71,119688268305299409180672066),(72,9445813953359817441498),(74,175930384195631),(76,279807698323500492044639010848),(79,21104030014092485154350856367713730626),(82,1955580069388444942356),(83,37782916796576830470152224),(85,16711942240),(86,131956496613585),(87,138555176583265),(88,12544200348019135275027),(90,4685896367175616430100),(91,1878051627853062164),(93,1148557009912258743),(96,6715299458699624095797),(97,6490685544094578573011241157541920),(101,3468379716619109343251),(103,7708107968795214563182758626607136),(105,1842034377115516977),(111,77078208559970587239448724),(117,684629066775560245),(118,116558434312245),(119,69219305198679716432904245),(123,1139542661952872654),(125,118208775512117),(128,11401240891563361427581),(130,68010010390135471145762948),(131,37783101313535718560268305),(132,37783433251346255580471321),(135,633902378322679173282125783191),(137,1121514519010656351),(143,9408961006405338595480),(144,1139543211977195725),(148,4612194981816908029997),(153,4169459615996366422048),(155,14906410433264648798240),(157,92369177976853),(163,15385147560757058314260),(167,12987016787981905371153),(173,4169459613248996679725),(174,161631296610310),(175,218259904036963),(177,194072057126932),(178,633901773896676373164002549970),(179,314474553079791145836574638166),(184,1441283834368884761),(189,1121530458909163616),(193,626464763342024317485643481222),(196,140202699489462),(198,124830114095222515898785879),(202,6715186868708268744724),(205,16711483444),(216,16711606324),(218,16711598104),(219,3133427582613444021527793220651792040836218912),(221,1139547610023682263),(224,911231467481445198121057140781),(225,56497869158019043824780075128464867353),(226,59488125375526724659727937540952178758),(229,7221231096757792477544315527307269),(230,1376358),(231,1139543211977121997),(233,77380661402831872966623394),(234,169328750534676),(239,4612122901679660310548),(240,13577312602188096593959),(242,108210667240147478122979360),(246,1139547060267884750),(247,1148555359906676919),(248,11807303344999421419545),(249,2039961),(251,4649088471611044479025),(254,38085332759437675768152091),(259,1108009218089869462),(260,2515281262251981731508037960089628),(261,11807303344999421444116),(262,136354543165644),(268,68725181423645),(272,100066833662005),(275,227796987340456418969676578828),(276,136351656902709),(280,6247244621162274576897000062631940),(283,139104865665236),(289,17114833145),(290,1139537709519003701),(294,684630166488514613),(299,841892317138354110433968857093),(303,16711483416),(306,1441214010481057824),(317,136342998818837),(321,1153054011597529264),(323,1148555358832615535),(325,16711491636),(326,1720550988039798831),(328,132505447014536),(329,267919558568477607174841064820129082938210620164030496),(343,1459212463857246212),(359,92368775725188),(372,990909030036832393),(382,15053020595190753755202),(388,9408974517204422500559),(397,15385147574503235821645),(415,762603104460553606615871422470),(416,34894767858756870265132534910787480476180216758316),(433,277330608654923736974124138512),(447,56497869158019043824780075127055523860),(448,1878047778421514260),(466,120960574849172),(480,122060220711062),(483,123709488226454),(489,247614304797877565876598923268),(490,29319919505397767626555414),(504,1000293939048493137726198251540),(518,2515281262251981731506388558430236),(526,138553499295956),(553,12987016787980898795549),(576,15436906723),(578,1148557009844887648),(587,129757741613220),(590,1823994134176776196),(596,124834577955048838641868832),(604,16644120592),(610,92368641335345),(621,37783433336941040001228877),(624,140752589652113),(630,1153054009516753069),(648,633902378359595188227398795426),(653,140754200223957),(654,28412966733120985450618902),(664,1153045214564941969),(666,13577312604388730871825),(685,9445746396615688159414),(694,238710573406298120),(696,1117016417478811854),(706,139103590695117),(710,1589824000480419869),(719,123709488275639),(728,210015244632123),(731,140204712927451),(737,127008492937429),(742,1837514832556367876),(752,1148554259388358860),(763,1153061708313116862),(765,12987070831176628543513),(783,1787965337157812228),(786,262470492258846274375257702404),(787,3318039),(788,1842008532686258180),(790,968378385771675814),(793,3547445),(796,3318025),(800,14499618272979467206722),(802,12987079838376621506589),(803,3514653),(806,279240770760917012),(808,3514649),(809,3547417),(810,1927609366165757972),(811,14093884491596093415511),(818,14093884496544566927422),(822,3252519),(824,15089733919008555704326),(827,14942340130748496445506),(830,1878068121400131634),(831,16711491608),(834,1108007568553975958),(838,125908847091925),(847,3547457),(854,12618036868861837647879),(856,63145226128563981892316692146670911564),(858,14610298737421724516418),(859,77380661380303427321823394),(862,1540282755445891091),(865,124825649627337670323806215),(868,1013430876867526816),(869,4612172453921891459101),(871,1878069769794920477),(873,3449175),(878,136354073264332),(879,9445881522749135487159),(880,4612068853535994019869),(885,216190375977730068),(889,3416421),(890,3449189),(891,4612194981816908029988),(893,1121514519011033236),(894,37783433377478384785596454),(896,3449191),(906,3481969),(908,1661881595122647120),(911,9445818456959444811983),(912,107),(915,122060220711095),(916,123314603042287727034376258),(918,175925081907225),(919,111225344864159682825822285),(925,3383655),(955,10330559516384881221654),(957,945894393560867997995703713862),(964,136354408882380),(970,1139547059596730551),(983,13208440776058035019846),(984,1117010918779699332),(986,126034501659974902866935813),(996,32040223973969267557703684),(1001,12987016787981436035104),(1004,136349240836228),(1014,140204712927415),(1016,139102583947432),(1022,1540282755446382614),(1024,279807698323500494243930701892),(1027,3383639),(1028,3416445),(1031,140754603155685),(1033,1153060609405583580),(1035,1148557009375371469),(1036,12544348967910376710169),(1037,1148541614467727510),(1038,14093884491596093440062),(1039,3383679),(1041,10330559503190271901704),(1046,1387137825643929625),(1048,1153060607929049303),(1052,309519165997544756919495245870),(1053,572025878327312416),(1054,56497869158021764166160151371535556628),(1056,38387896273767753061204000),(1057,262474421489161483201370275844),(1059,140754200477909),(1061,139102583947446),(1062,1855536379099480096),(1065,3416405),(1067,14093884496544566927454),(1068,3514721),(1069,436900847075852320),(1070,279252317310812180),(1072,1720444885033402462),(1073,3449173),(1074,227806659927749071908561387532),(1078,1099002018432434381),(1079,1253428),(1081,1711437685778686053),(1084,4686022494354065981472),(1085,4686035991410394767380),(1091,1153045213960839328),(1092,16980549716),(1093,262470492037476332793191841836),(1094,563000536660877337),(1096,968383332164452484),(1097,3416373),(1098,16711483545),(1099,136898996650116),(1100,175929443950609),(1101,135254360342663),(1102,38388006967746293205270608),(1103,3514709),(1111,76776087731462880390602822),(1116,85838345315523856779345932),(1118,13245334269153927553118),(1122,4612235508163019046932),(1128,1878069770264682516),(1129,623997043734137423012323491990),(1130,1589839394112970772),(1131,16711352344),(1133,633902378470275654318923940002),(1135,16913473660),(1137,210565000568924),(1140,20771337599841348607198328976205774877),(1142,8276094665860639745236720230613024),(1147,1026942225304125638),(1148,17047691390),(1149,208915733127260),(1150,4612172460519632535584),(1154,1117010917370028164),(1155,135254628819091),(1157,12544200349122673680409),(1160,4686035992510107721753),(1161,563017030878871584),(1162,1085498366040080493),(1175,37783433354950489835978772),(1177,15385147566807795408964),(1180,140754200477925),(1183,1148557009375387855),(1185,4686035998008136097824),(1186,981902929958592674),(1190,76171514226791410088812757),(1193,563003285439946777),(1195,1148554810285105367),(1197,1711436586065731685),(1200,13134644792563942072388),(1206,13208364209916567396390),(1209,609140252142318315476731732115),(1212,1153061709319749815),(1215,13134568226422474448964),(1219,127008023158934),(1223,136347831246941),(1224,9150584977888808198276),(1226,563012082002665504),(1231,122408425186410819356295234),(1233,1585335794821480477),(1240,135254360342735),(1242,1121517267790217412),(1245,122060220588167),(1246,631425893670518139329705582754),(1247,4686035998008269864989),(1248,140204444647665),(1250,555406626740450912682315862942615488167965),(1260,29319919527919614859411478),(1267,37782510954696409709019158),(1277,1148550411231936732),(1279,123709958094993),(1280,13134590746619634556964),(1282,1121528813736173783),(1284,1098999269653364869),(1285,1121517267790217349),(1286,140202162692279),(1290,1013431976714698897),(1292,1391681012522197021),(1294,1387155418031472669),(1301,2924853),(1302,1108003719927685270),(1304,4501446951832146821140),(1305,139104933036257),(1307,1098995421161300116),(1308,633902378027459205012183679138),(1313,1121530463808921815),(1319,139102651064525),(1322,9445881507354093740240),(1334,175928370511901),(1339,1121517267924459668),(1341,132506252247176),(1367,1148557009912447198),(1370,1387155418434150425),(1374,1585320401457225760),(1375,139104932995287),(1376,12876304794493026664514),(1380,38387564200851427920691238),(1381,2435051291319650533380),(1383,3910970977696532979718),(1387,122060220588179),(1402,25703202864),(1403,4686036006804967112752),(1406,15089828501747556081668),(1409,14093884498193834369118),(1413,1819524075560099884),(1417,8438495061204280295303905735229444),(1425,1387164214124453908),(1435,1932095923027591238),(1442,12282306612),(1446,140204377366732),(1449,1116976278860898357),(1451,2150175607069896720337864199553028),(1453,34155954870289456265691158),(1454,132506520756388),(1456,140204444647649),(1466,8264961068879241977881),(1476,1153054010858930285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601279 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x11743e986970185 0x6c43d2858d016e 0xf9c3c987a1157e 0x44409d876902a2) (w 0x10743f887910f2e 0x1e9c02684570062 0xe7c188837e8097 0x12e0258078809f)) (q (w 0x203a03cc337019d 0x1eac3d380af0bfa 0x238c42b404b8096 0x2c3cf803107ce) (w 0x1e9c2bf817b0b52 0x1343cb80010096 0x202418d86b0812f 0x286000837d10a6))) (q (q (w 0x24bc3ab80d90361 0x9dc3c888390496 0x28439e86650b62 0xc41f384830f26) (w 0x13ec00085a906fa 0x10cc218800b0f3e 0x1e9c2bf817b012e 0x25e025804d0f2e)) (q (w 0x1e9c04b80570f49 0x1e9a02bc04b0f36 0x1c416740978336 0x26ec56b84c511a6) (w 0x11940a186e101f6 0x24e43d282210f52 0x1e9c502859300ba 0x1e5c3ab80970ed2)))) (q (q (q (w 0x15c3cc8031009a 0x1e9c0f9804b0f36 0x12e55f80ae8063 0x10bc39781c11115) (w 0x1c540f285b10852 0x1a7c39d881f00a6 0x1e8437786e30dd2 0x1e7425e847b0f26)) (q (w 0x732029c4fb0062 0x1e94018879d097a 0x1b94379805280af 0x26c04e829480a7) (w 0x1c606e886e80bb 0x1343cb80dd0361 0x1143d540978ed2 0x1e9c3c8809710f6))) (q (q (w 0x1e5c000837d075e 0x97a022c769009a 0x172439888631032 0x1143d284d10f4e) (w 0xc43ce8001080a 0x1163b4804d0f2e 0x10140b380390f55 0x1e5c018879d0f42)) (q (w 0x1e7c0228769009a 0x22543ab87a50016 0x1ee022807a8073 0x1ec23680170e4d) (w 0x1ea430581bb015a 0x1143cc87790072 0x214c41e40398f22 0x11740db86ff085e))))) (q (q (q (q (w 0x92c3ab813b0526 0x2ec3d584fb00a6 0x1143cc87930f42 0x1e74005879f08f6) (w 0x2bc02b87a50062 0x52c026879707f2 0x1e443b480390f36 0x1e5c038813a8073)) (q (w 0x2872029c769009a 0xe742ac85511432 0x206a02bc655113e 0x158c307811f021e) (w 0x1e64025879b1486 0x1d5a038c039008a 0x121c023824b1046 0xa34117833f0f22))) (q (q (w 0x1c43d581010b52 0x1cf41538a7b00c2 0x15c34b864b0dfe 0xf430784050d9e) (w 0x2afc3cd80530f52 0x1e7c23d80390096 0x1e743c987a10016 0x1da402687970062)) (q (w 0x242018c0450f32 0xe621e86010b6e 0x1732018c0310f4d 0x123401284d30c52) (w 0x22f43d7403d891e 0x11e2cc81d2808b 0xc2025cb450061 0xa2c018404d831e)))) (q (q (q (w 0x15e06e805680a7 0xc2038c0270fc9 0x924018407b8cfe 0x293c0c189448123) (w 0x295204bc2d9070e 0x6ac018409b8c0e 0x2861ba80ac813b 0x2051c8190001)) (q (w 0x244a640a99222 0x2be3038a38815b 0x1892059c0bd12e5 0xa5c01540b9852e) (w 0x29e1f580a68057 0x1f205dc5a90519 0x161c0b2407d86be 0x2fe06b8256817b))) (q (q (w 0xc2061c20f0061 0x1dc01840c582e6 0x31e123803080ef 0xc2067c1790061) (w 0x68c018407580ea 0x35e25f83408063 0x8b206dc8970fb1 0x35606a81170046)) (q (w 0x7c113855910c9 0x1dea011c023004a 0x126a012c7430e06 0x1b201bc331006e) (w 0x33411840dd89f6 0x10b43564005800a 0x316062809c81c3 0x1532071c43b0e3d)))))) (q (q (q (q (q (w 0x36a072c4e70186 0x3e00c8015001e 0x11d4238840f0141 0x6606982fc802b) (w 0x1b22023c607008d 0x39402340a18142 0x1f02023c607001a 0x104c00740c18182)) (q (w 0x205c49f89bd01a7 0x93417440e78b32 0xbc417580750646 0x3a615982d7130e) (w 0x3ee3e682430fa1 0x82a07ec02d0f91 0x3f2081c69f0c66 0x224c1c0822f1646))) (q (q (w 0x1e2404b87b081fb 0x341c38a4f1412 0x194c319806e812f 0x222404b406f8d3e) (w 0x12f403840978fba 0xfe404b40718fce 0x1db204bc3e70ee6 0x43e1fc810d8122)) (q (w 0x43c08bc0910f79 0x1204059410f812e 0x293c34680b3801e 0xe1c12680eb145a) (w 0xe1c53b8a0b03e6 0x2c2c9857d021e 0x1fd204bc3e7012e 0x47604b810f931e)))) (q (q (q (w 0x237c08e83ff0219 0x2ca04bc097023a 0x3ac516868d0566 0x29dc5058581049a) (w 0x164c005838700b2 0x237a059c11700b3 0x47605585931466 0x2cc08e84050219)) (q (w 0x2ce0f9809707ce 0x3a08ec0110fb9 0x1834090883101c6 0x1fd4202811c81c7) (w 0x10fc3b980e3023b 0xf9c05980970fc6 0x47e2cf87cc81c7 0x1ebc02080370fc9))) (q (q (w 0x25143f382b700ea 0x8bc0b482d71122 0x1a5434b873b1126 0x2840ab87511132) (w 0x81c16385630aea 0x42c56b83c10786 0x47c07687cd0b42 0x10fc3b9876501a2)) (q (w 0x25c3f18037801a 0x2cc07187f307ce 0x1fdc01c811c823f 0x1f8c1f380e3023e) (w 0xe60598773012e 0x282071c0ff0f99 0x1f342d0820702aa 0x1f8c01c83e701c6))))) (q (q (q (q (w 0x26a01cc0970166 0x28343e6409786ea 0x9c3f2809f0fee 0x1fac01c83af0fce) (w 0x3a43c4409b8fae 0x1d4062409f8b86 0x1e5404d87f48143 0x8c204dc7f3013e)) (q (w 0x10c01186cd0c66 0x46c0e1820303fe 0x192c1ab829500fe 0x2dc3e984630d2e) (w 0x34404d87dd0b1a 0x5443eb87eb0072 0x117204dc7f30eca 0x1bbc09b87d3133e))) (q (q (w 0x27e32886530d3a 0x19c42986e5029d 0x189c07c80030162 0x1a001c0430c72) (w 0x1a5c4498853017e 0x1ddc0218003026e 0x3640a8809f0236 0x1f3404d87728007)) (q (w 0x109407340078fc6 0x51c37787f508ba 0x3401c864b0ca6 0x117403c846280cf) (w 0x194c404869d0dde 0x26fa03cc64b0ca2 0x1e5434287f5084a 0x178204dc5a10216)))) (q (q (q (w 0x3c403086850522 0x1fdc033807f0236 0x168406881510136 0x40c11840678f9a) (w 0x78c02180230c66 0xa543bb811b0d9a 0x192c19b804f14da 0x2dc22e84630d2e)) (q (w 0xe403387dd0b1a 0x3440a887d70fd6 0x1f8c3b280070ee6 0xf1c103800e800f) (w 0x8e0068510801f 0x1ada021c00d11b5 0x34082404f801a 0x26e00680ae80cf))) (q (q (w 0x5a04fc00d01dd 0xddc045400d801a 0x33c02082f5092e 0x264200bc075057a) (w 0x3c21f85850aea 0x5c00385a1120a 0x106003801101da 0xdc08583c703d9)) (q (w 0xde3e687f3000e 0x1f3401b87ed0fed 0x1043e64037800e 0x21c00688f68083) (w 0xdc1ba8041087e 0x1a2006c0070022 0x4c412d8029063a 0x1a5c323828f025e))))))) (q (q (q (q (q (q (w 0x1b3c32a820503fe 0x1fcc4ca86e100ae 0x19a014c7f50fd6 0x23143e6816916ba) (w 0x1f7406c80390b52 0x1c1ba87650022 0xdc02387f6806f 0xdd43fa80ed002e)) (q (w 0x1dcc042800d0052 0x1c00887dd01b2 0x29ea00bc0390eca 0x844153862d0062) (w 0x42402b87cd04e6 0xa43fa85a91076 0x3643b98085001a 0x1d9400380110fba))) (q (q (w 0x8fc05040318072 0x30c27680db001e 0xb64114809b15ae 0x10f4303809711ee) (w 0x5c01887f70b32 0x214006802906ea 0x1f7406c80390ee6 0x1e3b280070022)) (q (w 0x1e00380c70f99 0x1b94078811308b9 0x146a006c8d1022a 0x3dc02c400f8c26) (w 0x5e1c385931362 0x5c001c0030f79 0x6d407d87b90f82 0x1c8400380390122)))) (q (q (q (w 0xc3e04017875e 0x2443dc875b0fa2 0xebc3908017001e 0x17a001c039000e) (w 0x2443a5400f80ee 0x15641ce82a7001e 0x1a7c44c80d90456 0x1cc443187370c66)) (q (w 0x45c51988df11f6 0xc008807b11f2 0xe00385930072 0xc008c0910f95) (w 0x90c46f4003800e 0xa540fe812e802f 0x51c32a86970c8e 0x2443b680d103be))) (q (q (w 0x5444ca87210bba 0x235c4ab80ab002e 0x4400380030072 0xe00381f3000e) (w 0x463de80c10f9d 0x5e2c08a430155 0xa60488abf0f9d 0x544468864b0019)) (q (w 0x241c06d400d8052 0x29dc51b82bb083e 0x226c00680c90df6 0xe1c22b8abf0b26) (w 0x244008400d8b02 0x3655f8457001a 0x237c00b888d022d 0xc01c8abf001a))))) (q (q (q (q (w 0x7cc00388d7000e 0xc644004003800e 0x1e2068209063e 0x1cec361815d0949) (w 0x1ad433680890e56 0xc641898800801b 0x5e56084088023 0x5a008c31f0021)) (q (w 0xa600083cb085a 0x5c0a580d107e1 0x1e00880070cee 0x25b400bc095159d) (w 0x1a7c33e87010426 0x1d1439e873f0596 0x16bc1e68657008a 0x56c0008029000e))) (q (q (w 0x1e27d847b0022 0x1140128551166d 0x1c012c2c90866 0x1f9c03880270fca) (w 0x1f5c3fa8245046e 0x1d9400187e10fd6 0x4400640298fee 0x1c427d847b0cae)) (q (w 0x1f843f587d70fce 0x207c26885a90006 0x363fb88730e56 0x1340c684e10fc5) (w 0x2ec3a887cd001a 0x1cac34f881f1132 0x1543f288730e6e 0x1f843fb85c107ce)))) (q (q (q (w 0x5ac589400d8006 0x85457b8b0b01fa 0x2ad4115822f0032 0x19dc1be80d901ba) (w 0x1094024401185fa 0xfc3a886d10a62 0xdf406c87eb020e 0x254c3f180030fc2)) (q (w 0x35a018c7650fba 0x28c4109801915ea 0x134426c815f1616 0x23c33b80110062) (w 0x3641be840107de 0x1fac3eb800d0fba 0x170430885a907ce 0x1d9400187e10fee))) (q (q (w 0xf4a006c7f30052 0xe0411783b3005a 0x1f7406c837d0ffa 0x1b4c4ad87e500aa) (w 0x218439e873f1012 0xbdc27f843300da 0xa42e085a9001a 0x1fcc3b287eb0fae)) (q (w 0x3600187e10fee 0x19c430f816f045d 0x18cc36980e10d7a 0x4621687450e7e) (w 0x661ac87190e5d 0x154c361867110b9 0x81444c88790d2a 0x27fa014c4fb029a)))))) (q (q (q (q (q (w 0x109421687e3082e 0x784338833e8063 0x1b4c38a83610d5a 0x1cfc3a080110c66) (w 0xc440e8ac90e8a 0x1afc58580290ea2 0x1ad4320867705fa 0x1f940ad87eb0fae)) (q (w 0x1fdc27d8237004e 0x1f9401280030fc2 0x1f843fb8237004e 0xd7409940118006) (w 0x1d440428025840a 0x9c3f284d30062 0x960a680248053 0xddc018c20d1429))) (q (q (w 0x1f8c20b80250ea2 0xc3c3b280290032 0x4401387e509a6 0x13ec11b876500e2) (w 0x1f8412287e70fee 0x1fcc3fa800d0006 0xb2c10980168023 0x56c022896d0cfa)) (q (w 0x1c0401387e508f6 0x1d1439e873f0d3e 0x16bc21883830cae 0x1f9c03884fb0022) (w 0x1fac3fa8245046e 0xc3f087f70fe6 0x5e48587dc8023 0x280426d802d0171)))) (q (q (q (w 0x134423d889d12c2 0xe5402a80710fca 0x127c2d485c10fd6 0x1bd45818433002e) (w 0x1cac398881f10c6 0x5200bc0030fc2 0x1f8c0ab8887041a 0xc3f0804d031a)) (q (w 0x1f9c32b8016802b 0x1f3444687dd002a 0x1a7c40f88990ea2 0x23ec30887370e56) (w 0x1fdc00680110b82 0x1fcc3b280030fc2 0x1ed405c8960801b 0x134408a864b0de6))) (q (q (w 0x1be44bf401196b6 0x44066802b00e6 0x43a008cb5b09a2 0x1f9c00187e1048a) (w 0x1cdc0378772802b 0x134402680150b92 0x254c3ee80270fca 0x1fcc3f382450fea)) (q (w 0x166c3b280030fc2 0xcfa00ac00d0452 0x1cec361869d03ca 0x192c32486511126) (w 0x1fac3eb827b022a 0x1fcc03880030fc2 0x13e401387e5093e 0x1fd42d9842503de))))) (q (q (q (q (w 0x54428e401782a2 0x11841328a008033 0x19f43718115044a 0x201c34f86530de6) (w 0xf3402886d90da2 0x2d6c23d840d079e 0x352012c01902a2 0x1bbc42186530c66)) (q (w 0x11742ac8383070a 0x544012801b13b2 0x1af429a8aca8037 0x201c38a81190042) (w 0x1b8c37482cb0ca6 0xd6455e83d50dde 0x1f5c00b801b09a6 0xc3f081510fd6))) (q (q (w 0x127c3f98071072a 0x2d5a00bc0270fca 0x1bcc38781cb0e5e 0x1c1437f873b0ca6) (w 0xec40f781c509f2 0x3d4078847b084a 0xf200dc28501e6 0x5bc2b6822f1456)) (q (w 0x3d420682fd15fa 0xd5c426402181e6 0x344010402580b6 0xfb43b94021881a) (w 0xe543f587d70042 0x9401387e508f6 0x1fcc0a8849f00e2 0x25b2010c0030fc2)))) (q (q (q (w 0x216c245815d0a42 0x1274353866f055e 0x1cec0f281cb15fa 0x1b8c34f86530de6) (w 0x8422e86ef0dca 0x1c41ca81510fae 0x1f9423d849f0fe6 0x1f8407980f5004e)) (q (w 0xa1c04c40218006 0xc3c2698359169a 0x16cc00b801b0042 0x1f843f587d70fea) (w 0x1fcc03881510006 0x5e24f80270fca 0x18cc361800500d5 0x1cdc395873503ce))) (q (q (w 0x13e42e286fd1226 0xa142fa85f70b4e 0x5443f587d7084a 0x134400187e10b36) (w 0x1637b816f0252 0x144f383fb0021 0x134405387eb0fae 0x160a880030fc2)) (q (w 0xfc02d83fb0055 0x1b9437188fd1266 0x1457e88ed0e52 0x1bdc30b80a702de) (w 0x1f9400b85c109a2 0x1f5c1ca8071004e 0x1f8422b87f30fd6 0x1624f81510006)))))))) (q (q (q (q (q (q (w 0x5400280130fb9 0x1d9400187e10452 0x8a42428005801a 0x84c0fb4011801a) (w 0x4e052864d0dd6 0x55c23780350ae1 0x41c3a884b906ee 0xcc3f280c909a2)) (q (w 0x1fcc3b28445004e 0x1fd400287e3001a 0x2d4c00040058022 0xc3f080050fba) (w 0x17fc40b86de800b 0x1e408d400d8fee 0x460a880d107fe 0x23ec05d81f111d1))) (q (q (w 0x207c40484310866 0x754328869d0c92 0x56325889301a2 0x101c32a86470261) (w 0x5e21884330d6a 0x6e11b8417010d 0x187c17e8081002d 0x10cc218806515fa)) (q (w 0x3d406880150236 0x24c2b8401781e6 0x1d440ab8031011a 0x29ec14882bb002e) (w 0xdd410c807f0fba 0x1fd400a811b00c2 0x109421687e30036 0x3443eb87eb000a)))) (q (q (q (w 0x1f843b280850ee6 0x25e43e640158006 0x1fdc21280050bfe 0xc5c1b14017802a) (w 0x1a5c45c85fb00ba 0x1954468864710b2 0x109c21583ff0022 0xc242b8402181a2)) (q (w 0x28c3ee800913f6 0x1f8408d864b10a6 0x1d9406880050006 0x16e411e85f4804f) (w 0xc240ec86dd013a 0x30c072828309da 0x181c027859b06ea 0x143e6802700c2))) (q (q (w 0x1fd401087e3004f 0x21400a87f7002e 0x1f843f587d70ee6 0x1d94002851f0006) (w 0x191401d4015884a 0x1a5c2308abd0952 0x1a0c345889310b2 0x2d413b8275067e)) (q (w 0x243f2800d002f 0x147c3f587d7046e 0x3d40688085000a 0x1dcc00a80190f9a) (w 0x363b280030fc2 0x1fd41ff88d51345 0x1dcc0688015001a 0x73c106400d8eca))))) (q (q (q (q (w 0x1400182370036 0x245200dc00d0fc6 0x1cb42e284f903f6 0x207c34b873710c2) (w 0xcfc34188930c66 0x8643ee80090fca 0x1fdc2d480b504ee 0x1f8c1ba87eb0fae)) (q (w 0x6c3fa8005001a 0x214068808301ea 0xc3f08773002a 0x111401340058eca) (w 0x1f8c0428773000a 0x1f34063801b001a 0x3600187be800b 0x3400ac0910009))) (q (q (w 0x8621687d08037 0x9e22e81631081 0x26d41d2838b01d5 0x1f0c30f82b9003a) (w 0x1ee401280070d6a 0x2c3e287c70222 0x1e1f380010f7a 0x26d41b88369005d)) (q (w 0x12f43e182b905ea 0xf9c1fe83ed000e 0x3d43a58077004e 0x13ec00c807d0196) (w 0x3443e887c50f7a 0x1e002800b0002 0x1c00ec1b50009 0x52c3e5801b0042)))) (q (q (q (w 0x1ef42fe8846800f 0x4002858f0f9e 0x2712003c01b000e 0x3d40798afd0c3e) (w 0x54003402188a6 0xffc4a187d0800f 0x22e400f8020804b 0x191c3e387cb0026)) (q (w 0x51c32a80110dca 0x743dc83ff01a2 0x6c00380250bba 0x12003c0150296) (w 0x1e0038011821a 0x1e00380ab0009 0x159c2b580bd1095 0x1430580031466))) (q (q (w 0x244002800711be 0x2b44234003800a 0x1a5c0b840138f86 0xae41f3800f11a2) (w 0x8c2007c111013e 0x1f4445780dd0596 0x1a5c37f81e50f8e 0x1bdc094803f02de)) (q (w 0x3c3e184bd09a2 0x170406881430f8a 0x2d84006807b0f72 0x14003800b0b02) (w 0x2a43de40038006 0x24e406f400b8fa2 0x3b4005858f0c0a 0xc006807b0222)))))) (q (q (q (q (w 0x543e58007000a 0x163c42340038022 0x6407a8016800f 0x243e1876d01a2) (w 0x1ee4001851f085a 0x1f040a887c70036 0x10c28780d28013 0x205c2c78581155e)) (q (w 0x243e888170312 0x143de80030f9e 0x10b44df876c8013 0x1f42005c1510036) (w 0x1ef4004800b000e 0x204a003c0050f82 0x156a004c847082e 0x105c00484e906ea))) (q (q (w 0x18a004c003000a 0x5bc46886970c96 0x2c8c0ea83e7042a 0x4042ad882d045e) (w 0x147c1ba801310da 0x1db406887c70f72 0x1f4400d800911be 0x211c2b585811382)) (q (w 0x1db40a18003000a 0x1404880070f7a 0x6c5ba8000800f 0x406c81948013) (w 0x1b2a005c0070036 0x8c3b680c31712 0x142c78003088a 0x41be8b610abe)))) (q (q (w 0x1c00287d10012 0x14048800b0036 0x1f04012876c8003 0x182430787cf0c06) (w 0x1400d80030002 0x1c0a887c0800f 0x1400180010c1e 0x1403d80050122)) (w 0x14a001c04b0003 0x187cd0002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h27 h28 h30 h32 h44 h58 h59 h64 h78 h79 h92 h100 h108 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601279 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1196 32),Z2346,Z3293⟩,⟨Z262,(R u79 Z1596 79),Z2537,Z3546⟩,⟨(R u79 Z550 79),(R u101 Z1890 101),Z2815,Z3787⟩,⟨Z932,(R u57 Z2074 57),(R u121 Z2975 121),Z3992⟩⟩,⟨⟨(R u1 Z37 1),Z1282,(R Z2380 u78 78),Z3322⟩,⟨Z396,(R u101 (R u65 Z1698 65) 101),Z2606,Z3620⟩,⟨(R u92 Z599 92),(R u101 Z1932 101),Z2863,Z3837⟩,⟨(R u92 Z1020 92),Z2161,(R u121 Z3041 121),(R Z4028 u20 20)⟩⟩,⟨⟨Z87,Z1393,Z2416,Z3403⟩,⟨(R u65 Z446 65),Z1757,(R u37 (R u21 Z2716 21) 37),Z3694⟩,⟨Z777,(R u37 Z1972 37),Z2901,Z3884⟩,⟨Z1076,(R Z2218 u108 108),Z3158,(R Z4056 u27 27)⟩⟩,⟨⟨Z141,(R u85 Z1481 85),(R (R Z2460 u44 44) u64 64),Z3456⟩,⟨Z489,Z1817,Z2778,Z3756⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2033 u36 36),(R u121 Z2932 121),Z3930⟩,⟨(R u21 Z1130 21),(R u101 Z2320 101),(R (R Z3233 u59 59) u64 64),(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1214,Z2350,Z3301⟩,⟨(R (R Z295 u69 69) u78 78),(R u32 Z1614 32),Z2560,Z3568⟩,⟨(R u79 Z556 79),(R u101 Z1896 101),Z2837,Z3820⟩,⟨(R (R Z960 u20 20) u27 27),(R u121 Z2096 121),(R u121 Z2980 121),Z4010⟩⟩,⟨⟨(R u1 Z42 1),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2385,Z3327⟩,⟨Z404,Z1729,(R Z2619 u59 59),Z3644⟩,⟨(R u79 Z657 79),(R u101 Z1937 101),Z2875,Z3868⟩,⟨(R u92 Z1032 92),(R Z2167 u108 108),(R u57 Z3106 57),(R Z4032 u20 20)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1429 92),(R u79 Z2421 79),Z3432⟩,⟨Z459,Z1782,(R u101 (R u85 Z2742 85) 101),Z3710⟩,⟨Z792,(R u101 Z1987 101),(R Z2908 u116 116),(R Z3900 u20 20)⟩,⟨(R u21 Z1083 21),Z2276,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4060 u27 27)⟩⟩,⟨⟨(R u100 Z174 100),Z1533,Z2469,Z3496⟩,⟨Z505,(R u100 Z1857 100),Z2793,Z3761⟩,⟨Z883,(R u100 Z2044 100),(R u121 Z2936 121),(R (R Z3943 u20 20) u78 78)⟩,⟨(R u21 Z1142 21),Z2330,Z3240,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2358,(R Z3312 u96 96)⟩,⟨(R u79 Z334 79),(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2586,Z3610⟩,⟨Z565,(R u37 Z1906 37),Z2841,Z3827⟩,⟨Z972,(R u121 Z2109 121),(R u121 Z3027 121),(R (R Z4018 u20 20) u27 27)⟩⟩,⟨⟨(R u65 Z64 65),(R u92 Z1317 92),Z2394,Z3337⟩,⟨(R u1 Z421 1),(R Z1735 u36 36),(R Z2641 u116 116),Z3661⟩,⟨(R Z697 u30 30),(R u101 Z1941 101),(R Z2883 u64 64),Z3876⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2188,(R u57 Z3118 57),Z4040⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1436 92),(R u79 Z2427 79),Z3437⟩,⟨Z471,(R u100 Z1796 100),Z2764,Z3718⟩,⟨(R u32 Z796 32),(R u101 Z1998 101),(R u57 Z2924 57),(R Z3915 u60 60)⟩,⟨(R u85 Z1105 85),(R u37 Z2285 37),Z3205,(R Z4064 u27 27)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1552 u78 78) u96 96),(R Z2484 u108 108),Z3506⟩,⟨Z512,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2797,Z3769⟩,⟨(R Z906 u20 20),(R u100 Z2050 100),(R u121 Z2940 121),(R Z3957 u78 78)⟩,⟨(R u85 Z1159 85),Z2336,Z3258,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1271 121),Z2369,Z3317⟩,⟨Z365,(R u37 (R u1 Z1672 1) 37),(R Z2591 u116 116),Z3616⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1910 37),Z2855,Z3831⟩,⟨Z983,(R (R Z2140 u44 44) u58 58),(R u121 Z3037 121),(R Z4024 u20 20)⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1369 92),(R u79 Z2412 79),Z3357⟩,⟨(R u65 Z437 65),(R u100 Z1752 100),(R Z2645 u116 116),Z3668⟩,⟨(R u79 Z772 79),(R u37 Z1961 37),Z2888,Z3880⟩,⟨(R u85 Z1066 85),(R (R Z2195 u44 44) u59 59),(R u121 Z3143 121),(R Z4051 u27 27)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u92 Z1446 92) u96 96),Z2437,Z3447⟩,⟨Z475,(R u100 Z1800 100),Z2768,Z3724⟩,⟨(R (R Z829 u78 78) u96 96),Z2025,(R u57 Z2928 57),Z3923⟩,⟨(R u85 Z1109 85),(R u101 Z2310 101),Z3209,(R Z4098 u60 60)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1579 u15 15) u27 27),Z2488,Z3524⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 Z1875 37),Z2806,Z3782⟩,⟨Z925,(R u100 Z2056 100),(R u121 Z2944 121),(R Z3982 u20 20)⟩,⟨(R u85 Z1171 85),Z2342,Z3262,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1197 32),Z2347,Z3295⟩,⟨Z264,Z1597,Z2541,Z3563⟩,⟨(R u79 Z551 79),(R u101 Z1891 101),Z2823,Z3791⟩,⟨Z933,(R u57 Z2076 57),(R u121 Z2976 121),Z3996⟩⟩,⟨⟨(R u1 Z38 1),Z1288,(R Z2381 u78 78),Z3323⟩,⟨Z401,(R u101 (R u65 Z1703 65) 101),(R Z2615 u59 59),Z3632⟩,⟨(R u92 Z603 92),(R u101 Z1933 101),Z2866,Z3854⟩,⟨(R u92 Z1023 92),(R Z2164 u108 108),(R u92 Z3091 92),(R Z4029 u20 20)⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1422 92),(R u79 Z2417 79),Z3424⟩,⟨(R u65 Z447 65),Z1758,(R u37 (R u21 Z2719 21) 37),Z3696⟩,⟨(R u32 Z789 32),(R u37 Z1973 37),Z2905,Z3885⟩,⟨(R u21 Z1077 21),(R Z2219 u108 108),(R (R Z3179 u58 58) u64 64),(R Z4057 u27 27)⟩⟩,⟨⟨Z146,(R u85 Z1490 85),(R (R Z2461 u44 44) u64 64),Z3458⟩,⟨Z495,(R u100 Z1845 100),Z2790,Z3758⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2034 u36 36),(R u121 Z2933 121),Z3933⟩,⟨(R u21 Z1131 21),(R u101 Z2322 101),(R (R Z3234 u59 59) u64 64),(R Z4138 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1215,Z2353,Z3302⟩,⟨(R (R Z297 u69 69) u78 78),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R Z2562 u58 58),Z3569⟩,⟨(R u79 Z557 79),(R u101 Z1898 101),Z2838,Z3823⟩,⟨Z967,(R u121 Z2100 121),(R u121 Z2981 121),(R Z4011 u60 60)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2387,Z3328⟩,⟨Z405,Z1730,(R Z2620 u59 59),Z3645⟩,⟨(R u79 Z660 79),(R u101 Z1938 101),Z2878,Z3873⟩,⟨(R Z1038 u116 116),Z2168,(R u57 Z3111 57),(R Z4033 u20 20)⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1430 92),(R u79 Z2424 79),Z3433⟩,⟨Z460,Z1785,(R u101 (R u85 Z2745 85) 101),Z3713⟩,⟨(R u32 Z793 32),(R u101 Z1995 101),(R Z2910 u116 116),(R Z3902 u27 27)⟩,⟨(R Z1102 u30 30),(R u37 Z2278 37),Z3186,(R Z4061 u27 27)⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z1547 u78 78) u96 96),Z2477,Z3500⟩,⟨(R Z506 u78 78),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2794,Z3762⟩,⟨Z900,Z2045,(R u121 Z2937 121),(R Z3944 u78 78)⟩,⟨(R u21 Z1144 21),Z2332,Z3242,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1242 57),Z2361,(R Z3314 u96 96)⟩,⟨(R u79 Z335 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2588 u116 116),Z3613⟩,⟨(R Z586 u28 28),(R u37 Z1907 37),Z2849,Z3828⟩,⟨Z980,Z2112,(R u121 Z3028 121),(R Z4020 u20 20)⟩⟩,⟨⟨(R u65 Z65 65),(R u92 Z1325 92),Z2399,Z3339⟩,⟨(R u1 Z423 1),(R u100 Z1749 100),(R Z2642 u116 116),Z3663⟩,⟨(R u79 Z751 79),Z1958,(R Z2884 u64 64),Z3877⟩,⟨(R u85 Z1060 85),(R (R Z2191 u44 44) u59 59),(R u121 Z3132 121),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1440 92),(R u79 Z2428 79),Z3439⟩,⟨Z472,(R u100 Z1797 100),Z2765,Z3719⟩,⟨(R u32 Z797 32),(R u101 Z2000 101),(R u57 Z2925 57),(R Z3918 u78 78)⟩,⟨(R u85 Z1106 85),(R u37 Z2287 37),Z3206,Z4082⟩⟩,⟨⟨(R u100 Z182 100),Z1553,Z2485,Z3519⟩,⟨Z516,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2802,Z3776⟩,⟨Z921,Z2051,(R u121 Z2941 121),(R (R Z3958 u60 60) u78 78)⟩,⟨(R u85 Z1167 85),Z2339,Z3259,(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1274 121),Z2372,Z3318⟩,⟨Z371,(R u37 (R u1 Z1677 1) 37),Z2592,Z3617⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1911 37),Z2856,Z3832⟩,⟨Z984,(R (R Z2141 u44 44) u58 58),(R u121 Z3038 121),(R Z4025 u20 20)⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1370 92),Z2413,Z3372⟩,⟨(R u65 Z440 65),(R u100 Z1753 100),Z2646,Z3670⟩,⟨(R u79 Z773 79),(R u37 Z1969 37),Z2893,Z3881⟩,⟨(R u85 Z1068 85),Z2211,(R u121 Z3144 121),(R Z4052 u27 27)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1461 21),(R (R Z2456 u44 44) u64 64),Z3449⟩,⟨Z477,(R u100 Z1801 100),Z2770,Z3746⟩,⟨(R u21 (R u1 Z836 1) 21),Z2026,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3924 u27 27)⟩,⟨(R u85 Z1111 85),(R u101 Z2311 101),Z3210,Z4119⟩⟩,⟨⟨Z188,(R u79 Z1591 79),(R u57 Z2490 57),Z3525⟩,⟨(R u79 Z545 79),(R u37 Z1879 37),Z2811,Z3783⟩,⟨Z927,Z2064,(R u121 Z2945 121),Z3984⟩,⟨Z1182,Z2343,Z3263,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1202 32),Z2348,Z3296⟩,⟨Z265,(R u79 Z1598 79),Z2551,Z3564⟩,⟨Z554,(R u101 Z1894 101),Z2824,Z3792⟩,⟨Z936,(R u57 Z2080 57),(R u121 Z2977 121),Z3998⟩⟩,⟨⟨(R u1 Z39 1),Z1296,Z2382,Z3325⟩,⟨Z402,(R u101 (R u65 Z1704 65) 101),(R Z2616 u59 59),Z3635⟩,⟨Z618,(R u101 Z1934 101),Z2869,Z3861⟩,⟨Z1027,(R Z2165 u108 108),(R (R Z3099 u108 108) u116 116),(R Z4030 u20 20)⟩⟩,⟨⟨(R u1 Z92 1),(R u92 Z1424 92),(R u79 Z2418 79),Z3427⟩,⟨(R u65 Z450 65),Z1763,(R u37 (R u21 Z2720 21) 37),Z3707⟩,⟨Z790,(R u101 Z1985 101),(R Z2906 u116 116),Z3886⟩,⟨(R u21 Z1080 21),(R Z2220 u108 108),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4058 u27 27)⟩⟩,⟨⟨Z152,(R u85 Z1493 85),Z2464,Z3488⟩,⟨Z500,(R u100 Z1848 100),Z2791,Z3759⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z2042 100),(R u121 Z2934 121),(R Z3937 u60 60)⟩,⟨(R u21 Z1133 21),Z2325,(R (R Z3236 u59 59) u64 64),(R Z4145 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1220,Z2354,Z3304⟩,⟨(R (R Z298 u69 69) u78 78),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2563 u58 58),Z3570⟩,⟨Z558,(R u101 (R Z1904 u69 69) 101),Z2839,Z3825⟩,⟨Z969,(R u121 Z2102 121),(R u121 Z2982 121),(R Z4012 u60 60)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1312 u28 28) u58 58),Z2388,Z3331⟩,⟨(R u1 Z408 1),Z1732,Z2636,Z3649⟩,⟨(R Z692 u30 30),(R u101 Z1939 101),(R Z2880 u64 64),Z3874⟩,⟨(R u21 Z1046 21),(R Z2169 u108 108),(R u57 Z3112 57),(R Z4034 u27 27)⟩⟩,⟨⟨(R u65 Z115 65),(R u92 Z1434 92),Z2425,Z3434⟩,⟨Z462,(R Z1787 u36 36),(R u101 (R u85 Z2746 85) 101),Z3715⟩,⟨(R u32 Z794 32),(R u101 Z1996 101),(R Z2911 u116 116),Z3905⟩,⟨(R u85 Z1103 85),(R u37 Z2281 37),Z3187,(R (R Z4062 u27 27) u60 60)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1549 u78 78) u96 96),(R Z2482 u108 108),Z3501⟩,⟨(R Z508 u78 78),(R (R u100 Z1866 100) u108 108),Z2795,Z3763⟩,⟨Z901,(R u100 Z2048 100),(R u121 Z2938 121),(R (R Z3945 u27 27) u78 78)⟩,⟨Z1154,Z2333,Z3245,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1245 57),Z2366,(R Z3315 u96 96)⟩,⟨(R Z349 u69 69),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2589 u116 116),Z3614⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1908 37),Z2850,Z3829⟩,⟨Z981,Z2117,(R u121 Z3029 121),(R Z4021 u20 20)⟩⟩,⟨⟨(R u65 Z66 65),(R u92 Z1328 92),Z2409,Z3341⟩,⟨Z429,(R u100 Z1750 100),(R Z2643 u116 116),Z3665⟩,⟨(R u79 Z756 79),(R u37 Z1959 37),(R Z2885 u64 64),Z3878⟩,⟨(R u85 Z1062 85),(R (R Z2193 u44 44) u59 59),(R u121 Z3137 121),Z4048⟩⟩,⟨⟨(R u65 Z126 65),(R (R u92 Z1441 92) u96 96),Z2429,Z3441⟩,⟨Z473,(R u100 Z1798 100),Z2766,Z3721⟩,⟨(R u79 Z810 79),Z2011,(R u57 Z2926 57),Z3921⟩,⟨(R u85 Z1107 85),(R u37 Z2291 37),Z3207,Z4096⟩⟩,⟨⟨(R u100 Z183 100),(R u32 Z1557 32),(R Z2486 u108 108),Z3521⟩,⟨Z521,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2803,Z3778⟩,⟨Z922,(R u100 Z2054 100),(R u121 Z2942 121),(R Z3960 u78 78)⟩,⟨(R u85 Z1168 85),Z2340,Z3260,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1277 121),(R Z2378 u78 78),Z3319⟩,⟨Z372,(R u37 (R u1 Z1678 1) 37),(R Z2593 u116 116),Z3618⟩,⟨Z593,(R u37 Z1912 37),Z2858,Z3833⟩,⟨Z985,(R Z2142 u58 58),(R u121 Z3039 121),(R Z4026 u20 20)⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1372 92),Z2414,Z3378⟩,⟨(R u65 Z441 65),(R u100 Z1754 100),Z2648,Z3689⟩,⟨(R u79 Z775 79),(R u37 Z1970 37),Z2899,Z3882⟩,⟨(R u85 Z1073 85),Z2214,(R u121 Z3150 121),(R Z4054 u27 27)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),(R (R Z2458 u44 44) u64 64),Z3452⟩,⟨Z478,Z1808,Z2771,Z3747⟩,⟨(R u21 (R u1 Z842 1) 21),Z2027,(R u121 Z2930 121),Z3926⟩,⟨(R u85 Z1112 85),(R u101 Z2316 101),Z3211,(R Z4121 u60 60)⟩⟩,⟨⟨Z247,Z1592,Z2511,Z3530⟩,⟨Z547,(R u37 (R Z1888 u5 5) 37),Z2812,Z3784⟩,⟨Z929,(R u57 Z2067 57),(R u121 Z2973 121),(R Z3985 u27 27)⟩,⟨(R u32 Z1190 32),Z2344,Z3291,(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1205 u20 20),Z2349,Z3298⟩,⟨(R Z270 u5 5),(R u79 Z1599 79),Z2557,Z3566⟩,⟨(R u79 Z555 79),(R u101 Z1895 101),Z2829,Z3816⟩,⟨(R (R Z957 u20 20) u27 27),(R u121 Z2093 121),(R u121 Z2978 121),Z4008⟩⟩,⟨⟨(R u1 Z41 1),(R (R Z1309 u28 28) u30 30),Z2383,Z3326⟩,⟨Z403,Z1712,(R Z2618 u59 59),Z3641⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1936 101),Z2872,Z3866⟩,⟨(R u92 Z1029 92),(R Z2166 u108 108),Z3105,(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1428 92),Z2420,Z3428⟩,⟨Z455,Z1765,(R u101 (R u85 Z2736 85) 101),Z3708⟩,⟨(R u32 Z791 32),(R u101 Z1986 101),(R Z2907 u116 116),Z3899⟩,⟨(R u21 Z1082 21),(R Z2221 u108 108),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4059 u27 27)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1496,Z2465,Z3491⟩,⟨Z501,(R u100 Z1851 100),Z2792,Z3760⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z2043 100),(R u121 Z2935 121),Z3939⟩,⟨(R u21 Z1140 21),Z2329,Z3239,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1221,Z2356,Z3307⟩,⟨(R u79 Z331 79),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z2565 u58 58),Z3608⟩,⟨Z562,Z1905,Z2840,Z3826⟩,⟨Z971,(R u121 Z2106 121),(R u121 Z3026 121),(R Z4017 u20 20)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2390,Z3333⟩,⟨(R u1 Z417 1),(R Z1734 u36 36),Z2639,Z3651⟩,⟨(R Z694 u30 30),(R u101 Z1940 101),(R Z2881 u64 64),Z3875⟩,⟨(R u21 Z1052 21),Z2170,(R u57 Z3117 57),Z4037⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1435 92),(R u79 Z2426 79),Z3436⟩,⟨Z463,(R Z1788 u36 36),Z2753,Z3716⟩,⟨Z795,(R u101 Z1997 101),(R u57 Z2923 57),Z3911⟩,⟨(R u85 Z1104 85),(R u37 Z2284 37),Z3198,(R Z4063 u27 27)⟩⟩,⟨⟨Z179,(R (R Z1550 u78 78) u96 96),(R Z2483 u108 108),Z3505⟩,⟨(R Z511 u78 78),(R (R u100 Z1867 100) u116 116),Z2796,Z3764⟩,⟨Z903,(R u100 Z2049 100),(R u121 Z2939 121),(R Z3950 u78 78)⟩,⟨(R u85 Z1156 85),Z2335,Z3252,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1265 121),Z2367,(R Z3316 u96 96)⟩,⟨Z353,(R u37 (R u1 Z1666 1) 37),(R Z2590 u116 116),Z3615⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1909 37),Z2853,Z3830⟩,⟨Z982,(R (R Z2138 u44 44) u58 58),(R u121 Z3036 121),(R Z4023 u20 20)⟩⟩,⟨⟨(R u65 Z67 65),Z1339,Z2411,Z3351⟩,⟨(R u65 Z434 65),(R u100 Z1751 100),(R Z2644 u116 116),Z3666⟩,⟨(R u79 Z757 79),(R u37 Z1960 37),Z2887,Z3879⟩,⟨(R u85 Z1065 85),(R (R Z2194 u44 44) u59 59),(R u121 Z3138 121),Z4049⟩⟩,⟨⟨(R u65 Z127 65),(R (R u92 Z1443 92) u96 96),Z2435,Z3445⟩,⟨Z474,(R u100 Z1799 100),Z2767,Z3722⟩,⟨(R u79 Z812 79),Z2019,(R u57 Z2927 57),(R Z3922 u20 20)⟩,⟨(R u85 Z1108 85),(R u101 Z2304 101),Z3208,(R Z4097 u60 60)⟩⟩,⟨⟨(R u100 Z186 100),(R u32 Z1562 32),(R Z2487 u108 108),Z3522⟩,⟨(R (R Z533 u15 15) u27 27),(R u37 Z1873 37),Z2804,Z3780⟩,⟨Z924,(R u100 Z2055 100),(R u121 Z2943 121),(R Z3981 u20 20)⟩,⟨(R u85 Z1170 85),Z2341,Z3261,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z1280 121),(R Z2379 u78 78),Z3321⟩,⟨Z378,(R u101 (R u65 Z1692 65) 101),Z2594,Z3619⟩,⟨(R u92 Z597 92),(R u37 Z1913 37),Z2859,Z3835⟩,⟨(R u92 Z1017 92),(R (R Z2143 u44 44) u58 58),(R u121 Z3040 121),(R Z4027 u20 20)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1375 92),(R u79 Z2415 79),Z3395⟩,⟨(R u65 Z443 65),Z1755,(R u37 (R u21 Z2710 21) 37),Z3690⟩,⟨(R u79 Z776 79),(R u37 Z1971 37),Z2900,Z3883⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2217 u108 108),Z3155,(R Z4055 u27 27)⟩⟩,⟨⟨Z139,(R u85 Z1478 85),(R Z2459 u64 64),Z3454⟩,⟨Z479,Z1811,Z2776,Z3749⟩,⟨(R u21 (R u1 Z849 1) 21),Z2031,(R u121 Z2931 121),Z3927⟩,⟨Z1128,(R u101 Z2317 101),(R (R Z3232 u59 59) u64 64),Z4124⟩⟩,⟨⟨Z258,(R u79 Z1595 79),(R u121 Z2516 121),Z3543⟩,⟨Z548,(R u101 Z1889 101),Z2814,Z3786⟩,⟨Z930,(R u57 Z2070 57),(R u121 Z2974 121),(R Z3986 u27 27)⟩,⟨(R u32 Z1191 32),Z2345,Z3292,(R u32 Z1191 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

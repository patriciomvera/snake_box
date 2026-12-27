import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s2671181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 1925295) (lf 138554572243056) (lf 1925295) (lf 1925295)) (lf 7449747535) (lf 139104396091597)) (node (node (lf 13758505101) (lf 3375473) (lf 13758505101) (lf 13758505101)) (lf 8855301943827497320592) (lf 9003002018649834406084) (lf 811059)) (node (node (lf 1253401) (lf 1376291) (lf 1253401) (lf 1253401)) (lf 139100905971885) (lf 123709890978005) (lf 69826438225983)) (node (node (lf 15100813465) (lf 15301640259) (lf 15100813465) (lf 15100813465)) (lf 125908377182341) (lf 1859683) (lf 3522833))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (lf 15906218149) (lf 8781650092566125265038) (lf 62129856700463)) (node (node (lf 82209907429036952849072140) (lf 3309947) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1387141674136125476) (lf 122060220809414) (lf 16712114389)) (node (node (lf 155037179789339) (lf 12080971828) (lf 155037179789339) (lf 155037179789339)) (lf 140200686117039) (lf 9298167940976811344076) (lf 1148555359906676926)) (node (node (lf 29140078338053) (lf 123159530176596) (lf 29140078338053) (lf 29140078338053)) (lf 8486466157489704943750) (lf 13134568224772871192612) (lf 3277089))) (node (node (node (lf 2617434119) (lf 3211615) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 15101206733) (lf 9372026984762365821102)) (node (node (lf 12013707411) (lf 83572547584016) (lf 12013707411) (lf 12013707411)) (lf 12752142502) (lf 16711950553) (lf 8523849851)) (node (node (lf 12684796045) (lf 12080144436) (lf 12684796045) (lf 12684796045)) (lf 1441187619047604256) (lf 140202833862871) (lf 141304224555201)) (node (node (lf 1026919682631049348) (lf 138552827412566) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 745549) (lf 131407143297191) (lf 3178801))) (node (node (node (lf 92919001325703) (lf 3359079) (lf 92919001325703) (lf 92919001325703)) (lf 97318524493969) (lf 14698586323) (lf 141303419363537)) (node (node (lf 14295408787) (lf 11275534360) (lf 14295408787) (lf 14295408787)) (lf 68723839311917) (lf 14967070875) (lf 1711436586065690716)) (node (node (lf 122058542678170) (lf 117660629778496) (lf 122058542678170) (lf 122058542678170)) (lf 1630403) (lf 53332555735073) (lf 3260675)) (node (node (lf 792726454291169416) (lf 139653278580836) (lf 792726454291169416) (lf 792726454291169416)) (lf 7315529805) (lf 1925347) (lf 3244351)))) (node (node (node (node (lf 286727) (lf 3162443) (lf 286727) (lf 286727)) (node (lf 3288703013) (lf 139654889193596) (lf 3288703013) (lf 3288703013)) (lf 7449862223) (lf 139104127590573)) (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (lf 11289668610479358230546) (lf 9003002017000365523092) (lf 2007267)) (node (node (lf 1261025489527685140) (lf 1597475) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1564735) (lf 14832853205) (lf 1720444884026638398)) (node (node (lf 10805780625) (lf 1925187) (lf 10805780625) (lf 10805780625)) (lf 47834057990151) (lf 1053968771944571074) (lf 3211543))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 62128917192781) (lf 110620845065368920025317422)) (node (node (lf 114908697043081) (lf 3416479) (lf 114908697043081) (lf 114908697043081)) (lf 1387141674136010772) (lf 119311441764505) (lf 16980549813)) (node (node (lf 12550627475) (lf 14228455508) (lf 12550627475) (lf 12550627475)) (lf 17114325179) (lf 53332690001999) (lf 141304359002305)) (node (node (lf 10773132750418740527108) (lf 15772319828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14027382921) (lf 1099004218327990436) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 132505178579089) (lf 62129856946225)) (node (node (lf 29138736029715) (lf 13087408144) (lf 29138736029715) (lf 29138736029715)) (lf 94905178124558541550665754) (lf 9150593986187843240088) (lf 8523833403)) (node (node (lf 990879889287708812) (lf 123157382692916) (lf 990879889287708812) (lf 990879889287708812)) (lf 141300197630113) (lf 17114603743) (lf 141303419248833)) (node (node (lf 11745435815) (lf 15033262176) (lf 11745435815) (lf 11745435815)) (lf 1679555) (lf 130857387475110) (lf 3309875))) (node (node (node (lf 9731907717) (lf 3506535) (lf 9731907717) (lf 9731907717)) (lf 132503030849681) (lf 14698569875) (lf 132507057660081)) (node (node (lf 14295441557) (lf 13087473688) (lf 14295441557) (lf 14295441557)) (lf 11658900734477227950124) (lf 68725987057755) (lf 1711436585126035516)) (node (node (lf 1318945) (lf 12885778496) (lf 1318945) (lf 1318945)) (lf 55531042086981) (lf 1585320401457250336) (lf 3350935)) (node (node (lf 96768366002312) (lf 16644882534) (lf 96768366002312) (lf 96768366002312)) (lf 14027432133) (lf 62129722662989) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 16040730831) (lf 9298240007368015970476)) (node (node (lf 13892722831) (lf 3391859) (lf 13892722831) (lf 13892722831)) (lf 1532083) (lf 1540282755446358086) (lf 2056403)) (node (node (lf 87971199090824) (lf 15301640227) (lf 87971199090824) (lf 87971199090824)) (lf 1432213954964701230) (lf 15101305045) (lf 141304358887647)) (node (node (lf 15100813457) (lf 16107724912) (lf 15100813457) (lf 15100813457)) (lf 14430101703) (lf 55531981545509) (lf 3375385))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 12396644407632502292496) (lf 132507192058031)) (node (node (lf 7674638256168252850316) (lf 3539325) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1098977826827436180) (lf 16711885015) (lf 9298276040562678857908)) (node (node (lf 10805797013) (lf 15436415078) (lf 10805797013) (lf 10805797013)) (lf 17114325167) (lf 69825364418639) (lf 141304358904033)) (node (node (lf 125905692598437) (lf 139652204838996) (lf 125905692598437) (lf 125905692598437)) (lf 14564335753) (lf 57731273482311) (lf 3326247))) (node (node (node (lf 891803995215036551) (lf 3539297) (lf 891803995215036551) (lf 891803995215036551)) (lf 35737416622097) (lf 8855446076609906966672) (lf 62129722499121)) (node (node (lf 46730922074117) (lf 125353990062096) (lf 46730922074117) (lf 46730922074117)) (lf 16845889723) (lf 8255152219) (lf 16980598971)) (node (node (lf 990895282853150860) (lf 15772057652) (lf 990895282853150860) (lf 990895282853150860)) (lf 1153027620231053472) (lf 140202699579599) (lf 9482770506746634698944)) (node (node (lf 15503532199) (lf 138553498501216) (lf 15503532199) (lf 15503532199)) (lf 1794255) (lf 197919610052708) (lf 3473717))) (node (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766673) (lf 51132995510293) (lf 1085498367919390896)) (node (node (lf 14295408773) (lf 125354526933016) (lf 14295408773) (lf 14295408773)) (lf 139100906021045) (lf 68725987057741) (lf 9445872513900345131228)) (node (node (lf 53330676293649) (lf 138551351017536) (lf 53330676293649) (lf 53330676293649)) (lf 14295867589) (lf 141302345490593) (lf 3547567)) (node (node (lf 483375) (lf 16108052592) (lf 483375) (lf 483375)) (lf 15906480325) (lf 68726792429645) (lf 3522881)))) (node (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 13893165199) (lf 62129856897103)) (node (node (lf 927837190414786694) (lf 3449251) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661834789) (lf 999917878962176198) (lf 1728691)) (node (node (lf 118757994471560) (lf 16107044899) (lf 118757994471560) (lf 118757994471560)) (lf 12953575599) (lf 139103053717709) (lf 1153061709118554334)) (node (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (lf 14430036103) (lf 59930162274341) (lf 3490073))) (node (node (node (lf 1105927) (lf 3195229) (lf 1105927) (lf 1105927)) (lf 91277957943850287122137102) (lf 14027448465) (lf 140203773452463)) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (lf 12752142502) (lf 136904298930389) (lf 140754200461528)) (node (node (lf 12684845205) (lf 2031784) (lf 12684845205) (lf 12684845205)) (lf 35738356162593) (lf 123710025195735) (lf 141304224751841)) (node (node (lf 125906229502117) (lf 14362173526) (lf 125906229502117) (lf 125906229502117)) (lf 118760544960648) (lf 13208364209916567371814) (lf 3260715))) (node (node (node (lf 1188959098322862084) (lf 3424613) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 62126769446957) (lf 5704933395) (lf 13577312605488510795824)) (node (node (lf 10268876947) (lf 131951059927056) (lf 10268876947) (lf 10268876947)) (lf 68723839311931) (lf 14967087323) (lf 9372081034554964132026)) (node (node (lf 14966841499) (lf 139650057355316) (lf 14966841499) (lf 14966841499)) (lf 581699) (lf 9371954918371161194702) (lf 3187075)) (node (node (lf 15503515783) (lf 15772450916) (lf 15503515783) (lf 15503515783)) (lf 1053962173398220994) (lf 876643) (lf 3178813))) (node (node (node (lf 1207006484530044932) (lf 3211631) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 132504104607913) (lf 12544200348022960848916) (lf 1007715)) (node (node (lf 47830433718291) (lf 131951596797976) (lf 47830433718291) (lf 47830433718291)) (lf 12953559213) (lf 12839492374438441861204) (lf 9335178535360133824700)) (node (node (lf 1581217) (lf 14362001475) (lf 1581217) (lf 1581217)) (lf 14295801989) (lf 9445746397716005191840) (lf 3293449)) (node (node (lf 1433773) (lf 16913358972) (lf 1433773) (lf 1433773)) (lf 8707854109071898083468) (lf 110016824868412175078228012) (lf 3260741))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 1925307) (lf 139654083887216) (lf 1925307) (lf 1925307)) (lf 6375989319) (lf 139104396091565)) (node (node (lf 11610988677) (lf 3408241) (lf 11610988677) (lf 11610988677)) (lf 1466419) (lf 8117540287063797563540) (lf 679987)) (node (node (lf 18143619768341) (lf 12080021539) (lf 18143619768341) (lf 18143619768341)) (lf 16980091061) (lf 139103322218715) (lf 1720444884832075870)) (node (node (lf 12953329809) (lf 15302418532) (lf 12953329809) (lf 12953329809)) (lf 8412670172895966150788) (lf 6913040483) (lf 3391763))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (lf 12684992653) (lf 1712209) (lf 69826438291535)) (node (node (lf 97316511015053) (lf 3342715) (lf 97316511015053) (lf 97316511015053)) (lf 1387141674136125460) (lf 123709622509781) (lf 16712114357)) (node (node (lf 1269907) (lf 12886278208) (lf 1269907) (lf 1269907)) (lf 17114341567) (lf 1826911) (lf 141304359002361)) (node (node (lf 55528894341157) (lf 125358553464916) (lf 55528894341157) (lf 55528894341157)) (lf 14564253893) (lf 1099008066820260036) (lf 3178789))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 16174948557) (lf 9372022478413690945710)) (node (node (lf 14161191059) (lf 11275468816) (lf 14161191059) (lf 14161191059)) (lf 4228358203) (lf 15101272217) (lf 8389615707)) (node (node (lf 14832279693) (lf 13087703092) (lf 14832279693) (lf 14832279693)) (lf 1441187618913386528) (lf 15101321431) (lf 141303956250849)) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (lf 745551) (lf 130857387704518) (lf 3211569))) (node (node (node (lf 10268778631) (lf 3408231) (lf 10268778631) (lf 10268778631)) (lf 132503030849705) (lf 14295916691) (lf 141303419363505)) (node (node (lf 117110136283283) (lf 98966247473176) (lf 117110136283283) (lf 117110136283283)) (lf 68723570810925) (lf 9224371956933029675162) (lf 1711436586065690684)) (node (node (lf 999903581619568782) (lf 123158187999296) (lf 999903581619568782) (lf 999903581619568782)) (lf 1728707) (lf 1585320401457348688) (lf 3293443)) (node (node (lf 96768366002340) (lf 15435915366) (lf 96768366002340) (lf 96768366002340)) (lf 6241755205) (lf 2056427) (lf 3277119)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 6375989263) (lf 130307497500845)) (node (node (lf 9731956871) (lf 3506545) (lf 9731956871) (lf 9731956871)) (lf 1482931) (lf 9003002018649834291348) (lf 2007251)) (node (node (lf 1261021641035644936) (lf 14227767331) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 69823350956091) (lf 16980353243) (lf 14093884496544365527102)) (node (node (lf 12953329817) (lf 1597547) (lf 12953329817) (lf 12953329817)) (lf 56630687883271) (lf 1876069) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 53331750395921) (lf 110621361578709332567638062)) (node (node (lf 6493974569610265067656) (lf 3441021) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846776247694688404) (lf 15101272279) (lf 16443547861)) (node (node (lf 14698111123) (lf 14362673238) (lf 14698111123) (lf 14698111123)) (lf 1564847) (lf 69825498701911) (lf 141304358969585)) (node (node (lf 10773348923200854310916) (lf 131955623329876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14564253833) (lf 9003074083391570215076) (lf 3211559))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 16175079633) (lf 62129856913489)) (node (node (lf 46730922074131) (lf 116557896908816) (lf 46730922074131) (lf 46730922074131)) (lf 12819341499) (lf 1794139) (lf 114248139091603012690067514)) (node (node (lf 990895282853200020) (lf 125356405981236) (lf 990895282853200020) (lf 990895282853200020)) (lf 869299194305052832) (lf 140202699612375) (lf 9482770506747171700960)) (node (node (lf 96218610196615) (lf 15772418144) (lf 96218610196615) (lf 96218610196615)) (lf 1794253) (lf 1071983720075411622) (lf 3375413))) (node (node (node (lf 92919001325701) (lf 3539303) (lf 92919001325701) (lf 92919001325701)) (lf 106114751766697) (lf 8043744303020015894674) (lf 141303419117745)) (node (node (lf 99516071190661) (lf 116558433779736) (lf 99516071190661) (lf 99516071190661)) (lf 12953559227) (lf 68725718605909) (lf 141304224653533)) (node (node (lf 35736342700049) (lf 15772155968) (lf 35736342700049) (lf 35736342700049)) (lf 55531042021381) (lf 1585320401323032608) (lf 3416479)) (node (node (lf 96768365985928) (lf 138553901154406) (lf 96768365985928) (lf 96768365985928)) (lf 14832771277) (lf 62129722662957) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 14027448463) (lf 9298226494919463764140)) (node (node (lf 11745222791) (lf 3424627) (lf 11745222791) (lf 11745222791)) (lf 1466515) (lf 1540282755446358038) (lf 2056371)) (node (node (lf 972865490711117960) (lf 15435874339) (lf 972865490711117960) (lf 972865490711117960)) (lf 12953575611) (lf 139103322218701) (lf 141304358887615)) (node (node (lf 15101075617) (lf 2031683) (lf 15101075617) (lf 15101075617)) (lf 15503843527) (lf 59930430971973) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3539287) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 12396716465226540220432) (lf 140203907735759)) (node (node (lf 7674638256168252850312) (lf 3359103) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9002857884217955877012) (lf 14564384921) (lf 141303956283609)) (node (node (lf 12684894363) (lf 1376363) (lf 12684894363) (lf 12684894363)) (lf 1581121) (lf 12913153249393756520526) (lf 141304358904001)) (node (node (lf 99517145063557) (lf 123159664394326) (lf 99517145063557) (lf 99517145063557)) (lf 118761216065732) (lf 61029942616135) (lf 3162411))) (node (node (node (lf 1122313) (lf 3228003) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 1728595) (lf 62129454063665)) (node (node (lf 46732801155093) (lf 126453501706256) (lf 46732801155093) (lf 46732801155093)) (lf 9224227824150620029082) (lf 6241869851) (lf 17114816731)) (node (node (lf 14966595727) (lf 131953475846196) (lf 14966595727) (lf 14966595727)) (lf 1153027620096835744) (lf 14967038159) (lf 9482770504547611443392)) (node (node (lf 127004935774343) (lf 139653010145376) (lf 127004935774343) (lf 127004935774343)) (lf 1925327) (lf 1925227) (lf 3506485))) (node (node (node (lf 10268844169) (lf 3309933) (lf 10268844169) (lf 10268844169)) (lf 132504104607917) (lf 1531274456545771588) (lf 9445818464107209818288)) (node (node (lf 14295670933) (lf 126454038577176) (lf 14295670933) (lf 14295670933)) (lf 16980091067) (lf 68725718556749) (lf 9445872513900345131196)) (node (node (lf 1297089473536073744) (lf 139650862661696) (lf 1297089473536073744) (lf 1297089473536073744)) (lf 15369609413) (lf 141302345474265) (lf 3383707)) (node (node (lf 876591) (lf 2031723) (lf 876591) (lf 876591)) (lf 13758931085) (lf 68726792429613) (lf 3547567)))) (node (node (node (node (lf 1409359877) (lf 3342673) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 16040845519) (lf 62129856897071)) (node (node (lf 44532435656713) (lf 3162491) (lf 44532435656713) (lf 44532435656713)) (lf 33538661834773) (lf 122060287959250) (lf 1126034062429536434)) (node (node (lf 972865490711117960) (lf 2031651) (lf 972865490711117960) (lf 972865490711117960)) (lf 1581247) (lf 14832804045) (lf 1153061709118554302)) (node (node (lf 417827) (lf 17046683715) (lf 417827) (lf 417827)) (lf 15503777927) (lf 13134568226422340206660) (lf 3522841))) (node (node (node (lf 1543577607) (lf 3277149) (lf 1543577607) (lf 1543577607)) (lf 11879702695) (lf 132506252353743) (lf 140203773255855)) (node (node (lf 5570224147) (lf 3473791) (lf 5570224147) (lf 5570224147)) (lf 1556658) (lf 16711885013) (lf 16712106200)) (node (node (lf 12684845197) (lf 16912810108) (lf 12684845197) (lf 12684845197)) (lf 35738221944865) (lf 140202833862875) (lf 141304224751809)) (node (node (lf 125906229436549) (lf 15772336214) (lf 125906229436549) (lf 125906229436549)) (lf 118761216065672) (lf 13208337187768711561254) (lf 3309867))) (node (node (node (lf 84122371432583) (lf 3457381) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446929) (lf 6107619411) (lf 13577312605488242360368)) (node (node (lf 99516071190675) (lf 16644177936) (lf 99516071190675) (lf 99516071190675)) (lf 68723570860085) (lf 16846135515) (lf 2072701)) (node (node (lf 14966841487) (lf 12885450816) (lf 14966841487) (lf 14966841487)) (lf 680003) (lf 1843297) (lf 3195139)) (node (node (lf 1035923583082487942) (lf 131956697071716) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1679437) (lf 1007723) (lf 3277117))) (node (node (node (lf 9731940485) (lf 3285391) (lf 9731940485) (lf 9731940485)) (lf 132503030800529) (lf 1531274456545656852) (lf 1007699)) (node (node (lf 47830433718279) (lf 16644243480) (lf 47830433718279) (lf 47830433718279)) (lf 139101174472877) (lf 12839492374438441861196) (lf 9445872510601273245884)) (node (node (lf 1843361) (lf 14362894422) (lf 1843361) (lf 1843361)) (lf 15369543813) (lf 9445746397716005126304) (lf 3326217)) (node (node (lf 1532077) (lf 17046683755) (lf 1532077) (lf 1532077)) (lf 1695823) (lf 139104396091621) (lf 3293509))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 128655344124076) (lf 16913465468) (lf 128655344124076) (lf 128655344124076)) (lf 7449731143) (lf 132507057627309)) (node (node (lf 13758472325) (lf 3441009) (lf 13758472325) (lf 13758472325)) (lf 3959857203) (lf 9003002018649834406036) (lf 1666398938913718322)) (node (node (lf 10330320810210796666888) (lf 12885426211) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16980091053) (lf 15101305051) (lf 1720444884832075838)) (node (node (lf 15100813457) (lf 15435874371) (lf 15100813457) (lf 15100813457)) (lf 1630279) (lf 106993846205060452603936802) (lf 3522835))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 62128917192783) (lf 69826438291503)) (node (node (lf 114909770817679) (lf 3375485) (lf 114909770817679) (lf 114909770817679)) (lf 1387137825643986964) (lf 14564384981) (lf 16980549861)) (node (node (lf 1532059) (lf 1376323) (lf 1532059) (lf 1532059)) (lf 1564859) (lf 53332690034775) (lf 141304359002353)) (node (node (lf 55528357404677) (lf 126458065109076) (lf 55528357404677) (lf 55528357404677)) (lf 13356277897) (lf 1099008066820260004) (lf 3195173))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 14027432081) (lf 1974385)) (node (node (lf 945853788618653843) (lf 98965710602256) (lf 945853788618653843) (lf 945853788618653843)) (lf 8254890043) (lf 136904298930329) (lf 8389615675)) (node (node (lf 14832607373) (lf 116560312827956) (lf 14832607373) (lf 14832607373)) (lf 141300197744817) (lf 140202833862863) (lf 141303956250817)) (node (node (lf 1324083581831888902) (lf 125359358771296) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 12175328519692063703106) (lf 130857387704486) (lf 3227955))) (node (node (node (lf 11342520455) (lf 3424615) (lf 11342520455) (lf 11342520455)) (lf 106114751783057) (lf 14698602707) (lf 141303419347153)) (node (node (lf 10268876933) (lf 105563317338136) (lf 10268876933) (lf 10268876933)) (lf 11658630518499585720364) (lf 1810525) (lf 1711436586065559612)) (node (node (lf 122058542678158) (lf 125357211287616) (lf 122058542678158) (lf 122058542678158)) (lf 1859779) (lf 1585320401457348640) (lf 3318163)) (node (node (lf 792726454291169416) (lf 15772467302) (lf 792726454291169416) (lf 792726454291169416)) (lf 7315497029) (lf 1941613) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 14027448519) (lf 139104127393965)) (node (node (lf 113809185431687) (lf 3539313) (lf 113809185431687) (lf 113809185431687)) (lf 12550840499) (lf 1761367) (lf 2007219)) (node (node (lf 1261025489527685128) (lf 14362001443) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 69823350956079) (lf 123709890928845) (lf 141304358985967)) (node (node (lf 15100813465) (lf 1925315) (lf 15100813465) (lf 15100813465)) (lf 12027664488512300269574) (lf 59930162520133) (lf 3293463))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 62127843418129) (lf 140203907735783)) (node (node (lf 7674566190327676371080) (lf 3473789) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1098981675319574692) (lf 136904298930391) (lf 16443547829)) (node (node (lf 14698373275) (lf 15033761888) (lf 14698373275) (lf 14698373275)) (lf 17114325167) (lf 69825498701903) (lf 141304358969569)) (node (node (lf 99517413531813) (lf 16644735060) (lf 99517413531813) (lf 99517413531813)) (lf 14564335813) (lf 1099008066820014244) (lf 3227943))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (lf 8781505959783715618958) (lf 15101206673) (lf 62129856913457)) (node (node (lf 46732801122323) (lf 117657408552976) (lf 46732801122323) (lf 46732801122323)) (lf 12685107379) (lf 6376104027) (lf 17114833147)) (node (node (lf 990895282853200012) (lf 126455917625396) (lf 990895282853200012) (lf 990895282853200012)) (lf 1153027620231151776) (lf 14967070935) (lf 9482770506747171700928)) (node (node (lf 127005338443943) (lf 131956428636256) (lf 127005338443943) (lf 127005338443943)) (lf 1925325) (lf 62129454243941) (lf 3391797))) (node (node (node (lf 10268778629) (lf 3211625) (lf 10268778629) (lf 10268778629)) (lf 97318390276241) (lf 1744981) (lf 1153054011731837136)) (node (node (lf 117108257235077) (lf 117657945423896) (lf 117108257235077) (lf 117108257235077)) (lf 139101174472891) (lf 53332555767885) (lf 141304224653501)) (node (node (lf 53328528744465) (lf 131954281152576) (lf 53328528744465) (lf 53328528744465)) (lf 11953868503918561476612) (lf 141302345490649) (lf 3449251)) (node (node (lf 385069) (lf 139653412798566) (lf 385069) (lf 385069)) (lf 15906513101) (lf 68727060930637) (lf 3473729)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (lf 7315234829) (lf 14966972615) (lf 1957999)) (node (node (lf 13892706439) (lf 3506547) (lf 13892706439) (lf 13892706439)) (lf 12550824083) (lf 1540278906820018198) (lf 1859795)) (node (node (lf 118757994471572) (lf 876579) (lf 118757994471572) (lf 118757994471572)) (lf 12953575611) (lf 15101305037) (lf 141304358756543)) (node (node (lf 123708011454617) (lf 2031811) (lf 123708011454617) (lf 123708011454617)) (lf 13893165191) (lf 59930430971941) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 15101206735) (lf 140203907735727)) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1098981675319459988) (lf 136903762043033) (lf 140754200461528)) (node (node (lf 14832378011) (lf 1925288) (lf 14832378011) (lf 14832378011)) (lf 35738356260913) (lf 12913288357932669026382) (lf 141304358772929)) (node (node (lf 125906229469349) (lf 125358687682646) (lf 125906229469349) (lf 125906229469349)) (lf 972891882010476680) (lf 61029808365639) (lf 3195179))) (node (node (node (lf 13745036271623) (lf 3375461) (lf 13745036271623) (lf 13745036271623)) (lf 62125695688721) (lf 5839167571) (lf 13577312605488510992464)) (node (node (lf 46732801122309) (lf 9664552976) (lf 46732801122309) (lf 46732801122309)) (lf 1548349) (lf 6376087635) (lf 17114816699)) (node (node (lf 14966841505) (lf 16644472884) (lf 14966841505) (lf 14966841505)) (lf 1597507) (lf 17114587351) (lf 9482761497348356702400)) (node (node (lf 11745419399) (lf 126459138850916) (lf 11745419399) (lf 11745419399)) (lf 1794243) (lf 893035) (lf 3522869))) (node (node (node (lf 11342585993) (lf 3342701) (lf 11342585993) (lf 11342585993)) (lf 132503030833297) (lf 1531274456545771540) (lf 1153054011731607728)) (node (node (lf 117110136283269) (lf 10201423896) (lf 117110136283269) (lf 117110136283269)) (lf 12953559221) (lf 105181121531399715726983244) (lf 9445872513900345000124)) (node (node (lf 1319065) (lf 14227767363) (lf 1319065) (lf 1319065)) (lf 13758931077) (lf 9445746397716005191888) (lf 3178761)) (node (node (lf 876603) (lf 2031851) (lf 876603) (lf 876603)) (lf 15906611405) (lf 110016382146554406048989228) (lf 3178821)))) (node (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 14966972559) (lf 69826572574799)) (node (node (lf 44533509398537) (lf 3187075) (lf 44533509398537) (lf 44533509398537)) (lf 29140480991253) (lf 118761685926086) (lf 16980582645)) (node (node (lf 155035032051730) (lf 16912449571) (lf 155035032051730) (lf 155035032051730)) (lf 17114341567) (lf 16980353237) (lf 1153061709118423230)) (node (node (lf 811043) (lf 17047249022) (lf 811043) (lf 811043)) (lf 118211393151111) (lf 13134568226422340206628) (lf 3195163))) (node (node (node (lf 2617319431) (lf 3293533) (lf 2617319431) (lf 2617319431)) (lf 12819243183) (lf 123709085573265) (lf 9372026984762366017710)) (node (node (lf 82814444134824463330082835) (lf 3506559) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1458342) (lf 14564368537) (lf 17181909208)) (node (node (lf 14832328845) (lf 17047027838) (lf 14832328845) (lf 14832328845)) (lf 1441187619047702576) (lf 15101321435) (lf 141304224686305)) (node (node (lf 810742502202318980) (lf 131955757547606) (lf 810742502202318980) (lf 810742502202318980)) (lf 118761216049288) (lf 13208364209916567142438) (lf 3326251))) (node (node (node (lf 92918464454791) (lf 3506533) (lf 92918464454791) (lf 92918464454791)) (lf 11216124826914795126800) (lf 5839151123) (lf 13577312604388730732592)) (node (node (lf 117108257235091) (lf 139647641436176) (lf 117108257235091) (lf 117108257235091)) (lf 35738221977645) (lf 14832853147) (lf 68727732019293)) (node (node (lf 104464343318670) (lf 13087801408) (lf 104464343318670) (lf 104464343318670)) (lf 811075) (lf 53332690051153) (lf 3227907)) (node (node (lf 97318121824421) (lf 16644866148) (lf 97318121824421) (lf 97318121824421)) (lf 5436448837) (lf 1941739) (lf 3326269))) (node (node (node (lf 112709673787525) (lf 3309935) (lf 112709673787525) (lf 112709673787525)) (lf 132504104607889) (lf 119311307530389) (lf 1007667)) (node (node (lf 1252013892092182534) (lf 138548666662936) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 16980123837) (lf 12839492372788973043788) (lf 2089087)) (node (node (lf 10805780625) (lf 15033172035) (lf 10805780625) (lf 10805780625)) (lf 125908377247941) (lf 9445746397715736690848) (lf 3178765)) (node (node (lf 1925293) (lf 17047576702) (lf 1925293) (lf 1925293)) (lf 5436465223) (lf 132507057823949) (lf 3342661))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 17047683198) (lf 1417261) (lf 1417261)) (lf 5302181903) (lf 139104127590605)) (node (node (lf 13758734477) (lf 3457393) (lf 13758734477) (lf 13758734477)) (lf 3557187603) (lf 9002984002601856041108) (lf 2056437)) (node (node (lf 10330320810210796666888) (lf 548899) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9298023808194401697964) (lf 139103053766869) (lf 1720444884831944766)) (node (node (lf 15101075617) (lf 15436636262) (lf 15101075617) (lf 15101075617)) (lf 56630687948871) (lf 15504023779) (lf 3178773))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 53331750412305) (lf 69826438094895)) (node (node (lf 97316510998665) (lf 3391869) (lf 97316510998665) (lf 97316510998665)) (lf 11363464594523139899412) (lf 136903762043093) (lf 16980549845)) (node (node (lf 1794203) (lf 1597608) (lf 1794203) (lf 1794203)) (lf 17114325179) (lf 69825498701915) (lf 141304359002337)) (node (node (lf 55528894275589) (lf 14227955796) (lf 55528894275589) (lf 55528894275589)) (lf 14564335815) (lf 1062975421309026468) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 132506252353741) (lf 62129856946257)) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (lf 4228341787) (lf 16711884953) (lf 8523833435)) (node (node (lf 846764701211852940) (lf 117659824472116) (lf 846764701211852940) (lf 846764701211852940)) (lf 141300197728433) (lf 15101321423) (lf 141303956119745)) (node (node (lf 1324114368157466630) (lf 126458870415456) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 1695949) (lf 127008761233574) (lf 3277107))) (node (node (node (lf 92918464454789) (lf 3457383) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607919) (lf 14430134419) (lf 141303419347121)) (node (node (lf 12147957909) (lf 10201096216) (lf 12147957909) (lf 12147957909)) (lf 11658900736126696767532) (lf 53332555817045) (lf 14020088513050138345532)) (node (node (lf 122058542629006) (lf 126456722931776) (lf 122058542629006) (lf 122058542629006)) (lf 1613893) (lf 12986944728738600452128) (lf 3326211)) (node (node (lf 92919873962120) (lf 131956831289446) (lf 92919873962120) (lf 92919873962120)) (lf 7315628109) (lf 68727060930661) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 14966989007) (lf 8855504637150434525356)) (node (node (lf 11745239183) (lf 3359091) (lf 11745239183) (lf 11745239183)) (lf 12148170899) (lf 52232641372183) (lf 2056419)) (node (node (lf 1261025489527668744) (lf 15033172003) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1432179870104240174) (lf 139103322218709) (lf 141304358985919)) (node (node (lf 12953329809) (lf 16107044931) (lf 12953329809) (lf 12953329809)) (lf 12027736546106338197510) (lf 59930162520101) (lf 3326231))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 62128917192721) (lf 132507192058063)) (node (node (lf 7674638247921714299016) (lf 3506557) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1098981675319574676) (lf 123709622509721) (lf 16443416757)) (node (node (lf 12550627475) (lf 15302197348) (lf 12550627475) (lf 12550627475)) (lf 2089151) (lf 69825364451415) (lf 141304358969537)) (node (node (lf 95119098552453) (lf 138552693194836) (lf 95119098552453) (lf 95119098552453)) (lf 14564237449) (lf 1892455) (lf 3309863))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 16174948497) (lf 62129856716849)) (node (node (lf 29138736029701) (lf 123154966773776) (lf 29138736029701) (lf 29138736029701)) (lf 12685107355) (lf 6241869907) (lf 16980599003)) (node (node (lf 990895282450497676) (lf 12080472116) (lf 990895282450497676) (lf 990895282450497676)) (lf 9445602264933595480224) (lf 17114587355) (lf 9482770506747171569856)) (node (node (lf 11342766215) (lf 16644833376) (lf 11342766215) (lf 11342766215)) (lf 1695939) (lf 197919610052710) (lf 3424565))) (node (node (node (lf 11342520453) (lf 3342697) (lf 11342520453) (lf 11342520453)) (lf 132503030833321) (lf 51132995625029) (lf 1153054011731837104)) (node (node (lf 12147925125) (lf 123155503644696) (lf 12147925125) (lf 12147925125)) (lf 12685107381) (lf 68725987057749) (lf 139104127525053)) (node (node (lf 53330676293657) (lf 16644571200) (lf 53330676293657) (lf 53330676293657)) (lf 11953940561512599404548) (lf 141302345490641) (lf 3514795)) (node (node (lf 483373) (lf 16107044971) (lf 483373) (lf 483373)) (lf 14832738501) (lf 68727060930605) (lf 3506497)))) (node (node (node (node (lf 106662426886276) (lf 3211601) (lf 106662426886276) (lf 106662426886276)) (lf 11879686309) (lf 16040714439) (lf 69826572574823)) (node (node (lf 13892968591) (lf 3252619) (lf 13892968591) (lf 13892968591)) (lf 1482805) (lf 1540282755446259734) (lf 1859763)) (node (node (lf 118757524668552) (lf 1925155) (lf 118757524668552) (lf 118757524668552)) (lf 140200686117051) (lf 16980386013) (lf 140203773386943)) (node (node (lf 303139) (lf 16912449603) (lf 303139) (lf 303139)) (lf 15503909063) (lf 57731139018789) (lf 3473689))) (node (node (node (lf 7231862348606289805445) (lf 3178845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449600047) (lf 16174948559) (lf 140203773452495)) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (lf 12819259559) (lf 15101272277) (lf 17181909236)) (node (node (lf 10403094669) (lf 16107503728) (lf 10403094669) (lf 10403094669)) (lf 35738356260897) (lf 12913288357382577635406) (lf 141304224751857)) (node (node (lf 125905424130181) (lf 126458199326806) (lf 125905424130181) (lf 125905424130181)) (lf 114362498449544) (lf 13208364209916567371846) (lf 3244331))) (node (node (node (lf 13745036271621) (lf 3391845) (lf 13745036271621) (lf 13745036271621)) (lf 35737416605713) (lf 6107603027) (lf 13577312605488510992432)) (node (node (lf 10182836929063844724740) (lf 15771762704) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 35738222026805) (lf 104576584825608357357961242) (lf 16846119099)) (node (node (lf 14966546575) (lf 138550545711156) (lf 14966546575) (lf 14966546575)) (lf 565315) (lf 17114587343) (lf 3162371)) (node (node (lf 15503581351) (lf 15301697636) (lf 15503581351) (lf 15503581351)) (lf 1925339) (lf 909419) (lf 3522875))) (node (node (node (lf 11342651529) (lf 3162479) (lf 11342651529) (lf 11342651529)) (lf 106114751733905) (lf 1531270608053633044) (lf 1153054011597390000)) (node (node (lf 7822230218758660702340) (lf 15771828248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 139101174472885) (lf 12839366271999406669900) (lf 9445872513899808129212)) (node (node (lf 1319057) (lf 14228676692) (lf 1319057) (lf 1319057)) (lf 15369674949) (lf 8302034753247350751392) (lf 3211529)) (node (node (lf 10994736881380318609442) (lf 16912449643) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 15906480269) (lf 110016824881924623630434348) (lf 3227973)))) (node (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (lf 11611185293) (lf 16040714383) (lf 69826572574767)) (node (node (lf 82209907356971112272592904) (lf 3219847) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 33538661720085) (lf 122060287959238) (lf 16712114405)) (node (node (lf 155037179535378) (lf 17046683683) (lf 155037179535378) (lf 155037179535378)) (lf 12953575599) (lf 16980353229) (lf 1153061708313116862)) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (lf 127008023044231) (lf 13134550210374361710628) (lf 3326235))) (node (node (node (lf 4764803079) (lf 3342685) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 132505178595473) (lf 8855513644349823500462)) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (lf 1556646) (lf 136903762026649) (lf 2056315)) (node (node (lf 14832607387) (lf 105565196386356) (lf 14832607387) (lf 14832607387)) (lf 1441187619047702560) (lf 123710025162959) (lf 141304224686273)) (node (node (lf 1026915284316102788) (lf 16644751446) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 647245) (lf 13208364209366475784230) (lf 3522863))) (node (node (node (lf 9731907719) (lf 3539301) (lf 9731907719) (lf 9731907719)) (lf 106114751783081) (lf 14430150867) (lf 141303419363565)) (node (node (lf 12147925139) (lf 10200834072) (lf 12147925139) (lf 12147925139)) (lf 68723839311925) (lf 14967070931) (lf 68726792364093)) (node (node (lf 122056529363086) (lf 116561118134336) (lf 122056529363086) (lf 122056529363086)) (lf 1614019) (lf 53332689952801) (lf 3252619)) (node (node (lf 97318121824393) (lf 138553766936676) (lf 97318121824393) (lf 97318121824393)) (lf 6241787981) (lf 1958123) (lf 3211583))) (node (node (node (lf 11611021453) (lf 3342703) (lf 11611021453) (lf 11611021453)) (lf 8855234388183685070992) (lf 121510599237781) (lf 811091)) (node (node (lf 1252047976952643590) (lf 139648178307096) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 12685058221) (lf 12839492374438441812044) (lf 69827243663455)) (node (node (lf 12953329817) (lf 15033983072) (lf 12953329817) (lf 12953329817)) (lf 117111747289221) (lf 9445746396616225063072) (lf 3457297)) (node (node (lf 1532079) (lf 16644964464) (lf 1532079) (lf 1532079)) (lf 6376005711) (lf 132507057823917) (lf 3162439))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1242365c5db0d95 0x1be2505c3870a52 0x283e16a8a0d8a3a 0x28463ca88991091) (w 0xaae155868d0569 0xaaa15ac28b0575 0x1c1a509c0ef0366 0x11542494a158d82)) (q (w 0x1b8433d8472942f 0xc5c19082049433 0xc8633d8706862f 0x220c42bc8a910ad) (w 0x1dcc41484969437 0x22250ec10d0f22 0x1a1c37b43f387e6 0x34c15146f78df6))) (q (q (w 0x287e2a884988df7 0x229a510c8b51051 0x28964238a239152 0x28a62b28a278dc2) (w 0xb02515c5f109e2 0xcb438d8a2d848a 0x1bdc1798305040a 0x169c34485ac945f)) (q (w 0x1d643d181aa8b4f 0x2622d6c00b0eae 0x1a5c2e24a318496 0x28d630b87049467) (w 0x124c51bca210f21 0x151c29e83d89473 0x28f634184929477 0x120e245868b0905)))) (q (q (q (w 0x1a9c37886910909 0x28fe36686f08917 0x115423a4a418d4e 0x291645a88b29487) (w 0xe4424f4a47914a 0x288c4414a498a7e 0x293632a86e11497 0x28fe34e8723147d)) (q (w 0x293e39d873912c5 0x293c4e8874712e1 0x294e0c0811894a3 0x295618a831f0409) (w 0x16da52bc17f0231 0x12ec4a24a598b06 0x12ec4af4a5b92aa 0x12f44d64a5d92de))) (q (q (w 0x12ec4754a5f898e 0x273a530ca5f11f6 0x23ba531c4c70986 0x298e53188fb0982) (w 0x299636687290de9 0x20a4533c8b51039 0x273c0c3896e94d3 0x29b6534849094d7)) (q (w 0x223e3b9888f0d09 0x25c2537c8a90fd1 0x25ca538c72f0e46 0x29c65388a090e76) (w 0x1bd2539c89f1015 0x22d44224a758d9a 0x15a453cc8b314ef 0x29f634e86b494f7))))) (q (q (q (q (w 0x1af253fc6a10d69 0x1cb435e4a818e46 0x2a1644c87ce9507 0x15a2543c8450ad1) (w 0x1fbc544c76f109a 0x281c394896e9517 0x20ba546ca71140a 0xafa547c8671112)) (q (w 0xcbc15d4a91865e 0x2a56454881e9527 0x29dc4144a97908e 0x1dac423856a94ef) (w 0x20a42484a99903e 0x29dc2484a9b8ee6 0x2a7e0e885c6953b 0x213c4264aa1872e))) (q (q (w 0x1f32551c7ef109b 0x2a4c4b94aa594de 0x2aa61cb849c954f 0x2082555c6c10e05) (w 0x1f4c1524aad9132 0x126a557c8250ede 0x19ec3814ab18a86 0x2ad644e87d89567)) (q (w 0x258a55bc3710901 0x130c4e94ab98986 0x2af636686f29577 0x127a55fca8b0685) (w 0x2b0e2aa8ac18732 0x6b40da89d90409 0x2b1e45a87e6958b 0xd023cec89f0f39)))) (q (q (q (w 0x2b2645987730fce 0x5d408c4acb8e0a 0x2b3e45a88a4959b 0x57207ec78901f9) (w 0x5d4088478982ea 0x2b4e135820495a3 0x120a56ac4c712a9 0x5d40af4ad786e2)) (q (w 0x13942f286f895b3 0x2b7645a888095b7 0x1a744ab4adf90c2 0x2b8e35d8ae18d46) (w 0x1e32572c5fb0ded 0x1a9c4d647658eca 0x22a4441478d8d3a 0x1eec421881095cf))) (q (q (w 0xaf2574c1f7078a 0x1a8c4904aeb839e 0x2bbe14782ae95db 0xaaa578c399002d) (w 0xc2415d4af3835a 0x2bde191835095eb 0x1da43de4af982fe 0x73c15f47bd83ee)) (q (w 0xaea57ec31b15f7 0x155424d4aff8526 0x2c0e30b87089603 0x1212582c68d0579) (w 0x126a583c51d0d4e 0xfa41dd4b0982aa 0x1da43c74b0b8772 0x2c3610b82048f1f)))))) (q (q (q (q (q (w 0x5a587c8a90f99 0x180437b4995932a 0x213c3e94b118a3e 0x131c4df4b13904a) (w 0x22244114b158966 0x167c23b8b1790b6 0x2c6e1cc849c9633 0x38414981230189)) (q (w 0x2c7e1498016963b 0xafa590c303055d 0xc9c1024b238392 0x2b1e56388b2964b) (w 0x2932593cac90e11 0x1b042f386170b9a 0x2a6654c847a9653 0x2092595c6990911))) (q (q (w 0x1c8c35b4b2d909e 0x2cc618d82ba965f 0x1272578c36115e1 0x179437b4b338d32) (w 0x2cde0748928966b 0x218259cc543093d 0x1b1c3834b3b916a 0x2cfe34c82bc967b)) (q (w 0x11da5a0c0d9002d 0x1eec0fb4b438d06 0x2b7656e88b28f77 0x190a5a2c1d303d1) (w 0x2c7c15e4b47882e 0x1bc258fc1d10736 0x28be5178b498d1a 0x4ae234812b09c5)))) (q (q (q (w 0x28d25a5c26f03d5 0xc842494ac99592 0xa2c3548b20969b 0x2d3e13c81e89643) (w 0x22aa542ca851155 0x146c56b4b519132 0x2d56039811296a7 0x2d025abc1d11255)) (q (w 0x1cbc4d84b4181ca 0x29bc4534b5992be 0x46a5adc33f14df 0x7444944b5d81ca) (w 0x1386270855896bf 0x2d860b2815d082a 0x1a6a5b1c3770b51 0x29cc43c4b658dae))) (q (q (w 0xc3443cc629078a 0x2da644c882c96cf 0x1c625b5c4911172 0x225c3ae4b6d8d9a) (w 0x2dc600587b716df 0x168c2d482210c21 0x86c11081ea96e7 0xc041024b758c22)) (q (w 0x2dbc40642f185e2 0x5925b7c3c50016 0x289c2b14b7782ee 0x2de63498720944f) (w 0x2dee3b588a70dc9 0x15ac5beca250dc9 0x2e061c08b7296ff 0x20325c1c1d111c1))))) (q (q (q (q (w 0xa2c1584b85912e 0x2e262958490970f 0x2e2e093850b09c5 0x2e3617983050409) (w 0x1d9a5c7ca790e0d 0xa3c06247678ed2 0x2e46369869a8ed3 0xabc192821d0409)) (q (w 0x2e4e14582b50562 0x158a5cac0df002d 0x2e6645e8b97909a 0x20c25cdca211149) (w 0x37c5774b9d909e 0x2e7e06f8b2095df 0x2c825d0c2910409 0xcdc50a4ba381de))) (q (q (w 0x229445c85650dca 0x20b43b9876d108a 0x1b0422a84911052 0x1b043724ba589de) (w 0x2ea60cf82a4974f 0x1592512ca250ad5 0x2a9419f4a9d953a 0x290a5d5c2a3154b)) (q (w 0x2df42b24bad81a6 0x19d410d866c96fb 0x2ec653b8564975f 0x1adc343832f0e35) (w 0x129c35a45c18b82 0x12ec35a4bb38d42 0x2ba5dbc6a1176b 0x12ec5af40af80fe)))) (q (q (q (w 0x2ebc3094bb98d6a 0x1b541024baf8cda 0x2eee53786e28dab 0x24a25dec2df0686) (w 0x17bc3714bbf8976 0x1e6e3b8879a9783 0x2ee65dc86a116bd 0xd4c1a882f914a9)) (q (w 0x10bc2b44bc382f2 0x2f1e35186b6978b 0x11d25e4caad1155 0x22ac41286e50cf6) (w 0x1f3c3e9876d0ede 0x2f2e0bc834c8f9f 0x2f363af875d0015 0x20863b6882108e9))) (q (q (w 0x1b9415188ab0d06 0x1a7c2d14bcf8f9e 0x2f4e0e8893c97a3 0x29a45c445c18b82) (w 0x2f5e22a847517ab 0x24aa5ecc4230cd9 0x34c2e08bd7072e 0x2ee40e884ef070a)) (q (w 0x4940b045c19706 0x2f6e16a86e49773 0x7442e08aed0d6d 0x2f762328b648b83) (w 0x2f7e06982df179d 0x19c25f0c7bd10fd 0xf943704be38bca 0x2f9e127834097cb))))))) (q (q (q (q (q (q (w 0xaea5f4c1d11241 0xab25f5c1d71742 0x7341024bed8516 0x2fc6092814c97df) (w 0x7da3b8c7710fa9 0x1f3c1514b7196e2 0xb7c0698bf38cfa 0x248c4908bdf97be)) (q (w 0x2fde49e872f17eb 0x11d23dbc7b703ed 0x2fee3708bf99792 0x229423a867b0dc1) (w 0x19e42cd4bfd903a 0x300640683c497ff 0xbbe17f82ef0409 0x29bc3744c0392d6))) (q (q (w 0x221e4448886980b 0x15ac32e8c079096 0x277c39189e09813 0x1c8c3958a009817) (w 0x282439b8a02981b 0x49c2714c0d981a 0x3046369854f181f 0x304e3e688a90f25)) (q (w 0xaba60ac031055d 0x34c1524c17843a 0x306e03f82289833 0x169260ec12505a5) (w 0x19f43834c1f8c12 0x308e54a87929843 0x30963ac87570015 0x582613c1d11275)))) (q (q (q (w 0xc6c1a54c298246 0xabc0188b949857 0x2e5614582ef17da 0x1c6a616ca210f95) (w 0x2f5c5fb4c2f863a 0x30c635184ef01a6 0x2bb25d2c52b1749 0x2bb60e883851862)) (q (w 0x24aa618c7711831 0xad2576c1d115da 0xa2c5494c338612 0x1b562f186d4986b) (w 0x30de0e88c351241 0x27f44ac81d71729 0x2bb40278361186e 0x11d4611810895db))) (q (q (w 0xb9455a8876972b 0x8dc20086470c52 0x1c0c10982c30baa 0x158c37286e1142a) (w 0x1db442288a51172 0x2e24414882d0ee6 0x2bb4360852b174a 0x115427785af070a)) (q (w 0x65c0cd8c188edb 0x2f5c0e88bf690ef 0xe143b6829701a6 0x309c2e08b5709de) (w 0x11ca2e0cb83072e 0x2ad65e8876d86ce 0x248a576c1830695 0x2fde2e0873b03a2))))) (q (q (q (q (w 0x308e3ac877500b1 0x34c1c28bd716ad 0x2f4a613c72317a6 0x27bc1e24c378e46) (w 0x203402c842f084e 0x1d743ac875f0eea 0x7c1ab800b0eae 0x11dc2b480f901f6)) (q (w 0x2114084810f10ee 0x1dcc3c887cb103a 0x30dc2958b891052 0x5bc39b838508aa) (w 0x309c27384ed01a6 0x1d6609383d88eaf 0x1fac3aec8990f29 0xb4a3b9c1090ebf))) (q (q (w 0x1d5c5ab47958522 0x2e7c5d180168eaf 0x1d5c5f4804f06c2 0x2e0c1cb85c117ee) (w 0x14ac5d88b888eaf 0xf146118808901b 0x2e0e366871a96af 0x1ada5cfc4551711)) (q (w 0x19f43814ba38d3a 0x17043ab8ba297d3 0x18a41858be08b83 0x1d5e3818707046e) (w 0x4322e0c5c116bd 0x1f341514a37946e 0x12ec35d4b5f8ed6 0x308e422856497ef)))) (q (q (q (w 0x22ba613c3810b51 0x229c370476f8ede 0x169261bc5e70ed6 0x11a45c84c398d3e) (w 0x30ee19787209723 0x43a61ec68d0575 0x48c0a54c3f819e 0x1fc13680b49883)) (q (w 0x1fc0584c4382ee 0xa8c33e86e4988b 0x1dae3b587cd114e 0x1fa419f47cd908e) (w 0x125c53b8568988f 0x2fde3508bf694ef 0x24f2624c3810905 0x1a6a625c92b0a56))) (q (q (w 0x2c72626c4630526 0x2fdc2e04b1d88c6 0x313e26386ba8b83 0x1aea628c4c70d69) (w 0x315625f8c538d42 0x52a62bc4b50d75 0x131c35e4c59824e 0x31760ba811498b7)) (q (w 0x2fc0af4b419682 0xd843598b4098bf 0x318655282a09683 0x1b82631c7cf054d) (w 0x13c5a04c658bce 0x12d44954b418b82 0x18a40ce8be098cf 0xa6c20082370d0a)))))) (q (q (q (q (q (w 0x1754109864705b6 0x1b942b18703142a 0x211445c88950dc2 0x22d444c884f114a) (w 0x2f5c414882d1062 0x13bc3608455173e 0x2d0462785c09053 0x20c622f849a905b)) (q (w 0x1b8a414c52b1051 0xd0a44ac5ef05c6 0x29cc4204b418ca2 0x14de29b8a73878a) (w 0x262167c2cf060d 0x1dc08d40998486 0x31a60ba8be1898e 0x3192635c6a30d75))) (q (q (w 0x131c6354c6d915e 0x1c0c56e865698df 0x20b462d85c098e3 0x20a45d2893e8b83) (w 0x31ce260892c905b 0x152438c4c758d6a 0x31e60e8892c98ef 0x31ee2e086bd0982)) (q (w 0x5940b084190eb1 0x15da3acc3611476 0x13146354c7d8a86 0x32065e4847298ff) (w 0xcfa641c7730685 0x1cb463c4c8582d2 0x2f4e2e08c7b17a6 0xa9463cc6810b39)))) (q (q (q (w 0x1fcc44c87d510b2 0x1aea3eac8b11156 0x321e3508c7b894e 0x1c2e2db86790e15) (w 0x1254644c67f0b6d 0xd4c13883169917 0x85c1564c8d869a 0x323e10d86f30d26)) (q (w 0x1c0a648c08f0165 0x2b7432d4c938c2e 0x22e264bc703192b 0x161c2e34c999132) (w 0x327634682b89937 0x9fa64fc6390409 0xd441a6823f0432 0x2d465a888589943))) (q (q (w 0xa2c60acc1517d9 0x119429c84989947 0x329e233849c994b 0x29a650b8a6908e9) (w 0x32a617582f90409 0x2182655c5490e39 0x16e43718861959e 0x1aea567c5830bce)) (q (w 0x2fe43724cad8982 0x16f4547849497f3 0x32c64548862995f 0x1902659c04f0579) (w 0x18945744cb5882e 0x161c2e24cb78c46 0x195c44c88849973 0x9040ed4cbb90ca))))) (q (q (q (q (w 0x32ee65d85b8997b 0xaf415d8cb31979 0x185c5674cbf893a 0x179c65d4cc18d82) (w 0x195a661c5830c2e 0x19e42db4cc59436 0x3326220857e998f 0x2f243734ccb8a26)) (q (w 0x1b9e1b485f108f2 0x166a42cc89910b1 0x32644324ccd962e 0x22ce53388b29933) (w 0x28ea533c6c1192d 0x295251dc94312a2 0x325e1a6835304e6 0x207a433c88910cd))) (q (q (w 0x15fa40fc5bb1962 0x14142bc4cb18a2a 0x1b45ae4ccf8a72 0x334e2f386e299a3) (w 0x216a66ac3850b95 0x1a7c35d485b9112 0x33663a186bc99af 0x295266dc23b06a1)) (q (w 0x33761a6835304e2 0xae2126c08f0499 0x114c24a4cdf83ae 0x338e18e82b899c3) (w 0x1bca251c4a31061 0x8f45864ce58bf6 0x1a2434b82ac961b 0x1d9e3b3800a99cf)))) (q (q (q (w 0x336e18c8cdb0571 0xaf2617c687185d 0x23c0b24ce983b2 0x33b604580b299d7) (w 0x19da592c32d1649 0x90415e4cef8896 0x16e2678c28b056a 0x305c1584cf38b06)) (q (w 0x70c18482be982f 0x195a67bc70919eb 0x1fc2453c8a715ce 0x90c0b247f18fe6) (w 0x2e4a121c32b057e 0x2442104ae799e2 0x33e6061869a9727 0x219267dcc990e11))) (q (q (w 0xdcc2d148659132 0xbb41024cfd8bfa 0x115453442fb85f6 0x20943b786e894d3) (w 0x209626086bc8edf 0x1c7c38e86350da9 0xf145c287f699ff 0xca438e4b8586de)) (q (w 0x28c2680c6d5040a 0xbc1f94a31883e 0x12e025809887e7 0x190a04cc5e30db1) (w 0xd841d046438bbe 0x18fe2ef863e8743 0x162231ec5df0c79 0xd8c235458986ca)))))))) (q (q (q (q (q (q (q (w 0xe0e1af838288d7 0x190236cc4ab1491 0x177430746418bbe 0x18462ee86108c1f) (w 0x2d1a309c5dd0c25 0x1a8c5f64a498bbe 0x2e1e3518b86968f 0x209265ac5df1969)) (q (w 0x17542fc4d038e86 0x17de2ea85f68bf3 0x71a2fac5d50be9 0x6640e241c78332) (w 0x7160cd82888333 0xe32144c35706dd 0xd641c7436f86b2 0x6a60cb81a8871b))) (q (q (w 0xdb21c7c5d70c55 0x175c314436d86ae 0x16162ec85848c53 0x2d120d5c1970355) (w 0x1aac5b1462b80ca 0x2d8e3528c1e968b 0x323a60fc6ab184d 0x17745ba4c278602)) (q (w 0x1d660bd875896eb 0x330a647c18319b9 0x17346604cc38b9a 0x1b9e27986e69983) (w 0x2c7a507c6a7141d 0x1aac5c04b1f86c2 0x32de2eb8cb69703 0x28ba567c5cd159d)))) (q (q (q (w 0x65c2d64a2f8d9a 0x1d8e3b1800a8b5b 0x2a3adc75b0015 0x1e0c05e400b8ec2) (w 0x2f63c280bc8ec3 0x7da3c1c7b303ed 0x1ee40fb47858f6a 0x8e63df823883ef)) (q (w 0x7123d9c7c50389 0x1f240e247b58f8e 0xb263eb82c8838b 0xf123dcc8090789) (w 0x203c1e247bf9016 0x1f1e40883c48f8b 0x135a1e2c8130789 0x214c2c244d7906a))) (q (q (w 0x1f2644886848b0b 0x1b2a342c8930d09 0x228436547d79146 0x1b2e44d86ca9013) (w 0x1d8226bc8b509ad 0x22a43e447619152 0x1dfe444877e8f93 0x1e62342c8990d09)) (q (w 0x1fcc3c04799909e 0x2f63f980bc8f03 0xb2211cc7f30471 0x22743ff42c98fe6) (w 0x1e0e44e87828fe7 0x1b2a3dcc89d0f71 0x227c3d246cb913a 0x1ffe44f88388f4b))))) (q (q (q (q (w 0x1e123adc89f0eb5 0x227c3df4785913e 0x1e9e44b87a68f7f 0x1fda3d6c8970f59) (w 0x225c40147f7912e 0x1ece44b87b29007 0x1fe22c2c8970b09 0x21ec00547f990f6)) (q (w 0x7de43d81f68017 0x1de23e2c87b0f89 0x210c3fd47799086 0x201642188048ff7) (w 0x20f2405c8431031 0x210c3b1480f9086 0x1f1e42187c68ec7 0x1ec23cfc7e50f3d))) (q (q (w 0x1f943bd47b18fca 0x1f763f287dc8ef7 0x5a3f2c98d002d 0xd8c00b43cf879e) (w 0xd7e1af801686c7 0x5a408c909002d 0xd5400b48139316 0xd861b0801686ab)) (q (w 0x5a1b2c365002d 0xf5400b43c98792 0x2066493801687ab 0x5a41ac983002d) (w 0x257400b483992ee 0x210e4cc8016907b 0x5a427c99d002d 0x25ec00b48539322)))) (q (q (q (w 0x22264c3801690f7 0x5a448c8e9002d 0x250c00b489392fe 0x5e4648016912f) (w 0xf6200ac01507b1 0x4c1ec400f801e 0xf663518ca28027 0x309a2c2c19d0b09)) (q (w 0x2fac15f48998d52 0x118c1bc83629137 0x1a9c28784850906 0xa1c1428b70913b) (w 0x4c00a8994913f 0x33ca450c9f5001e 0x1bd2451c61719ee 0x1a44454c60f044a))) (q (q (w 0x1a9c242848307e2 0x702245c50f0916 0x74c31581e7042e 0x232659282ba916b) (w 0x23a64a986171299 0x1bc20d9c1b30561 0xc9c58648a99152 0x28cc0f481e70572)) (q (w 0x1712193c1d10c5a 0x249e316890983a2 0x250e3e8885b0b39 0xdb24aec31906a1) (w 0x19e437049778fea 0x25ee42b8a230b3a 0x25fe22c845716dd 0x2c3c54a8b430545)))))) (q (q (q (q (q (w 0x261e5f98bce9307 0x8124c5c6cd0e39 0xd2a4c6c27104ca 0x149c59e49918612) (w 0x109421483c49333 0x2cf606f8838933b 0x19725e7c5e90ca9 0x15a256dc56b15b6)) (q (w 0x2e2a5f5c65b0e02 0x2e2e367854d08ca 0x236a5f9c79b1119 0x2faa613c9f5131a) (w 0x1e2a5f5c851111a 0x17e23c5c0ff0016 0x1592651c7c710e6 0x139c293899914f2))) (q (q (w 0x139c293856499ef 0x291419084749a0b 0x15944238845152a 0x342630a865a9a0f) (w 0x1ca42aa83231315 0x34361fa86f49a17 0x2ada50fc391143d 0x15344504d0f8a32)) (q (w 0x185c2db4d118aa6 0x5441e4d138b06 0x197268ac00f0026 0x1ec05a4d178b32) (w 0x3c009884e9a33 0x1a405a4d1b93fa 0x17c6764d1d80f6 0x3c21c80b499db)))) (q (q (q (w 0x2aa68fc07b00d2 0x348e0458d2180fe 0x1f22692c4290ad5 0x16744884d2788de) (w 0x166a694c197033a 0xd744c089970bce 0x13bc2b54d2b86ae 0x34be3608cd29a5b)) (q (w 0xb92698c9af1346 0xc743a542e58fb2 0x25ea3ecc3530696 0x11d2699c5e709de) (w 0x176c3704d358206 0x34e62a9849e9a6f 0x265269dc6c50dc9 0x1c1269ecd1d19da))) (q (q (w 0x11ca69fc22f0462 0x17da6a0c35b06ae 0x350e2ea87b910e2 0x10ce21987b91029) (w 0x941b687670ff9 0xa2c1574d4586ae 0x117c252849a9a8f 0x936195824c9a93)) (q (w 0x262a6a5c72516d9 0x175469b4d4d865e 0x1ece3d987c89a6f 0x34ea6a7c20b0dd1) (w 0x15544b94d5185b2 0x355602185ba9aa7 0x8c6118822d19e5 0x11d423d836912fd))))) (q (q (q (q (w 0x10242db4d579a82 0xbdc6a34d598806 0x1046aa4d5b8d52 0x35761ee836c9aab) (w 0x166a6afc5551411 0x175c3814d618b06 0x1b243834d638bb6 0xf9c2cd4d658616)) (q (w 0x35a61cb85c29acf 0x1c0a6b5c44f076d 0x35b629685690802 0x223a6b7c30b067d) (w 0x1b8a2c7c6dd0b1e 0xd41af46dd97fe 0x32c05d84749ae3 0x5400988348177))) (q (q (w 0x8346a74d73801e 0x35d63cc81089a9f 0x1c1a6bbc6791ad9 0x25ac68a4d798612) (w 0x35ee36487049a2b 0x1aa418086031579 0x35f609e80b08603 0xd8253ac72514e9)) (q (w 0xf8450c4d7f802a 0x21cc2fa4d8187ba 0x21fc31448738f8e 0x21fe21183ba8c53) (w 0x35ba5b8c2e116e1 0x75c2e24d6f85b2 0x1c941804d838c62 0x3c009887a8603)))) (q (q (q (w 0x34f26c2c9bb002a 0x1f8c1884d3d82ee 0x35445378d6e9b0f 0x362e16a8ba69b13) (w 0x2f626c6c68f0e41 0x12825ecc6150bca 0x35945744d8f88be 0x1d7e3af810e9acb)) (q (w 0x33fa6c8c6d10df1 0x166a6c9c733062e 0xf743708d9596a2 0x18543814d978be2) (w 0x366e1c2849e9b33 0x171c2e182450409 0x1bd4301868f0da2 0x110c4504d9d8dee))) (q (q (w 0x2d6c5d34d9f886e 0x11cc2c986e096b7 0x368e1ff85649b43 0x1a8c5f683d9037d) (w 0x369631885c8837f 0xcfa6d3c6c116f9 0x149c3e34bbb9776 0x149c6004da98a5a)) (q (w 0x2a5423b4dab8a5a 0x27f400a8d1a9b5b 0x36be2aa89b09a37 0x36c622f84a70909) (w 0x2af2551caa30ac9 0x13bc2b24db38e46 0x36de2778d069b6b 0x8126dcc42b0ad5))))))) (q (q (q (q (q (q (w 0x15a2139c27304ce 0x171a6ddc10f1422 0x35fa6dec4a10d2a 0x214a6bfc3910732) (w 0x36fe4f880150026 0x370622283750779 0xd0a6e1c6c30dc1 0x301617085ef180a)) (q (w 0xee26e2c05f0775 0x37026e3cb0b0706 0x17842c44dc180d2 0xeec01683b28b13) (w 0x372e1c183b29b93 0x11d26e6c0e3090d 0x18fa6e7c565152e 0x34346d94dd18492))) (q (q (w 0x36ce42685649a1b 0x1c0a564c6c11591 0x2eba53cc56514f2 0x14645204dd38c66) (w 0xcc438d4a418c02 0xcac66f4dd58c6a 0x33cc43287ea9baf 0x376e39586b49bb3)) (q (w 0xd026eec4110c81 0xb841a14ddf8462 0x35666ac85689bc3 0x11ca6f1c04506dd) (w 0x166c33d885d165a 0x37961ee85f11b2e 0x2a542f883691431 0x368c2b54a199446)))) (q (q (q (w 0x10041fe85b69b47 0xd0a6accd590803 0x72415c4de784ae 0x37ae31685c29bd3) (w 0x37b61b580d108f5 0x1bf42e18bd30b89 0x37be16f86e297a7 0x1af26f8c4b50d71)) (q (w 0x10d42be4df38e8a 0x29326fbc5471beb 0x31c26fcc6170d82 0x1c6a638c6170d82) (w 0x1ce453e4dfb8c7e 0x22dc5118cd294fb 0x37fe39686b89bfb 0xe820a1c1430159))) (q (q (w 0x18c40c4e01882a 0x38161cb8ca69c07 0x46e03680eb0235 0x2062703c73d0de1) (w 0x131453e4e09808e 0x383645e87089c17 0x124a707c72f0d71 0x1ba2708c8451442)) (q (w 0x365616f85e71b2a 0x22da708ce110ac9 0x5725bdc6c116f6 0x1cec35c4e13811e) (w 0x288450b4e158d3a 0x1a7439b86b89c2f 0x386e59f849c9c33 0x38266688e090231))))) (q (q (q (q (w 0x1af270ec0491031 0x10bc32e4e1f8e56 0x388e03183629c43 0x389612d842f1811) (w 0x196c713cc070ad5 0x38ae2918ac09c53 0x38b65be867b1c21 0x1fd661287f50511)) (q (w 0x1c82512ca250dd1 0x182437c4a319462 0x187c3648ae89c5f 0x12443848707080a) (w 0x28c2718ca21148a 0xbe41a54a318d26 0x36407288189c67 0x170c2e085c49c6b))) (q (q (w 0x38e619582ba9c6f 0x2f4271dc72b0d6d 0x9245164e3d8b0e 0x38fe22f849c945b) (w 0x326a720c0df1031 0x32642dc4c9b83b2 0x391639b86b69c87 0x2992723c41b0c7d)) (q (w 0x1592532c2fd0a3a 0x161c71b4b8f971e 0x392e06984749c93 0x16da726c61d0e05) (w 0x2e8a547c497151e 0x1a7c7224e4f8e76 0x12c41cb83b29ca3 0x2b7656e86549ca7)))) (q (q (q (w 0x120272ac6171926 0x12c435d4e5788be 0x1c7c11f8ca89cb3 0x2f0c0bc8323069a) (w 0x60c4c6834a9cb7 0x12dc1bb84809cbb 0x288459d8c8a9cbf 0x385e70b87909917)) (q (w 0x11da730cc990e09 0x17342ce4e63999a 0x3bc7204e658b06 0xb846a783429c83) (w 0x399e225857c9a9f 0x135626684d508e9 0x39a634f85870d35 0x12126bacd750fa5))) (q (q (w 0x1a84735c4810066 0x2d760358b5c9cdb 0x3502737c79b0211 0x18547244d4189de) (w 0x39ce58982a29ce3 0x59273ac6350e3d 0xde42414e778496 0x6142bb4e7981e2)) (q (w 0x39f622685769cf7 0x18dc73fc3930b85 0x3a0e31687189d03 0x3a1629f84350aed) (w 0x3a1e31985450e3d 0x6f2744c377090d 0x5fc08a4e8b8442 0x3a3e1cb83b89d1b)))))) (q (q (q (q (q (w 0x3a4631985570e3d 0x372a506c6a71419 0x161c5a24dcb9b92 0x3a561bb85a69d27) (w 0xd3274bc6cd1ba9 0x105424e4e9982fe 0x129c24d4e9b8936 0x223c3e582a29d3b)) (q (w 0x2ac62568ab09d3f 0x3a860be80710221 0x11e2751c7231315 0xfbc2434ea589ca) (w 0x1a7c71d4ea7890a 0x13143a386bc9d53 0x250416f8cd29d57 0x131466b8c7f1302))) (q (q (w 0x3ab622f8b1a98ff 0x396274ec45f1d39 0x9ec0f24eaf8d46 0x12b43a186b49d63) (w 0x166c50d86549d67 0x3ad634f86b49437 0x350427785e70edd 0x25044ba898105be)) (q (w 0x265c35186a10d3e 0x5ec2bc476f8d3a 0xd6c06984769d6f 0x151c2ba4eb986ae) (w 0x1c646e8871c9d77 0x3af61bb85a29ba3 0x3a2275fc0c70545 0x1a9c6874e898d56)))) (q (q (q (w 0x3b060b68bc49a1f 0xef2761ca550695 0x108c2b14ec5886e 0x150c2558ac09d8f) (w 0x3b2e22085769d93 0x1212766c3770905 0x8f43394ecf88c6 0x3b4611386108ce7)) (q (w 0x16a2769c4631d11 0x151c2bb4ed58b0e 0x33963528ce49daf 0x2992739ce7308ed) (w 0xb845e04a658d4e 0x3b660bd85769783 0xd5276dc2250c21 0x14142714edd81ba))) (q (q (w 0x3b7e25886b889c7 0xa82770c8870cb1 0x29ec3844ee385be 0x3b60768edc9dcb) (w 0x3b7635080e91b61 0x3b9e22480810169 0x3a5a774c4370ce9 0x70c0f14e978e4a)) (q (w 0x3bb61bb83b29dd7 0x395a777c19f0b4d 0x153424d4e5786ee 0x55408c4ef188ca) (w 0x3bd6232849a9de7 0x1a542d48e8b0b45 0x112c1de4ef78d16 0x3bee0e881e69df3))))) (q (q (q (q (w 0x46206ec0dd1da5 0x335c4c94efd80c6 0x3c063f883429dff 0x256a781c18d0229) (w 0x3c164cd8997174a 0x3bfe77f84c71325 0x265c6958b171a81 0x3c1e34e86ba962f)) (q (w 0x1cbc65a4b17962e 0x38dc54f895b145a 0x2494344868d0ede 0x173435d86bd130a) (w 0x19144c084c7162e 0x1dbc62a89748edf 0x3c1277fc9931dfe 0x1af470c87450e56))) (q (q (w 0xd6462a8975098e 0x1cac416899a9e0b 0x1af463589970e8a 0x31544ba83591c32) (w 0x391634e8e44905b 0x3bfc4c78f051325 0x1a3403b8cbe9dff 0x2aa40768487022e)) (q (w 0x25e422f84a91636 0x1a3435d40ed9dfe 0x12d465fc2bb090f 0x3bf40aa8ac09e13) (w 0x25e462b899282ab 0x3b1c1de4ac19dfe 0x76c54a8077108e 0x32cc2e08d4109de)))) (q (q (q (w 0x126c24e89970a46 0xadc25a868b0d3a 0x25e44c98f090482 0xade4ba8ac11dfe) (w 0xadc560c4870579 0x3bfc4bc8993096a 0x1dc52940ed81da 0x3b44be84c5124a)) (q (w 0x112c03b83bc81db 0x143c3538480856f 0x3b607689929967 0x45a6a0c1d10579) (w 0x386a763c02d0066 0x3bca77fc0470092 0x329c15d849b074a 0x264a779c29308ce))) (q (q (w 0x5541aa4f0b98aa 0x131c7638ef31e12 0x1cb42ba415581da 0x124468985231336) (w 0xfa442a8a211676 0x26041c18d2b07de 0x3c2c076835b06b2 0x3bce34f8cac86ab)) (q (w 0x263c7798ec706a9 0x131c0768e0b1a06 0x263a076c15512f2 0x3c2c4ba8b171e0a) (w 0x25f40aa8979098e 0x131c66b40ed81da 0x20b43a1897c86ab 0x1af40aa8979105b))))))))) (q (q (q (q (q (q (q (q (w 0x3b6263835501da 0x256c4cd86c118fd 0x216c755872d115a 0x263c3b78d2b12fa) (w 0x1af434e899701da 0x25d426383550d76 0x8f465a40ed9e16 0x7a454f85c50572)) (q (w 0x2494396807703a2 0x25d4322876f12fa 0x1a3434486bd1e16 0x263a3b7ccd70d76) (w 0x261435e876f105a 0x1dbc55489788edf 0x1dbe35d868b130a 0x25f40aa8f0512f1))) (q (q (w 0x1dbc2e6898f0e86 0x3b435e8cd71302 0x1ab415840ed898e 0x3b44c941558516) (w 0xac603b811881db 0xcbc160476f8986 0x4be09782d2905b 0x79a0aac1b502a9)) (q (w 0xb7c19f498580de 0x31fe03483b4962f 0x1cc41e3843b1ba5 0x3c00a88389a57) (w 0x19026e9c9a90026 0xa341564e0b847e 0xe1c5cf428d836a 0x2b4e12f8ad29e0b)))) (q (q (q (w 0x2e3431882630cdd 0x131c7834f0b8dee 0x105c02483a09e1b 0xf12787c3b3077a) (w 0x1722788c3e7099a 0x1b045144f138c5a 0xd40de4f1589de 0x16945e8821d1e2f)) (q (w 0x17ec57286f10d1e 0x8d40cc4ae58e6e 0x2a7a78cc5b70b76 0x10e45c94f1b8b0e) (w 0x3c763608a789727 0x1cfc37b4f1f89de 0x2e346c84f2185fa 0x544484d91840a))) (q (q (w 0x3c8e47b800f0026 0x1da623180e30ed1 0x3c9621a84410025 0x812793cb251705) (w 0x1bc41128f298596 0x3c6df4f2b8dea 0x227c1514dbf93e2 0x395e3558e56913f)) (q (w 0x19c0d7826d03c9 0x2ade2868ab69e5b 0x92e125841f0c7d 0xe3266dc69319b5) (w 0x14ac5a64f2f87fa 0x65c0cd8ee2969b 0x20263e388089dc7 0x240c16f8aa51dc5))))) (q (q (q (q (w 0x45c03b8900954b 0x1f4a798c4c7018e 0x36ce77184ef1b66 0x1154799c4ef1c21) (w 0x1a1445c87069e6b 0x3ce61c284969e6f 0x20442c482d119f1 0x6b40e781d1040a)) (q (w 0x2046351828b122e 0x32b279dc4c11bfd 0x33c41774f3d8d46 0x6d44084917922e) (w 0xf6415782ad1202 0xad467882bd122e 0x1b82408c6a30516 0x24442f38d2916a2))) (q (q (w 0x1abc07a81b29203 0x245e03b81ea8367 0x2d460e4832b057d 0x32e2408c8111235) (w 0x2acc2494cb983ae 0x34a63168b829567 0x37c267dccfb0b71 0x1a442504df18d46)) (q (w 0x1d1c4124f3f8e42 0x324c73889129e83 0x14ac38149138e06 0x1cbc5e34f438d82) (w 0x3d1e25d890a9e8b 0x2b42521c4ef1485 0x7346d24ad180ee 0x16a41f88b74839b)))) (q (q (q (w 0x5fc7614da58b4a 0x3d2603081109d87 0x3d2e4088ee31205 0x3d3635583770911) (w 0x3ba27a7c6890b89 0x6bc0f54ee98c66 0x3d4e1f683bc9ea3 0x242a7aac3ed0b45)) (q (w 0x24027abc91b17ee 0x3d0c48985630c96 0x22dc42386c10a56 0x316a325cf5709de) (w 0x243c325891f0e5e 0x18b45e9464b9d56 0x65c0cd8c629203 0x243a489c8111206))) (q (q (w 0x316a631c4ef1d56 0x11d27acc91b0e8a 0x24643258a951e62 0x3d5c22a8c631eb2) (w 0x316c48d464b9236 0x223c4528cd298c7 0x1d0c48f89190d82 0x3d660ce819b0e5a)) (q (w 0x243c2778f311225 0x240c16f84551eb2 0x246c32589051022 0x2442325cc631eae) (w 0x192e48d864b06aa 0x11d42778f3b121d 0x34c22a87d3165a 0x21dc34f88111206)))))) (q (q (q (q (q (w 0x244e46f88111206 0x204448187cb10ed 0x13bc5ef890498c7 0x3cec35b890f0e5e) (w 0x1ad27adc8111206 0x244c48f4f5d8982 0x66c631888f0d82 0x192c46f8455033a)) (q (w 0xb7c48249139eae 0x204448187471eb2 0x3d663468b3098c7 0x204448182df120a) (w 0x318e63188249ebf 0x1b047af8f5b123d 0x20743b8888f054e 0x243c2778475104e))) (q (q (w 0x66c489891118c6 0x34c22a819d032e 0x192c46f88111206 0x183a325c91b1eae) (w 0x442489c3f7044e 0x13b46924f5780ee 0xe1421183b29eb7 0x246a7b0c3671ebf)) (q (w 0x3d8e325891d1746 0x21dc1528f3111bd 0x204448181970336 0x1643bd899c90ef) (w 0x1b1c0878bc50ad2 0x1f4c4478799109a 0x34c0b782a50f96 0x24002819b11be)))) (q (q (q (w 0x2454483819d032e 0x2464408890308aa 0x1cec482891f0a56 0x1c8c39b8739121e) (w 0x246c7b1864b123a 0x247448d869d189e 0xe145c440058c96 0x1aec0028f468013)) (q (w 0x2474002890b0d4e 0x98464840058c96 0x192e207857e8337 0x13f23bdc52b0ac9) (w 0x12dc2bf490787be 0x19ec5c449158896 0x3072798cd6d07fa 0x1448d4f478522))) (q (q (w 0x2a964088aa4800b 0x148c2a08db3121d 0x243455283090e3a 0x1a844858687000a) (w 0x1a7448e88111206 0x36ce25686bc954b 0x2c027b1c005121a 0x2a940b788df096a)) (q (w 0x144868f63121e 0x243a46fc72b0d16 0x22c45d384ef1b66 0x144868ee30ee2) (w 0x240c16f86a11216 0x247446f891f1022 0x1dc47a54aa58d3a 0x13bc6d9c6e51162))))) (q (q (q (q (w 0x1b045528743121e 0x247416f88df123e 0x240c350869d1216 0x1b046d948df9022) (w 0x247448f82df09de 0x204448187370e56 0x144868eb3121e 0x2a9646f86b711be)) (q (w 0x237c5528c7b1215 0x1af246fc005121a 0x144868aa58962 0x237c482874518f7) (w 0x14643890c91bf 0x3b8e27789869b67 0x318c4874f4b85be 0x1ba42d084ef08de))) (q (q (w 0x244448e85e705be 0x65c35d869f0d3a 0x242c46f8919033a 0x216c40889031b66) (w 0x12c43b888b10fa2 0x39620cbc005121a 0x179c488819d8d3e 0x243c36084ef0dc2)) (q (w 0x1cec3a3891f123a 0x144868c7b0e5e 0x36cc48588df1232 0x65c48287711162) (w 0x36cc43b890a800b 0x111c33b4005800a 0x1448d41978c02 0x111e64c8c92800b)))) (q (q (q (w 0x1612076c0ed11cd 0xfdc768435d86ba 0x11be3508db087ef 0x34a22c2ceb901d9) (w 0x129472b45a18e4a 0x37625e80dc9023 0x3a1243bc6ab1cbd 0x175478848df8956)) (q (w 0xa36356828c91cf 0x344a44ec4b71139 0x13cc50c49038b9a 0x242e3668d0c920b) (w 0x22d2486c3d31a55 0x175465148b5801a 0x24461ef8d96921f 0x301248cc69f15c9))) (q (q (w 0x13cc6f2491b84b2 0x242e391890a923b 0x360245ac0651169 0xcc6e3491f89e6) (w 0x1d446d4a198772 0x1944ca4ae59272 0x13b41e24c059272 0x244c0a84c6389ce)) (q (w 0xa92651c6f718f7 0x143fa4d0d834e 0x2c4e58982a88feb 0x1bcc27282d508ea) (w 0x1cdc5e34d138de2 0x34ae2c4869a9a53 0x15ea6c0c44d0afd 0xcbc38e4d978896))))))) (q (q (q (q (q (q (w 0x36ce70b81089b63 0x15d26b9c9d91ae5 0x6626f2c44b096e 0x3e42494e17807a) (w 0x397e0c9857e9caf 0x3a1603081cf03cd 0x124407c838716dd 0x14d25b7c005142e)) (q (w 0x166a29ac7bf1082 0xe8c24248418bd2 0xf1427584729d73 0x3b4600287670fea) (w 0x2a542798be508e5 0x945b84be59446 0x2a5423a84730dca 0x35a5b8c0051446))) (q (q (w 0x35e0028c250f0e 0x1c823c3c6390b91 0x177c64f4f118c72 0x5400b45cb8b96) (w 0x327e46b8013001e 0x2db2325c64b0af1 0x145c37c4f638e46 0x3d9e18d82be9ecb)) (q (w 0x8d611682350cb5 0x338a726c67b1c99 0x8344874f6983a2 0x324a487c6550cb6) (w 0xb843724f6b94f6 0x379e0b58de69edb 0x52c12382231e51 0x88e0b08ad90292)))) (q (q (q (w 0x3292123cc950e11 0xde463f4ad9872e 0x1b1c297870298ff 0x3ca6403838c992b) (w 0x14297853115d1 0x1bee14286fa9edf 0x1bc27b8c7271a99 0x1222454c8a90c12)) (q (w 0x15927b9c6890d2a 0x1d5a7bac56907be 0x1465b4757800a 0x30960028c24996f) (w 0x1d6a005c0050015 0x144bf475b800a 0x1d9e002876692ff 0x1d8a5e6c0051799))) (q (q (w 0x143dd4763800a 0x1ef600287bc8f77 0x1e0a3dbc0050f6d 0x143c24783800a) (w 0x7de00281f68f0b 0x1e2a6abc0051aad 0x146b2478b800a 0x2ba60028ae89acb)) (q (w 0x38c26a2c0051a89 0x1444f4e31800a 0x227e01a81c0800b 0x7a27bbc0d91329) (w 0x3dee0308f79839e 0x3df606c80e51329 0x20ea7bfcf750789 0x241e4838f818f8a))))) (q (q (q (q (w 0x2ba27c1c7630f75 0xaf27c2c43304ae 0x161c4844f879466 0x3e2e32186709f13) (w 0x1a4c7c6c1c90579 0x8126c8c6f91b22 0x1a4c36882bd0392 0x88410b86709f1f)) (q (w 0x185c2e68cfa9f23 0x30943ba4f938b06 0x3e5e6868f9580b2 0x30647cb801d0b59) (w 0x1eb40cc4f9981a6 0x14c43844f9b8f6e 0x3e7e2958d069f3b 0x1f246ab84d11011))) (q (q (w 0x139c6e74809952a 0x14ac3844fa18a4a 0x3e9603081189f47 0x224a7d3cb5d132a) (w 0x272c00a800f0026 0x1804221866c9f53 0x1f2414d80d68cdb 0x942c680b90086)) (q (w 0x1b943708491142e 0x288c5b4847508e6 0x3d0c45b88b9152a 0x14ac22a80ed0d82) (w 0x3eae3b383c48b1b 0xda405c804307fa 0x124450b8563004a 0x2da4426847508e6)))) (q (q (q (w 0x22dc45c88bd152a 0x3c8a7d6c52b08aa 0x126a7d7c51f0a16 0xac0f14fb188ce) (w 0x1a4c5a44fb383d2 0x89c11281509693 0x1ee441b84f69f6b 0xa8c01185ac89ef)) (q (w 0x1d6c07e40238542 0x20de2598b5481fb 0x300206bc0b901ad 0x2e825aac5290a4a) (w 0xafc15d8ba18392 0xafc5d088c89f6f 0x2e8659287209193 0x3ee635780f50911))) (q (q (w 0x3af27ddc4c11395 0x3af62f085dd0d56 0xabc34d80c30fc9 0x1f962f085e3182a) (w 0xe3260ac1d11269 0x1bca7decc011006 0x32dc3824fbf8d3a 0x3f0e3608a349f83)) (q (w 0x3efe2ee85e31f7d 0xd326cdcd9b0b79 0x22dc0b48a2317b6 0x1b042958f431e3e) (w 0x2ba25edc9bb09de 0x2e5c4454fc58bde 0x3f1e397871a972f 0x3efa7e4c3851205)))))) (q (q (q (q (q (w 0x330c4fc4fbf8e76 0x3f1c4fa4fcb93e2 0x3f1e2f185df0636 0xa8a7e6c0c71e99) (w 0xbf47df4be997d2 0x26a27dfc9f913ea 0x12ec2588fa917b6 0xf4c1e686bd0982)) (q (w 0x27f44fa861707ae 0x24d413c89f11f8e 0x4625edcfbf0636 0x27d47e7c077098e) (w 0xd265ed8349126a 0x13bc295816d14f1 0x1d1c4d489bb1f52 0x27644fa8ebd033a))) (q (q (w 0xf5c1e983cd0b9a 0x26a275ec6c10c2e 0x2134643856b09de 0x196c295888b1b0a) (w 0x3ea4217816d14ce 0xf5c1e983cd0e8e 0x27c44fa8ebd0c2e 0x2f6c1a48f2313fa)) (q (w 0x9e464f8fc71f7e 0xf34127893504ee 0x17121a4c3d707a6 0x222e2ef85e1182a) (w 0x239a1a4c34913ca 0x1d9c7944a678ece 0x177c2f0890897b7 0x178c34e86f09213)))) (q (q (q (w 0x3c5c2d14c158bba 0x11743e44c9f8b4a 0x3c5e07281109d7b 0xd8275fc6831d7d) (w 0x62408980e501b2 0x276456285a49e53 0x17842ee82030402 0x2cfe59f849a958b)) (q (w 0x3efe03b84c314a5 0x2b127e3c0750779 0x10c27e8c9d90d5a 0x3f560b78fd382d6) (w 0x52a597c69d165d 0x31c0b4815982b2 0x148427789870aca 0x156c1eb83cd1352))) (q (q (w 0x2edc29189f905be 0xb7c19e87ef109a 0x1c644a883070612 0x178c0fe8bc70e36) (w 0x25ac12782030bbe 0x80e59789f90692 0x3544292823715d1 0x22b41a085650cae)) (q (w 0x216c3f488471106 0x79c0cf859d1a66 0x109425880751376 0x17342f38c09123a) (w 0x1a8c7e886bb0b06 0x2f7c0b789511236 0x279412789890ba6 0xa044f8896b1116))))) (q (q (q (q (w 0x8041a482030e56 0x2fdc4d484ef03fa 0xc1e4fa8b2f13f2 0x1a8c34f889f0779) (w 0x7f42118c4f098e 0x3f442e68d32879b 0x1fc41a182df12a2 0x93c2b58851108e)) (q (w 0xd244b5888b13ca 0x31c088489f89de 0x31bc4a882df130e 0x67c1e6889f02d2) (w 0xc1c47b807103ce 0xa045fb89a909de 0x7f4101872b13e2 0x27e41a4896b0402))) (q (q (w 0x31da101c9f5165e 0x178c10189cb0e5a 0xaf2101c9f50bbe 0x13044fa42818516) (w 0xb5c16e87bc860f 0x18943118c63079b 0xa0c5938d071756 0x34c15f82bd0612)) (q (w 0x26ec140852b12a2 0x26242e9816f0962 0x272c44589e5049e 0xc1c4d4834912d6) (w 0x80e4fa820313fa 0x80c183c4c711ed 0x80e4fa84bb13ea 0x2b0244fcc1513f1)))) (q (q (q (w 0x1aea101c9f50406 0xeea48ec309193a 0x13bc5ef4ac180e6 0x30561708ae89813) (w 0x227a560c4b31581 0x24d244fc4e509de 0x5bc1a042038406 0x1b0c27586e098ef)) (q (w 0x32ae1978caa9faf 0x77e02381df03b5 0x38fe0ed804f1c7d 0x16927ecc04f0939) (w 0x80c2f085dd03ba 0x3f467e889349fb7 0x158a7eec61b15d1 0x39642354fdf96aa))) (q (q (w 0x2e1c34d847d0186 0xf5c2f186bb0516 0x27d435181dd0bc2 0x2c2461e447d8406) (w 0x12d435d81190d16 0x80c100888b03be 0x286408b4b0993ea 0xe8462a820103be)) (q (w 0xf4c44581cf1612 0x131c4fa820319ae 0x30244e541df93ea 0x27e41e9c9a90982) (w 0xd244b5869d0d42 0x23dc23e895113ea 0x27d435e86b703be 0x2e1e25889f49613)))))))) (q (q (q (q (q (q (q (w 0x2cbc423877b13f9 0x2f7c23a89f9152a 0xd244b5816f13ea 0x23dc23e895101a6) (w 0x2e1c4dd845503be 0x17346ec83428ef7 0x27f44f882d50c2e 0x27e459787370df2)) (q (w 0x178c3bd84e509de 0x80c0e1824f0bba 0x27d43598fdb13b2 0x5bc44589e51612) (w 0x77c47b834912d6 0x1dec25d89a88ef7 0x3f2c4fe477b93ea 0x272c79d87430e72))) (q (q (w 0x1acc7ed89d90ef6 0x70c44589e5049e 0x1dee584820313ea 0x2e1e4fa869f1fb5) (w 0x1dee3bd86bb13e9 0x1d0c4fe8cc313e1 0x26a460489cb0e5a 0x1dec34e86a113f2)) (q (w 0x23dc5848b8713b2 0x93c23e895103be 0x222c4f2834912d6 0x77e4fa82030386) (w 0x24d2101c4a71c7d 0x177461c41df83be 0x8cc57443498bc2 0x10a4200847d9f86)))) (q (q (q (w 0x115c17182db0b72 0x185c6fc8b3b148a 0x2fec4c385cd0b06 0x38dc44f89e517fa) (w 0x179c4c485e10ba6 0x19bc4f8869f13b2 0x27f436085dd03be 0x1a744fc85df185e)) (q (w 0x254462d88f701a6 0x1adc35089a9178e 0xc1a3bdc6bd1f76 0x1dec4b58fbb1812) (w 0x26a45e389510d7a 0x1adc34e89f90d42 0x276454a8ab4860f 0x11547a1858d116e))) (q (q (w 0x38dc4f286170bba 0x1d144f885e10bbe 0x272c277872f13fa 0xc1c39d89f90e8e) (w 0x3a45f089348b1b 0x26ec2c689a90316 0x2b023bdc8f718ae 0x229446b8b3b1f92)) (q (w 0x1b844dd8423085e 0x1734277858d149a 0x1a844ec89a90bce 0x1b0447b877b0d3e) (w 0x279430b873b13f2 0x177c3a389cb1c6e 0x27f43a289f10bc2 0x285a2c6c3070e5e))))) (q (q (q (q (w 0x13bc22a8f1f1a6a 0x2a545b48bf71352 0x14ac7a188b71172 0x279430b873b13f2) (w 0x177c3a389cb1c6e 0x27f43a289f10bc2 0x1dee2c683070e5e 0xb6c22b847d0b71)) (q (w 0x2fec59d8a4505c6 0x22942148425130e 0x25443708a4d01a6 0x1a8c2f385cd0b06) (w 0x12c40ce86bb13b2 0x26ec64389a909de 0x26242e9858d0ef6 0x185c39d89f90d82))) (q (q (w 0x1d1c4e58e3713ca 0x1d144f885e10bbe 0x11f6183872f13fa 0xc240ed8f931589) (w 0x70c23582b50022 0x178c14582810d36 0x27f434e83d70402 0x279439b89f10e46)) (q (w 0xc1c39c89cb1c6e 0x3e5a0edc5e10bbe 0x1dc4426810f178a 0x19f443588690f36) (w 0x8062e68c931146 0xf5e23b836b16dd 0x3eb454a8b6909da 0x174c10088b71172)))) (q (q (q (w 0x3ec22a8fa11312 0x14ac0698db301f2 0x306433e8c928403 0x209c40e8771148a) (w 0xd241b3819f08ee 0x34c10089d917a2 0x26a422a81db12a2 0x1774246852b17ee)) (q (w 0x17842ef8e3713ca 0x1c8c4fe873713e2 0x25ac78688f702de 0xc1c39c89cb08fa) (w 0x76c72c89ba83b7 0x31a449a41db8d3a 0x25ac16f8987018e 0x25440ed89f908fa))) (q (q (w 0x26a42778c551352 0x76c4fc8c6f18aa 0x3f0c0e1891c8403 0x291448489e51982) (w 0x27f43608cd3114a 0x31ac4a882df0e5a 0x27c423e896b098a 0x27e410089cb0e86)) (q (w 0xd2649a830703b6 0x13141a48cd713b1 0x7aa100c2011396 0x235c7328075033e) (w 0x2894455842f10b2 0x2fdc4d484ef0dd2 0x27e40ef85e7126a 0x177c5e989e503b6)))))) (q (q (q (q (q (w 0x5bc39589f10bc2 0x25ac183872d1396 0x3f4410088f708fa 0x6fc57587e48693) (w 0xb540fe858b0516 0x26a20dfcfd10692 0x6fc4a88c0917ee 0x76c4fc847d12d6)) (q (w 0x1cb44e5820111ee 0x33dc7e041bf860e 0x24145228d4f1866 0x211c42287f11446) (w 0x19c4211856b10a2 0x13bc3a889e51b12 0x177c2ad8e3702de 0x77c4c485e10bba))) (q (q (w 0x23dc23e896b060e 0x27e44fe86c10402 0x6fc5fb89a903b6 0x6fe7e886bb1f76) (w 0x80447b8bf707a5 0x11f44b581db13f2 0x6fe35d81bf12a2 0x27940cf8eeb1981)) (q (w 0x22c43b889090552 0x179c36086e3126a 0x1d0c39689f113fa 0xb7c60480d31396) (w 0x1a844a889d91352 0x77c0df86a30d3e 0x27e423e896b060e 0x6fe10088f703b6)))) (q (q (q (w 0xaa20edc4e9196d 0xc247e141df833e 0x1b046fe870483fb 0x14ac2b142018c2e) (w 0x195c19a8a34860f 0x288c44088bb19a6 0x179c4318b3b10ce 0xd0a1a4c6c10c2e)) (q (w 0x2dac64943d39546 0x11f63f88bea88d7 0x16367e18ac70679 0xa822e9c31b06a1) (w 0x188c38145dd850a 0x1e0c43845df8a5a 0x178e29883c48bc3 0x31f23bdc30b1af5))) (q (q (w 0x393424847e58956 0x2ec3c5488b87fa 0x228e25b8e7c913f 0x15942b484e91339) (w 0x3e407d876691af 0x1b1416d86e291ef 0x24762128ae89213 0x15a249ac6c11925)) (q (w 0x5bc58b4951933a 0x1f1441d84fa92d7 0x26a625b85769313 0x1eea4ddc3e31311) (w 0x11342bd49cb84a6 0x27961ef865c93b3 0x27c6186830b0f75 0x31224fcc45517c9))))) (q (q (q (q (w 0xe942d349fd81e2 0x16f60e185bc874b 0x324c551c6790b71 0x1ac78b4ab58c2e) (w 0x2b162788db89583 0x2c2611982370b71 0x27d258bc4230769 0xffc32d41bf837e)) (q (w 0x15247b849f58812 0x2f960ec8e40970f 0x23dc3b3838b0929 0x247c2f6865c97d7) (w 0x2ff64f88f9c923f 0x30ce1b48d6708e5 0x2aaa61cc4d1111d 0x31262988491080a))) (q (q (w 0xe8262bc44d076d 0xedc05984190116 0x20fe41f84fa98fb 0xee41db844b0991) (w 0x33de0c2857e9987 0x1b8a69ac32f0b41 0x145468a4d678be6 0x23dc6314d898a0a)) (q (w 0x1be435f87029b73 0x37e636286e29bb3 0x1fd26fec3e30fe9 0x7c5c24e3f803e) (w 0x393624a810b0806 0x3932775c12502b9 0x11dc1f18a1709aa 0x256226ac45508ea)))) (q (q (q (w 0x1d8c0e24e4d9526 0x3ec07c87f4838b 0x68c1544f3b86b2 0xcdc6104f7185ba) (w 0xb9e0f682e69f2f 0x223a6b3c2e11acd 0x134464a838d0b6a 0x2c821c6ca450786)) (q (w 0xb646fc4fad81ce 0x3eee18e82ba9bf3 0x33d655a8cf51605 0xaea7e0c1d90b8d) (w 0xaea6bcc6bf1af2 0x223a7e4c1bf14aa 0x19527e5c5db0bb2 0x1c227e8c3fd080a))) (q (q (w 0x22c0284fdb8c3e 0x3f8e1fe85689fc3 0x13ec41d87f90511 0x6fc59247f987c6) (w 0x2c961f385f89077 0x3f9627984eb1801 0x17727f3c5fb0b4d 0x37f423b45dd85b6)) (q (w 0xb143eb4dfd88ea 0x107c39042c589a2 0xf9c4f247d782ca 0x27964fa84cd1312) (w 0x1c724fac299111d 0x1fec3d44fe9863a 0x1a3c2d147a98512 0xc5e0df83168ff7))))))) (q (q (q (q (q (q (w 0x28ba102c1bf0409 0x6fc52a4a2f837e 0x2e060df8b8094ab 0x2b9a44dc1bf1135) (w 0x6fc5e14ae7837e 0x2e360df8b8c9787 0x2dca177c1bf05dd 0x6fc6544b73837e)) (q (w 0x1d660df87589953 0x325a5d7c1bf175d 0x6fc5864c97837e 0x323e0df8c8e961b) (w 0xbc217dc1bf05f5 0x6fc68042f1837e 0xc9e0df83269a03 0x3372007c1bf001d))) (q (q (w 0x6fc6464cdd837e 0x26360df898c991b 0x52009c1bf0025 0x6fc6ce4015837e) (w 0x347e0df8d1e9b3b 0x9ca6c9c1bf1b25 0x6fc6bf4273837e 0x39760df8e5c9aff)) (q (w 0x3caa72dc1bf1cb5 0x6fc7934f2b837e 0x2b4e0df8ad29e4f 0x3c92785c1bf1e15) (w 0x6fc1114f25837e 0x3b0e0df8ec28447 0x36427dbc1bf1f6d 0x6fc5d04d91837e)))) (q (q (q (w 0x2fbe0df8bee9743 0x3e3a464c1bf1191 0x34dc4fb41bf837e 0x3b405c80fc9f1f) (w 0x3fb600788969fd7 0xb927f7c4030a69 0x36c41e42e58f06 0x130c0398a529fe3)) (q (w 0x5400988889fe7 0x83c0d44ff5801e 0x288c2f38d330dd2 0x2b4c36a8f468353) (w 0xc8c3ec825f04d6 0x4c7f6420f82f2 0x9ac18b46d5802a 0x1fd23ecc34d06a6))) (q (q (w 0x17fc2d3491f923e 0xcbc4644d338362 0x2a4c349871c9193 0x20ec67f4fed865e) (w 0x3a8451881649fef 0x28c67a4832f1526 0x29547fccad30695 0x3c00a88189ff7)) (q (w 0xc5c56983509ffb 0x3b0c0d881ea9fff 0xc4e1898ad29d87 0x2572800c353069a) (w 0x400417682fb15a6 0x400e0638b2092bb 0x39d26eacdd51a01 0x5d45184e758662))))) (q (q (q (q (w 0x40166aa8f189463 0x1ba2803c07b006d 0xfc24a500985be 0x403633e82a0a017) (w 0x1eea807c075076d 0x404e16b901185ba 0x405647780d31291 0x18fa806d00d0dc9)) (q (w 0x18d4178501783a2 0x406e14187c8a033 0x167a15bc4c3056d 0x72c0f3501d8b06) (w 0x23e40698952a03f 0x252c06988f0a043 0x1fc040860ea047 0x3c42812c1510df2))) (q (q (w 0x1a5c2e34f118662 0x108c1278d08a04f 0x7441db8fb30b92 0x300c41d8de89a13) (w 0x2bca601c28b05fe 0x2bce196883b05de 0x133427784f30a69 0xbac17c8ffea053)) (q (w 0x2aa3ecc7350fb2 0x7441254fff811e 0x40b602a810ca057 0x40be131826f0409) (w 0xa1c15182d71011 0x11dc1b58583179a 0x4941024809952a 0x2e340a8814b00fe)))) (q (q (q (w 0x5948158720a063 0x5ec3ec502b9522 0x2ae655c82b08fb3 0x40ce35681b517d9) (w 0x40d615581ad1f91 0x40de19583250409 0xac281cc5831e31 0x1dc5664abb9576)) (q (w 0x40f60c9895ca077 0x38ca7fcc1251ff1 0x14c58b4e3384d6 0x3faa58bc10f0ad2) (w 0xa0c4164feb81aa 0x41063468c1ca07f 0x1d6c3fa87ab2071 0x15a421788c6a073))) (q (q (w 0x223a821c1690312 0x34343b38591058a 0xb1623b82a50546 0x142822c1ad17d9) (w 0x1be2823c1cb0126 0x155c6fd50499f6a 0x2a447f6869303a2 0x2f126fdc32f1526)) (q (w 0x48c1114fed82e2 0x412e1f683b68447 0x413606f80ef1121 0x37f2827cb9d0921) (w 0xa941629051804e 0x271c78d89c4858b 0x11dc1628474a0a7 0x2a9e5988aa6858b)))))) (q (q (q (q (q (w 0x3faa82ac6970581 0xcf282bc04301a6 0xa4c6a0505984a6 0x18b4137866ea0b7) (w 0x3ff60098ffc8cdf 0x16b601382dd0b59 0x2dba82ec36b1f55 0x350282fc10f003e)) (q (w 0x1a5c54f50618516 0xff41e250639a82 0x15a46828f7511ee 0xd64295810301a2) (w 0x222654f8888a0cb 0x3fea833c1d10571 0x29540b04ffb824a 0x72410250699ff6))) (q (q (w 0xbc481b8b22a0d7 0x41be81781e8a0db 0xd4a81ec7412079 0x37a2189ce990626) (w 0x3a661778de9a06e 0x1aa46a38c1720d9 0x3443b3506d8516 0xd9444450718196)) (q (w 0x41ce30f87049113 0x215c54a85831865 0x3c6c65a8f889867 0x41de47b8494a0eb) (w 0x35041d5829120dd 0xcf2837c1d120c6 0x22544f887050c92 0x41e636082df0dc6)))) (q (q (q (w 0x10ee39e843b0af5 0x41ee81b8bb90409 0xcf27fccca91ff1 0x9e45e14d3f9a7e) (w 0x41fe30f8656a0fb 0xcac81b8b8d2091 0x1a3c34486970582 0x32d41958e76a093)) (q (w 0x19b273bca9f0b8a 0x65e5c68197047e 0x42063c287df061d 0x420e7d981c103c5) (w 0x3dec842c3251619 0x3002843cafb1d0a 0x662844c1990f5a 0x14f4791508b8466))) (q (q (w 0x9c2c887f4a11b 0x1fd623b82a507c6 0x174c847c25f1951 0x305c74c5001a002) (w 0x305e14586a3055e 0x6b474cd0370569 0x90c17782ab2123 0x42566818952a127)) (q (w 0x254c474834919e5 0x3bcc4a58d03212f 0x350415e894d0386 0x148c0bd909312aa) (w 0x32d42e25099818e 0x42643468caca137 0x148c0bd909312aa 0x305c4a45099818e))))) (q (q (q (q (w 0x14ac0639099139e 0x25545708caca133 0x274284ec17b2126 0x426484e894920da) (w 0x41b629180c70a56 0xcbc38e86871959 0x424c4aa89590e5a 0x2bcc15a509982f6)) (q (w 0x1cb44124af3940e 0x6342628114a13b 0x428660b8af2a13f 0xda851c367076d) (w 0x6dc01bc5a707ee 0x301c32d50a586f6 0x96c2178e28a14f 0x7441258b77118a))) (q (q (w 0x1cac30a89531522 0x3934349871d0e42 0x3a8c0b7895709de 0x2524518832f11c6) (w 0x4264850895512b2 0x31c8368a318a46 0x41b60bd90929c53 0x33c415a82ef02b1)) (q (w 0x151c29e88a10a2a 0x2dc20acc17b20da 0x189442380b905b2 0x3c7c6da8e1116fa) (w 0xe2c27786c108aa 0x3d5c47d40b9974a 0x27a405c816902de 0x28140ac89cf20c2)))) (q (q (q (w 0x264c71480c71642 0x424e0638c16a0db 0xbc2854c32b0571 0x424c8364f8d9f1a) (w 0xc247c99094a0db 0xaec4a581c3129a 0x1a3434f8b051a82 0x41b44aa8e29195a)) (q (w 0x5bc5f088e2a127 0x31c4a680b902d2 0x2e941c290631282 0x42ae62789548173) (w 0x28cc15f82491969 0x42b60e890631a82 0x213450b90650921 0x33d2832c455173a))) (q (q (w 0x253483288bd10d2 0x254c85588e3215a 0x2e457089571c8a 0x1bf471490931292) (w 0x428205cd06d12aa 0x152484c506d818e 0x3932849c959018e 0x255462790998d1a)) (q (w 0x94c0d4891ea143 0x309448d87b70f46 0x354479a80fb179a 0x2a54511888708e6) (w 0x13bc6da88471096 0x1cac391895312ae 0x3440b790990d6e 0x252485088e30196)))))))))) (q (q (q (q (q (q (w 0x25644a084552126 0x38a405c906d12aa 0x6a63518ae68173 0x25bc14582f52069) (w 0x1e8e06381a9018e 0x247e0bc87472001 0x2f82714c52b1292 0x84c1724f358316)) (q (w 0x1b9437082c3046e 0x1b042778a151556 0x1cec57086b68427 0x22f410982e592ae) (w 0x247c4a49065115e 0x31c7148f3511c6 0x1e8e3d18955127e 0x25ca79ac0c715e5))) (q (q (w 0x1a8c15782f51806 0x300e063828b1e6a 0x1cbc79ac1792001 0x2554836c93f12b2) (w 0x2e605c87a31806 0x28ac186830b1829 0xe1c7d08f9f16fa 0x2e940b784ef13d2)) (q (w 0x5644e790610a56 0x28143608ad111f6 0x11540aa8b2113ba 0x41120acc9930172) (w 0x1e8e195903705de 0x3bc568caeb1329 0xa2c0ac8b2181be 0xa2c5908af282b3)))) (q (q (q (w 0x13bc7cf415982b2 0x1e8c15a4af382de 0x40d20acc1590d46 0x6b452a47a38516) (w 0x1e8c06f8ad09643 0xa2c4b782f51426 0x2d1c590883c8f47 0x33c415e82ef039e)) (q (w 0x305c06f80ef056a 0x5660ac828b0f46 0x58a177ccad1291 0x6bc4c247a38496) (w 0x219c45e8ab495a3 0x2612590c82f173a 0x5d47a44c038062 0x9248378cb4982b))) (q (q (w 0xafc5198a9f0d76 0xbba60bc2bd0d2e 0x2e460a88e315e6 0x255458282bf0612) (w 0x2b4444b42ef82b2 0xaf4149903705de 0x2312177c159057e 0x15a45e28423201e)) (q (w 0x12440b78367070a 0x2da442688e308ee 0x22e445e8c4f152a 0x11542958b03116e) (w 0x145c1958f2a95a3 0x254c56889490e72 0x3da60ac3091c8a 0x255c1778c03189e))))) (q (q (q (q (w 0x1bf460b894d182a 0x1a4c58280b908da 0x5644aa82bd0526 0x2a444ac42ef857e) (w 0x2532177c15905de 0x5a47e74c03a12e 0x14ac5798db711c6 0xc246018d031292)) (q (w 0x1a7c57082bb1296 0x3cca601c9550d1a 0x238c4a4816f0a56 0x255422a8c4f195a) (w 0xc2c5b88846982b 0x2bcc2778db5061a 0x5bc07c80fb0a56 0x313c65688e31292))) (q (q (w 0x2e422a86c1182a 0x2bce0ac89551282 0x13b47db820715d1 0x3e84184830d0616) (w 0x5bc2958ad11c22 0xe1c39c88e31292 0x32bc35d86b715aa 0x254c4a6894108aa)) (q (w 0x2bcc4ab8e4511d2 0x255405c81c31806 0x2dc60ac82ef03a2 0x27c460ac0190ec5) (w 0x3edc1498207112e 0x3ec56883090576 0x32b4471894901f2 0x39144a98b71189e)))) (q (q (q (w 0x2e46018af312ae 0x73c0e189551282 0x56417781d1129a 0x5dc12580ac95a3) (w 0x2314390808300de 0xcbc349829301ee 0x148c5188423085e 0x211c2b2856b1c9a)) (q (w 0x254c2778475152a 0x1c8c395816f12ae 0x32b435b88e31292 0x25644649099189e) (w 0x11b417781d115a2 0x5644aa80b908aa 0xbbe2918db08107 0x2cb452288af0425))) (q (q (w 0x84e2778475103a 0xb92518c73b0d6d 0x247c71489490426 0x84e49f845520da) (w 0x84a172c7450d6d 0x2e40ac89550106 0x78c11e82be8107 0x40cc17881c9036a)) (q (w 0x253205cca0513ba 0x324c38181599ce2 0x247e0d88b628427 0x1712525ca4b19a5) (w 0x141445046318c62 0x2bce64c8cf295a3 0x72c0f44b719f86 0x151c45041cb84c6)))))) (q (q (q (q (q (w 0x32661b489889807 0x2ca21dc5470875 0x2282714c20504da 0x2cc46d4e718a9e) (w 0x44403589949e67 0x1746914f499e92 0x331e30b8cc69a47 0x8127cfc6090409)) (q (w 0xbc41468ce716c6 0x403e0f381eb0476 0x407a819c1b500ee 0xcc1af8205180a) (w 0xab42d48b63051e 0x6d414682ab19ce 0xa360308a528067 0x210a156cbff18c9))) (q (q (w 0x3f0a5ffc06b00c2 0x40d6452901f948a 0xef2836cbcd16a9 0x371c1e3840d0706) (w 0x424e3f8888ca0df 0x2f2807c1b5201d 0x82432b40bd8242 0x4266029810aa12f)) (q (w 0x37741e38383076d 0xe6c2e4823f1c16 0x18ae03281d30c56 0x2faa6eec723178d) (w 0xe1c53b50a19056 0x2e52855c529084a 0x37c42150af89de 0x1cbc4f650b181de)))) (q (q (q (w 0xe1478c50b392ce 0x108c63183b70f62 0x11dc2b48d5906ce 0x288454a8867108a) (w 0x38c278cc82b105e 0x20740d28d4313e2 0xdac23b8b191cc6 0x3c647828b6f0f8e)) (q (w 0x11547d0852b09da 0x28c20d2c58302de 0x18ac41e4a318d46 0x34a44b38a1315de) (w 0x1a8c23683031462 0x17b47e24a319bba 0x377639c88249a87 0x3c1628285150029))) (q (q (w 0x31b2666cccd08e5 0x11cc6668b2d0cf2 0x49c4504c6d8bce 0x19e445786e09f8b) (w 0xda42398ccd165a 0x2b947584ccd8be2 0x18cc4504eb191b6 0x155c31d8720a16b)) (q (w 0x42de34c8c111142 0x1ce485cc5171d6d 0x32be1c58caea177 0x2e7443388bd0e15) (w 0x14c43118491105e 0x131466c470b870e 0x40060c99000a17b 0x228285fc1cf1329))))) (q (q (w 0x145456850c18c6e 0x17f41b985a695a3 0x14ec2a288a0a187 0x39c62ab8e70a18b) (w 0x1b52863cc050779 0x167a289c5030a26 0x215c3e48477053a 0x2fac47350c9952a)) (q (w 0x163c50b82870a62 0x398c415881d034e 0x115486484771632 0x163e06985830d82) (w 0x2dc661806f1809 0x123424a8beb070a 0x661c8fb1326 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,51177427936563469212387987540404125700),(4,12618469232568678670418),(5,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,657604719426961424),(17,6247229765882061438279230744051718),(25,76473708774690071015497897),(27,623994323798500117755466940549),(37,113260906021007),(65,6235476935654773530676),(76,1144052860663316666),(87,7674638263315078430856),(92,1116992224732610660),(93,12544200348019135275027),(94,8782981583767186716637715365003283),(107,19949194593124084025966596),(110,125908376821907),(118,548888),(126,2435078316766309433348),(141,972877036053012613),(149,1126021967399051411),(151,9224227824150620029075),(161,66800826099900788803485832),(170,125906229469332),(172,75264081690505387768029236),(203,9445872508951267483837),(204,161631296610310),(205,7674633757517434462344),(206,16711983319),(210,6830265288632968101584030077723276295358710628750868512669702),(212,16711590036),(213,1315106069726666756),(217,959366238378991749),(223,139105066647721),(226,19949416080169151068422148),(227,161635054706694),(229,1085463728806232199),(230,1085494517078286505),(237,21104030009139818081447655068085469228),(239,1387199398966370324),(251,1806001728584532012),(254,14094172729670303096935),(256,38388006967746293205024828),(257,75264118741675602070536359),(258,12483674284),(263,631425591512845709465322225833),(265,63475687685751986537701670216299954228),(273,8191345248616261517459),(280,13208337187768912715823),(282,13577312602188096593959),(284,130870278536229392593764366),(289,14899601568),(291,314470926191642825358326612016),(293,131957436235919),(294,1071953480082833553),(313,132504104681649),(320,1482918),(324,1459221259950268420),(326,1013428674756812935),(341,103366241058964),(342,7708197100478707265419444872773700),(344,118758598508697),(346,1556661),(347,1085491218409136281),(354,37728802559536495684825740673371315235551763906566),(356,130870721258093759498174490),(359,9298023808193998979227),(370,136905574195393),(371,11658900736126696767535),(375,140754603163743),(376,139100905971886),(381,139101174472878),(384,1148557009375109293),(387,12987079838376689066064),(393,9445602263832808652953),(395,140200686117036),(400,1720444882952806462),(403,1148550411634155656),(420,888879336213870784220666568769),(426,16711983257),(430,218259904036963),(431,108311694327940),(432,109411205955716),(433,116008275722372),(434,124804368744580),(438,1459212463857246212),(439,1468220762757849094),(449,1026937276964839556),(454,68628007662391953244709155911043006470),(455,13503584177088541343790),(464,1035945575865442438),(466,1062975419496824969),(482,15053020595190753755202),(484,112709740839044),(486,15089914069593136472110),(487,113809252466820),(489,29319919527907518755242016),(490,120406322233476),(491,2096708327793159494998872281430406908870143827015645691910),(492,136901815607429),(505,108313439240333),(507,138554573168781),(512,13208337187768711651407),(537,277330608654923736974124138512),(541,9335137992517053178016),(547,13245334269153927553118),(565,314473646385412919117069566022),(567,1121517267924459668),(574,6510967953698156456450646360850464),(577,990910679573102740),(579,16711876787),(581,633901773527669425848832401556),(593,123709958054101),(618,465562775817001839479646700767038520082452),(619,124826092304153396034289690),(624,9371954918370892693659),(625,9224385468831423414426),(635,262472305979671137239970709570),(649,9335065932723052249140),(666,311992929976338370547801489474),(667,311992929939422362203222278210),(706,186922681524277),(708,15436906723),(710,314474553079777614144354091056),(711,11602063184463530575497879048103633140210666250262),(720,1148557009375518910),(723,129757741613220),(726,2028411816040262799992341643018246),(734,13208620918393929523270),(736,1121523314164293729),(741,77077544414117043620905126),(745,140750441808032),(750,1387177408666705956),(751,14093884496543895789647),(752,1643872141999194156),(753,1010197459362780703868869771330),(762,13429734148748914294828),(763,13429788193594314162220),(764,13429788191944442740780),(775,1080994217999302828),(776,1135039063399170220),(777,1135037413527748780),(788,15053047628335000698926),(789,628946084029572756727665844356),(792,1085494518957334694),(798,1144046262788341934),(799,1080995317645164718),(800,1144046262788145326),(801,1144045712428351662),(805,9445746396616225054880),(822,1153060609002946765),(823,77380661380311127124451497),(825,77380144857966262831538351),(834,1896082519909613618),(869,14352134411077055889466),(874,981897982156111924),(876,15101255887),(878,940942028867007175288410374204),(883,309521885785468468857410125844),(891,1153060608667254972),(893,11363577188362718978073),(901,38387232159450403762200638),(939,63473212966840620113051787592276123692),(940,123708749963454),(941,1769950938648330244),(942,3449113),(943,1445673074249859080),(944,126033542186047456325828627),(945,1823994134176776196),(946,3318039),(947,1842008532686258180),(948,117110136324243),(949,15385147558008749203476),(950,1531332181376016466),(951,123706400833689),(952,3547445),(953,1445673074249875476),(956,3318025),(957,1720444884026400827),(959,3481873),(960,3547409),(961,1751958533056086060),(962,1769972931565568044),(963,1148544911861473446),(964,104463940657294),(965,3173137230899041058820),(966,16980549716),(967,3350807),(970,1126004373065261210),(972,3514649),(973,3547417),(974,3219739),(975,3350811),(977,72544367756494956485935258),(978,3219749),(979,3252517),(980,1319609671501783044),(982,3252519),(984,3350823),(985,1032561983153050853043941572626),(986,1801471740275482642),(987,1783483730447679532),(988,14352044320389790793794),(989,1819512527466643500),(990,1842030525603495980),(991,14499618272979467206722),(994,14794766178158820032578),(995,14942340130748496445506),(996,1878068121400131634),(998,13023964316573926596628),(999,11400650838089163833364),(1002,115154169283443240294711316),(1003,9408965499558397722784),(1004,140202833617065),(1006,3350845),(1010,1013430876867526816),(1016,3547457),(1017,3187015),(1018,3791545928077335452654124609426299489769111558),(1019,3252549),(1020,37480390189264943884836868),(1021,1130537662728151236),(1023,3219805),(1025,3252551),(1026,3318087),(1028,171563788063976120060983813478492729444449272259508810481618026502),(1029,3318097),(1030,38386973855493775927328800),(1031,3318109),(1032,125908847091925),(1033,80273342496875),(1036,92368775725188),(1039,12581147889262586806310),(1040,1896066026362781716),(1042,17181909217),(1044,314474552673922235021151223861),(1046,17114218662),(1048,122060287959253),(1050,1026900988382969956),(1051,968361891083747473),(1052,954843394345042004),(1053,17114325164),(1054,864771401797632064),(1055,15053101663283588055116),(1056,107598567378292548068548676),(1057,1134987379439861884),(1062,3514721),(1063,1143994578694602878),(1065,1080944183911415920),(1067,3416421),(1068,3449189),(1069,3481957),(1072,3121511),(1074,3449191),(1075,3481959),(1081,2271899778577775274351287710793772),(1083,1031448024491663570),(1084,2271904730338006202848682145497134),(1085,963850593599782998),(1087,118760544469073),(1091,3481969),(1092,7305671841799350550630),(1093,945889557857589533980372901967),(1095,1860053722890649650),(1096,684627416702812184),(1097,1008886589873487968),(1098,14020088513050473570349),(1099,810728206269186100),(1100,1153060604975915181),(1101,15503704236),(1102,1139534415078260870),(1103,6896247072203837819571025601413124),(1104,136354073264332),(1105,8302034753247149031569),(1107,14056927951404959334448),(1108,633901773896676373163666931885),(1113,3137877),(1114,1040456870329131143),(1124,17114169513),(1131,8276094665860639745236720700375072),(1135,1013430876867518624),(1139,15053034108739421585474),(1140,8855473082259450224692),(1147,15089828501747556081668),(1152,1148554810352263394),(1153,13208440776058035019846),(1154,1878069770868924493),(1155,2515281262251981731508037960171586),(1156,1711436585125765173),(1157,9408979025203169960124),(1158,9408974517204422500559),(1159,500916249433740747871160036878566971506754),(1160,37783433336941040001228877),(1161,131957302001805),(1162,9445818456959310536864),(1163,96768365985945),(1164,76473745654667421699965096),(1165,4612194975767178092576),(1166,18777495616067495222851165422361100332),(1167,1139536614974136489),(1171,1148550411634622633),(1178,14093884498193834369118),(1185,11400574283493642354724),(1192,8276094662233603991441755060322336),(1198,1153060605781156000),(1205,96718677692073663508422681),(1211,1747442840008957956),(1213,126035128867289459990429732),(1215,262468981064678267941168398340),(1217,15384967400829514850324),(1218,92919873962117),(1219,4612100396326377136148),(1220,307041169819187842248950251586),(1221,1153061709319749822),(1222,106115355779217),(1224,869298093987987519),(1226,136349240836228),(1228,1720444883154198590),(1230,123314603042287727034376258),(1236,8302034753247149424800),(1245,307041169819187842248950194242),(1253,122105677222655503525879852),(1260,9445746397716004733073),(1266,61147003104703472210778589161245392944),(1272,14905541226988472623148),(1274,124826092322162294972129317),(1276,15385147574503235821645),(1278,1031445275444158597),(1285,12618036870511105556559),(1286,1139548160517644476),(1287,1139548160517644349),(1288,2892057),(1289,103366241099909),(1290,1720444885033271358),(1291,1540282755446382614),(1292,8412688191692588884104),(1293,279807698323500494243930701892),(1294,28412966809682178847457288),(1295,1148536666665402575),(1296,3383639),(1297,3416445),(1298,37782916796576829731733536),(1299,37783433354953239219109968),(1300,37783433354953239219109920),(1301,37783433323428041827393568),(1302,16040476847),(1303,1153061709319864540),(1304,626472923923203971824770261056),(1305,130857387319462),(1306,14093884496544566927422),(1307,1544752266052026376),(1308,1265563178176757782),(1309,1013432525396541492),(1310,1540282755446104086),(1311,1148557009912430812),(1312,9445881522748665798861),(1313,12544348973408069525524),(1314,3383679),(1315,3137917),(1316,1144045712428294318),(1317,13614260143428863828028),(1318,309521886228302930912586989648),(1319,1157564209166024768),(1320,1157562001754161216),(1321,123709554892936),(1322,12953575596),(1323,118760209064072),(1324,13208364209916567396422),(1325,119309091897396),(1326,119309897203776),(1327,14563876948),(1328,14563311640),(1329,14563409944),(1330,140204712829121),(1331,269899643983874462136911577092),(1332,3468402264857574031380),(1333,136350247157824),(1334,1535779155818987590),(1335,3121473),(1336,1157562001888608320),(1337,12950091770787864870978),(1338,9408979022454189686972),(1339,29319919505397767626555414),(1340,38387896273767753061204000),(1341,1724931989905735712),(1342,139104932864216),(1343,140754200232149),(1344,140204713124056),(1345,140204444491992),(1346,3121461),(1347,1855536379099480096),(1348,1932097572764778528),(1349,1445708813008764960),(1350,141295700901952),(1351,272378244514564324466885181462),(1352,2089126),(1353,2089138),(1354,3416405),(1355,2892117),(1356,29319845709414273399390228),(1357,1860038328989663302),(1358,29319919527919614859722784),(1359,127008761233577),(1360,127008761372841),(1361,13208422760010325221414),(1362,17181909207),(1363,11946410048),(1364,127008090284242),(1365,1720444885033402462),(1366,3449173),(1367,1535756613347213332),(1368,136904298914002),(1369,115465033918161135642271766),(1370,945894393560867997995703713830),(1371,9003024536647971258573),(1372,7084310920612692099136),(1373,9371707185752676745312),(1374,9445881522748867313852),(1375,29319919473864323226796064),(1376,92919471218821),(1377,140202229817479),(1378,12987070831176427241489),(1379,3137857),(1380,314474553079777614144353992736),(1381,38387896273750158727315488),(1382,14496768136),(1383,309521886228302928163606331430),(1384,136354543149262),(1385,106115355779241),(1386,119309092462644),(1387,990910679573176468),(1388,1040455223679320279),(1389,4103816276144165912669568846023497614201585696),(1390,14130714927699797540944),(1391,3023207),(1392,136905640345652),(1393,136903694188596),(1394,16644120592),(1395,16376045716),(1396,262470492037476332793191841836),(1397,11946762375),(1398,869299194305052817),(1399,134153036538003),(1400,118210855846020),(1401,14130701413602044977190),(1402,1458239),(1403,1153061705292841120),(1404,1153061705292841113),(1405,12752068743),(1406,12953395335),(1407,1556627),(1408,140202229817554),(1409,14093884491596093440062),(1410,2007206),(1411,1139529467276443796),(1412,13208337187768711503919),(1413,118761014739080),(1414,105015844151461),(1415,3416373),(1416,1153060609002676412),(1417,1535760461839237140),(1418,14563876950),(1419,58491711424075266906401996520458231828),(1420,257522057164249056065618214932),(1421,118761685926023),(1422,1745043),(1423,127006949056644),(1424,103670075013913113367658534),(1425,12752117929),(1426,13429788191944442880044),(1427,38387453479834795660148768),(1428,38388006967746293205270608),(1429,9003002016999425859732),(1430,3514709),(1431,17114833145),(1432,1581234),(1433,118761685827763),(1434,1153060607593250925),(1435,92369245610068),(1436,123709555400902),(1437,3383655),(1438,7822234720708013883476),(1439,122060287959206),(1440,96718235024267886302036000),(1441,1531270607113969684),(1442,125909249728676),(1443,136901815607460),(1444,1153060608667254963),(1445,1085462629294833800),(1446,115465033918153988346724374),(1447,1085473624411127944),(1448,1433769),(1449,118761551667348),(1450,119687567288493311217205314),(1451,2150158270771006118218735340797956),(1452,9482747966750613733440),(1453,38388006873149807692054560),(1454,972870438983245957),(1455,1878034033519509524),(1456,76775054650753708889211022),(1457,1139536614974136484),(1458,9003029041896664555698),(1459,172882053839387668386208036979474164097087),(1460,3449175),(1461,1724930340168548422),(1462,1153061709319880926),(1463,31240779577655527425639675988981227375052806209540),(1464,2576175538829796645150508855050278),(1465,76171329727819428086251716),(1466,9298240007366002417800),(1467,122058542555278),(1468,1148548761762906291),(1469,1724948484660625468),(1470,37783433305411993916112928),(1471,37783433305410893599178784),(1472,76171182104325592368906373),(1473,1153061709319880894),(1474,262473514794756239832709087236),(1475,17114833121),(1476,12618144956902162448454),(1477,16980336855),(1478,16980091054),(1479,38387896215219308503482400),(1480,9408938480160461963411),(1481,1071978770998018193),(1482,27808430166941764950343700),(1483,1661881595122647120),(1484,1724931989905834064),(1485,3121495),(1486,3514711),(1487,12618144956902162473030),(1488,1148555359906676908),(1489,17181942009),(1490,38388006895679902000398401),(1491,1711437685778513980),(1492,1387199398496583700),(1493,19647332235247982129446932),(1494,12544200349122673680409),(1495,77380550699847784177729740),(1496,1544788004811014176),(1497,140754200223957),(1498,140754200461525),(1499,17181909205),(1500,122058542899360),(1501,37783433354935644885319712),(1502,37783433354935644281241632),(1503,136903761657940),(1504,14020088513050473668653),(1505,17181450416),(1506,12987016787982039646225),(1507,17181909173),(1508,3121493),(1509,140750441922748),(1510,1787965337157812228),(1511,111225344864159682825683021),(1512,1121526064957112516),(1513,1148554810150936802),(1514,12581251468754743345222),(1515,38386973855493776128655380),(1516,1153054003207970897),(1517,30830486412040401280090116),(1518,9003029041897000100018),(1519,4612100396326712680473),(1520,1121489226686472340),(1521,1085498366040080493),(1522,1040431031000555669),(1523,1441249191900200992),(1524,945879281988109298831693619220),(1525,8296352310013454361379438493581316),(1526,134153036538020),(1527,1040433780048076967),(1528,990895284665188492),(1529,3023129),(1530,58035080926042198874169369),(1531,2040021),(1532,37783433282889047305846804),(1533,37783433354950489835978772),(1534,8195039304452742415694799407947820),(1535,9297920205609078169724),(1536,14610298737421724516418),(1537,1117016417613070540),(1538,136349240860804),(1539,3023201),(1540,4612122914324849532953),(1541,9482747975546707083364),(1542,1157562001888608368),(1543,1126021967399051474),(1544,140202498285778),(1545,2531609),(1546,1824030971037630470),(1547,9372067519907589595302),(1548,11363577184513824161817),(1549,8707709976289488437393),(1550,1126004373065261234),(1551,1031448573777313925),(1552,1720444882952634419),(1553,1855536379099578400),(1554,1751936540138848260),(1555,1116998822943662096),(1556,122058542678163),(1557,106115489988768),(1558,2810165),(1559,1153061708783009985),(1560,15975263202941212065817),(1561,126034354081518715711144013),(1562,2089141),(1563,15385147574504980783196),(1564,15237452008780970213426),(1565,140204511707358),(1566,2007230),(1567,10330415389651463372805),(1568,990895282853150867),(1569,936843841591451784),(1570,7674638263316085088398),(1571,1873533183275270176),(1572,115465033918169381509677135),(1573,1144031964371361887),(1574,1126034062429560979),(1575,16712106137),(1576,140754200461465),(1577,16711876821),(1578,16711852185),(1579,1013418780964036744),(1580,990912327162527892),(1581,17181909145),(1582,14496768148),(1583,999887088206897294),(1584,19647332235247982129479712),(1585,123314344747336099095494722),(1586,14020088513050473963612),(1587,1121515615502409814),(1588,136900540309652),(1589,16711876789),(1590,309519165813126863476157464644),(1591,16711590041),(1592,314474553079800153585719427120),(1593,136903761657952),(1594,1153058410180444256),(1595,11806353092076257017881),(1596,13134568226422339821604),(1597,72544293960510362747142292),(1598,569517103277352646072343863432),(1599,7969952820925654245509),(1600,1715922041267961924),(1601,19647258394216945212899348),(1602,1441240395807178812),(1603,16711868629),(1604,13208364209916567248966),(1605,124825649627337670324174870),(1606,9445881489759759761553),(1607,140750441906321),(1608,7674638264415596716168),(1609,14093884496544566927454),(1610,1720444884026613847),(1611,1153054008711544992),(1612,20605184120177088693891282883716882498),(1613,127008962560135),(1614,16443228326),(1615,73753182891143742128226472),(1616,633897844481704544924962390160),(1617,633901773527669423098173849748),(1618,1013430327178879174),(1619,118761685827731),(1620,12953559214),(1621,140754603163873),(1622,16712106209),(1623,272378244514514778270625611783),(1624,9445746394416664912032),(1625,9335065929974743187652),(1626,1144046262788087982),(1627,314470321470415540720478142508),(1628,130857387729071),(1629,279807698323500495343442067494),(1630,1035932928931324038),(1631,16711876798),(1632,38388006967746293205008422),(1633,37363449369300309862439032042751597099441251860484),(1634,13171484235866900856880),(1635,108203546882508916916019270),(1636,9445746396616225038496),(1637,9445872500154570481824),(1638,37782769240638638900527181),(1639,9445746396066469306528),(1640,118757994471557),(1641,14020088513050473963580),(1642,1071983720075149383),(1643,16711983320),(1644,136905372737752),(1645,1153059506269577376),(1646,1153027620096704657),(1647,127006345150639),(1648,1540347076876484630),(1649,140200686010534),(1650,9445872513900143747260),(1651,124807187701924),(1652,15503605895),(1653,999903582626250897),(1654,936845490254913671),(1655,1153054011597529264),(1656,1482927),(1657,13208364209916567396390),(1658,115465624213973144286584926),(1659,9445746396616225063057),(1660,9224471039420614746259),(1661,314470019275912684102266372134),(1662,1099010815599329485),(1663,9445881516150320775340),(1664,1153061707238981804),(1665,16712081633),(1666,12987079838376621940768),(1667,314466089898014508338383159316),(1668,7464498722291024517483742903541864),(1669,140204712845505),(1670,11363649242107861958661),(1671,1139529467276443853),(1672,136354408882380),(1673,42540427933790804630471768255534235668),(1674,981897982156210240),(1675,911158024905821670478988050469),(1676,7674638256168252801157),(1677,1144034165945630846),(1678,936845490254913669),(1679,8043699247229109936261),(1680,6494033124651959435400),(1681,6494033129600768417927),(1682,12987016787981905797152),(1683,126035018141782973071532082),(1684,139104932995253),(1685,9224471041622993944754),(1686,12987070831176964505632),(1687,14020097521898996146236),(1688,940910600596194861120471334972),(1689,1085493417432424617),(1690,140204713058535),(1691,208915598762076),(1692,118761685901510),(1693,1711436584052031547),(1694,1117007068609527953),(1695,945882908765622169971961856047),(1696,15503605929),(1697,2535581007852476998544656895000622),(1698,3099395315889445421062),(1699,134153036538004),(1700,14899929301),(1701,1148557009375576286),(1702,140754603188446),(1703,114859759342597481028755488),(1704,1711436584052072507),(1705,1004420927289540672),(1706,13208337187768711176199),(1707,6896281739058667973788143892611076),(1708,886471457437845056170932953120),(1709,139101174407316),(1710,1459212464192790532),(1711,1135029716073300092),(1712,13134568226422474448964),(1713,210015244607582),(1714,519972560299795235629690440237428496515116),(1715,14020088513049668362285),(1716,130857387704535),(1717,1085476375001964680),(1718,115465402853049207104331808),(1719,11806488233050628382752),(1720,108312969494662),(1721,1026940575633997924),(1722,1391629878721429524),(1723,115465402853036562720612384),(1724,1720513058311233630),(1725,1720444884026376251),(1726,66800826171964430826479758),(1727,981902929958592644),(1728,9445746396616224669841),(1729,132506655146159),(1730,981902380337037398),(1731,1801509124409081902),(1732,1013431426019229760),(1733,1711471770773463132),(1734,1148548762098712766),(1735,122060220833990),(1736,76473561164703736517722281),(1737,1148550411030372524),(1738,2535581006341135292622127065735221),(1739,9445818456959444811936),(1740,1720506457818873950),(1741,886432171481282662989499785254),(1742,633901773675301928532467826876),(1743,136355616866513),(1744,7708157486397782161131526119137362),(1745,1585320401323024416),(1746,623995533130296754880224985224),(1747,38388006895683750760775712),(1748,122408425186410819356295234),(1749,119688342092277903713206338),(1750,1878047779361161236),(1751,1004420928631717972),(1752,140754603163870),(1753,28412966877236173258014740),(1754,12987070831177568526368),(1755,314474552489441282384118153236),(1756,17614238568164834107961725334996574212),(1757,29319919473846178935898120),(1758,1040453574143295654),(1759,1080983771162443888),(1760,118761014304901),(1761,1711436585126035547),(1762,972891882010058887),(1763,8412688191692588777604),(1764,118761216065669),(1765,8412688191693260423366),(1766,73752444949314404689027219),(1767,29319919527918515347783700),(1768,77380661420845722727334094),(1769,981901280825409620),(1770,9445881521099398430892),(1771,15503605935),(1772,7748506940007999354957400151801950),(1773,1148554810553671896),(1774,16980582625),(1775,7261894951168312449307894763348000),(1776,11806479192864883843104),(1777,1468220762757849127),(1778,9445818456959444811989),(1779,11806208974138261053457),(1780,97868280332457),(1781,1148550411634622662),(1782,12544240884268098854917),(1783,14020088513050138124341),(1784,1153058408234393753),(1785,136905372664001),(1786,9445746397715736682656),(1787,1153045214162182304),(1788,1711436585125814331),(1789,1153061708446941353),(1790,6896266878942124250284575321800708),(1791,1148554810553540824),(1792,1035950524204638342),(1793,756688859836784772),(1794,127008090284179),(1795,76473782561672966145056988),(1796,7969750136399884132498),(1797,1144046262788145329),(1798,1927610466885681214),(1799,1148554810553467073),(1800,29319919527919614859411478),(1801,855780147206504593),(1802,139104932790465),(1803,161631296610313),(1804,139104932995288),(1805,118761685827750),(1806,896308694622478468),(1807,140204444623064),(1808,111225344855152483302244369),(1809,950343643813716100),(1810,279807093712985204192258031633),(1811,1661881594988331040),(1812,515039277813558408573271261320),(1813,118761685311583),(1814,309514329740872988338164072470),(1815,76473782561666368001245357),(1816,4605276765716465124106420426129301742576713772),(1817,869299193298362528),(1818,92369245610118),(1819,1121527164602957921),(1820,1458351),(1821,140204444647665),(1822,1121526065091354820),(1823,30225949706249592599814150),(1824,99517077823622),(1825,14130701413602044952614),(1826,16980582641),(1827,1080995317645303982),(1828,1121527164602982497),(1829,12544200348022960726041),(1830,98967992909876),(1831,16980582593),(1832,139104932995301),(1833,1121523315238371524),(1834,314473646385435442613838397520),(1835,12617996332616565071891),(1836,16712106199),(1837,140754602934465),(1838,869299194305134737),(1839,9445746396616225063105),(1840,1616862093402554430),(1841,267426484283635822124312592404),(1842,13134590746619634556964),(1843,9445818456959444779168),(1844,9224493560170953719986),(1845,9003002018649834406021),(1846,9187469459386929922181),(1847,1950076232515371028),(1848,140204377366732),(1849,25692699239116721896177684),(1850,1153061708514443439),(1851,628946084029563755025969496224),(1852,120960776315013),(1853,8302034753247350751377),(1854,8302034753247350358161),(1855,130857387704527),(1856,140203236540623),(1857,9445881521099398504670),(1858,92919739654279),(1859,9445881516150522241214),(1860,1031443076219551892),(1861,1067452079008948356),(1862,118760209064084),(1863,1040450275608395912),(1864,1153061708514320574),(1865,127008962683044),(1866,129757741752484),(1867,140204713058479),(1868,1482924),(1869,118761685926095),(1870,136904097587413),(1871,36875853429412795251048468),(1872,92919001415825),(1873,1148557009912316094),(1874,12544781312374891642900),(1875,9002984002601856114836),(1876,140204444623077),(1877,136904298733721),(1878,118761685950599),(1879,16711868597),(1880,9150670520990007853072),(1881,1121530463808921815),(1882,140754200338648),(1883,1153045214564942040),(1884,73752592523266994566897812),(1885,9445746396616225063119),(1886,15385134050510213890067),(1887,1387190604416909365),(1888,12987016787982039588881),(1889,69218124462923470450401416),(1890,1085486271345229960),(1891,118760477499525),(1892,15101255815),(1893,8302034753247350726816),(1894,1031445275444158612),(1895,9003002018649833898131),(1896,3791296842547965798877896812522907600360095748),(1897,1031443076219043987),(1898,1099005318040944804),(1899,8302025743848535875744),(1900,1013431976714764496),(1901,1135039063399170237),(1902,1121517267924459673),(1903,140754200461527),(1904,15680241429891399680048),(1905,4612122914324513988628),(1906,38387453493361538668937248),(1907,8892253978219376681096),(1908,1153061708514320560),(1909,104466155307150),(1910,1031443076219535558),(1911,129757741613093),(1912,14698610903),(1913,16711983329),(1914,122060489294039),(1915,8449559153044570308740),(1916,1085491219751534728),(1917,127004935749768),(1918,118757994471559),(1919,118761685328007),(1920,1950094376806252576),(1921,123709554892948),(1922,123709890871443),(1923,16980582616),(1924,136903627620505),(1925,77380587593334832286630057),(1926,16980582553),(1927,8818579613909079687364),(1928,1148555359436914863),(1929,1148550411634393254),(1930,38388006945224996063715360),(1931,87971198992517),(1932,2102685659033618265379828087736772332852401854605357645830),(1933,127008962560169),(1934,38388006954232195318513696),(1935,38388006954232195318456352),(1936,1139543212715376833),(1937,981897982155882520),(1938,123709689569415),(1939,1153061709319880876),(1940,7969889740290744451206),(1941,77380587633871626241040558),(1942,779215655408902277),(1943,1468229559052197894),(1944,7748752081750438496603893685411872),(1945,74961075454363176883257360),(1946,17181450409),(1947,38387896219722907459764274),(1948,1540340480276619286),(1949,247614304797877565876598923268),(1950,16711950517),(1951,9408911456363406213310),(1952,16711950529),(1953,14093884498193632993367),(1954,140204444229813),(1955,137451705696443),(1956,9150346256868162306194),(1957,4612122914324849532948),(1958,1031445275242807444),(1959,134706148204710),(1960,792728653515522181),(1961,1067471872701530248),(1962,9003042556543770403012),(1963,92919471218836),(1964,2007233),(1965,12987016787981436035104),(1966,140754200461537),(1967,118760409800775),(1968,118752692199493),(1969,1148557009912447198),(1970,9335178535360133865660),(1971,1581222),(1972,1148544911525953705),(1973,314473646385412920766806753312),(1974,14020088513049064382509),(1975,2576128491667288936085707345477676),(1976,11363649248705133256724),(1977,1022438075987951764),(1978,1585320401457225760),(1979,1116976830227726468),(1980,96768365756551),(1981,96768365895815),(1982,136349710721158),(1983,8276094660117651752209828521984032),(1984,12876304794493026664514),(1985,262463237744553761983627837444),(1986,152464114477142015958780054190553332850734),(1987,15973802150),(1988,130857387729065),(1989,628946386445504106124769886382),(1990,1139514621721723049),(1991,208924121587804),(1992,1085498366040055973),(1993,38387564200851427920691238),(1994,2435051291319650533380),(1995,115457101669565911605338145),(1996,419242000432821672316397788856850294317062),(1997,3910970977696532979718),(1998,14093884489945752133694),(1999,1139541013222080686),(2000,29319808824936074953621524),(2001,14093884489946423287870),(2002,972870438983245959),(2003,9150557930998920847506),(2004,1008926177124515936),(2005,262470492037476332790507159556),(2006,16980025497),(2007,1139532215585275928),(2008,122060287959187),(2009,96768366002309),(2010,1067474069577007252),(2011,12752093353),(2012,8117526774614708363397),(2013,17114341554),(2014,262474119257666047147430658054),(2015,15100879001),(2016,127008761233543),(2017,14093884498193834369086),(2018,136353267941531),(2019,972891881876037777),(2020,12953469100),(2021,227056332455986),(2022,1031445275242807317),(2023,136900540367001),(2024,13577312604388730724423),(2025,831924723608170158330090889241),(2026,101552757571491348361781273),(2027,1711436585126027349),(2028,972895731106242695),(2029,14093884491595489198127),(2030,18777597050402363529304283675741339692),(2031,8032705744873831698113613118668866),(2032,891803995416363143),(2033,12986944728737727963168),(2034,119688268305299409180672066),(2035,1139543212245418148),(2036,1153061709118423233),(2037,3136185196506557620230),(2038,12987016787982039916561),(2039,311992929976338370547667230786),(2040,58035117751989548841205824),(2041,15100747921),(2042,1035947774888738918),(2043,1153061708514443436),(2044,7121298992049941643419),(2045,7121289983751175274651),(2046,119860593524904),(2047,6494042131851214160008),(2048,140752589430953),(2049,16980025365),(2050,108209708009455645025157143),(2051,7231862348606625349765),(2052,14020088505352482988085),(2053,12617964804666367746055),(2054,114859316620739711664037924),(2055,1139536611954204808),(2056,122105418783588687846744110),(2057,14905446628856040955950),(2058,8264952076524132671509),(2059,8855513628952902312103),(2060,9408979020804787773621),(2061,1878099459092267090),(2062,13134550211474074664996),(2063,15237582630763826569278),(2064,8855247886883912065045),(2065,8412526029114077519893),(2066,42041906573286160531337529889851080849),(2067,127006882029734),(2068,311998672742916423160309596226),(2069,77078245453455433774997664),(2070,10330320810210796642311),(2071,132503634845865),(2072,9335043388883304874129),(2073,1139536611954204825),(2074,14056991010046415265854),(2075,1564844),(2076,59485062437012385352385426023935688708),(2077,14496899225),(2078,139103321989289),(2079,17114120243),(2080,1126034609769251003),(2081,871567822036789920335749955648),(2082,1098981675319533737),(2083,891808944829300871),(2084,9335074939369866657940),(2085,1067465824917815432),(2086,815235105438089240),(2087,1932095923027591238),(2088,56494218272293881969218881507607855110),(2089,8265033150663676952672),(2090,15235268774),(2091,382845004546236437),(2092,11806425149670295044143),(2093,15503532179),(2094,17614319690375003757757909580850020358),(2095,17175866822351754691646702514962390644465083409642353309417478),(2096,15503630505),(2097,15503769769),(2098,8701468188776658409987367395074069),(2099,127006345150633),(2100,8191223666820760543392),(2101,102266125492391),(2102,2150175607069896720337864199553028),(2103,8412688191693192757380),(2104,15089819494548301324294),(2105,14093884496544566591535),(2106,9372026980363983503529),(2107,1012738318503120918144163717124),(2108,67133762608537995128238390456628027445),(2109,122057469034656),(2110,140753663172777),(2111,111225861386506744799559727),(2112,3910998008641085620268),(2113,8412526042313049579686),(2114,12819243173),(2115,11342651527),(2116,262470492037476332792386478086),(2117,161632437460998),(2118,8302039249149590962200),(2119,106115557105833),(2120,12148088997),(2121,3023169),(2122,1121520014353891380),(2123,111225344864161882049978405),(2124,1261083213888143380),(2125,76775645023140105271230630),(2126,17114800353),(2127,136904298406036),(2128,8438495061204280295303905735229444),(2129,114362497957957),(2130,76171182104294251924881541),(2131,13023910283276955811888),(2132,11946811558),(2133,34155954870289456265691158),(2134,139654084747433),(2135,309514329408786528776199782420),(2136,1135006621899997308),(2137,9482747976646218530880),(2138,9408956502806651158732),(2139,631424987049845819162869784751),(2140,1153060607929073880),(2141,1139547610023706840),(2142,136905372737689),(2143,1116985627528806532),(2144,9408956501706602660044),(2145,132506520756388),(2146,1148554259522642124),(2147,9150557952441813450884),(2148,8458066893528130193255825274339381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2671181,get4 s2671181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2671181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x288c15485991bdd 0xb7c419882b0ee2 0x285c66185e2a197 0x163c1b3836b2196) (w 0x34c5ef86e709d6 0x264c22a846d11f6 0x3efc360808305be 0x43362f18b6e9987)) (q (w 0x2c6427581a711ee 0x23ec0698bdf0dce 0x20ac4318d551f7e 0xb7c4c984552192) (w 0x160c50386c10106 0x432c27590cca193 0x34c5ef80fb11ee 0xdac1b482b711f6))) (q (q (w 0x115466190c906ce 0x281c36089930106 0x14c401f8fbc856f 0x20ac0858a17092a) (w 0x3eca661c4550f26 0x350458f8291205e 0xadc4f481d120c6 0x3ece39889dd056f)) (q (w 0x1469fc30d1a7d 0x1dc41548f71034e 0x260c3f488b7104e 0x3f44814506388ee) (w 0x28844438495142e 0x40a615187cb0fa2 0xa8c864c2831525 0x1dc47df88fb01a6)))) (q (q (q (w 0x40aa866c2df1162 0x1afc197854902f6 0x179c04190cd1bde 0x3f4429a502b93fe) (w 0x28844438495142e 0x14d622a88a5115a 0x14d46f7867d2051 0x13cc06982df08aa)) (q (w 0x40a60418bdf09d6 0x94c1e286210cad 0x69c0d1800511ee 0x22b43ea8771110e) (w 0x1d32310c0fb1162 0x28144ee8fb32056 0x3e944294fb38666 0x5d45ae909f01b2))) (q (q (w 0x63455d4fa5898a 0x40ae129907e9577 0x3dbc57483890921 0xa8c142902b000a) (w 0x13ac0d38abb0713 0x261c37387d51ee2 0x2884443909f018e 0x22c445288ad0ee2)) (q (w 0x11547d285e719a6 0x3b404182df0ab6 0x1b0455d4f6f8202 0x330a55dc55b1ede) (w 0x1b0437389830b1e 0x42622c7c4eb08aa 0xe143e983b90f32 0x432c2cc84950552))))) (q (q (q (q (w 0x2f7c22a858f06ce 0x2dba7b7c2df0d82 0xc245f5870b11ce 0x32b48568c3d13ce) (w 0x1d0c501898f08aa 0x418c1b590cb0e5a 0x1b9c7b780f901f6 0x13045ef84eb08aa)) (q (w 0x263c3968a030d82 0x239e3a1808305be 0x330c50b8beb0bc5 0x18947ce45e388aa) (w 0x141e289e70612 0x3ec47b90ad0576 0xa8c14182870bc6 0x68c3b88a21148a))) (q (q (w 0x22c44528a23034e 0x13ac47386e30faa 0x23e43608bdf0dce 0x1154810898f1406) (w 0xb7c3a1872d052e 0x42b447945e38106 0x22ac42c85e71cca 0x239e47f86c119a6)) (q (w 0x223c54f858311e5 0x239c35d829d0d12 0x288422a8495070a 0x239e0698cd3114a) (w 0x42b4021890311e5 0x239c06988ff1fd6 0x229459d80d314c6 0x239e04182df19a6)))) (q (q (q (w 0xe2447f86210a69 0x11dc7b884eb06d6 0x16144738bfb0dce 0x1dc45108aad110e) (w 0x22c445288ab115a 0x179c16f845519a6 0x3f4480245358106 0x42b47f287ab13da)) (q (w 0x2f343ad8b3b110e 0x3ec3e587d106d6 0x40a41518e6301f2 0x266c47f80d317be) (w 0x14d433e86790d82 0x115455d85e30bce 0xb7c3a1872d0ab6 0xe1424845358106))) (q (q (w 0x427c06c8bfe8bc7 0x239e0c684c50232 0x74454f8dd72135 0xef420683a09577) (w 0x2bcc51a4bff8772 0x30f415e83090386 0x2aec4f586170d1a 0x280465686890d1a)) (q (w 0x2bce3968a090e86 0x2072661c1d1182d 0x27d623b8b1913ea 0x2bce7d9853515e5) (w 0x2a3e2988387151d 0x2a54619898908e9 0x70c3858cf310c6 0x27ac15e83090c2e)))))) (q (q (q (q (q (w 0x32b4856868d187a 0x156c22a8af30d8e 0x23f40698a09132e 0x1cb43a18a0111ce) (w 0x14d60418fb30a6a 0x36452980611069 0x13140c68b5d022a 0x2ba43b886fa91cf)) (q (w 0x1c2c1038253117e 0xc2481b858d1f86 0x13ac27982df08aa 0x275461e870b97be) (w 0x32b4344868d1576 0x23c43a189db1302 0x20c39689e111ce 0x330c3468d4091cf))) (q (q (w 0x14d447389de9303 0x88c7a445359f66 0x3a140d890368447 0x364072899515f6) (w 0x6342b9856d0446 0x3e9c06c8f0281cb 0x169a072c18d01ca 0x6dc1bd81eb0cce)) (q (w 0xebc5a5422380de 0x41ec2b9cd330362 0x239e0bd856d0486 0xecc0328b1f0741) (w 0x151c45083731df2 0x88c47385770a7a 0x2f7c272817b0896 0x1bf43a680e511f6)))) (q (q (q (w 0x14d41998083091a 0x92c5bc40e5940a 0x59412587208447 0x2a4c111816491cf) (w 0xcbc2a4817b0447 0x7444c28b1e95e7 0x23240d88af31e36 0x14d40728a070e62)) (q (w 0x261622088a081cb 0x285a51eca3d0545 0x1352579c4951fde 0x1f4c5108799165a) (w 0x2f246f74b198f96 0x16941b385e508ee 0x1e4c0854b1f8b52 0x2d2e013801d1306))) (q (q (w 0x1f1a5bcd0371f6d 0x22c449a90790a62 0x2c3c3b88a450fd2 0x9c4c14bc98f96) (w 0x16dc7f28863179a 0x14d2661c48f0a62 0x3e6a072c0e51de6 0x11a46cf4535861a)) (q (w 0x1c3c389869b1f22 0x6bc4ca82930576 0xc9c7bd81eb0b12 0x1ac4464826f00ee) (w 0x1d543a7829708da 0x281460488fb0666 0x1c3e07289cf0106 0x232413781b1122d))))) (q (q (q (q (w 0x302447d870f122f 0x28143aa89cf0e9e 0x1c3e07283330106 0x14ac5d38b9b142d) (w 0x131c81d474f89de 0x22ac7f588209737 0x11545d28ba70086 0x207a410c4ef05be)) (q (w 0x31c4c3481f8386 0x1d3e410874e9df3 0x28ca410cb9b0e1d 0x7446a082bf0e26) (w 0x38960b88e249e07 0x81c65b8e6119e5 0xaec0e18309206e 0x3a7c1418285057a))) (q (q (w 0x260436089c70b06 0x39864be82df13a6 0x2cec5b7848f2071 0x271c3e5836b1442) (w 0x19e40e882a31cc6 0x18846698a910cfa 0x179c81480f901f6 0x398437e872b139a)) (q (w 0x13ac279897d08aa 0x39438782df17be 0x40544e288ef0106 0x208404180e5052e) (w 0x3dbe16f874e9cc7 0x23cc7d2c19f1cc9 0x1d41368f0303d6 0x389445588c110b2)))) (q (q (q (w 0x232447c85e72012 0x13bc7b788ff0e56 0x3f7a7d3c0831812 0x3e9c4784fb3933a) (w 0x20c4108e631812 0x28841eb4e638e1e 0x43c3c98791152a 0x3e8427681a500a6)) (q (w 0x14ac6d980fb08aa 0xf5e0b7808301a6 0x14ac4f58fa79b9e 0x265c22a8a091302) (w 0x5bc04180d313be 0x398c4e8882111fa 0x21aa7efc70f01ca 0x6467988f71cde))) (q (q (w 0xa4c39088430c2a 0x2a4c57d81c30d26 0x14a4631832f1522 0x20c06989970a46) (w 0x1bc78c8b6e9cdf 0x2bec14988430032 0x36cc07d832f1526 0x3e844cb84ed1cde)) (q (w 0x5bc041845501a6 0x123c2dd4e6f8b06 0x211c54885650386 0x11d440e8a951676) (w 0x27ac2c18e6f172a 0x277c22a8fdf1e06 0x23f40b7808301a6 0x39473189d11042))))))) (q (q (q (q (q (q (w 0x1d442b98b789cc7 0x15ce34f86bb0666 0xd9c15e881f08ed 0x16942d386970b02) (w 0x16a41bd8892903f 0x2a4c57d86970526 0x15cc46481b1065e 0x3943878e630d3e)) (q (w 0x3c660ba8ac09cdf 0xa4c2d4837b1121 0xcbc5498afb0d2e 0x208447f88c90362) (w 0x39bc604869f1ede 0x2086041870f1cc6 0x210a737cb190545 0x1a5c14985a906f6))) (q (q (w 0x6c41978a9315f6 0x398c34f85731192 0x39607288210e1e 0x15ce135834720d1) (w 0x532387c61d15d1 0xd1e13583471ff6 0x208627984eb15d1 0x57413b85470095)) (q (w 0x32a47fc834b02c2 0x64c18d8f671646 0x70c5b84e6392de 0x1a3461e82bd0612) (w 0x185c7798cad12ca 0x1d1c4b6872d12e6 0x1cb44c089670e86 0x2dc60728e630e8e)))) (q (q (q (w 0x38ce18d8e3316f1 0x2dc44b18e6382f2 0x29445024b7181ca 0x26425b8c0e516e2) (w 0x26463728a1505aa 0x3be4107c2d5041d 0x13bc2ad817f1e92 0x3eec1498733140a)) (q (w 0x22bc4c84ef991f6 0x11d440e8b2d148a 0x1b0422a8f57018e 0x1d2c29582790316) (w 0x2814277855b140e 0x83e10789869323 0x1b0c5e687671f65 0x31b46668c6506d6))) (q (q (w 0x26427a4c4ef08aa 0x20c5b888fb1df2 0xd2a4c8c0e512de 0x36d418482d502d2) (w 0x14ac50a82790dca 0x156c503874b0d82 0x211c40e8a4512de 0x11d459688af152a)) (q (w 0x115450284ef01a6 0x34c2ad820e9df3 0x3be43998a0509de 0x25bc0418b711322) (w 0x17842fa420f81ca 0x17d65cd88e48bc3 0x1854211826f0ce1 0x211c7a1856316f2))))) (q (q (q (q (w 0x207454a85e5148a 0x17d4069847517f6 0x1d444b986c10a56 0x83c2ad808308aa) (w 0x2dc4072897109de 0x3942fa820e9323 0x8ac208863e8beb 0xedc68487bd0e42)) (q (w 0xf1435f86c505c6 0x333463286e906ce 0x2e6e03785e718da 0x1bc5cd8da512c9) (w 0x12542918525070a 0x1cac4b6895b142e 0x2cb44578823110e 0x42cc5058697187a))) (q (q (w 0x207451086fd1e06 0x2a4c149883d035e 0x34c23a832f15f6 0x25c4277808308aa) (w 0x39446485f516e2 0x36925cdc991041e 0x259435d85a9075e 0x2e6c07c80fb1e92)) (q (w 0x1a5c149883d035e 0xcbc5498c3d15f6 0x1cac4b6895b1192 0x2cb4457820f1322) (w 0x34c23a8a95108e 0x25c4277808308aa 0x39607285f516e2 0x2fea107c17f1c65)))) (q (q (q (w 0x11543608f430c8e 0x2914423856309de 0x115423a881d152a 0x15aa2fac52b09de) (w 0x33d24c8c16d085e 0x20bc5ce8867117a 0x39673180e496e3 0x2e6e47d8fbf139d)) (q (w 0x37ea194c3291771 0x281a5dcc8c903f2 0x367a3a7c2df0e9e 0x265433b82931722) (w 0x7ac7bd81af0442 0xc9c13786b10b12 0x1dc23688c9122e 0x2ee404180e5052e))) (q (q (w 0x39447d8b9b0e9e 0xc9e0418a0512de 0x33bc81b81dd057d 0xdcc86185fd1a66) (w 0x151c45082b713ba 0x13940bd8d970a7a 0xe220eec08317be 0x432c3b888870346)) (q (w 0x163c45888ad0faa 0xb7c22a85e719a6 0x13ac27986c101a6 0x18843ea8b4b17be) (w 0x34c16f85e719a6 0x2f7c27584f30d82 0x7448549074856f 0x70c6578bcc8713)))))) (q (q (q (q (q (w 0x1c2c54782c11fca 0xa1c1c489e90c2e 0xa8c5a582830d02 0xb7c4c98b190552) (w 0x281c0418bdf01a6 0x163e4ee89ff08aa 0xa4c58f81b71329 0x161c1c4839b0d1a)) (q (w 0x188650386c11e36 0x330c0e18e431925 0xa8c14186810582 0x185c3858bc90552) (w 0x3e407d862113d2 0x34c16f89930b1e 0x13ac27984550d82 0x27fc0418a0717be))) (q (q (w 0x7744ff82b713ba 0x7760418993140e 0x110445086d31955 0x15240bd857b086a) (w 0x273c0ee8bdf09ca 0x25bc1938a0501ca 0x25bc1938c090106 0x158a0eeca050106)) (q (w 0x1dba15bc475152e 0x65647d89cf032a 0x17d4063818b1ead 0xc4a193c8fb140e) (w 0xc9c57c817f211e 0x23ec83e89ff032a 0x6560ee8a0501ca 0x41f2193c4430ced)))) (q (q (q (w 0x40022c7c1dd01ca 0x174a310c1dd01ca 0x264446d82770306 0x13bc23a8a95108e) (w 0x163c4ff8621139e 0x11540ee819501a6 0x65650280e50106 0x20920eec75f067d)) (q (w 0x3c8a2c7c19501ca 0x15f42bf853d0a2a 0x1ac62608e668c43 0x3ada385c69f0d6d) (w 0x1a34549474f8a92 0x298c7b788ff0edf 0x20c35e8c5b0d6e 0x23923eac19501ca))) (q (q (w 0x3940ca87d518b6 0x2f7c2758e608fab 0x11544e986c10dce 0x20c60482df01a6) (w 0x3940ca86b70ede 0x1c2c0418c09138a 0x158a464c0e5032a 0x14ac7a18bfb17b2)) (q (w 0x245e27784550d82 0x25b257cc76f12e5 0x2be4360891718ca 0x291438589650d6e) (w 0x22bc54a8847103a 0x258c2778475165a 0x1f5406988c908aa 0x163c0ca80e50106))))) (q (q (q (q (w 0x39462d88fc8fab 0x3e9a464c7d5032a 0x20c06984550a56 0x1dbc504891782de) (w 0x23244cb858f13a2 0x1f5407286b712e2 0x42140f4458f832a 0x2a7c15c83ab1df6)) (q (w 0x163c4f581d11193 0x1af435b86890d1a 0x163e0ca87d501ca 0x1f542c7870b13bd) (w 0x2d520cac19501ca 0x724723458f8f5a 0x1a1c6718fe9185e 0xeac0f447d58d1a))) (q (q (w 0x1f5258fc1d1153e 0x39479a47d59ed2 0x1a343ea40e5832a 0xe1c7d541958d6e) (w 0x92415f47d58716 0x2e460e88f8920ea 0x2b0406c90871329 0x42225cdc1751eae)) (q (w 0x2a3c64a838b0466 0x30cc4818b03156a 0x20ac22a85830c2e 0x2e7445e882f10ce) (w 0x10bc32d4bb9942e 0x247a636c8811793 0x1a9437c8d910d1e 0x37f40138476995f)))) (q (q (q (w 0x330e5878a95054a 0xf2c2858089068d 0x3fec3c4841d0ab2 0x9ac13b83450ae6) (w 0x62c56082fd1d86 0x2d52044c6fd091a 0x11545878c331012 0x14a407286db0106)) (q (w 0x5c412d8340868f 0xc2768b848ae7 0x2a54661847708ea 0x2b065cd88fa9013) (w 0x6aa619c0910165 0x333615182a505ba 0x2a5423b8c9908e9 0x34261b4905c9933))) (q (q (w 0x34ce13682610409 0x10bc0b88a8b0ae5 0x36960cd8e289517 0xcdc3de8fa112a1) (w 0x273a6fdc45505ba 0x25bc54687410a56 0x2f43ad4e298db6 0x343402c87770f3a)) (q (w 0x39cc41382d70ee2 0xdac5ab40bd88ee 0x42c0b580bd06d2 0x34c64c87930212) (w 0x19f44fa9062817b 0xa1c68489f58d02 0x1edc2f4902a96af 0x34343b38bcd078a)))))))) (q (q (q (q (q (q (q (w 0x209c16e82d70ee2 0x342668484771ce6 0x326405e888301f2 0x39436d845516ae) (w 0x42a05ec08301a6 0x3ec3c9882b2016 0x115405e8c991c67 0x38a406989930db6)) (q (w 0x1cf44ff80831582 0x1c9c503852f0a62 0x1dda721c0e5139e 0x7402c81ab0f4a) (w 0x1dde084810b02d6 0x11dc23a80030ff1 0x1ddc3c98a951986 0x11541518c1905ba))) (q (q (w 0x5823bbc0d31632 0xdcc1848b931f8a 0x66c1db8a350c7a 0x236c78d844d13d2) (w 0x12540b58053070a 0x288452281090216 0x281c413881d0f36 0x11d23d2c17b13fe)) (q (w 0x391e23b87f99376 0x1ddc3d2c67d0f4a 0x34c4c986db08aa 0x20c5608e290a46) (w 0x281c29785310e7a 0x277407289cf0e4e 0x9b460d4e619c86 0x11340cd907b0c12)))) (q (q (q (w 0x306e0bd88db15ca 0x15c733c76313e1 0x96c08783411d87 0x30640cf8c1b02d6) (w 0x209c16a82dd0ee2 0x34c4c984771ce6 0xa8c2d68c189ce7 0x2cb43fc45ad81a6)) (q (w 0x1e4c73985ad0fa6 0x1b6c22a8cc30fd2 0x38a429180d31326 0x14c439e89ff0106) (w 0x273c3938a070a5e 0x3e472189dd01ca 0x2e323fccac11cc2 0x2b9460d844d0336))) (q (q (w 0x74087816b11b6 0x391a60dc17b033e 0x16dc4318e73952a 0x1a041c489e90c2e) (w 0x398424787f90506 0x34c4c986db08aa 0x1cf44ff80831582 0x1c9c503852f0a62)) (q (w 0x390c4ee80e5139e 0x1fe47398e328ff3 0x1c9c50385310a5e 0x264c36d8455139e) (w 0x20c56080e501a6 0xa8c16b81208ff3 0xdac3b382870ec2 0x2c3c54a879f08ee))))) (q (q (q (q (w 0x4245ca879318c6 0x4860b780d31326 0x211c6868f5b20d9 0x390e4138a950ee2) (w 0x11dc23a836b1b71 0x7444f44e6188aa 0xa0c52c8ef9905a 0x398440e8e431676)) (q (w 0x123c19787210c2a 0x264c22a812101f2 0x14a4041852301a6 0x38a4560816f0a4a) (w 0x281c39289ff0d9a 0x48607287f90a56 0x2ba47a4c2530cb9 0xa8c60c82d70b32))) (q (q (w 0x2b6a7b4c0d31ee2 0x94c54f8b8d0d12 0x2ba44f483850456 0x3da41428beb092a) (w 0x221c4288f7108ee 0x318c5878a951442 0x1e5c3cd84ed0aba 0x4245ca87930f22)) (q (w 0x484003800101f6 0x20c069899308aa 0x2b040b785250a52 0x1c944ff86cd1c52) (w 0x3943fc852b140e 0x3dbe30a8c3a8243 0x13b42ae8887121e 0x11540848b950f2e)))) (q (q (q (w 0x148c06989930db6 0x5bc29285290106 0x27fc3668e291582 0x1fe42958a070e4a) (w 0x209a7bdc12101ca 0x2f3423a801d1862 0x3d6c4878b550aba 0x1e4c4238883021e)) (q (w 0x39436d84551012 0x1494294808301a6 0x3ec61d86152192 0x27fc0908f7b01f2) (w 0x5bc50386cd0e4a 0x148c71487f90a56 0x486560899301ca 0x13ec30e880f17f9))) (q (q (w 0x10c468b44fb9376 0xcdc19c880b0552 0xf0c363870713e2 0x3dc423b836909f6) (w 0x1dc454a8887117a 0x20ac4178b9d02d6 0x285c5348db31066 0x34c07286db08aa)) (q (w 0x220c68443398106 0x20fa3fccb571932 0x11dc23a836b11ee 0x196a404c0d308aa) (w 0xa8c4458f9d066a 0x1dc45108a45110e 0x2024413881d1046 0x3ec3fc861d077e)))))) (q (q (q (q (q (w 0x1b6c069833901f2 0x202622a808301ca 0x101c0e382530471 0x12445b787bb13e2) (w 0x1dc45b487ab1ee2 0x22fc45c875b0ec6 0xa144fa870306d6 0xefc30e88090cfa)) (q (w 0x39436d84550ff2 0x3ec07c808301a6 0x27c479b41c78672 0x1d8c23a8f710fea) (w 0x124211cc47706d6 0x8e43e58a21071a 0x11d41b588f7100e 0x3e4069845508ee))) (q (q (w 0x1c1a11cc6c701f6 0x29147b88d0d1cce 0x8e4413881d0ee2 0x1b1c07d80f901a6) (w 0x2c9c7e982468473 0x1eec4f882530c3e 0x68c2f58942871b 0x1d8c40d838d1ee2)) (q (w 0xa144fa836b11ee 0xf0c1e082390d02 0xce407c80fb038e 0x71e04180d308aa) (w 0x13ec30e82dd17d1 0x22f423b83e31376 0x2c644158b9d152a 0x34c22a8a1714d2)))) (q (q (q (w 0x2c0c29a8ab48473 0x12441c28f1b13d2 0x20745108b3b148a 0xa8c23b82dd05ae) (w 0x20c06984550b5a 0x1cf44ff81c713ba 0x1c9c503874112de 0x264c09080e5139e)) (q (w 0xce656080fb01f2 0x3c6c4dd838713d1 0x124423b8475070a 0x1f2c3e98a21165a) (w 0x2774069899308aa 0xe1c73988b6871b 0xe244f4846b1926 0xe3419c82830cfa))) (q (q (w 0x34c36d84550472 0x27fc0e389dd0106 0x281c3a0896f0e7a 0x48407289cf0e4e) (w 0x27a219cc9931582 0x325464986151f12 0x2b9462b43c38d8e 0x38fc087816b11b6)) (q (w 0xd9c07c80fb070a 0x2da423b84d50922 0x22dc45c879b152a 0xce41e083c3117e) (w 0x25bc4ff81c713ba 0x1c9c3a0873d140e 0x264c0728455139e 0x4840418ac101a6))))) (q (q (q (q (w 0x34346dc85648673 0x209c54a8771108e 0x101e0b780d31cc2 0x189c26ac251164d) (w 0xb5c0cf87bb1d62 0x3dc41518c1913e2 0xe1458b45ad81a6 0x28843cc884d173e)) (q (w 0x7442d687cb0fa6 0xdac3b183d713d2 0x115423b847506ce 0x12342ad84c90db6) (w 0x3e4503846d0202 0x1c946d9840701f6 0xce4069816f01ca 0x20c4c98ac10242))) (q (q (w 0x211c7f18b9e87af 0xf5c40e8a951442 0x36cc5038993080e 0x5bc09080e50e4a) (w 0x20c56080d30672 0x167414c833e87af 0x22dc2fb87f110ae 0x40dc6108207117e)) (q (w 0x27a40e882c10612 0xdac47b8875122e 0xa0c34089f506d2 0x281c6d980fb07ae) (w 0x1b6c22a89ff0e4a 0xce40b7899301ca 0x20c56080d30242 0x16647a487ba87af)))) (q (q (q (w 0x306423b876305ae 0x221c7b88d0d0546 0x211c4258771152a 0x101c212856910a2) (w 0x3e40b780d308aa 0x36cc86485ad81f6 0x5bc1eb86450ea6 0x20c06989930666)) (q (w 0x2b0419c855b0242 0x3fe40df879487af 0xd2c591826b15a6 0x25bc17e831b02f2) (w 0xf5e07283d70f2b 0x34c3fac16f1b65 0x236c13b8c2a900f 0x2e12404c16902da))) (q (q (w 0x41c2b4801f084a 0x211423b88091017 0x20ac510879b152a 0x285c27684e71066) (w 0x1cfc17e8a6913fe 0x34c4c9880712de 0xe1443f480f88aa 0x43c5cf856900a6)) (q (w 0x2a543cd8a21108e 0x156c2648827103a 0x206e2368101091a 0x14c21185e30775) (w 0x2884423810f0ad2 0x209c40e8a950f36 0x404246855b0992 0x178e069845508da))))))) (q (q (q (q (q (q (w 0x20fe07d80f91c7d 0x21442488f5f0ad1 0x43c3c8879b1442 0x13244c98455107e) (w 0x11b4080848d0ab6 0x11d443fc3e306ce 0x34c0b785e308ee 0x203e40785e388aa)) (q (w 0x48419c83d70f2a 0x48607280831582 0x281a19ccb8d1945 0x332a1ebc52b1a9a) (w 0x22823cac9cf14c6 0x1e5485c8df70a7a 0x273c47d818114c6 0x222e30688a08f2b))) (q (q (w 0xc4a4a1c25b1c41 0x39c2189c18b05fa 0x1b34741862d0cda 0x18e41988b828cdb) (w 0x3c6445a8f7693eb 0x2fcc4f248b59eae 0x96c07d8109172a 0x113446d80bd02d6)) (q (w 0x14bc6cb857b13fe 0x1b6c22a85230a62 0x2b0406981211326 0x5ec07285170106) (w 0x65c5884b17939e 0x10ec6cb853d1142 0x27fa0cbc17b0a2e 0x281c58b8197038e)))) (q (q (q (w 0x4844c980e5170e 0x1c0a21dc9cf1582 0x2d5c30e842514f6 0x11547d085ad0cfa) (w 0x5bc2958db301f6 0x18c41024a7b81a6 0x40dc16086970522 0x13943018f0a962f)) (q (w 0x11d44f481d1162e 0x29ec4ff881b122e 0x39436d84550a56 0x20c06981211326) (w 0x2c8e560843b02de 0xa0c41681c9202d 0x28bc30089ff0b5a 0x155c738851f0fea))) (q (q (w 0x3534197871b0a46 0x3945918a070d9a 0x2b0406981211326 0x223221dc43b0106) (w 0x1bd432d82d51e02 0x22844f486cf0c2e 0x11040b5825b1e36 0x236c21183a7086a)) (q (w 0x1a9485c89d90af6 0x65c4ff817b0a2e 0x2e321d3cb87140e 0x1bdc5a483051bd2) (w 0x151c29e88a10c0e 0x27745608121074e 0x273c07285170876 0x260c82882a8874f))))) (q (q (q (q (w 0x1fa43facb0f152a 0x1fec3784a2f8686 0x1fee352860706e6 0x11da1ebc52307ad) (w 0x178c403487f90fe 0xe9c403c3d70bc7 0x2b0409080e50876 0x5e44ae43a78106)) (q (w 0x4841d3896f0877 0x418c829412181ca 0xe1419d86ff0c2e 0x38cc24a89e50caa) (w 0x208c54a8a21110e 0x11dc1ef83e7103a 0x25f422a89bb1312 0xa5c80a852f0a62))) (q (q (w 0x27344e98c4f11de 0x1ce434e87230e6e 0x39436d812114a2 0x2d2c7ca433b8106) (w 0x25f415182a9050e 0x42c54a8e330ee2 0x11d447788270f36 0xa5c34e8c4f202a)) (q (w 0x48407287390106 0x19f451a46ff88aa 0xcdc05e90530eee 0x38cc24a83850dfe) (w 0x207454a8a21148a 0x25f422a833b08ea 0xa5c80a852f0a62 0x274c62788ef02d6)))) (q (q (q (w 0x1b6c5288737139a 0x1ce4041869d0e46 0x7aa05ec12101ca 0x9b44e281b100ea) (w 0x3e407d8b790ff2 0x11540b588cf017a 0x4054297853112fa 0x274c62788ef052e)) (q (w 0x1a743918737139a 0x1b6c0908a510e72 0x36b205ec08301ca 0x4245ca87931376) (w 0x6c4304881e8677 0x1fe44e389c50dff 0x3ec247898116f2 0x14c44be845501f2))) (q (q (w 0x23bc14b90150a5e 0x1cdc4e689d3189e 0x294439c869d0e46 0x20c07286db0242) (w 0x115405e833a8eef 0x4054297853112fa 0x274c62788ef052e 0x48439c869d0e46)) (q (w 0x1ddc04180e50db6 0xc240e18cfa817b 0x1a5c2c082bb057a 0x271c0d8861716c6) (w 0x71c4e2898116f2 0x294434e8c4f11de 0x1cdc4e6897d0db6 0x39439c872313a6)))))) (q (q (q (q (q (w 0x23fa05ec0bd0242 0x1c8c34e81c7989e 0x1a3c56d433b8a56 0x8ac1298abb171a) (w 0xa145f58ae913da 0xdac7b88283050e 0x149439b869d1ed2 0x318c2ae84ed181a)) (q (w 0x2c3c294899b172a 0x1e6c4288797110e 0x2a5423b87911442 0x29c40b781090f26) (w 0xcec06984550db6 0x14ac07287230106 0x40423bbc121017a 0xb143fa861b050a))) (q (q (w 0x3c6c001800113da 0x1ddc605890f0512 0x11dc24a87f7070a 0x28844438b550f8e) (w 0x13b42ae8b0f152a 0x2e543c987910f2e 0x149429484550212 0x34c391899b181a)) (q (w 0x29c4041833b02de 0x39436d81210a56 0x3d6c2c74001817a 0x160c4238863200a) (w 0x34c4cd8c0d068e 0x3ec36d8a7102de 0x27b424780830676 0x2f429580011302)))) (q (q (q (w 0xa2609080e50e46 0x27b414486ff1815 0x4247898116f2 0x1c8c36d869d08aa) (w 0x2f419d80d30a56 0x604180e50242 0x23ca144cc6911f1 0x260446942c59302)) (q (w 0x20bc4338cf51d42 0x23ca19dcb9d117a 0x1c8c19d898116e2 0x285c06380e50242) (w 0x1cdc14443478002 0xa2606380e50242 0x2f41448fed068d 0x450b8a21108a))) (q (q (w 0x25b48218be08513 0x2884422828911ca 0x48439b873b142e 0x31c00080bd01ca) (w 0xd1e62788f88513 0x288419d88451fd9 0x11547f580430922 0x22f455a82c5018e)) (q (w 0x12444178b9d10ce 0xd1c7f580430082 0x1cdc391869d08aa 0x405e80e50242) (w 0x2392020c2890106 0x1a740208289989e 0x10607281210e76 0xb160908f0d01c9))))) (q (q (q (q (w 0x10bc12d90a71fd9 0x3ebc091814c8677 0x2d40d784391122 0x1fc1368d2303d6) (w 0xcec460817700ea 0x2de447983050c2e 0x39439182c51302 0xd1c05e80010242)) (q (w 0x39409087370d3a 0x48439d869d0512 0x1824657428981ca 0x1a7414481c6858b) (w 0x71e09080e50e46 0x139415d83091a0d 0x18245b18caf0d2e 0xc1448b89db0362))) (q (q (w 0x263c4c08b7913ce 0x48439b87230db6 0x2f40b7800101ca 0xa2604181c701a6) (w 0x3ef455a908b1605 0x3dd44ce84250f62 0x29144238b9f0ad2 0x207454a8a211676)) (q (w 0x163e1868dfa868f 0x291442882d71842 0x1e443cd87f51986 0x37f400f810f0f26) (w 0x3e8453d834708ee 0x3e407d828908aa 0x71c069816f1b66 0xa2604180bd0002)))) (q (q (q (w 0xa241ac8a6d0b09 0xa26000808308aa 0x10bc46e8c4316f1 0x43c2b480530846) (w 0x209c54a879b108e 0x9b403a8c7c868f 0x108c21788dd02ee 0x1e6c510905e8dff)) (q (w 0x1bfc2b48851108a 0x12344c089ed16f2 0x1bfe1b3899b08aa 0x13b437f80fb1b65) (w 0x30341a3847708ea 0x1b6c0b78fa10512 0x34c09080e50e46 0x20c05e8001038e))) (q (q (w 0x33d44b3428988aa 0xd1e59d8a451302 0x2ee44878679151d 0x42b44b386171926) (w 0x139c276888112b6 0x25b41a3881d08ea 0x48439d87230e6e 0x20c22a81c701a6)) (q (w 0x285c5ce88bd017a 0x1b6c1448a8d0002 0xc9460e46ff81ca 0x2e341028a330da2) (w 0x7a413682611c16 0xedc4b385c10726 0x202c46380531772 0x108c2b0842f020e))))))))) (q (q (q (q (q (q (q (q (w 0x21143c8895b0dfe 0x139c276847706ce 0x25b41a3881d08ea 0xa2436d8a8d0e6e) (w 0x39439d87230002 0x11540e380d30242 0x2592083c0bd0106 0x2dbc182836b058a)) (q (w 0x26044b38b7916e2 0x13b4273810701f6 0x207423b847509ca 0x256c0698723068e) (w 0x2a3439b896d08aa 0x2f400081c70db6 0xa24072873b0106 0x2e346ce40018242))) (q (q (w 0x2e8c07240bd839a 0x2e8a072c0010242 0x32b44e641078002 0x32520e3c69d1c8a) (w 0x285c11c8b9d117a 0xa265c686f484c3 0x3d8a162cb8d1215 0x155c68043478c6e)) (q (w 0x195460385688dff 0x3ebc30486fe8eef 0x1b345c686f50de6 0x3c8c7d787fa8de7) (w 0xcc4751854f0aae 0x38da379c69d0de6 0x2abc23a46ff9b32 0x2cec5228cf48f2f)))) (q (q (q (w 0x1c6c20d898a8f63 0x226452a47f98d9a 0x4540318ff09017 0xaa2031c11b0232) (w 0x91415f411b85aa 0x41c7278922903f 0x41c7278968820f 0x226631785c8820f)) (q (w 0x243e7278f0d11c9 0x2c5a48bcc1d0409 0x165c23b498983ae 0x248c37e89809317) (w 0x1c224ddce4f12ce 0xd9c18484771166 0x182434b85a70576 0x11545bc891f0362))) (q (q (w 0x243c069852b13cb 0x17344b289230c2e 0x26ec5d1873712da 0x28c2487ce4f020e) (w 0x6e474c49bb8b16 0xa2c6eb82f1168e 0x25944dd89229463 0x259c487893f1462)) (q (w 0x1bb467349bb9c9e 0x1aec1d785a90b4e 0x25945e381b5201e 0x25b44dd85cd1246) (w 0x1a74487893f1a52 0x2e8a083ce4f020e 0x41e36d810714e2 0x1a740838a4f0d6d))))) (q (q (q (q (w 0x1bb626388e0820f 0x2282487c0930409 0x202c1a949bb89b2 0x3c5a17bc2f7069a) (w 0x48449c435380da 0x23ec18989389017 0x5fc45a4a31820e 0x27a449c82970b16)) (q (w 0x293e0838938916b 0x293c03b855b0111 0x28c447d88b513ba 0x1d043ca48b5820e) (w 0x1e5608388b5139e 0x1b6c3ca8a8d1461 0x23ec0bf82f68f2b 0xdec0dd85a885ef))) (q (q (w 0x36c31589948377 0x24e48198d5b01d6 0x11b417b873f0e52 0x23ec3ca895513d2) (w 0x2b4c0f440db820e 0xbde31c85c481d7 0x18ae1bd81b71da9 0x202a3cac8470ac5)) (q (w 0x1d04044480b93e6 0x173449c89dd00ee 0x1cfc54689ff1016 0x41c36d88fb1462) (w 0x426c2e3408981b6 0x41c21d893881b7 0xb040eb89168877 0x273c4048db29017)))) (q (q (q (w 0x24e245ac0d30e82 0x41c39f8729215a 0x1ca608389e90876 0x20246e7881b10fd) (w 0x24e409088b50b9a 0x22422a895501a6 0x38a436d8a8d13e6 0x1d044e7873f13fe)) (q (w 0x22608387290876 0x48401985cd13b9 0x27cc04486a91272 0x1ca421d873f13fe) (w 0x77a019c2fd020e 0x304c15440898ee2 0x77e1c988988243 0x1dc44c185970551))) (q (q (w 0x19ba21dc8331056 0x2fbc17b45978c06 0x247c0df42f7840a 0xcc4b741bf8d1e) (w 0x142c37a4033820e 0x19be81b880a820f 0x3242394c6030409 0x18bc73f480984d2)) (q (w 0x21fe7a382049017 0x2266069816f1b9d 0xb04122823b0ce9 0x3e0a45ac205206e) (w 0x18d47934a31850a 0x3082527cb8d060a 0x26ec38e4a51958e 0x1804793883b0c66)))))) (q (q (q (q (q (w 0x1b3455e86f50c06 0x39c46a649bb8e4a 0xeb410b867694db 0x29c65e88c9f0b4a) (w 0x1be2547ca4f19c9 0x3ff2557c6cf0a16 0x3a5c2a78557058a 0xb1634e87371a9a)) (q (w 0x1b447fe84371169 0x180430186930d9e 0xa8c6168a0a956b 0x101e0698455080e) (w 0xdac0d2843b16dd 0x19f445a90630762 0x3e8436d84070506 0x34c0b78db301f6))) (q (q (w 0x1154019889909da 0x6944c48930834b 0x1bd416a8b8d05e6 0x24944998603156a) (w 0x1154019889909ca 0x360c0d28930916b 0x1b4416a8b8d060a 0x22d437886f70d1e)) (q (w 0x24f4625889909ca 0x123435a86ed058a 0x2494499803308aa 0x24bc49087370d3a) (w 0x1cdc34e8f5c834b 0x211c6258564858b 0x1a3c23a8a95151e 0x1bb453880d302de)))) (q (q (q (w 0x17ec48c84e50d6a 0x1cdc162892d034a 0x123449c89210d3a 0x32da0d2c03308aa) (w 0xb1638387030616 0x29142958f971b9d 0x1e5c22a8475103a 0x11d441387710552)) (q (w 0x18e45c6479788aa 0x1afc37f48b59e4e 0xc1445a46ff8d1e 0x331473248b58dea) (w 0x3ff429183469233 0x1394285851f1b9e 0xd1e34e86cd116a 0x2e241608385204d))) (q (q (w 0x2e3421d903703ae 0x22d622a82d5060a 0x213473084250ad1 0x1bfc45b88bd152a) (w 0x36cc27288b50dea 0x24f46258a7b1b9e 0x3144470816f068e 0x24cc34e8455091a)) (q (w 0x40fa1a3c033124a 0x36cc31f85ad048a 0xcbc29185571706 0x2494499816f1a9a) (w 0x24dc49885cd0066 0x1bb435c45ad927a 0xd1c34e85ad0d73 0x1ae22d6c937125e))))) (q (q (q (q (w 0x24c42e685ad14f6 0x2494499869d068e 0xd1e49b8033125e 0x3ff22d6c5231a99) (w 0x42e4665864b0a7a 0x2626260851702f6 0x24b2547c4351d75 0x1ae21a3c3471312)) (q (w 0x1a740d2834701a6 0x1ae681b889a868f 0x3da4c4c4270ad1 0x53405f81271a3e) (w 0x5dc306821b044e 0x5dc81286f90d72 0x2ad63b88f70817f 0x27c255ec61f0e1d))) (q (q (w 0x15a45938851156a 0x1d8c631899d0c3a 0x11547d0889911ee 0x5bc6d980f901f6) (w 0xd0c185858e956b 0x2a543f8884718ee 0x2ad41b58477104e 0x1bfa2c7c16f08aa)) (q (w 0x230c42280bf148a 0x163c329825b0ad2 0x17342728931116a 0x4040b78a7b1132) (w 0x24cc34e845508da 0x312c4978937124a 0x24f4019892d091a 0x1bfe78688e0817f)))) (q (q (q (w 0x34c37f40bf817e 0xd1c39c8723017e 0x3bbc68940bf834a 0xd1e3fd860707de) (w 0x8141fd822b15d1 0xd5c4c187e88dff 0x3e7a45aca2f0686 0x3e445a4a2f8da2)) (q (w 0x22d622a8c8301f6 0x1be4304903710fd 0x1fe42a78ffc90ff 0x1394454883b1d46) (w 0x1fe639186cd0d3a 0xd1c3fc85ad1131 0x3d74376892d01a6 0x24f436687230d6a))) (q (q (w 0xcc34e81a508aa 0x2f542c24347817e 0x23ca2c2c45506b2 0x16b630a86171c92) (w 0x1b4430486ff1ff9 0xb5c37a86f70d9e 0x1bfe49982d505ba 0xcfc2b4830b1239)) (q (w 0x94c12c87e9108e 0x1fec37f88b50fea 0x139427680fb01f2 0x5bc44c8db31f42) (w 0xcc295858b08aa 0x238237fc9330b0a 0x24dc37f87f986aa 0x1d8441546ff8d3a))))))) (q (q (q (q (q (q (w 0x29a411c849309a6 0x39ba11cc28701f2 0x31d2269c28701f2 0x2fc34e81a50dfe) (w 0x34c3fc46ff868e 0x1bfe05f86ff0ec3 0x22a64258b251dc1 0x3e846e78871133a)) (q (w 0xcdc3c187bd1bf6 0x14ac36d8455061a 0xcc16b82dd0b0a 0x43c41f847690e3) (w 0x36cc22a8791103a 0x308416e8baa907f 0x21c253dca451c62 0x161416e83350e1e))) (q (q (w 0x1c3e019830d0616 0x96442387bd12a1 0xc3438788b50fea 0x3e441f8a7b0616) (w 0x3e846d984ed01f6 0xcc22a816f1132 0x1fe4387c5850a56 0x20fe2c58933126e)) (q (w 0xcc36d84550471 0x1ce441f892c8473 0x2fc1a386ff0ec2 0x332c51d40bf834a) (w 0x6966fb85130af2 0x24820c4c1890231 0xa1457440bf817e 0x1bd451786f6868f)))) (q (q (q (w 0xa4415d4513971a 0x404a37fd037040a 0x18e465c476184a6 0xa4409682d2907f) (w 0x181c102883b1142 0x20fc5c686f90c12 0x30ea096c6a50d9a 0x147c4508e710c6e)) (q (w 0x3f72169c6cd0a16 0x2041fc48718c32 0x181c1b9851f088a 0x28be5c389ce92a3) (w 0x3da51dc171157d 0x22441340f78246 0x139437584750b4a 0x29445d540898d4a))) (q (q (w 0x29ee05f893894a3 0x2b62485c69d1215 0xa2c0d94ab58956 0x12a625488308367) (w 0x1ac255fc69f1eb9 0x1ab40dd46b18e86 0x25fe1ad897e8377 0x3f21a4c5cd0691)) (q (w 0x3b406b40fd81da 0x2b061ac8bda81af 0x429256cc3591c7d 0x1cbc0ca4adb80de) (w 0x293e3928a4e832b 0x2e12289c6a50a25 0xd647de4b2386ae 0x2d2e2ea8d42964b))))) (q (q (q (q (w 0x21c23eac3590fa9 0x116c7d048718bae 0x2d8e3498d7896af 0x42da48cc5cd1231) (w 0x1a7c5384b718d26 0x21fe352887e94e3 0x3b423abcd630ead 0xfc56c4b8592fe)) (q (w 0x2a9e37e8aa695b3 0x1bca198c33116e1 0x2e3443f46f38e46 0x2dbe22a8b6e90ff) (w 0x3d725b8cb2f1279 0xe141d94b878e72 0x3e4c5f289309773 0x40dc5f681b9125e))) (q (q (w 0xad417881c30612 0x14ac6788ae7057a 0x1a741458ddd125a 0x2dc405f8d29126e) (w 0x2dc61298c76817f 0x21fa5eacb2f1301 0x2f6e5bc81bf03f2 0x115444c8be189ca)) (q (w 0x10bc46e4be58066 0xe8c68d8a991726 0x2abc272851f06ce 0x182431e887f0b4e) (w 0x2de40df81f90362 0x2de4182869d0d76 0x17344f08be50a46 0x27b447f800102de)))) (q (q (q (w 0x30344fd895913a6 0x1a7436d86b70e46 0x2f967228bd50066 0x27ec4f685cd0001) (w 0x316c3918c0d1816 0x2f545f283550db6 0x3e625f2c0bf1bba 0x291408787030cfa)) (q (w 0x2144422879b0ee2 0x964329864d0ad2 0x3e4387858f04b6 0xcc0b78db301f6) (w 0x1b44394458f8a56 0x2e34326c6f50dee 0x19f41b590628e1f 0x2d5c21d840716de))) (q (q (w 0x3ec22a889909da 0x101e295816f1b66 0x48c1498cf9029d 0x7ac0e7806f10a6) (w 0x86c110822703c6 0x39820a7c3050df2 0x22e454a8b691416 0x16240a78b63116e)) (q (w 0x279c29584550b16 0x21fa0a7c6fd215a 0x53c4ed81bf837e 0x3942c78b7903f2) (w 0x139472285850d3a 0x14ac6d984551132 0x428a0a7c03302de 0x2a5446a847700ea)))))) (q (q (q (q (q (w 0x22dc211842f070a 0x358c4f78f6b08d6 0x14ac22a85db13c6 0x5bc72290ad029e) (w 0xd020a7c0330dfa 0x2e4c12788cf02d6 0xebc1d1830903d6 0x18f434b85a70576)) (q (w 0x2de40fc891f0362 0x1bac28f850b1f52 0x3914856869d0d76 0x391c41387f117b6) (w 0x2794291852f0a62 0x185c4be84550db6 0x42b44e385cd138a 0x272407286fd1c8a))) (q (q (w 0x53c35b81c70066 0x1bf4856414f8d3a 0x373c5f0894a838f 0x254c0e3894d0b9a) (w 0x14ac0b780831c8a 0x11540a78949129e 0x2ba0a7c0331bba 0xeb41d7809104da)) (q (w 0x5c42d388c116f2 0x1bac3cb8dcf033e 0x14ac22a84e51f5e 0x1a7462786bb0d6e) (w 0x17344788bdb0066 0x23d407281c711e6 0x1a746278e4511f2 0xeb672281c6815f)))) (q (q (q (w 0x1aea057c14f015d 0x2b54571458594c6 0x53c2c280af11c6 0x2f9405f869d0db6) (w 0x330c4c582a4815f 0x20cc4158771152a 0xc0c8488bec829f 0x2be05f80af0d3a)) (q (w 0x24f231ec395076d 0xd9c75246eb9bfe 0x192c665908c8e53 0x1e5e28b817b2172) (w 0x180478783ef0de1 0xcbc5368b830886 0x123436687250cda 0x101c4f4466d815e))) (q (q (w 0x7243b18b172026 0x1c3c1b581f90456 0x206c23b8993100e 0x2bc0b789f3074e) (w 0xcc295889909ca 0x22f4610480788aa 0x23565ce814f13e2 0x173c2038a0b05ba)) (q (w 0xdac47b876310de 0x11dc403880f1cc2 0x36cc40d80f901f6 0x19143368a070a56) (w 0x27cc1d3899308aa 0x19b6019816f015e 0x18e44f485cd0bc5 0x1bd41128b8d1e4e))))) (q (q (q (q (w 0xf5c44c84e50de2 0x2bc4f983a708aa 0x390a2f1c6cd0066 0x3ec730882d0506) (w 0xbda31cc52901f2 0xa447408c111116 0x20b416986970d32 0x1b3416988078df2)) (q (w 0x264c1d3858f140e 0xcc16a89f303a2 0x18ec45042d3815e 0x49c37c887f0c0e) (w 0xcbc0b28167026a 0x30ec12586cd1876 0x17344ee880f0a46 0x1b3416a82d313d2))) (q (q (w 0xe9c2c78a070bc6 0xcc4ff89f31326 0x139440342d3815e 0x74436684551132) (w 0x1ef2403c0af0066 0x9641298b0f0df6 0x2e54641879318c6 0x115429486390212)) (q (w 0x1a5c17b463982de 0x201c1798305105a 0xe9c2c78a070c72 0xcc4f981d11326) (w 0x22409642f3815e 0x277478d85870726 0x281c2f1845505e6 0x27cc4c983a70b1e)))) (q (q (q (w 0x2dda044c0af0066 0x96c61d88db0496 0x173440788b50a46 0xcbc169808913d2) (w 0x163c50386cd0bc6 0xe9c4c9866d13fe 0x2bc01989f302de 0x2e741868e0c8113)) (q (w 0x18542958b9f0f0a 0x1714503838510da 0x7444938a9f0b9e 0x4b632289f30b5e) (w 0xdac505876311a9 0x11dc07c80fb1cc2 0x1154295881b1b66 0x5bc4f983a71326))) (q (q (w 0x1c945888a6c85a7 0x4b44f482d3140e 0xe9c16a82dd05ae 0x4b6057803313e6) (w 0x249c54f8009140d 0x101c5498a068013 0x4b421d800913d2 0x27cc1d3899308aa)) (q (w 0x277434686890066 0x4b605780890d4a 0x163c2e68ef9140d 0xe9c4c9812d13fe) (w 0x2774346803313e6 0x132405780890d4a 0x23ec246846d139e 0x1cf40cb4089815e)))))))) (q (q (q (q (w 0x255453d8089025b 0x2bc0964197815e 0xb4e0e88e76825b 0x7940a6806f01ed) (w 0x19bc10d8221044e 0x1a3c34b90491eca 0x5ec28b81d105a6 0xda436384fa81ef)) (q (w 0x2a5445e84770e0e 0x29a419b882b173a 0x89e22a8db3142e 0x12446eb8283029d) (w 0x2a7c2e283850c82 0x19ba0a7c1d108aa 0x1a3c34b8f650c1a 0x14f42a388a1029e))) (q (q (w 0x89c07c80fb01ee 0x27cc1d3899308da 0x27fc53d80890ab6 0xb5450386db032e) (w 0x255447d803305ba 0x148c07b414f815e 0x22423682d5029e 0x2bc4aa819714f6)) (q (w 0x22dc1b58982829f 0xfec3848ac1044f 0x375c16086410612 0x2a7c2e486970c2a) (w 0x124407c80fb070a 0x7442d78455142e 0x2e3434b8dd685e7 0x11b40bd80f705a6)))) (w 0x53c21d82f30a46 0x29ec04489f3074e 0x25540198a07032e 0x7bc0af11f6))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9482387620504831451221),(2,51177427936563469212387987540404125700),(4,6937198175554660879056202522878034),(5,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,657604719426961424),(17,6247229765882061438279230744051718),(25,139094060081216),(27,623994323798500117755466940549),(32,5212997730259063708417657913147413),(37,113260906021007),(49,7969858230487522418752),(65,6235476935654773530676),(68,626465365959984930224389660692),(76,1144052860663316666),(87,1139547600761561108),(92,1116992224732610660),(93,12544200348019135275027),(94,633901773675301928532467826857),(95,1139547606197395541),(107,1918569482702643314692),(109,9372026980363782176934),(110,125908376821907),(114,761166618121920597),(117,869296994006646920),(118,548888),(123,42208120919985364116173921014063472660),(126,108099036648620036),(131,9445872513900344991932),(141,1387212592636002324),(144,1265544484197007380),(149,1126021967399051411),(150,9335137992508126699540),(151,9224227824150620029075),(161,66800826099900788803485832),(170,125906229469332),(172,75264081690505387768029236),(196,118757524643976),(202,1148554810284843177),(203,76473450232000324953612308),(204,161631296610310),(205,7674633757517434462344),(206,16711983319),(210,77380587521266239709380660),(212,16711590036),(213,1315106069726666756),(217,117110136447109),(221,125909249466501),(223,1139536614571491497),(226,19949416080169151068422148),(227,131956898865279),(229,1085463728806232199),(230,1085494517078286505),(237,21104030009139818081447655068085469228),(238,19647332235236435579535368),(239,132506654990502),(251,1806001728584532012),(254,14094172729670303096935),(256,38388006967746293205024828),(257,75264118741675602070536359),(258,12483674284),(263,12953395353),(265,63475687685751986537701670216299954228),(273,9408920467961177161888),(275,115758373853242590039801861),(280,13208337187768912715823),(282,13577312602188096593959),(284,189328678022678554512197737036796306098959191640277011),(289,14899601568),(291,314470926191642825358326612016),(293,131957436235919),(294,1071953480082833553),(304,778600532898904403342273121190626084319379590086060613654),(313,132504104681649),(320,1482918),(324,9445872513900345000110),(326,1013428674756812935),(341,103366241058964),(342,7708197100478707265419444872773700),(344,118758598508697),(346,1556661),(347,29319919527918515348176916),(354,63473212966837899587181743815665393708),(356,130870721258093759498174490),(359,9298023808193998979227),(370,136905574195393),(371,11658900736126696767535),(375,140754603163743),(376,139100905971886),(379,9408879933363091505321),(381,139101174472878),(384,1148557009375109293),(387,12987079838376689066064),(393,1153060605781155993),(395,140200686117036),(400,1720444882952806462),(403,1153054011597365424),(404,140202632241312),(408,9408956491259429937327),(412,633901773527669423097234325652),(413,34156213156237184156049425),(419,2150158270771006118239079124811820),(420,108505778346419773397311553),(425,10738671749),(426,16711983257),(430,218259904036963),(431,108311694327940),(432,109411205955716),(433,116008275722372),(434,124804368744580),(438,1459212463857246212),(439,1468220762757849094),(449,1026937276964839556),(452,9372026980363983536297),(454,28228015893409165627750316270792472849388568748057),(455,13503584177088541343790),(464,1035945575865442438),(466,1062975419496824969),(467,74959636293042663605313601),(470,1139547610425925759),(481,7748494556071662395017915429249111),(482,15053020595190753755202),(484,112709740839044),(486,15089914069593136472110),(487,113809252466820),(489,29319919527907518755242016),(490,120406322233476),(491,9445872512790967345239),(492,136901815607429),(505,108313439240333),(507,138554573168781),(512,13208337187768711651407),(537,277330608654923736974124138512),(541,103669263303120226372460564),(547,13245334269153927553118),(565,314473646385412919117069566022),(567,1121517267924459668),(574,6510967953698156456450646360850464),(577,990910679573102740),(579,16711876787),(581,633901773527669425848832401556),(593,123709958054101),(596,122060220833945),(617,17614299400537759427581279822292353043),(618,314470018906806646047871598609),(619,124826092304153396034289690),(624,9371954918370892693659),(625,9224385468831423414426),(635,262472305979671137239970709570),(649,1153060608197492910),(666,314468808911066865745063632902),(667,311992929939422362203222278210),(697,11806425167262682431505),(706,136905573007384),(708,15436906723),(710,314474553079777614144354091056),(715,77380661434357071431966889),(720,1148557009375518910),(723,129757741613220),(726,616563356175674532110252384280),(734,13208620918393929523270),(736,1121523314164293729),(741,77077544414117043620905126),(745,140750441808032),(750,1387177408666705956),(751,14093884496543895789647),(752,277331515939669825596911108140),(762,38388006967742993730805780),(763,13429788193594314162220),(764,13429788191944442740780),(775,1080994217999302828),(776,1135039063399170220),(777,1135037413527748780),(784,633893310161398325464884510744),(788,15053047628335000698926),(789,1099005318040723589),(792,1085494518957334694),(798,936862535100989575),(799,1080995317645164718),(800,1144046262788145326),(801,1144045712428351662),(805,9445746396616225054880),(806,77380587606848379209351342),(825,77380144857966262831538351),(834,1896082519909613618),(856,1121528813467713696),(860,1892524),(869,14352134411077055889466),(874,981897982156111924),(876,15101255887),(878,940942028867007175288410374204),(883,309521885785468468857410125844),(885,9187577550725990121598),(886,136903761657880),(889,9408979025202162892824),(891,1153060608667254972),(893,11363577188362718978073),(895,1425580),(901,17181909221),(903,9445872510601608790190),(916,12544781373947744239636),(935,1153061707440685272),(939,7748194942241286616875219410231340),(940,123708749963454),(941,1769950938648330244),(942,3449113),(943,1445673074249859080),(944,122105677222655503727239217),(945,1823994134176776196),(946,3318039),(947,1842008532686258180),(948,117110136324243),(949,15385147558008749203476),(950,1531332181376016466),(951,2089205),(952,3547445),(953,1445673074249875476),(955,279807698323500492044639010848),(956,3318025),(957,1720444884026400827),(959,3481873),(960,3547409),(961,1751958533056086060),(962,1769972931565568044),(963,1148544911861473446),(964,104463940657294),(965,3173137230899041058820),(966,16980549716),(967,3350807),(970,1873550777609060432),(971,9445872500154570047512),(972,3514649),(973,3547417),(974,3219739),(975,3350811),(977,72544367756494956485935258),(978,470635144080125657196619716332328952878093115061644975625209756980074920859058196),(979,3252517),(980,1319609671501783044),(982,3252519),(984,15237582624166152822878),(985,1032561983153050853043941572626),(986,1801471740275482642),(987,1783483730447679532),(988,14352044320389790793794),(989,1819512527466643500),(990,1842030525603495980),(991,14499618272979467206722),(994,14794766178158820032578),(995,14942340130748496445506),(996,1878068121400131634),(998,13023964316573926596628),(999,11400650838089163833364),(1002,262474421489161483201370275844),(1003,9408965499558397722784),(1004,140202833617065),(1006,3350845),(1010,1013430876867526816),(1016,3547457),(1017,3187015),(1018,69288037731723697135210547218877661190),(1019,3252549),(1020,136904566964248),(1021,1153060608197492941),(1023,3219805),(1025,3252551),(1026,3318087),(1028,8892267488468502978696),(1029,132506655146191),(1030,38386973855493775927328800),(1032,125908847091925),(1033,80273342496875),(1036,92368775725188),(1039,16040575151),(1040,2535563671855448907461402672087084),(1042,17181909217),(1044,314474552673922235021151223861),(1046,17114218662),(1048,122060287959253),(1050,1026900988382969956),(1051,968361891083747473),(1052,954843394345042004),(1053,17114325164),(1054,864771401797632064),(1055,140203236565167),(1056,107598567378292548068548676),(1057,1134987379439861884),(1062,3514721),(1063,1143994578694602878),(1065,1080944183911415920),(1067,3416421),(1068,3449189),(1069,3481957),(1072,3121511),(1074,3449191),(1075,3481959),(1080,279808000370424893023302664236),(1081,2271899778577775274351287710793772),(1083,1031448024491663570),(1084,2271904730338006202848682145497134),(1085,963850593599782998),(1087,1139548160047939758),(1091,3481969),(1092,7305671841799350550630),(1095,1860053722890649650),(1096,684627416702812184),(1097,1008886589873487968),(1098,14020088513050473570349),(1099,810728206269186100),(1101,15503704236),(1102,1139534415078260870),(1103,6896247072203837819571025601413124),(1104,136354073264332),(1105,8302034753247149031569),(1107,14056927951404959334448),(1108,60487033805847047212695403383126097964),(1113,3137877),(1124,8523413694878556954790),(1131,8276094665860639745236720700375072),(1135,1013430876867518624),(1139,77078245453459833969164448),(1140,8855473082259450224692),(1147,15089828501747556081668),(1152,1148554810352263394),(1153,13208440776058035019846),(1154,1878069770868924493),(1155,2515281262251981731508037960171586),(1156,1711436585125765173),(1157,1148557009912176828),(1158,9408974517204422500559),(1159,102266125279367),(1160,37783433336941040001228877),(1161,131957302001805),(1162,9445818456959310536864),(1163,9224227824150016016556),(1164,34156213174254881670037540),(1165,4612194975767178092576),(1166,18777495616067495222851165422361100332),(1178,14093884498193834369118),(1185,111225344855152483302383633),(1192,139103590523025),(1198,1153060605781156000),(1205,96718677692073663508422681),(1211,1747442840008957956),(1213,126035128867289459990429732),(1215,32039670540121858879045636),(1216,139654688727209),(1217,15384967400829514850324),(1218,1117016417277452494),(1219,4612100396326377136148),(1220,12986944728737727643665),(1221,102762568938409255967694868),(1222,106115355779217),(1224,12987016787981905371153),(1226,136349240836228),(1228,1720444883154198590),(1230,123314603042287727034376258),(1236,8302034753247149424800),(1245,9408979024653414441148),(1253,122105677222655503525879852),(1260,9445746397716004733073),(1272,14905541226988472623148),(1274,1153061709319823535),(1276,15385147574503235821645),(1278,1031445275444158597),(1285,12618036870511105556559),(1286,1139548160517644476),(1287,1139548160517644349),(1288,2892057),(1289,103366241099909),(1290,1720444885033271358),(1291,1540282755446382614),(1292,8412688191692588884104),(1293,279807698323500494243930701892),(1294,28412966809682178847457288),(1295,1148536666665402575),(1296,3383639),(1297,3416445),(1298,37782916796576829731733536),(1299,37783433354953239219109968),(1300,37783433354953239219109920),(1301,37783433323428041827393568),(1302,16040476847),(1303,140204713115744),(1304,2150098842092411620113823582699524),(1305,130857387319462),(1306,14093884496544566927422),(1307,1544752266052026376),(1308,1265563178176757782),(1309,29319919473864323226796049),(1310,846844077627690166491336065044),(1311,1148557009912430812),(1312,9445881522748665798861),(1313,12544348973408069525524),(1314,3383679),(1315,3137917),(1316,1144045712428294318),(1317,13614260143428863828028),(1318,309521886228302930912586989648),(1319,140204713058493),(1320,6510967947954319809606425690505236),(1321,123709554892936),(1322,12953575596),(1323,118760209064072),(1324,13208364209916567396422),(1325,119309091897396),(1326,119309897203776),(1327,14563876948),(1328,14563311640),(1330,140204712829121),(1331,269899643983874462136911577092),(1332,3468402264857574031380),(1333,136350247157824),(1335,3121473),(1336,5192913425520880274340168823373992),(1337,12950091770787864870978),(1338,9408979022454189686972),(1339,29319919505397767626555414),(1340,38387896273767753061204000),(1341,1139509673046237269),(1342,139104932864216),(1343,140754200232149),(1344,140204713124056),(1345,140204444491992),(1346,3121461),(1347,1855536379099480096),(1348,1932097572764778528),(1349,4169401061503622692881),(1350,141295700901952),(1351,1153045214430691535),(1352,2089126),(1353,2089138),(1354,3416405),(1355,2892117),(1356,29319845709414273399390228),(1357,1860038328989663302),(1358,29319919527919614859722784),(1359,127008761233577),(1360,127008761372841),(1361,13208422760010325221414),(1362,17181909207),(1363,17114218560),(1364,127008090284242),(1365,1720444885033402462),(1366,3449173),(1367,1139544861982810300),(1368,136904298914002),(1369,115465033918161135642271766),(1370,127008694296791),(1371,9003024536647971258573),(1372,7084310920612692099136),(1373,9372026980363782209705),(1374,2576145827664243249198766473297964),(1375,140754200338657),(1377,140202229817479),(1378,12987070831176427241489),(1379,3137857),(1380,314474553079777614144353992736),(1381,38387896273750158727315488),(1382,14496768136),(1383,309521886228302928163606331430),(1384,136354543149262),(1385,106115355779241),(1386,119309092462644),(1387,990910679573176468),(1388,3689691127350883926025),(1389,9298240002965606924421),(1390,14130714927699797540944),(1391,3023207),(1392,136905640345652),(1393,136903694188596),(1394,16644120592),(1395,16376045716),(1396,262470492037476332793191841836),(1397,11946762375),(1398,869299194305052817),(1399,134153036538003),(1400,118210855846020),(1401,465527215438950560121555613528082893783062),(1402,1458239),(1403,1153061705292841120),(1404,134703060336704),(1405,12752068743),(1406,12953395335),(1407,1556627),(1408,140202229817554),(1409,14093884491596093440062),(1410,2007206),(1411,1139529467276443796),(1412,13208337187768711503919),(1413,118761014739080),(1414,105015844151461),(1415,3416373),(1416,1153060609002676412),(1417,1535760461839237140),(1418,14563876950),(1419,132506654703782),(1420,6267527041043050268294787979460628),(1421,118761685926023),(1422,1745043),(1423,1040455773300588713),(1424,103670075013913113367658534),(1425,32040223973969267557703684),(1426,32040297760945562395926534),(1427,38387453479834795660148768),(1428,38388006967746293205270608),(1429,9003002016999425859732),(1430,3514709),(1431,17114833145),(1432,1581234),(1433,118761685827763),(1434,1153060607593250925),(1435,92369245610068),(1436,123709555400902),(1437,3383655),(1438,7822234720708013883476),(1439,122060287959206),(1440,96718235024267886302036000),(1441,1531270607113969684),(1442,125909249728676),(1443,136901815607460),(1444,1153060608667254963),(1445,309519165997544756919495245870),(1446,115465033918153988346724374),(1447,1085473624411127944),(1448,1433769),(1449,118761551667348),(1450,119687567288493311217205314),(1451,3579078225700204052500),(1452,9482747966750613733440),(1453,38388006873149807692054560),(1454,972870438983245957),(1455,1878034033519509524),(1456,76775054650753708889211022),(1458,9003029041896664555698),(1459,172882053839387668386208036979474164097087),(1460,3449175),(1461,1724930340168548422),(1462,1153061709319880926),(1464,96718234970215894479134745),(1465,76171329727819428086251716),(1466,9298240007366002417800),(1468,1409193),(1469,1724948484660625468),(1470,37783433305411993916112928),(1471,37783433305410893599178784),(1472,76171182104325592368906373),(1474,462804790350093481308189430282135533568004),(1475,139104933019873),(1476,12618144956902162448454),(1477,16980336855),(1478,16980091054),(1479,38387896215219308503482400),(1480,1144046262251462825),(1481,1071978770998018193),(1483,1661881595122647120),(1484,1724931989905834064),(1485,16644382873),(1486,3514711),(1488,1148555359906676908),(1489,17181942009),(1490,38388006895679902000398401),(1491,1711437685778513980),(1492,1387199398496583700),(1493,19647332235247982129446932),(1494,12544200349122673680409),(1495,77380550699847784177729740),(1496,1544788004811014176),(1497,140754200223957),(1498,140754200461525),(1499,17181909205),(1500,118761216049223),(1501,37783433354935644885319712),(1502,37783433354935644281241632),(1503,136903761657940),(1504,14020088513050473668653),(1505,17181450416),(1506,12987016787982039646225),(1507,17181909173),(1508,111225344864159682556985361),(1509,140750441922748),(1510,1787965337157812228),(1511,111225344864159682825683021),(1512,1121526064957112516),(1513,1148554810150936802),(1514,139104932913321),(1515,38386973855493776128655380),(1516,1153054003207970897),(1517,139103590645929),(1518,9003029041897000100018),(1519,4612100396326712680473),(1521,1085498366040080493),(1523,1441249191900200992),(1525,8296352310013454361379438493581316),(1526,134153036538020),(1528,990895284665188492),(1530,58035080926042198874169369),(1531,2040021),(1532,37783433282889047305846804),(1533,37783433354950489835978772),(1535,8486475169086804394118),(1536,14610298737421724516418),(1537,1117016417613070540),(1538,136349240860804),(1540,4612122914324849532953),(1542,1157562001888608368),(1543,1126021967399051474),(1544,140202498285778),(1546,1824030971037630470),(1547,9372067519907589595302),(1548,11363577184513824161817),(1549,3122448734760324327811773082520581205555052549),(1550,1126004373065261234),(1551,1031448573777313925),(1552,1720444882952634419),(1553,1855536379099578400),(1554,1751936540138848260),(1555,1116998822943662096),(1556,122058542678163),(1559,1153061708783009985),(1561,7674777876553801015432),(1562,2089141),(1563,15385147574504980783196),(1564,15237452008780970213426),(1565,140204511707358),(1566,2007230),(1567,10330415389651463372805),(1568,990895282853150867),(1570,7674638263316085088398),(1571,1873533183275270176),(1572,115465033918169381509677135),(1573,1144031964371361887),(1574,1126034062429560979),(1575,16712106137),(1577,16711876821),(1578,16711852185),(1580,990912327162527892),(1581,17181909145),(1582,14496768148),(1583,999887088206897294),(1584,19647332235247982129479712),(1585,123314344747336099095494722),(1586,14020088513050473963612),(1587,1121515615502409814),(1588,136900540309652),(1589,16711876789),(1590,124523528879920603478753297),(1591,16711590041),(1592,314474553079800153585719427120),(1593,136903761657952),(1595,11806353092076257017881),(1596,13134568226422339821604),(1597,72544293960510362747142292),(1599,7969952820925654245509),(1600,1715922041267961924),(1602,1441240395807178812),(1603,16711868629),(1604,13208364209916567248966),(1605,124825649627337670324174870),(1606,9445881489759759761553),(1607,140750441906321),(1609,14093884496544566927454),(1610,1720444884026613847),(1611,1153054008711544992),(1613,127008962560135),(1614,16443228326),(1616,633897844481704544924962390160),(1618,1013430327178879174),(1619,118761685827731),(1620,12953559214),(1621,140754603163873),(1622,16712106209),(1624,9445746394416664912032),(1625,9335065929974743187652),(1626,1144046262788087982),(1627,314470321470415540720478142508),(1629,279807698323500495343442067494),(1630,1035932928931324038),(1631,16711876798),(1632,38388006967746293205008422),(1635,108203546882508916916019270),(1636,9445746396616225038496),(1637,9445872500154570481824),(1638,762659319474267695125717221380),(1639,9445746396066469306528),(1640,118757994471557),(1641,14020088513050473963580),(1642,1071983720075149383),(1643,16711983320),(1644,136905372737752),(1645,1153059506269577376),(1646,1153027620096704657),(1647,127006345150639),(1648,1540347076876484630),(1649,140200686010534),(1652,15503605895),(1653,999903582626250897),(1654,936845490254913671),(1655,1153054011597529264),(1657,13208364209916567396390),(1658,115465624213973144286584926),(1659,9445746396616225063057),(1662,1099010815599329485),(1663,9445881516150320775340),(1665,16712081633),(1666,12987079838376621940768),(1669,140204712845505),(1670,11363649242107861958661),(1671,1139529467276443853),(1672,136354408882380),(1674,981897982156210240),(1676,7674638256168252801157),(1677,1144034165945630846),(1678,936845490254913669),(1679,8043699247229109936261),(1680,6494033124651959435400),(1682,12987016787981905797152),(1683,126035018141782973071532082),(1685,9224471041622993944754),(1686,12987070831176964505632),(1687,14020097521898996146236),(1688,940910600596194861120471334972),(1689,102266461036689),(1690,140204713058535),(1691,208915598762076),(1692,118761685901510),(1693,1711436584052031547),(1694,1117007068609527953),(1695,115464222261428487545389103),(1696,15503605929),(1698,3099395315889445421062),(1699,134153036538004),(1700,14899929301),(1701,1148557009375576286),(1703,114859759342597481028755488),(1704,1711436584052072507),(1705,1004420927289540672),(1706,13208337187768711176199),(1707,6896281739058667973788143892611076),(1708,886471457437845056170932953120),(1710,1459212464192790532),(1711,1135029716073300092),(1712,13134568226422474448964),(1713,210015244607582),(1714,519972560299795235629690440237428496515116),(1715,14020088513049668362285),(1716,130857387704535),(1717,1085476375001964680),(1718,115465402853049207104331808),(1719,11806488233050628382752),(1720,108312969494662),(1721,1026940575633997924),(1722,1391629878721429524),(1723,115465402853036562720612384),(1725,1720444884026376251),(1726,66800826171964430826479758),(1727,981902929958592644),(1728,9445746396616224669841),(1729,132506655146159),(1730,981902380337037398),(1731,1801509124409081902),(1732,1013431426019229760),(1733,1711471770773463132),(1734,1148548762098712766),(1735,122060220833990),(1736,76473561164703736517722281),(1737,1148550411030372524),(1738,2535581006341135292622127065735221),(1741,886432171481282662989499785254),(1743,136355616866513),(1744,7708157486397782161131526119137362),(1745,1585320401323024416),(1746,62871005569952444725706888),(1747,38388006895683750760775712),(1748,122408425186410819356295234),(1749,119688342092277903713206338),(1751,1004420928631717972),(1752,140754603163870),(1753,28412966877236173258014740),(1754,12987070831177568526368),(1755,314474552489441282384118153236),(1757,29319919473846178935898120),(1758,1040453574143295654),(1759,1080983771162443888),(1760,118761014304901),(1761,1711436585126035547),(1762,972891882010058887),(1763,8412688191692588777604),(1764,118761216065669),(1765,8412688191693260423366),(1766,73752444949314404689027219),(1767,29319919527918515347783700),(1768,77380661420845722727334094),(1769,981901280825409620),(1770,9445881521099398430892),(1771,15503605935),(1772,7748506940007999354957400151801950),(1773,1148554810553671896),(1774,16980582625),(1775,7261894951168312449307894763348000),(1776,11806479192864883843104),(1777,1468220762757849127),(1778,9445818456959444811989),(1779,11806208974138261053457),(1781,1148550411634622662),(1782,12544240884268098854917),(1783,14020088513050138124341),(1784,1153058408234393753),(1785,136905372664001),(1786,9445746397715736682656),(1787,1153045214162182304),(1788,1711436585125814331),(1791,1148554810553540824),(1792,1035950524204638342),(1793,756688859836784772),(1794,127008090284179),(1795,76473782561672966145056988),(1796,7969750136399884132498),(1797,1144046262788145329),(1799,1148554810553467073),(1800,29319919527919614859411478),(1801,855780147206504593),(1802,139104932790465),(1803,161631296610313),(1804,139104932995288),(1805,118761685827750),(1806,896308694622478468),(1807,140204444623064),(1809,950343643813716100),(1810,34156139369260889183625233),(1811,1661881594988331040),(1813,118761685311583),(1814,309514329740872988338164072470),(1815,76473782561666368001245357),(1818,92369245610118),(1819,1121527164602957921),(1820,1458351),(1821,140204444647665),(1822,1121526065091354820),(1824,99517077823622),(1826,16980582641),(1827,56494705102122083274512523221138948116),(1829,12544200348022960726041),(1830,98967992909876),(1831,16980582593),(1832,139104932995301),(1833,1121523315238371524),(1834,314473646385435442613838397520),(1835,12617996332616565071891),(1836,16712106199),(1837,140754602934465),(1838,869299194305134737),(1839,9445746396616225063105),(1841,1581225),(1842,13134590746619634556964),(1844,9224493560170953719986),(1845,9003002018649834406021),(1846,9187469459386929922181),(1848,140204377366732),(1850,1153061708514443439),(1852,120960776315013),(1853,8302034753247350751377),(1854,8302034753247350358161),(1856,140203236540623),(1858,92919739654279),(1859,9445881516150522241214),(1860,1031443076219551892),(1861,1067452079008948356),(1862,118760209064084),(1863,1040450275608395912),(1864,1153061708514320574),(1865,127008962683044),(1866,129757741752484),(1869,118761685926095),(1870,136904097587413),(1871,36875853429412795251048468),(1875,9002984002601856114836),(1876,140204444623077),(1877,136904298733721),(1878,118761685950599),(1879,16711868597),(1881,1121530463808921815),(1882,140754200338648),(1883,1153045214564942040),(1884,73752592523266994566897812),(1886,15385134050510213890067),(1887,1387190604416909365),(1888,12987016787982039588881),(1889,172881056005580874663032708443925809012742),(1890,1085486271345229960),(1891,118760477499525),(1892,15101255815),(1893,8302034753247350726816),(1894,1031445275444158612),(1895,9003002018649833898131),(1897,1031443076219043987),(1898,1099005318040944804),(1899,8302025743848535875744),(1900,1013431976714764496),(1901,1135039063399170237),(1902,1121517267924459673),(1903,140754200461527),(1904,15680241429891399680048),(1905,4612122914324513988628),(1906,38387453493361538668937248),(1907,8892253978219376681096),(1908,1153061708514320560),(1909,104466155307150),(1910,1031443076219535558),(1912,14698610903),(1913,16711983329),(1914,122060489294039),(1915,8449559153044570308740),(1917,127004935749768),(1918,118757994471559),(1919,118761685328007),(1921,141304358822057),(1922,123709890871443),(1923,16980582616),(1924,136903627620505),(1926,16980582553),(1928,1148555359436914863),(1929,1148550411634393254),(1930,38388006945224996063715360),(1932,11342651525),(1933,127008962560169),(1934,38388006954232195318513696),(1935,38388006954232195318456352),(1936,1139543212715376833),(1938,123709689569415),(1939,1153061709319880876),(1940,7969889740290744451206),(1941,77380587633871626241040558),(1942,779215655408902277),(1943,1468229559052197894),(1944,7748752081750438496603893685411872),(1945,74961075454363176883257360),(1946,17181450409),(1948,1540340480276619286),(1949,247614304797877565876598923268),(1950,16711950517),(1951,9408911456363406213310),(1952,16711950529),(1953,14093884498193632993367),(1954,140204444229813),(1955,137451705696443),(1957,4612122914324849532948),(1958,1031445275242807444),(1959,134706148204710),(1960,792728653515522181),(1961,1067471872701530248),(1962,9003042556543770403012),(1964,2007233),(1965,12987016787981436035104),(1968,118752692199493),(1969,1148557009912447198),(1970,9335178535360133865660),(1971,1581222),(1973,314473646385412920766806753312),(1974,14020088513049064382509),(1975,140204511576175),(1976,11363649248705133256724),(1977,1022438075987951764),(1978,1585320401457225760),(1980,96768365756551),(1982,136349710721158),(1983,8276094660117651752209828521984032),(1984,12876304794493026664514),(1985,262463237744553761983627837444),(1986,152464114477142015958780054190553332850734),(1987,15973802150),(1988,130857387729065),(1989,628946386445504106124769886382),(1990,1139514621721723049),(1991,208924121587804),(1992,1085498366040055973),(1993,38387564200851427920691238),(1994,2435051291319650533380),(1997,3910970977696532979718),(2001,14093884489946423287870),(2002,13134824936549372452965),(2004,1008926177124515936),(2006,16980025497),(2008,122060287959187),(2010,1067474069577007252),(2011,12752093353),(2012,8117526774614708363397),(2016,127008761233543),(2017,14093884498193834369086),(2018,136353267941531),(2019,972891881876037777),(2020,12953469100),(2021,227056332455986),(2022,1031445275242807317),(2023,136900540367001),(2024,13577312604388730724423),(2026,101552757571491348361781273),(2027,1711436585126027349),(2028,972895731106242695),(2029,14093884491595489198127),(2032,891803995416363143),(2034,119688268305299409180672066),(2035,1139543212245418148),(2036,1153061709118423233),(2038,12987016787982039916561),(2041,15100747921),(2042,1035947774888738918),(2043,1153061708514443436),(2046,119860593524904),(2047,6494042131851214160008),(2049,16980025365),(2050,108209708009455645025157143),(2051,7231862348606625349765),(2052,14020088505352482988085),(2054,114859316620739711664037924),(2057,14905446628856040955950),(2058,8264952076524132671509),(2060,9408979020804787773621),(2061,1878099459092267090),(2062,13134550211474074664996),(2063,15237582630763826569278),(2064,8855247886883912065045),(2065,8412526029114077519893),(2070,10330320810210796642311),(2071,132503634845865),(2072,9335043388883304874129),(2074,14056991010046415265854),(2075,1564844),(2077,14496899225),(2078,139103321989289),(2080,1126034609769251003),(2082,1098981675319533737),(2083,891808944829300871),(2085,1067465824917815432),(2086,815235105438089240),(2087,1932095923027591238),(2090,15235268774),(2091,382845004546236437),(2092,11806425149670295044143),(2093,15503532179),(2096,15503630505),(2098,8701468188776658409987367395074069),(2099,127006345150633),(2101,102266125492391),(2102,2150175607069896720337864199553028),(2103,8412688191693192757380),(2104,15089819494548301324294),(2105,14093884496544566591535),(2106,9372026980363983503529),(2107,1012738318503120918144163717124),(2109,122057469034656),(2110,140753663172777),(2112,3910998008641085620268),(2113,8412526042313049579686),(2121,3023169),(2122,1121520014353891380),(2123,111225344864161882049978405),(2126,17114800353),(2127,136904298406036),(2128,8438495061204280295303905735229444),(2131,13023910283276955811888),(2133,34155954870289456265691158),(2134,139654084747433),(2135,309514329408786528776199782420),(2136,1135006621899997308),(2137,9482747976646218530880),(2138,9408956502806651158732),(2141,1139547610023706840),(2142,136905372737689),(2143,1116985627528806532),(2144,9408956501706602660044),(2145,132506520756388),(2146,1148554259522642124),(2147,9150557952441813450884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2671181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c6eb829306c1 0x277478d862b20ea 0x65c0578a7b01ee 0x29ec044855b145e) (w 0xb0207bc0af12aa 0x14f4601414f8d26 0x58404b8fc485a7 0x3d9430382d302ca)) (q (w 0x6fc0e4832b029e 0xbce16a851702f6 0xf0c33e838d0545 0xbcc3fa88b71926) (w 0x1154130823901f6 0x17344ee855b1326 0x1b6c30b89f3074e 0x277211cc0af0066))) (q (q (w 0x12130c0af05e6 0x23c60d88db1bce 0xcac3b881650552 0x391c0df88270456) (w 0x27cc36d851702f6 0x1fa43c9855b1326 0x264c22a80fb0fea 0x148c057803313ba)) (q (w 0xa8a179c5310a5e 0x134c1798b190f4a 0x148c297853104c2 0x115436d8a070472) (w 0x17344ee855b1326 0x27fc4f98033074e 0x3dc4f48a2f015e 0x23ec53d80890ab6)))) (q (q (q (w 0x3de057819712aa 0x17344f48a2f1575 0x27fc4f98033074e 0x1a3435289dd015e) (w 0x156c0cb80f70d12 0x2bc53d89550112 0x29ec0578b9a8113 0x39d438740898112)) (q (w 0x1724209864081ef 0x74c02890470776 0x3eb404441978736 0x7a4333870e8473) (w 0x6b40e781cb1b22 0x2bbc5f68c05132a 0x373c27283031426 0x22429586a908aa))) (q (q (w 0x27a20e5c0af1272 0x2e44ff85cd215a 0x5bc49c83a70396 0x1b6c4e7823911f6) (w 0x281c044803313e6 0x2bc49c41cb815e 0x4b609681ca8473 0xe9c2e6906113d1)) (q (w 0x22401989f30472 0x4b6057812d13fe 0x72e81b8ceb20f5 0x22436d80b91271) (w 0x3c9a096c0af025a 0x1c9435489bb2032 0x21d42fb42618602 0x4b413089fe85e7))))) (q (q (q (q (w 0x2e4a130c0af0112 0x4112180c5570c6e 0xae4196883b05e2 0x2e42e689e903a2) (w 0xe9c35486db0516 0x22409689f30066 0x2261308239015e 0x37d2057c12702c1)) (q (w 0x294419f40b98a8a 0x8e61bd83b8825b 0xeda05fc0bf1271 0x2f4a130c10d00a6) (w 0x2c9a178c5870c6e 0xb4c2bd43378c3e 0xe4c180436b82f6 0x23fc06989588603))) (q (q (w 0xe360448ba30e46 0x253c04185cd1299 0x23ca1d3c0d3038e 0x23d402083ad0b9a) (w 0x1cdc81080bf074e 0x408c1c68ba30112 0x81c3db40418112 0x3ec1868b79179a)) (q (w 0x253470886c91606 0x22f40e384e50426 0x4084295906517b6 0x1c2c391873712b2) (w 0x5bc0658941129e 0x22422a80d101a6 0x3f20e3c0bf0066 0x11545c48a170716)))) (q (q (q (w 0xa4469940fd8a56 0x158a1c6c2b903d2 0x6fc3ea84e50852 0xe340e181c90b7e) (w 0x230433c830900ea 0x3fb43818b03192a 0x2e744338845117a 0x16b407e882f1442)) (q (w 0x39141d6902111e6 0x33406a88ff0a56 0x71c47a88e30de6 0x10405f80330112) (w 0x692019c089202a 0x22406984c102f6 0x1e5a020c0330e72 0xcc02087390982))) (q (q (w 0x31c63480be8067 0x3e32019c0330112 0x31c34e8d470516 0xce05f80330112) (w 0x2fa020d0030111 0x255406988fb1736 0xce02080330112 0x10612c82530f79)) (q (w 0xaea044c4351dad 0xe6c1b040bf8d2e 0x16842cb883a81fb 0xc2438441a58e4a) (w 0x172434b86150582 0x29145c483850b8e 0x12420e3c52b1442 0x1a2437a43a78b66)))))) (q (q (q (q (q (w 0xa4417b43ad8d1e 0x74441d82b90d2e 0x13261249074880f 0x134e0f782d70045) (w 0x2d9a27dc07711f1 0x358c19087031ada 0x19ec42888bf1eea 0xcc494457b86b6)) (q (w 0x165e51c81088b1f 0xa922d0c99d1511 0x16b614380f91aea 0x1eea2f1cd6d0ead) (w 0x165a19bc9f1066e 0xcda2cbc45d01f2 0x1219bc2d705ba 0x17de7b882a9034e))) (q (q (w 0x1f1c79784cf0921 0x1d8419b4639900a 0x133c07d8492866f 0x24e231cc7c70c72) (w 0x19b62c7866797ee 0x15da337c9f1067d 0x429c2b446a9887a 0xe6c02f8fe08de7)) (q (w 0x2844084475783b2 0x307c01884828f2f 0x34d44d847a58702 0x3cc42b448079356) (w 0x12dc2268cf6901f 0x20be0bd88a29037 0x27c419f87610681 0x21b625b8d808ec3)))) (q (q (q (w 0x222e03d80f102a1 0x2ca44cc09102c9 0x228e0488165081e 0x1a9c303837d0b55) (w 0xcc5ea89ac8b57 0x7447818c16916b 0x1e3435b83d691ab 0x1a4c6a043d78066)) (q (w 0x247e019878d0dea 0x39c43908c112181 0x249e30686030ea6 0x17ec2d583310ea5) (w 0x404c3b181a713ba 0x67c49382050456 0xa4437c82a50546 0x53c14186970d32))) (q (q (w 0x25bc4c989f30582 0x8a43418ba88663 0x22845b480870012 0x171438384171172) (w 0x1a3c35f86cf153e 0x14ac301902f0df2 0x40dc1928a070ea6 0x3ec1988309065e)) (q (w 0x744019878d01f2 0x148c79c4009923e 0x2c5c3a98f110b96 0x1a5c0a78927040a) (w 0x1be416082910d32 0x744019878d029e 0x4243c88a21123e 0x281a198c96f02de))))) (q (q (q (q (w 0x2884184832f169a 0x5bc0848791148a 0x15ee22d857a8b57 0xcc20fbc1f71b0d) (w 0x2fdc4b780090b56 0x2633688b50a3a 0xcc628385191141 0x20b4184812d140d)) (q (w 0x141e15182830582 0x281a2d5c23d0409 0x141c141852b105a 0x25bc0b781d10546) (w 0x22d400482d517ee 0x5dc0cd40098cda 0xa445a48225040a 0x27418488db0582))) (q (q (w 0x247c16a8343067e 0x15a402984e50846 0x25bc0b7810f0aca 0xcc3c683d70d6e) (w 0x15ec0e343d783a2 0x16bc50387530c8a 0x2652283c96f03a2 0x236c3ab82f71e5a)) (q (w 0x1a5c1488293085e 0x141c0d2882d13fe 0x7920d2c1d10ad2 0x74417bc2210436) (w 0x86410e81e48a0f 0xa4410285070df2 0x281c366882d1e22 0x14740d285230a56)))) (q (q (q (w 0x25bc0b7810f00a6 0x21343f483d717ee 0x1f4c58787710f32 0xcc3c680090f96) (w 0x2633688b503a2 0x22d40048bf7139d 0x296c35d40098cda 0xcc3c6800912aa)) (q (w 0x1b3c68788a08013 0x343c3ac41a58d22 0xb0434b8699153e 0x1bd43788225206e) (w 0x74425b8a8f034a 0x2e1c4d6850f170e 0x65a0f2c0330f1a 0x31ec0788995180a))) (q (q (w 0x2c7404481a51eca 0x12dc2878b8702f6 0x2a7c73580fc834b 0x3f634b86990526) (w 0x12dc07e83890349 0x1e345c389ad0a1e 0x69639e87270066 0x3f410ecdd71719)) (q (w 0x26b40d2850f096e 0x794019878d170e 0x3d9a004c66d0012 0x19b400480fd83a2) (w 0x69612c89f08013 0xb020f2c1b7183d 0x1c0c18486151466 0x14ac0e3867b0642))))))) (q (q (q (q (q (q (w 0xd8454f41c7948a 0x13247c4438986ca 0x13260ab80ac87af 0xd0a283d0130bed) (w 0x167a2bdc33f034a 0x1a44703459f803e 0x404a2e5c6011a1e 0x19b63b0857b03da)) (q (w 0x71a0cbc065032d 0xa1415146f183a2 0x185466a84908e4f 0x23ea190c7090642) (w 0xcc00488eb17ee 0x1d6622683bc8013 0x31023b0c0e1112d 0x3844ca48b581c2))) (q (q (w 0xaa41048342923f 0x1d4619492785ba 0x1a9c28e82889377 0x122e25b848a8513) (w 0x12224f2c4b71d99 0x1a3c3488a9f0746 0x1a5475c8f729423 0x1a9c05e870f1b06)) (q (w 0x31c24540bd8a3a 0x24063850f13ca 0x143c0bd89148917 0xcc4d689cf0916) (w 0x5dc0cd83388917 0x2b945ce88bd0786 0x108c21287c70c72 0x3dd42b4866d11b6)))) (q (q (q (w 0x1f9c4228565178a 0x27fc28e86f102de 0x16bc4f9899312de 0x2406380bd0a56) (w 0xcc4d689390916 0x12dc0cb889c8337 0xd641ad8490832f 0x1bf406381968673)) (q (w 0xd6e6708488832f 0x66c37e81970ea5 0x26b20cbc9390012 0x273a0cbc1970066) (w 0x65e0cd81970e7a 0xf0e5c6865f0df1 0x1a4434a86310b8a 0x7341e185c88917))) (q (q (w 0x12245838a110746 0x1a9c0e8851d0916 0x1bf42ad8753018e 0x31da1e1c033135a) (w 0xf0c49c463193e2 0x65e004819b032e 0x25540cb80fd1271 0x1b3c2308c0e81fb)) (q (w 0x235435b41978a3a 0xf0e5fb80fc8337 0x24a207ecbd501f9 0x3f607e80330786) (w 0x2b8a083c1071ba5 0x27d414443c394b6 0x3f450342898d9a 0x283417b860e8c73))))) (q (q (q (q (w 0xe8c1b88787171a 0x1a9c2448b071e9a 0x2c1c1d7851d0d9a 0xbde28e86a70912) (w 0xb021d7c3710911 0x1a6434a85c50e26 0x24e414481d105ee 0xa2631c8009018e)) (q (w 0xbde60e860d0409 0xa2601982891359 0x346c5c6865f155d 0xdc40ef81cd0b92) (w 0x122c58384890746 0x34d435381d1017a 0x24063893d0a3a 0x201c07e82891a6a))) (q (q (w 0x3f401982890c8a 0x3d8a05ecbf70013 0x41a0e6c6370aae 0x27d40e68b8d1216) (w 0x26c439186cd0d3a 0x2407e8033017a 0xbc01680ac8013 0x2f622d8492805f)) (q (w 0x40c207ec00911f5 0x1a9c35d410782ee 0xcc47580fd14c2 0x96c46140fd8012) (w 0x77e04580ac839b 0x226a144c7bd0c51 0x288451e448b94aa 0x4243c98791161e)))) (q (q (q (w 0x57427081648c1b 0x2e22270c08f1146 0x484087460f8d06 0x18a617d864c8243) (w 0xd8a31cc6911965 0x1340b2464d8026 0x1b3e1bc8fb8809b 0x168a134c2690409)) (q (w 0x12f4744470f8bca 0x201e1ca83b88f0f 0x5dc68e8ced1031 0x13f67c084fc913b) (w 0x228e30c838714b1 0x203e5228a21101d 0x2c9246acd6313f5 0x242e24884930086))) (q (q (w 0x245622284391ff9 0x9861c2848f04c1 0xef24f2c6171929 0x1d9a4fac377097a) (w 0x30ca508c0cf0192 0x1c9407b4a138872 0x28be5278a7481ef 0x3992519c377076d)) (q (w 0x3c3264a398532 0x30fc0d3859e8c9b 0x28f661f87628b3f 0x293e2b28f7509f9) (w 0x3dcc37c80c70235 0xa9208dc68f0d4e 0x294614186991f9a 0x172a531c1871245)))))) (q (q (q (q (q (w 0x172e25b850f0d4e 0x3a353c4611821 0x125a536c4370886 0x395a53ac0fb0716) (w 0x64473e4a7b88ba 0x3ec1c58c8a9513 0x134e14284d2951f 0x25ba557c27715d9)) (q (w 0x1f0255dc7370e7e 0x18fa3c1c25d0f06 0x1c5c2e447c1882e 0x2c1435b47179b7a) (w 0x2722560c1d11e06 0x12b46ff4aed89de 0x35a4388849895df 0x396435e86890d16))) (q (q (w 0x26e44fd83970962 0x1af2582c9e313e6 0x27dc60489690e5e 0x321c4d384b11502) (w 0x340c31f4b1993f6 0x1c6424c832d082e 0x37fc343868b0e3a 0x1c6625685410e5a)) (q (w 0x2c963518e591371 0x272458c8c35129d 0x27ec4dc89f30e32 0x2c6647a8b050b5e) (w 0x27ec4f984b51501 0x16bc38c89f29503 0x16fc4308f8e8e33 0x269c1c281c309de)))) (q (q (q (w 0x175c254849f167e 0x27242aa89f70bb2 0x2c6454084b30e32 0x12a64dc89fb160a) (w 0x46406c8eff1025 0x12bc0c6811519a2 0xc2429187088e33 0x3c1a430c2bf167e)) (q (w 0x1c645764a81896a 0x27ba38cc5db18ca 0x37bc4b487190e8a 0x321c4eb894f134e) (w 0x22dc5118cd718d6 0x175c2ed85d50e12 0x27dc7848309096a 0x1a2c35d47199502))) (q (q (w 0x1c642918a818936 0x1c6625a86bd096a 0x27ca576cac70e09 0x1a2c24c47198e32) (w 0x2a062568a80960b 0x26e42a189b913e6 0x176c57a87049633 0x2c944f94b3f8bae)) (q (w 0x121e2438b30964b 0x2d36258816f12d2 0x13bc34c8e6d134d 0x22ec3708b3f09ca) (w 0x175443188671446 0x37cc4f74b3f8bb6 0x38544fb8b3f1206 0x302464389a6967f))))) (q (q (q (q (w 0x27da59fcb3f12d2 0x6744eb8b3f1e0e 0xe5c4f183850962 0x16fc0e182bc967f) (w 0x148c6b188b910ca 0x2cfc40982931f62 0xe141cb839913c6 0x176625885d90bae)) (q (w 0x27dc4d385231e29 0x1a2c34e86a10932 0x34c08449e38baa 0x17644f18e58967f) (w 0x253c4f984b1169a 0x23d458c89c9164a 0x12a64dc84a90e32 0x37ba2ecc5e71e29))) (q (q (w 0x1d0c50047198bca 0x151c35449e393a2 0x2c6634390408d53 0x3ada592d0930cb1) (w 0xa1c3fa45038a06 0x6144ec47f58d06 0x2d3602782c093b3 0x14e43a084ab0a05)) (q (w 0x251401989468a07 0x26fc019878c96c7 0x1d044ae892a96cf 0x24e2281c1870a06) (w 0x25744944b6f92ba 0x1d045b78a7d0972 0x140c019895d830e 0x2dbe1c884988a07)))) (q (q (q (w 0x25745bbc0331255 0x12ac5b7495da07a 0xccc5314b6f8a7e 0x14fc6fa4a63a07a) (w 0x332c7fe853f8956 0x40f4281874114c6 0x24a2281c95d0956 0xcc6e9474196ee)) (q (w 0x1a5424c495d9b0a 0x11ea531c6a50b52 0x1e6c068810f003e 0x2dde4238a9510a2) (w 0x422353c5090d4d 0x1eda00dc10d0036 0x2d25c1cd4f1aa2 0x355a5c3c44f04ea))) (q (q (w 0x37b4084810f0076 0x1be436687529727 0xbb40974b958dee 0xfc2dd412f8da2) (w 0x9441298432807f 0x1ef443a85f885db 0x17e62148bce8867 0x75c44d82491f0d)) (q (w 0x40ec494489b83f2 0x32aa5cdc10114c2 0x12b466c4b9f8e5a 0xb60168b749747) (w 0x67c33e87190b4d 0x1c6616f82a90546 0xfa61e383e91f15 0x79c742806b0711)))))))) (q (q (q (q (q (q (q (w 0x26025d4d05b03a2 0x152c36a4ac19582 0x3a2c5e84bc58aa2 0x316a5e7c69f0b52) (w 0xb7c19e4bd38e56 0x14ce5398532867b 0x3cfa539c5151d95 0x10660b28419083e)) (q (w 0x3322558c68b1561 0x378c2db4bd58a1a 0x13a46e14be18b72 0x215c63c8d0c97cb) (w 0x195a5f4c1a7161e 0x173430b86c11496 0x7c7ca4a4b8bce 0x11c623886e897db))) (q (q (w 0xd0a5f7c17b0fc9 0x1f925f9c25b02d6 0x12b424c4bfd889a 0x12be2578b389807) (w 0x8765a4821d0ded 0xd8c1b084b10939 0x1d8a5a4c9951673 0x1902603c0cb01a2)) (q (w 0x302e2e385c3048a 0x303e600880317c1 0x2dca609c07f028d 0x12ec4ca4c178d3e) (w 0x120435089949837 0x307e1b1835f1836 0xecc1dc807508a1 0xd841af86451857)))) (q (q (q (w 0x144440c83c9079e 0x265260dcc1b183e 0xd943228d73182e 0x2d2460d895d06be) (w 0x307e1e783c907aa 0x34543608195109d 0x13bc0698c0917f6 0x13042638fa91122)) (q (w 0x191460f85e7132a 0x20e46c284551032 0x2d2460d895d1086 0x6561e783c907aa) (w 0xb7c5f9816b0ebd 0x224400b883d01a6 0x14c03b80751e82 0x65445083b91856))) (q (q (w 0x306c41c895d1086 0xd841af86451032 0xf241e783d51692 0x191479e8c2a802f) (w 0xf241e7836106be 0x22220cac017112e 0x20c60b88350b9a 0x65425d883912ba)) (q (w 0xd7c40983650c8a 0xf545a48d8506c2 0x265400b83c9079e 0xb4415d40179032) (w 0x1d7e3468aea832b 0x78224ac67b0929 0x3d545b94813839e 0x3243ad48898766))))) (q (q (q (q (w 0x160c5848dde8eb7 0x1d3e396874e9613 0x2d266df800f002d 0x306e2208f25002a) (w 0x15e4325857f0a76 0x77a325c4c10e5a 0xe4c6e54c1f80be 0x19f43418bf89857)) (q (w 0x40323e7c7cf054e 0xc425fccb0f1446 0x13bc5044311845e 0x30c65fb89b0985b) (w 0x13c42b54c33940e 0x310e3a2870a9883 0x168a628cbf9108d 0x9946544c578bfa))) (q (q (w 0x318616f8c6098eb 0xa8463cc67d19a5 0x217c42d8771115a 0x314a63dc5e71cca) (w 0xa441024c7d8972 0x14240074c839f92 0x1abc6e64c8b8a36 0x40b412e46af88c6)) (q (w 0x1e143b187c301f6 0xd0c19f822f0f76 0x52416781509923 0xb3e29c8ef482a3) (w 0xa9a64cc69f1da9 0x216c3b888ad18f2 0xa9e2f38e6510be 0x1b0c27988711975)))) (q (q (q (w 0x179c66986e91212 0x121242fc5cd0b06 0x8ec7f044858a12 0x8ee0458b6109c2) (w 0x3862270c5111351 0x82415449a98962 0x1814193420b8416 0x2d862958da6864f)) (q (w 0x3a64fc0751189 0xef2651cd7f0722 0x10446154c9f993e 0x30ae2e18c0b078e) (w 0x1b52571c4b115c5 0x32ae26c840f07d6 0x240a650cca10e35 0x36484f4caf8692))) (q (q (w 0x36ac3638c929967 0x200640088030f7e 0x70c1c28b330581 0x303a599c5b90b6e) (w 0x2d8a607cf5b1ab2 0x255e4ab846d15c6 0xf0a571c7371769 0xe5c6e843c392ae)) (q (w 0x2bbc58286870722 0x255e255872d0a82 0x117c55b8b6f0da9 0x302a55bc4c10d42) (w 0x2bbe1cb85870db2 0x2bbc61586951551 0x191455a8397156e 0xfc40164ab78982)))))) (q (q (q (q (q (w 0xb60db85a50b52 0x291463282131295 0x1b0442388451446 0x14ac53442138786) (w 0x2bbe2e68d6094d3 0x11546e74b638bce 0x240c4a64b6f89de 0x2f2a5dac385072e)) (q (w 0x302e4aa872f0646 0x32a45e1825f1241 0x2f0e4aa872f1816 0x14da605c4b11bb5) (w 0x1a2435d4cb9884a 0x335c4aa4cc39c6e 0x382c0fc9082998b 0x30ac2e08393196a))) (q (q (w 0x1aec5fb8cc30d12 0x33144a585cd129a 0x19144908bc312aa 0x2cec5da8c2a8727) (w 0x20c6328947114a 0x1a24350894509de 0x2564360894f0d76 0x2ed61e1894b0c8a)) (q (w 0x2914400c80117c1 0x10a42128cc59676 0x20c6328a4d114a 0x1b044a7894109de) (w 0x2512664c5830bce 0x19144748cc918a6 0xe4c4a58bb5129a 0xf0c5e189591242)))) (q (q (q (w 0xe4e4aa8cd712aa 0x25541c98df312a5 0x25543a2907c8727 0x325c1338ca891d3) (w 0x23a6474892084cf 0x1b047e181590e09 0x31944a541598786 0x2cb452288af02b2)) (q (w 0x5661e186c1103a 0x56423a90651179 0x251c2958455142a 0x2b5425884ef11c6) (w 0x25541e1894f14b6 0x254c1c98bc312b2 0xbe472e415991d2 0xc2415d848b0522))) (q (q (w 0x84c4c888c502b2 0x2b5452d84ef11c6 0xf0c5e189590a56 0x23a44a984b1128e) (w 0x11d20acc39312aa 0x22dc45e8a9520ca 0x11540ac894d126a 0x13bc47189470a56)) (q (w 0x254c52d8ad50962 0xf0c4a7839311d2 0x5665e1895912aa 0x25540ac8f411291) (w 0x174c63a8cdc82b3 0xe4e21385628427 0x15aa245c2950189 0x5e40b047978f2e))))) (q (q (q (q (w 0x9402180d691d3 0x11d42398491142e 0x211c4228a951442 0x35e22a852b0ac6) (w 0x1c822b1c4350da9 0x14144a447a38f46 0x158e4a483eb0ac6 0x2b5665584db1b61)) (q (w 0x32ac77a84b112a9 0x27c010810e976b 0x12c15f402180ae 0xc240b08167014a) (w 0x159c4228a45142a 0x5bc5da89470a56 0x158c65584e50846 0x13741e88159127e))) (q (q (w 0x25541e18ad512b2 0x29625a8ef4813f 0x251405280d7128d 0x256404f88e30a12) (w 0x32ac272842315aa 0x126204fc9550ac6 0x1482052c4a708be 0xfac2ad809f14fe)) (q (w 0x25541e185630db6 0x27c290846d14b6 0x158c2ad86db07d6 0x101a04fc9550786) (w 0x25640f48499842e 0x159e37881d11df6 0x1144125817702c5 0x25643228c3b065e)))) (q (q (q (w 0x27e448286c10ba2 0x282c5f583c510de 0x32c0008567129a 0x11cc23a8921004a) (w 0xf4426584db09ba 0xec452d852108aa 0x32ac4a789410976 0x27c2ad86db07d6)) (q (w 0x21145108847152a 0x5bc21184e50ad6 0x24fc4aa83c30ac6 0x1b0472644db82b2) (w 0x252c23985930dc2 0x1a3434f84550002 0x253c5fb86bb128a 0x2ba226ec3c309ca))) (q (q (w 0x137449045d19416 0x211c5118a95013e 0x5bc21184e50ad6 0x56449f89550ac6) (w 0x315429044db89b6 0xf0c36d83eb07a2 0x136c47185630ab6 0x1cc0c444dd92aa)) (q (w 0x156c1f58451098e 0x25120c4c9550ac6 0x1cac4ac8c5501ae 0x136c47184dd0312) (w 0x25542b184e50846 0x1a5460b409f813e 0x35e25d8e8906ee 0xf4420680a50a41))))))) (q (q (q (q (q (q (w 0x12c477a418987d6 0x27c4a381890daa 0xf0c36d85630ab6 0x27e1f58cab12aa) (w 0xfae2a685530da9 0x11d426dc0251645 0x1a6425044dd88e6 0x158e0228f9a8a43)) (q (w 0x303a036c06d1c45 0x2141fc46f19a0a 0x295448b408586ea 0x18a430186870d1a) (w 0x180e5c6873f1e42 0x18a631985511a95 0x72a39fc05b03bd 0x19c68c41cb82ee))) (q (q (w 0x15f404f8578922f 0x15f614982bc813f 0x19453fc3951465 0x115429284dc95ab) (w 0x118c070848889bb 0x2c6a5dac6ab06ee 0x19525e1c45f094a 0x1b145744adf95be)) (q (w 0xd242e68a58981f 0x2f0c0788760982f 0x2f0e28d83ea8ec3 0x20c45e18ad707d5) (w 0x32a41a543eb8ec2 0x26346548bf08ec3 0x12941f5483184ca 0x2f0e3698dd087d7)))) (q (q (q (w 0x29025f8c6d30255 0x9245b64a418e4a 0x2db6366871d1e56 0x1b7642b8a230db9) (w 0x205263ac2490c81 0x96c218836f0fe6 0x3954638804507fa 0x17341a485b9182e)) (q (w 0x179c36085830c2e 0x27c41f387c686df 0x1c1437186e50a62 0x29144588c951556) (w 0xff636087cb0ee2 0x203a3adc0cf0eb5 0x8642d547f38a56 0x111460f45ab8596))) (q (q (w 0x263418a8eea901f 0x16f4160481582ee 0x126c24f8699070a 0x305e00f836c8b7b) (w 0x125c248867f2009 0xfe233fcb3b1442 0x21b203ec37f00fa 0x13e21bfc1910a22)) (q (w 0x3f021e0c4ff0782 0x11a45b244f98736 0x21b663a85c489ff 0x30c15a82cb1a8d) (w 0xb4415a40c38d5a 0xa2c2c380c30d36 0x37c15940c38d5a 0x8140dc85a5044a))))) (q (q (q (q (w 0x1ab4145858703ae 0x13e2061c2810186 0xe2440c41d78b0e 0x161c0dd80c303ae) (w 0x75e00b88528187 0xae2112c39f1f81 0xcc47642818636 0xcc4df42cb91d6)) (q (w 0x142424042d1935a 0xa44586438988c2 0x350415f81e9073f 0xef2356cba900ee) (w 0x1ab2429c3710886 0xf8457446ad83a2 0xd0c19f86e9045e 0x15621f0cd4f1aa2))) (q (q (w 0x2aaa2acc3c70796 0x11da586ca15046e 0x4940b14b139626 0x2ea641880b496cb) (w 0x128a5b3c69d16cd 0xc5409744a38a86 0xc560c28bfc825f 0x3bb25fec69f18ad)) (q (w 0x1a745714c1f8976 0x10662ab841895c7 0x652219c5d50865 0xc6c47441958522) (w 0x626207818891d3 0xfa2144c5d70511 0x63c41843e987e2 0x16b606485ac87e3)))) (q (q (q (w 0xbb2418c3df120d 0x2e0a0f9cf8503e6 0x34dc1f042ed9a6e 0x241e0708ad687c3) (w 0x5461fb8fb502a1 0xfde149862b03ad 0x11cc23a8d3709b5 0x235646a890a89b7)) (q (w 0x26ea1d3c3a71555 0xb846f349bb84f6 0x7147e583c49707 0x71607d80f911ee) (w 0x17542ed81f51bde 0x2d220fac8f7078a 0x1b922edc1270246 0x268a62bc6c3099a))) (q (q (w 0x124a64bc9b50066 0x29e445c810316d2 0x32ae29586171926 0x7ec0ff863f1741) (w 0x332e3608c649993 0x203a66ac37b0b51 0x12e43a7480f8102 0x3847674cdd8a22)) (q (w 0xe047b985a899c3 0x58a672c6ab036e 0x317c09181470b56 0x17344f186bc8b57) (w 0x277c2ad89f701ca 0x130435089af0d3e 0x1cb43a1886c93c7 0x130435e81d120ce)))))) (q (q (q (q (q (w 0x317e83783a090db 0x2ac44e089e31275 0x339e56089ea93c7 0x32b44f1c93b13c6) (w 0x33b612781e299d7 0xfbe1d983ef1b95 0x39e2017c091005d 0x29cc6514cf18a22)) (q (w 0x138e09384e299ef 0x1406230850110ed 0xb9243bc06f1ea1 0x19407542e59eb2) (w 0xa440168843039e 0x1a7c59886970526 0x3ae50085cd13be 0xa4435d8ad3163d))) (q (q (w 0x27ac6a0868d0d2e 0x38ea075c2e501d6 0x2da4505476f8ede 0x3b947d181f31172) (w 0x26044f58cb7164e 0x2824295899713ee 0x2b4e22a8ceb13a2 0x1e443cd88510fe5)) (q (w 0x20745f6847699f3 0x265c2b487f3084e 0x24ea5f6c52b08aa 0x282c4f58a051582) (w 0x11545f688451442 0x33ee6758a0497db 0x43a680c1b703d5 0x3ec2cb8cf917da)))) (q (q (q (w 0x33ec4e8852b1b66 0x1b4c09387a297db 0x328466d827e8f47 0xc741a8834d0432) (w 0x1b4c2a7871c8433 0x24ec7e78a0484ff 0xd3647e817511fa 0x2fc149802d1085)) (q (w 0x1d441978afb0576 0x28144ef869f0d6e 0x28140758cfb1276 0x438548fd9276) (w 0x28144fb89df11fa 0x3d6435b48fd9276 0x3ac0004cdb940a 0x3ae49d89f719b6))) (q (q (w 0x23f407285cd19cd 0x24ec50289f71402 0x4b416b8ad291fb 0x2fb410387c713e2) (w 0x2d5c6e784ed16f2 0x5bc3b78a090a56 0x274422a899713ee 0x34c49d8a0519f6)) (q (w 0xd3647e8645069a 0x28141a680eb12e1 0xaf40e790b081d7 0x3ac1e1828b1276) (w 0x2b841e18ae7140a 0x51a075ca0501d6 0x4a6053898d0252 0xd361b9904b0b45))))) (q (q (q (q (w 0xeea47ec5570475 0x26746204997872a 0x235c2948525078a 0xfae1f5894491af) (w 0x37924fbc52b1619 0x1ee44bb4ad38e62 0x25de1cd8dc48f73 0x124a570c16f1a59)) (q (w 0x19ec36186c5038a 0x13bc1f541c59442 0x9bc19386d487d7 0x1cac7488cff04fe) (w 0x171420b886c96af 0x1aec344868d153e 0x252a436c1d10982 0x21b44a685cd1de6))) (q (q (w 0x31f44a289210106 0x5ec04f486d929e 0x21b64369094813f 0x32c2134c27504d1) (w 0x2e8c4a3427582f6 0x1a7c7594bed90da 0x12b42a1809e9883 0x3d3a04fc86d128e)) (q (w 0xdba658c6bb03a2 0x300c36a852307b6 0x252c6578385194a 0x1b6435d8ef30d16) (w 0x12b42ad8159127e 0x2adc4a689590786 0x21b44a38bed12a6 0x327a04fc09f0e5a)))) (q (q (q (w 0x148c5c746d58846 0x5bc78c88e290db 0x27c4a48159127e 0x25241f583c2956f) (w 0xc2443643eb813e 0x27c4a48c3d0936 0xf0c360868b07d6 0x1d4433581ea90db)) (q (w 0x2c141dc8bc5006a 0x1b6c0ac8dc91616 0xd6037809f0786 0x34cc0f4887720d5) (w 0x23146e08bc51992 0x254c2f385cd1c4a 0xe4443689591c3e 0x1a24550894d006a))) (q (q (w 0x1bc35d86bd0d0e 0x25240ac893f0786 0x335c4a58ab7013e 0x115c3d9403587d6) (w 0x17c43128cb70f6e 0x35443708f6d0b7e 0x22dc45c8a2310ca 0x1c544ac86c10e0e)) (q (w 0x30f40e185230612 0x329c2be8fb1070a 0x253444b8583016e 0x1a2c4a28aa11636) (w 0x1af45fb894b0d12 0x25044a78cd70d76 0xfac0ac893f0786 0x1cc7944035806a))))))))) (q (q (q (q (q (q (q (q (w 0xd449043eb8732 0x3bdc0158b44806b 0x9646f0457d8d2a 0x264436a45bf8f7a) (w 0xd9c0ac893f15c2 0x314c4a284ef1242 0x19ae04f89490786 0x23142b9830915fd)) (q (w 0x19403a806f112e 0x27c4a48159127e 0x159c57d8bfe8dab 0xe144068959065e) (w 0x56449f816f0772 0xf0c277892106ce 0x251422a809f1292 0x1b5401a894718a6))) (q (q (w 0x19ac42888450fe2 0x14ac78a45679242 0x387c4a589590b26 0x24fc0b783c319ae) (w 0x20c04f894902b2 0xd44a38c53128a 0x159c4a9894f1242 0x1d443898c9c8acf)) (q (w 0x1aec35e8cb103a2 0x252c5b1894c8cd7 0x56442c8cd70cd6 0x159c04f83c30db6) (w 0x16fa36ac92112a6 0x2bbc42a8b3b1612 0x56449f894f0b9a 0x25322dfc3c30bce)))) (q (q (q (w 0x179c6fc85bf0cd6 0x1fac49085670db6 0x254c42488d71156 0x253c4a0816f0786) (w 0x24fc01a89470daa 0x16fe04f894902b2 0x16fe2df8cd71295 0x14ac2398a971b69)) (q (w 0x25144ac84ef08aa 0xf0c35d86a11c3e 0x25240ac893f02de 0x159c01a8947013e) (w 0x1fc46b745678b7e 0x16fe6b28ae9117e 0x1f9c3f7884d0fe5 0xe1450c8c688cd7))) (q (q (w 0x238c0ac893f174a 0x251c4a283c30ace 0x1b5604f8949006a 0x79c10b80310381) (w 0x31a450c85c103d2 0x2f4c4a985cd129a 0x25242c586d512b2 0x20c2b388e3013e)) (q (w 0x253c4a28035128e 0xc41aa894a8063 0x1dc62a856711c6 0xc62b388e31242) (w 0x14ac5d285b31e3d 0xb4482894a806b 0x223c71d8897038a 0x35443da868d0526))))) (q (q (q (q (w 0x2c7268afb017e 0x344065832f1446 0x36d45b78847108a 0x115427786db1282) (w 0xe2c0b7803512b2 0x248404185b1070e 0x56449f84c711c6 0x296c04f89490786)) (q (w 0x253c01884b1128e 0x196460389ca8017 0xb8454a888708ea 0x3d6c51288471096) (w 0x5bc27784290bda 0xf1483890ae8197 0x14940b784550196 0x10a455684dc8197))) (q (q (w 0xb646a88b7f1156 0x13bc2e680cb0d8a 0xcbc5ab40cb82de 0x123c0658953038b) (w 0xe1c2d9800b0a46 0xd44ac89410716 0x5bc4a789210106 0x12c44a384c711c6)) (q (w 0x27c4a4803114b6 0x2e1e18159127e 0x20c01a81c512b1 0x2a74291894f1242) (w 0x238c0b784550016 0x251c0ac893f098e 0xc452d84ef0962 0x2e04f89490786)))) (q (q (q (w 0x2bec149802d112d 0x1a7c1978e4d017e 0x2c4a985cd1296 0x5bc36d803512b2) (w 0x131c47189210106 0x25241e18159127e 0x12c44a38a5b013e 0x2482005c94f0062)) (q (w 0x2554005894d1582 0xb63528e2e8017 0x78c77d821b0749 0x74478d84070362) (w 0xd61cb87168063 0x1d5204fc14f0e41 0xc242de40cb8d9a 0x56634686f8829f))) (q (q (w 0x27a0e2c17b09c1 0x16dc2dd86150386 0x78e2888ad2813f 0x862170c06f1a01) (w 0x84e39a87d90426 0x71210cc4e910f1 0xf445e141c58a92 0xf0e2558cf6874b)) (q (w 0x1ee2027c04f0771 0xfc47ff4025804a 0x23f441a43f19952 0x49c09182051ae6) (w 0x5dc3c48165024a 0x312203c08100fe 0x81441a8461059a 0x244047808b1ae6)))))) (q (q (q (q (q (w 0x155c6b942cd82ba 0x50416644dd8d4e 0x4ec0bb807f00f6 0x151c6b941418102) (w 0x15346b942cd8a7a 0x40dc0a045678aa6 0x2a4210414180fe 0x90412480510153)) (q (w 0x49c0098165073a 0x5dc45a814b106a 0x159c047814100f6 0x4f40af44218102) (w 0x5dc2b38421027b 0x2a20afc08f0102 0x103405940498092 0x92411e804900a2))) (q (q (w 0x49c00981650482 0x4f445a814b106a 0x50403d808102ee 0x8f411d4049811e) (w 0x142462c40a982ee 0x29c023824c827b 0x52c05480b28297 0xb3426e815f011e)) (q (w 0x4f46b9840f0836 0x12404081770282 0x12458e88348093 0x155c0b1404980f6) (w 0x40dc0ae40a99076 0x1fc0248205024a 0x50409e8d730122 0x572024c08102ee)))) (q (q (q (w 0x20d4045813702ee 0x40dc03d804901c2 0x28c40a404980fe 0x4ec7098ca88147) (w 0x5dc051834b02ee 0x2a051c07f206e 0x25946048137856a 0x277c03f90370146)) (q (w 0x27142b389b50066 0x1244d18081059a 0x48c02d88348093 0xb340bb815d080e) (w 0x12447880810ace 0x364245405b80f6 0x35cc102883509be 0x244047808b02ae))) (q (q (w 0x124478808100fe 0x40dc02d404980f6 0x3072024c07f0092 0x1b5c0958295028a) (w 0x22c6b98205106a 0x20403f8091011e 0x5dc0b2804900f6 0x12603f90370092)) (q (w 0x1024574907310e5 0x32a202dca150e0a 0x191c3ca40a3863e 0x13bc23a8bfb152a) (w 0x2b402e892e8257 0x14546b98091087a 0x24ba02ec17b0a0a 0x2c42d5883500ce))))) (q (q (q (q (w 0x5ec21e80ad059a 0x141428a8d730122 0x29545b240ad8092 0x2b209dc98d04e2) (w 0xf5a024c04900ba 0x1760e882b90062 0x26ba056ccc71925 0x75a0a0c9c101d6)) (q (w 0x24da0a5c0f101c2 0x1d142e941579cc6 0x8ee0698ee282bf 0x55c3a2826702bd) (w 0x32dc144415f82f2 0x9062958b6e847b 0xb6c11b80431f05 0x33406a8b8f05c6))) (q (q (w 0x1b045b08f1f1c22 0x11542958241101a 0x14f4271404389de 0x93628885788493) (w 0xeca133c50d15ad 0x368c5c94271872a 0x4c2a68164859b 0x2cc03f843914aa)) (q (w 0x22c40788150156 0x2d544c443d780be 0x1ec1f84407878a 0x10740ae440980d2) (w 0xa1c75e441d82c2 0x10f632186748843 0x2ba2133c4b704cd 0x844154448b9212)))) (q (q (q (w 0x13762728f4c8423 0x76a250cca30941 0x1cbc32041db89e2 0x29bc6f744df8e8a) (w 0x2dac55544e3867a 0x159e59283428a1b 0x1dc45b4860f0541 0x16ae7a188bf1172)) (q (w 0x38122ddc2d70df5 0x2c7c66b45bd8962 0x38dc38586631276 0x198c58f45d38b0e) (w 0xafa307c5870e16 0x31846b8830903b2 0x30c00582830526 0x2bb44b541d9833e))) (q (q (w 0x1b040ec82bb0612 0x197c5e885a51866 0x38dc48086150d3e 0x2c0b78c090b0e) (w 0x183c53841d98186 0x19062c38e370186 0xd7a27fc4ff0029 0x17f410284ff06f6)) (q (w 0x360c34f86410bfe 0x13e42c38e370c5e 0x267a27fc1d90b0e 0x22942308a451e86) (w 0x2f7436b8def0d36 0x30cc00782050d82 0x2f3c5fe85e50bfe 0x185434f84ff1c7a))))))) (q (q (q (q (q (q (w 0x183c3178d831202 0x2c60485871c6e 0x17fc53844ff8186 0x76427f8291040a) (w 0x161c71b860f1b06 0x12fc47041d98186 0x13fe5cd88ea897f 0x2dec7a144bf897e)) (q (w 0x38dc30a835511fe 0x2c16f85871202 0x23822fec4ef0186 0x161c71b860f03b2) (w 0x12fc2fe8c670ba6 0x161c71b860f03b2 0x38f20ecccd70ba6 0x1e945c0838107ea))) (q (q (w 0x32401143818b0e 0xe040eb40238546 0xe062c3869f189a 0x11a636984691cd1) (w 0x182c41d8fb70379 0x541b98e3d1932 0xa4c06182f108d2 0x11a6628856485e3)) (q (w 0x156c0ec87510e15 0x13e40eb82f10666 0x26aa0ecc1d90b0e 0xbc647c8a011812) (w 0x24a40058c0911c1 0x12ec31584b10282 0x1a7c66b81d9098e 0x12c474741d98186)))) (q (q (q (w 0xdec66a802b0e82 0x12fe2c381d90d3e 0x12fc0eb85bd0e81 0x12fe2c384f903b2) (w 0x76425f8b2f1721 0x12fc25d8cd6897f 0x335a0ecc1d91c8a 0x38dc49184bf8c1e)) (q (w 0x16f662181d90b0e 0x1d422e9c0d31485 0x12ec5db83810e1a 0x38dc2ad858709f2) (w 0x30c08080fd0b0e 0x2be2a780ae8703 0x3d0c4b980311245 0x257c2e9881d148a))) (q (q (w 0x40407e89710702 0x38dc30a80c30016 0x1ab449140318b0e 0x2582018c03111ca) (w 0x16f466b80310962 0x29147a1403183b2 0xf3c1498b308187 0xf1c64d8b7306f6)) (q (w 0x1a7c44d84df196a 0x1cec2de85871c6e 0xc6018870b0e5e 0x2ef43f4867d16bd) (w 0xe0633e8dee83b3 0x274226fcc7319ad 0xc426f454f99d6 0x137e5428dee8063))))) (q (q (q (q (w 0x12fc02e84f907ed 0x1a7c2c380311f12 0x382c24c8efa8063 0x171458f84170756) (w 0x31d202ec1d1153e 0x17420b86bd0e26 0x1a2464e8a9f0b8a 0x31da02ec1d10336)) (q (w 0x2ec424b419b8ee6 0x222c45a80168757 0x3c540818bfa87ef 0x19b224cc4ef0d82) (w 0x338400b44bf9b52 0x149451445bd9cf2 0x2bd427145fd8d86 0x2094396893d0d82))) (q (q (w 0x734627868d0bce 0x174470805d1fe6 0x183e79e800a89c7 0x3aac49144e389c6) (w 0x17447084e300ba 0x138e02e8031125e 0x1a0c33d84df0545 0xe04151462b85be)) (q (w 0x2cb43b888af0703 0x24f2317c2df104e 0x37bc69786bf173e 0x2352320c2df0bce) (w 0x24f4321c5231892 0x1394275874f0aee 0xd94615464797be 0xe5c4ab8dc9194e)))) (q (q (q (w 0x25dc37386471256 0x230c33e8191089a 0x28845228bf30546 0x22c445287f10ee2) (w 0x34c260862b0c82 0x179c16f85af08da 0x16f422689768c83 0x22c43f88bf31186)) (q (w 0x144466e893d1a5e 0x190449486a10972 0x248a25cc92f05be 0xc402e84b91e82) (w 0x64c10944b989c6 0x12e625c860e8427 0x12e4271cddd19d5 0x24da25cc05d126e))) (q (q (w 0x2424020464180ba 0x1fa445888d70686 0x1f4c5878771109a 0x235a323c2df02de) (w 0xe5c61546638ece 0x2c1435e87110962 0x12c41cb8cc30d12 0x24a233ac46d1cb2)) (q (w 0x174018867517ee 0x207409580c28ceb 0x14ac22a85d301a6 0x3c3407e40c38d82) (w 0x323c461412b9256 0x24f4423872f1322 0x30c5fa8a9505aa 0x13bc14b85d30476)))))) (q (q (q (q (q (w 0x2a4c65a8c2a8d37 0x330c344868d145a 0x1a6c47086ed189e 0x4ac49d8bf71252) (w 0x17401882971256 0x24ea095c6750c82 0x2fdc3a089290bb2 0x30d44978c4b127a)) (q (w 0x248a2ecc8e102de 0xa2c63785d91662 0xc433a812b0016 0x12e4496864100ba) (w 0x2b04496405d80ba 0x862095c05d1a06 0x27dc3f985651456 0x2914360852b1e86))) (q (q (w 0x866457884d114a 0x1af4344868d1191 0x258225cc1d10d6e 0x3024069897314d2) (w 0x22cc7a145d989de 0x34c4b989611486 0x238449486419812 0x2f1c005864502be)) (q (w 0x38dc30a89010972 0x1a840a0812b0d12 0x24aa33ac05d0d3a 0x2e9c4528a451e86) (w 0x248c49e82df09de 0x2c33a8b9b1662 0x240434684b9178e 0x4ac3448e370c2a)))) (q (q (q (w 0x1a74350814100ba 0x22dc2f144b9954a 0x2f6424c45e3908e 0x11542ec8641056e) (w 0x1bf424684ef01a6 0x12e435b42b78a56 0x20f41ba8e528933 0x8944058d150cc2)) (q (w 0x4ac34a84651c6e 0x329c02e84990e8a 0x330a112c4b1072e 0x2c6c41e8dc90cc2) (w 0x12c41cb8ca7044a 0x17424c87450256 0x207452289f6844b 0x101616d84050512))) (q (q (w 0x1a8c30a86410015 0x4ac39586bb1986 0x257c112873712e2 0x12e602e84990e8a) (w 0x174c32084050475 0x22cc52144059052 0x2b9c18480c7142a 0x81c202800b056a)) (q (w 0x1acc29585af0d72 0x1cac322895f0972 0x2584095873712e2 0x17424c8745044a) (w 0x1db41d9440597ee 0x20a445b8385152a 0x198400584551e86 0x330c63589610c2a))))) (q (q (q (q (w 0x13bc2d784c7044a 0x10144728c551736 0x1d1439b89710256 0x2cf2112c05d0932) (w 0x41340b78db701de 0x33a46258309018e 0x4ac56082b515ce 0x313c14582250e56)) (q (w 0x126439b8e590282 0x2852202cbf700ba 0x14ac25cc96b158e 0x33c0648c908bb3) (w 0x183401d85f68ceb 0x19ac67c8675021e 0x1764186830b0b7e 0x359c27485e3161e))) (q (q (w 0x5bc515821916fa 0x269c4ba89a30a56 0xb7c360899f09fe 0x11d482b84928433) (w 0x16fe2778455174a 0x178e4768b150d75 0x2ab42f1852b0b7d 0x1b9445288ab1442)) (q (w 0xb7c10c84ef1812 0x16bc72c81410d82 0x1cdc09586450062 0x2c112805d0932) (w 0x24aa202cbf7080a 0x29147a1887b20b6 0xb7c27786e5114a 0x2c27c82250d82)))) (q (q (q (w 0x1a8427f86150d46 0x4ac3448e371552 0x101434584990d66 0x1a2c39b8aa90282) (w 0x126420286b30d42 0x170415e44ff80ba 0x1acc34684ff1b92 0x10143448e370cc2)) (q (w 0x13fe24c805d0256 0x2aa40a086410431 0x38dc005861509fe 0x1a2c35186a10d66) (w 0x16bc11284050d12 0x1cdc09586450062 0x17424c872b0e8a 0xc44c0893c8063))) (q (q (w 0xc602e84990e56 0x1760198a4301d5 0x4ae14780e30565 0xab205ec5250179) (w 0x8662f388571446 0x1a8422f84a70901 0xa3e12d8a3a844b 0x75a156c8950915)) (q (w 0x6345ae828d1966 0x101626290bd051b 0x1212245c2dd1579 0x5f439f448588c2) (w 0x13fe3918b6c8933 0x14142dfc0131691 0x16fa2e0c5151e0a 0x320463245bf802a)))))))) (q (q (q (q (q (q (w 0x24aa2f1c4f306d2 0x12c44cf46618962 0x147c2df46758976 0xb5c5d5450b8a16) (w 0x1ab6604899e8d37 0x1cb432580b90b81 0x192e0bd80b98982 0x15b6385856d19ad)) (q (w 0x1d44798bf311a5 0x291c69746b380ee 0x13ec52946b9926a 0x1f5227dc4c111f2) (w 0x13ac24883a7044e 0x3945ef82870876 0x36fc22a83db1d3e 0x150c2a3853d137a))) (q (q (w 0x26ac2c182df01a6 0x31ac5fb89db0016 0x130436084fb0ada 0x57c4f7896d1406) (w 0x148c84e803113ce 0x3ec3fa40e599d6 0x89e0698a170672 0x130466b85431369)) (q (w 0x34c11382a28673 0x314c2b68d30844f 0x2da46978339044e 0x22dc45c87711446) (w 0x13040728523117e 0x203c1d0422799d6 0x1acc7fa88d30776 0x150c2a3853d17e6)))) (q (q (q (w 0x275469788b10fe2 0xc41138c930ada 0x15bc26080e50a46 0x33ac36088250ae2) (w 0xce6635800a844f 0x3f1a113c4c1044e 0x2fcc57788dd06ce 0x22c445587f110b2)) (q (w 0x1141168f9a8877 0x29646798657008b 0x1f2c3e88b3b110e 0x19f427982a310e2) (w 0x334c7eb8df90dd2 0x34c15381a30876 0x26c400585cd0bce 0x15b45fb8c6b13c2))) (q (q (w 0x89c4f6899b13f6 0x39401888250ade 0x89e2608ceb213a 0x15b447886b911fd) (w 0x20942b882b111e6 0x427401884c1044e 0x89e0728ceb0a46 0x33ac11382df0671)) (q (w 0x11463842278982 0x2254484890319e6 0x219400585e70b9a 0x22e463589651446) (w 0x185c49a856d116e 0x259c4b489730d82 0xc411384c11e82 0x3946758523213a))))) (q (q (q (q (w 0x1b7423882a2808b 0x2962072cb0f1446 0x13cc41088711fa2 0x179c3748df91fae) (w 0xf7c43842278b9a 0x112116c6570cba 0x1b045de40459bba 0x7e43098cee8563)) (q (w 0x372c5d78a49047e 0x340c022423f8896 0x201410489f0808b 0x2f847e18e650cae) (w 0x10045228859110e 0x293445288ab115a 0x185c1a485831996 0x82636085cd0bce))) (q (q (w 0x7f2200c4030a65 0x70c4528c9d148a 0x23c416f8cc119a6 0x1614351869f0016) (w 0x1b042ad803111e6 0x7f62608a7d19d6 0x19140fe84c10519 0x3d040c68ab883fb)) (q (w 0x3d040fe88e50ab6 0x101466c88f883fb 0x36520fec4c103fa 0x23fa146c5830b9a) (w 0x7f684e81fd080a 0x392201c51119c1 0x3962f38a2318f2 0x79c12781c310bd)))) (q (q (q (w 0x113403a81eb0876 0x3943f48bf311ba 0x34c153819f0346 0x26c42e685e705be) (w 0x27844f1800b1406 0x31ac66c8ddd17ee 0x266c4b98cd70d76 0x3d0484e803113da)) (q (w 0x33b221dc1fd0982 0x11c66608a4b0386 0x11342bb87290779 0x13ee35988d3030a) (w 0x17345778f610ca9 0x216427d8617195e 0x2fcc315862f1156 0x1b0406985e719a6))) (q (q (w 0x13ee16f87e91106 0x14ce3468af5067d 0x36fc1de802f20dd 0x29cc124844d00ea) (w 0x14cc0b4816b11b2 0x1fa434f868b0d0e 0xc426084fb05be 0x1b8c2cc8b42805f)) (q (w 0x2a5451182a90546 0x1b04069802f161e 0x2242df402f85be 0x13940bd824914e6) (w 0x13ee16f8a23174e 0x11340c280490aed 0x13ec3f48bf311a2 0x1a7c681802f13b6)))))) (q (q (q (q (q (w 0xb7c26086870d16 0x130402286bb19d6 0x11485d81fd0876 0xa64693402f8982) (w 0x3947328aef1996 0x296443188571446 0x44b08b05070a 0x160c2f385cd0d7a)) (q (w 0x185c656869f12ca 0xc44b3896912da 0x130453e8ceb0d82 0x1140178cd91e82) (w 0x130419c843b0982 0x31ec0cf8470805f 0x26946ee8ceb05be 0x257c79e800b0062))) (q (q (w 0x335c4d140459e82 0x336426089ab008a 0x31f421d802f0982 0x419403188e4805f) (w 0x28a45fd88af02d2 0x13bc36089690dc2 0xe9a022c52b08aa 0x2074024ca21148a)) (q (w 0x14ac022859308e6 0x3abc4b084550106 0xc44b38969052e 0x20746d0404589de) (w 0x11543608049114a 0x12400086bc8093 0xc44b389610a56 0x2ca000c4ef12d2)))) (q (q (q (w 0x9ec15d849b02b6 0x5b44638075089e 0x115c574404982d2 0x188c31285f305b6) (w 0x28a45158b7d1b9e 0x25a406980491e3e 0x13bc360896712b6 0x5a45c7404992be)) (q (w 0x239415d8fcf0612 0x1aec345868d0092 0x2c27786c10062 0x1264af8001008a) (w 0x124031c7510d79 0x335c4b289630dfa 0x3312024c02f12e2 0x319452688a50852))) (q (q (w 0x160c30b85e70b9a 0x116408f40838d82 0xb6c08fc88f0592 0x2f843808cb7050a) (w 0x36ac1e288030f3e 0x35842ce83690346 0x22944558b3b10b2 0x1b042c186e11162)) (q (w 0x14b429380450016 0x256c2778001091a 0x258c018896712d2 0x47c452415b805e) (w 0xa1416d86e51162 0x13bc3608701196e 0x256c29383c50f3e 0x32fa08fc9690a5a))))) (q (q (q (w 0x22ec38282c98612 0x200c08f8be110ce 0x56c2f985f11b56 0x11400586c10b06) (w 0x256c000848d0a5a 0x258c018896712d2 0x31a4472415b805e 0x2a5423d80c701a6)) (q (w 0x47c1648705116e 0x160c2f985f10b26 0x13bc360803112ce 0x126a08fc0450016) (w 0x10ee34283a788a6 0xa143de820716f1 0x25a438286250876 0xf14164803112ce))) (q (q (w 0x259c2c1895b12d2 0x4022800b0062 0x2914293852d0a46 0x1b0437088ab114a) (w 0xe9c239404589de 0x22ac556804506d2 0x148c0ad811f0dc2 0x427786c10092)) (q (w 0x257c66b896512e2 0x121c783802f12c6 0x157456f88008003 0x24d42ef808309e2) (w 0x179c36085cd0b06 0x115465585f4808b 0x24c6c109de 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9187451442786443714624),(2,51177427936563469212387987540404125700),(4,9335092931777203462169),(5,1474612),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,80273342496881),(13,1261025489527685125),(16,693328631907169929454030012421),(17,6247229765882061438279230744109062),(18,262470492258846274375257702421),(22,9335178527112722612397),(23,16711950505),(24,2040039),(25,16979255381),(26,1148544913002455206),(27,623994323798500117755466940549),(31,108202698242201282962071559),(32,15089945617330784911409),(33,2576175536713696768907899732140064),(34,519972560685208065866227260100579586392130),(36,314474553079777631738218061849),(37,113260906021007),(38,999908531435208839),(39,972885282859843719),(45,34894767858756870265132534910787480476180216758316),(46,1531277205459083284),(49,76776087826070365852598464),(54,116008745582729),(62,71334740884036637108084869),(65,172884213875445638384442215364310881386562),(66,1062970472298815621),(68,1013430876934627488),(76,1144052860663316666),(79,886442145340542819275419435078),(81,12953575613),(82,1121518367436087494),(84,9408771817283475685518),(86,945894393560867997995703713862),(87,140202430939296),(92,1148554810285105312),(93,12544200348019135275027),(94,1540284404982276118),(95,1859774),(97,314474553079750604642761220121),(101,77682892880257378365997248),(107,76171514195260164309352596),(109,9372026980363782176934),(110,125908376821907),(114,1032479775865302696978226315317),(117,138546787311701),(118,548888),(123,9408979022454189703388),(126,1139537711398584407),(131,1139531663681945745),(141,6247608626919592062976466960687140),(144,18135842811238431282331656),(148,477901681208546733089560338569),(149,9002970478057132163219),(150,314465182133603519358027694100),(151,1139516821147631763),(155,1556532),(157,8191223660772641087630),(158,986405429000274068),(160,138552828133500),(161,66800826099900788803485832),(165,131955690741894),(167,886432171481282662989499785279),(168,623994324093756124721187127444),(170,125906229469332),(171,16107708528),(172,9335178530961013309619),(175,16711688304),(196,76171514123198172359172303),(202,2056379),(203,139103120875733),(204,161631296610310),(205,240180014953544966570481205268),(206,16711983319),(210,122106193763037305243164721),(212,16711590036),(213,1315106069726666756),(217,117110136447109),(221,125909249466501),(223,1139536614571491497),(226,140202833780944),(227,15238051027666000945239),(229,14899576977),(230,756683909819277361),(235,131951194325124),(236,6510963000425403027725480324497428),(237,2576175538225075449395465035399212),(238,19647332235236435579535368),(239,7674566190327542120583),(241,1148550411231936725),(242,1031448573777354885),(249,18611342099260499994968268333807779889),(250,37729248325347791434723999827214144285145443786756),(251,4649056922773817245740),(254,136904298536984),(256,38388006967746293205024828),(257,75264118741675602070536359),(258,12483674284),(260,2576175538829649066693219435855937),(261,1387137825576951828),(263,12953395353),(264,11363685274753373151252),(265,140203840512193),(268,126035128889807458127282244),(270,1153060608667345116),(273,9408920467961177161888),(274,1121517267924459716),(275,284383377088762633030765248297158144730067910848266284),(278,500914421643819640010615308132436888911916),(280,13208337187768912715823),(282,13577312602188096593959),(284,1031443075212312709),(285,4612122914324513988633),(286,21103766337811040899765554716277588012),(287,42540448221151261524202166818721923276),(288,38388006895679902000087060),(289,14899601568),(291,314470926191642825358326612016),(292,137454054760658),(293,131957436235919),(294,9445746397715736731808),(304,693309293373984481352859516953),(307,123709353992340),(308,132503634845841),(312,972891882614456455),(313,132504104681649),(314,1153045214162190541),(319,140754602909886),(320,12953469094),(324,33854018585804027250196524),(326,309519165776233375327597371445),(327,34155733495845923638968337),(339,309519165776233357734404456468),(341,103366241058964),(342,4237311749177297981555786200275051154778791982),(344,38388006945207401125904416),(346,1556661),(347,42540184401239151077975702679794917401),(354,63473212966837899587181743815665393708),(356,16711876671),(357,1139528367697231896),(358,479174070493839378320782106385083955093524),(359,123709756735703),(360,139104865665236),(361,136354543165644),(368,125905893924997),(370,16712081601),(371,11658900736126696767535),(374,980563370873363775201135149088),(375,140754603163743),(376,623994323171112632275012427829),(377,15053101672080754704428),(379,626473226486808366750536974510),(381,139101174472878),(384,140203236384913),(387,12987079838376689066064),(392,1432213954964701233),(393,1153060605781155993),(394,123709823836305),(395,140200686117036),(400,7748727289405614060789395989651518),(403,1153054009516753069),(404,140202632241312),(408,1139547059999383758),(411,8194407950801318875095517702299680),(412,16711876660),(413,34156213156237184156049425),(414,11806479192865823432752),(419,2150158270771006118239079124811820),(420,108505778346419773397311553),(422,9003042556543501910152),(425,10738671749),(426,16711983257),(429,6937188265686821825131012254384150),(430,218259904036963),(431,108311694327940),(432,109411205955716),(433,116008275722372),(434,124804368744580),(437,9445849982156702089420),(438,1459212463857246212),(439,21104030014091578386176649453187465281),(447,140752589594769),(448,940927521757171778295085572116),(449,1026937276964839556),(452,1098998720098902212),(454,855776849074200712),(455,13503584177088541343790),(457,12986944728738600443921),(463,105015374389413),(464,1035945575865442438),(466,9445881515601102094555),(469,29319919527919614054105110),(470,1153060608063275196),(471,9003002017000365596820),(480,1567320846489067604),(481,8302034752147771941024),(482,15053020595190753755202),(484,112709740839044),(486,15089914069593136472110),(487,113809252466820),(489,29319919527907518755242016),(490,120406322233476),(491,968380033495343239),(492,136901815607429),(496,517282369375186869726752533728843304239136),(500,76775681912113108056670382),(501,972895730367930513),(503,8412710711890688999622),(504,66498041373285356730941576),(505,108313439240333),(507,66498779238544705485586545),(510,51344007512730298545539453113579569196),(512,262472306053458114634186285122),(513,1099002018633785491),(514,136904298537113),(515,555406626740433578801424519068819323617297),(516,8117436691074872647813),(524,1148536116372553888),(526,113812205469850),(528,15385134050510213914643),(537,37480722248663321169739820),(542,633902075796026815506279694510),(547,13245334269153927553118),(564,309514329740872973494287368224),(565,314473646385412919117069566022),(567,1121517267924459668),(574,6510967953698156456450646360850464),(577,990910679573102740),(578,1098998720098902164),(579,16711876801),(581,172882219992887137873398128228162129575989),(586,1540298698364862486),(588,936832844864520327),(592,999918978473803980),(593,15101255893),(596,876630),(599,123709488152729),(604,314474552489441271389002047513),(607,435582533445409076593525453312685498605600),(612,67405289009711401925705864),(617,762601289780547599211818008582),(618,314470018906806646047871598609),(619,124826092304153396034289690),(621,63145226128563981892316692146670911564),(622,1031441426750275677),(623,11400650854583381794869),(624,1013431976244936864),(625,16711950460),(635,262472305979671137239970709570),(636,15503999111),(638,307041169708493863709275947074),(639,9408979025203170099420),(640,125909182669013),(641,16980385985),(643,67132261031769992436841700808414363654),(645,139104328851662),(646,38388006954230545581228102),(649,1153060608197492910),(656,122060220711091),(666,314468808911066865745063632902),(667,311992929939422362203222278210),(671,1153045214095073440),(679,138555176222816),(684,1144037465621446861),(689,3911029531088892821543),(691,279807698323392388059114111008),(697,11806425167262682431505),(701,1000352270494138392211066683424),(702,69218862436280206116585609),(708,15436906723),(710,314474553079777614144354091056),(711,139102449369175),(715,3468379716618840866835),(719,7221231096757792477544315527307269),(720,8702163913194689032935436039241760),(723,129757741613220),(725,2576175537922622588514282166984740),(726,3209972179399069605907),(733,11363577191111498047513),(734,9003002018649833783409),(735,131956026753228),(736,131956496638158),(741,1139543211977121997),(744,3813571725788089097428966604677465285943738412),(745,102763306790158905553362969),(748,314474552489409746191610454041),(749,1080977173958058118),(750,1387177408666705956),(751,14093884496543895789647),(752,277331515939669825596911108140),(753,37783433377473435775156301),(762,38388006967742993730805780),(763,51177428023221085793878941840464576518),(764,111225344864159682825822285),(766,37782916796576830470152224),(769,1139543211641413806),(774,232759023736076107084845989908),(775,16711950388),(776,1135039063399170220),(784,633893310161398325464884510744),(788,1148557009375387855),(789,4612172452821238980628),(792,8194885799887723414043628885344281),(796,9335183028513058496708),(798,936862535100989575),(799,1080995317645164718),(800,5152261935697389953410177455005721),(801,520008286304297976298655523392325186895948),(803,420609776993893792452482816803828606083097),(805,140204444614881),(806,981900731069595794),(816,136903761657942),(817,479138344104290253687573984152316280881156),(819,1745064),(821,11843381705806361255968),(822,1000352270494138392211066626080),(823,1000352270494106844473351045152),(825,77380144857966262831538351),(826,136903760986196),(831,124832438029156795909070918),(834,1896082519909613618),(845,19647332230744382502076436),(851,17114554581),(852,8302025743848468381841),(854,529902414494705247877689942041),(855,972894630655205523),(856,1121528813467713696),(860,38388006967746293205286972),(869,14352134411077055889466),(871,990909030104211589),(876,15101255887),(878,126035128867289459990233148),(885,9187577550725990121598),(886,136903761657880),(888,267919558568477607174841064820129082938210620164030496),(889,279807698175895012607363776544),(891,1153060608667254972),(893,11363577188362718978073),(895,1425580),(901,17181909221),(903,1099004218327990381),(908,940927525594490895379565289492),(915,1387141674538803220),(928,139102583947432),(935,1148554809278431448),(939,15503335559),(940,1013428676568686728),(941,14499438108649850052614),(942,3449113),(943,16443056263),(944,869299193499730080),(945,1823994134176776196),(946,3318039),(947,1842008532686258180),(948,117110136324243),(949,15385147558008749203476),(951,17114800369),(952,3547445),(955,279807698323500492044639010848),(956,3318025),(957,1720444884026400827),(959,3481873),(960,3547409),(961,33853833920188962826453008),(962,1769972931565568044),(963,1031441426750316692),(964,104463940657294),(965,3173137230899041058820),(966,16980549716),(967,3350807),(971,29319845686869884097708052),(972,3514649),(973,3547417),(974,3219739),(977,77077876473537965256589472),(979,3252517),(980,1319609671501783044),(982,3252519),(984,15237582624166152822878),(987,1783483730447679532),(988,262470492258846274375257702404),(989,1819512527466643500),(991,14499618272979467206722),(992,1080995317645107374),(994,14794766178158820032578),(995,14942340130748496445506),(996,1878068121400131634),(998,13023964316573926596628),(999,37782326446705681499455508),(1002,262474421489161483201370275844),(1003,9408965499558397722784),(1006,3350845),(1010,1013430876867526816),(1016,3547457),(1017,124834577955048838641868832),(1019,3252549),(1020,136904566964248),(1021,1153060608197492941),(1023,3219805),(1027,972891332119953543),(1028,8892267488468502978696),(1031,112710680453255),(1032,125908847091925),(1033,792726454156722311),(1034,106114751537294),(1036,92368775725188),(1037,1153045214430666897),(1039,16040575151),(1040,2535563671855448907461402672087084),(1046,17114218662),(1047,1013431976714739857),(1048,307041169708493863709477290050),(1051,968361891083747473),(1052,954843394345042004),(1054,864771401797632064),(1055,140203236565167),(1056,107598567378292548068548676),(1057,1134987379439861884),(1062,3514721),(1063,1143994578694602878),(1065,1085486271747956872),(1067,3416421),(1068,3449189),(1069,3481957),(1072,14094285368042250559598),(1074,3449191),(1075,3481959),(1080,279808000370424893023302664236),(1081,2271899778577775274351287710793772),(1084,2271904730338006202848682145497134),(1085,963850593599782998),(1087,1139548160047939758),(1091,3481969),(1092,623995533130296754883379380420),(1093,8117526762517664243845),(1095,1860053722890649650),(1096,684627416702812184),(1097,1008886589873487968),(1098,14020088513050473570349),(1100,999912929481719953),(1102,936845490791792785),(1103,6896247072203837819571025601413124),(1104,136354073264332),(1105,108203030288100962368938063),(1107,14056927951404959334448),(1108,60487033805847047212695403383126097964),(1114,990909028627644563),(1131,8276094665860639745236720230613024),(1135,1013430876867518624),(1139,77078245453459833969164448),(1140,14899749018),(1147,15089828501747556081668),(1153,13208440776058035019846),(1155,990910679573176467),(1157,6936846558568276579038940627583052),(1158,9408974517204422500559),(1159,102266125279367),(1160,37783433336941040001228877),(1161,131957302001805),(1162,119860794556561),(1163,7674638261117061832837),(1164,34156213174254881670037540),(1165,4612194975767178092576),(1166,18777495616067495222851165422361100332),(1167,1117009815576559748),(1171,96725429056282854917668884),(1178,14093884498193834369118),(1185,111225344855152483302383633),(1192,139103590523025),(1198,9335034403677772824780),(1205,96718677692073663508422681),(1213,126035128867289459990429732),(1215,32039670540121858879045636),(1217,15384967400829514850324),(1218,1117016417277452494),(1219,4612100396326377136148),(1221,102762568938409255967694868),(1222,106115355779217),(1224,12987016787981905371153),(1226,136349240836228),(1227,972891882613964935),(1228,1720444883154198590),(1230,123314603042287727034376258),(1236,139104932995287),(1245,8892267506061293125777),(1260,1153045214564941969),(1266,14093884491596093415511),(1272,14905541226988472623148),(1274,1031441426616098952),(1275,14093884498192760496175),(1276,15385147574503235821645),(1278,1031445275444158597),(1285,12618036870511105556559),(1286,1139548160517644476),(1287,1139548160517644349),(1288,15089733919008555704326),(1289,932341890627543176),(1290,1720444885033271358),(1291,1540282755446382614),(1293,279807698323500494243930701892),(1294,28412966809682178847457288),(1295,1148536666665402575),(1296,3383639),(1297,3416445),(1298,37782916796576829731733536),(1299,37783433354953239219109968),(1300,37783433354953239219109920),(1301,37783433323428041827393568),(1302,16040476847),(1303,1148557009576927452),(1304,2150098842092411620113823582699524),(1305,1031441426616467592),(1306,14093884496544566927422),(1307,1544752266052026376),(1308,881447464110555515214675484723),(1310,8215069155850157857294708054753286),(1311,1148557009912430812),(1312,1148557009375371469),(1314,3383679),(1315,3137917),(1316,1144045712428294318),(1317,38388006967746293205008432),(1319,58488547095799759462919609156178034720),(1320,93095737710021233449803812),(1322,12953575596),(1323,118760209064072),(1324,13208364209916567396422),(1326,119309897203776),(1327,14563876948),(1328,14563311640),(1329,626466879072902621076550877348),(1330,140204712829121),(1331,269899643983874462136911577092),(1333,136350247157824),(1334,132505782591621),(1337,1013431976446238880),(1338,12618036868861837647879),(1339,29319919505397767626555414),(1340,38387896273767753061204000),(1341,1540282755445891091),(1342,139104932864216),(1343,8449568166842706493575),(1344,136904298971351),(1345,140204444491992),(1346,3121461),(1347,1855536379099480096),(1348,1013431976714764433),(1349,4169401061503622692881),(1350,141295700901952),(1351,124825649627337670323806215),(1352,2089126),(1353,2089138),(1354,3416405),(1356,29319845709414273399390228),(1357,1860038328989663302),(1361,13208422760010325221414),(1362,17181909207),(1363,17114218560),(1365,1720444885033402462),(1366,3449173),(1367,869299194304995473),(1368,136905641173207),(1369,115465033918161135642271766),(1370,127008694296791),(1373,141304224686144),(1375,140754200338657),(1377,140202229817479),(1378,12987070831176427241489),(1379,3137857),(1380,314474553079777614144353992736),(1381,38387896273750158727315488),(1382,14496768136),(1383,309521886228302928163606331430),(1384,136354543149262),(1386,8449568166842706763911),(1388,3689691127350883926025),(1389,9298240002965606924421),(1390,14130714927699797540944),(1393,139104932995285),(1394,16644120592),(1395,16376045716),(1396,262470492037476332793191841836),(1397,11946762375),(1399,13134590746619634556996),(1400,118210855846020),(1401,465527215438950560121555613528082893783062),(1402,1458239),(1403,1153061705292841120),(1404,134703060336704),(1405,12752068743),(1406,12953395335),(1407,1556627),(1408,140202229817554),(1409,14093884491596093440062),(1411,1139529467276443796),(1412,886461786031288140784654999584),(1413,118761014739080),(1414,1720444885033271343),(1415,3416373),(1416,1153060609002676412),(1417,25692699239116721896062996),(1418,14563876950),(1419,132506654703782),(1420,134702926627003),(1421,118761685926023),(1422,1745043),(1424,103670075013913113367658534),(1425,32040223973969267557703684),(1427,38387453479834795660148768),(1428,38388006967746293205270608),(1429,9003002016999425859732),(1430,3514709),(1431,17114833145),(1432,1581234),(1433,886430358055547162907634360418),(1434,1153060607593250925),(1435,92369245610068),(1436,1121514514514231428),(1437,3383655),(1439,10330559516384881221654),(1440,96718235024267886302036000),(1442,125909249728676),(1443,136901815607460),(1445,309519165997544756919495245870),(1446,109414159106183),(1447,1085473624411127944),(1448,1433769),(1449,118761551667348),(1450,119687567288493311217205314),(1452,9482747966750613733440),(1453,38388006873149807692054560),(1456,38388006895682650913603616),(1457,13134644792563942072388),(1458,999903583431557262),(1459,16980549846),(1460,3449175),(1464,96718234970215894479134745),(1465,76171329727819428086251716),(1466,9298240007366002417800),(1467,13023815693936053395461),(1468,1409193),(1470,37783433305411993916112928),(1473,11806479192864682352657),(1474,462804790350093481308189430282135533568004),(1475,8892109854234201129096),(1476,12618144956902162448454),(1477,16980336855),(1478,16980091054),(1479,38387896215219308503482400),(1482,5132063721736688662495436910100668),(1483,1661881595122647120),(1484,1724931989905834064),(1485,14228332628),(1486,3514711),(1488,1148555359906676908),(1489,136905372737751),(1490,38388006895679902000398401),(1491,1711437685778513980),(1492,66498594793621966526972040),(1493,19647332235247982129446932),(1494,12544200349122673680409),(1497,140754200223957),(1498,125908847075475),(1499,17181909205),(1500,118761216049223),(1501,37783433354935644885319712),(1502,37783433354935644281241632),(1503,136903761657940),(1504,14020088513050473668653),(1508,111225344864159682556985361),(1509,140750441922748),(1510,1787965337157812228),(1512,1121526064957112516),(1514,9445746394417000456352),(1515,38386973855493776128655380),(1517,139103590645929),(1519,4612100396326712680473),(1521,1085498366040080493),(1522,1711436585126076507),(1523,1441249191900200992),(1524,126034501659974902866935813),(1525,8296352310013454361379438493581316),(1527,123709823836368),(1528,1148539965535903891),(1529,11806425149670160539665),(1530,58035080926042198874169369),(1531,2040021),(1532,15385147558008749203492),(1533,37783433354950489835978772),(1535,8486475169086804394118),(1536,14610298737421724516418),(1538,136349240860804),(1540,4612122914324849532953),(1541,1148554810553671895),(1542,1157562001888608368),(1543,2535605765745977991584529250631724),(1544,140202498285778),(1545,6936754982421592703121),(1546,1824030971037630470),(1547,1459212463857246217),(1548,11363577184513824161817),(1549,1080987620258488526),(1551,1121522215592526022),(1552,1720444882952634419),(1553,1855536379099578400),(1554,1751936540138848260),(1555,1116998822943662096),(1556,122058542678163),(1558,9372080965826292457557),(1559,1153061708783009985),(1560,139654687866964),(1562,2089141),(1563,15385147574504980783196),(1564,15237452008780970213426),(1565,140204511707358),(1566,2007230),(1567,10330415389651463372805),(1568,1121528813736173783),(1570,7674638263316085088398),(1571,1873533183275270176),(1572,115465033918169381509677135),(1573,1144031964371361887),(1574,1126034062429560979),(1575,16712106137),(1578,16711852185),(1579,1711436584253612092),(1581,17181909145),(1582,14496768148),(1583,4665518774787688751439276456067204),(1585,123314344747336099095494722),(1586,14020088513050473963612),(1589,16711876789),(1590,124523528879920603478753297),(1592,314474553079800153585719427120),(1595,11806353092076257017881),(1597,37783101291044111051563044),(1599,7969952820925654245509),(1601,12953436332),(1602,1441240395807178812),(1603,16711868629),(1604,13208364209916567248966),(1605,121510330744965),(1606,9445881489759759761553),(1608,239478005787934450217542915456459301486157282133819396),(1609,14093884496544566927454),(1610,1720444884026613847),(1611,1139536064413335652),(1616,5192928283521582204839591849230480),(1617,119861197504711),(1619,118761685827731),(1620,12953559214),(1623,38388006967746293205090369),(1627,314470321470415540720478142508),(1628,20937633108370245921905885530626293826),(1629,279807698323500495343442067494),(1630,1035932928931324038),(1632,38388006967746293205008422),(1637,14020097521898996146268),(1638,762659319474267695125717221380),(1639,9445746396066469306528),(1640,118757994471557),(1641,14020088513050473963580),(1642,1099004218327728261),(1643,16711983320),(1647,127006345150639),(1648,1098999269854716051),(1649,140200686010534),(1650,8449599694786327117957),(1655,1153054011597529264),(1656,123709555384453),(1657,13208364209916567396390),(1658,115465624213973144286584926),(1660,10367642179909597126688),(1662,1099010815599329485),(1665,16712081633),(1666,12987079838376621940768),(1669,140204712845505),(1672,136354408882380),(1679,8043699247229109936261),(1680,6494033124651959435400),(1682,12987016787981905797152),(1685,9224471041622993944754),(1687,14020097521898996146236),(1691,208915598762076),(1692,118761685901510),(1693,1711436584052031547),(1694,1117007068609527953),(1695,115464222261428487545389103),(1698,3099395315889445421062),(1700,14899929301),(1705,1004420927289540672),(1706,13208337187768711176199),(1708,886471457437845056170932953120),(1710,1459212464192790532),(1711,1135029716073300092),(1712,13134568226422474448964),(1715,14020088513049668362285),(1717,1085476375001964680),(1723,115465402853036562720612384),(1725,1720444884026376251),(1726,66800826171964430826479758),(1732,1013431426019229760),(1733,1711471770773463132),(1734,1148548762098712766),(1735,122060220833990),(1737,1148550411030372524),(1741,886432171481282662989499785254),(1743,136355616866513),(1746,62871005569952444725706888),(1748,122408425186410819356295234),(1751,1004420928631717972),(1754,12987070831177568526368),(1757,29319919473846178935898120),(1758,1040453574143295654),(1763,8412688191692588777604),(1767,29319919527918515347783700),(1770,9445881521099398430892),(1772,7748506940007999354957400151801950),(1779,11806208974138261053457),(1781,1148550411634622662),(1783,14020088513050138124341),(1784,1153058408234393753),(1785,136905372664001),(1787,1153045214162182304),(1788,1711436585125814331),(1792,1035950524204638342),(1793,756688859836784772),(1796,7969750136399884132498),(1799,1148554810553467073),(1800,29319919527919614859411478),(1803,161631296610313),(1804,139104932995288),(1805,118761685827750),(1806,896308694622478468),(1807,140204444623064),(1810,34156139369260889183625233),(1811,1661881594988331040),(1813,118761685311583),(1814,309514329740872988338164072470),(1818,92369245610118),(1820,1458351),(1821,140204444647665),(1824,99517077823622),(1826,16980582641),(1829,12544200348022960726041),(1831,16980582593),(1832,139104932995301),(1834,314473646385435442613838397520),(1836,16712106199),(1837,140754602934465),(1838,869299194305134737),(1839,9445746396616225063105),(1842,13134590746619634556964),(1846,9187469459386929922181),(1848,140204377366732),(1852,120960776315013),(1853,8302034753247350751377),(1856,140203236540623),(1859,9445881516150522241214),(1860,1031443076219551892),(1862,118760209064084),(1864,1153061708514320574),(1865,127008962683044),(1866,129757741752484),(1869,118761685926095),(1870,136904097587413),(1871,36875853429412795251048468),(1875,9002984002601856114836),(1876,140204444623077),(1878,118761685950599),(1882,140754200338648),(1887,1387190604416909365),(1888,12987016787982039588881),(1889,172881056005580874663032708443925809012742),(1890,1085486271345229960),(1891,118760477499525),(1892,15101255815),(1897,1031443076219043987),(1900,1013431976714764496),(1901,1135039063399170237),(1902,1121517267924459673),(1903,140754200461527),(1904,15680241429891399680048),(1906,38387453493361538668937248),(1907,8892253978219376681096),(1908,1153061708514320560),(1912,14698610903),(1913,16711983329),(1915,8449559153044570308740),(1918,118757994471559),(1923,16980582616),(1929,1148550411634393254),(1934,38388006954232195318513696),(1945,74961075454363176883257360),(1946,17181450409),(1949,247614304797877565876598923268),(1952,16711950529),(1953,14093884498193632993367),(1954,140204444229813),(1955,137451705696443),(1957,4612122914324849532948),(1958,1031445275242807444),(1961,1067471872701530248),(1965,12987016787981436035104),(1971,1581222),(1973,314473646385412920766806753312),(1975,140204511576175),(1976,11363649248705133256724),(1977,1022438075987951764),(1978,1585320401457225760),(1980,96768365756551),(1982,136349710721158),(1983,8276094660117651752209828521984032),(1984,12876304794493026664514),(1992,1085498366040055973),(1993,38387564200851427920691238),(1994,2435051291319650533380),(1997,3910970977696532979718),(2001,14093884489946423287870),(2002,13134824936549372452965),(2017,14093884498193834369086),(2026,101552757571491348361781273),(2027,1711436585126027349),(2028,972895731106242695),(2029,14093884491595489198127),(2034,119688268305299409180672066),(2035,1139543212245418148),(2036,1153061709118423233),(2043,1153061708514443436),(2046,119860593524904),(2051,7231862348606625349765),(2052,14020088505352482988085),(2057,14905446628856040955950),(2058,8264952076524132671509),(2061,1878099459092267090),(2062,13134550211474074664996),(2063,15237582630763826569278),(2070,10330320810210796642311),(2074,14056991010046415265854),(2075,1564844),(2087,1932095923027591238),(2090,15235268774),(2092,11806425149670295044143),(2102,2150175607069896720337864199553028),(2104,15089819494548301324294),(2107,1012738318503120918144163717124),(2109,122057469034656),(2112,3910998008641085620268),(2121,3023169),(2123,111225344864161882049978405),(2128,8438495061204280295303905735229444),(2133,34155954870289456265691158),(2137,9482747976646218530880),(2138,9408956502806651158732),(2143,1116985627528806532),(2145,132506520756388),(2146,1148554259522642124),(2147,9150557952441813450884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2671181 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bba022c6170089 0x108c42b83bd06ce 0x173449a8e55116e 0x246208fc5e70d82) (w 0x56e12c85eb0346 0xe9e22a84ef08e5 0xaf221dc6eb1259 0x206414982bb197a)) (q (w 0x110429c8ffc88e3 0x14fc255857f0af2 0xbd617a800a88e7 0x37dc17285c10af1) (w 0x13ee3a381870982 0x14f47fe844104e9 0x61c2608df709f6 0x12449441878e8e))) (q (q (w 0x24c437686610976 0x2e6449a40498062 0x61c024892c8883 0x163a024c2e5126e) (w 0x12449d86610976 0x8ec16a8bca8093 0x1bb41918f450016 0x61c49680331276)) (q (w 0x2efc024893d0e5e 0x6547a340498cc2 0xb5418d81959cba 0x230c0c3892d0476) (w 0x24b4024816d0672 0x12466844fb830e 0x3bf400b453382d2 0x5a4024811501b2)))) (q (q (q (w 0x238417289370a66 0x1cbc64644fb89f6 0x1ce0398a568a67 0x2494041819d125d) (w 0x13bc01889311266 0x312c295852d0107 0x24f430b86c114f2 0x24dc01889310a66)) (q (w 0x61c49684ef05ca 0x8ec17a453389f6 0x8ee16a8187125a 0x8ec470804900e5) (w 0x20c62540738a66 0x1b0453c8f430bbe 0xc4498893d0c2e 0x10bc2b58845148a))) (q (q (w 0x13bc27d80731186 0xb9449b8187125a 0x1a1c1918ca08107 0x1cc041872f1c1e) (w 0x1ce0bc804905ca 0x1cc49486a11c1d 0x4ec6be40838092 0x12435a416382c6)) (q (w 0x1cc49486a10477 0x31140488ffc85eb 0x3a3227dc51b0a12 0x24b40b688e101d2) (w 0x1cc4948049030e 0x624183892a8a67 0x14cc46184fb0846 0x213428d85091ffa))))) (q (q (q (q (w 0x29541a28fc3117a 0x1b6c01889310612 0xb9449b8187125a 0x20c49e80731252) (w 0xbd617a84e502d2 0x3840788e1d0285 0x319449780d7183e 0x110445b84231446)) (q (w 0x1b6c4958c4b1e86 0x24dc01889310c2e 0x146c272893d0d82 0x6242a981628287) (w 0x3ff446180910286 0xb9428d85090a66 0x24a436d8187125a 0xbd40b4808300e6))) (q (q (w 0x238407481148287 0x215c5b1892e82c7 0x3d0c45b8b5301ae 0x11bc241892b06ce) (w 0xc449886170db6 0x47c49740d7926e 0xf5c1bb805f1896 0x24a40c3892d0092)) (q (w 0x24c4041893d00e6 0x230c17289370062 0x20640b4816302da 0x35c3508ce101e2) (w 0x124041893d0286 0x24a41728187125a 0x24541da411f80e6 0x114c235838500be)))) (q (q (q (w 0xe24240892b1896 0x3c440c811f044a 0x58c0b688c301ae 0x124018893119c2) (w 0xb9449b8187125a 0x1b0403989290d42 0x50c0b48083127a 0x312c65180a4823f)) (q (w 0x146c2848a790a46 0x24c430b892d09ca 0x47c49e86c10062 0x61c03989290106) (w 0x2272052c2e5126e 0x10bc461808b102a 0x24c46258f6b0846 0x24b417289370062))) (q (q (w 0x1b04756893d030e 0x24f406b80f11032 0x47c0528ce1125a 0x1a8417281870106) (w 0x12602480731252 0x1160228a471995 0x1e6c59d88510de1 0x8ea039c6170f22)) (q (w 0x12449d873b0d3a 0x29633d8a788107 0x35e28d84a5120d 0x5e419185551851) (w 0x50e2ab87d6823f 0x24e20b1c5571131 0x12cc69c41878106 0xe4469c41898722)))))) (q (q (q (q (q (w 0x17ac84b859c8477 0xd1630a8be285eb 0x24e21c4cc5707c1 0x2ee21ebc9310062) (w 0x1b047fe846b06e6 0x15dc044843b0a7a 0x24e2241c69f0ab6 0x3a447044fb8982)) (q (w 0x3ce079800a8a67 0x1c6a29cc92305be 0x2c022a3c6350ce6 0x15b62588c0b0d16) (w 0x24ba2b7c5551fed 0x76c1128d6706fa 0x22fc5d3870309ca 0xc449889251162))) (q (q (w 0x148c096830b0d82 0x3a9c06382df1d3a 0x248c25386a108be 0x264695437d8106) (w 0xb0410181ff2186 0xaa4151819f0506 0x4b4184837d0ee2 0xf2c0188e9d0a46)) (q (w 0x24ec2b6893d05be 0x3a9c06380831246 0x26625386a108be 0x3a9c04c816f0a65) (w 0x248c35084a708be 0x38d441b40998106 0x230c22480810932 0x20c491816902e2)))) (q (q (q (w 0x7fc1648b5a83ff 0x13bc60488e1096a 0x248c16f80991252 0x24ec2b6893d0106) (w 0x26433083388133 0x31ac5fa4099891a 0x24a4258808309de 0x31c08a41ff9276)) (q (w 0x2c16f898702ea 0x248c37e87511be2 0x24ec277855b0106 0x20640ba8cd08407) (w 0x24f458084671586 0x26425889290406 0x89204cc1ff11c2 0x26604c83710a36))) (q (q (w 0x2d4a0ffcc351895 0xb2607982038976 0x15c46189151139 0x77a1bec925179a) (w 0x274461808102ee 0xdf45aa85690846 0xf6c4998925049e 0x14c07c80390796)) (q (w 0x7450581f483bf 0xa8c15484e90d06 0x28845878a230ed6 0x7d616f87e70fd2) (w 0xa8c10582850f6d 0x77c1be88510ee2 0x25ac1a1824f045e 0xf2c018893103ea))))) (q (q (q (q (w 0x20c49182df02de 0xe4492893307b6 0x8bc2e841df81f2 0x25ac1a18683050a) (w 0x1fbc151892709d2 0x1e64587876b1442 0x5bc16f87930f22 0x4240ef810e86fb)) (q (w 0x3c4070881906fa 0x24940b78203018e 0xf6c01889311266 0x80a0efc0831246) (w 0x24ac0ef88e101d2 0x77e04c893b0592 0x80e08086ed18b9 0x80c47081a917e9))) (q (q (w 0x24ec0d4c4ef0106 0x36d2101c1df1252 0x211c0b78bf503fe 0x20c491805d152a) (w 0x261a0ffc92b09de 0x39c00582c985be 0x31c0ff88e101cf 0x77c49484ef0406)) (q (w 0x20c491893b0132 0x24ec27780e68133 0x2cdc06380831246 0x3a6c2a68ffc81cf) (w 0x127c1ce8e4083bf 0x2c7788ffd0aa6 0x238404c893b1812 0x80e041892301ce)))) (q (q (q (w 0x26422f81df1d39 0x24a20efc2031252 0x80e06381ff0d4e 0x4c60b3813102c9) (w 0x38440c8095065e 0x80c7fe855701e2 0x80e06381ff1252 0x1e4c1be84f10ed5)) (q (w 0x24cc49280f3073b 0x24ac49180311262 0x31c0ff89290a72 0x137c49344498106) (w 0x742d5420d841a 0x2ba40ed8763070e 0x7d41a1820d13e2 0xc2c18684e909e2))) (q (q (w 0x1b0407985d916c2 0x3ec07c8203127a 0x14e42248109021e 0x249449581ff1252) (w 0x31c01889311266 0x76e041892302de 0x76c246866103bd 0x26449d80e711c2)) (q (w 0x3ff46518d3881cf 0x17b451241db9de2 0x12c40ed41df8852 0xdf408740998132) (w 0xd1c15141f582de 0xcfc1a1822f124e 0x1b0c2748b7c83ff 0x2fdc0d489288407))))))) (q (q (q (q (q (q (w 0x2892073c0e71276 0x3a420d4c5f10856 0x2b9c005420d8e56 0x2bfc70482be868f) (w 0x8a0c0c4c50302 0x330449585ef07fa 0x70c7ec82df177a 0xafc00582830d32)) (q (w 0x249401c82b50576 0xc2430b86c11266 0xf6400540239592 0x179c52582b105aa) (w 0x8c2388ef3125e 0x2b24184818111c2 0xcbc13f40239262 0xad617f800a8303))) (q (q (w 0x2a0d6c1ad0015 0xacc00542af855e 0xaae155800a8567 0x2a077c0ef0015) (w 0x38c00540df81be 0x3d607a800a81c7 0x2a17fc6a30015 0x6d4005428b8516)) (q (w 0x6e60dc800a836b 0x7020dec2970379 0xc0c00541c1852e 0xdf65a3800a8607) (w 0x3bda1ecc7690015 0x5540054449852e 0x6ce0d9800a82ab 0x2a238c2972029)))) (q (q (q (w 0xa5c00441bb8376 0x3f614b80fc8013 0x54224cc6af0015 0xa5c2be4151852e) (w 0x4ae095800a852f 0x3062005c6cf0015 0x7c00e84770d06 0x26b401889a489bf)) (q (w 0x99465481288a67 0x142428d85be8253 0x1c84065871e84cb 0x14cc01989b68197) (w 0x17c63f89948a73 0x154e21a8c1a8a9b 0x208457483690431 0x8662f38a231fae))) (q (q (w 0x2fca2abca2d0c7d 0xb7c0b5825b03b2 0xa8c542822683b3 0x218c63d81a30cfa) (w 0xb7c2e680e51106 0x41470b803e844f 0x17dc3db8d550f5a 0x37bc45887710df6)) (q (w 0x179c1a18253044e 0x31ec0d1858301a6 0x39443187930fd2 0xf2201fc2df0b9a) (w 0x584450808b0246 0xcbc3d1816302ca 0x333c4c2857e820b 0x89e29f84ab15a2))))) (q (q (q (q (w 0x14fe211842f1e65 0x10bc29f881511b5 0x68c63d456d82f2 0x13c40ef457185c6) (w 0x161673c891e8afb 0xe065878a230701 0xc4a0abc15712d9 0x3dd460043138e76)) (q (w 0x40e0678103179a 0x3482075c03301d5 0x7ee0fd88db184e 0x104c047850b020d) (w 0x1ec48b80670156 0xc1460940ab82ee 0x2ac43d812316f2 0x6d42d340ab82ee))) (q (q (w 0xef653683bc8827 0x10164df84051255 0xa2c18490351bdd 0x33cc0e182bd057e) (w 0x179c30b86c10692 0x9bc1f483828b1f 0x387c71c8b791d8e 0x13bc1b3828d137a)) (q (w 0x1d7c4cf89c117fe 0x26d419c868d16ce 0xd546278bf700ee 0x26cc01889b7162a) (w 0xe0e4df8961080a 0x1121f4cc55137d 0x26e41f4899f09de 0x26cc01889b712f2)))) (q (q (q (w 0x26f439789c3080a 0x316c4df83830e8a 0x2c544df8cd7136a 0x11418989c0808b) (w 0x1164958383137e 0x27d2189c0e90f0d 0x19321c1c0dd00da 0x168c1dc83ed081a)) (q (w 0x1a5425e83770d56 0xe0c06e806d08c2 0xa5c744406d8626 0xa61bb806f0052) (w 0x33f40328ec50025 0x1a54230844906c6 0x1aac24089fd19c2 0x10dc56a40dd86ee))) (q (q (w 0x118c326844906c6 0x10dc138429786ee 0x2edc4ca42718026 0xd941d985a30cca) (w 0xa5c74480e106c2 0x146c28482710d56 0xef214bc37701ba 0x37428482970052)) (q (w 0x6ec1e7402986ee 0x121434a864d04e2 0x1aac0798b531d12 0xa61bb80290932) (w 0xaa45fc80c709b9 0x118c230864c81bb 0xf3c032863c8377 0xedc02382c084e3)))))) (q (q (q (q (q (w 0x17fc0dc85a6808f 0x375432f87208373 0x29e41a28a28852f 0x2d3402343138d82) (w 0x1a5c1bb81b9206e 0x38c4ca4047968a 0xf620aac1550366 0x4ac0718f73027e)) (q (w 0x55449c40e3932a 0x11e01484bb008e 0x24e2005cc8b0015 0x19a400580e31026) (w 0x1a5402384370762 0x12ec3558b450b4e 0x24e2005c3770052 0xa425d800b036a))) (q (q (w 0xc2429182968017 0x1fc4426896b0aca 0x2d8445888af140e 0x179416f816f2012) (w 0x1c6c26c90b4808f 0x38e18b87331b26 0x9f409fcb1d1a79 0x28a4211816d11b6)) (q (w 0x281c360852b144e 0x17fc023896f01c6 0x2d142d3868f0bca 0x11b453083772186) (w 0x12944df84b7139e 0x12ec28e8a0509ca 0x6f2071c00b0052 0x236c4dd827d1a3e)))) (q (q (q (w 0x22846cf816902da 0x29d42d68c1482ab 0xa243dd81bd1442 0xb8c13c8845046e) (w 0x15945c78a7905b6 0x19140aa8b610626 0x1b040cf89f31326 0x22841fd8d9f0a56)) (q (w 0x5b405888da82ab 0x87c189841f02d2 0x22840aa82171f22 0x14ac284851b1b3e) (w 0x24e20aac4e5140e 0x146c4508ee904f2 0x29840aa87330a12 0x26fc25b89cf08da))) (q (q (w 0x1474502800b094a 0x55607180290976 0x2b1458e8d3d11b5 0x22c43b885dd03e6) (w 0x93c21181b387c2 0x14a429283430ad6 0x2fe423487e9108e 0x55452e82df02de)) (q (w 0x147450280e3033e 0x11b4530864509ca 0x12dc4e789f31326 0xa425284bb137e) (w 0x6cc2b540e38016 0x211c29485250686 0x264c5fc84690fd2 0xd0a0aac2df13e6))))) (q (q (q (q (w 0xb7c0b7896b0622 0x114c06790768367 0x1d7406e82a904c2 0x1fa43f58a21161e) (w 0x26fc4c983770fce 0x273c530816f094a 0x2c16f84b70976 0x6e6014846d14ba)) (q (w 0x21cc6fc8a850bb9 0x236c0dc8de70366 0xf143ef8b1d1a7a 0x162c294852b0f7e) (w 0x13a416f89f31326 0x29840b7815509e2 0x26fc005846d14ba 0x12ec4e78645094a))) (q (q (w 0x21ca0d9c029096e 0x22c42b48df9084e 0x17743e98771109a 0x7cc1a141b983de) (w 0x2c3c42687e90ad2 0x15451b41bd8fa6 0x33c47b87670926 0x6f415082a90d06)) (q (w 0x5bc2d682df078a 0xaa40678c90837b 0x1fc43cd87711bce 0x6f4213856910a2) (w 0x5bc2d682df0372 0x3dcc67e81ba8373 0x38c1bb86ab1e9a 0x7be0708d3c837b)))) (q (q (q (w 0x7bc7a684631a79 0x6cc0dc88db03df 0x162c0aa84e909e2 0x26fc4f989930c8a) (w 0x29840b780e3094a 0x2c25b84bb139e 0x556014846d14ba 0x2f342b48ac516a9)) (q (w 0x1f4c02a8057109a 0x6f406382a90242 0x108c227843711b6 0x16b416f89f31326) (w 0x11b45308a5d02de 0x12ec4df84b7139e 0x4860058029094a 0x19f434a870f0dc5))) (q (q (w 0x2c3c51182a101ba 0x37600583770d56 0x1fa41a1824f02a9 0x2c16f812101ba) (w 0x11b45308a5d02de 0xa425b84bb139e 0xcfc18480be81bb 0x1a3c5878a0f0fd2)) (q (w 0x28142fd85a30236 0x1aac52e816f01ba 0x273c2368a6106ee 0x2c01484bb096e) (w 0x3de208dc19f01c6 0x9e45da8995180a 0x12ec071811b036e 0xa425d89390052)))))))) (q (q (q (q (q (q (q (w 0x113c13e81ee8237 0x11b4530816d11b6 0xa425b84bb139e 0x12ec49c412181c6) (w 0x7447b41558052 0x7d408483c50367 0x13c41ce882b1416 0xb7c1c0862b09d2)) (q (w 0x298452e80dd008e 0x273c4f9899308da 0x2c25289bf096e 0x3f9c5028e9313d2) (w 0x179434780290976 0x3dcc06385a70bfe 0x38c1bb811b168a 0xb845da90be8017))) (q (q (w 0xa425d8a550572 0x17fc0718b450d2e 0x9e41bb811b0b4e 0x25ba005c00b02aa) (w 0x273c005816f0242 0xa425d84b714c2 0x25443a6400b88da 0xdfc35481c50b7e)) (q (w 0x12dc28085110aa6 0x5bc0b589cf11b6 0x1b447d800b12de 0x100c863402982d2) (w 0x12dc1bb86ab19e2 0x2c4e785010aa6 0x3760708ed2808f 0x4ec20a854d0769)))) (q (q (q (w 0x38e21c80911a7a 0x12042de880f0375 0x1aac06e80e304ca 0x5a400589ff06ee) (w 0x11c0b688db0052 0x2aca06ec06d11f6 0x572071ca21148a 0x16fc0fd812714aa)) (q (w 0x2c045880f00be 0x5b446d802902d2 0x22e03688fb008e 0x46e0eb840907ed) (w 0x17c045843914fd 0x5a400589ff0236 0x11c0b688db0052 0x28ca02fc06d11f6))) (q (q (w 0x49420a8147014e 0x34f44c6813b05d6 0x99423f84390122 0xa40b4800b00be) (w 0x23ec023816d11b6 0x28ca02fc0dd00da 0x5a4059813b082a 0x99404884390052)) (q (w 0x236c005805f176a 0x1b447d804702da 0x2a43a5834e8117 0x2c4622814514aa) (w 0x10e4048808b0252 0x48c5da82650a3a 0x5b446d805f01c2 0x5a401480470ab6))))) (q (q (q (q (w 0xa603688fb0016 0x46008800d1809 0x265202fc06f1271 0x46008805f163a) (w 0x3d423f804f1329 0x86c159812b03d2 0x13e1fa86111db6 0x3d423f88071329)) (q (w 0x1bbc19882b30256 0x104c5a28697009e 0x2c1bb86ab036a 0x185c78e404f8022) (w 0x13c49c405f8a56 0x24e40da8b44809f 0x13c1bb80f31ee6 0x22e18e80be809f))) (q (q (w 0x2df41018253181d 0x1d5448d82ef07a6 0x2dcc347808b12de 0x27cc4c983770d56) (w 0x27fc50281df0ab6 0xfec01480470016 0x139400582650a36 0x105c2088a328117)) (q (w 0x2dcc1918e711b1a 0x2c00883770d56 0xb7c4b782650a36 0x13c502800b0116) (w 0x29e1c883b88117 0x27a402f89bf094a 0xddc3558b730b0e 0x11c008802913fe)))) (q (q (q (w 0x22c50384e5140a 0x22e28d800b04ca 0x24e2054c1831751 0x2ed40eb80f119ca) (w 0x161c5b9834d0736 0x2c00883770d56 0x322424840b18116 0x18641c38a211676)) (q (w 0x2bf40eb40dd8a52 0x1c644b78bb501e2 0x28140058b0f1446 0x3dcc0638939009e) (w 0x235a079c08b06ee 0x211c08781090366 0x27cc4c980f30f26 0x2c4ff8a050052))) (q (q (w 0x23ec0238811137e 0x2d147b980c700da 0x3ce0458377033e 0xf1c1f683a11465) (w 0x168a07ac00b16ea 0x1aac18d80f5017e 0x22c408801106ee 0x2fa058c9390162)) (q (w 0x168c74a81b1206e 0x3d649c83770d56 0x31c5da8adb1329 0x25bc16f86470552) (w 0x264c00589ff0162 0x13c4f9806d11f6 0x20444df8a05008e 0x179407989390116)))))) (q (q (q (q (q (w 0x6945de40b181ea 0x19f450387631776 0xaa4150882d019e 0x25bc16f864714a2) (w 0x2c401c8afd039e 0x27cc4c980f50bca 0x16b449c800b13fe 0x3cc03688fb008e)) (q (w 0x22c40889bf140a 0x198a045c029009e 0x2c63cc884d0036 0x144a079cb9d14ea) (w 0x2d4457e8a910ea6 0x11c2ad800b039e 0x22c28e8bb5132a 0x3d3207ac9390032))) (q (q (w 0x4c408dc82d0d32 0xcbc43f824b03aa 0x2654366800b1876 0x486045851d176a) (w 0x204425280a70661 0x29e045801106ee 0x2aca094c51d0115 0x4ae5228a210a56)) (q (w 0x3dd445e8c9509f9 0x124c7088845173a 0x42ac295861701c6 0xddc0f282708263) (w 0x108c4a885bf1272 0xa4760856911b6 0x22c00589ff008e 0x4ee422806d11f6)))) (q (q (q (w 0x181c69e84390b7d 0x15cc507824f11b6 0x11c014833f18ee 0x23ec4b7800b13fe) (w 0x22c28e8bb500da 0x26445338658828b 0x236c217825b00aa 0x239c30a81770276)) (q (w 0x31c0648f730e42 0xddc8558109021a 0x11c07a80291326 0x244f4800b13fe) (w 0x21143c880a7137e 0x23ec027896f1102 0xc2428e8bb500da 0x22c0cb86cd028a))) (q (q (w 0x2fcc46d413b8fce 0x239c11581772026 0x3ec07c876310fe 0x1b340a283090276) (w 0x27fc07a89f31326 0x29c4df80090016 0x23ec027896f0fce 0x22c0cb851d00da)) (q (w 0x7e40e588da8277 0x1d4c29585131d82 0x11c2ad813b140e 0x29c4df800b13fe) (w 0x1474422806d11f6 0x2342b6413b8116 0x132c2df888b03ae 0x10944188951031e))))) (q (q (q (q (w 0x1594760856911b6 0x299417e8a070a56 0x211409d851d176a 0xa44f9899308da) (w 0x27fc02386db0022 0x1b447d808b0016 0x21fa046c0a7137e 0x5e40b285bf012e)) (q (w 0x1afc1848607032e 0x185c6498fa31bb2 0x299417e8a070a56 0x29144ff86ab0a3a) (w 0x14ac30b80e2812f 0x2c04b804681c7 0x22c027800913d2 0x29c4df806d11f6))) (q (q (w 0x91408d4097811a 0x30ec090887f01e2 0x281c08dc6cd0252 0x244f4808d01c6) (w 0x11c05389bf0116 0x27fc03688fb009e 0x1646dd41218016 0x3d3434c82ba8253)) (q (w 0x2408d413b865e 0x29c4df808b009e 0x1fba08dc06d11f6 0x185c3368c950b42) (w 0x46c503852b028b 0x3ec07c88f70ec6 0x291404b896f0242 0xa44f98993011a)))) (q (q (q (w 0x2c4ff804701ea 0x29c4df800913d2 0x1b447d808b009e 0x283c75f8a0a811b) (w 0x146430383c50276 0x1dc43668e7107b6 0x1d9c4ce856910a2 0x27a453a80f514f6)) (q (w 0x264c045804f0012 0x26fc03688fb13e6 0xa400589ff014e 0x25e0468523008e) (w 0x28ca08dc28f0251 0x283c063811b0846 0x39c428c86070276 0x25c22d8491070a))) (q (q (w 0x25bc0a28a070d9a 0x27fc008802913e6 0x1d8c3b38a450016 0x3d453d8c250eea) (w 0x27a45108a751326 0x148c045804f0012 0x11c05389bf011a 0x114204bc06d11f6)) (q (w 0xedc49c840f155e 0xc3c1c2822b05f6 0x19ec36483090922 0x156430b8c931f46) (w 0x27fc4df855b140e 0xccc5228a210a46 0x2f343f0809714ca 0xddc5108a7514f6))))))) (q (q (q (q (q (q (w 0x11c07a80111326 0x13c00489e90016 0x26fc03688fb0116 0x260468523014e) (w 0x254427e84cb0b7d 0x105436d800b08da 0x444f989931466 0x236c7ba85650116)) (q (w 0x15a421284231d82 0x1b447d8009108a 0x27fc04685230052 0x2caa004c0470016) (w 0x1cc474340118d1a 0x11e2a1892c8053 0x1dc41fe88b11129 0x1154241404f8d82))) (q (q (w 0x61418a844d1256 0x22fc3f88bf31186 0x2e9c277892d0982 0x24a449a88b71446) (w 0x183a036c7f90cce 0x39c036892d05be 0x1b636d89231272 0x12603680491271)) (q (w 0x24e459d86611665 0x1c241848c930cf2 0x24e2036c92b0c2e 0x67449c408d86aa) (w 0x24a402480eb1256 0x26449640498cce 0x1d0c55f40979882 0x3944073892d0133)))) (q (q (q (w 0x12602489371272 0x3ff2053c1871245 0x28fc2a8854b0c0e 0x1a7c07384ff0e82) (w 0x12449e86671272 0x46e396893881eb 0x24e4090c72d157d 0x12449e80f5125a)) (q (w 0x1b4c23282488093 0x4a61868fda81eb 0x3212024c04907ad 0x1ce437a857905aa) (w 0x3f0c382893b0d7e 0x1fc404189230c2e 0x53c4408a45111a 0x12b430b88811676))) (q (q (w 0x516129865a8277 0x23a204bce51012d 0x2fba0a3ca730bb6 0x1a5424d414f8896) (w 0x123433080490a46 0x148c24d41559272 0x24e424686610092 0x22240158a6282bb)) (q (w 0x6761bd869f0472 0x16a4651802b1ea5 0xd8c1bd8bd1033a 0x57423384651c56) (w 0x1a7c04b866102aa 0x123402485231272 0x39c090892c8057 0x199c01587411272))))) (q (q (q (q (w 0x96c0b58022812f 0x1ac454489371186 0x20c49180310982 0x148c04688e10047) (w 0x24b40bd892901d6 0x199c3a0893901ce 0xac4958097127a 0x254028402b8092)) (q (w 0x147c33081da8093 0x24e407380330e82 0x23601586671252 0x2561ff82df0711) (w 0xb7c23a80c7068d 0x22dc54a8a23174e 0x115401584e51926 0xc449880831246))) (q (q (w 0x1a7c27d843b0d82 0x3ac046892d1272 0x136a04bc6671252 0x115454a8a2313f2) (w 0x34c19c412181d6 0x2d2c1aa8bfb11c2 0x22dc51a877b061a 0x13942c589250242)) (q (w 0x20c49184550056 0x24c430b80eb0d82 0x25c298852f0062 0x24e434f84fb0876) (w 0x23449686671252 0x25c04c8936812f 0x25e046892d1272 0xac28a85051ff9)))) (q (q (q (w 0x24ac36c808d125a 0xae046892d012e 0x3ff4651843507dd 0xac33385150a0a) (w 0xea43f2408d8966 0x12cc71a8113095e 0x236764808d031a 0x199c6538e031b8d)) (q (w 0x2e3204bc4b30056 0x110c3008b110a8e 0x1a742aa84fe8133 0x2cec636411381ce) (w 0xfac48188c3039a 0x23449684b3070a 0x185c015892f0b9a 0x24c42598cd1012e))) (q (q (w 0x24dc04189230062 0x44c49e80e71352 0x5d4046892d1272 0x44e4d480e6812f) (w 0x142c090c0e71271 0x23449684b30476 0x44c49c4097812e 0x23449680970227)) (q (w 0x14141e1849e811b 0x12ac2a1817b0fca 0x25e089892d0896 0x14542828ca307dd) (w 0x3b64255802b0cce 0xe92089c5410956 0x44c2a98ab50236 0x3b7a089c0970a82)))))) (q (q (q (q (q (w 0x24b4073869d0e46 0x1bc2089c9390226 0xba208dcb3b109a 0x1f742bd82f50ef6) (w 0x36a43f888811176 0x2cec43380d3133a 0xb342b5856510d6 0x185c6828f5b0de2)) (q (w 0x2a542e6858300e6 0xbd4574415590ae 0x1dec293852d0bf2 0x291403688871612) (w 0x211442587f11676 0x160c492893310a2 0x185c015892f0b9a 0x15740a28ae880db))) (q (q (w 0x24742b441458a5a 0xbd43bd81450252 0x2cec43388811176 0x34147ad86f102aa) (w 0x2494499885700da 0x17342c186671252 0x1b630b802b125e 0x1b442388630de1)) (q (w 0x1b6c2c185cd0c2e 0x24e401880e71262 0xac49789251266 0x24f404b8937091a) (w 0x238433389290226 0x29a036c0a7011a 0x234470806d02de 0x24bc2e683d680db)))) (q (q (q (w 0x8b2053c9370056 0xc417f89310276 0x2a240e68939124a 0x3f5c6f78df9008e) (w 0x199c4948ccb1782 0x248c036892d0956 0x24bc2f380a7030e 0x1b0404b89370056)) (q (w 0x8a023c113127a 0xc449889350a46 0x2294522817b1272 0x24dc04688e1008e) (w 0x24ec036892d012e 0xf5a023c113127a 0x24ec02384e50412 0x1234015892f1266))) (q (q (w 0x44c49e8097126e 0x11ca023c1871246 0x11c28b873902f6 0x11e49c806d125a) (w 0x1b604d809d0685 0xc43a1890d047d 0x8fc29d8574811b 0x25e22583cb0a0a)) (q (w 0xac333808d1ff9 0x13ec225809704ea 0x1d0c01887410056 0x23602386671272) (w 0x41c45fd84e50045 0x178c1c583c502f6 0x1b04657852f0a62 0x24cc291864b127a))))) (q (q (q (q (w 0xc44988455124a 0x179c49c80831246 0xac497808d126e 0x24a4023892b01d6) (w 0xb6410c40238cce 0x228c45b825304b2 0x185c5558c710d72 0x25e07585e70692)) (q (w 0x8c04b864b1279 0xac49789251266 0x20c49180311262 0x24ac33389291272) (w 0x2340538937008e 0x2e42c7893c8047 0x29c01188e1031a 0x24c4491808d126e))) (q (q (w 0x24bc49c80310106 0x11c49580eb0056 0x24b2011c6671252 0x11c3a080230242) (w 0x299416840238cce 0x11e12f80228057 0x240a041c6070b7d 0x244c0a6408d888e)) (q (w 0x14745068125012f 0x2a8c51a409b8da2 0x29e30b8b3b148a 0x3e4a073c1b10045) (w 0xb7c07241138386 0x4860e8802281cb 0xc450284ef0a65 0xcc4e141298b5e)))) (q (q (q (w 0x1c4011413b9362 0x1074025878880e3 0x2946e7404b82ea 0x51656e8704814b) (w 0xdf40d69037026d 0x17e20a6c3030046 0x3e4c0538da91102 0x173430b90131f36)) (q (w 0x46c3f740a785ae 0x17342c186170fce 0x29e5b880a68237 0x1642f484bf0675) (w 0x3fc7cd80031976 0xb5c053830d066a 0xec2e685830c2e 0x5bc33687650ef2))) (q (q (w 0x3fc0018058814f 0x1de43b280a717e6 0x43c01d811b0cda 0x17340ad8073167e) (w 0x34c0b786170b06 0x2ac06082ba80e7 0x23341708afb03ae 0xd0c5f98309049e)) (q (w 0x1cc4da816f067e 0x26cc34e86bb0cea 0x5347278961005e 0x26f40118b2f1386) (w 0x26dc02288ed1c8a 0x29e4dc89790062 0x2442918b651b49 0x139428580a50872))))))))) (q (q (q (q (q (q (q (q (w 0x1d41c681c9037e 0x9b40f540ab82ee 0x40dc05540c18362 0x15a2055c0750182) (w 0x3b82060c0a51152 0x3d6c54c884b07ca 0x30429684bf18c6 0x15cc18683cd10ea)) (q (w 0x2ac466842f04b6 0x185c36d80a705ba 0x1cc4da80d302de 0x26cc34e86bb0cea) (w 0x5347278961005e 0x26f40118b2f1386 0x26dc02288ed1c8a 0x29e4dc89790062))) (q (q (w 0x2f6c3c584e50175 0x2cfc087803b09be 0x1fac5878a950eba 0x1cc4da80a70fd2) (w 0x5bc35d867501a6 0x25e44dc802f1366 0x26f401889b70d3a 0x2cbc4e180231c8a)) (q (w 0x23b40a68e4f12c2 0x14b41c9402f808a 0x29e53683b480e7 0x8a055c1eb0045) (w 0x18401140c1835a 0x46e0e9802280c3 0x3aa0a6c1e10045 0x244ee4155874e)))) (q (q (q (w 0x61e79a802282bb 0x8a000c4c70001 0x1cbc4e9419d83fa 0x45ac41a58e8e) (w 0x8a000c02318b6 0x79c01141ad841e 0x6ce5a780228363 0x8a0dac2c31af5)) (q (w 0x5bc46741b995d6 0x5c447741bb9182 0x340c0eb41bd82d6 0x7360e78022837f) (w 0x73e2a585510b7d 0x22820e8cc570405 0xf541e781d715c6 0x26520e9c8430792))) (q (q (w 0xf544ae81d71352 0x74c1e783c91086 0x756225855283a7 0x4ba0edc0312165) (w 0x6f40dd412f852a 0x6f65d280ea8377 0x203a0efc5cd1145 0x174c07541e182ee)) (q (w 0x79e12080ea83cb 0x3aa0f5c4b717a9 0x17542f040c38186 0x7ee2eb887883df) (w 0xfaa0fec3570f71 0xd5c012420f8966 0x32e01880ca804b 0x3aa10bc2df0701))))) (q (q (q (q (w 0x13a42fe40438086 0x8de3608d3e8433 0xa3a0c1c18307e1 0x5bc0cd4239885e) (w 0x34606884de8337 0x8a11dc5cd0b1d 0x9b4011424184d6 0x97e1378022848b)) (q (w 0x8a0d7c1af0045 0x9e4011426184ee 0x9b613d802284d7 0x8a131c2630045) (w 0x1dc011407580ea 0x1ae035802280ef 0x8a033c0670045 0x724011406580ca))) (q (q (w 0x6de0db80228393 0x8a037c06f0045 0xb7c1ce402383d2 0x16e2ea805a83d3) (w 0x171a098c0eb0261 0x1dc1dc426f8242 0x9d603a8d6a84e3 0x371a13bca550ec1)) (q (w 0x2fdc4ca4279898e 0xd7c1b0827084f7 0x170a138c995098e 0xd940eb862d06c2) (w 0x57c41e4289909e 0x22440e980171812 0x2e8c449428f84e2 0xa3e4ca81d7051e)))) (q (q (q (w 0xa3e1478c871071 0xd2c14ac1c91951 0xd4214bc31b057e 0x2e0c33742a184d6) (w 0x13c420342b382d6 0x1d9c3e182ed04ba 0x33c064875b179a 0x5bc16f81d10bee)) (q (w 0x57a0e8c96b045e 0x340c44942c3802e 0x74c161883d1812 0x224413d883903ae) (w 0xaba161c99504e2 0x79c5b080c705aa 0xbfc1458e3b109e 0x75c0e984ef0586))) (q (q (w 0x5c0af883d02de 0x9c444881bf1126 0x5c13d8838802f 0x2ce443d4017932a) (w 0xa9200bc995002e 0x42e067810b003a 0x6c415c81af14a9 0x74e1308296837f)) (q (w 0xec00e89270009 0x34c59f82a9021e 0x2e34181896f0456 0x1fc44f982d505fa) (w 0x25820f3c7710f36 0x55c0af89711352 0x23cc0d6896684e3 0x98c102427b8062)))))) (q (q (q (q (q (w 0x21a4056426384be 0x73470d40ad917a 0x12cc08b8f7d0732 0xdec01b411780ee) (w 0x2c6c2c24037836e 0x117c28e84a5160e 0xae60908ce2855f 0x9da166c293002d)) (q (w 0x53405a81c900fe 0x1a5c190427784c2 0x48415f82bd0612 0xa9216cca451442) (w 0x39e2170c0c9050e 0x98c33842e99916 0xe6c08d85c884c7 0x148c0e18d9a8237))) (q (q (w 0x2cec5228cf510c2 0xa440df42eb8c2e 0x90402381c1040a 0x6fe09080230362) (w 0xafc15e839f0045 0xaf60e482048383 0xa4c176c1cd002d 0x5a177ca931522)) (q (w 0x5940918125121e 0x3b1c5ff416582c2 0x1dc018848d001a 0x317c13c42f5898e) (w 0xc466b81cd18aa 0x6c413cc4c700ee 0x9e40e042ff80ee 0x123403b82f505fe)))) (q (q (q (w 0xbd630b804e84f3 0x1c9a13cc279139d 0xf9c0f742ff85b6 0x6c60e081b083df) (w 0x120e0c1cd00ca 0x1672002c0070192 0x29d2003c5f30346 0x6bc0a641a38a56)) (q (w 0x1940e681b2829b 0x46e316811a835f 0xc0e2ff825f0ced 0x5a188c2410409) (w 0x3e00a8013001e 0x3a009c4b70499 0x7ac00985450a76 0x1fc1228228802b))) (q (q (w 0x39c2d2422981ce 0xb0a126c6a50c12 0x2aa035c06100d6 0x239a10dc21b0442) (w 0x26ca110c555065e 0x1041e2427984f2 0x1064057800e8083 0xb0e2678c38815f)) (q (w 0x1cc4014827f001d 0x246048800e8053 0x18a45c58099001d 0xc9a04cc6cd0e4a) (w 0x96c5e4427f84be 0x9c3d48ccc8627 0xc5623a847709da 0x21fc5ca863b0105))))) (q (q (q (q (w 0x1a945c581350266 0x59c36685551876 0x7543f240838496 0x3d6272817b01ea) (w 0xafc1a980d905d9 0x5d403b832f0222 0x63403b81188267 0x8a20b3c4c3026b)) (q (w 0x9fc7fb42298c12 0xda442040298052 0xeec28283c28497 0x113403a8a890322) (w 0x1bc01b427f8956 0x13ac36f822c806f 0xc5e00c81fc85db 0x1d40ca82950045))) (q (q (w 0xc9c007429584c2 0x9e613c88ee8643 0xbda198cb0b0b7d 0x1a5c1d686f90e26) (w 0x1b342e385c90d12 0x1bc14442f7971a 0x91405a406580ca 0x2e82144c17700fe)) (q (w 0xcb60fc832d103e 0xaec39087c10a41 0x3492196c693065a 0xb6c69d433589e2) (w 0xcb619682ba8673 0x2bda19dccd309a5 0x87c52a43458e66 0x98413b8195016a)))) (q (q (q (w 0x3b9c04880b2843f 0x2ce136809182ee 0x3b9c048843f001d 0x11c641427784da) (w 0x39c05540478482 0x12e092804a81cf 0x1a6a1a3c18b0695 0xa4415e4349850a)) (q (w 0xaf615d82bf040e 0x28241978d5f0659 0xd4630e8776869b 0xbda1aac69d1cb1) (w 0x2bc0fc83970242 0x1b340bb81cb11ce 0xc4a057c32f0aaa 0x2bc46d85732126))) (q (q (w 0x1b342aa8c3b0c2a 0x1a120fcc355140e 0x1b2c18a84770b22 0x1df422c828705c2) (w 0x8402a80790f16 0x2cfc2dd89270142 0x1dc43c08a95021e 0x14dc20587f10f36)) (q (w 0x1bcc4468883110a 0x185412d842f0626 0x1554057872111b6 0x264c24684a90db6) (w 0x34c1aa8a070d9a 0x139c0fc830902de 0x45c47d84e509da 0x1094020407986aa))))))) (q (q (q (q (q (q (w 0x4b42458ee5164e 0x8744f441f98692 0x197432d85e50c2e 0x12fc02087ed110e) (w 0x1d4c0fc852d0aba 0x13941a483551326 0x13b4273855b0666 0x1e437e848d0952)) (q (w 0xd4210ec16f01a6 0x19b437b87c70bca 0x15a442887f103ce 0x277217bc99302de) (w 0x2c3c6888f7112a2 0x19b410387e90396 0x10bc3e38ae911b6 0x264c24684a9084a))) (q (q (w 0x12fc020847c840f 0x1d4c10382f70a5a 0xc2c18683551326 0x156c19984e5043a) (w 0x123425484ed09ce 0x5bc06980790dfa 0xd5408b88fa80f3 0x27fa03cc079040f)) (q (w 0x2d203cc07906aa 0x111404087f117ce 0x2b9446d885102ee 0x2c8a05aca8b0ad2) (w 0x1dc4493421d804e 0x1fbc0ff42f78fe2 0x7fe3c98799161e 0x236c0388b8b04ed)))) (q (q (q (w 0x56213bc16902e2 0x9dc47d41598d26 0x3dc410e427782de 0x87658789830552) (w 0x246572809111b5 0x1fa41a18de7049e 0x318c57483cd043a 0x264c4f984ed09ce)) (q (w 0x3562189cd9f01a6 0x214443588bf1aee 0x236c1448b16862b 0x27a4213812115ca) (w 0x14b442883150ad2 0x73405b8016862b 0xb043b280ff06a3 0x2cfc0ac89f10076))) (q (q (w 0x1e6c0f382f7021e 0x22843008085062a 0x2e2c6cf831307f6 0x1234184830b061a) (w 0x264503899313e6 0x26a413b820701a6 0x311a1abc07909ca 0x318c57483cd043a)) (q (w 0xd861a484ed09ce 0x19c421386151dc9 0x1fc41a0824f04ba 0x367c45083150c02) (w 0xfec13b86451716 0x1f0c04c8a070a5a 0x14b409682dd0f0a 0x281c4c989f306c2))))) (q (q (q (q (w 0x34c1ab83490132 0x1e44d48277040e 0x93c128809084bb 0x180404240919b3e) (w 0xd9c1db8ca315e2 0x3fc4bf80b708ee 0x43c029803b01a2 0x1fac5878a950eba)) (q (w 0x24463b819b0fd2 0x27cc2468b8b1b3e 0x318c3c780d304ee 0x264c4f984ed09ca) (w 0x2e2c04840b7840e 0x2dc2968627164e 0x9dc1ab825d0123 0x1e44d48099140e))) (q (q (w 0x109c16e878280f3 0x188c772812d164e 0x2de1a483610a5a 0x367c57280b311b5) (w 0x1e2c1a882c08167 0x1e6c0f38b3f02b2 0x36ec428805500ae 0x21405984270ad2)) (q (w 0xfec29688a10c02 0xc2c5c58d9f0626 0x9dc4c9848d0612 0x34c04c8a0709ca) (w 0xf344374085840e 0x2dc29685cf025a 0x264c4f9808506c2 0x281c03c82770c8a)))) (q (q (q (w 0x21610380d30132 0x281c042830d0121 0x10ca042c2770132 0x85422c82e11316) (w 0x28432c80550f16 0x1dfc443810f0042 0x1fb45878a950eba 0x102c0cd87e90fd6)) (q (w 0x185405a825b0ae6 0x2bc61d88a111b6 0xfec21285551716 0x81c06983610692) (w 0x13b436d84e5091a 0x27fc4c989f300f2 0x882010c6cd010a 0x27a42e689dd0106))) (q (q (w 0x15543668c3b13fe 0xe5c0908dbc8107 0x8418485550106 0x21403c855b0666) (w 0x20e43f89dc8043 0x484137803520a9 0x20c2e689e9072e 0x1394010822b0d9a)) (q (w 0x8604289ff00f2 0x221c5c68b350cb1 0x1043f6822b0c3e 0x14b42ae84bf06c2) (w 0x139c27281f90692 0x1a64160403589da 0x1fec0e48d110942 0x9ba041cb8b0a26)))))) (q (q (q (q (q (w 0x27a41cb812120aa 0xc2404189dd0b9a 0x1d4c10380d3006a 0xccc2728021140e) (w 0x264c4f980790ab6 0xcc2010c08513fe 0x83c2598b8b0312 0x5bc57288db11f6)) (q (w 0xd54042802102e2 0x8415789ac8043 0x17340ae402186aa 0x2c7400b403593d2) (w 0x129473c80799636 0x13bc4d6845f09ca 0x1d42041c021140a 0x8945db8371039e))) (q (q (w 0xccc2ad84e51d3a 0xc4197832c810b 0x13bc4d88daf0123 0x1bf40314085810a) (w 0xccc258808500c7 0x21601080830ab6 0x2b32050c0310699 0x18c05040af80ee)) (q (w 0x156c19980850962 0x27c2031c0830042 0x26c2042c309057a 0x13bc0318c871c3e) (w 0xa3a050c0830962 0x117c25880e11636 0x2d622f846f1cda 0xc2425c40b78962)))) (q (q (q (w 0x1a3424d82bb0a46 0x38625886bb0d16 0x2dc07080af11d5 0x139427784b10142) (w 0x97c19040a18106 0x1a2c50f856f1822 0x19146068a090d6a 0x98a057c4e50962)) (q (w 0x40dc22186051492 0xaec007832b064a 0x1a3424e8e9b1de2 0x12c401886bb0d16) (w 0x28405786fd016f 0x86010808300c6 0x8a2031c1d50aed 0x2dc4e64083860a))) (q (q (w 0x1d45c340a18dfa 0x1dbc4e9407f80fe 0x2712050c9cd0142 0x1bf43a8823b0e16) (w 0xc44e3854f0666 0x155404840af8c8a 0x191405789d30123 0x28601083550142)) (q (w 0x150c2bb82cf03a9 0x6dc66a40af895a 0x5ec05740e18d3e 0x1bfa050c4e50142) (w 0x2fc15f824d0392 0x5ec5c58062815f 0x844e780638a86 0x273c25580a109ca))))) (q (q (q (q (w 0x53a0acc0a10042 0x28401089cf09ca 0x273c0bd822682bb 0x5640ae874d0042) (w 0x56637e83330142 0x273c0ac80f5140d 0x2d2010c0210142 0xb944af40a189ca)) (q (w 0x25c2050c0210142 0x37cc05ac96309de 0x2860108e190142 0x191424686db04e1) (w 0x2d44af40f58042 0x129c07a82e502b3 0x512050c0210142 0x1d445d940f58c2e))) (q (q (w 0x51637e802102b2 0xa5401183090225 0x121a089c07504c2 0x82c453415d8962) (w 0x5120c4c5ef112a 0x286050835502ba 0x1b6c546869d1dbd 0x354c74e41458042)) (q (w 0x30b44d8415d82b2 0x66c6d78e5a8337 0x13bc6af8e5a836f 0x321c0cd872f036e) (w 0x284010814502ba 0x258c0d28aa4828b 0x28601080a1028a 0x5160bc831f069d)))) (q (q (q (w 0x23e047812f0409 0x72410282fb0059 0x2cc415f86930522 0x284157402d8636) (w 0x25bc272802c825f 0x1be2016c0a10042 0x1b440928b19012e 0x14fc144808e812f)) (q (w 0x236c57282611a7a 0x23e0bc8423085e 0xa5c04b82430621 0xbf429181790636) (w 0x27a42e68cf4812f 0x14c59d8a45037e 0x34c2b48dbb108a 0x4964ee89ff135a))) (q (q (w 0x236c572818f043d 0x27fc0928423085e 0x5b40e988da824b 0x139404b812502d2) (w 0x844b789cf05fa 0x28409788fb005a 0xbf40a28602805b 0x13940168abb04d6)) (q (w 0xb601080a112de 0x25bc0168d0b140d 0x582016c0a10042 0x25e09188b50146) (w 0x28e010818712dd 0x28a04bc179012d 0x1bf4050802d0e96 0x25c578849e8147)))))))) (q (q (q (q (q (w 0x214a04bc4a51cf2 0x25c68880d7180a 0x60a04bc4a51cf2 0x5e4445807b00ce) (w 0x35e0bc829680cf 0x25bc27280971359 0x273c50284ef0042 0x4962528e78812f)) (q (w 0x28401680970145 0x13bc09289ac812f 0x2844e7802d140a 0x1346c740a389ca) (w 0xc8c08f8179002e 0x25c50380a30aaa 0xb450284ef135a 0x284010896f139e))) (q (q (w 0x3b2446f8146805b 0x25bc0c984e50956 0xb42a1802d0042 0x12ac2258e5e809b) (w 0x25bc026874909ca 0x2a92026c02d0042 0x150c54040978e8e 0x12cc016c02d009a)) (q (w 0x3a340308f7c809b 0x25bc016804d159a 0x3c1c0ac404d8042 0x8425a84e51dba) (w 0x86016804d035a 0x13401084b50269 0x11c06b4021805a 0x11e037814c805b)))) (q (q (q (w 0xde41e88391014d 0x3522026c2e900de 0x22bc42685650a46 0x28144ee85e72012) (w 0x5bc01082af0012 0x1864e7896f13fe 0x19b47ad8da90ac9 0x1e643cd87ef10a2)) (q (w 0x2a5442389908143 0x3fc00180bb00b2 0xe01d87790eca 0x2c3c54a80d1113d) (w 0xec001866d0fd2 0x5bc050810f167e 0x115c65c400381a6 0x11d47ad85650ad6))) (q (q (w 0x1e4c3cd8a9510a2 0x2ddc54a889e80b3 0xa240e540a1908e 0x15ac46d84230147) (w 0xec02980a11322 0x155402c8b3f021e 0x264c4f98021091a 0x26b40018a0701a6)) (q (w 0x8424689ff00c2 0x25bc0b7899313e6 0xe4e788fb005a 0x21442b280950ad5) (w 0x1e643cd8a230fde 0x13403c403b8f26 0x18c2026c45f094a 0x1cc1ee8da903e6))))) (q (q (q (q (w 0x11ec2b2856b1a0a 0x1fbc42889270b76 0x1e643cd8b0f152a 0x166069816f0f26) (w 0x1fc417b8da90c61 0x15ac413842b013a 0x1e2c05080bb0aca 0x2cfc087805500ae)) (q (w 0x12345c580b300b2 0x5bc4c989f30042 0x302450280d30c8a 0x30245028099140e) (w 0xc4b7804d135a 0xe01689cf11f6 0x18a016c02d12dd 0x13600184ab0a2e))) (q (q (w 0x89c3a6854104fd 0x1fa45f988db0322 0x13450282df0ed6 0xb4199802113fe) (w 0xc25189ad01a6 0x2b440a7402d91f6 0xe001802d0db2 0xb61418af51841)) (q (w 0x46408a80d900d5 0xe08b8002809b 0x4e40b28241068d 0x1865ef89a080b3) (w 0xd54031c7511549 0x1e6258848700e7 0x173466582eb1149 0x25cc4b38ef312ca)))) (q (q (q (w 0x156c53e854f012e 0x1e6258803100f2 0xccc03183550005 0x18e010800300f2) (w 0xd9c04ac0750eb1 0x3bcc4d1409791ba 0x12a401889a50412 0x82477988d08133)) (q (w 0x11e41b3809511a6 0x2fcc06982a30d06 0x1dc43f884a90062 0x2e9c4558aad1162) (w 0x29f42ad854f05be 0x29f42ad854f0132 0xa345f98096812b 0x3bcc3b589e10fd2))) (q (w 0x2544f689b101a6 0x29f42a782df033a 0x1e4031855b0946 0x12c40188021091a) (w 0x218006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1121512865716142144),(1,16644759605),(2,51177427936563469212387987540739776516),(3,107599010100150317097590829),(4,16644874453),(5,16175112405),(7,14631420108),(8,990909029164671124),(9,1153045214564884640),(10,1153061707440627872),(11,9798992004),(13,1261025489527685125),(16,1144046261176770613),(17,11812520072),(18,32039855012066195602448405),(20,9445881516150522364094),(21,1148557009845141697),(22,210015244501043),(23,139104932773974),(24,2040039),(25,16979255381),(26,1117019165720191081),(27,1135039062861840517),(29,695760084589329389408634708000),(31,170159960956100157832075112300878797996057),(32,2292174755704676234238833057022001),(33,314468810091766587698415312928),(34,14362550358),(35,96768634437765),(36,932353985658028167),(37,855786744746025104),(38,118757994471477),(39,420610109544294034534921802653665629536309),(44,549703715123988657085319651460),(45,4259615217133407014784872632749628052252082220),(46,1531277205459083284),(47,314474553079777631738553622560),(48,554661215280408353074579939353),(50,127003392024702),(51,990909028963065989),(53,84122438541365),(54,11806281034482084618249),(55,1122437),(56,10268844169),(57,9372067517708096954560),(58,1187977),(59,1253513),(62,71334740884036637108084869),(63,132502762291345),(65,139103590260881),(66,1819524075560116287),(68,1013430876934627488),(69,138555109974229),(70,38387896287281850947977286),(71,9335169500115077177425),(72,140204444614871),(74,338958626372161559721428492688358765928473),(77,76473413554718501531771040),(79,886442145340542819275419435078),(81,122059750514824),(82,314470019017617731374547206164),(84,8117504247267299786888),(85,11812503688),(86,129359748680723983330164806),(87,16980418750),(88,4783680005045774749157731231672740740323229702),(89,136355616866320),(90,9298167925025503092800),(91,139654688809175),(92,1148554810285105312),(94,1540284404982276118),(95,1859774),(96,11611185204),(97,38387564173822132971020313),(101,631421964366411451708906930366),(109,9372026980363782176934),(110,124825760307802113252712527),(111,10000425012),(112,136904567439493),(113,124826276857168573766492182),(114,1032479775865302696978226356277),(115,125905893957768),(117,8322211925),(118,548888),(119,10000310324),(121,39187906601334986866819359137068886097504411762706),(122,314473646385435442613838282814),(123,9408979022454189703388),(126,1139537709519003701),(129,32154218092820564943392167222132992806042644660230),(130,631424382291833152558794416260),(131,1139531663681945745),(133,93097618525725993520513029),(137,58336020924206515445604446),(141,140203907670151),(144,1892519),(148,1135034113918247005),(149,15237582622516415488022),(150,314465182133603519358027694100),(152,172884047721946165269810483394343495532566),(153,2089113),(155,1556532),(157,1144053407936053374),(158,986405429000274068),(159,1117009819536326801),(160,138552828133500),(161,1148555357826039968),(165,131955690741894),(168,623994324093756124719844851765),(170,1531277205459083332),(171,16107044928),(173,34156213151735781605679149),(175,16711688304),(177,1148531717184946321),(179,1843353),(192,17181958363),(195,2097345),(196,6247291679810942793504463536889876),(202,106115624304785),(203,139103120875733),(204,161631296610310),(206,16711950360),(209,103367843513969610435272711),(210,1157562006384918624),(212,309515538777373061912037949457),(213,1315106069726666756),(214,1581209),(215,16174817415),(216,1360008),(217,132504104517768),(218,1720444884026368059),(220,1458311),(221,1008889889078911009),(222,4685909891720541683777),(223,1040456871201275957),(224,135),(226,140202833780944),(227,15238051027666000945239),(228,1433767),(229,14899576977),(230,1368199),(232,156340611225826199587521834366541102693823331374675329985368236038),(234,15101280465),(235,131951194325124),(236,309519165960538665034744758289),(237,1157562001888428096),(238,19647332235236435579535368),(239,13208377720165559361615),(240,13758505095),(241,1148550411231936725),(242,12544222867120810532889),(244,382498151756759435198178190410558245904404),(245,1153045213960839328),(247,33853944789828779494457388),(249,18611342099260499994968268333807779889),(250,1393940871747516479141375800033539079272562696),(251,4649056922773817245740),(253,277332120254960645426268094510),(254,32039855012066195602448388),(255,382494994515688989014953727337641728540692),(256,38388006967746293205024828),(257,4612122919274396745760),(258,12483674284),(262,1148554810352066750),(264,11363685274753373151252),(265,140203840512193),(267,15385147566805177770004),(268,4612172460519565484064),(269,15906218120),(270,567608602120696844904411353793161001803796),(273,9408920467961177161888),(278,500914421643819640010615308132436888911916),(280,13208337187768912715823),(282,13577312602188096593959),(283,115464222261430136812830767),(284,4169401061503622676497),(286,21103766337811040899765554716277588012),(287,42540448221151261524202166818721923276),(288,12953460909),(289,14899601568),(290,11879686289),(291,314470926191642825358326612016),(292,137454054760658),(293,107598567378292548068614221),(303,16174686381),(304,12953460881),(306,131956228137166),(307,123709353992340),(308,132503634845841),(309,16174817457),(310,16174686353),(311,15503999174),(313,132504104681649),(314,132504440307857),(316,123159664394264),(317,136896043286552),(320,12953469094),(324,114360820310152),(325,1466420),(326,309519165776233375327597371445),(330,12953567377),(336,1153054008711561376),(339,309519165776233357734404456468),(341,103365100077108),(342,4237311749177297981555786200275051154778791982),(344,38388006945207401125904416),(345,8194885799888424430850827299790865),(346,12684992564),(347,42540184401239151077975702679794917401),(348,140203236270258),(353,1860040528415645746),(354,63473212966837899587181743815665393708),(356,4612100396326712680468),(357,1139528367697231896),(358,12013584516),(360,139104865665236),(361,136354543165644),(364,1860113648220618839),(370,16712081601),(371,11658900736126696767535),(374,4103507276490550193378779082299520044358828076),(375,2089092),(376,623994323171112632275012427829),(377,15053101672080754704428),(378,420610109544294033325885302574594197520437),(379,15975173130948329078804),(383,1387177408666705940),(384,140203236384913),(385,1153054011127627949),(387,12987079838376689066064),(395,40200694617300197670748229),(403,1153054009516753069),(404,140202632241312),(410,12987070839973862809632),(411,8194407950801318875095517702299680),(412,1711436584052023349),(413,4237560836368527160984127920099813013728673798),(414,11806479192865823432752),(418,1148550409084076192),(425,10738671749),(429,6937188265686821825131012254384150),(430,218259904036963),(431,108311694327940),(437,9445849982156702089420),(438,1459212463857246212),(439,21104030014091578386176649453187465281),(455,13503584177088541343790),(464,1035945575865442438),(469,29319919527919614054105110),(471,9003002017000365596820),(480,1567320846489067604),(482,15053020595190753755202),(486,15089914069593136472110),(489,29319919527907518755242016),(505,108313439240333),(510,51344007512730298545539453113579569196),(512,262472306053458114634186285122),(528,15385134050510213914643),(542,633902075796026815506279694510),(544,314474553079777631738687881296),(565,314473646385412919117069566022),(568,8264825944947502260245),(578,1098998720098902164),(586,1540298698364862486),(604,314474552489441271389002047513),(612,67405289009711401925705864),(618,314470018906806646047871598609),(619,124826092304153396034289690),(624,1013431976244936864),(625,16711950460),(635,262472305979671137239970709570),(636,15503999111),(638,307041169708493863709275947074),(641,16980385985),(643,67132261031769992436841700808414363654),(646,38388006954230545581228102),(666,314468808911066865745063632902),(668,1139537163924963430),(683,1080995317645164722),(689,3911029531088892821543),(691,279807698323392388059114111008),(696,4612194981816908029997),(702,4612194978516762591264),(708,15436906723),(710,314474553079777614144354091056),(715,3468379716618840866835),(719,7221231096757792477544315527307269),(723,129757741613220),(733,11363577191111498047513),(734,9003002018649833783409),(741,1139543211977121997),(750,1387177408666705956),(751,14093884496543895789647),(762,38388006967742993730805780),(763,51177428023221085793878941840464576518),(764,111225344864159682825822285),(774,232759023736076107084845989908),(784,633893310161398325464884510744),(796,9335183028513058496708),(800,5152261935697389953410177455005721),(801,520008286304297976298655523392325186895948),(805,140204444614881),(821,11843381705806361255968),(831,124832438029156795909070918),(851,17114554581),(854,529902414494705247877689942041),(860,38388006967746293205286972),(878,126035128867289459990233148),(895,1425580),(901,17181909221),(935,1148554809278431448),(939,15503335559),(941,14499438108649850052614),(944,869299193499730080),(945,1823994134176776196),(947,1842008532686258180),(949,15385147558008749203476),(951,17114800369),(952,3547445),(955,279807698323500492044639010848),(966,16980549716),(971,29319845686869884097708052),(972,3514649),(973,3547417),(974,3219739),(979,3252517),(982,3252519),(984,15237582624166152822878),(987,1783483730447679532),(991,14499618272979467206722),(994,14794766178158820032578),(995,14942340130748496445506),(996,1878068121400131634),(998,13023964316573926596628),(999,37782326446705681499455508),(1002,262474421489161483201370275844),(1016,3547457),(1017,124834577955048838641868832),(1019,3252549),(1023,3219805),(1028,8892267488468502978696),(1037,1153045214430666897),(1046,17114218662),(1047,1013431976714739857),(1048,307041169708493863709477290050),(1055,140203236565167),(1062,3514721),(1067,3416421),(1068,3449189),(1069,3481957),(1074,3449191),(1080,279808000370424893023302664236),(1091,3481969),(1095,1860053722890649650),(1098,14020088513050473570349),(1104,136354073264332),(1114,990909028627644563),(1131,8276094665860639745236720230613024),(1139,77078245453459833969164448),(1147,15089828501747556081668),(1157,6936846558568276579038940627583052),(1158,9408974517204422500559),(1160,37783433336941040001228877),(1171,96725429056282854917668884),(1178,14093884498193834369118),(1185,111225344855152483302383633),(1205,96718677692073663508422681),(1213,126035128867289459990429732),(1217,15384967400829514850324),(1219,4612100396326377136148),(1222,106115355779217),(1224,12987016787981905371153),(1226,136349240836228),(1227,972891882613964935),(1228,1720444883154198590),(1230,123314603042287727034376258),(1260,1153045214564941969),(1266,14093884491596093415511),(1272,14905541226988472623148),(1275,14093884498192760496175),(1285,12618036870511105556559),(1287,1139548160517644349),(1288,15089733919008555704326),(1289,932341890627543176),(1290,1720444885033271358),(1291,1540282755446382614),(1293,279807698323500494243930701892),(1294,28412966809682178847457288),(1296,3383639),(1297,3416445),(1298,37782916796576829731733536),(1299,37783433354953239219109968),(1301,37783433323428041827393568),(1303,1148557009576927452),(1304,2150098842092411620113823582699524),(1308,881447464110555515214675484723),(1310,8215069155850157857294708054753286),(1312,1148557009375371469),(1314,3383679),(1319,58488547095799759462919609156178034720),(1322,12953575596),(1323,118760209064072),(1324,13208364209916567396422),(1327,14563876948),(1328,14563311640),(1333,136350247157824),(1334,132505782591621),(1337,1013431976446238880),(1338,12618036868861837647879),(1339,29319919505397767626555414),(1340,38387896273767753061204000),(1341,1540282755445891091),(1345,140204444491992),(1346,3121461),(1347,1855536379099480096),(1348,1013431976714764433),(1351,124825649627337670323806215),(1354,3416405),(1357,1860038328989663302),(1361,13208422760010325221414),(1363,17114218560),(1365,1720444885033402462),(1366,3449173),(1368,136905641173207),(1378,12987070831176427241489),(1379,3137857),(1381,38387896273750158727315488),(1383,309521886228302928163606331430),(1384,136354543149262),(1388,3689691127350883926025),(1394,16644120592),(1396,262470492037476332793191841836),(1401,465527215438950560121555613528082893783062),(1402,1458239),(1404,134703060336704),(1409,14093884491596093440062),(1412,886461786031288140784654999584),(1414,1720444885033271343),(1415,3416373),(1417,25692699239116721896062996),(1419,132506654703782),(1422,1745043),(1424,103670075013913113367658534),(1425,32040223973969267557703684),(1427,38387453479834795660148768),(1428,38388006967746293205270608),(1430,3514709),(1431,17114833145),(1432,1581234),(1437,3383655),(1440,96718235024267886302036000),(1450,119687567288493311217205314),(1452,9482747966750613733440),(1456,38388006895682650913603616),(1457,13134644792563942072388),(1460,3449175),(1474,462804790350093481308189430282135533568004),(1476,12618144956902162448454),(1478,16980091054),(1482,5132063721736688662495436910100668),(1483,1661881595122647120),(1485,14228332628),(1486,3514711),(1491,1711437685778513980),(1493,19647332235247982129446932),(1494,12544200349122673680409),(1501,37783433354935644885319712),(1510,1787965337157812228),(1515,38386973855493776128655380),(1519,4612100396326712680473),(1522,1711436585126076507),(1524,126034501659974902866935813),(1525,8296352310013454361379438493581316),(1528,1148539965535903891),(1529,11806425149670160539665),(1531,2040021),(1533,37783433354950489835978772),(1536,14610298737421724516418),(1538,136349240860804),(1540,4612122914324849532953),(1542,1157562001888608368),(1547,1459212463857246217),(1553,1855536379099578400),(1559,1153061708783009985),(1560,139654687866964),(1563,15385147574504980783196),(1565,140204511707358),(1566,2007230),(1567,10330415389651463372805),(1572,115465033918169381509677135),(1574,1126034062429560979),(1586,14020088513050473963612),(1595,11806353092076257017881),(1597,37783101291044111051563044),(1608,239478005787934450217542915456459301486157282133819396),(1609,14093884496544566927454),(1610,1720444884026613847),(1611,1139536064413335652),(1620,12953559214),(1623,38388006967746293205090369),(1627,314470321470415540720478142508),(1629,279807698323500495343442067494),(1632,38388006967746293205008422),(1637,14020097521898996146268),(1641,14020088513050473963580),(1643,16711983320),(1647,127006345150639),(1655,1153054011597529264),(1657,13208364209916567396390),(1660,10367642179909597126688),(1665,16712081633),(1687,14020097521898996146236),(1691,208915598762076),(1694,1117007068609527953),(1698,3099395315889445421062),(1710,1459212464192790532),(1712,13134568226422474448964),(1715,14020088513049668362285),(1732,1013431426019229760),(1733,1711471770773463132),(1734,1148548762098712766),(1743,136355616866513),(1757,29319919473846178935898120),(1779,11806208974138261053457),(1781,1148550411634622662),(1783,14020088513050138124341),(1787,1153045214162182304),(1788,1711436585125814331),(1792,1035950524204638342),(1800,29319919527919614859411478),(1810,34156139369260889183625233),(1811,1661881594988331040),(1814,309514329740872988338164072470),(1821,140204444647665),(1826,16980582641),(1829,12544200348022960726041),(1831,16980582593),(1834,314473646385435442613838397520),(1842,13134590746619634556964),(1848,140204377366732),(1853,8302034753247350751377),(1856,140203236540623),(1871,36875853429412795251048468),(1876,140204444623077),(1882,140754200338648),(1888,12987016787982039588881),(1889,172881056005580874663032708443925809012742),(1913,16711983329),(1929,1148550411634393254),(1949,247614304797877565876598923268),(1952,16711950529),(1953,14093884498193632993367),(1957,4612122914324849532948),(1971,1581222),(1975,140204511576175),(1976,11363649248705133256724),(1977,1022438075987951764),(1978,1585320401457225760),(1983,8276094660117651752209828521984032),(1984,12876304794493026664514),(1993,38387564200851427920691238),(1994,2435051291319650533380),(1997,3910970977696532979718),(2002,13134824936549372452965),(2026,101552757571491348361781273),(2034,119688268305299409180672066),(2036,1153061709118423233),(2043,1153061708514443436),(2051,7231862348606625349765),(2052,14020088505352482988085),(2057,14905446628856040955950),(2061,1878099459092267090),(2062,13134550211474074664996),(2063,15237582630763826569278),(2070,10330320810210796642311),(2075,1564844),(2087,1932095923027591238),(2092,11806425149670295044143),(2102,2150175607069896720337864199553028),(2109,122057469034656),(2112,3910998008641085620268),(2128,8438495061204280295303905735229444),(2133,34155954870289456265691158),(2146,1148554259522642124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2671181 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc010815f00e5 0x8455886ba8043 0xc04880030962 0x269460489ea8043) (w 0xc05b802080c7 0x11e12f804680e7 0x84001876f00e5 0xf9c1f18a1a8007)) (q (w 0x3d9a010c4fd1062 0x22e44328cf30386 0x26fc503861713ca 0x264c01040738006) (w 0xc4df80eb13e6 0x282a03cc5830c2e 0x234056867b173a 0x1e2048c52b070e))) (q (q (w 0x140c4e7809100e6 0xc4df8a07140a 0x2814168800913ba 0xb444f480350006) (w 0xc4df8a0501fa 0x167c3b3407392de 0x26743cd88570842 0x22fc45b838b0ac2)) (q (w 0x324c04685831caa 0x27cc4c989e9006a 0x26b4274852b0d82 0xc4df8a070186) (w 0x3b0457240798bce 0x14ac16c81bf108a 0x281c06189ad0012 0x277403c8003137e)))) (q (q (q (w 0x26fc06189ad0012 0x1e64ff8a070006 0x2cec54781990b71 0x30043d682ad114a) (w 0x2204119901e812f 0x7b412a822d1976 0x185c360809703e2 0x41ea04cc4eb09e6)) (q (w 0x276654834b0482 0x3a7c1428ae90456 0x1b0404c86df0bde 0x148c0c9845501a6) (w 0x13ac18d829511b6 0x1b6c04589ad09e6 0x27cc00189bf140e 0x62457440a19326))) (q (q (w 0xab4458877105fe 0x11dc01381aa814f 0x220c3b88a95054a 0x7b412a822d111a) (w 0x30043d380a703e2 0x168a05bc4f309d6 0x2cb423b8367187a 0x179436f82a30fa6)) (q (w 0x2843408581016e 0x1b0418d829511b6 0x26b422a80d30c2e 0x281c2c586db0116) (w 0x264c4f98003137e 0x5cc12a82ec8143 0x2b64013810f0552 0x11dc53d8ae91646))))) (q (q (q (q (w 0x22045b4889505fe 0x22943c887cb103a 0x24d423587b11172 0x34c4e786c10142) (w 0x13ac3e287a108aa 0x1b6c04589ad09e6 0xc4df8a070b16 0x2864b7899313e6)) (q (w 0x148c121831b0139 0x1f241418b30813b 0x24d423588b70b62 0x281c36080a1013a) (w 0x64c00189bf08aa 0x25bc36d808b135a 0x14c423540a1939e 0x115405080b7870e))) (q (q (w 0xc4df808b135a 0x28650386c10db6 0x2ee1f183df1435 0x10c40ca830901e9) (w 0x8ac654809911b6 0x13dc40b80d3014e 0x26fc4f989930f7e 0x160c05d86c10006)) (q (w 0x281c30b85e70b9a 0xe1c298808c814f 0x28e43e440d18d82 0x279435c88b710ae) (w 0x344053852f099e 0x2844ee85e70b06 0x1b044b78003137e 0x406c41540a1940e)))) (q (q (q (w 0x36c485831919be 0x30041ae8121013a 0x281c36089f31326 0x11544f485870b16) (w 0x26fc36d808b135a 0xe1413740a78006 0x2aac45c8b690922 0x64c053861d0a62)) (q (w 0x161c4d6845509e6 0x1b6c00189bf0116 0x1e44e789ff140e 0xa4c14040a793d2) (w 0x4840df806f180a 0x2844f480a701a3 0x27fc039896f00f2 0x2406840a791f6))) (q (q (w 0x27a405384eb135a 0x25bc47d80790142 0x13d2039c9ff00e6 0xf9c05d40799f02) (w 0x133429580788143 0x1ffc40b407981d6 0x31dc0b584310782 0xc341298b09046a)) (q (w 0x221c1428cf31f36 0xe2c3f887c910ca 0x22fc45b88b91176 0x1b1c26789e5011a) (w 0x56c07580790042 0x1e630b85830142 0x234056867b209d 0x1e4053c3870a62)))))) (q (q (q (q (q (w 0x27a401a800913ba 0x264c50280fd05a2 0x23ec00189bf13e6 0x28404b40ad940e) (w 0xd430b858313ca 0x26fc4f9899313d2 0x29142f386c10006 0x25e5038d2f114a)) (q (w 0x4840e3881b139d 0x2fcc11b88db012e 0x22c445287f1148a 0x139404589dd1a5e) (w 0x26fc50382df0db6 0x68485040978006 0xa1c2c689f1043a 0x16ec15182a90082))) (q (q (w 0x115406982df05ea 0x242a050c3c50f8e 0x236c41589d90a46 0x34c4f981d9042e) (w 0x273c00189bf08aa 0x2ee47d89ad1812 0x10402d8ac70679 0xd744f88e9f050a)) (q (w 0x28405d85e70bde 0x13cc2758fe50f8e 0x25c4d680d308aa 0x1b0427289f31326) (w 0xb7c19986db0e9a 0x23ec00189bf140e 0x16e4ff8073015a 0xaa424880271e75)))) (q (q (q (w 0x34c22a8a171306 0x334c4ee808b135a 0x22dc45c8a2316d2 0x1874298804f1556) (w 0xb7c360805b077e 0x264c03980ad0db6 0x281c4ff88fb13e6 0xa8a027c003137e)) (q (w 0x2c843e581a31422 0x1b2418782330f62 0x264c6498b030cfa 0x25bc28189cf0a56) (w 0x16e00189bf140a 0x28445e681a70551 0x1dc45b481a314f6 0x1ce29588bf1172))) (q (q (w 0x140c4e7899300b6 0xc4df8a0512de 0x6d4173830e80b7 0x1f6c29586171606) (w 0x27cc4c987c50fc6 0x25bc28189cf0122 0x23c1834097940a 0x273c04b88bd109a)) (q (w 0x16c502896f0a06 0x30043e283c50fc6 0x277404889f31326 0x140c4e782d10012) (w 0xc4df8a0512de 0x10a45cb85f880b7 0x22d44c68d3c811f 0xbf428e809b0846))))) (q (q (q (q (w 0x5b442688db060e 0x279453c88bd02d2 0x14ac4ff86170d8e 0x16c0048503139e) (w 0x14ac00489dd011e 0x23ec4b78503139e 0x185c1688035009e 0x26fc50280fd13d2)) (q (w 0x16e50389ff0006 0x19f45478a111755 0x96c5f98acb0fce 0x20ba048c61702d6) (w 0x148c29589cf0a1e 0x8d45088506812f 0x2da4443843114ea 0x22e445d80730ee2))) (q (q (w 0x25c5818f93117e 0x205c4f8809111b6 0x30043df87c7078a 0x27740ad89f31326) (w 0x281c30b82d10012 0x752039c003137e 0x273c0bd84e1032e 0x91a048c5230a56)) (q (w 0x10404883371faa 0x1cc40b89f105ae 0x27cc4c987bf0f8e 0x2774053861702b6) (w 0x26fc50382d10012 0x10b42b340418006 0x39ea039c16b04b6 0x25e46d844d05a6)))) (q (q (q (w 0x273c28784b700e6 0xf6c47d8091011e 0x1ce00489dd0bd2 0x96c65d8535164d) (w 0x185c0ad858302d6 0x12dc2de8039012e 0x1474048808f139e 0xf6c2f4807305ae)) (q (w 0x23ec01a89f30082 0x185c168800913ba 0x26fc07e89e9140e 0x3ac3c6804f0006) (w 0x27fc00189bf140a 0xc3482c404180b6 0x12dc31c40739f36 0x17941b38b95141e))) (q (q (w 0xa64732901d0a3a 0xe2c142807305aa 0x56c0468cf30f92 0x219400489dd0b06) (w 0x22dc45c87f110ae 0x14bc22d89e5117e 0x16c19980410d8e 0x1e344f480350c2e)) (q (w 0x281407580fd05a2 0x26fc50389ff13e6 0x2eb44d640418006 0x1b6c04580d080b7) (w 0x8ac09080da80e7 0x161c624833915d2 0x27745108a45115e 0x179c2f7881d165a))))))) (q (q (q (q (q (q (w 0x34c22a8bfb08ea 0x27cc4c98073135a 0x13c00189bf11f6 0x281c02086c113fe) (w 0x1cc020408d93d2 0x2fea039c96f13d2 0x1cc4d680d308aa 0xc4df808d0bda)) (q (w 0x1b044ff804f11f6 0x1ce4b78a070082 0xc3c3ef879d0239 0x29ec50a8b0d058e) (w 0x22945108a4509ae 0x26fc22d852f0d82 0x2c34840408d8006 0x23e2978a45142a))) (q (q (w 0x1b0447d808d0dc9 0x2346324097940e 0x1b0436d808b13ba 0x11d4047881c811b) (w 0xb8c04689ad01a6 0x1cc22d809705b6 0xc4df88fb13e6 0x27fc5038041009e)) (q (w 0x244401381fc80e7 0x160c5948b631cca 0x22c01a89dd0bce 0x1b0436d89f308da) (w 0x24d4298805b0b5e 0x22ac5228aad10b2 0x9e00189bf114a 0x2074522809d1269)))) (q (q (q (w 0x30c22a847514d6 0x277404589ad01a6 0x1b6c47d80271996 0x13c020807312de) (w 0x27fc5038003137e 0x22c72589ac80b7 0x2a545118ccb13ba 0x16c22d89e5116e)) (q (w 0xc4df88fb00e6 0x281c02086db009e 0xb4c009405b93fe 0x71c4e7818503d6) (w 0x4e00189bf0242 0x4c4f489e5004d 0x2fcc46d8bdf135a 0x22c445287f1148a))) (q (q (w 0xccc16f8ba70e9a 0x13c02086db00b6 0x23ec00189bf140e 0x1940df401393fe) (w 0x22c37e82b90526 0x27a407e896f0026 0x8a013c003137e 0x236c0908ae504c2)) (q (w 0x79454a88471322 0x23ec01389ad0252 0x26fc4f480fd13fe 0xfe2011c96f0006) (w 0x273a013c0870c16 0x4c01180418426 0xac502402392de 0x64c00a402b92de))))) (q (q (q (q (w 0x2d8a00ac9cf0e6a 0x1e4c42b8be903fa 0xab2027c5e70212 0x186c43888ad0d8a) (w 0x179c6b08a1b10b6 0x1e4c61f405b8b06 0x940fe8c1717d2 0x1ce2f3857100b6)) (q (w 0x13a043c14b075d 0x3c4008408ba156 0x461778aa706f2 0x3582046c01309ca) (w 0x32401280f310ba 0x22e85585e70116 0x2344d684ef0081 0x4c001896f0056))) (q (q (w 0x16c18b8104811b 0x13c0b6855f11b6 0x148c2d789f31326 0x26fc2b885290a4a) (w 0x2a2027c9ff0006 0x41421c806900f6 0x22843cb816d11b6 0x16bc02783db0852)) (q (w 0x13e4ff81790a46 0x10bc0eb806711b5 0x945e6805b0072 0x11b44f9899316aa) (w 0x14a429285af006a 0x27fc00189bf0ae2 0x25ea033c0c9019e 0xcd45128847053e)))) (q (q (q (w 0x236a03dc4290bce 0x228403d816d02c6 0xc74027806707b6 0x5e42d7803508da) (w 0x244ee86a7163a 0xc740b1404f93fe 0x9402d406782f2 0x10bc0b6879700f6)) (q (w 0x13c132806711b6 0xd423689f31326 0x15c429285290b5e 0x244ee8003137e) (w 0x1afc61b404f93fe 0x123c04f88e710c6 0x13c29185830b5e 0x2344b7831d02f2))) (q (q (w 0x8c2d7802b006a 0x23ec00489dd0026 0x8e4ff8003137e 0x236c35f842f144d) (w 0x4413281630286 0x179c4b7831d02f2 0xc00489dd0056 0x4c046802313fe)) (q (w 0x46009896f002a 0x27fc4c8829511b5 0x211c4b78013063a 0x23ec0698475152a) (w 0x444d68455011a 0x25bc0208003137e 0x13e404340118026 0x1a1c34786911142)))))) (q (q (q (q (q (w 0x1a9c065871d0c6e 0x562ad8523065e 0x75c0a8844500f9 0xc043ab81771142) (w 0x1d5c0a586a7163a 0x139400a823911b6 0x156c19987550026 0x23ec60489ad05be)) (q (w 0xc4df80fd140a 0x564f489ff0022 0x1fc41a1824f027d 0x108c21788b111b6) (w 0x179c00a8a250dd2 0x30244d6800913ba 0x27a407e8a0505be 0x5bc00189bf13fe))) (q (q (w 0x42200ac8fb0022 0x2c24283402383d2 0x2c3c59d8a8f0fde 0x4243c987910f32) (w 0xde45ce835a8057 0x147452c81d710d2 0x32450887d50072 0x1f1c01580c7019e)) (q (w 0x26fc4f98993078a 0x16bc4ff80350006 0x11b43c6800913ba 0x10a471385f88057) (w 0x30ec30a80210056 0x27cc4c985230a4a 0x31344ee8583006a 0x11b4502878d0d9a)))) (q (q (q (w 0x42ac2d780090b12 0xc4df89ff02de 0x15a45a08e648043 0x2114084829d0536) (w 0x1fc43cd88570f92 0x2f4419882b1442 0x160c27e84d1099e 0x42a015c16f2156)) (q (w 0x21443ea879b0ee2 0x1594341845b08ba 0x5bc01583ab1c22 0x29ec4a18f948057) (w 0x2884443810d0036 0x2114425838b0f36 0x10a47ba8a7710a2 0x264c010802b0bd2))) (q (q (w 0xc4df816f13e6 0x16bc4ff803508da 0x41b200dc00913ba 0x215c440859f0bf2) (w 0x21ac4318b3b0f36 0x123c61d809f0c2a 0x3e407d85830a46 0x10945434021865e)) (q (w 0x167c518402b81ba 0x215c3e48b3b1612 0x21143f8879b05ee 0xe62c18851108e) (w 0x75c0a480690991 0x22840f080810296 0x236c0bb816311ce 0x27fc2b48ec10846))))) (q (q (q (q (w 0x351414e901c8083 0x211c01c88570f92 0x132c26884cf0082 0x27cc4c984e509fa) (w 0x244ee858308da 0x3e407d8a050d9a 0x5bc2d780350056 0xe600189bf13fe)) (q (w 0x166c0cc864919e5 0x1ebc809836d07a6 0x167c47b87630ffa 0x1e6c42b8b3b1612) (w 0x214442388450fe2 0x27cc4c980390aca 0x27fc01a846d02de 0x244ee85830b5e))) (q (q (w 0xc4df80f901f6 0x39c47b787768073 0xe41ed85e90852 0x313400d832f0042) (w 0x264c502878d0d9a 0x5bc00189bf13e6 0x27744ff803508da 0x6e2d780090b12)) (q (w 0x1dc454780050161 0x22c445288af0466 0x18546f78acf1776 0xcbc38e871f0d7e) (w 0x5bc4f989930a46 0x15c42f38003137e 0x1616f8c7b034e 0x1471684f10115)))) (q (q (q (w 0x86416f89f31326 0x5bc00189bf0bce 0x3742788024800b 0x211451286dd042e) (w 0x23dc46b899d108e 0x1d5410c81a7000a 0x1b6c16f85e718f6 0xd400489dd0036)) (q (w 0x27fc4f9899308da 0xc4df855b0666 0x3aa002c5af02de 0x5400289ad1812) (w 0x4c47d8003137e 0x7540e240058022 0x144e780130d4e 0x5619781608013))) (q (q (w 0x9a00dc32f0445 0x8140eb88a106f6 0x161c41f84f91d02 0x76405188da8043) (w 0x844ee85e700ca 0x48c09381d50036 0x15240bd80150652 0x273c00986fd13fe)) (q (w 0x2f7c27280d3000a 0x26b4075801111f6 0x1600189bf0012 0x273c53587490541) (w 0x460bc87608013 0x40b2009c44f1a79 0x1bc0d9401582da 0x2c7400880170392)))))))) (q (q (q (q (q (q (q (w 0x140d7826b0636 0x362c503401b92de 0x22bc0bc83450696 0x3ac27781e5165a) (w 0x26fc135801b135a 0xc6c00288fb0006 0x4c46d401b92de 0xc6c00d80088027)) (q (w 0x7ea004c96f000a 0x33e4522812b13ee 0x39c407b401b8f22 0x5bc01140219482) (w 0xcbc6c685c48047 0x1431685230242 0x1cc41978028804f 0x249c2fb81ee8053))) (q (q (w 0x2c3c3b582170fde 0xb7c08787930f32 0xe629e81ca806b 0x33ba020c121162d) (w 0x1cc47fb825f0436 0x24407b8a06809f 0x3ac168878d0a3a 0x16e29189bf140a)) (q (w 0x7743c9821d13e1 0x7fa032c0d3021e 0x7c589406785be 0x19c08488f7003a) (w 0x115406982df00ca 0x2f7c27983c50f8e 0x236c03f81ca803f 0x13844d6801f02d6)))) (q (q (q (w 0x273c225852302f6 0x16c29785310a56 0x27cc00189bf000a 0x19600488fb1326) (w 0x19e01d84f100cd 0x2d5427887cd1589 0x9a2034c057179a 0x236c0bb8d3d0652)) (q (w 0x42407d80f900d2 0x264c58e8067021e 0x5bc16f852313e6 0x1a9c6cf85290a4a) (w 0x16c0048c09135a 0x26fc0328a0711f6 0x16da03dc0050006 0xe3c6f785dd0b2a))) (q (q (w 0x21f447b849503ee 0x1f1c1e287d504a2 0x13c44b583431bce 0x288c5108b3b0fde) (w 0x1e443cc803b161e 0x160c0b782df0f26 0xf1427881a88077 0xec08688f700fb)) (q (w 0x264c059802713d2 0x5bc16f864513e6 0x281c35385290a4a 0x2c4ee89bf00ca) (w 0x16c0048c09135a 0x32406780050006 0x1f2013c8fb00f6 0x2cc03ec0551422))))) (q (q (q (q (w 0x1a9c4ee807b004e 0x14a460489ad0016 0x27cc4c9816f0a4a 0x16c16f88fb137e) (w 0x281c0048003000a 0x2fc4602402780ca 0xc9c0378ad11142 0x13c181825f121a)) (q (w 0x148c3988ff70896 0xc002805b0db6 0x9c4e78065140e 0x13f426580b2804f) (w 0x3dd42b287f300da 0x21343f4810f0ad2 0x1f2c3e98b0f0f32 0x4b407d830d0bee))) (q (q (w 0x3ac4f989930c1a 0x14168800b13ba 0x281447d800902de 0x13e0138003137e) (w 0x16cc1e682f30b39 0x325424882990c4a 0x159427e845b0586 0x215c5108a4510a2)) (q (w 0x10ac3c987910f36 0x3ac6dd810f084e 0x16e16e816f0b06 0x236c032c26d1a79) (w 0x19146dd805b0846 0x1400589dd004e 0x27cc58e804f02de 0x3f44f482d11326)))) (q (q (q (w 0x2400189bf140a 0x3b0c059405b91f6 0x159427e84cb1332 0x291442881a31eea) (w 0x1e443cd8cf91442 0x5bc07589f31326 0x27c431284d480f7 0x15c5e687630f6e)) (q (w 0x196227806480ff 0x42407d807f11b6 0x165c002805b00f6 0xb5c16e802702de) (w 0x264c4f98b1d009e 0x281407e89e905a2 0x23ec0048003137e 0x13c5178a06809f))) (q (q (w 0x26fc075878d000a 0xc50282d10a3a 0x1cf42e5836a809f 0x147402789cf0896) (w 0x140018a0505a2 0x1fcc6b3823c809f 0x291442688b11556 0x17dc3e587d30ee2)) (q (w 0x1b04186830b1456 0x27cc4c98a070972 0x183407d82030c8a 0x26fc16f802702de) (w 0x26b400589dd0006 0x23ec02780091812 0x109c033405b800a 0x5bc1018dbb021e)))))) (q (q (q (q (q (w 0x7441a1406785be 0x288c3f788511ee2 0x1e4c3cc879b161e 0x2a6a03dc16f05be) (w 0x324451587e70faa 0xa8c17f867d0d06 0x3ec03d80f90406 0x1ee16f816f0c1a)) (q (w 0x21343f4806d0ad1 0x27a2040c7d3161e 0x3dc402b864500f6 0x264c4f980670102) (w 0x5bc02d86a70166 0x9c16f8003137e 0x30244d6800b13ba 0x2400288fb009e))) (q (q (w 0xa0c090882c80f7 0x19c04082a300f6 0x144f989930166 0x30244d6805b0d4e) (w 0x13c16f802702de 0x84202dc8fb0012 0x95c3f482b1161e 0x2f343b187b70566)) (q (w 0xe202bc2df00ae 0x236c22580b30512 0xd402980570073 0x264c306859701f6) (w 0x26fc002864513e6 0xc3402d89cf0006 0xb7c47d812d0616 0x281c0048027009e)))) (q (q (q (w 0x273c5728038806b 0xd40b5800500b6 0xa201ac00911f6 0x16c4e780050a92) (w 0x2f47bf4029806a 0xe2c51088511422 0x28743c8879b19f2 0x1fc40364035821a)) (q (w 0xe142498a771066 0x14c24483b708a6 0x1261ca80488073 0x54c0498b8d0279) (w 0x65c24283a300a2 0xd7c0e680491142 0x12658e837106f2 0x11846cf80390165))) (q (q (w 0xd402980490912 0x31c01389f31326 0x26b428e878d02de 0x3f44f4802901a6) (w 0x245038003137e 0x27c201cc00511f6 0x4072027c33f1bce 0x32545c4829d0b66)) (q (w 0x40c6ae845b0586 0x215c42685690aca 0x1fbc3358a21148a 0x32406987e70fd2) (w 0x23dc3fe80fb0b06 0x93c0094051819e 0x1d8c0288343009e 0x27cc4c9803901f6))))) (q (q (q (q (w 0x277406480cf004e 0x2c740b780050016 0xc4df80fd13d2 0x34c4d68009140e) (w 0x1fa009c8fb0052 0x1184059803980aa 0x264c02980490912 0x236a024c51d13e6)) (q (w 0x8ac63b810704a2 0x2f343b187b713e2 0x12401a80fb00a2 0x264c00982dd05ae) (w 0x33c063802713e6 0x1400589dd0192 0x26b428e878d02de 0x3f44f4802901a6))) (q (q (w 0x245038003137e 0x1f9c159401391f6 0x48400a81c70ec6 0x27cc4c989e90036) (w 0x109c03e401582de 0x543ea803514ee 0x33c32289f31326 0x28ac16f82030192)) (q (w 0xc4df8a070d82 0x2774013800902de 0xa406989ad0016 0x140098a0511f6) (w 0xf1433582b2802b 0x5407d88f70ec6 0x27cc4c9806511b6 0x28ac10180c9019e)))) (q (q (q (w 0x2774013816f0d82 0xb7c58e80050016 0x245038013140a 0x34c4d68003137e) (w 0x1382009c8fb0052 0x112c133817b05a6 0x31c0028013139e 0x23ec01480d3135a)) (q (w 0x1e3428e80208027 0xa406989ad000a 0x27a200ac01311f6 0xe141c38f731bd6) (w 0x109c4508a7706e2 0x484789401b87f6 0x287401d838513d2 0x139400d807d021a))) (q (q (w 0x19144f989931c5a 0x1bf406480cf018e 0x26fc0b780270406 0xb7c00589dd0006) (w 0x2cc0048015140a 0xa406989ad0d4e 0x6e002801311f6 0x10409080471329)) (q (w 0x1afc51540218236 0xfec31983c51876 0x27cc4c98e711142 0x37e42ca85dc806b) (w 0xd0c6f3822f0f6e 0x1dc4511867f12d6 0x214442388450fe2 0xf143ea84270ad2))))))) (q (q (q (q (q (q (w 0x844f4803507b6 0x1d6c5e68b1d0f56 0x2cc00d80fb11ee 0x32406789f31326) (w 0x26fc0b780270406 0x1400589dd0006 0x2400a8a0505be 0xa406989ad0d4e)) (q (w 0x78a004c01311f6 0x244e78267218a 0x31c06989ad0026 0x1647d80050052) (w 0x12f44b7807714ad 0xc50282d1000a 0x1425e8a568013 0x5841a980588017))) (q (q (w 0x4e0bf80770222 0x156c0c381330e95 0x25bc00480050db6 0x52417c83f28013) (w 0x48c23188b50912 0x6e52f8a56802b 0x52010c06b0221 0x118c09180c50d1a)) (q (w 0x3a4088806b00e2 0x5fc27284ef135a 0x3ac00d4015800a 0x1403b8003137e) (w 0x169c1b98e70804f 0x179c4ee83230026 0x67c45786e90bca 0x1743e78a07165a)))) (q (q (q (w 0x62c08880c70bea 0x26fc00589ad09de 0x9c00280770006 0x44406387ce8017) (w 0x140bf801b002a 0x27fc13580ab033e 0x1403b80270016 0x12c139400b92de)) (q (w 0xc6c15f834b04fa 0x2c00482d50316 0x82004c00512de 0x26b40748175163a) (w 0x27cc4c981710086 0xc4df8a070012 0x3640324009800a 0x297c07585f513fe))) (q (q (w 0x5f40888119018e 0xc4df800911b6 0x260028077140e 0x2600481330009) (w 0x20ac27984eb15e5 0x3ac22a82170592 0x273c0b380048017 0x1e461140058012)) (q (w 0x25a2004c02b0f62 0x23fa009c8f5035a 0x26ba00ac973035a 0x6e5fb895f1c9e) (w 0x865fb8b2f135d 0x155a000c00111d5 0x1a346178fe90836 0x2d64013c6b70d0e))))) (q (q (q (q (w 0xa65fb803112be 0x12015c04511d9 0xbc4e040359e82 0xbc075801a805f) (w 0x2200dc003000a 0x26295816f0b9a 0xcdc3cd80391479 0x8e442882dd05ae)) (q (w 0x1201cc16f1d82 0x5d4026403b97ee 0x211422d8a4e8083 0x4ec29580e30262) (w 0x25d44d390ab0042 0x3ac4d780310a72 0x5bc0018005005e 0x2bc0419036808f))) (q (q (w 0x2401c8c971196 0x3ec010813b0a56 0x14e400d804701f2 0x25d44d389af0062) (w 0xbc075803b1342 0x2e6a004c003000a 0x14001802f01d6 0xbc07589af0596)) (q (w 0xec00480050006 0x3ac5fb89aa8013 0x140048003005e 0x61a004c00509c6) (w 0x90437f401b8e5e 0xc6c0bc82430022 0x860ed81868023 0x265a01cc01905dd)))) (q (q (q (w 0x11e0f0800f0872 0x9640fb86c50675 0xd0c53a8a7b045e 0x1dc45118a2112d6) (w 0x214442388450fe2 0x158a024c2df02de 0x804660830d0616 0x2782025c571195e)) (q (w 0x1ab44d9404f99ae 0x15603189c680a3 0x294008c5230021 0xc6c14a88cd02da) (w 0x9a02bc4ef0c2e 0x2402b89c30e5e 0x267c0698031136e 0x258400280030076))) (q (q (w 0x8202bc0031366 0xc44d289670186 0x295407389a28043 0x98403a82950226) (w 0x22f44268ec11196 0x166360852b1926 0x257c02c80291361 0xa5446e40298042)) (q (w 0xbba02cc31b0036 0x16e19780bf01c2 0x21c457482310cad 0x17345f280070496) (w 0x16c4b285e70b06 0xce402c895b12e6 0x22bc50589911a6e 0x2cec42d8887108e)))))) (q (q (q (q (q (w 0x208c54a8b2d1442 0x30c0f284ef103a 0x14010802908aa 0x1e02b80090076) (w 0x6459881c10599 0x2da41e2849311ee 0x24d423588b9070e 0x25f427984eb0022)) (q (w 0x271c36084551392 0x4449a40218062 0x8423a881d148a 0x4042388031138e) (w 0x694013401188aa 0x258c018801113a6 0x1402b80071342 0x2e12003c03b0012))) (q (q (w 0xe2c54a8a231996 0x110423588b70852 0x2dc7a180cd01aa 0x1b0430b85f50a56) (w 0x102008c4ef08aa 0x6c4728021898e 0x4c13d8011002a 0xc015803b0002)) (q (w 0x9e4002800901da 0x3e52000c003000e 0x14ac03489b10072 0xec0048975134e) (w 0x39c15389a2800f 0x232c7ca8245003a 0x72437f80070472 0x3e407d80530362)))) (q (q (q (w 0x25d44d3802303ea 0x5bc2be803b1812 0x1ca003c00905be 0xbbc01b89a30b9a) (w 0x2d542ae89b10fee 0x5bc2be85290a56 0x25d400380c705be 0xc436d8055134e)) (q (w 0x302401d800300a2 0x2427480050002 0x1d4438589a28027 0x5636d86fd0d72) (w 0x19443298aa30559 0xf41a182530c9e 0x28743f788af10d2 0x23dc508842501e6))) (q (q (w 0x5402488d70ad2 0xccc27487d50026 0x33c16f816f0afa 0x269c4ba80070192) (w 0x14401886db00aa 0x4604803b0006 0xbba009c0050012 0x9414689a3006e)) (q (w 0xb7c2be85250a52 0x26c44d38007018e 0x1b6c02a801300be 0xc02880050062) (w 0x4604803b02de 0x1242b240078012 0x154009805f000e 0x5bc00280310db6))))) (q (q (q (q (w 0x25d44d3800300a2 0xec00480011812 0x274c02d8004800f 0x1b0405b80a08027) (w 0x2f7c27584f308aa 0x2fac0ef83c4802b 0x20ac43181a701f2 0x17340728c7b0016)) (q (w 0x13cc22a82df0bce 0x2712005cbdf09d6 0x11c400a800b0026 0x1c4be89c91342) (w 0xc080805100aa 0xec36d80050062 0x102003c0090002 0x4e01d88eb14c2))) (q (q (w 0x6e018802111e5 0x9e40008f4b0025 0x7600480070006 0x230480388591f49) (w 0x402471283671156 0x23c42f385cd051a 0x23fc177806f006e 0x31c00884ef0db6)) (q (w 0x14004801b003a 0xc13c802b0026 0x84000800701da 0x8447a4001800a) (w 0x600380050002 0x84002400782ae 0x273400382f10023 0x401d80090db6)))) (q (q (q (w 0xec4af80350003 0x2394262804c800f 0x380200dc17b1e82 0x1d454483bb008e) (w 0x2fec04c84e5118e 0x11544b4895b016e 0x17342c185e701a6 0x7543608cd712ca)) (q (w 0x1af439689730492 0xc44b38009000e 0x1a1c7a0800312c2 0x1426086bb0d16) (w 0x4002801b0002 0x5a401f89b4800f 0x270c39680b91d6a 0x26dc4dc89790012))) (q (q (w 0x23b401d899f0062 0x13040038003008a 0xdba00dc001000a 0x13cc2758caf0802) (w 0x6c66b8095136a 0x26dc476899f0982 0xc02289791372 0x156c01d80050062)) (q (w 0x6e00480070002 0xb7c66b804b1345 0x764d38031134a 0x130400e864b1361) (w 0x20ac45b8642803b 0x179c007821714e6 0x1a2c4ea80890492 0x1aec66b817b0d0e))))))))) (q (q (q (q (q (q (w 0x8637e84c10062 0x1ae41ac89d70029 0x7542bb852308d6 0x335c343868b0492) (w 0x1b04010817b0d76 0x34c22a84c105be 0x2f7c27584f309ca 0xc43a789ec802b)) (q (w 0x13a010cbdf09ca 0x1af4396899b0016 0x2e2ad802101a6 0x540058a8313f5) (w 0x6c0ce84c1003a 0x1c000803b000a 0x3d044b640078012 0x260c2cc82a88017))) (q (q (w 0x32dc45b83fd042e 0x261c27584f3058a 0xb7c2c18e9f050a 0x359a00ac4550d82) (w 0x148c00a8f71150a 0x276c12481d50aee 0x1aec77986870d16 0x279c4f7898f0982)) (q (w 0x261c27286c10062 0x2c16f817b01a6 0xc4de803b1356 0x400380050012) (w 0x243258a028013 0x260008005000e 0x634262804d11f1 0x4003800911f2)))) (q (q (q (w 0xb944b04001800a 0x1e00280010006 0x26001803b133d 0x40038d0300a1) (w 0x11b40018005005e 0x2fdc4af40078012 0x14000864502be 0x1417280008013)) (q (w 0x25cc57c8e3a8017 0x3ac0008963056e 0x14004800b000e 0x37dc6c4857e8037) (w 0x40bd84c10896 0x2e00d800b000a 0x16d4522802d111d 0x2f5c2958641103a))) (q (q (w 0x258c4b386c108ea 0x1d0c3a28973016a 0x1154069800b0e56 0xc004803301d6) (w 0x1c00080050062 0x14ac57a84b88013 0xe841ba83b68017 0x834006806f001e)) (q (w 0x60419782ef14da 0x2c4d8800d8062 0x1a844d784c11342 0x1af472286b70d1a) (w 0x1400080070006 0xbdc419400b8012 0x14c41c380150922 0x25f44e489c5003e))))) (q (q (q (q (w 0xcc236803100aa 0x1c2c60480d308aa 0x245ef84eb000a 0x340c003800b01d6) (w 0x274a007c0050002 0x40018015801a 0x1c00580eb1812 0x340c00780050012)) (q (w 0x10f2007c0050002 0x1d413688091426 0x5a401881bb089e 0x408086fd1a06) (w 0x3e004800f000a 0x30240078d030029 0x1c001800b01d6 0x2e00480050002))) (q (q (w 0x1cdc0018bf70281 0x3e00280010016 0x560188bf700a9 0x22f41a185df03e5) (w 0x125c4198b9d0fe2 0x33c06487d514ee 0x13c410186c10046 0x12e418582df16c2)) (q (w 0x6400b401b8a56 0x21415d87630526 0x6c07c80fb0382 0xc2401d89a712ea) (w 0x1914604852b0972 0x1d0c00a800f000e 0x24000800b0e6e 0xe1c2864019800a)))) (q (q (q (w 0x13ac00f85310c46 0x2fdc4d0806108aa 0x5400c897d1392 0x2c3a187370012) (w 0x3c0038001000a 0xa2440486fe800f 0x5a40dd844f00ea 0x1d0c0048101000e)) (q (w 0x1e00280010016 0x30344e98c091861 0x2c3958743000e 0x432280050012) (w 0x552004c013000f 0x22ac13a8aad06ce 0x10c5d383850376 0x3b413c84ef037a))) (q (q (w 0x57c47282df11ea 0x3ac00280010c8a 0xc003802b0012 0x140008d030017) (w 0x3c75488fe801f 0x1400388f10002 0xf1c0bd8620801f 0x1d0c22584c1047e)) (q (w 0x11b401888ff0016 0xc01580090066 0x162c0028001000e 0x1cac0064007801e) (w 0xc0028001000e 0xe15a80018022 0xaaa002c001026d 0x414540078002)))))) (q (w 0x2e00080de8013 0x302006c00101dd 0x3400b40018002 0xc00381b90016) (w 0x2400290370002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h75 h78 h79 h81 h91 h92 h100 h116 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2671181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1068 85),Z4163,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u37 Z1961 37),Z2793⟩,⟨⟨(R u78 Z288 78),Z3826,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1232,Z2164,(R u57 Z2927 57)⟩,⟨⟨Z565,(R Z3981 u20 20),Z565,Z565⟩,Z1544,Z2356,Z3231⟩,⟨⟨(R u79 Z810 79),Z4087,(R u79 Z810 79),(R u79 Z810 79)⟩,Z1758,Z2488,Z3399⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1109 85),Z2009,Z2816⟩,⟨⟨Z377,Z3871,Z377,Z377⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2222 u75 75) u123 123),(R u121 Z2975 121)⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z4017 u20 20),(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,Z1588,Z2376,(R Z3263 u123 123)⟩,⟨⟨Z900,Z4115,Z900,Z900⟩,Z1817,(R Z2566 u58 58),Z3472⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3752,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),(R u100 Z2048 100),Z2856⟩,⟨⟨(R u65 Z440 65),Z3895,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u100 Z2266 100),(R u57 Z3106 57)⟩,⟨⟨(R u78 Z714 78),Z4036,(R u78 Z714 78),(R u78 Z714 78)⟩,(R (R Z1631 u28 28) u64 64),Z2414,Z3306⟩,⟨⟨(R Z934 u81 81),Z4131,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u37 Z1875 37),Z2639,Z3545⟩⟩,⟨⟨⟨Z175,Z3784,Z175,Z175⟩,Z1214,(R u121 Z2096 121),Z2893⟩,⟨⟨(R u78 Z492 78),(R Z3922 u20 20),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1515,(R u101 Z2317 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 (R Z773 u75 75) 79),Z4069,(R u79 (R Z773 u75 75) 79),(R u79 (R Z773 u75 75) 79)⟩,(R u101 (R u65 Z1698 65) 101),Z2450,Z3323⟩,⟨⟨(R Z1036 u92 92),Z4147,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3661,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1077 21),Z4167,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u37 Z1972 37),Z2797⟩,⟨⟨(R Z296 u69 69),Z3830,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1256 u27 27),Z2168,(R u121 Z2932 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3990,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1553,(R u78 Z2362 78),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u78 Z814 78),Z4092,(R u78 Z814 78),(R u78 Z814 78)⟩,Z1783,(R Z2537 u81 81),Z3424⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,Z2025,Z2829⟩,⟨⟨Z392,Z3875,Z392,Z392⟩,(R (R Z1314 u28 28) u58 58),Z2253,(R u121 Z2979 121)⟩,⟨⟨(R u78 Z650 78),(R Z4023 u20 20),(R u78 Z650 78),(R u78 Z650 78)⟩,(R u79 Z1595 79),Z2387,Z3294⟩,⟨⟨(R Z904 u20 20),Z4119,(R Z904 u20 20),(R Z904 u20 20)⟩,(R u100 Z1851 100),(R Z2591 u116 116),Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),Z2053,Z2863⟩,⟨⟨Z462,Z3905,Z462,Z462⟩,Z1470,Z2272,(R u57 Z3118 57)⟩,⟨⟨(R u78 Z719 78),Z4041,(R u78 Z719 78),(R u78 Z719 78)⟩,Z1652,(R u79 Z2418 79),Z3310⟩,⟨⟨(R u91 Z967 91),Z4135,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1890 101),(R (R Z2645 u116 116) u123 123),Z3560⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3791,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1218,(R u121 Z2109 121),Z2901⟩,⟨⟨(R u78 Z498 78),Z3927,(R u78 Z498 78),(R u78 Z498 78)⟩,(R Z1525 u14 14),Z2332,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z777,Z4073,Z777,Z777⟩,Z1729,(R (R Z2460 u44 44) u64 64),Z3328⟩,⟨⟨(R (R Z1040 u92 92) u116 116),(R Z4151 u60 60),(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,(R u101 Z1932 101),Z2765,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),(R u101 Z1987 101),Z2803⟩,⟨⟨(R u79 Z335 79),Z3835,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2191 u44 44) u59 59),(R u121 Z2940 121)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4001,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R (R Z1579 u15 15) u27 27),(R u78 Z2368 78),Z3245⟩,⟨⟨(R u78 Z818 78),Z4096,(R u78 Z818 78),(R u78 Z818 78)⟩,(R u100 Z1796 100),Z2551,Z3432⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),(R Z2033 u36 36),Z2839⟩,⟨⟨Z403,Z3879,Z403,Z403⟩,(R Z1338 u92 92),(R u100 Z2257 100),Z2998⟩,⟨⟨(R u78 Z698 78),(R Z4027 u20 20),(R u78 Z698 78),(R u78 Z698 78)⟩,(R u79 Z1599 79),Z2399,Z3298⟩,⟨⟨Z922,Z4123,Z922,Z922⟩,(R u100 Z1862 100),Z2597,Z3506⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3764,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1190,Z2061,Z2875⟩,⟨⟨Z474,Z3910,Z474,Z474⟩,(R u85 Z1488 85),(R u37 Z2284 37),(R u121 Z3138 121)⟩,⟨⟨(R u78 Z723 78),Z4045,(R u78 Z723 78),(R u78 Z723 78)⟩,(R Z1657 u92 92),Z2425,Z3314⟩,⟨⟨(R u91 Z971 91),Z4139,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1895 101),(R (R (R Z2673 u20 20) u36 36) u60 60),Z3568⟩⟩,⟨⟨⟨Z184,Z3810,Z184,Z184⟩,Z1222,Z2135,(R Z2908 u116 116)⟩,⟨⟨(R u78 Z503 78),Z3932,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1533,Z2343,Z3205⟩,⟨⟨Z797,Z4077,Z797,Z797⟩,(R u100 Z1749 100),Z2471,Z3339⟩,⟨⟨(R u21 Z1050 21),Z4155,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u101 Z1937 101),Z2770,Z3619⟩⟩⟩,⟨⟨⟨⟨Z35,Z3694,Z35,Z35⟩,(R u85 Z1104 85),(R u101 Z1997 101),Z2812⟩,⟨⟨(R Z349 u69 69),Z3861,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1293,(R Z2217 u123 123),(R u121 Z2944 121)⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z4009,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,(R u91 Z1584 91),Z2372,(R Z3258 u123 123)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4100,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u100 Z1800 100),Z2560,Z3437⟩⟩,⟨⟨⟨Z88,Z3743,Z88,Z88⟩,Z1154,(R u100 Z2044 100),Z2850⟩,⟨⟨(R u1 Z408 1),Z3883,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2261,(R (R Z3101 u92 92) u123 123)⟩,⟨⟨(R u78 Z703 78),(R (R Z4031 u20 20) u60 60),(R u78 Z703 78),(R u78 Z703 78)⟩,Z1614,Z2409,Z3302⟩,⟨⟨Z927,Z4127,Z927,Z927⟩,(R (R u100 Z1868 100) u116 116),(R Z2616 u59 59),Z3522⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3778,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1197,(R u57 Z2074 57),(R Z2883 u64 64)⟩,⟨⟨(R u78 Z486 78),Z3914,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1504,(R u101 Z2304 101),Z3155⟩,⟨⟨(R u79 Z766 79),Z4049,(R u79 Z766 79),(R u79 Z766 79)⟩,(R u37 (R u1 Z1672 1) 37),Z2429,Z3318⟩,⟨⟨(R u91 Z982 91),Z4143,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37),Z3598⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z3820,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1226,(R Z2142 u58 58),(R u57 Z2923 57)⟩,⟨⟨Z516,Z3936,Z516,Z516⟩,(R u78 Z1540 78),(R Z2352 u14 14),Z3209⟩,⟨⟨(R u79 (R u78 Z806 78) 79),Z4083,(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,(R u100 Z1753 100),Z2484,Z3357⟩,⟨⟨(R u85 Z1060 85),Z4159,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1957,Z2778,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1073 85),Z4164,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1969 37),Z2794⟩,⟨⟨(R u78 Z290 78),Z3827,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1235,Z2165,(R u57 Z2928 57)⟩,⟨⟨Z566,Z3983,Z566,Z566⟩,(R u78 Z1545 78),Z2358,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z811 79),Z4088,(R u79 Z811 79),(R u79 Z811 79)⟩,Z1763,(R u57 Z2490 57),Z3403⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1110 85),Z2011,Z2823⟩,⟨⟨Z382,Z3872,Z382,Z382⟩,(R (R Z1311 u28 28) u58 58),Z2250,(R u121 Z2976 121)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4019 u20 20),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,(R u79 Z1589 79),Z2382,Z3291⟩,⟨⟨Z901,Z4116,Z901,Z901⟩,(R u100 Z1846 100),(R Z2588 u116 116),Z3488⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),(R u100 Z2049 100),Z2858⟩,⟨⟨(R u65 Z441 65),(R Z3900 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1449 21),(R u100 Z2267 100),(R u57 Z3111 57)⟩,⟨⟨(R u78 Z715 78),Z4037,(R u78 Z715 78),(R u78 Z715 78)⟩,(R (R Z1632 u28 28) u64 64),(R u79 Z2415 79),Z3307⟩,⟨⟨Z936,Z4132,Z936,Z936⟩,(R u37 Z1879 37),(R (R Z2641 u116 116) u123 123),Z3546⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3786,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1215,(R u121 Z2100 121),Z2894⟩,⟨⟨Z495,Z3923,Z495,Z495⟩,Z1518,Z2325,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z774 79),Z4070,(R u79 Z774 79),(R u79 Z774 79)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2456 u44 44) u64 64),Z3325⟩,⟨⟨(R (R Z1037 u92 92) u116 116),Z4148,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101),Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),(R u37 Z1973 37),Z2798⟩,⟨⟨(R u79 Z331 79),Z3831,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 (R u91 Z1265 91) 121),Z2169,(R u121 Z2933 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3995,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1557,(R u78 Z2365 78),(R Z3237 u59 59)⟩,⟨⟨(R u78 Z815 78),Z4093,(R u78 Z815 78),(R u78 Z815 78)⟩,Z1785,Z2541,Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,Z2026,Z2830⟩,⟨⟨Z400,Z3876,Z400,Z400⟩,(R Z1335 u92 92),(R u100 Z2254 100),(R u121 Z2980 121)⟩,⟨⟨(R u78 Z651 78),(R Z4024 u20 20),(R u78 Z651 78),(R u78 Z651 78)⟩,(R u91 (R u79 Z1596 79) 91),Z2388,Z3295⟩,⟨⟨(R Z906 u20 20),Z4120,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u100 Z1853 100),Z2592,Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1171 85),(R u100 Z2054 100),Z2865⟩,⟨⟨Z463,Z3907,Z463,Z463⟩,(R u85 Z1475 85),Z2276,Z3129⟩,⟨⟨(R u78 Z720 78),Z4042,(R u78 Z720 78),(R u78 Z720 78)⟩,(R Z1653 u92 92),Z2420,Z3311⟩,⟨⟨Z968,Z4136,Z968,Z968⟩,(R u101 Z1891 101),(R Z2646 u123 123),Z3563⟩⟩,⟨⟨⟨Z181,Z3792,Z181,Z181⟩,Z1219,Z2112,Z2905⟩,⟨⟨Z499,Z3929,Z499,Z499⟩,(R u78 Z1529 78),Z2335,Z3198⟩,⟨⟨Z794,Z4074,Z794,Z794⟩,Z1732,(R (R Z2461 u44 44) u64 64),Z3331⟩,⟨⟨(R (R Z1041 u92 92) u116 116),Z4152,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,(R u101 Z1933 101),Z2766,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1085 21),(R u101 Z1988 101),Z2804⟩,⟨⟨(R u79 Z343 79),Z3837,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2193 u44 44) u59 59),(R u121 Z2941 121)⟩,⟨⟨(R Z613 u75 75),Z4003,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u91 Z1580 91),Z2369,Z3246⟩,⟨⟨(R u78 Z819 78),(R Z4097 u60 60),(R u78 Z819 78),(R u78 Z819 78)⟩,(R u100 Z1797 100),Z2553,Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1140 21),(R Z2034 u36 36),Z2840⟩,⟨⟨Z404,Z3880,Z404,Z404⟩,Z1339,(R u100 Z2258 100),Z3090⟩,⟨⟨(R u78 Z700 78),(R Z4028 u20 20),(R u78 Z700 78),(R u78 Z700 78)⟩,Z1606,(R Z2404 u15 15),Z3299⟩,⟨⟨Z923,Z4124,Z923,Z923⟩,(R (R u100 Z1865 100) u116 116),Z2600,Z3517⟩⟩,⟨⟨⟨Z141,Z3769,Z141,Z141⟩,Z1191,Z2064,Z2878⟩,⟨⟨Z475,Z3911,Z475,Z475⟩,Z1496,(R u37 Z2285 37),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z759 79),Z4046,(R u79 Z759 79),(R u79 Z759 79)⟩,(R Z1658 u92 92),(R u79 Z2426 79),Z3315⟩,⟨⟨Z972,Z4140,Z972,Z972⟩,(R u101 Z1896 101),Z2700,Z3569⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3816,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1223,(R (R Z2138 u44 44) u58 58),Z2909⟩,⟨⟨(R u78 Z504 78),Z3933,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u78 Z1536 78),Z2346,Z3206⟩,⟨⟨(R (R Z801 u14 14) u15 15),Z4078,(R (R Z801 u14 14) u15 15),(R (R Z801 u14 14) u15 15)⟩,(R u100 Z1750 100),Z2473,Z3341⟩,⟨⟨(R u21 Z1052 21),(R Z4156 u60 60),(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u101 Z1938 101),Z2771,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3696,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),(R u101 Z1998 101),Z2813⟩,⟨⟨Z371,Z3865,Z371,Z371⟩,Z1294,(R (R Z2219 u75 75) u123 123),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R Z617 u92 92),(R Z4011 u60 60),(R Z617 u92 92),(R Z617 u92 92)⟩,(R u91 (R u79 Z1585 79) 91),(R u78 Z2373 78),(R Z3259 u123 123)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4101,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u100 Z1801 100),(R Z2562 u58 58),Z3439⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3746,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1156 85),Z2045,Z2852⟩,⟨⟨(R u1 Z421 1),Z3884,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R u100 Z2263 100),(R (R (R Z3102 u92 92) u116 116) u123 123)⟩,⟨⟨(R u78 Z705 78),(R Z4032 u20 20),(R u78 Z705 78),(R u78 Z705 78)⟩,Z1620,Z2411,Z3303⟩,⟨⟨Z929,Z4128,Z929,Z929⟩,(R (R u100 Z1869 100) u116 116),(R Z2618 u59 59),Z3524⟩⟩,⟨⟨⟨Z172,Z3780,Z172,Z172⟩,Z1202,(R u57 Z2076 57),(R Z2884 u64 64)⟩,⟨⟨Z488,(R Z3915 u60 60),Z488,Z488⟩,Z1507,(R u101 Z2310 101),Z3158⟩,⟨⟨(R u79 Z770 79),Z4065,(R u79 Z770 79),(R u79 Z770 79)⟩,(R u37 (R u1 Z1677 1) 37),Z2435,Z3319⟩,⟨⟨(R Z985 u81 81),Z4144,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1905,(R u37 (R u21 Z2720 21) 37),Z3602⟩⟩,⟨⟨⟨(R u78 Z284 78),Z3823,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1227,(R (R Z2143 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨Z521,(R Z3937 u60 60),Z521,Z521⟩,Z1541,(R Z2353 u14 14),Z3210⟩,⟨⟨(R u79 (R u78 Z807 78) 79),Z4084,(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,(R u100 Z1754 100),Z2485,Z3359⟩,⟨⟨(R u85 Z1062 85),Z4160,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1958,Z2790,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z4165 u60 60),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,(R u37 Z1970 37),Z2795⟩,⟨⟨(R u78 Z291 78),Z3828,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u57 Z1242 57),Z2166,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z586 u28 28),Z3987,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u78 Z1546 78),(R u78 Z2359 78),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z812 79),Z4089,(R u79 Z812 79),(R u79 Z812 79)⟩,Z1765,Z2511,Z3410⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),Z2019,Z2824⟩,⟨⟨Z388,Z3873,Z388,Z388⟩,(R (R Z1312 u28 28) u58 58),(R u100 Z2251 100),(R u121 Z2977 121)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4020 u20 20),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,(R u91 (R u79 Z1591 79) 91),Z2383,Z3292⟩,⟨⟨Z902,Z4117,Z902,Z902⟩,(R u100 Z1848 100),(R Z2589 u116 116),Z3489⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R u100 Z2050 100),Z2859⟩,⟨⟨(R Z455 u75 75),Z3901,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u21 Z1456 21),Z2268,(R u57 Z3112 57)⟩,⟨⟨(R u78 Z717 78),Z4039,(R u78 Z717 78),(R u78 Z717 78)⟩,Z1641,Z2416,Z3308⟩,⟨⟨(R (R Z957 u20 20) u27 27),Z4133,(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,(R u37 (R Z1888 u5 5) 37),(R (R Z2642 u116 116) u123 123),Z3557⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3787,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1216,(R u121 Z2102 121),Z2899⟩,⟨⟨(R u78 Z496 78),Z3925,(R u78 Z496 78),(R u78 Z496 78)⟩,(R Z1521 u14 14),Z2329,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 (R Z775 u75 75) 79),Z4071,(R u79 (R Z775 u75 75) 79),(R u79 (R Z775 u75 75) 79)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2458 u44 44) u64 64),Z3326⟩,⟨⟨(R Z1038 u116 116),Z4149,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u37 Z1911 37),Z2753,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R u101 Z1985 101),Z2799⟩,⟨⟨Z333,Z3832,Z333,Z333⟩,(R u121 Z1268 121),Z2170,(R u121 Z2934 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3997,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1562,Z2366,Z3239⟩,⟨⟨(R u78 Z816 78),Z4094,(R u78 Z816 78),(R u78 Z816 78)⟩,(R Z1787 u36 36),Z2547,Z3428⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),Z2027,Z2837⟩,⟨⟨Z401,Z3877,Z401,Z401⟩,(R Z1336 u92 92),Z2255,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z654 78),(R Z4025 u20 20),(R u78 Z654 78),(R u78 Z654 78)⟩,(R u91 Z1597 91),Z2390,Z3296⟩,⟨⟨Z920,(R Z4121 u60 60),Z920,Z920⟩,(R u100 Z1855 100),(R Z2593 u116 116),Z3501⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1180,(R u100 Z2055 100),Z2866⟩,⟨⟨Z469,Z3908,Z469,Z469⟩,(R u85 Z1478 85),(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨⟨(R u78 Z721 78),Z4043,(R u78 Z721 78),(R u78 Z721 78)⟩,(R Z1655 u92 92),(R u79 Z2421 79),Z3312⟩,⟨⟨Z969,Z4137,Z969,Z969⟩,(R u101 Z1892 101),Z2648,Z3564⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3794,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1220,Z2117,(R Z2906 u116 116)⟩,⟨⟨Z500,Z3930,Z500,Z500⟩,Z1530,Z2340,Z3199⟩,⟨⟨Z795,Z4075,Z795,Z795⟩,(R Z1734 u36 36),Z2467,Z3333⟩,⟨⟨(R u21 Z1044 21),Z4153,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z1934 101),Z2767,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1086 21),(R u101 Z1995 101),Z2806⟩,⟨⟨(R u79 Z344 79),Z3840,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1280 121),(R (R Z2194 u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z4005,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,(R u79 Z1582 79),(R u78 Z2370 78),Z3247⟩,⟨⟨Z822,(R Z4098 u60 60),Z822,Z822⟩,(R u100 Z1798 100),Z2554,Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R u100 Z2042 100),Z2841⟩,⟨⟨Z405,Z3881,Z405,Z405⟩,(R Z1340 u92 92),Z2259,(R (R Z3099 u116 116) u123 123)⟩,⟨⟨(R u78 Z701 78),(R Z4029 u20 20),(R u78 Z701 78),(R u78 Z701 78)⟩,Z1608,(R Z2406 u15 15),Z3300⟩,⟨⟨Z924,Z4125,Z924,Z924⟩,(R u100 Z1866 100),Z2606,Z3519⟩⟩,⟨⟨⟨Z146,Z3775,Z146,Z146⟩,Z1192,(R u57 Z2067 57),(R Z2880 u64 64)⟩,⟨⟨Z479,Z3912,Z479,Z479⟩,Z1500,(R u37 Z2287 37),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z760 79),(R Z4047 u60 60),(R u79 Z760 79),(R u79 Z760 79)⟩,Z1659,(R u79 Z2427 79),Z3316⟩,⟨⟨(R u91 Z979 91),Z4141,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37),Z3570⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3817,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1224,(R (R Z2140 u44 44) u58 58),(R Z2910 u116 116)⟩,⟨⟨Z505,Z3934,Z505,Z505⟩,(R u78 Z1538 78),Z2350,Z3207⟩,⟨⟨(R u79 (R u78 Z804 78) 79),Z4081,(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,(R u100 Z1751 100),Z2482,Z3351⟩,⟨⟨(R u21 Z1057 21),(R Z4157 u60 60),(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u101 Z1939 101),Z2776,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),(R u101 Z1999 101),Z2814⟩,⟨⟨Z372,Z3866,Z372,Z372⟩,Z1296,(R (R Z2220 u75 75) u123 123),(R u121 Z2973 121)⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4013,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R u91 Z1586 91),(R u78 Z2374 78),(R Z3260 u123 123)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4102,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1809,(R Z2563 u58 58),Z3443⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3747,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1157 85),Z2046,Z2854⟩,⟨⟨Z429,Z3885,Z429,Z429⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u100 Z2264 100),(R (R (R Z3103 u92 92) u116 116) u123 123)⟩,⟨⟨(R u78 Z706 78),(R Z4033 u20 20),(R u78 Z706 78),(R u78 Z706 78)⟩,(R (R Z1628 u28 28) u64 64),(R u79 Z2412 79),Z3304⟩,⟨⟨(R Z930 u81 81),Z4129,(R Z930 u81 81),(R Z930 u81 81)⟩,(R (R u100 Z1870 100) u116 116),(R Z2619 u59 59),Z3525⟩⟩,⟨⟨⟨Z173,Z3782,Z173,Z173⟩,(R Z1205 u20 20),(R u57 Z2080 57),(R Z2885 u64 64)⟩,⟨⟨Z489,Z3917,Z489,Z489⟩,Z1511,(R u101 Z2311 101),Z3166⟩,⟨⟨(R u79 (R Z771 u75 75) 79),Z4066,(R u79 (R Z771 u75 75) 79),(R u79 (R Z771 u75 75) 79)⟩,(R u37 (R u1 Z1678 1) 37),Z2437,Z3321⟩,⟨⟨Z1016,(R Z4145 u60 60),Z1016,Z1016⟩,(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101),Z3604⟩⟩,⟨⟨⟨Z286,Z3824,Z286,Z286⟩,Z1228,Z2147,(R u57 Z2925 57)⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z3938,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,(R u78 Z1542 78),(R Z2354 u14 14),Z3211⟩,⟨⟨(R u79 Z808 79),Z4085,(R u79 Z808 79),(R u79 Z808 79)⟩,Z1755,Z2486,Z3372⟩,⟨⟨(R u85 Z1064 85),Z4161,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1959 37),Z2791,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1076,(R Z4166 u60 60),Z1076,Z1076⟩,(R u37 Z1971 37),Z2796⟩,⟨⟨(R u78 Z293 78),Z3829,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u57 Z1245 57),Z2167,(R u121 Z2931 121)⟩,⟨⟨(R Z587 u44 44),Z3989,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1548,Z2361,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z813 79),Z4090,(R u79 Z813 79),(R u79 Z813 79)⟩,Z1782,(R u121 Z2516 121),Z3412⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),Z2020,Z2826⟩,⟨⟨Z391,Z3874,Z391,Z391⟩,(R Z1313 u58 58),Z2252,(R u121 Z2978 121)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4021 u20 20),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,(R u91 Z1592 91),Z2385,Z3293⟩,⟨⟨Z903,Z4118,Z903,Z903⟩,(R u100 Z1849 100),(R Z2590 u116 116),Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),Z2051,Z2862⟩,⟨⟨Z459,Z3903,Z459,Z459⟩,(R u21 Z1461 21),(R u100 Z2269 100),(R u57 Z3117 57)⟩,⟨⟨(R u78 Z718 78),Z4040,(R u78 Z718 78),(R u78 Z718 78)⟩,Z1647,(R u79 Z2417 79),Z3309⟩,⟨⟨(R (R Z960 u20 20) u27 27),Z4134,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,(R u101 Z1889 101),(R (R Z2644 u116 116) u123 123),Z3559⟩⟩,⟨⟨⟨Z179,Z3789,Z179,Z179⟩,Z1217,(R u121 Z2106 121),Z2900⟩,⟨⟨(R u78 Z497 78),Z3926,(R u78 Z497 78),(R u78 Z497 78)⟩,(R Z1524 u14 14),Z2330,(R Z3183 u58 58)⟩,⟨⟨(R u79 (R Z776 u75 75) 79),Z4072,(R u79 (R Z776 u75 75) 79),(R u79 (R Z776 u75 75) 79)⟩,Z1712,(R Z2459 u64 64),Z3327⟩,⟨⟨(R (R Z1039 u92 92) u116 116),Z4150,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,(R u37 Z1913 37),Z2764,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1081 21),(R u101 Z1986 101),Z2802⟩,⟨⟨(R u79 Z334 79),Z3833,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1271 121),Z2188,(R u121 Z2939 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3999,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1574 u15 15) u27 27),Z2367,Z3241⟩,⟨⟨(R u78 Z817 78),Z4095,(R u78 Z817 78),(R u78 Z817 78)⟩,(R Z1788 u36 36),Z2548,Z3430⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),Z2031,Z2838⟩,⟨⟨Z402,Z3878,Z402,Z402⟩,(R Z1337 u92 92),Z2256,(R u121 Z2982 121)⟩,⟨⟨(R u79 Z656 79),(R Z4026 u20 20),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u91 (R u79 Z1598 79) 91),Z2394,Z3297⟩,⟨⟨Z921,Z4122,Z921,Z921⟩,(R u100 Z1859 100),Z2594,Z3505⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R u100 Z2056 100),Z2869⟩,⟨⟨Z473,Z3909,Z473,Z473⟩,(R u85 Z1481 85),(R u37 Z2281 37),(R u121 Z3137 121)⟩,⟨⟨(R u78 Z722 78),Z4044,(R u78 Z722 78),(R u78 Z722 78)⟩,Z1656,(R u79 Z2424 79),Z3313⟩,⟨⟨(R u91 Z970 91),(R Z4138 u60 60),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1894 101),(R (R (R Z2672 u20 20) u36 36) u60 60),Z3566⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3800,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1221,Z2122,(R Z2907 u116 116)⟩,⟨⟨(R u78 Z502 78),Z3931,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u78 Z1532 78),Z2341,Z3204⟩,⟨⟨Z796,(R Z4076 u60 60),Z796,Z796⟩,(R Z1735 u36 36),Z2469,Z3337⟩,⟨⟨(R u21 Z1046 21),Z4154,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u101 Z1936 101),Z2768,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3690,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1103 85),(R u101 Z1996 101),Z2811⟩,⟨⟨(R u79 Z346 79),Z3854,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1288,(R (R Z2195 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4006,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1583,(R u78 Z2371 78),Z3257⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4099,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u100 Z1799 100),Z2557,Z3436⟩⟩,⟨⟨⟨Z87,Z3742,Z87,Z87⟩,(R u21 Z1144 21),(R u100 Z2043 100),Z2849⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,(R u91 Z1378 91),(R u100 Z2260 100),(R (R (R Z3100 u92 92) u116 116) u123 123)⟩,⟨⟨(R u78 Z702 78),(R Z4030 u20 20),(R u78 Z702 78),(R u78 Z702 78)⟩,Z1609,(R Z2408 u15 15),Z3301⟩,⟨⟨Z925,Z4126,Z925,Z925⟩,(R (R u100 Z1867 100) u116 116),(R Z2615 u59 59),Z3521⟩⟩,⟨⟨⟨Z152,Z3776,Z152,Z152⟩,Z1196,(R u57 Z2070 57),(R Z2881 u64 64)⟩,⟨⟨(R Z480 u14 14),Z3913,(R Z480 u14 14),(R Z480 u14 14)⟩,Z1501,Z2299,(R u121 Z3150 121)⟩,⟨⟨(R u79 Z765 79),Z4048,(R u79 Z765 79),(R u79 Z765 79)⟩,(R u37 (R u1 Z1666 1) 37),(R u79 Z2428 79),Z3317⟩,⟨⟨(R u91 Z980 91),Z4142,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1901 101),(R u37 (R u21 Z2716 21) 37),Z3596⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3818,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1225,(R (R Z2141 u44 44) u58 58),(R Z2911 u116 116)⟩,⟨⟨Z509,Z3935,Z509,Z509⟩,Z1539,(R Z2351 u14 14),Z3208⟩,⟨⟨(R u79 (R u78 Z805 78) 79),Z4082,(R u79 (R u78 Z805 78) 79),(R u79 (R u78 Z805 78) 79)⟩,(R u100 Z1752 100),Z2483,Z3352⟩,⟨⟨(R u21 (R Z1059 u5 5) 21),Z4158,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1941 101),Z2777,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1108 85),(R u101 Z2000 101),Z2815⟩,⟨⟨Z375,Z3868,Z375,Z375⟩,Z1305,(R (R Z2221 u75 75) u123 123),(R u121 Z2974 121)⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z4015,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,(R u79 Z1587 79),(R u78 Z2375 78),(R Z3262 u123 123)⟩,⟨⟨Z883,Z4114,Z883,Z883⟩,Z1811,(R Z2565 u58 58),Z3449⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3749,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),Z2047,Z2855⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2265,Z3105⟩,⟨⟨(R u78 Z707 78),Z4035,(R u78 Z707 78),(R u78 Z707 78)⟩,(R (R Z1629 u28 28) u64 64),Z2413,Z3305⟩,⟨⟨(R Z932 u81 81),(R Z4130 u60 60),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u37 Z1873 37),(R Z2620 u59 59),Z3543⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3783,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1213,(R u121 Z2093 121),Z2887⟩,⟨⟨(R u78 Z491 78),Z3920,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1513,(R u101 Z2313 101),Z3178⟩,⟨⟨(R u79 (R Z772 u75 75) 79),Z4068,(R u79 (R Z772 u75 75) 79),(R u79 (R Z772 u75 75) 79)⟩,(R u101 (R u65 Z1692 65) 101),Z2444,Z3322⟩,⟨⟨Z1021,Z4146,Z1021,Z1021⟩,(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101),Z3608⟩⟩,⟨⟨⟨(R u78 Z287 78),Z3825,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1231,Z2156,(R u57 Z2926 57)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z3939,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R u78 Z1543 78),(R Z2355 u14 14),Z3225⟩,⟨⟨(R u79 Z809 79),Z4086,(R u79 Z809 79),(R u79 Z809 79)⟩,Z1756,Z2487,Z3395⟩,⟨⟨(R u85 Z1066 85),(R Z4162 u60 60),(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1960 37),Z2792,Z3642⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

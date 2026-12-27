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
private def s2536143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080971828) (lf 57349) (lf 57349)) (lf 4228243495) (lf 121510599237781) (lf 16712114389)) (node (node (lf 11611021453) (lf 139654889193596) (lf 11611021453) (lf 11611021453)) (lf 16711590057) (lf 123709890978005) (lf 141304358904033)) (node (lf 118207768879239) (lf 15369609413) (lf 59930162520101) (lf 3178801)) (node (lf 29140078338053) (lf 8707854109071898083468) (lf 1957999) (lf 3228003))) (node (node (node (lf 2483200005) (lf 13087703092) (lf 2483200005) (lf 2483200005)) (lf 35737416605713) (lf 999917878962176198) (lf 114248139091603012690067514)) (node (lf 97316510998665) (lf 11658900734477227950124) (lf 1826911) (lf 3195139)) (node (lf 1269907) (lf 14430101703) (lf 61029942616135) (lf 3473729)) (node (lf 1324114368157466630) (lf 13893165199) (lf 140203907735727) (lf 3309933))) (node (node (node (lf 4764917767) (lf 14228676692) (lf 4764917767) (lf 4764917767)) (lf 3959857203) (lf 16711885013) (lf 139104127525053)) (node (lf 1220629) (lf 140200686117039) (lf 140202833862863) (lf 3178765)) (node (lf 990895282853150860) (lf 14564335753) (lf 893035) (lf 3293515)) (node (lf 11879653513) (lf 132506252353743) (lf 13577312605488510992432) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 15772336214) (lf 92918464454791) (lf 92918464454791)) (lf 12148056213) (lf 14698569883) (lf 141304358887615)) (node (lf 12147925125) (lf 1441187618913386528) (lf 1585320401323032608) (lf 3326235)) (node (lf 53330676293657) (lf 1925327) (lf 110016382146554406048989228) (lf 3490135)) (node (lf 7315365933) (lf 5704933395) (lf 811059) (lf 3473791)))) (node (node (node (node (lf 1106053) (lf 14228455508) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 9002984002601856041108) (lf 16443547861)) (node (lf 9731956871) (lf 12685107355) (lf 14832853205) (lf 141304224751809)) (node (lf 1237127) (lf 15369543813) (lf 57731139018789) (lf 3391797)) (node (lf 10773348923200854310916) (lf 7449747535) (lf 69826572574799) (lf 3457381))) (node (node (node (lf 10000343173) (lf 16644472884) (lf 10000343173) (lf 10000343173)) (lf 97318524493969) (lf 999917328870719638) (lf 17114816731)) (node (lf 7674638256168252850312) (lf 12953559213) (lf 69825498701911) (lf 3293443)) (node (lf 14698111123) (lf 14430036103) (lf 13208337187768711561254) (lf 3178821)) (node (lf 11342766215) (lf 1712209) (lf 9372026984762366017710) (lf 3309935))) (node (node (node (lf 13355786375) (lf 2031683) (lf 13355786375) (lf 13355786375)) (lf 12148170899) (lf 16711884953) (lf 9445872513899808129212)) (node (lf 46730922074117) (lf 17114325179) (lf 14967070935) (lf 3522835)) (node (lf 10403111055) (lf 118760544960648) (lf 1941739) (lf 3293521)) (node (lf 876591) (lf 16174948557) (lf 141303419363565) (lf 3219847))) (node (node (node (lf 92918464454789) (lf 16644866148) (lf 92918464454789) (lf 92918464454789)) (lf 1564839) (lf 68725987057755) (lf 1153061709118554334)) (node (lf 7822230218758660702340) (lf 680003) (lf 9445746397716005191888) (lf 3309861)) (node (lf 1581217) (lf 5436448837) (lf 132507057823949) (lf 3277149)) (node (lf 15906250925) (lf 14698586323) (lf 2007267) (lf 13087408144)))) (node (node (node (node (lf 1597575) (lf 15436415078) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 52232641372183) (lf 17249018073)) (node (lf 11745222791) (lf 1548349) (lf 15101305045) (lf 141303956250817)) (node (lf 1253401) (lf 125908377182341) (lf 13134550210374361710628) (lf 3522869)) (node (lf 125905424130181) (lf 7449862223) (lf 69826438291503) (lf 3408231))) (node (node (node (lf 11074183301) (lf 117660629778496) (lf 11074183301) (lf 11074183301)) (lf 97318390276241) (lf 15101272279) (lf 2072701)) (node (lf 5570224147) (lf 9298023808194401697964) (lf 12913288357932669026382) (lf 3416479)) (node (lf 14832378011) (lf 127008023044231) (lf 131407143297191) (lf 3342661)) (node (lf 15503581351) (lf 53331750395921) (lf 1974385) (lf 3441009))) (node (node (node (lf 13355901063) (lf 117661971955796) (lf 13355901063) (lf 13355901063)) (lf 33538661834789) (lf 6241869907) (lf 69826438225983)) (node (lf 117108257235091) (lf 17114325167) (lf 17114587351) (lf 3326231)) (node (lf 999887088542466190) (lf 745549) (lf 1941613) (lf 3424597)) (node (lf 1532077) (lf 16175079633) (lf 1085498367919390896) (lf 3441021))) (node (node (node (lf 92919001391241) (lf 2031723) (lf 92919001391241) (lf 92919001391241)) (lf 1482921) (lf 68725987057741) (lf 1148555359906676926)) (node (lf 1252013892092182534) (lf 1728707) (lf 9445746397715736690848) (lf 3326247)) (node (lf 15100813465) (lf 7315497029) (lf 132507057627309) (lf 3318163)) (node (lf 12684992653) (lf 14698569875) (lf 2056403) (lf 13087473688)))) (node (node (node (node (lf 1409359877) (lf 2031784) (lf 1409359877) (lf 1409359877)) (lf 8781505959783715618958) (lf 1540282755446259734) (lf 8389615707)) (node (lf 44532435656713) (lf 35738221977645) (lf 139103053717709) (lf 9482770504547611443392)) (node (lf 1261025489527685128) (lf 47834057990151) (lf 1099004218327990436) (lf 3350935)) (node (lf 1026915284316102788) (lf 16040730831) (lf 140203907735783) (lf 3539303))) (node (node (node (lf 1105927) (lf 16644571200) (lf 1105927) (lf 1105927)) (lf 132504104607913) (lf 14564384921) (lf 1711436586065559612)) (node (lf 14161191059) (lf 1432213954964701230) (lf 15101321435) (lf 3383707)) (node (lf 990879889287708812) (lf 14564335815) (lf 130857387475110) (lf 3162443)) (node (lf 11879653543) (lf 12396716465226540220432) (lf 62129722695729) (lf 3539313))) (node (node (node (lf 13745036271623) (lf 131955623329876) (lf 13745036271623) (lf 13745036271623)) (lf 1387141674136125460) (lf 14967087323) (lf 1720444884026638398)) (node (lf 10268876933) (lf 35738356162593) (lf 53332690051153) (lf 3473689)) (node (lf 999903581216882830) (lf 1679555) (lf 68727060930637) (lf 3359063)) (node (lf 3288703013) (lf 8855446076609906966672) (lf 1007715) (lf 3359103))) (node (node (node (lf 6198790635083801870468) (lf 17047576702) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 2040001) (lf 12839492374438441861204) (lf 141304359002305)) (node (lf 118207768879251) (lf 55531042021381) (lf 106993846205060452603936802) (lf 3260715)) (node (lf 319523) (lf 14832738501) (lf 139104127393965) (lf 3473761)) (node (lf 1433647) (lf 1531274456545771540) (lf 1728691) (lf 16644243480))))) (node (node (node (node (node (lf 155653) (lf 12886278208) (lf 155653) (lf 155653)) (lf 7449468967) (lf 9003002018649834406084) (lf 16712114357)) (node (lf 13758505101) (lf 16711688361) (lf 139103322218715) (lf 141304358904001)) (node (lf 1237139) (lf 13758931077) (lf 55531981545509) (lf 3211569)) (node (lf 55528894341157) (lf 1695823) (lf 69826572574823) (lf 3375461))) (node (node (node (lf 4630683653) (lf 117659824472116) (lf 4630683653) (lf 4630683653)) (lf 62126769446957) (lf 999917878962176150) (lf 17114833147)) (node (lf 6493974569610265067656) (lf 12953559227) (lf 53332690034775) (lf 3227907)) (node (lf 1532059) (lf 15503843527) (lf 61029808365639) (lf 3506497)) (node (lf 11745435815) (lf 16040845519) (lf 140203773452495) (lf 3342701))) (node (node (node (lf 4765048839) (lf 14362894422) (lf 4765048839) (lf 4765048839)) (lf 3557187603) (lf 14564368537) (lf 9445872513900345131228)) (node (lf 29138736029715) (lf 17114341567) (lf 15101321423) (lf 3457297)) (node (lf 10805797015) (lf 118761216065732) (lf 909419) (lf 3342667)) (node (lf 792726454291169416) (lf 123709085573265) (lf 13577312605488510795824) (lf 3449251))) (node (node (node (lf 9731907719) (lf 16644751446) (lf 9731907719) (lf 9731907719)) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 141304358756543)) (node (lf 14295408773) (lf 9445602264933595480224) (lf 141302345490653) (lf 3178789)) (node (lf 53330676293649) (lf 1794243) (lf 110016824881924623630434348) (lf 3539287)) (node (lf 7315234829) (lf 6107619411) (lf 679987) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 14362673238) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 9003002017000365523092) (lf 16443547829)) (node (lf 113809185431687) (lf 12550824091) (lf 16980353243) (lf 141304224686305)) (node (lf 14429642887) (lf 125908377247941) (lf 59930162274341) (lf 3424565)) (node (lf 95119098552453) (lf 6375989319) (lf 69826572574767) (lf 3506533))) (node (node (node (lf 11074084997) (lf 139650057355316) (lf 11074084997) (lf 11074084997)) (lf 132503030849705) (lf 123709622509781) (lf 17114816699)) (node (lf 7674638256168252833928) (lf 16980123837) (lf 69825498701903) (lf 3318163)) (node (lf 14698373275) (lf 15503777927) (lf 13208364209916567142438) (lf 3227973)) (node (lf 15503532199) (lf 62128917192783) (lf 8855513644349823500462) (lf 3342703))) (node (node (node (lf 11208351879) (lf 2031811) (lf 11208351879) (lf 11208351879)) (lf 1532083) (lf 9150593986187843240088) (lf 9335178535360133824700)) (node (lf 46732801155093) (lf 1564847) (lf 17114587355) (lf 3211543)) (node (lf 14966546575) (lf 118761216065672) (lf 1958123) (lf 3342673)) (node (lf 876603) (lf 14027432081) (lf 141303419363537) (lf 3375485))) (node (node (node (lf 9731907717) (lf 16644882534) (lf 9731907717) (lf 9731907717)) (lf 1564823) (lf 68725718605909) (lf 1153061709118554302)) (node (lf 1237015) (lf 811075) (lf 8302034753247350751392) (lf 3211559)) (node (lf 1843361) (lf 6241787981) (lf 132507057823917) (lf 3293533)) (node (lf 12684992677) (lf 14295916691) (lf 2007251) (lf 16644177936)))) (node (node (node (node (lf 1597587) (lf 1376363) (lf 1597587) (lf 1597587)) (lf 12819226767) (lf 1540282755446358086) (lf 140754200461528)) (node (lf 13892706439) (lf 35738222026805) (lf 139103322218701) (lf 9482770506747171700960)) (node (lf 18143619768341) (lf 8412670172895966150788) (lf 1099008066820260036) (lf 3326269)) (node (lf 125906229502117) (lf 6375989263) (lf 69826438094895) (lf 3424615))) (node (node (node (lf 13221666949) (lf 125357211287616) (lf 13221666949) (lf 13221666949)) (lf 132503030833321) (lf 136904298930391) (lf 68727732019293)) (node (lf 82814444134824463330082835) (lf 1564735) (lf 12913288357382577635406) (lf 3449251)) (node (lf 12684894357) (lf 8486466157489704943750) (lf 130857387704518) (lf 3227975)) (node (lf 15503515783) (lf 62127843418129) (lf 62129856946225) (lf 3457393))) (node (node (node (lf 13356032135) (lf 125358553464916) (lf 13356032135) (lf 13356032135)) (lf 33538661834773) (lf 8255152219) (lf 1720444884832075870)) (node (lf 12147925139) (lf 1581121) (lf 17114587343) (lf 3375385)) (node (lf 999903581619568790) (lf 745551) (lf 68727060930661) (lf 3473749)) (node (lf 1532079) (lf 15101206673) (lf 9445818464107209818288) (lf 3473789))) (node (node (node (lf 10268844169) (lf 2031851) (lf 10268844169) (lf 10268844169)) (lf 1482905) (lf 68725718556749) (lf 141304359002361)) (node (lf 1252047976952643590) (lf 1859779) (lf 9445746396616225063072) (lf 3162411)) (node (lf 12953329809) (lf 7315628109) (lf 139104127590605) (lf 3375457)) (node (lf 15906349229) (lf 8043744303020015894674) (lf 2056371) (lf 116558433779736)))) (node (node (node (node (lf 2483101701) (lf 16912810108) (lf 2483101701) (lf 2483101701)) (lf 1450033) (lf 122610110882003) (lf 8389615675)) (node (lf 44533509398537) (lf 68723839311925) (lf 14832804045) (lf 9482761497348356702400)) (node (lf 1261025489527668744) (lf 56630687883271) (lf 9003074083391570215076) (lf 3375425)) (node (lf 1026919682362613892) (lf 14027448463) (lf 132507192058063) (lf 3211625))) (node (node (node (lf 1543577607) (lf 138551351017536) (lf 1543577607) (lf 1543577607)) (lf 132503030800529) (lf 136903762043033) (lf 14020088513050138345532)) (node (lf 14161207443) (lf 12953575611) (lf 123710025162959) (lf 3178761)) (node (lf 990895282853200020) (lf 14027382921) (lf 1071983720075411622) (lf 3195211)) (node (lf 11342766217) (lf 15101206735) (lf 62129722499121) (lf 3359091))) (node (node (node (lf 13745036271621) (lf 16644735060) (lf 13745036271621) (lf 13745036271621)) (lf 1387137825643986964) (lf 16846135515) (lf 14093884496544365527102)) (node (lf 12147957909) (lf 1441187619047702576) (lf 1585320401457348688) (lf 3490073)) (node (lf 1318945) (lf 1794253) (lf 68727060930605) (lf 3408215)) (node (lf 4094042157) (lf 1728595) (lf 1007699) (lf 3383707))) (node (node (node (lf 1207006484530044932) (lf 16644964464) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 1384601) (lf 12839492374438441861196) (lf 141304358969585)) (node (lf 10268893319) (lf 11953868503918561476612) (lf 15504023779) (lf 3309867)) (node (lf 417827) (lf 15906480325) (lf 8855504637150434525356) (lf 3490145)) (node (lf 3288719399) (lf 1531270608053633044) (lf 1126034062429536434) (lf 139648178307096))))) (node (node (node (node (node (lf 155655) (lf 1376323) (lf 155655) (lf 155655)) (lf 7449600047) (lf 8117540287063797563540) (lf 16980549861)) (node (lf 13758472325) (lf 1116998272785121432) (lf 15101305051) (lf 141304224751857)) (node (lf 14429642899) (lf 15369674949) (lf 59930430971973) (lf 3309875)) (node (lf 55528357404677) (lf 5436465223) (lf 62129856897103) (lf 3391845))) (node (node (node (lf 4630814725) (lf 125356405981236) (lf 4630814725) (lf 4630814725)) (lf 62126769446929) (lf 972895731106496662) (lf 16980599003)) (node (lf 7674566190327676371080) (lf 139100906021045) (lf 69825498701915) (lf 3252619)) (node (lf 1794203) (lf 13893165191) (lf 13208364209916567371846) (lf 3522881)) (node (lf 96218610196615) (lf 16040714383) (lf 140203773452463) (lf 3211631))) (node (node (node (lf 10134560903) (lf 15033983072) (lf 10134560903) (lf 10134560903)) (lf 11289668610479358230546) (lf 136903762026649) (lf 9445872513900345131196)) (node (lf 46730922074131) (lf 1564859) (lf 17114603743) (lf 3522833)) (node (lf 14966595735) (lf 972891882010476680) (lf 876643) (lf 3178833)) (node (lf 385069) (lf 132505178595473) (lf 13577312605488242360368) (lf 3162491))) (node (node (node (lf 10268778631) (lf 15772418144) (lf 10268778631) (lf 10268778631)) (lf 1466535) (lf 1810525) (lf 140204578824383)) (node (lf 14295670933) (lf 565315) (lf 141302345490649) (lf 3195173)) (node (lf 1319065) (lf 1053962173398220994) (lf 110016824868412175078228012) (lf 3178845)) (node (lf 11879686309) (lf 5839151123) (lf 1666398938913718322) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 15033761888) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 9003002018649834291348) (lf 16443416757)) (node (lf 11745239183) (lf 16845856923) (lf 123709890928845) (lf 141304224555201)) (node (lf 1761431) (lf 117111747289221) (lf 13134568226422340206660) (lf 3473717)) (node (lf 125905692598437) (lf 7449731143) (lf 62129856700463) (lf 3539301))) (node (node (node (lf 13221568645) (lf 13087801408) (lf 13221568645) (lf 13221568645)) (lf 106114751783057) (lf 14564384981) (lf 16846119099)) (node (lf 1204243) (lf 16980091061) (lf 69825364451415) (lf 3326211)) (node (lf 10805797013) (lf 127008023109831) (lf 13208364209366475784230) (lf 3260741)) (node (lf 127004935774343) (lf 53331750412305) (lf 9372026984762365821102) (lf 3375473))) (node (node (node (lf 13355835527) (lf 16913031292) (lf 13355835527) (lf 13355835527)) (lf 1466515) (lf 1794139) (lf 9445872510601273245884)) (node (lf 46732801122309) (lf 17114325167) (lf 140202699579599) (lf 3277079)) (node (lf 14966513807) (lf 118761216049288) (lf 1925347) (lf 3375445)) (node (lf 10994736881380318609442) (lf 132506252353741) (lf 1153054011731837136) (lf 3391869))) (node (node (node (lf 10268778629) (lf 16107044971) (lf 10268778629) (lf 10268778629)) (lf 1368215) (lf 53332555767885) (lf 1153061709118423230)) (node (lf 47830433718291) (lf 1614019) (lf 9445746397716005191840) (lf 3227943)) (node (lf 15100813457) (lf 7315529805) (lf 139104396091597) (lf 3342685)) (node (lf 11611185293) (lf 14698602707) (lf 2007219) (lf 11275534360)))) (node (node (node (node (lf 106662426886276) (lf 1925288) (lf 106662426886276) (lf 106662426886276)) (lf 16040583343) (lf 1540282755446358038) (lf 2056315)) (node (lf 13892968591) (lf 68723839311931) (lf 15101305037) (lf 9482770506747171700928)) (node (lf 1261025489527685140) (lf 1630279) (lf 1099008066820260004) (lf 3211583)) (node (lf 125906229436549) (lf 14027448519) (lf 110620845065368920025317422) (lf 3457383))) (node (node (node (lf 13221798021) (lf 15772155968) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 123709622509721) (lf 1711436586065690716)) (node (lf 10134659219) (lf 69823350956091) (lf 123710025195735) (lf 3514795)) (node (lf 14832607373) (lf 14027382981) (lf 130857387704486) (lf 3293511)) (node (lf 1035923583082487942) (lf 62128917192721) (lf 62129856913457) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 14227955796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 29140480991253) (lf 6241869851) (lf 1720444884832075838)) (node (lf 14295408787) (lf 35738356260913) (lf 9371954918371161194702) (lf 3408153)) (node (lf 999903581619568782) (lf 12175328519692063703106) (lf 62129722662989) (lf 3490133)) (node (lf 128655344124076) (lf 16174948497) (lf 1153054011731607728) (lf 3506557))) (node (node (node (lf 11342585993) (lf 16912449643) (lf 11342585993) (lf 11342585993)) (lf 2039989) (lf 105181121531399715726983244) (lf 141304359002353)) (node (lf 10268893331) (lf 1613893) (lf 1859683) (lf 3195179)) (node (lf 15100813457) (lf 14027432133) (lf 139104127590573) (lf 3408225)) (node (lf 15906218125) (lf 1744981) (lf 1859795) (lf 117657945423896)))) (node (node (node (node (lf 4630585349) (lf 17047027838) (lf 4630585349) (lf 4630585349)) (lf 35737416622097) (lf 122610110881991) (lf 8523833435)) (node (lf 82209907356971112272592904) (lf 68723839311917) (lf 16980353237) (lf 3162371)) (node (lf 7969714099905612644488) (lf 12027664488512300269574) (lf 1099008066820014244) (lf 3408193)) (node (lf 1368103) (lf 14966972615) (lf 132507192058031) (lf 3342697))) (node (node (node (lf 4764803079) (lf 139650862661696) (lf 4764803079) (lf 4764803079)) (lf 132504104607889) (lf 15101272277) (lf 1711436585126035516)) (node (lf 14161240211) (lf 140200686117051) (lf 140202833862871) (lf 3211529)) (node (lf 990895282853200012) (lf 14564335813) (lf 62129454243941) (lf 3244363)) (node (lf 11879653541) (lf 16174948559) (lf 62129454063665) (lf 3391859))) (node (node (node (lf 1188959098322862084) (lf 139652204838996) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1387141674136010772) (lf 16846151899) (lf 141304358985967)) (node (lf 14295441557) (lf 1441187619047702560) (lf 1585320401457348640) (lf 3522841)) (node (lf 35736342700049) (lf 1695939) (lf 68726792429645) (lf 3424599)) (node (lf 7315267629) (lf 5839167571) (lf 1007667) (lf 3408255))) (node (node (node (lf 9731940485) (lf 16913465468) (lf 9731940485) (lf 9731940485)) (lf 2039977) (lf 12839492372788973043788) (lf 141304358969569)) (node (lf 14429659287) (lf 11953940561512599404548) (lf 1053968771944571074) (lf 3326251)) (node (lf 811043) (lf 15906611405) (lf 9298240007368015970476) (lf 3514795)) (node (lf 4228259887) (lf 12544200348022960848916) (lf 16980582645) (lf 1376291))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597608) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 91277957943850287122137102) (lf 9003002018649834406036) (lf 16980549845)) (node (lf 13758734477) (lf 12819341499) (lf 139103053766869) (lf 141304224751841)) (node (lf 14429642899) (lf 14295801989) (lf 59930430971941) (lf 3375413)) (node (lf 55528894275589) (lf 6376005711) (lf 62129856897071) (lf 3424613))) (node (node (node (lf 9463472261) (lf 131953475846196) (lf 9463472261) (lf 9463472261)) (lf 11216124826914795126800) (lf 999917878962077846) (lf 16980598971)) (node (lf 7674638256168252850316) (lf 16980091067) (lf 53332690001999) (lf 3260675)) (node (lf 12550627475) (lf 15503909063) (lf 13208364209916567371814) (lf 3547567)) (node (lf 127005338443943) (lf 8781650092566125265038) (lf 140203773255855) (lf 3285391))) (node (node (node (lf 11208302727) (lf 16107724912) (lf 11208302727) (lf 11208302727)) (lf 1482931) (lf 16711950553) (lf 9445872513900345000124)) (node (lf 29138736029701) (lf 17114325179) (lf 140202699612375) (lf 3391763)) (node (lf 14966595727) (lf 114362498449544) (lf 1007723) (lf 3211601)) (node (lf 483373) (lf 15101206733) (lf 13577312604388730732592) (lf 3187075))) (node (node (node (lf 11342520455) (lf 16644833376) (lf 11342520455) (lf 11342520455)) (lf 1466519) (lf 53332555817045) (lf 140203773386943)) (node (lf 117110136283269) (lf 581699) (lf 141302345490641) (lf 3227941)) (node (lf 1319057) (lf 1679437) (lf 139104396091621) (lf 3195229)) (node (lf 12685025453) (lf 14430150867) (lf 2056437) (lf 11275468816)))) (node (node (node (node (lf 1204359) (lf 15302197348) (lf 1204359) (lf 1204359)) (lf 11745419407) (lf 1761367) (lf 16712114393)) (node (lf 13892722831) (lf 9224227824150620029082) (lf 139103322218709) (lf 141303956250849)) (node (lf 14429642887) (lf 125907840311429) (lf 13134568226422340206628) (lf 3506485)) (node (lf 125906229469349) (lf 5302181903) (lf 69826438291535) (lf 3359079))) (node (node (node (lf 13221601413) (lf 116561118134336) (lf 13221601413) (lf 13221601413)) (lf 132503030849681) (lf 136903762043093) (lf 9372081034554964132026)) (node (lf 1543675923) (lf 16980091053) (lf 69825364418639) (lf 3350935)) (node (lf 12684894363) (lf 118211393151111) (lf 127008828350631) (lf 3293509)) (node (lf 11745419399) (lf 62128917192781) (lf 9372022478413690945710) (lf 3408241))) (node (node (node (lf 11208417415) (lf 17047249022) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 6376104027) (lf 2089087)) (node (lf 10268876947) (lf 2089151) (lf 14967038159) (lf 3293463)) (node (lf 855771900466610318) (lf 647245) (lf 2056427) (lf 3391829)) (node (lf 1433773) (lf 132505178579089) (lf 1153054011731837104) (lf 3416479))) (node (node (node (lf 11342520453) (lf 16108052592) (lf 11342520453) (lf 11342520453)) (lf 104465551376534) (lf 68725987057749) (lf 1153061708313116862)) (node (lf 47830433718279) (lf 1630403) (lf 9445746397716005126304) (lf 3309863)) (node (lf 10805780625) (lf 6241755205) (lf 139104396091565) (lf 3211615)) (node (lf 15906218149) (lf 14430134419) (lf 2056419) (lf 10201096216)))) (node (node (node (node (lf 1089541) (lf 16107503728) (lf 1089541) (lf 1089541)) (lf 16040452239) (lf 1540278906820018198) (lf 8523849851)) (node (lf 927837190414786694) (lf 68723570860085) (lf 16980386013) (lf 9482770506746634698944)) (node (lf 1261021641035644936) (lf 56630687948871) (lf 1062975421309026468) (lf 3277119)) (node (lf 810742502202318980) (lf 14966989007) (lf 110621361578709332567638062) (lf 3506535))) (node (node (node (lf 7231862348606289805445) (lf 131954281152576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030833297) (lf 16711885015) (lf 1711436586065690684)) (node (lf 10403094675) (lf 69823350956079) (lf 140202833862875) (lf 3547567)) (node (lf 846764701211852940) (lf 14564253893) (lf 127008761233574) (lf 3342663)) (node (lf 11342766245) (lf 12396644407632502292496) (lf 62129856716849) (lf 3506545))) (node (node (node (lf 1122313) (lf 15772319828) (lf 1122313) (lf 1122313)) (lf 1387141674136125476) (lf 6376087635) (lf 1720444884831944766)) (node (lf 117110136283283) (lf 35738356260897) (lf 1843297) (lf 3424537)) (node (lf 999903581619536014) (lf 1695949) (lf 62129722662957) (lf 3539285)) (node (lf 1417261) (lf 132506252353681) (lf 1153054011597390000) (lf 3539325))) (node (node (node (lf 11342651529) (lf 17046683755) (lf 11342651529) (lf 11342651529)) (lf 1581225) (lf 12839366271999406669900) (lf 141304359002337)) (node (lf 10268893331) (lf 55531042086981) (lf 6913040483) (lf 3244331)) (node (lf 303139) (lf 15906513101) (lf 130307497500845) (lf 3440993)) (node (lf 8707709976289488437388) (lf 1531274456545771588) (lf 1859763) (lf 10201423896)))) (node (node (node (node (lf 1409392645) (lf 105565196386356) (lf 1409392645) (lf 1409392645)) (lf 62126769446959) (lf 118211661586583) (lf 8523833403)) (node (lf 82209907429036952849072140) (lf 68723570810925) (lf 16980353229) (lf 3187075)) (node (lf 155037179789339) (lf 12027736546106338197510) (lf 1892455) (lf 3440961)) (node (lf 1324083581831888902) (lf 16040714439) (lf 140203907735759) (lf 3178861))) (node (node (node (lf 2617434119) (lf 14227767363) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 136904298930389) (lf 141304224653533)) (node (lf 7748434236364146507923) (lf 12953575599) (lf 15101321431) (lf 3293449)) (node (lf 990895282450497676) (lf 14564237449) (lf 197919610052710) (lf 3260747)) (node (lf 11342749833) (lf 14027448465) (lf 13577312605488510992464) (lf 3424627))) (node (node (node (lf 84122371432583) (lf 123159664394326) (lf 84122371432583) (lf 84122371432583)) (lf 12685058213) (lf 14967070875) (lf 141304358887647)) (node (lf 117108257235077) (lf 1441187619047604256) (lf 1585320401457250336) (lf 3195163)) (node (lf 53328528744465) (lf 1794255) (lf 68726792429613) (lf 3473751)) (node (lf 7315234853) (lf 6107603027) (lf 811091) (lf 3441023))) (node (node (node (lf 112709673787525) (lf 17047683198) (lf 112709673787525) (lf 112709673787525)) (lf 2039961) (lf 12839492374438441812044) (lf 141304358969537)) (node (lf 10268893319) (lf 14295867589) (lf 1876069) (lf 3522863)) (node (lf 1351717) (lf 15906480269) (lf 9298226494919463764140) (lf 3539297)) (node (lf 7449485359) (lf 1531274456545656852) (lf 16712114405) (lf 2031651))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x104a310c5470c41 0x192a441c317094e 0x221e1488885893a 0x1dde36b87c30eed) (w 0x1052444c6170cad 0xb040ea488b87ba 0x176c32b42bd857a 0x1e163e787848583)) (q (w 0x1d6420c488d8f5e 0x464447c6d30d72 0x19342f386489123 0x193606582588c93) (w 0x1d62449c4cd0841 0x1f3c3e648958fb6 0x18d444cc775112f 0x11c444ec4dd1137))) (q (q (w 0x844137489f8aba 0xabc0ea82cd0cd6 0x1472450c649054e 0x62228bc5170bd2) (w 0x1c34e869f0dc6 0x1b8e2fb85348a3b 0x1b4a451c5830ca9 0x229e20a88a5912a)) (q (w 0x22a626184b906c9 0x52455c5e30829 0x100c203803301aa 0x10342f58404915b) (w 0x190c2f88406880b 0x188c321440d8c0e 0xfe2458c607115f 0x1f6c3ec48b387ba)))) (q (q (q (w 0x109a45bc7cb116b 0x1eba45cc4bb0642 0x22ee2df8635112e 0x22be2fe8673115d) (w 0xafe15d82bf03a9 0x20ba45ec4f70a49 0x216a417c8390882 0x1fca45fc4490886)) (q (w 0x22fe45f87f90882 0x230631186790c8d 0x1d64461c7db0e99 0x1ae43dd85e4918b) (w 0x231e3e7871c8f77 0x20ee33f86731075 0x20ec44086891079 0x22063e4873a9077))) (q (q (w 0x1dca464c6230c8d 0x23363ec88cb8fb6 0x17f430948cf89be 0x234e300861291a3) (w 0x137a46ac7c30e15 0x1dec26f48d78ee6 0x236e39188d98d6a 0x21f443f86791071)) (q (w 0x1ed43af46799076 0x1f3c3a7483b8f2a 0x1d6246ec7750e9f 0x1d6420948cb9196) (w 0x1ae438348df8d72 0x238e0d5853691c3 0x1c8c3bdc77d0ef5 0x239e463870891cb))))) (q (q (q (q (w 0x194a474c3270849 0x1f0c3a848eb8c2e 0x23be2ed865291db 0x1912478c2ff0805) (w 0x236c17048f38c46 0x23de194842691eb 0x1b7a47cc7db0e35 0x1c6c16f46df8f92)) (q (w 0x195447dc7d90d72 0x23fe3ed87ca91fb 0x1012078c6cb01e1 0x5940a846cb85fe) (w 0x11942a8864a9203 0x24163ed87ac9207 0x1b3a483c5670c91 0x181c42d46ab8d56))) (q (q (w 0x1dc43a046cf8bfa 0x24260e683550df6 0x1bf2485c3290029 0x47237ec1cd0d5e) (w 0x160c32c490d82ca 0x12743038406921f 0x122424d83649223 0xd241ba834a9227)) (q (w 0x1b4635786d086eb 0x5248ac7cf0e11 0x15b4324484b9096 0x1df43874917893e) (w 0x1d4a48dc7551233 0xfec48ec7890f6a 0xca4212491f8a22 0x248e09080be9243)))) (q (q (q (w 0x752492c0d5049a 0x23e43ec42c7858e 0x249e47d865891f3 0x154c2c1853d1175) (w 0x1df43aa49298c2e 0x242e177890a9257 0x1922496c5f90849 0x12d447b492f8aa2)) (q (w 0x24ce06e88089263 0x1e3a49ac4bf084d 0x187432b47db8fb6 0x24e62458364926f) (w 0x73249dc5e307f5 0x24143ec46fb8df6 0x16be1cf85ae920b 0x228449ec5ed0c85))) (q (q (w 0xfc409484629143 0x195c2ee825a927f 0x1ae435887d90e12 0x175a4a0c71b0e3a) (w 0x228a4a1c56f0466 0xb0420a48fb91f6 0x235646a87d0928b 0x1f42456c9131159)) (q (w 0x116c2fd49138f86 0xbfc071840488b7 0xfac1b280150936 0x1b2a456c8ad07d2) (w 0x6ac40549478936 0x231e46387cc9293 0x6ac404494b85ba 0x117e22f84d4929b)))))) (q (q (q (q (q (w 0x13560ab814f073a 0x17ea4a7c3050a31 0x110445649518c5a 0x22b602982ef0646) (w 0x1e924a9c26902b1 0x1e962ca83551102 0x1f0c3ae4955856e 0x256620987df12af)) (q (w 0x1a8a4adc6230cd1 0x1c37b895d8f82 0x14640f7857c92bf 0x257439e49618a26) (w 0x136a4aec355000e 0x1f3431c489b9136 0x226431c49638d62 0x259e188896092cb))) (q (q (w 0x1cf24b4c1ab0fd9 0x1764287496b8f82 0x25be254841292db 0x25c6092848b08c5) (w 0x7524b9c5730a25 0x24e24bac2a7055e 0x233432b4939893e 0x1ab635786ac92ef)) (q (w 0x17ea357c249017d 0x1dec26d49798496 0x1d863be876092f7 0x137431c82d71111) (w 0x1acc3b987cb0fbe 0x104c3ac875d0d72 0x1d76237861707ba 0x7524bec6250bf5)))) (q (q (q (w 0x189431383650af2 0x24e44ba86490c8e 0x18e24bfc1b11273 0x5fc12d49818c2e) (w 0x226644c84e09307 0x239e12c88e705b9 0x144c412829b1065 0x18d431c85510aa6)) (q (w 0x20ce06588b2904b 0x13740b0881f1062 0x1ac435987750ea2 0x11bc41287cd0fa2) (w 0x26162b885cc904b 0xa6c4b2c96509b9 0x261441b882702c2 0x107419b8339104a))) (q (q (w 0x18ac1b2861303aa 0x153c2f386150c52 0x19bc33584a1073a 0xbbc134827904ea) (w 0x7a42e6441d88de 0x232c26e48258baa 0x179c167866a904f 0x14c40d8841c906f)) (q (w 0x184a20ec9690a5e 0x2616300852f8882 0x261e30984411299 0x15fa41bc531106e) (w 0x20da412c5cd104a 0x18ac0ea441d883a 0x20de46386368c57 0x20224c4c29b05c2))))) (q (q (q (q (w 0x156c31b498b8882 0x262e4c58612931b 0x253236ec6b70db9 0x137a4c3c9870c02) (w 0x23b43e8498f876a 0x18e42ed83f89323 0x1acc35a87d10eaa 0x1a35ac70b0e1e)) (q (w 0xfe2385c6a50d46 0x1f442f186b30ea2 0x1ace35a863904b2 0x20723a8c5ff0a25) (w 0x264e20e87558356 0xfe44cac8c512dd 0xea42e6499787ba 0x265c193880a9333))) (q (q (w 0x11bc18a80cb1326 0x264e4b489870356 0x207a4cdc12302a5 0x208c254875d04f2) (w 0x264c13a8315064e 0x9d4415481f930e 0x107620e8993103e 0x1aca40fc3ed12a1)) (q (w 0x1eaa411c0cb0536 0x15442e8482b8dfa 0xdc61b88634930f 0x7524c9c21b05bd) (w 0x48c09e499d834e 0x1ade35b8710933f 0x9624afc95f0399 0x32c35ac5dd0d6a)))) (q (q (q (w 0x2004411c8230536 0x207433f89a19006 0x1bde37b81cc8cff 0x268e31a899107f1) (w 0xd524d2c5d90a19 0x231c31e49a78e7a 0x1ece3da87b2918f 0x49423149a98ef2)) (q (w 0x26b631484cb1357 0x1b524d7c0570235 0x96a4d8c7090f9e 0x2040fb49b38196) (w 0x26de091828e936b 0x195a4dcc5750a29 0x1d3c36a49bb8bba 0x1a7c34e8006937b))) (q (q (w 0x27060d5881a937f 0x1c1a4e1c12102a5 0x12a43ae49c5912a 0x271e07584188ebb) (w 0x18aa4e4c6b71365 0x9d4400462b8a9e 0x26f408a49cb8356 0x5ec4d949bd87f2)) (q (w 0x6ac33f49cd82ee 0x272c12780cb132e 0x10744a4846f062a 0x10764b483271382) (w 0x107434481ab1005 0x1a7c35d805c8cff 0xc544cb89489383 0x265e33987550196))))))) (q (q (q (q (q (q (w 0xd524e7c6730ea9 0x1741da83ad10da 0x1a7c35286bb0e7a 0xb94003869d0d46) (w 0x137c07680ef003a 0x45408d89cd07f6 0x1b4c383874d0ee6 0x12a44b787590d72)) (q (w 0x1a1418a83dd139e 0x119c23680cb02c2 0x4941b2469d932e 0x1a8e3e186d68d3f) (w 0x1ae608a86a58e3e 0x45234ec69d1291 0x1a744e546d78182 0x25a4193841d0cfe))) (q (q (w 0x12a4413896e8cff 0xd544e087388d3b 0x1d66311866a8e7b 0x24e2436c3dd12dd) (w 0x6c4134875910f2 0x119434e49498bfa 0x153c430864307ba 0x1774329469d8a92)) (q (w 0x6c434e8938932f 0x14c418a82ef1292 0x10742fe867f0646 0x1a764b48161064e) (w 0x9e42fe883512fd 0x19fc191869d05de 0xad4415441d883a 0x194c32b82050b2a)))) (q (q (q (w 0x107620e894c8cff 0x96234ec8a50231 0x1462415c6b10e12 0xb3c33848a58622) (w 0x2526063811a9273 0x22b24a6c1210275 0x29a20ec41d0c02 0x177431c48ad8102)) (q (w 0x1ac438487cd04b2 0xb72384c7750d63 0x246412c47cd8e3a 0x137a48cc1150db6) (w 0x1012465c4191196 0x12a440e49698622 0x9342fd497f9016 0x35449149c187d6))) (q (q (w 0x24961f589249397 0x10724e6c27d1001 0x184a20ec27d102a 0x49409d49cf8892) (w 0x274e2a9863493a3 0x107221dc43b1015 0xf9c211441d84fe 0xa3414585fa93ab)) (q (w 0x156c14f86368517 0x16ee2dd82e0851b 0x12cc1aa88810edd 0xa2614482b08967) (w 0x1702107c20f012d 0x2032158c653120a 0x275e3098881888e 0x6ac134866b0bce))))) (q (q (q (q (w 0x20324ecc41d0a62 0x27643aa49db8356 0x54c1d0869e93b3 0x1a7e17788a902ae) (w 0x1012454c4bf09d5 0x26441fb49dd85ea 0x278635c82e093bf 0x276a4f1c15b05b9)) (q (w 0x10744ec87550cfa 0x27662f0850e8eab 0x1f0c388878704b6 0x1c463eb87d10e4e) (w 0x196e29285d90cb5 0x105c4edc5df0a49 0x279e04680a893cb 0x17124f4c5830ca5))) (q (q (w 0x1f0c3ef4905920a 0x27b627d853693d7 0x1e1a4f7c5a503a9 0x12d421049139226) (w 0xfbc21249f187da 0x23141fc49f3820e 0xaa40ea48c59116 0x131433642a98546)) (q (w 0x18dc47f878e93eb 0x1e3e27b85530a4e 0x23fe295883b082d 0x24224fbc39f0b59) (w 0x14d24fcc58f0b22 0x1f0c3d849fb89f6 0x27f629387930b82 0x14924ffc88d0b81)))) (q (q (q (w 0xf1c2794a018bb2 0x18ea249c4931407 0xbdc2ae83fd1322 0x1e1e3e187868c77) (w 0x1f6248ec91d0a19 0x27ac3c948e191c2 0x1f6646187d893d7 0x13ca3cac7b50f29)) (q (w 0x121427648c3892a 0x154c31b4a05896a 0x160418a853a940f 0x1e263da87889413) (w 0x2752505c3db082d 0x1e41a5442b8856 0x28362b3864493ab 0x19aa507c0490a6d))) (q (q (w 0x1ab40034a118bde 0x284e04681568d5b 0xb1a50ac0890151 0xf442eb42c7859a) (w 0x286647c8658942f 0x1c9250dc4f70a4d 0xf5c05547258e4e 0x287604783a687af)) (q (w 0x19620ccc3050331 0x1f0c3c94a1f93d6 0x15a418085128f27 0x23161ee88c49443) (w 0x19bc33685a10c55 0xd544b5872a9447 0xb24336472b85fa 0x83a4b5c62b03aa)))))) (q (q (q (q (q (w 0x153c317420f8096 0xcce17783328a9f 0x16a22d5c54b0b55 0xbcc27e45a98a96) (w 0xfce17883f289fb 0x22e2189c2ed0625 0x152c2d6462f8862 0x15ee2a4857a8b5b)) (q (w 0x15fa2bec5490af9 0x152c2d745498a92 0x16be2a589f68aff 0x158a2b2c5410ac9) (w 0x15042b045638a82 0x6860bc81a08ac3 0x9120bcc179033d 0xb9417e417b82f6))) (q (q (w 0x916173831c833f 0x165a17ec2e7063d 0xb9417d431d8a86 0xc7e2a1859485f7) (w 0x62227cc54509f1 0x18244a7418982ee 0x165e30289b88b2b 0x1a7a452c6091149)) (q (w 0x11cc31d469f82d6 0x221e30388868c77 0x27e245cc60912cd 0x14f43c7494f8a86) (w 0x228631188a08f1f 0x1a0bbc1770a39 0x1a84003451d8d52 0x1e35380068d43)))) (q (q (q (w 0x2ca353c6c70165 0x1bcc0e640b38d92 0x1b1e37a81cc8d53 0x81a0e6c6f90399) (w 0x1c140bd42078dfe 0x1b2639c835482f7 0xd52379c73b06a9 0x1d041aa46f58e7e)) (q (w 0xd563a183548df3 0x179227cc78109f1 0x1efc2f246ff8f7a 0x18863e286208bcb) (w 0x1bfa353c7cf0d4d 0x1ed436146ff8f9e 0x17963e185e48d87 0x1b1236dc77d0db5))) (q (q (w 0x1c9c05946c58e4e 0x81e39382068167 0x1b22354c7c70d51 0x1f1c31046c98f8e) (w 0x1b963e486e48c43 0x1a82382c7c90ecd 0x1f2436346a18f92 0x1bce3e486f28d8f)) (q (w 0x1bb2373c7c10dcd 0x1f0439946ed8f82 0x13e63e084f88e4f 0x1a396c7a70e59) (w 0x1e9c0e640078f4e 0x1bd63d386f4839b 0x1cba35fc7710d7d 0x1dc439a472f8ee2))))) (q (q (q (q (w 0x1cd63b887488e67 0x147239cc7710ed5 0x1dc437c451d8ee2 0x1b8638c86e08df3) (w 0x1c4a378c7190de1 0xd7400a47138e32 0xbc6178801486bb 0x52176c2ed0029)) (q (w 0xbcc00a42ef85de 0xd661ac801485e7 0x521b1c3630029 0x210400a4719900e) (w 0x1cfe41680148e77 0x523a0c84d0029 0x211c00a4743909e 0x1d9e42180148e93))) (q (q (w 0x523b5c7f10029 0x208400a4771908a 0x563f480148efb 0xd92009c01306c9) (w 0x441b2400d801a 0x5f60be84f88023 0x10141f5830705e1 0xd96303848f080e)) (q (w 0x13e6121824112bd 0x3400880131095 0x3dc176478190e6 0x7cc32340f781fe) (w 0x17c43d3c57b01ff 0x181c203840506f6 0x190a206c48f081a 0x6ac29a47a78f4e)))) (q (q (q (w 0x143a3dec5990f6b 0xbea3dfc70d0f12 0xf7c4ae47c18e52 0x24ec12c47c387c2) (w 0x1aca3e2c9150e9e 0x188c33646b38d6a 0x8d411681d48d6b 0x1f2625289368f8f)) (q (w 0x1f3e1d583af06a9 0x10923f4c5550b7d 0x240c2e347f18be2 0x194426f480789c2) (w 0xfb44b846518b8a 0x1ee2410c6250992 0x1f1c3f5482d8dba 0x1ee4328484190e6))) (q (q (w 0x1c36646518efe 0x1e842b2400781e6 0x129426e46cd8df2 0x394203484388ce) (w 0x211e1be8646908b 0x23c2426c3211125 0x13243c0484f8932 0x160c2924893899e)) (q (w 0x4c39f48f189ee 0x171a481c00d0022 0x443a149378a16 0x2aa49dc879001a) (w 0x28524afc07d00d6 0xefc055496780c6 0x25c603e806b001a 0x13824dcc0810145)))))))) (q (q (q (q (q (q (q (w 0x42c47b49f7875e 0x151c31b887491ef 0x185c50348758a82 0x28562a3863493f3) (w 0x109a490c10b1241 0x186c31c4a25899e 0x257c4b3884a944f 0x414085884a9453)) (q (w 0x7f40ff86549457 0xba417283f6945b 0x1b243cf8562945f 0x1b243a24a318a82) (w 0xc9c21043b98772 0xbec35687308e8b 0x108a519c2e50046 0x256a51ac3e7085a))) (q (q (w 0xb3c35a4a378cea 0x28562a08a149473 0x289a51dc1db0c79 0x1042944a27852a) (w 0x7fc0fd8a1a947b 0xffc17b87c283ff 0x1492517ca2f07f2 0x28f251fc38b0722)) (q (w 0xda417d403f807e 0x290627b850c947b 0x290e2a385430ca5 0x291615a861f0cad) (w 0x194a523c3270a65 0x292625584df0712 0x1eea525c2b505b9 0x18da280c6330a02)))) (q (q (q (w 0xd41764633934a 0x31405883f8949b 0x28ee0ee8a3a8163 0x293e1f3842d11d1) (w 0x2922528c6db0229 0x4341374a538bb2 0x20d641a890294ab 0x2322481c61f0ca9)) (q (w 0x4c17748c98cea 0x1be43d0856094af 0xc7e3d5831e8f43 0x292a3d5c3a90695) (w 0x6c429a4a4b852a 0x443b34a598b3a 0x1d9e4308013001a 0xae2430c1671451))) (q (q (w 0x17bc33847178e2e 0x16042a889989453 0x291652289089333 0x296e351871f05b9) (w 0x288a352c6a50235 0x1e0252ec683057a 0x244c2864a5f8c4a 0x15741b486351227)) (q (w 0x10b41f3874494c3 0x298e2c086528e8b 0x14dc299821103a9 0x191c2b785ef0c4e) (w 0xf243c04a658c92 0x252c4c04a67877a 0x29a61c384dc9297 0x2592535c59d0a71))))) (q (q (q (q (w 0x17bc29a4a6d8c2e 0x20de41b82dc94df 0x29c625584a50df1 0x21e643c80131275) (w 0x24ee1f3842f080d 0x23ca472c8e509b9 0xec427048f38ce6 0x46c3bb84de94e7)) (q (w 0x10a42fa85368eef 0xc841948a5694eb 0x4c008874894af 0x231c1704a7790de) (w 0x1082463c29d0ab6 0xd2a53cc321099e 0xc4c1a44a7b80c6 0x153427e4a7d86ea))) (q (q (w 0xd2c016834289fb 0xc4e18983428a9b 0xfe253fc0d70811 0x16aa540c4dd11ba) (w 0x1ad44ad8a83842a 0x211e42388f2950b 0xbc2479c61711f5 0x233432948fb87de)) (q (w 0x167c41248cd89ba 0x15b424c88b0950f 0x1684168866a9513 0x2a3633d86129517) (w 0xb7a547c3990b59 0x28fc26f41ff83fe 0x9160218244947f 0x1492534ca6909c1)))) (q (q (q (w 0x28fc1c4c389070a 0x2a401380a6947f 0x2a4611082e0804f 0xffa549c5990a65) (w 0x14d254ac2f90192 0x2a5e32785330eaa 0x13c254cc29b0c6d 0x84c04b4a9b8776)) (q (w 0xac204bc15302a2 0x10220a8c5830c2e 0x19438c42b18c02 0x2a7e19389f2953b) (w 0x190a550c68b0c85 0x1f8c32c4aa38ace 0x283e0238a0e954b 0x2a9e3b988950829))) (q (q (w 0xa6c2a989130c79 0x2a9e55384dc9227 0x258e30b89630fb9 0x14c10885310369) (w 0x2aa644a888a8a63 0x171a555c0490e31 0x1941784aad876a 0x2ac64d484e0955f)) (q (w 0x2a9a559c4a111ed 0x66255ac9650bb6 0x1ca40cf4199860e 0x226431e4729937e) (w 0x162c30f89089133 0x104c32c8657071a 0x1c6230fc895116a 0x14d255bc0cf01b2)))))) (q (q (q (q (q (w 0x1d4255cc533083a 0x42438c4abb89f6 0xf9c2124abd8206 0x2b060698718957f) (w 0x66622081990809 0x149a561c1b313d9 0x12744604ac593d6 0x25dc26e48c18556)) (q (w 0x2b1e2c4865292ef 0x20ee20c883b0a49 0x2b2621b83270685 0x100a565c3e70805) (w 0x2792566c43d060a 0x1b4a4f2c8950fb6 0x24741fd4aa99552 0x2afe0878abe923b))) (q (q (w 0x143a567c1e70145 0x2b02568c4f70a7a 0xf8c55340e181c2 0xb82560c4690946) (w 0x13c251dc29d1476 0x115c1fc44f187a2 0x13ec2fd4457889e 0x29443874ad38bfe)) (q (w 0x100c019840694a3 0x96256bc60115ab 0x16843374ad99236 0x2b7610b815695b7) (w 0x38c56fc3070809 0x2b8e0b684ea95c3 0x14ca572c3d309d5 0x2ba62d18ae78646)))) (q (q (q (w 0x19ba575c5990cd1 0x1022576c59f0982 0x7bc0cb4aef860a 0x2bce193834895e3) (w 0x2bd62cf84d30cdd 0xc4a442c6071109 0x13ec2ca43138a9a 0x2be6182851695ef)) (q (w 0x109257dc6231515 0x108a57ec423073a 0x1c1c12c4aff885e 0x19cc35a4b018f76) (w 0x108402884229607 0x2c161bd857a80a3 0x1461f3842f00a1 0x184a583c23b0385))) (q (q (w 0x2c2e2198b098d1e 0x16fa027c04f0849 0x184a446c50d111a 0x5ac2764b0d8bfe) (w 0xba406583fa961f 0x97c28a4b1185ca 0x2c5626184e89627 0x19a63348a830cd9)) (q (w 0x2bba541c0c104b1 0x181c4274aef8c12 0x2c5e0af898e909f 0x2a8a58cc3bd0699) (w 0x10c447b4aa38c0a 0xf1c27548f7897e 0xf1c18083449637 0x2c7e1828404963b))))) (q (q (q (q (w 0x24c631789310021 0x174a590c3eb080d 0x2c74498420b8416 0x40603281010652) (w 0x2bba2e9c1f50af9 0x13ec28c493187d6 0x2c8e26184ea963b 0xfea506c6051419)) (q (w 0x181c4604ad995b2 0x2c9603683449183 0x2632593c16b09e5 0x5ac275498d853a) (w 0x2cae0f9857c9653 0x170a596c48508c5 0x233c32c4b2f8f66 0xf3c04180aa9663))) (q (q (w 0x2cce1de85d4879f 0x145a57dc67515f5 0xc8c1a54b3582fe 0x2b2e1828aca966f) (w 0x2ce61f684c90845 0x144a59dc27b1009 0x17ac2fa851915e2 0x2cfe1e8834c967b)) (q (w 0xb82068c0d11261 0x181c2014b418e4a 0x4a405f4b43891e 0xb3c13740bf87e2) (w 0x2d1614d82dc8253 0x2a1a5a3c06b0689 0x2a1e34083570782 0x4400680130e75)))) (q (q (q (w 0xcc447d485790ae 0x21b247dc4270846 0x8ac2e74b49862e 0x2d2e32489750b3a) (w 0xd341cf80490665 0x113c1aa40498686 0x166429c4b4d86e6 0x234e21f88d2969f)) (q (w 0x2d4623786171139 0x7ac5a9c035032d 0x190c2f785150ea2 0x2d563428567120e) (w 0x1494294820302f1 0x2d6627d88e296af 0x233250ec3bf1439 0xf1c0084b5b8c2e))) (q (q (w 0xb1c3ac4b5d8776 0x2d8614381d496bf 0x2d8e323864303e6 0x21be437800d14ed) (w 0x2b2a27cc4f904b1 0x3ec4864a778c12 0x62c11881c281f7 0xe942d5490d80d2)) (q (w 0xe1417e4acb842e 0x2516254894496cb 0x2d9e2f287df0cad 0x4525b4c3150831) (w 0x6c44fd4a5b94b6 0x23be477841493f7 0x1d625b5c5f50b29 0x13ec5234b6d8b32))))))) (q (q (q (q (q (q (w 0x287e50f8526948f 0x2dbe33885f10851 0x2dc630b84a90ca5 0x29aa459c46f1165) (w 0xc142054a6b834e 0x167c5994b738c12 0x1ffc13e87fc9667 0x1ffe1bb834c8ffb)) (q (w 0x2a5a5bac3770a25 0x111c3094b778b32 0xdfc0fa857a96f3 0x27de23689f696f7) (w 0x2df618a83a90685 0x1e625bfc31512dd 0x8a44f34b818d6e 0x2e0e1cb84f293cf))) (q (q (w 0x13ca5c2c36b08f9 0x25ba5c3c3d1087a 0x2e2652483850bb6 0x137a5c5c24b136d) (w 0x28244774b8d8752 0x11bc3594a098832 0x15b41e685d6971f 0x27ae4f589e8879b)) (q (w 0x2e460ba83d312bd 0x5f23f7cb3b0fdd 0xdfc2e9417d85d6 0xdfe300893a85d7) (w 0x1fba2e9c3e715fd 0x19d45b6493b9622 0x29de2168a7695ff 0x2b32068c44301a1)))) (q (q (q (w 0x15045a64acd8c12 0xd9621e83649623 0x211a478c53d11e1 0x10e408048478c46) (w 0xd861b08a868203 0x2982366c5410d99 0x17fc5aa4a6186d6 0x231e11188c6950f)) (q (w 0x1faa423c673108d 0x212a59dc81900ea 0xd525a6c81900ce 0x5025aac46708da) (w 0x2dee3248b6d96f6 0x1ca25c9c18704b5 0x246c12e47298ffa 0x119414883f91237))) (q (q (w 0x13ca322c6430c8a 0xf442774b9587a6 0x2e66167866c972f 0x13a2554caa90229) (w 0x10525cdc3d1087a 0xc5c4ae4b9d81da 0x1ff4445841301da 0x1bcc3b784b092bb)) (q (w 0x1dbe19b84068963 0x1d3c239837107ed 0x169429c4371912e 0x2e8632e85fa973f) (w 0x281a5d1c5a50ce1 0x152c4f7496d92da 0x2e0c276453b8a76 0x27be339895a8a97))))) (q (q (q (q (w 0x17125c1c4970c95 0x2b1a0fdc1fb0406 0x77436642038bb6 0x2a42366c5bf0b8a) (w 0x7c45b04a9182ba 0x240409c813b0426 0x241432c41f182a6 0x240619389f08427)) (q (w 0x194a482c307168d 0xbf24f8c61d095a 0x12bc4844ac78e6e 0x19325a3c7fd095a) (w 0x19dc51c464d8482 0x1e9c2ba864296c3 0x17a42fa840a974b 0x137c1b584dc974f))) (q (q (w 0x234634288d09753 0x253a33fc7fd0cfd 0x1ff44df494f8ffa 0x1a863fe86a0937f) (w 0x1ab23e1c7fd0f85 0x1ff438546ad8ffa 0x14763fe851c8e17 0x1bf237dc7fd0df5)) (q (w 0x1ff437b46fd8ffa 0x1aa63fe86a88def 0x732363c7fd0d8d 0x1ff451741cd8ffa) (w 0x1e3fe8006945f 0x2422522c7fd1489 0x1ff451949098ffa 0x187e3fe861e9467)))) (q (q (q (w 0xd5227cc7fd09f1 0x1bd43b447fd9752 0x1bea5c2cb851757 0x8844844bad8a3a) (w 0x13ec3da4baf8772 0xc9c13685388f6b 0x7942e84bb1949e 0x14f450f4bb383de)) (q (w 0x1aea5dac4f70b06 0x2e4c5dbc05d137e 0x2ee400d81769773 0x5e25dcc0cb1366) (w 0x19625ddc6f70dda 0x119c5404bbd895e 0x12a432c4bbf8946 0x3400887709783))) (q (q (w 0x17323b8c8650026 0xd522e6c56d0792 0x178429348658d5a 0xfbc08384229787) (w 0x24f62f9893c978b 0x2f1e0fa81f30281 0x11de364876508ed 0x95c12c802102ed)) (q (w 0x3c635080f08043 0x1d9625384a3134d 0x10125e4c2c70ce1 0x2f2e18380df0886) (w 0x2f364d3872705f9 0x24225e7c6171145 0x25ec3db4bd18ab6 0x25ee0608b728f6f)))))) (q (q (q (q (q (w 0x2c424cbc99704b1 0x1ab45634bd38d5a 0x9bc18a89c6958f 0x14545a98512938f) (w 0x2a0e2f18a8296a7 0xce01980b705dd 0x47406c80cf05dd 0x5741db416f82de)) (q (w 0x1bf25ebc16117ab 0x208a5ecc2930532 0x58416f4bdb88de 0x1864235863497bb) (w 0x27d616789f48c6b 0x2422027c053009d 0x9f440a45878b0e 0xfec17c895c902b))) (q (q (w 0x2f86234894e97bf 0x228a5f1c17f04b9 0x1f8450385c105aa 0x1f6c3ca88970f5a) (w 0x185c2c185530f22 0x239647282e097cb 0x19424acc95913d1 0x23e416d46518e4a)) (q (w 0x90412b4be7979e 0x2fae354879e97d3 0xfac12681031395 0x2fb625783549397) (w 0x22a2481c2b51205 0x80c20948a98862 0x2c40034203870a 0x2fc621e8ae497df)))) (q (q (q (w 0x137426f84690f9d 0x3b407786ac97e7 0x186c14b863697eb 0x2fe61d5890897ef) (w 0x137a5fdc61713d1 0x5845a24bfd8f9e 0x1bd43b4847a968b 0x2ffe21e84ea8deb)) (q (w 0x13ba600c36f0de9 0xdac2e34c0387a6 0x301e15982dc980b 0x1bea215c10d0855) (w 0xdc2604c2b7056a 0xb4202437187ba 0x25a607189689817 0x14aa02fc05f01f5))) (q (q (w 0x176429340fb833a 0x29ca295c58313d2 0x8142934a7388e2 0xea41a24c0d8402) (w 0x205640a8872981f 0x21ce1c883870b89 0x105a5b0c4c516c1 0x30465fa86ad0636)) (q (w 0x1eea609cc091779 0xe344754c1588a6 0xd1a60bc4af0826 0x1db423d4c1987a6) (w 0xd1c1e8844a8edb 0x5b42794c1b8692 0x307e1678afe983b 0x2d522afc55f0c6d))))) (q (q (q (q (w 0x18543294c2197ea 0x186c31b4c238c96 0x309e1b78728984b 0x1caa614c01d0e51) (w 0x105c08b838b003a 0x30b6091814e9857 0xdbc44584571855 0x115e1ee83f907f6)) (q (w 0x1ca20bdc51d02f5 0x30ae17380ef01da 0x30be14c818304b9 0x1eea2afc29d0abd) (w 0x114c4f882fd0a46 0x309217ec8b506a6 0x6cc29b4523852a 0x151c2a287ba9863))) (q (q (w 0xe141c685be8a8b 0xe3430e83549867 0x19621c6c6590cae 0x22402a4c358b16) (w 0x30e61c284de986f 0x11ec3b4872d033d 0x2054163472d86de 0x1da61b98564858f)) (q (w 0x30ee239846b134d 0x2fa261ec5670a2d 0x309c1fd4be9852e 0xdcc6024c2787f2) (w 0x21ce439844f0dea 0x1ba23ddc2510f75 0x144a0cfc19f0e5e 0x15d40cb46e98bde)))) (q (q (q (w 0xaf640a82bc8e5f 0x22820eac81503a9 0x205415f48a1902a 0x22e640a88b8857f) (w 0x25824bac81512e9 0x20541544961902a 0x1a7e40a869e8553 0x25aa412c8151049)) (q (w 0x2054006496b902a 0x1f1e40a87c6801b 0x4a008c8150021 0x20545324013902a) (w 0x25c640a897094cb 0x295a52ec81514b9 0x20540804a57902a 0x2d8e40a8b628203))) (q (q (w 0x2d2a5afc81516bd 0x20545ae4b4b902a 0x7c640a81f096bb 0x26725e4c8151791) (w 0x2bc0784815902a 0x15ac28b40af8fde 0xb1c51140f1831a 0x340098718933b)) (q (w 0x25ae545896a9447 0x2d5a545c2d115b5 0xa6c31e403f807e 0x301601e841695b7) (w 0x1bea61fc5dd04ad 0x18e2620c2930532 0x6ac2d54c3f987e 0x311627b85109887))))))))) (q (q (q (q (q (q (q (q (w 0x192c04080830af5 0xb445d14c478282 0x31262fb85369747 0x12c204bc121012d) (w 0x312e227846f08e6 0x5244ba82290145 0x52603e81390282 0x462626c08d0145)) (q (w 0x8cc0ea4c4f80b2 0x48c0ea4c518456 0x25d40a0813b0102 0xb2c16281d48277) (w 0x137c02b8c0e98a7 0x3340574c0f8236 0x33611f8128815f 0x152139c2731001))) (q (q (w 0x192a0d2c1a50122 0x58c4c74c55978e 0x7c609081f098af 0x309a62cc7610825) (w 0x17dc1374c5b804a 0x10406580ae98bb 0x317e10f82da815f 0x173e2cc82330b9d)) (q (w 0x5da511c0111445 0x21920bbc0250532 0x3d40f84c6185f2 0x31406486ac81eb) (w 0x7c62c58654818b 0x318e5ac85af0f69 0xb6a632cbf5082d 0xa3460486550b66)))) (q (q (q (w 0x319e30b829b0c6e 0x31a634583c109dd 0x31ae629899b03a9 0x54a516ca2d05b5) (w 0x31b6078812118a6 0x3152637c58b0b81 0x9bc1658c5312ea 0x31562f785e90bee)) (q (w 0x14d42d782cb15b9 0x8342e64add91c6 0x1ca2638c975079a 0x96c1b780250a06) (w 0x40c425472987f6 0xb345b14c738212 0x145c1758036859b 0x171201bc3090322))) (q (q (w 0x2b2c0aa4c759352 0x31e600b851c98ef 0x165a5ccc4a11731 0x9c44144597831a) (w 0x167429a4c7b84fa 0x31f624287808b3b 0x69c5d185a514dd 0x484048884a94df)) (q (w 0x1e0263fc15302ae 0xbdc37a4c818986 0x31a62618c688deb 0x1faa641c4cb0f01) (w 0x2a43f54c85844a 0x28062c18a00990f 0x274a644c57503a9 0x1c2c3b249a5934a))))) (q (q (q (q (w 0x323639287b89917 0x1702059c11f0165 0x1d6c6084c8f83b2 0xeac18b88ca9923) (w 0xc545ab4c93894e 0xea45aa83470de2 0xfec26f8a3f05ea 0x22543a787950ee6)) (q (w 0x187a378c75b0ebe 0x1d340c28a311812 0xbe41fd891f123a 0x1bc45a4895d0df2) (w 0xf745df84a908da 0x2f420c2c4f702c2 0x125400946f18ab2 0x4943c04a31890a))) (q (q (w 0x1fac59d8b069693 0x2d5e2cf8780960f 0x1e0426985a70ce1 0x1e9a5e8c5f9135a) (w 0x19f43094c95878e 0x326624b8b0e992f 0x196a47fc31b11fd 0x1d7c3b087950fc6)) (q (w 0xc5c257858f0826 0x326e2d187808cb7 0x145a63ec49518f9 0x1e0264ec5690602) (w 0x320a64fc4b70982 0x2d341a64c8389a6 0xfec12a85109943 0x328e3a787850dfe)))) (q (q (q (w 0x90c2578c111621 0x1d340c385011116 0xfec48f891d0eb6 0x13dc30b83dd1946) (w 0x1bc5a645018196 0x304418a80ad1836 0x1fe4424840f082e 0x9742858a98994b)) (q (w 0x1d6c35b8897194f 0x2fb2654c29b0ec6 0xbe4654888b194a 0x18ec235850105ea) (w 0xfd43fc80cb1046 0x31ec14d884907ba 0xf45e64ca58c2e 0x45c4458417095e))) (q (q (w 0x32ae1ee86d50eb6 0x245444b8ca70f89 0x208c31d846b1956 0xadc5164ca78196) (w 0x30bc0c384f9145b 0x1f743ab86b704ba 0x32946534cad8e3a 0x21241ee827b0ff2)) (q (w 0x329630b8c7b0536 0x329e1fd87c51959 0x1bc03a809705e5 0xd0c1a384e500ce) (w 0x257418a886b11c6 0xd541c184af0826 0xbd417c8ca917ea 0x18ec235816b194e)))))) (q (q (q (q (q (w 0x1fe4065882301de 0xf7465280eb04f6 0x21fc30b829b1092 0x21a463d83d10d02) (w 0x222c6198c4a812f 0x1c3444a87b3082e 0x12c2625c2590e0e 0x1ecc20b888b1866)) (q (w 0xf743e587d3112a 0x2a642ee8c4a9867 0x32c14d83dd1866 0x31ec411846b08e6) (w 0xd542c685c09867 0x60c27c8bf5043e 0x1c4435b87b3030e 0x163607787d70fa6))) (q (q (w 0x1c2c111821f0ded 0x160417c87b30b82 0x964338891d0e1a 0x30942ee86150bb2) (w 0xb3c262858d1532 0x11ac61980ed01de 0x1fe4065882308e6 0x212426b83dd04f6)) (q (w 0x193c2a98c7b0536 0x21a404b887b0d2a 0x31ba04bc2d310fa 0xc64209470d843e) (w 0x1c3427c8b471212 0x32aa18cc2590482 0x185c31d87c50a02 0x2fb2280c46b07ba)))) (q (q (q (w 0xf74655888b1822 0x309618a841297db 0xd241a683950665 0x1eec3a64c4b85ea) (w 0x20ea3ddc3fb123e 0x2fb241dc4af062e 0x9f404b4bed912a 0x242435b864c812f)) (q (w 0x196c0eb821f0fca 0xacc6298be7179e 0x11ac239829b07ba 0x5743f5465b9046) (w 0x86c11d89e118df 0x55c56586709957 0x6441848516995b 0x1544658cc73195f))) (q (q (w 0x30ce07588491866 0x32ac03781910385 0x1fe4075826d18e6 0x270c4254cb384f6) (w 0x31aa4e1c1a904d2 0x2d32115c22b0466 0x270c0e1833f18da 0x68c63549c38456)) (q (w 0x1bc18481c301e2 0x31aa078c22b1386 0x6440c68c5318fe 0x3c60b584e501e2) (w 0xc0464e81bf167d 0x13ac25c84c30f02 0xf440b58cb301e2 0xd1a078c2d30d2a))))) (q (q (q (q (w 0x13404980110602 0x31aa026c84b169a 0xe842bb833314de 0xc2465783470d3e) (w 0x55c026800900de 0xb3c0a98121024a 0x1e02026c4c502d6 0x1341dd822b878e)) (q (w 0x13140b58153024a 0x22ac12c404d859e 0x21ec619804c8667 0x1194078864f0d02) (w 0x9ec3fc80cb1046 0xa6c04b84d7081e 0x115a026cc7b10fa 0x1c3c44a86db1256))) (q (q (w 0x264454c40978e0e 0x145417a855107f6 0x1b5408b40f18a32 0x1396012801b0f8a) (w 0x2fec63384af0df1 0x1adc45a871d0fae 0x1f12455c707122a 0x30ec3c8870b004a)) (q (w 0x264620884af0a4a 0x2eea026c27d0099 0x9ec3fc49c3856e 0x31ec43e8bdb14df) (w 0x13613e804d10ce 0x1b4c3a7889517bd 0x61402b811b0daa 0x3bc1ee8bbf08da)))) (q (q (q (w 0x31ec06584a91552 0x2f7e5408b3f82c2 0x2422619c09704b1 0x11ac4844c678b12) (w 0x9dc41c4c6d88e6 0x136026827d18ff 0x13822b0cbeb0ac1 0x266a5f5c15f076a)) (q (w 0x9c63742c98592 0x5346398aa91956 0x314a013c4a101d6 0x7041378a170ae2) (w 0x6ac4718c1b0bee 0x2574209886b062a 0x329c17a8ca905f2 0x185c4248ca501de))) (q (q (w 0x12e43c0846b08e6 0x2e5c25080270986 0x208c23283d10222 0xf740b583f5081e) (w 0x31ec14d80cb10fe 0x15a40de8a16804f 0x1e040138869193a 0x5ac5cb84b90986)) (q (w 0x9e63d882308ca 0x1adc3d981830631 0x1f5c3e987111952 0xf742a98a070a02) (w 0x11cc30b80cb0536 0x2fb20a6c82308d6 0x90c54c87cb112e 0x25c65782590aa2))))))) (q (q (q (q (q (q (w 0x31cc00b814d10d2 0x32c14d884901d6 0x208c23584730c2e 0x13940a641bd98f6) (w 0x154c503858d0e22 0x11cc30b80cb0536 0x9ba0a6c82308d6 0x6ac63183198596)) (q (w 0x67447f870a8a03 0x196c41d826f1876 0x90c280886b0b06 0x964272823f0bc2) (w 0xa6c424809704ba 0x21fc63d88230196 0x1396434887b07ba 0x93407881911095))) (q (q (w 0x13ec280832b0bda 0x3c643f861716b2 0x26440ce8ac513d1 0x96411f85e104de) (w 0x160c32d88ab04ba 0x3b407780f110d6 0x32c14d884909ca 0x11ac23983dd0c2e)) (q (w 0x21ec63d887f1046 0x21ec0de814d10d2 0x31ec424887f004e 0x1e0431489f4804f) (w 0x5ac27783bb078e 0x9c4118465098a 0x29bc43e804d10ce 0x29bc5ed8c7b1072)))) (q (q (q (w 0x9e43e8c7b1072 0x1361fc88dd09b5 0x9a078c3c90bad 0x1a9416e402784ee) (w 0x9e13e8026829b 0x2c3a0dec44709e1 0x12a45ef44e5898a 0x58463d80cb07ba)) (q (w 0xc6c18b886489e3 0x196e1da85c48b1b 0x941fd47118f5a 0x1d3c12d8c271077) (w 0x89416f4865922a 0x11b439548ab82c6 0x21941fd83f90006 0x23c05448dd8e9e))) (q (q (w 0x96c14c818891ff 0x1bd41fc499184b2 0x318237ac74f07f6 0x236c455499b85ee) (w 0x2ff246dc3b502c6 0xa6416b86fd177e 0x12a44334ac587ba 0x18c441c86790d1a)) (q (w 0x1b7c05986a08cf3 0x1adc5c9805d0d7a 0xfec56c87570526 0xbdc17c873c8167) (w 0x45408b815d0166 0x2ce06586f50daa 0x17842ee87bb194d 0x1cf6121899b0dbf))))) (q (q (q (q (w 0xd5437b85550e19 0x1adc5c986ad0e16 0x2b643ab82990526 0x3b43ddc99b07f6) (w 0x1cf437a80b30f5e 0x32c013863107ba 0x301408b499b98f6 0x2f7e07786d50eb6)) (q (w 0x18c41ee899b0dea 0x29bc33c80cb1092 0x12bc345887b18f6 0x219c33b887f095a) (w 0x1b9435e4bed804e 0x57400d805d0312 0x1cb20c4c115022e 0x21941fd83f90006))) (q (q (w 0xa640c486d50e9e 0x25c1ee82591366 0x2d240a941898196 0xc241598a1d18e6) (w 0xd1c45185a90602 0x2d641e9886b13ce 0x57402b83150fd6 0x22d408a8117082e)) (q (w 0x1d5c3a686dd112a 0x16a60b5887b10fe 0xfec35ecc0107f1 0x1cb62ee85a90dcb) (w 0x212431883dd0312 0x29bc33c84a10196 0x12b4257868b18f6 0x9c433867710fe)))) (q (q (q (w 0x26d2602cbed10d2 0x279c63585750462 0x5ac3f58b3b07a6 0x306e28e8c08936b) (w 0x46c16f8c2780b6 0x5fc4da815d044a 0xa4414c86b71366 0x21241fd8ad90eae)) (q (w 0x5dc4d94ad98196 0x1af20bbc0cb04b2 0x2b640bb870f1256 0xf74432871d0daa) (w 0x128406588490c62 0x1a2c43d8c7b0cf2 0x19dc43f84ad095e 0x2fb4434802710ce))) (q (q (w 0x29bc60280ed01d6 0xf4c4f389748d7b 0x5743f58b3b136a 0x5ac0bf801b0236) (w 0x2b663a786e4936b 0x21ac2c185250f22 0x1af411f85e10a02 0xf7460280eb0822)) (q (w 0x29bc06588490c62 0x12bc345887b18f6 0x219c33b887f095a 0x1af65f68869004e) (w 0x12b435e8ad917bd 0x219c33b887f095e 0x32c424863107ba 0x1af663d8a6f004e)))))) (q (q (q (q (q (w 0x1a9c12c8293023d 0xfec17c86ad0486 0x2d5448a874f0dc2 0x212408a89bd0daa) (w 0x322a08fc1610196 0x1adc3ba8b9313ee 0x3082370c7570e9e 0xf741fd83f905f2)) (q (w 0x4a40d5886a97db 0x1b843ed823f117a 0x19c42c08bed0e9a 0x3ac0768411059e) (w 0x32c42483dd023e 0x128c2538c7b0942 0x188c33c8a6f02c2 0x12a443f867510f6))) (q (q (w 0x171a08fc0270d7a 0x142c4848c05843e 0x30bc12c89b30526 0x17a44034c618196) (w 0x7e410f88e312ea 0x105c484886b062a 0xfec63082411822 0x22543d9877f185e)) (q (w 0x13645aa89150e9e 0x1b4c36c86dd08da 0x3bc08a89bd0daa 0xf7408f80050002) (w 0x129c63d80cb1092 0x19e453781610946 0x21fc33a887b0c46 0x601386bd0952)))) (q (q (q (w 0x1b3408fc5811271 0x1b6423684d90f66 0x18c41ee8115137a 0x31ec25080cb1092) (w 0x29bc0b084a3094e 0x19d443d86230cf2 0x9c35e84a910fe 0x27243ab48078002)) (q (w 0x136438583f90036 0x46c4fb86cd0eca 0x237436a87750f5e 0x32c013863107ba) (w 0x1b3625184a718f6 0x16ac1cc839f0695 0x4a40dd81a30356 0x24e42c086cd047e))) (q (q (w 0x201c07580ed01de 0x188c33a887b0002 0x12a40b0844b10fe 0x128433c86bd09ae) (w 0x2124013840f07ea 0x304a000ca6f0222 0x300423d85890e72 0x9741db893688f7)) (q (w 0x302416b82d90e6a 0x11ec1a9861d0cae 0x1f8c61783fb05ee 0x57435b874f0f66) (w 0x1d8c3ad875f0ec2 0xf7444588c51552 0x31ec06580270c62 0x1bd43d787ba85b3))))) (q (q (q (q (w 0x2fd43b646798e7a 0xf741fd83f905f2 0xb542e246bd8196 0x1ecc12c8203177a) (w 0x1d4c35b8895116a 0xd3c35e87570e9a 0x3b407786790b12 0x9c31880cb05b2)) (q (w 0x81a101c3dd18f6 0x30241c781a1043e 0x30bc209895d0df6 0x147435b89570dd6) (w 0xbe43f287df0d42 0x177412086df0ca6 0x19e41a785890406 0x32c013863107ba))) (q (q (w 0xb6407780ed18f6 0x1ca46048b668343 0xbe428e83f9185e 0xbf4209420387f6) (w 0x1cdc1018707112a 0xfec1fc82f917ea 0x3bc07680cb07ba 0x306c32b42038c3a)) (q (w 0x1adc45a8c2f1726 0x32c10187570e9a 0x80e30e80ef01da 0x162c4938bd50425) (w 0x81e37d8c09043e 0x30bc0c185570f7d 0x2fd428e874b040e 0x178412086df05f2)))) (q (q (q (w 0x6841a983510406 0xf7416c80ed01de 0x265a0d0cc7b0196 0x300423d85890532) (w 0x1d3c3f183fb06de 0x231404b875b0ec2 0x80e06583dd1116 0x21ac48789c30a55)) (q (w 0x22d4209831516b2 0xa4c3a688950fb6 0x5dc12c83fb0532 0x21a463d80cb07ba) (w 0x20e4345887b0342 0x219c33b887f0d1a 0x3b44248001004e 0x21aa0bbca6f01de))) (q (q (w 0xc545ac8c01062e 0x24ac20983fb07f2 0xf74383870f112a 0x81e43480cb1092) (w 0x27a418b8ad90fb9 0x1774280886b12b2 0x3ac1038177047e 0x32c31883dd0406)) (q (w 0x21ec0d0886918f6 0x21fc34688390d16 0x401388670cee 0x21aa0bbc84914de) (w 0x27c44f485810f6a 0x2cec60c42d98c3a 0x30a408d815d0fd6 0xbd407680ef062a)))))))) (q (q (q (q (q (q (q (w 0x255c1fd84570826 0x1f743ef86dd0e9e 0x5dc1a882d90fca 0x20e443d81a110d2) (w 0x19dc346868b10fe 0x212401383dd10ce 0x463d8a6f0196 0x2e4c61084dc82ef)) (q (w 0x1d5c3a786b70eea 0xbf60b080cb17da 0x164c1a9c21d124d 0xa4c0bf86fb160e) (w 0x30bc12c89b31812 0xc54607438f8196 0x225436d877b10da 0x6ac1c787070e1e))) (q (q (w 0xbe428e8b3f10d6 0xf741fd83f905ea 0x103c26b844b0c62 0x3b443f83f50222) (w 0x19d455482fd01de 0x5dc0658161004e 0x31ec4248a6f0002 0x1dd461c886c871f)) (q (w 0xe3c3a6874f112a 0x2aa443f884905fa 0x58400080270cea 0x31ec53780cb02ee) (w 0x143c12882dc871f 0x1f742b187250f0a 0x314c4dd81d70fca 0x21ac0d5826f0566)))) (q (q (q (w 0xbe45fa87a309e2 0x8fc2f086df05ee 0x2aa407580ef071e 0xf7443d867510fe) (w 0x58442480270c62 0x29bc065800102ee 0x301437d438f98f6 0xfec28e82930a16)) (q (w 0x30bc5c982591366 0x1de435b874f0f66 0xeac26f877f0eea 0x58406583dd05fa) (w 0x257222bc0ef01da 0x24743ad81870aaa 0x32c1ee8ca3123e 0x6a40d5886b1896))) (q (q (w 0x17742f0826f0376 0x3bc1678457047e 0x16c434c8aa901d6 0xb4c0b08bbf071e) (w 0x31ec065884907ba 0x5dc26b844b0002 0xfd45378111081e 0x58455441bb98fe)) (q (w 0x31fc33cc0cb071f 0x15c18a87aa8d1b 0x1dd408d886d09be 0x1d343a786dd112a) (w 0x103c26b844b0eae 0xd2a35ec3f50222 0x137c02b83a9184a 0x1b7444a87750236))))) (q (q (q (q (w 0x112c3ab874d0e9e 0xfd4088840f09ae 0x30a2366c0cb07ba 0x137a36fc0ef01da) (w 0x22543bf841316fa 0x1b7c08d86d30dba 0x135c225884907ba 0xbd41fa8111081e)) (q (w 0x1b341fd83f906de 0x1b361ee80cb02c2 0x6ec63f868d8d1a 0x31ec537800102ee) (w 0x5de4ba8b7a8003 0x6ee2548a3910fd 0xd5237ac5790f01 0x89455647298706))) (q (q (w 0x16642e68c828e6b 0x1d622e6c62315d6 0x21ca39bc5a505a2 0x3bc08a89bd105a) (w 0x1fac4cd815d044a 0x2e5c277887b07a6 0xf7425084af095a 0x32c00088490c62)) (q (w 0x9c24b8c7b14de 0x245a39cc86702d6 0x2e5c25c878118e2 0x1d2e0b5849718d2) (w 0x1ce43a581a110f5 0x21240138b6110fe 0x6864338a6f0002 0x16241d588cf0ca5)))) (q (q (q (w 0x2efc22b85dd0e7a 0x12a455480ef07ba 0x75239cc0cb02c2 0x9bc2fb824b0b3a) (w 0x15bc5a5473d98a6 0x21ac0d5873d08ca 0x21ec35e84f107f2 0x12a455480eb0e72)) (q (w 0x2124013863107ba 0x58463d80cb0002 0x310a278ca6f0342 0x115c11f81290346) (w 0x3ac450856d10f6 0x134c641849f071e 0x28e4167866b0942 0x9c278887f0c46))) (q (q (w 0x29bc06580011092 0x1ee20d0c1a118f6 0x191c2e282911682 0x1e0443586250b06) (w 0xf1c0ae822516b2 0x1fac1d483390776 0x181464c8c0309de 0x1d2c43d816b092e)) (q (w 0x9ba19ccb6110fe 0x25d462981a31962 0x15cc324893d055e 0xce426184b90f02) (w 0x6844348a6f0002 0xce64338027092e 0x1d3c3e28c5b04b9 0xb8438e838f922a)))))) (q (q (q (q (q (w 0xc04374864289e3 0x6ea374c6050ae6 0x1b3433c41bb8942 0x68419c81bb0cf3) (w 0x31ec5378001004e 0x89463a8c568003 0xadc5624027876a 0x29ac4ba8a648343)) (q (w 0x1d843f189f08673 0x191a366c88b0406 0x25d4423475392ea 0x1db62d189ee8ebf) (w 0x16fe2df89a909bd 0x14923d5ca631571 0xe8c35a47b58bc2 0x97235ac6230cd6))) (q (q (w 0x9e440147bb8522 0x204a403c27d0f7f 0x166c29c482d84fa 0x22864db81d490e7) (w 0xfea467c1b10e79 0x9f440148dd8a12 0x5040a1813e923b 0x50e4d88116827f)) (q (w 0x65a48fc4490fd9 0x85c26a493783d6 0x144c3978518842f 0x65428c472f8c0a) (w 0x169429a41958612 0xc240c88b1c932f 0x1f6c45a852a9337 0x26a613b88188a57)))) (q (q (q (w 0x23c05249c9900e 0x9bc0d888a094c7 0x75410b85369143 0x85e12582650dc6) (w 0x972532c6b717c5 0xc8c43949b19362 0x1f14284825c90e7 0x14263b1875b0d6e)) (q (w 0x265a2e7c56f0b9d 0x25ca40ac1d5102a 0x272441c49738602 0x191a403c807132f) (w 0x314c45049c98916 0x29be2b781d49143 0x17bc3138a590c92 0x166c5734aad8c8e))) (q (q (w 0x2b9e5c581d495b3 0x2bae06581611501 0x9bc10882090ba9 0x2eb22eac1d518a6) (w 0x16845af4b078482 0x26ea59fc975055e 0x320c51c4b4191f2 0xcf40f285d69697)) (q (w 0xcf63a88b530a2a 0x1452506cb3f1419 0x192a5b3cb5303ca 0x288a5bdc6250916) (w 0x2bec26584d30ebe 0x1d7e2fe86851472 0x189c51183bd0ba9 0x15b42b785f30c4a))))) (q (q (q (q (w 0x9644e2888295f7 0xbf606583dd05fa 0xbe40c2850912b9 0x17742ea8ca70682) (w 0x2efc31882fd047e 0x58455480ef01d6 0x201c575846d0196 0x233c408418587ba)) (q (w 0xa444ba82a7030a 0x204c2b78afb0c8e 0x58455480eb100a 0x201c57584650196) (w 0x614408434187ba 0xa444ba82af14b2 0x190c32485ef0c4e 0x25fc57584650682))) (q (q (w 0x184c48f875f103a 0x204c40383dd081e 0x200434285fd100a 0x17f45bc4185901e) (w 0x25fc26e43418d0a 0xfe43a78a0d0eea 0xcf406581610bde 0x2a1c2328613123e)) (q (w 0xd0440681850ace 0x206440085fd0d0a 0x61640383dd081e 0x25d21a0c3bf0149) (w 0x1eaa2eacb5f0b4a 0x17523afc5ef0c2a 0x2b422eac647055e 0x12843b647ab93fe)))) (q (q (q (w 0x122c24f8a811446 0x17f431185d508ca 0x9bc18a8c488bab 0x142462981b112de) (w 0xf7414882af12ea 0x2fb41d584de8edb 0x1f743f1874f0ef6 0x3ac3b686470ebe)) (q (w 0x1ce45408aa908ca 0x5842ea881d12fe 0xf7420789cf0fda 0x201c40288130bfa) (w 0x115c10880cc8bab 0x1d6455485ab01d6 0x28e416784a109a6 0x201c402881302c2))) (q (q (w 0x207440b88110a7a 0x115e13f87ec819b 0x205c40785d5019a 0x33439c8456819b) (w 0x204c2ea88110a7a 0x205c403880f100a 0x16ae2508a38819b 0x124c2a584b91445)) (q (w 0x111c24b816b1932 0x17561dd8b148927 0x33606684931019 0x334249c0cb08ad) (w 0x20453140cd830a 0x59c54781d50b5a 0x314c2fb8216919f 0x27161d684de842f))))))) (q (q (q (q (q (q (w 0x2dc092897101d1 0x15e40f481f5027a 0x85c45040b782ce 0x59c623864b016e) (w 0x273e35b8c2e816f 0x30224ffc58b18cd 0x137c493877f139e 0x14745aa87cf0b12)) (q (w 0xf745df8aeb17ea 0x58455480ed01de 0xb8415a81a0939f 0x1d3c392877517ba) (w 0x273c17c83fb0eae 0x1d7a0d0c16107ba 0x1f9c3b980b7116a 0x6842de822509be))) (q (q (w 0x119407588110eda 0x1ce45758aa90a7a 0xf741fa811102c2 0x205c40288130bfa) (w 0x2034207897f101e 0x124c22b881d100e 0x61406686870ce6 0xde459a8644816f)) (q (w 0x2422066c6e90ae6 0x4460ea838303f2 0xb8417287c50e39 0x189c64444f189e2) (w 0x3bc07684f08c8b 0x2b9a278c3dd13c2 0x1ce6325857518a6 0x2c0c35a84cb1445)))) (q (q (q (w 0x17f42328ba5058e 0x2baa35ac6730c46 0x32c06686b50b56 0x184c5bc891f101a) (w 0xf7440e86230ce6 0x2dc40385fd030a 0xb9c4ca893a819b 0x44451145ab87ba)) (q (w 0x192431286270aea 0xa4414c82930c8e 0xad45fc41119026 0x1c743ba82dd09be) (w 0x13c41c7821f0446 0x3bc07686e90222 0x2aa45df846508da 0x13fc1ee816115d6))) (q (q (w 0x204c2d588070952 0x4462fe881708ae 0x105422a86a70eb5 0x90c07688c50406) (w 0x90c0768c328407 0x61408889d688ab 0x124c06680b70bfa 0x1de43b48b2e8223)) (q (w 0x2efc540879f0f9e 0xb5c35486fd158a 0x12a431883dd056e 0x201c14982990b56) (w 0x46c36f83fa8d4f 0x2aa41ee86d30e9a 0x26ec14c88e68d6b 0x1a9a30fc8b50c3e))))) (q (q (q (q (w 0x16ac14c82d518ce 0x1a9e40382b7056a 0x88c3ba86fd17f9 0xadc35384f1071e) (w 0x3b435a861f056a 0x2efc554846d01de 0x201c1ee816115d6 0x115c2d5c5ab0952)) (q (w 0x187e27f8813102e 0x201c31883dd0405 0x1a1c30f880c8407 0x2dc06681110926) (w 0x242205bc801030a 0x191432440cd8482 0xc62088c9750c8e 0x87c62041858362))) (q (q (w 0x187e2d289fa8633 0x1e04125812b051d 0x15d42b981d5058e 0x188c30f89750c96) (w 0x168c49c412b8c0a 0x122c24f87811906 0x16142c345758c46 0xf2c04183808b0f)) (q (w 0x19162b98301093e 0x23d2353cb6110cd 0x48407446b582c6 0x1454532875681d3) (w 0x1814232863f07f2 0x1d7e5a088e68dbf 0xfca3b6c0b71031 0x25e414780bd08c2)))) (q (q (q (w 0x17f4423428f8496 0x1e7e218890088c3 0x2de21e6c68b0799 0x1a3c0de48478bfe) (w 0x6563058194837b 0x2f923e1c2e90f85 0xb9c56348f58a7a 0xde03780369203)) (q (w 0x44248fc675167d 0xb9439541118c0a 0x24ee1738bcc8e57 0x1632378c5410de1) (w 0x150c2c3458d85ce 0x26561f18bbe8b0f 0xe323d5c53d0f55 0x17cc5e8438d85ce))) (q (q (w 0xcf62ff833c939f 0x19fa39cc6050e71 0x33c07a467f9486 0x3d6521838c819f) (w 0x1ce21c6c2d1139d 0x59c0a4473992ea 0x25761ee895c8293 0x2de205bc275016d)) (q (w 0xd0a4e7c5fd0d0e 0x9cc3f649d7862a 0x1d3c39583fa84e7 0x283636a846d002e) (w 0x2ee205bc27d016d 0x22d408d86530bba 0x1dfc3b986dd0d6e 0x88c2de85b509be)))))) (q (q (q (q (q (w 0x3b42d581a1044a 0x201c0b08aa901de 0x189c53741a18952 0x16ae4ba86470c92) (w 0x25742ee82f9194d 0x11b44ca850905fa 0x2aa407783dd15d6 0x75217ec4a902c2)) (q (w 0x1ce42f786270b2e 0x219446e825a8b2f 0x1d8c3ad86b70e9e 0x219619283468b6b) (w 0x190a4aecc971039 0xf242b6804906f2 0x17341678b4b0eb2 0x2dc20786230cea))) (q (q (w 0x30243f189ba8093 0xa642e6c7610b6a 0x1e7429f82fd1106 0x2fb417c8bf50a3a) (w 0x3b407783fb0d1a 0x21fc2548aa90d7a 0x21241ee85b10092 0x58405b88710002)) (q (w 0x14f433c4049900e 0x25d45af85a510d6 0x1194321864703e6 0x41ee81bb15d6) (w 0x188c40380b710e2 0x4a411f86e08cf3 0x3ac07680ef17da 0x87c2e146e1894e)))) (q (q (q (w 0x11b426c87b31212 0x1b8408a89bd0db2 0x128425389390b02 0xa640b0899507ba) (w 0x1bd440a47598526 0x17e41258ae9135a 0x2aa237ac5750bee 0x31cc4cd88690eb2)) (q (w 0x154437a812901d6 0x188c0b085750c96 0x212400081a110fe 0x201c14888710356) (w 0x169c3c04575816e 0x49432587390ae6 0xb3c0ab81590262 0x26f251cc6231272))) (q (q (w 0x3ac6398115141a 0x129c49c8acb1472 0x14f4434868d0942 0xf74148857510d6) (w 0x21fc3118161132a 0x21c442480010342 0x15d605b880710f6 0x3ac32586f50251)) (q (w 0xf745758aa908ca 0x201c0d5862302c2 0x193437e46f5816e 0x2d54111821f122a) (w 0x4544de89e10daa 0x5841ee84a70dc2 0x4a42fb88148dc3 0x1bd407582a7055e))))) (q (q (q (q (w 0x21fc0b086e11552 0x6ac42480010342 0xa9e05b880710e2 0x13ec19186df0255) (w 0xf74153886916b2 0x40d0887f0cf2 0x2dc40388711092 0x28c03e8c728257)) (q (w 0x1fac565816702ae 0x86c11289391676 0x14f434684f10942 0xb3c2ba812b10d6) (w 0x21ec0d0887f0c46 0x58400088490092 0x12605b880710e2 0x1b1c3b082b71549))) (q (q (w 0x1e6c2c084a910da 0x14fc29a887f062a 0x147c0d587bd11c6 0x1732051c5b110e2) (w 0x2fb417c88830a3a 0x2aa41fd80ed01de 0x21241ee84a90d7a 0x4ae0b088710002)) (q (w 0x21fc33a89171695 0xa4c051886b0256 0x21c400082910532 0x21fa051c0b7100e) (w 0x4ae3de88e316fe 0xc542eb81c10695 0x2d2c20983c90ada 0xbf443f86750376)))) (q (q (q (w 0x28c284812b10d6 0x21c4000884907ba 0x181443485e9100e 0xfea051c0b70092) (w 0x1b843a787590a0a 0x3ac08a8aa90daa 0x21fc43581ab0252 0x28c43d81a10a7a)) (q (w 0x584000884907ba 0x17b42f3880710e2 0x2dc024860510d2 0x103c1fa88670896) (w 0x1d2a024c0b70ff2 0x20a43b680490d16 0x6ac56e40a3816e 0x4f403780e88343))) (q (q (w 0x7a40f781f50386 0x17dc62a8b831142 0x125c0d581a10bde 0x187423d40e982d6) (w 0x1f8c1fd865705ee 0xb5c3ad87610e9e 0xf74554888b118a 0x61411f85b4827b)) (q (w 0x14d418a85ad0826 0x7060d583dd11c6 0x17dc5c185791141 0x130c3c081c10bde) (w 0x3b407780e90972 0x21241fa813d01d6 0x12426b88710002 0x18c4051887b0eda)))))))))) (q (q (q (w 0x201c14c829110fe 0x70605b88290ff2 0x2cc0fac2431201 0x5c44a8bdf082e) (w 0x3ac639874d0e9e 0x12b425780e90dca 0xfd414881c10942 0x135c438884907ba)) (q (w 0x147c051876d0092 0x20a4403887f0c62 0x1f12059c0b70ff2 0x196448087dd05f2) (w 0x9bc2d682b30706 0x14e42fb8581030a 0x3b4077831511c6 0xf74445841301d6))) (q (q (w 0x6120e0c1ab0a3e 0x3a40d089750bee 0x3a625083f502d6 0x1adc5ef81f504b1) (w 0x5c37287570e9e 0x3a40758c73082e 0x14240e084ad095e 0x442483dd0166)) (w 0x1db402484d710e2 0x21fc31880a30a3e 0x2dc3fc8829100e 0x167))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74959636293042663605313601),(3,3173137230899041058820),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(16,6247229765882061438279230744051718),(19,34156213156237184156049425),(25,896324638145159302),(27,9298240002965606924421),(31,108209708009455645025157143),(36,626465365959984930224389660692),(38,29319919527918515348176916),(39,972895731106242695),(40,1121518367436087431),(47,972861642084851847),(75,6267527041043050268294787979460628),(81,76473450232000324953612308),(87,382845004546236437),(88,12544200348019135275027),(89,42208120919985364116173921014063472660),(91,139104931733589),(95,986386184996552851),(98,15089819494548301324294),(102,2150158270771006118239079124811820),(103,999920074293977235),(104,125908376821907),(112,99517077823622),(120,1153054011597365424),(122,123324527485173324740878398),(123,108312164229252),(125,13208620918393929523270),(127,77380587633871627382128813),(128,1031448024155627655),(136,1153060608197492910),(143,140204511576175),(148,140199679279254),(149,6937198175554660879056202522878034),(157,9335043388883304874129),(158,6378295565507459441013260836417784321324347240772804771233812),(159,990895282249171084),(161,1391626030229389320),(164,626464157034160845534719443077),(166,19647332235236435579535368),(168,314474553079800153585719427120),(183,65289336752464527927345286),(187,633901773527669423097234325652),(188,161631296610310),(189,19949416080169151068422148),(190,218259904036963),(194,127005539819670),(196,92797499514379625013757172203841589557041745344249862),(202,125909249466501),(204,75263749797764388233715860),(207,1319609671501783044),(210,7305698876042572267655),(221,9445872512790967345239),(222,1121528813467713696),(230,1806001728584532012),(234,12483674284),(248,14093884496544566591535),(253,13577312602188096593959),(255,7261894951168312449307894763348000),(257,189328678022678554512197737036796306098959191640277011),(259,28228015893409165627750316270792472849388568748057),(261,77380144857966262831538351),(263,113260906021007),(265,314470926191642825358326612016),(267,628943363688161138243565518998),(277,1117016417277452494),(290,1468220762757849127),(313,11274715160),(324,9298023808193998979227),(325,1099002567986733211),(326,14020088513050473570349),(327,619043772456578838027178574011),(340,12953559214),(344,9187451443338951557268),(350,140200686117036),(351,12953575596),(352,1720444882952806462),(355,17114325164),(356,1148539963320828054),(358,77380661434362020107092159),(364,7748494556071662395017915429249111),(373,138554573168781),(374,108311694327940),(375,109411205955716),(376,116008275722372),(377,124804368744580),(381,1459212463857246212),(393,8412688191693260423366),(396,122105677222655503727239217),(398,13503584177088541343790),(399,15053047628335000698926),(409,846844077627690166491336065044),(412,633901773675301928532467826857),(414,5192913425520880274340168823373992),(416,7637672702180257267848),(425,314470018906806646047871598609),(426,15053020595190753755202),(428,112709740839044),(430,113809252466820),(432,9408974517204422500559),(433,120406322233476),(434,1139534415078260870),(440,15385147574503235821645),(442,118761014739080),(447,1121517267924459668),(452,13208337187768711651407),(454,9408956491259429937327),(455,69288037731723697135210547218877661190),(476,277330608654923736974124138512),(486,1139543211977056432),(487,8892253978219376681096),(491,72846082459336082153635976),(505,981902380739747986),(514,990910679573102740),(518,633901773527669425848832401556),(526,1121523314164293729),(533,123709958054101),(541,1121515615502409814),(554,17614299400537759427581279822292353043),(555,16711483416),(557,9003029042996780351666),(559,9371954918370892693659),(560,1148557009912176828),(571,262472305979671137239970709570),(585,1121488671896674325),(600,311992929976338370547801489474),(601,311992929939422362203222278210),(618,628941247698974383220416757902),(626,1153061707440685272),(636,51177427936563469212387987540404125700),(638,15436906723),(640,76775645023141753129345174),(644,103669263303120226372460564),(651,129757741613220),(654,1823994134176776196),(657,1711436585125814331),(661,124826276857169123925016614),(663,140754200461525),(664,131404995559591),(669,77077544414117043620905126),(674,227056332455986),(676,1135037413527748780),(677,9445746396616225054880),(678,118761216065669),(679,1144052860663316666),(687,14020088513049668362285),(688,277331515939669825596911108140),(689,13429788193594314162220),(690,13429788191944442740780),(701,1080994217999302828),(702,1135039063399170220),(703,1144045712428294318),(707,279808000370424893023302664236),(710,262474421489161483201370275844),(714,125909249728676),(715,1139536614571491497),(718,1085494518957334694),(724,2090514005761955791852347944846721917698658661617750949908),(725,9445872510601608790190),(726,1144046262788145326),(727,1144046262788087982),(733,96718235024267886302036000),(735,279807698323500492044639010848),(743,77380661434357071431966889),(745,1121518367436087446),(746,1153045214430691535),(754,1896082519909613618),(783,140203236565167),(784,14352134411077055889466),(789,140204578291884),(791,123709488226454),(793,940942028867007175288410374204),(794,1711436585126027349),(797,309521885785468468857410125844),(802,139103590523025),(804,1153060608667254972),(806,11363577188362718978073),(808,6510967953698156456450646360850464),(813,111225344864159682556985361),(820,77380661420845722727334094),(831,7748194942241286616875219410231340),(846,1544752266052026376),(847,1013422079700615318),(848,1769950938648330244),(849,3449113),(850,1445673074249859080),(851,140204713115744),(852,1751958533056086060),(853,3318039),(854,1842008532686258180),(855,7748447747163028619411),(856,15385147558008749203476),(857,4612100396326377136148),(858,29319919473864323226796049),(859,3547445),(860,1445673074249875476),(863,3318025),(865,3481873),(866,3547409),(867,1769972931565568044),(868,14352044320389790793794),(869,990910679573176468),(870,778600532898904403342273121190626084319379590086060613654),(871,16980549716),(872,3350807),(875,1261089811427696662),(877,3514649),(878,3547417),(881,130857387319462),(882,56494705102122083274512523221138948116),(883,3252517),(884,1153060608197492941),(886,3252519),(888,309519165997544756919495245870),(889,14499618272979467206722),(891,1783483730447679532),(892,14942340130748496445506),(893,1819512527466643500),(894,1842030525603495980),(895,1878068121400131634),(898,3219805),(900,13023964316573926596628),(901,1787965337157812228),(902,111225861386506744799698991),(904,124523528879920603478753297),(905,3350845),(907,1801509124409081902),(908,92368775725188),(914,3547457),(915,3252551),(916,15053475467550016503874),(917,32040223973969267557703684),(918,470635144080125657196619716332328952878093115061644975625209756980074920859058196),(919,76473007717332334281031812),(921,3318087),(922,111225344855152483302383633),(923,1153061709319823535),(924,1139548160047939758),(925,954843394345042004),(926,1085494515333382294),(927,864771401797632064),(928,1134987379439861884),(929,1143994578694602878),(930,127008492937429),(932,1080944183911415920),(935,3416405),(936,1121526064957112516),(937,9445872513900345000110),(938,1121523314164293758),(942,38388006895679902000398401),(943,6510967947954319809606425690505236),(944,3514711),(946,119687567288493311217205314),(947,981902380337037398),(948,13429788191944442880044),(949,684627416702812184),(950,1139509673046237269),(951,73752592523266994566897812),(952,1008926177124515936),(955,29319919473846178935898120),(957,3514721),(958,810728206269186100),(960,136354073264332),(962,3416421),(963,3449189),(964,3481957),(967,309521886228302928163606331430),(969,3449191),(970,3481959),(975,127008694296791),(976,2271899778577775274351287710793772),(978,2271904730338006202848682145497134),(979,633901773896676373164203933900),(981,34156213174254881670037540),(985,3481969),(986,13208364209916567142451),(987,1661881595122647120),(989,1387212592636002324),(991,16711483456),(992,1747442840008957956),(993,32039670540121858879045636),(994,15384967400829514850324),(995,106115355779217),(996,1720444883154198590),(998,1873533183275270176),(999,123314603042287727034376258),(1004,3137877),(1005,3383655),(1012,111225344864159682825683021),(1015,548888),(1016,1130522268155822230),(1022,8276094660117651752209828521984032),(1023,1067471872701530248),(1027,64),(1034,9408879933363091505321),(1039,9003029041897000100018),(1040,16980336855),(1041,4612100396326712680473),(1042,77380550699847784177729740),(1043,1544788004811014176),(1045,1878034033519509524),(1046,2039915),(1047,119309897203776),(1049,12544200349122673680409),(1050,981897982156210240),(1051,37783433354935644885319712),(1053,12544168821173281521669),(1056,1116998822943662096),(1057,12987079838376621940768),(1058,9003002018649834406069),(1059,140754200338657),(1061,136349240836228),(1062,1148536666665402575),(1063,1139529467276443853),(1067,981901280825409620),(1072,1117007068609527953),(1074,936862535100989575),(1079,1080983771162443888),(1081,132506654990502),(1082,208924121587772),(1084,1144034165945630846),(1088,136903761657952),(1089,12618036870511105556559),(1090,1139548160517644476),(1091,1139548160517644349),(1092,1720444885033271358),(1093,1540282755446382614),(1094,279807698323500494243930701892),(1095,1265563178176659478),(1096,28412966809682178847457288),(1097,136354408882380),(1098,3383639),(1099,3416445),(1100,37782916796576829731733536),(1101,37783433354953239219109968),(1102,37783433354953239219109920),(1103,37783433323428041827393568),(1105,14093884496544566927422),(1106,1031448573777313925),(1107,1265563178176757782),(1108,1013430876867526816),(1109,11806425167262682431505),(1110,7674638263316085088398),(1111,1148557009912430812),(1112,9445881522748330311893),(1113,12544348973408069525524),(1114,3383679),(1115,3137917),(1116,76171182104325592368906373),(1117,309521886228302930912586989648),(1118,13208364209916567396422),(1119,14563311640),(1120,140204712829121),(1121,9445746394416664912032),(1122,3468402264857574031380),(1123,4612194975767178092576),(1124,9408979022454189686972),(1125,29319919505397767626555414),(1126,38387896273767753061204000),(1127,76775645059146910379679880),(1128,139104932995288),(1129,140754200305877),(1130,3121461),(1131,1855536379099480096),(1132,1932097572764778528),(1133,4169401061503622692881),(1134,102762568938409255967694868),(1135,1860038328989663302),(1136,3137845),(1137,127008761233577),(1138,29319919527907518755242016),(1139,19647332235247982129446932),(1140,1040450275608510614),(1141,1720444885033402462),(1142,3449173),(1143,115465033918161135642271766),(1144,13208440776058035019846),(1145,314474553079777614144353992736),(1146,108505778346419773397311553),(1147,15101255815),(1148,3137857),(1149,8523395679932774531204),(1150,38387896273750158727315488),(1151,7674777876553801015432),(1153,1720444884026400827),(1154,7969952820925654245509),(1155,9445872508951536042172),(1156,262470492037476332793191841836),(1157,118210855846020),(1158,779215655408902277),(1159,14093884491596093440062),(1160,1139529467276443796),(1161,2535581006341135292622127065735221),(1162,3416373),(1163,1153060609002676412),(1164,18135842874288826065534996),(1165,1535760461839237140),(1166,16711680064),(1167,140204713058493),(1168,118761685926023),(1169,945853788350218387),(1170,14295416979),(1171,38387453479834795660148768),(1172,38388006967746293205270608),(1173,3514709),(1174,972895730301034646),(1175,1153060607593250925),(1176,1031443076219043987),(1177,92369245610068),(1178,1013428677844189334),(1179,851279296895164548),(1180,140204511707358),(1181,32040297760945562395926534),(1182,1153060608667254963),(1183,1126021967399051411),(1184,97020982920441166886633492),(1185,9445872508950126370985),(1186,115465033918153988346724374),(1187,118761551667348),(1188,10330415389651463372805),(1189,38388006873149807692054560),(1190,990895282853150867),(1191,314470321470415540720478142508),(1192,9003029041896664555698),(1193,999890936833163406),(1194,172882053839387668386208036979474164097087),(1195,3449175),(1196,314473646385412919117069566022),(1197,1153061709319880926),(1198,9187577550725990121598),(1199,936845490254913669),(1200,76171329727819428086251716),(1201,1724948484660625468),(1202,37783433305411993916112928),(1203,936845490254913671),(1204,1031445275444158597),(1205,9445881521099398430892),(1206,7708197100478707265419444872511524),(1207,12618144956902162448454),(1208,8043699247229109936261),(1209,1139544861513105613),(1210,16980091054),(1211,38387896215219308503482400),(1212,1126034062429536443),(1213,1031445275242807317),(1214,9335151503865624019122),(1215,1144031964371361887),(1216,1711437685778513980),(1217,1387199398496583700),(1218,17181909205),(1219,1085498366040080493),(1220,37783433354935644281241632),(1221,1153058410180444244),(1222,14020088513050473668653),(1223,12987016787982039646225),(1224,762659319474267695125717221380),(1225,1441249191900200992),(1227,2031680),(1228,1153054003207970897),(1229,1099005318040723589),(1230,1153061708514443436),(1231,990895284665188492),(1232,58035080926042198874169369),(1233,37783433354950489835978772),(1234,7708197100478707265419444872773700),(1235,14610298737421724516418),(1236,2031809),(1237,1126021967399051474),(1238,140202498285778),(1239,1261083214357930004),(1240,1265544484197007380),(1241,11363577184513824161817),(1242,25579100035156576893434045095144673835824586063877),(1243,1126004373065261234),(1244,6494033124651959435400),(1245,1720444882952634419),(1247,1751936540138848260),(1248,1126034062429560979),(1249,314468808911066865745063632902),(1250,12986944728737727643665),(1251,103370500236973927715029079),(1252,9445872513900344991932),(1253,1745043),(1254,16711581748),(1255,16980582625),(1256,990912327162527892),(1257,14020088513050473963612),(1258,534852968419571580972435554436),(1259,118761216049223),(1260,13134568226422339821604),(1261,13208364209916567248966),(1262,990910679572709445),(1263,1715922041267961924),(1264,19647258394216945212899348),(1265,1441240395807178812),(1266,124825649627337670324174870),(1267,7674633757517434462344),(1268,14093884496544566927454),(1269,13245334269153927553118),(1270,127008962560166),(1271,1148557009912447198),(1272,1720444884026613847),(1273,118761685827731),(1274,140754603163873),(1275,12987016787981436035104),(1276,14020097521898996146236),(1277,130857387729071),(1278,279807698323500495343442067494),(1279,2576145827664243249198766473297964),(1280,108203546882508916916019270),(1281,9445746396616225038496),(1282,9445746396066469306528),(1283,14020088513050473963580),(1284,7748727289405614060789395989651478),(1285,1540347076876484630),(1287,127008760733831),(1288,1153061708313157822),(1289,8191210148874247389329),(1290,208915598762076),(1291,1153054011597529264),(1292,1445725306757038142),(1293,13208364209916567396390),(1294,1071978770998018193),(1295,314470019275912684102266372134),(1296,1099010815599329485),(1297,119860593524904),(1298,972895730905170070),(1299,1711436584052072507),(1300,1148548762098712766),(1301,136353871487108),(1302,115464222261428487545389103),(1303,6896281739058667973788143892611076),(1304,123709890871443),(1305,3099395315889445421062),(1306,122060220833942),(1307,1148557009375576286),(1309,114859759342597481028755488),(1310,1459212464192790532),(1311,886471457437845056170932953120),(1312,13134568226422474448964),(1313,210015244607582),(1314,519972560299795235629690440237428496515116),(1315,130857387729111),(1316,115465402853049207104331808),(1317,11806488233050628382752),(1318,108312969494662),(1319,127008023158934),(1320,1391629878721429524),(1321,115465402853036562720612384),(1322,118210252128422),(1323,981902929958592644),(1324,132506655146159),(1325,19647332235236435579551764),(1326,1148550411030372524),(1327,1139548711078707404),(1328,37783433336941040001228877),(1331,136355616866513),(1332,1585320401323024416),(1333,1085494517078286505),(1334,38388006895683750760775712),(1336,122408425186410819356295234),(1337,12987070831176427241489),(1338,8523395679381877997718),(1339,125908847091925),(1340,118761685926095),(1341,972891882010058887),(1342,8412688191692588777604),(1343,73752444949314404689027219),(1345,1387190604416909365),(1346,77380661434356521609445582),(1347,76473745654667421699965096),(1348,9445881522748665798861),(1349,1153061708514443439),(1350,1148554810553671896),(1351,1144046262788169902),(1352,11806208974138261053457),(1353,1148550411634622662),(1354,12544240884268098854917),(1355,1148554810150936802),(1356,14020088513050138124341),(1357,9445746397715736682656),(1358,756688859836784772),(1359,127008090284179),(1360,76473782561672966145056988),(1361,9445872513900143747292),(1363,29319919527919614859411478),(1365,896308694622478468),(1366,77380587606848379947811004),(1367,950343643813716100),(1368,1661881594988331040),(1369,118761685311583),(1370,309514329740872988338164072470),(1371,92369245610118),(1372,1121527164602957921),(1373,1121526065091354820),(1374,11275526276),(1375,972895731307823239),(1376,4612122917624860639254),(1377,127008962560135),(1380,1121523315238371524),(1381,131957436235919),(1382,1031448024491663570),(1383,57128128270896396512624776),(1384,13134590746619634556964),(1385,9224493560170953719986),(1386,9003002018649834406021),(1387,9187469459386929922181),(1388,132506655146191),(1389,14020088505352482988085),(1391,990910679572709509),(1392,120960776315013),(1393,8302034753247350751377),(1394,8302034753247350358161),(1396,140203236540623),(1398,9445881516150522241214),(1399,1031443076219551892),(1400,1067452079008948356),(1401,1040450275608395912),(1402,1153061708514320574),(1403,127008962683044),(1404,129757741752484),(1406,972895731106570390),(1407,1148557009375518910),(1408,36875853429412795251048468),(1409,1148557009912316094),(1410,1080994217999245484),(1411,2150098842092411620113823582699524),(1412,1121530463808921816),(1413,1121530463808921815),(1414,140754200338648),(1415,1153045214564942040),(1416,15053034108739421585474),(1417,9003074083391570157749),(1419,12987016787982039588881),(1420,1085486271345229960),(1421,8302034753247350726816),(1422,1099005318040944804),(1423,1031445275444158612),(1424,9003002018649833898131),(1425,8302025743848535875744),(1426,7969930297429825101957),(1427,1153045214430691536),(1428,1013431976714764496),(1429,1135039063399170237),(1430,9224385468831423414426),(1432,38387453493361538668937248),(1433,1153061708514320560),(1435,1040450275138723976),(1436,120411020517526),(1437,16644120592),(1438,8449559153044570308740),(1441,9335065929974743187652),(1442,96718677692073663508422681),(1443,2576128491667288936085707345477676),(1444,136353267941531),(1446,136349240860804),(1447,1148550411634393254),(1448,38388006945224996063715360),(1449,73753182891143742128226472),(1450,123314344747336099095494722),(1451,9408956502806651158732),(1452,127008962560169),(1453,38388006954232195318513696),(1454,123709689569415),(1457,77380587633871626241040558),(1458,1468229559052197894),(1459,73753182891143742128267432),(1460,1540340480276619286),(1461,125908377297060),(1462,72544293960510362747142292),(1463,77077802650529023699435670),(1464,14093884498193632993367),(1465,1031445275242807444),(1466,9003042556543770403012),(1467,1148554810352263394),(1469,1139544861982810300),(1471,12618469232568678670418),(1472,2941237),(1473,9335178535360133865660),(1474,2515281262251981731508037960171586),(1475,9445818456959310536864),(1476,7748752081750438496603893685411872),(1478,1585381974309847072),(1479,4612122914324513988628),(1480,123706870472837),(1481,11363649242107861958661),(1482,9445746396616224669841),(1484,140754603163743),(1485,9445818456959444811989),(1486,12617996332616565071891),(1487,1148544911861473446),(1488,77682892848727232232439986),(1489,1148555359436914863),(1491,1022438075987951764),(1492,1585320401457225760),(1493,12876304794493026664514),(1495,152464114477142015958780054190553332850734),(1496,130857387614421),(1497,1085498366040055973),(1498,38387564200851427920691238),(1499,2435051291319650533380),(1501,3910970977696532979718),(1504,14093884489946423287870),(1505,13208364209916566986790),(1506,122060287959187),(1507,1067474069577007252),(1508,1148555359906676908),(1509,120960574496901),(1511,14093884498193834369086),(1513,269899643983874462136911577092),(1515,101552757571491348361781273),(1516,15089914069593136472110),(1517,4612122914324849532953),(1518,11806353092076257017881),(1519,15348082927575582801927),(1520,21104030009139818081447655068085469228),(1523,314474553079777614144354091056),(1524,1387177408666705956),(1525,12987016787981905371153),(1527,6896247072203837819571025601413124),(1528,8302034753247149031569),(1529,8276094665860639745236720700375072),(1530,15089828501747556081668),(1531,1711436585125765173),(1532,18777495616067495222851165422361100332),(1533,14093884498193834369118),(1535,8302034753247149424800),(1537,9445746397716004733073),(1539,1441256888481579040),(1540,14905541226988472623148),(1541,8117540287059636330629),(1542,13208337187768711503919),(1546,15237452008780970213426),(1547,115465033918169381509677135),(1550,9445746396616225063057),(1551,140204713058535),(1553,7748506940007999354957400151801950),(1555,172881056005580874663032708443925809012742),(1557,247614304797877565876598923268),(1558,855786744276238478),(1559,11363649248705133256724),(1560,127008761233543),(1562,14093884491595489198127),(1563,7305658333200229924999),(1565,119688268305299409180672066),(1566,1139543212245418148),(1567,114859316620739711664037924),(1568,14905446628856040955950),(1570,13134550211474074664996),(1574,6494042131851214160008),(1575,10330320810210796642311),(1576,132503634845865),(1577,1564844),(1580,1932095923027591238),(1582,124807321796758),(1583,11806425149670295044143),(1585,9372026980363983503529),(1586,1012738318503120918144163717124),(1589,999894786331902102),(1590,2535563671855448907461402672087084),(1593,16644235396),(1594,13023910283276955811888),(1595,72544367756494956485935258),(1596,1824030971037630470),(1597,1384500),(1598,136354543149262),(1599,16644382784),(1600,1117016417613070540),(1601,140204377366732),(1602,1116971880008917041),(1603,74961075454363176883257360),(1605,2150175607069896720337864199553028),(1606,3023169),(1607,111225344864161882049978405),(1608,8438495061204280295303905735229444),(1609,34155954870289456265691158),(1610,5192923331761572848961158962184401),(1611,1148554810553540824),(1613,9408956501706602660044),(1614,132506520756388),(1615,1148554259522642124),(1616,9150557952441813450884),(1622,631424986754742959875395158166),(1623,129757741392005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536143,get4 s2536143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31cc0c2824d05dd 0x2d644cd8c630656 0x2dc3b680b310d2 0x12426b86a70146) (w 0x2ce05b88290eda 0x3202074c5f304dd 0x2545a441a18972 0x15cc0d0815702a6)) (q (w 0x68c16580e91706 0xa4424b816b0b2e 0x177410382588383 0xe3c3ee89e905b2) (w 0x80c07580ef0382 0x135c42483dd0d9a 0x21c4000853d10d2 0x2dc40386310b06))) (q (q (w 0x2f7c2ee818883eb 0x1b94075874f0b52 0x21c442483dd0382 0x201c318886909ae) (w 0x2a4427c4189816e 0x97404689b50fd6 0x7e416586b702ae 0x5ac37285970eae)) (q (w 0x21244388631092e 0xe3c38e86d509ae 0x21241ee80eb01de 0x128405b880710d2) (w 0x9620e0c4af095a 0x11540e080970e5a 0x128425684af0312 0xf74318887f03ea)))) (q (q (q (w 0x14f443484d71092 0x21ec43888070002 0x2cc43586a7016e 0x1fe43b6804909ae) (w 0x25e05b80a31052 0xfec09e836f168d 0x1d3c14c829307f2 0x3ac20b875b0a12)) (q (w 0xc542d781f9030a 0x21fc0d588e30a6a 0x21241ee86310d4e 0x201c000853d10d6) (w 0x21a405b887b10e2 0x25c2f485ed0c0a 0x20a402484d70146 0x605b87f90eda))) (q (q (w 0x6000827b0ed9 0x16b2024ca8b0b55 0x6941a585390736 0x25e19581ad00aa) (w 0x2dc00082711031 0x28e05b88188003 0x284c63540b384e2 0x1e8c2b1413d98a6)) (q (w 0x134c2d18a1c8313 0x7d609281528383 0xb72101c4c11535 0xc241a442078ebe) (w 0x46402b834684e3 0xabe0478340854f 0xb5e27d85a3152d 0x13ba17cc58b124d))))) (q (q (q (q (w 0x70217ec16b0342 0x1a1430941c18646 0x1fe413d80a28683 0x2dc00088290196) (w 0x87c37e40018166 0xeec59140a38446 0x2de19582ee8167 0x19d457f85cf058d)) (q (w 0x9bc1598658871f 0x14dc29c85f70b02 0x25bc20a831501d6 0xe6e2548895116a) (w 0x112e2f785e90c8d 0x206222acc950699 0x262c40c447b8d0a 0x11ec260c0010d9e))) (q (q (w 0x194c524895488f7 0x1f945d48a430582 0xba617485db0efe 0x452277c0011011) (w 0x141607584f1914e 0x2f72284c7cf11b1 0x294412d45639282 0x19fa2bac24301da)) (q (w 0xbe437d45979492 0x3b427842f99812 0xa6417c44f187ca 0xfac49142f98526) (w 0x9bc0d9871901aa 0x16bc29b45a9957a 0x85c1328ab9039e 0x59c55e85a90bee)))) (q (q (q (w 0x16c2b187e70566 0x207426b80170036 0x223c08a421792fe 0xf6077803d0ac7) (w 0x58417c82170a39 0x25fc40e8813100a 0x2dfc29c4217902e 0xb141348957119e)) (q (w 0x26ec0c285a90fbe 0x103c4bf881d047e 0x25bc5d480f48b6b 0x1c3c44a88b50ef6) (w 0x25fc2da8b930e0e 0x3d600b881d081e 0x178c16088e11725 0x16d455e80f48b6b))) (q (q (w 0x1bf43f3851d002e 0x87c11282d51882 0x20141498299042e 0x207427888171026) (w 0x103c4bf803d00ae 0x61c27c40f582c2 0x242210bcc2f04ba 0xeac2db822313e2)) (q (w 0x1c745d484df05c2 0x1c3c48a88b50ef6 0xad415b82170e0e 0x58401e80f5040e) (w 0x25fc40e8813100a 0x104a01ec817081e 0x1ccc37c8b6508a2 0xbe618c82f881eb)))))) (q (q (q (q (q (w 0x3d422880ef0829 0x302410340f58df2 0x137c1d580f505f2 0x1dfc61784dd1752) (w 0x1b4c36e8915112a 0x205c01e811b0daa 0x204c407881d12fe 0x147c2078673100a)) (q (w 0x13bc400881902c2 0xb7201ec47b0982 0x1a1c469447b9812 0x130640c8809101a) (w 0x1e9a01ec001007a 0xf43f644ef8c4a 0x1a142b3833c807b 0x6621a0c4fb0682))) (q (q (w 0x1cbc0f7863f0062 0xc142ca852f0ea2 0xf0e1e184ea8333 0x1b3c40c81991011) (w 0xf601e84fb0002 0x24422dacc7509bd 0x30da2dbc0d507d6 0xcac08485cd80c6)) (q (w 0xf43df45cf8366 0x18fe0188404807b 0x206233cc311114a 0x307c42e403d807a) (w 0x3fc458467f90b2 0x137a07fc6070c46 0xcac2e6468d9712 0xf4c60e45cd8366)))) (q (q (q (w 0x5ac5f846a7887a 0xb7418c82de8d7b 0x10f45ca43199812 0x1b7e07183648d9b) (w 0x1b8603e80e30281 0x2a2372c08f02ad 0x1bd60478157072e 0x181c2b9830b0a35)) (q (w 0x413e885a8a37 0x6ee13e81ba8e5b 0x13745d480f509bd 0x255c3bd838305f2) (w 0x1f7c3f1878110f6 0x195c10385790ade 0x20e443f816118a6 0xacc13e88711092))) (q (q (w 0x6ac28f80eb01d2 0x1cbe31186250c2a 0x1b4c44a88b51411 0x20e443f8161022a) (w 0x6ec311872f04fa 0x1b3c22586490c8e 0x326a397c1ab0002 0x1a646418671135a)) (q (w 0x1a623a5c5790ade 0x21a42b3851b071a 0x7e4620851d030e 0x9640bf874b03aa) (w 0x17e4125864b04b6 0x9bc074823f0bee 0x146e41c884910e2 0x4ac0fb85e31305))))) (q (q (q (q (w 0x1f7c3c08957010e 0x238c29a8657073e 0x192c2f786150c4a 0x1a64254856f18a2) (w 0xb3c62982c510fe 0x3b4077851b0566 0x6ac00086cf01d6 0x12845b4412b8e5e)) (q (w 0x1cf434c8ba30a76 0x17dc074874b03aa 0x192c137824b0bf2 0x6ac00086cf01d2) (w 0x45436988950e5e 0x21fa0fbc83902c2 0x225415982cf128a 0x58408a86d3116a))) (q (q (w 0xba61f182e8858b 0x1a6425484150b62 0x52228dc83910fe 0x5261da87eb00ea) (w 0x2db42e181671909 0x2e8c33887390b02 0x38c0a484df0942 0x15441c7887b0c46)) (q (w 0x73438b414998e6 0x76429dc21f039b 0x1b643d981488adf 0x58408a86dd0efe) (w 0x7dc28d86230c96 0x1b4c36e8895058a 0x20e40b0812b022a 0x147c24e872f04fa)))) (q (q (q (w 0xf439680010d9e 0x121c24c87808257 0xacc103887e8293 0x178c282826f0252) (w 0x296a0fbc259047e 0x21ec07589e10ade 0x12a443f838f0252 0x9640fb823f0482)) (q (w 0x584438825d0356 0x4ac148827d1072 0x59c4f3412b807a 0x92c49e81f303aa) (w 0x26c15987eb04de 0x1cbc14882e105ba 0x15c07584650752 0x46c08a84dd09be))) (q (q (w 0x6ec13e883902c2 0xba41cd41bb8356 0x147c43f86990b62 0x212a0fbc8390356) (w 0x1fac2e68815121a 0x17dc125824d076a 0x7dc1c7812910f6 0x70a0fbc1ab09be)) (q (w 0x6ac162c1ef03d2 0x79c0f581c285d3 0x92c0ea82e90c96 0x21fc31181291746) (w 0x12740fb84a10952 0x46c08a805701d6 0x6ec13e883902c2 0x1adc36d877b0e3a))))))) (q (q (q (q (q (q (w 0x4ac383870f122a 0x1cb40d580010d9e 0x9f4433412b807a 0x20a2095c03d0256) (w 0x4ae01e812b04fa 0x17c4312884f0f01 0x238c427869e8377 0x314c13785f70bf2)) (q (w 0x6ec323864303e6 0x9f40d5843d0baa 0xf0452f41e7891e 0x8cc4a18643079a) (w 0x6ac556873d03e6 0x5145cd41eb84fa 0x216c24781eb170e 0x51600086cf04fa))) (q (q (w 0xc1c4cd806f08a9 0x79c2ea8c730376 0x514247827d087a 0x4367827d10b6) (w 0x212c5a68096828b 0x6ec5c18b6d01c6 0x9f40b589250166 0x2da0ddc43d091e)) (q (w 0x17e412688e315aa 0x14040dd40b78bee 0x42436f8c728377 0x10f405b81ba83cf) (w 0xc8c11541bb891e 0x2b541a4834d07d2 0x6ec639830700de 0x9f442d848f087a)))) (q (q (q (w 0x1a2c33b80010d9e 0x6160c289748377 0x123c21e80b703ce 0x9f442d81bb04fa) (w 0x4ac0a280010d9e 0x2de01e8277007a 0x2292095c2231811 0x1b8c4e341458322)) (q (w 0x194c15985810a72 0x12a41cd85db0582 0x238a0ddc8b5112a 0x2920f3c2f305de) (w 0x310410b414b8296 0xb7409582e083d7 0xb0600e851083ef 0x15b442785f11541))) (q (q (w 0x7dc0e28c4085d3 0x19c04b41c58632 0x6ac0dd40978212 0xe3e12082588633) (w 0xf405b827d0ff1 0x2de06a894c807b 0xb821cdc0d51095 0xf0614c825d03b2)) (q (w 0x1d4a1e6c07511fd 0x14ba22ac607093a 0x1032280c6070ce6 0x10f458f440d887a) (w 0x238c19b840a8a0b 0x2e9a288c5ef0be2 0x16ac52c85f50ede 0xce624e86070672))))) (q (q (q (q (w 0x123c28280c10819 0x2e1a206c03d0182 0x219c206848f02d6 0x4400982ec881b) (w 0x216a185c3110616 0x5da206c001081a 0x1f8c16c816713ce 0x1be407a8b3b0ec2)) (q (w 0x7143f583a90756 0x13744c78ba909be 0xc640b0871b0ee6 0x212441c887b093a) (w 0xce4254851f10e2 0x2064206803d0182 0xd9207ac00110b6 0x193c060843d012e))) (q (q (w 0x5de505840a812f 0x3d432780970d31 0x216a04bc819007a 0x219a04bc0970002) (w 0x25e07a80970d16 0xb664ba85c90c95 0x17c42fa859d0a6a 0x29ac16c85388633)) (q (w 0x102c4888511066e 0x181c0d5849d0632 0x193c26b86990182 0x2f7216cc00110b6) (w 0xb6440c43659812 0x26a401e80f5012e 0xfa44d540979052 0x25a07ac49d0c4a)))) (q (q (q (w 0x426042d984fa 0x127456f440d85b2 0x6ec13282690b52 0xbba260c0c10882) (w 0x101c195830707d6 0x1416220834b069a 0x137c02b84650752 0x3040b0811909ba)) (q (w 0x17f440187730da6 0xbc2288c4c10952 0xb42fa83eb141e 0x11042828407080a) (w 0x137c23283a9005b 0x1dcc288811309ba 0x12a42fe80c10982 0x103416c8097007a))) (q (q (w 0x17f4344852e881b 0x44048097081a 0x272442b409785b2 0x188c39b845485b3) (w 0x130604b887e881b 0x25d444282c50af5 0x2dcc19b82ff173e 0x188c303840b1222)) (q (w 0x102c488833f093a 0x102a162c49d0c0e 0x25d409f433f85fe 0x19842d2808504de) (w 0x14d419582ef0f02 0xfac1f488e315d2 0x6ac16285f90bea 0x30440c840d093a)))))) (q (q (q (q (q (w 0x75209fc4c1007a 0x216a162c9b70af2 0x2dea09fc001027e 0x14e443c89750b92) (w 0xcdc17f887314d6 0xce418c89110816 0x127460f86070356 0x307c01e80c1103a)) (q (w 0x16c433f8097027e 0xf604b8001027e 0xf409fc27d1039 0x134c4f74319812e) (w 0x140418c43398b46 0x118416c4319807a 0x17f439b833912ea 0xc6442e86730c46))) (q (q (w 0xf601e80970002 0x1fe204bc3e30829 0x59c09d42d9807a 0xb6413e87ec8277) (w 0x8943f342d9807a 0xce604480a48633 0xcca18fc6fd063d 0x1b543698915112a)) (q (w 0x117c0ab4333822a 0x103604686f5029e 0x46a22fc5e312dd 0x17bc58944619362) (w 0x159c5518907150e 0x14062f88b428983 0x2aba282c01105e1 0x2f2c203811d07d6)))) (q (q (q (w 0x3dc20245118886 0x12745e584430a22 0x8bc0ea40f781ba 0x14462a88512845f) (w 0xd2228dc44315dd 0x259c38c456f864a 0x11f22bcc16712be 0xc5c45e447d9756)) (q (w 0x2254346457b8b0a 0x290c43b459d916a 0x1054020893a8b53 0xefc51140418826) (w 0x104415345ab8796 0x181c07b42a7862a 0x17362c189f081ef 0x175618284430699))) (q (q (w 0x1ab207bc16501ed 0x122321c0c70186 0x247c46440498cea 0x195e18283468ca7) (w 0xb02282c00d0a09 0xbc2160c949030e 0x6dc1374677801a 0x3043dd467f8bee)) (q (w 0x17bc3038ba70c96 0x17e44bd825a8d13 0x181c174468d847e 0x26b2174c43d091e) (w 0xf24006469f87d2 0xc6c20c46d9877a 0xf945ce46df81de 0x1bd60ba8ae48dc7))))) (q (q (q (q (w 0x1c5e077831b13c9 0x1aa611386a90e01 0x199e53a86670a71 0x21c2380c433192d) (w 0x197c297472d905a 0x1cbe30087451762 0x109a39bc10d0c5d 0x17ac2104745821a)) (q (w 0x1d4e06581148e97 0xf0a3acc5511531 0x32342e143c38986 0x120e2418b0e8987) (w 0x300a3afc26d0a69 0x9e44d4476d82da 0x14540f68b528edf 0x1eee000880a8f37))) (q (q (w 0x12ee21884bb1535 0x215a3ddc7bb1011 0x10823b3c7670002 0x1ef630285190bea) (w 0xffa400c4b50905 0x1b74064811b003a 0x201e3ba874f0efe 0xbb234fc4890d3d)) (q (w 0x45240ac10f020e 0x1bda00cc1190032 0x2aa416ca3b144e 0x28ba42cc3d5046e) (w 0x2a5408a811b0076 0x192c311869890db 0x87c1dc48738c92 0xbc421043b9843a)))) (q (q (q (w 0x1e8c2b2487785de 0xebc3f445658dfa 0x21e633e89f48fd3 0x145a442c4a111d5) (w 0x9640bf85dd0eb2 0x1d423acc29b04ba 0x223e2ff851915e2 0x18f2450c29b05b5)) (q (w 0xbd4285840508ca 0x229624a8b1a8a17 0x55c1d083a516dd 0x229e2468a028743) (w 0x91629382450a49 0x24543c289d91725 0x325c2d748b1830e 0x23262ff89ed0a6a))) (q (q (w 0xb82467c16b1151 0x22a246cc22502ba 0x43409e48e187a6 0x10d407e893491c7) (w 0x24f40c28648886b 0x43421b8424830b 0x23fe42582f105de 0x14dc29982110b59)) (q (w 0x241e21782b09203 0x1c9e4d387270489 0x212a486c5ff12c1 0x1804425491f8882) (w 0xbc4176891f0806 0xd2403a83d89247 0xbbc17685b10686 0x124438c835906ba)))))))) (q (q (q (q (q (q (q (w 0x20d21ecc91f1246 0x1dc43b58bdb0506 0x1c6442584470892 0xf643b387410e76) (w 0xd741ac836311fe 0x23640ae86a48ee3 0x5439f80cb0536 0x1dc03a82830ed6)) (q (w 0x1dc43c0834900ae 0xf6439d87670e82 0x23fc17782ed0e32 0x561ac835d06c6) (w 0x212c00a82810ef9 0x1de2208402802b 0x105a00ac0150e31 0x2dd44b042818bb6))) (q (q (w 0x30c35042838686 0x13dc60681fe86c7 0xf6633e84e483ff 0x1396437800d0029) (w 0x1a861e38b5d0026 0x13b42a584f3096e 0xce22a5c4470cfa 0xc8c18946a580c6)) (q (w 0x245444b8c3e8e77 0xae60fe82b88e7f 0x21fa3a0c6070c25 0x11c4270476784fa) (w 0x1d9e3b3881c8ed7 0x100c56a83050335 0x18fe01a863e8ee3 0x18043b883051679)))) (q (q (q (w 0x1dd20cdc63f0336 0x15a4289463f8e7e 0x95c2ee8a068ee3 0x1e343c486b70fa6) (w 0x241a3bec55315a2 0x1e361f380350062 0x20d61cf83a3084d 0x21be24d84890019)) (q (w 0x18361f5860d14fd 0x1c0c0778c4f044d 0x7f437d86c70a3a 0x33a47fc2e105ba) (w 0xa240a040cf82ca 0x17fc58e41418272 0x241e24484068513 0x13542068209186d))) (q (q (w 0x12445ff42098112 0x234621b88d0881b 0x76e0ed81d904b9 0x1092078c57101e1) (w 0x12a4536457181f2 0x295c190800c923f 0xd5c1cc873a9247 0x249a39dc5331202)) (q (w 0x4722decb310b7a 0x23d447840d981b2 0xc54496826e924b 0x24b62938525033a) (w 0x1c9e4fb8a3f0e4d 0x14ba49ac6870c25 0x41443b452f8d0a 0x19a2082c8fb0216))))) (q (q (q (q (w 0x1d2c2f38321064e 0x10c433e84bd0e02 0x1d2e1988abe8e03 0x290243bc4a91189) (w 0x2ae2462c5530a7a 0xeac25948fb9422 0x20a64e688289277 0x19c226dc3ad09b5)) (q (w 0x7c08d493d98ee 0x108200fc05b013a 0x242204ec42f07ce 0x17d448649419106) (w 0x250e2208aef060a 0x2eea4a2c0230e55 0x1b455740438086 0x1c9e42187269293))) (q (q (w 0x21618180850701 0x25362cf84cd146d 0x1092471c16711c5 0xc9432b49558662) (w 0x102a4b3c06712bf 0x182418283eb01aa 0x260e24d840292f7 0x242206fc0df1815)) (q (w 0x2d4177461b8c36 0x14604e80510ba6 0x118a04ec10d0845 0x267a019c4030066) (w 0x118e11687c70552 0x24fa4c5c6290cd1 0x180403b493f8c52 0x263e33a8a8880ef)))) (q (q (q (w 0x19b45b1821512b5 0x1441bf495b8c46 0x1461f3842f15ae 0xdfe3c288970c65) (w 0x293a319c2150b59 0x1be24cac307102a 0x18e42578c0906e6 0x27c447586550c6e)) (q (w 0x1c1c35b88b50fae 0x31c1b1499f8c2e 0x1676254859c86c7 0x30b2352c3cb0d49) (w 0xaee0b387c70576 0x17e418a80fb14a9 0x3ee0868423084e 0x106420985df007d))) (q (q (w 0xe0201fc7db112a 0x1b3203fc30d00fe 0x11e2186c1750922 0x30c21a8c47f06a2) (w 0xfc422d44798656 0x11fe1f8895088b7 0x9a416386330a69 0x9b435746cd851e)) (q (w 0x27ec10a826e8d5f 0x288436642158362 0x9bc1cf82870026 0x182c12384fb0a6e) (w 0xfbc1f585f103a2 0x4a143c3f10176 0x14541bd857d15b2 0xa9412f86cd8a32)))))) (q (q (q (q (q (w 0x74430584fb051e 0xfc41f783eb0be2 0x9a4143853484bf 0x4a12fc4fb04be) (w 0x14d41cf85af1442 0x17ec315862d0a6e 0x182c27d824704be 0x1b32143c1d103a6)) (q (w 0x18b414386af04c2 0x97c2fd828b0c4e 0x182c12384fb03a2 0x7cc069826284bf) (w 0x6c40ea81930a2a 0x97c305824709f6 0x14542b5863281a7 0x17ec0ea82610cca))) (q (q (w 0x2d405c821504de 0xe7c12f860b048e 0x13ec06985350a6e 0x14540f98262816b) (w 0x85205cc60b0326 0x2d405c81d50206 0x2d612384fb04be 0x1c6205cc4fb08f1)) (q (w 0x65405a80b903ce 0x543a440b589f6 0x34e1988c308173 0x16b20c9c3ed12f9) (w 0x7320d8c54f06be 0x202a0f3c21f0446 0xc2c28941f3821a 0x443142478c12)))) (q (q (q (w 0x17e44c1425f90b6 0x16bc0e9854e850f 0x2ae42fa82b083a7 0xf542e580790052) (w 0xa2e22083430692 0x18f40fe836d1211 0x28ec51382e105ba 0x222410288ea851f)) (q (w 0xac648d83fa854b 0x10aa185c12302a9 0x18144b94331897e 0x10ae0b688e086db) (w 0x15c2305c5ff0ee1 0x17f4297457187de 0xb6300802c8a5f 0xe82260c5ff0981))) (q (q (w 0x15042b243a189a6 0x66e220819a8acb 0x4f218fc543063d 0x17f41a0413d82ce) (w 0x189e27d88c88683 0x15d2231c17308c5 0xdac5c245758186 0x7260e483b88c67)) (q (w 0x2eba0ccc5ff0331 0x285441641c98392 0xa3e50a828e8773 0x502332c0d50d95) (w 0x2512357c2eb178e 0xfde1fb83f9142a 0x2fa2d4c5a90081 0x8ec1e640bf849a))))) (q (q (q (q (w 0xa7614e8a90879b 0x2fd40bd854506a9 0x72c54c80ef01da 0x2fd41aa85410a8e) (w 0x1864227863882f7 0x151630b89d28397 0x1a922a3c3090a31 0x10fc1ec46a58106)) (q (w 0x35459046cd8922 0x1dc613e881a8e93 0xc4a036c06d01b1 0xfca06cc34306f2) (w 0x2cf4486800b06b6 0x124457043798bea 0x22964528922905b 0x2b32464c1251659))) (q (q (w 0x1672240c3e90902 0x238636986dd0efe 0x24f2486c77110f9 0x23ea48dc629024a) (w 0x19b247dc67b0b32 0x4da49ec6290996 0x49e05087c7024e 0x128c1aa87cf0ed5)) (q (w 0xa923b5cbf3094e 0x1a045cd42a58952 0x1b2636487c0928b 0x8ba3e0c32b14f5) (w 0x5ac461422f846e 0x230e2ff8b0a846f 0x1ce194807302dd 0x5be03b819b16d5)))) (q (q (q (w 0x17d459e802b0b29 0x1f943928a4a8337 0x1672194ca451212 0x254638d87230ef6) (w 0x19c2333c3270ccd 0x18ac4bc497381d2 0x188c34d497983aa 0x3ee15980fa92fb)) (q (w 0x10324c1c5ed0c95 0xe1c25849ab82d6 0x16040ce89728963 0x2512294c5250a52) (w 0x11a43d249458922 0x26ae26289aa92e7 0x22924c5c35f1315 0x14c1a448a58862))) (q (q (w 0x8e01186c880a7 0x118e15484631899 0x5524d6c48913a1 0x1e820aac2c709a6) (w 0x19541c8890903e2 0xafc18541f19112 0xd2211ac7c7046a 0x255405c430b932a)) (q (w 0x255650089e88723 0x2e24d8c4c71315 0x2e3a4dac0e301aa 0x1eec48649b78196) (w 0x253e4a7831e9377 0x13b2464c4b91191 0x123436549bd8922 0x1b2e1928342891b))))))) (q (q (q (q (q (q (w 0x2712436ca6910d9 0x118a4e2c3550eca 0x2e2231c06b00fa 0x2752083c10f020e) (w 0x1232087c1b30a62 0x2fdc484448d887a 0x271e0ef825c8a63 0x10a24e4c46516e5)) (q (w 0x11c45f044299246 0x130e26182e0939b 0x1adc4ab845f04ad 0x117e5b887e50fbe) (w 0x2a7a4e8c2930c99 0x9f419e49d5886e 0x4a4ecc4fb016a 0xc24176447f88fe))) (q (q (w 0x15ac2b481d508fe 0x166c52c85ff13b2 0x13ec23c84fb1572 0x2dc4428447f8c22) (w 0x17ec3e583e9116a 0x185c40f862d1532 0x15ac3b3800d03aa 0x2aec447860b0aa2)) (q (w 0x2ddc2c085ff08fe 0x2ae413e859b14b2 0x2d44148bdb09f6 0x7542b5833c88ff) (w 0x2964308847f0496 0x92e05a84fb04fa 0x1fca19ec4450fd9 0xcf619e847f84fe)))) (q (q (q (w 0x9fc3fd896316e1 0x13ec5bb8ab90b02 0x11bc05a88290536 0x9f412587ec8ad3) (w 0xcf42b4843b0ee2 0x92e3b8827d0496 0x2dc43fa88850209 0x41614d873f0fba)) (q (w 0x3043fa899f04b9 0xfa4526840701a6 0x11bc3f982471396 0x1fdc3fd810508ca) (w 0x2d4414829b0fde 0x13ec28a803502fe 0x137c1c287a0820b 0x225c3bd88750c6e))) (q (q (w 0x1f8c173846908e2 0x12a422f891f0fba 0x153a123c61716e2 0xfbc569842308ba) (w 0x34c40a8a4d049a 0x5843b382471016 0xd40e881d7020a 0x1d4428a8b5302fe)) (q (w 0x9f413f8b0d0b92 0x166c3b8829b0496 0x17fc27f85b116ee 0x2ae42c080b51052) (w 0xdf455d410589f6 0x13ec33c88b90622 0x41413e8809048f 0x92e05a882917b6))))) (q (q (q (q (w 0x20a4173cbdb1011 0x30c0104311816a 0x11e405c402184b2 0x17fc12583111382) (w 0x13ec55c865d04fa 0x135c0828b0d0d2e 0x91c05c424b85a6 0x91e27d85ff1382)) (q (w 0x1fb413e824b1035 0x2b4a125c27d04fe 0x65a188c62907e2 0x2aec144857704fa) (w 0xb5c18880130602 0x2d4a16bc24d016a 0x18fc26e43118afa 0xe8c1d28952867b))) (q (q (w 0x85419b85ad0a6e 0x2ae405d80bd06f2 0x92c220824d09f6 0x2ee05a810504fa) (w 0x74448083570621 0x2ec2fd854f03a6 0x93427d8ab9016a 0x2ee2ff810504fa)) (q (w 0xd6c480833712c1 0x2e416b80bb06be 0x41427d85ff08f2 0x2ee12584370496) (w 0xb1c20d86110cd9 0x17fc30f89790c56 0x2f6c3f640bd89f6 0x24344048829020b)))) (q (q (q (w 0x2ec22484411336 0x2ee05a85ff0496 0xac3dd843715e5 0x2ec2ff83090a8e) (w 0x27543dd41d389f6 0x11e405d81d30172 0x20d20e9c27d09f6 0x9f40cc421584da)) (q (w 0x2ec27d80b503a6 0x66413e83408333 0x2b4a05dc0b50176 0x34c526824d07de) (w 0x2ec48e419989f6 0x9b421240bb84f2 0x7d626581f483a7 0x18da125c4331019))) (q (q (w 0x32c30b825d11aa 0x200c404881d0536 0x9e413f87710fda 0x1e340bf85511052) (w 0x2d455d81ef032e 0x10cc400424d8512 0x15cc006880d0d0e 0x2d455d81ef032e)) (q (w 0x9ba16bc32d0512 0xb1c3aa85f9083e 0x934327861f12f2 0x7bc27d85ff05ae) (w 0x109a126cabb0512 0x2f4586865f04da 0x2f627d85330a6e 0x2f4480824b0429)))))) (q (q (q (q (q (w 0x7bc12685370a66 0x2f627d8abb0512 0x64c2d781cf0621 0xcb420f800d1742) (w 0x2c34133826d13da 0x41c05a84fb0bfe 0x41c187824b0ebe 0x16ba0c9c0bd09f6)) (q (w 0x6640e787f10cba 0x13ec2ff851516a6 0x16ba0cccb0d016a 0x325c1888901039e) (w 0x6641bd880d0d0e 0x291c1258b0d106a 0x13ec2ff80bd0326 0x20aa05ec0bb016a))) (q (q (w 0x64e4c4871d0bba 0x43e0878175014d 0x91c2fd83f30016 0x2b0c132835f074a) (w 0x189c2d68a8f0362 0x73c0e881e90b5e 0x17fc34382eb0622 0x2c3405a827f09f6)) (q (w 0x217c16c86968017 0x2e1bd800a8333 0x16b454783a5021d 0x1e6c01a81cf0c4e) (w 0x2c5b3851516a6 0x2c3427d85ff0332 0x2e05a827904fe 0x203201ac5dd1531)))) (q (q (q (w 0x2e586800b0cfa 0x13ec2ff87ff12c1 0x2aec0f781970056 0x217a087c289016a) (w 0x2ca20d8c2d90d0e 0x116c1f88ad308ba 0xc8c19a82ef0026 0x13ec2ff83010612)) (q (w 0x2a5c0d982650332 0x43c00585350a66 0x13ec13f8b0d0362 0x2f44408279016a) (w 0x235454c400b8176 0x2204584880c816b 0x9f405d85ff0016 0x2ee35c8bdc8017))) (q (q (w 0x5205ec8270831 0x148a087c6e1016e 0x268a0ccc6d5112e 0x11bc30b8b510226) (w 0x85653881c48363 0x5657087490029 0x91e30c84a31139 0x962125c27d08ad)) (q (w 0xa6c2f185db016a 0xd601a8258849b 0x1d5c49586b70faa 0x21e440e42658536) (w 0x154c54c89f90c2a 0x305c2d442678536 0xf64275881d0942 0x9b6411846508d6))))) (q (q (q (q (w 0x15344f982f30e75 0x9b440583270e02 0x5d41e987c10c76 0x236412c87e70bba) (w 0x1c9435b8895116a 0x93413387d70f96 0x147c1fa80cb088e 0x1f02133c5530536)) (q (w 0x23643f3801507a6 0x20744fc87d70e4a 0x180421f84910d9a 0x203c14d82671012) (w 0x92c005827d0f7e 0x9b613a882884cf 0x273c3b8426784ce 0x99e13e881704ce))) (q (q (w 0x16dc56b81070721 0x9f440b4107893a 0x20dc29d89888513 0x96461785dd0482) (w 0x2cda163c5530536 0x542448a230b56 0x20143f38bb70072 0x1dec3b542d780ae)) (q (w 0x236402c87230d5a 0x31c061894705ae 0x58440288130182 0xb5e5ed88090536) (w 0x1dac1708bf70145 0x1adc3bd871d0fae 0xa6c0b0870f122a 0x1bf40cc811885d7)))) (q (q (q (w 0x2fdc0e6419997ea 0x6643b58775112e 0xb845a2821f0446 0x1daa0ccc29b02c2) (w 0x1a8c3bd811917ea 0xb5c0cc871f0e46 0x193c17582c7018e 0x18044c284410d2e)) (q (w 0x206c5ed85531012 0x200c4058161007a 0x204c402880f0fda 0xa24133827d0016) (w 0x9d4414827904fe 0x11941d4802c8333 0x1daa016c4dd09be 0xc9c39d42898d5a))) (q (q (w 0x43447442d7886e 0x10dc309430f886e 0xc462fe81990ce6 0xc4418785f505ad) (w 0x41a16bc1990016 0x66416b83e7085e 0x2f6c3978808820f 0x20a413e88031036)) (q (w 0x41c125819904ea 0x2614404419984f2 0x200c40d8bdb05af 0x92c08381990d2e) (w 0x9f413a82791052 0x225c4b6410784ce 0x20320ccc5530f0a 0x41e13e8267020e))))))))) (q (q (q (q (q (q (q (q (w 0x2c9a133c27d1019 0x20a4404882308ca 0x1dc4469880307a2 0x41c3478447139e) (w 0x9f413c826704ea 0x99e13e827f0fda 0x167426e889f12e5 0x185c2548b71054a)) (q (w 0x1f543bd87cb116a 0x20f443b8830861f 0xc462378bdb0196 0x20c445987d916e1) (w 0xc8e5ed80cb107a 0x20a413c87ed1012 0x16045bb827d04ea 0x243413385e91572))) (q (q (w 0x9fc08385fd0c02 0x99c20e81d2865b 0x217450c8b4483a7 0x22dc32c433588fe) (w 0xcd4237881d1302 0x108c13784a10566 0x74c401810d0536 0x9d441482790c1e)) (q (w 0x18042f685eb04fa 0x17a455c858116ee 0x206c196810704ce 0x26ea0e9c27d0bfa) (w 0x184c13e8985086e 0x9f4405432d83a6 0x10bc1738802866b 0x184c13e8267066a)))) (q (q (q (w 0x20a419681d304f2 0x9fc13e87ed04ea 0x41c16788fa83a7 0x1f742cb42e784ce) (w 0x26640d843418eea 0xf741888323009a 0x193c207846f0196 0x9f416b404d8952)) (q (w 0xcb40e9824b009a 0x99c13a882904f2 0x136173813f020e 0x24720d8c3031591) (w 0x74e083804d0d22 0x92e5a288f91111 0x30c47f42d78952 0xec10b42e7818e))) (q (q (w 0x2384173811b0666 0xadc15a832912a2 0x11a41a0891505ae 0x227c18789650abe) (w 0x20fc42984a902c2 0x185c428847f10aa 0x2bc20a42e78536 0x11bc1ee875d07f2)) (q (w 0xc0e13f87f4815f 0x23b418184a9015d 0x18e43e587d1112a 0xa6c173846f17b6) (w 0x99a057c90d0c2e 0x206c0e9827f020a 0x9f4083804d0d0a 0xbc2082c2751052))))) (q (q (q (q (w 0x34c42b85cb0362 0x109c2fa84cf1572 0x41408688e91672 0x2bc21b832713e6) (w 0x99c2d8800b0a3e 0x74c083804d0d0a 0xa2a005c2751052 0x99c193874b132a)) (q (w 0x9f4220827f009a 0x2be0058335020e 0xb41a580c1135d 0x14e436987730b96) (w 0x1340d9832b0376 0x12a4083800b0882 0x99c05781d302c2 0x4164e5871881a7))) (q (q (w 0x46c02b834d060e 0xb426f80c10752 0x11040dd86d30ee6 0x584254800b04fa) (w 0x34c13380af03a6 0xc1c4e582ec805b 0x9fc069827d0516 0x99c016841d009a)) (q (w 0x9f43f6800b020e 0x13433d813f04fe 0x35c131400b820e 0x23c567402d8492) (w 0x128c04b404d8282 0x1e1444b89a4812f 0x10bc20140af8aa6 0x1ad2069c60107ce)))) (q (q (q (w 0xa3429840d7844a 0x4fe14c89fe820f 0x241a0a0c0fd1449 0x142c0cc41b187d2) (w 0x66644b855306fe 0x19da0d9c67312b5 0x74e1e383bb16ba 0x1214124c01109c9)) (q (w 0x922133c4951462 0x277c4e942498026 0x202a145c47305ee 0x127c12442e7886e) (w 0xa4c47343038916 0x152c1018266861f 0x80e0b584470cfa 0x99e5fd88b713f1))) (q (q (w 0x17042e3836b0b0d 0xc8e30b89888623 0x8340e78549142d 0xf4418988250afe) (w 0x1ccc0ec8c08841b 0x9145e78ad10b82 0xe2445a87870f66 0x22ec3e587d10fa6)) (q (w 0x160c47a84f70a8a 0x76630b853d0aa6 0x120a122c5fd1269 0x12443a443138d0e) (w 0x155c0c187aa8653 0x2574406432d8446 0xd0624e8ae0866b 0x13b41e384b51445)))))) (q (q (q (q (q (w 0xd5e25d843109e6 0x121c3038033080d 0x1444bf40338c4a 0x26dc4b288090942) (w 0x13ba028c81d0c2e 0x1dfc393437986b6 0x160c36986dd0fb6 0xde6243837886f7)) (q (w 0xe1624d842d0cc9 0x10221c4c4d30dc9 0x20621c8c5e70be2 0x10e40a043a384f2) (w 0xc840a043c78642 0x155c647850e8283 0xfc62c0898687b3 0x2de37080b70e31))) (q (q (w 0x20621f9c1cb051d 0x9b2204c8110016 0x19e4555441b8536 0xfac2fa8343069a) (w 0x107630483050806 0x288c4ac830113ad 0x2cc19a84b90c2e 0x2ce2ff84d709d6)) (q (w 0x20a220fc4471031 0x200c14d80e581ca 0x160c00588108877 0x112640e88170d2a) (w 0x82e2d0820b0cd5 0x11bc22dc2751341 0x206c404845d84f2 0x126c069447f88ae)))) (q (q (q (w 0x251a069c47f05fe 0x121e07284838882 0x16c3f385ab0af1 0xce2245c8050e16) (w 0x26c3f3808302ce 0x122c3b284df0752 0xd9c40988050436 0x15c076803906b6)) (q (w 0x6c441817a896b 0x96412e84690bc6 0x225448a88970d62 0x5ee14d871b0e3a) (w 0x9640ed82410ded 0x12d4245877f0d6e 0x2d14170821b03fa 0xd6c005881102f6))) (q (q (w 0x9e4401829b02c2 0xe4402881306ce 0x7f44a041db81da 0x2d1417085e30482) (w 0x1c8c12c83c108d2 0x1b6c48a86b1112a 0x58414d86d50da6 0x4540ed811a8917)) (q (w 0x38c06a87190916 0x20140b084830182 0xd9c00588111026 0x120a0edc2791006) (w 0x202c0ed87ed01ba 0x34e069881b090e 0x9e413f845b0fd9 0x116e40d81db88de))))) (q (q (q (q (w 0x1aca069c0d308fd 0x11bc06d88290536 0x30413c88031036 0x132451140db9266) (w 0x42c070447f95fa 0x109c19780e08217 0x42c59c8a23099e 0x34c40d8bdb1052)) (q (w 0x9e440180db0fda 0xf9c23f85d281c3 0x38440480d3021a 0x117434f880881c3) (w 0x56409681568217 0x1c6404982cf065f 0x288c26980e301aa 0x42e22e88090216))) (q (q (w 0x1b5424584710d61 0x204c40280e5084f 0x202c401800b1022 0x30422e88090876) (w 0x2d41e0447f84f2 0x6c22f40b583ba 0x24244e6851d062e 0x5ec17080b51812)) (q (w 0xad415b846908e2 0x185c07282d7123e 0x3bc076810b103a 0x11fc08a811b01d6) (w 0x202c22e88090876 0x2c4088813100a 0x9e440181610182 0x103c17380e08217)))) (q (q (q (w 0x206c06d87ed0216 0x248c51240db81a6 0x2262070cb391446 0x382085c3af0ab2) (w 0x34c21b81dd821a 0x11fe2678a2288bf 0x2072241c4410a99 0x20a4269829b123e)) (q (w 0x1943f6816104ea 0x11041a582791006 0x120c0828397073a 0x119422f880b1036) (w 0x11645118397073a 0x584139406581a6 0x46a082c2791006 0xb82139c1610916))) (q (q (w 0x31c139817b016a 0x11c4484835517ea 0xb5c15a82b708d2 0x134c40e80510c2e) (w 0x2c4088813100a 0x200c0b083830536 0x2b8438c405184f2 0x11c41aa86ad0072)) (q (w 0xccc55380c3018e 0x20140b080511582 0x200c14d84a11026 0x962028c38304f2) (w 0xb840fe83c1019a 0x11a44b240b585ba 0x14422b40cd8c32 0x180420383db07d6))))))) (q (q (q (q (q (q (w 0x101c1f48a231016 0x1804032826d0882 0x117c06d80d31036 0x1440ed880880a3) (w 0x148c48440519036 0xb840ff87d30446 0x290438e87910f12 0x19629e85530332)) (q (w 0x1f943928c0704dd 0x1604022804716e2 0xef440e83a70696 0xe0c0328817151a) (w 0x288c0498325101e 0x1c642fc82f5060a 0x101c20281b10e92 0x204c402844115c2))) (q (q (w 0x204406982791006 0x117c40580510016 0x11c4234846501b6 0x206c23788090c02) (w 0x9e420d8802808b 0x132022c81b008a 0x2dc51180df005e 0x17c20281b10e32)) (q (w 0x1fb41278445019e 0x58c0b081050fce 0x2024300804502b6 0x9e4401846508de) (w 0x206c06d805101a6 0x200c0b08456805f 0xec444c404584f2 0x11743f640478aba)))) (q (q (q (w 0x202430081b0809b 0x2022028c27f009a 0x9fc0288441009a 0x19ec57a404d9446) (w 0x244c01182c680a3 0x154c29e824705d6 0x20144a1880f09ee 0xe0c00588111026)) (q (w 0x14440b810b1012 0xa6c48f881d059e 0x9fc3f682791006 0x36c069804d08b6) (w 0xbc022845f1016 0x108a017c26d1036 0x2f140868b3903a6 0x2d1c23284eb1016))) (q (q (w 0x225c5fd89810942 0x156438d871d116a 0xa6c4c482e10ab6 0x204c40282751052) (w 0x23cc15b82b50c2e 0x2f0c01040459022 0x9840e140219776 0x1461318828809b)) (q (w 0x20a202fc0e71051 0x63c41440658c06 0x33e1278284816f 0x20a2069c24f032d) (w 0x93c4d040db855a 0x39e1278b3c81bf 0xf2082c1951051 0x93c16c403d849e))))) (q (q (q (q (w 0x63e127893682f7 0x1aba0cac60d1051 0x93c0b74197849e 0x666127819a82df) (w 0x20a2016c02d1051 0x134414419b908a 0xfec2f189b2809b 0x49a0edc01d0036)) (q (w 0x922093c22d0552 0x19ba116c4890936 0x212a127c67112fa 0x1a82130c063120a) (w 0xbdc05742638776 0x225c31a8c6d1212 0x64c46c40af8aa6 0x64e14d815d044a))) (q (q (w 0x1e04044812106b1 0x246c1c4815702a6 0x13ca13ac2cf18e6 0x10c463e8a050456) (w 0xed4643422b8976 0xaec3f542858752 0xa160b483b5050a 0x1df2154c4a90a55)) (q (w 0xe6a0c1c29f0306 0x10b442642ad95c2 0x225c01a42bb87ce 0x2ea44d34035922a) (w 0x44e06381130e16 0x26e2163c0011219 0x7460e887eb1082 0xd3216bc0b70a2d)))) (q (q (q (w 0x37428d42d98db2 0x3444a485d485ef 0xddc1ca8504869b 0xc1430485130692) (w 0x25241f485f50886 0x34617b834d01a2 0x1bc014819915dd 0x2c640084029860a)) (q (w 0x39c1788a2100ce 0x25a43a485f507d2 0x66618286090806 0x39c17883bd12cd) (w 0xbde18283eb0a0a 0xd3600883bd0d95 0x16541ea81bf00f1 0xbbc17983490686))) (q (q (w 0x34417b8aef01aa 0x66424d8489069a 0xa416c4079860a 0xc140cc848900f2) (w 0xd34082835c8053 0x2bbc0d885f50a0a 0x65430480e5128e 0x2722014c3050052)) (q (w 0x1e612e873f0182 0x1412082c13316e5 0x2192099c3eb07d2 0x19c20cac35d00ce) (w 0x22720ccc96b0b92 0x6fe30b88cd07e2 0xa42208c7b1031 0xacc250819885b3)))))) (q (q (q (q (q (w 0x1c943bd8b4509ba 0x247c3eb87d510fe 0x154414d816115b6 0x19ac22c8b568333) (w 0xaf615e868314ba 0x8f417bc9cb10c1 0x22741d4815f0fd6 0x21fc30b84a91136)) (q (w 0x15ac0cc8839057a 0x165428b85ef0aa2 0xfd445f8305193a 0x10b4431843d10ce) (w 0x110424e887d08ca 0x34a15ec2d90052 0x1fac1e6823d12e2 0x1e04533815b02be))) (q (q (w 0x1b7c2ba8c788687 0xc7c37d80d3112a 0xa7c11c8773040a 0x13744bb88cd052e) (w 0x16c41a1891f037e 0x185c0bf88711092 0x1e041c18a670952 0x57c05387ea81a7)) (q (w 0x7b40df83a502b6 0x1e0406981e51766 0x12a4244849b14ce 0x2062069c46510fe) (w 0x126c3c08b330472 0x22fc06986830912 0x218c21e886707ea 0x127443e82d9085a)))) (q (q (q (w 0x34e15e80290882 0x29cc4e588610fd5 0x1f5c35b8be90392 0x86c1d481bf851e) (w 0x129c25182e109c2 0x1cfc19e871d0eea 0x34c417829b02c2 0x127443e82bd02fe)) (q (w 0xfd445f85b108ca 0x10f443388711092 0xa4216844110c6 0x6fc27040d385b2) (w 0x1dd425384a305c2 0x212439f833d0e3a 0xb820dfc29b10e2 0xa6c0b08b450572))) (q (q (w 0xf6c0638c6483cb 0x1a8c03c825d054e 0x1c7438f8895122a 0x218c42483050e36) (w 0x219c45f8161085a 0xb6414d843d0882 0x7b601483f5105e 0x1e8429188d517d1)) (q (w 0x1fac0f68a9103ca 0xd5438a89cb10c2 0x13fc25384a90de6 0x11a414d88711092) (w 0x22fc0b081bf08e2 0x218c16c83f5105e 0x110443385b1085a 0x1e820f2c029087a))))) (q (q (q (q (w 0x1f5c26f8523075a 0x2fa438786b70ef6 0x72417041c7838e 0x24543bd871d09be) (w 0x16434e41ed8e1e 0x31c5fa86ad082a 0x7b412b825d0bc6 0x5842ba829b06aa)) (q (w 0x97406388fe83db 0x1c9436e86b71522 0x7b41d684df0efe 0x5842ba829b038e) (w 0x2e9c5108132838f 0x34c182860916e6 0x81606a886083db 0x8145b983eb10c1))) (q (q (w 0x7940e387eb040b 0x13fc0df846908e2 0x218c43888490b62 0x22fc0b080d3085a) (w 0xb6421e844110ce 0x6fe01483f5105e 0x1c2c26f8a730ec9 0x1c3c02c805b0ef6)) (q (w 0x7b4060825d08c2 0xea41ea83bd0fd6 0x15d414d88711092 0xfd445f882f02c2) (w 0x1104431843d10ce 0x71e16c8029085a 0x17742fa85110c6d 0x245444b825700f2)))) (q (q (q (w 0x1e616c83050c12 0x1c74170821b037d 0xb6414d81c700f2 0xfd445f882f02c2) (w 0xa421e844110ce 0xb74159867e80f3 0xc438e818f18e6 0x2e9c48a864b110e)) (q (w 0x159c28986890bde 0x20bc0b0807910fa 0xfd445f83050c12 0xa4220843d10ce) (w 0x9dc0bf80d305b2 0xc601484411032 0x1fac1ea823d0409 0x219c1fa88bf02be))) (q (q (w 0x34c014843d0882 0xa42208818831f 0x71e00d8bf4837f 0x220c139811506aa) (w 0x11a423884270eb6 0x66414d8035049a 0xfd445f882f00f2 0x10f443388711092)) (q (w 0x21ac16c842d10c6 0x110461e887d15ee 0x15ac2a885ef0052 0x16545d380c10a2e) (w 0xc606983050062 0xc60188277037d 0xc40b0818f1071 0x110421e88bf10ce)))))))) (q (q (q (q (q (q (w 0x1a52014c3f50052 0xf0c4d582490c8a 0x12042488263061a 0x57443387eb087a) (w 0x1fe4014883902c2 0x3282018c15b01a2 0xc14304882d0652 0x219c2408263087a)) (q (w 0x35449840798052 0xe74130834481a7 0xefc0478861046a 0x543528132831f) (w 0x34c0c7822d0806 0xa443d83050c12 0x57c3f5803102b6 0x34e06887f900f2))) (q (q (w 0x63e44a88b511dd 0x49415f8109029d 0x1a94031824903a2 0xc40ad80290112) (w 0x1fe403c815f0fd6 0x118c087408981a2 0xefc4af410f8172 0x21ec08780630112)) (q (w 0x1fac018815b0052 0x3443fc807902be 0x4dc05086568113 0x8d41518123073a) (w 0xefc04788610f8e 0xa4044822d0802 0x57c3f5803102b6 0x34c06887f900f2)))) (q (q (q (w 0x8d41ce86568113 0xefc018815b0152 0x2244bd822d011e 0x1e40af87eb0052) (w 0xb8a050c0d10ff2 0x4d415f81550d26 0x28409380a7115a 0x8b424e83bf011e)) (q (w 0x22406a812112f6 0x1e426b815f0fd6 0x1fe4014815b0062 0x245a6403181a2) (w 0x1bc40c4009801e 0x3c4e5884a801f 0x14c42540098012 0xb4026805f0802))) (q (q (w 0x15f459581e900a2 0x15bc425400f86fa 0x144016805f0802 0x17dc00786410292) (w 0x182405b82d70b2a 0x3e0048029060a 0xb6254858316b5 0x1652007c00f1031)) (q (w 0x3945d38819016e 0x186a007c00f060a 0x23944b280cd043e 0x20e434d88c71732) (w 0x18244b085ef04ee 0x135c4388849060a 0xa443d887d0216 0xe0c40c803100f2))))) (q (q (q (q (w 0x1194014822d0936 0xe7c1cc8656809b 0xb0c6418a2900a3 0x24182860912c2) (w 0x20e4116849b0052 0x21f4014804d0536 0xc841a4404d801e 0xb4431842d00a7)) (q (w 0x18244b084fb10d6 0x24018887b060a 0x21fc232887d00f2 0x126c014822d009a) (w 0x1f6c4ed8412805b 0x129c2c28317112a 0x225c3ac8c7e809b 0x2064007887d122a))) (q (q (w 0xb41828ba70182 0x4540e3876a80bf 0x17c36a87750236 0x21f401888711092) (w 0x29dc431802910f6 0x30406887f900f2 0xc140bf8595174e 0x314c33f405f805a)) (q (w 0x2be4657818d18e6 0x206418286090a26 0x25ec01b884a8113 0xa6c175825d0182) (w 0xa443d89a91072 0x21c406887f91092 0x218c43e8079001e 0x17c40c802d14ee)))) (q (q (q (w 0x262201bc0890aa2 0x21fc28e88370256 0x95c09480c70bba 0xa6c175868d04ba) (w 0x9dc0d481091072 0x2242a880370072 0xa443d88711092 0x1fe403c85751032)) (q (w 0x218c43e805f01a2 0xc4007802d14ee 0x1dec00c8288805b 0x1d8436f80378db6) (w 0x4cc082864680bf 0xb2c19284d501d2 0x1ba408881a50122 0x2401486090d32))) (q (q (w 0xb424e807909ae 0xdb41c640898352 0x188c09487390bee 0x3ac0d482770112) (w 0x226016849d081e 0xc543bf8b8d0cad 0x22400c85630dba 0x3c06380090062)) (q (w 0x212c03c80d10ff2 0x5c016849d12f6 0x17e45b940899032 0x6bc19780a18252) (w 0x24e416787391596 0x212c311802918e6 0x29e016849d12f6 0x22425084a910fe)))))) (q (q (q (q (q (w 0x5c0168079007a 0x22600780d10ff2 0x224431849d14ed 0x14c0a44089805a) (w 0x241828a77085a 0x160c4774053805a 0x127401640b78952 0x225425488ee81a7)) (q (w 0x230401640e5916a 0x514067410590fe 0xc1463980e3174e 0x426069800f01a2) (w 0x225445a80b7020a 0x1e401881150da6 0xf4435802910f6 0xb4007805310c6))) (q (q (w 0x2de07580d10ff2 0x2ea43f189f108f9 0x105455387730ec2 0x324c2548583031e) (w 0xc140a28194820b 0xea432282491032 0xc458b84df0fd6 0xb4014887b00f2)) (q (w 0x42e3b980d10ff2 0x41443f88c10211 0x34c0608b7307b6 0x218c01e886b01d6) (w 0xc403c863100a6 0xa443d884910e2 0x3443fc80b707ea 0x92205bc02d001e)))) (q (q (q (w 0x1fac2b98861077e 0x2f7445588870436 0x21ec03c803105ba 0x3443fc88390052) (w 0x416016849d12f6 0x1645f58bd30b85 0x42c3f583b5044a 0x19c4656858102ce)) (q (w 0x46406080c3174e 0x21241828c93022a 0x21ec03c80890062 0x218c01e886b0052) (w 0x1dcc36980b700a6 0x1fe400788390f5a 0xacc24e897b01a2 0xb407a8623020a))) (q (q (w 0x23643f541098e36 0x32b40fc81671882 0x3bc076851d0e72 0x188c08282b30212) (w 0x21ec04488711092 0x14c431803d0052 0x3c41c871b016e 0x3d424e80d10ff2)) (q (w 0x4f43f54105805a 0x12a40888b17039e 0x135c082887f0d32 0x218c014887b00f2) (w 0x2dc06887f900a6 0x416016849d0ee6 0x1b8405c808b0509 0x19140b9844d0492))))) (q (q (w 0x137c3f583ab0c66 0x21fc25484dd162e 0x12744bd88c10556 0x21241fa8773020a) (w 0x18c4004803110e2 0xb4014887b00f2 0x14c43180d10ff2 0x25439c408b816e)) (q (w 0x3d40b481570492 0x308c30a82b30ae6 0x12a42c189e91782 0x127446082ab10fe) (w 0x25645a887b0c12 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(3,3173137230899041058820),(4,16644743305),(5,2040039),(6,119860593524869),(7,136354811519028),(8,119860593524871),(9,119860593524883),(10,9003002018649833783409),(12,1261025489527685125),(15,693328631907169929454030012421),(16,2194764097531159216955802154799975574909539254787966705670),(17,262470492258846274375257702421),(19,34156213156237184156049425),(20,16175112405),(22,138555109974229),(23,138555176583265),(24,136354811519009),(25,626464763342037829934531534982),(26,126035128867268016761905172),(27,4783680005045774749157731231672740740323229702),(30,9335092916379678318617),(31,124832438029156795909070918),(32,6936846558568276579038940627583052),(33,3911029531088892821543),(34,2776755874383548642428945834523068746422419488),(35,309515538777373061912037949457),(36,9408979022454189703388),(38,124825760307802113252712527),(39,972895731106242695),(40,1076486219318812808),(41,136354811535573),(47,39187906601334986866819359137068886097504411762706),(50,16712114228),(54,972865490711134341),(57,7969961823174086803601),(59,1121517267790217412),(60,136354811519072),(63,71334740884036637108084869),(66,1062970472298815621),(68,136354811518981),(69,1855619401288237269),(74,4605448290462833883133060454199404231045947479),(75,1540284404982276118),(78,122060287959250),(80,77077470600127396013326484),(81,15089945617330784911409),(83,77078171621446993101627524),(87,4649875533854591027643909413584288548213080108),(88,12544200348019135275027),(89,186344840991359768994928734849620777456405984391651410),(90,3568538477255042852988783921808678113652244500),(91,136354811519127),(92,131951194325124),(93,240180014953544966570481205268),(94,29319919527919614054105110),(95,120406590783635),(98,15089819494548301324294),(102,4612122919274396745760),(103,1116998271979683893),(104,15369674905),(105,136354811584725),(107,34155733495845923638968337),(108,8412710711890688999622),(109,16980090932),(111,58034638010511503456116761),(112,972895730703597718),(114,15237582622516415488022),(115,8449559153043764707381),(116,138001461330070),(120,1153054009516753069),(122,139103120875733),(123,16980287641),(125,886432171481282662989499785279),(127,9445881522747256512685),(128,1031448024155627655),(131,4237311749177297981555786200275051154778791982),(136,1153060608197492910),(137,32154218092820564943392167222132992806042644660230),(143,140204511576175),(148,140199679279254),(157,1139531663681945745),(158,122057334636689),(159,172882219992887137873398128228162129575989),(160,118761685901465),(161,1391626030229389320),(164,1139547059999383758),(165,67405289009711401925705864),(166,19647332235236435579535368),(168,314474553079800153585719427120),(183,75264081870705454264680501),(187,6937188265686821825131012254384150),(188,161631296610310),(189,1139537709519003701),(190,218259904036963),(193,4612194981816908029997),(194,9445872506202891190422),(196,15053101672080754704428),(199,15237582622516214161430),(201,309519165960538665034744758289),(203,623994324093756124719844851765),(205,9003002018649834405940),(207,1319609671501783044),(208,136354543165644),(216,1098998720098902164),(217,9408979025203170099420),(221,15238051027666000945239),(222,1121528813467713696),(224,140203236384913),(226,1000352270494138392211066626080),(228,18611342099260499994968268333807779889),(229,1711436584253612092),(230,4649056922773817245740),(233,1013429777087471762),(234,12483674284),(236,2576175538829649066693219435855937),(237,841892317138354110433968857093),(238,118761685876904),(243,38085332759438776219418673),(245,67132261031769992436841700808414363654),(248,34894767858756870265132534910787480476180216758316),(249,11275526230),(250,1148538314254712982),(251,1000352270494138392211066683424),(253,13577312602188096593959),(255,886461786031288140784654999584),(257,140204444614881),(259,314465182133603519358027694100),(260,42207532655818064186526375102639046791),(261,77380661420846272885686447),(262,42540448221151261524202166818721923276),(263,113260906021007),(265,314470926191642825358326612016),(266,435582533445409076593525453312685498605600),(267,51177428023221085793878941840464576518),(277,1153057859149947040),(279,132503634845841),(283,1153045214162190541),(290,139104932864216),(291,37782916796576830470152224),(292,131956026753228),(293,314474552489441271389002047513),(295,631424382291869182459486142654),(303,139104865665236),(305,131956496613585),(306,12581242467601325924372),(307,38388006967746293205286972),(310,2039860),(312,1031443075212312709),(314,631424382291833152558794416260),(320,1540298698364862486),(321,623995533130296754883379380420),(323,9002984002601520496819),(325,37783433377473435775156301),(326,14020088513050473570349),(334,11806479192864682352657),(338,14093884498192760496175),(340,1022576860013929463193937829926),(342,9150575971239510319238),(343,932333093527847048),(344,25692699239116721896062996),(349,140202162692303),(352,7221231096757792477544315527307269),(354,626473226486808366750536974510),(355,8322211925),(356,1148539963320828054),(358,77380661434362020107092159),(371,136903761657942),(372,1139543211977121997),(374,108311694327940),(375,109411205955716),(376,116008275722372),(377,124804368744580),(379,1117009819536326801),(380,8194407950801318875095517702299680),(381,1459212463857246212),(382,9445849982156702089420),(385,139104328851662),(389,8523368657785120669832),(391,19647332230744382502076436),(392,500914421643819640010615308132436888911916),(393,9335174021314206458072),(396,756683909819277361),(398,13503584177088541343790),(401,38388006945207401125904416),(406,34156213151735781605679149),(408,15101255893),(409,232759023736076107084845989908),(410,9187577545774966227040),(412,7674566190327542120583),(415,9003002017000365596820),(416,139102718173317),(424,1567320846489067604),(425,314470018906806646047871598609),(426,15053020595190753755202),(427,9445746396616157626528),(432,9408974517204422500559),(433,14499438108649850052614),(434,8194885799887723414043628885344281),(438,139103590695117),(440,15385147574503235821645),(442,118761014739080),(444,77380587606847829990662357),(445,3133427582613444021527793220651792040836218912),(447,126035128867289459990233148),(450,118211795853459),(452,9408771827179080302737),(455,1387141674538803220),(456,1130522268021588116),(464,9408807865323961450646),(465,1581224),(476,980563370873363775201135149088),(480,96725429056282854917668884),(483,14430101657),(487,8892253978219376681096),(491,72846082459336082153635976),(492,911231467481445198121057140781),(505,517282369375194297971451155817807286337568),(507,63145226128563981892316692146670911564),(516,1376358),(518,1013431976244936864),(525,136897586798653),(526,8449599696438547841192),(527,15101272232),(532,8191336271657402204310),(533,123709823836305),(538,123709488152729),(541,7859177758897701101629),(548,77682855991268429306069103),(549,1153060608063275196),(554,1153060609606721710),(555,16711483416),(559,1135044009724805217),(571,262472305979671137239970709570),(572,15503999111),(573,1000352270494106844473351045152),(574,307041169708493863709275947074),(575,1004422578101125288),(582,123709353992340),(585,1121488671896674325),(600,311992929976338370548002816066),(601,311992929939422362203222278210),(608,77380587629366377950445736),(609,279807698323392388059114111008),(621,12986944728738600443921),(632,3468379716618840866835),(636,51177427936563469212387987540404125700),(638,15436906723),(640,9335183028513058496708),(644,8702163913194689032935436039241760),(651,129757741613220),(654,1823994134176776196),(657,1711436585125814331),(660,7261734054629726982670368962789446),(663,139104932995285),(674,14020097521898996146268),(687,14020088513049668362285),(688,277331515939669825596911108140),(690,37480722248663321169739820),(696,972895730300821651),(701,108203030288100962368938063),(710,262474421489161483201370275844),(714,125909249728676),(718,124834577955048838641868832),(725,119860794556561),(730,279807698175895012607363776544),(733,96718235024267886302036000),(734,2576145827361974932342054689685536),(735,279807698323500492044639010848),(742,14093884491596093415511),(743,15503335559),(754,1896082519909613618),(783,140203236565167),(784,14352134411077055889466),(789,140204578291884),(791,123709488226454),(793,307041169708493863709477290050),(794,1711436585126027349),(801,15089733919008555704326),(802,139103590523025),(804,1153060608667254972),(806,11363577188362718978073),(808,6510967953698156456450646360850464),(809,1148557009576927452),(811,1031441426616467592),(813,111225344864159682556985361),(819,9408879927316113047702),(820,77380661420845722727334094),(847,17114554581),(849,3449113),(850,112710680453255),(851,1153045214430666897),(852,33853833920188962826453008),(853,3318039),(854,1842008532686258180),(856,15385147558008749203476),(859,3547445),(862,1013431976714739857),(863,3318025),(865,3481873),(866,3547409),(867,1769972931565568044),(868,262470492258846274375257702404),(871,16980549716),(872,3350807),(875,1261089811427696662),(876,132505782591621),(877,3514649),(878,3547417),(879,12618036868861837647879),(881,1540282755445891091),(883,3252517),(884,1153060608197492941),(886,3252519),(888,309519165997544756919495245870),(889,14499618272979467206722),(890,1013431976714764433),(891,1783483730447679532),(892,14942340130748496445506),(894,1842030525603495980),(895,1878068121400131634),(898,3219805),(900,13023964316573926596628),(901,1787965337157812228),(902,111225861386506744799698991),(904,124523528879920603478753297),(905,3350845),(907,124825649627337670323806215),(908,92368775725188),(914,3547457),(915,267919558568477607174841064820129082938210620164030496),(916,15053475467550016503874),(917,32040223973969267557703684),(918,107),(922,111225344855152483302383633),(923,15101255887),(924,1139548160047939758),(926,1085494515333382294),(928,1153060609539637461),(929,1143994578694602878),(930,122060287959238),(932,1098999269854716051),(935,3416405),(936,1121526064957112516),(937,10330559516384881221654),(944,3514711),(946,119687567288493311217205314),(948,13429788191944442880044),(949,8276094665860639745236720230613024),(950,1153045214564941969),(951,193),(952,16913473660),(955,29319919473846178935898120),(957,3514721),(958,37783101291044111051563044),(960,136354073264332),(962,3416421),(963,3449189),(967,309521886228302928163606331430),(969,3449191),(970,3481959),(975,127008694296791),(978,2271904730338006202848682145497134),(979,633901773896676373164203933900),(985,3481969),(986,13208364209916567142451),(987,1661881595122647120),(989,139102583947432),(990,626466879072902621076550877348),(993,32039670540121858879045636),(994,15384967400829514850324),(996,1720444883154198590),(998,1873533183275270176),(999,123314603042287727034376258),(1005,3383655),(1012,111225344864159682825822285),(1022,8276094660117651752209828521984032),(1023,1067471872701530248),(1027,13023815693936053395461),(1040,16980336855),(1041,4612100396326712680473),(1049,12544200349122673680409),(1050,1076479072627450006),(1051,37783433354935644885319712),(1053,12544168821173281521669),(1057,12987079838376621940768),(1059,140754200338657),(1061,136349240836228),(1063,1139529467276443853),(1068,8892109854234201129096),(1072,1117007068609527953),(1078,479174070493839378320782106385083955093524),(1079,121510330744965),(1081,5132063721736688662495436910100668),(1089,12618036870511105556559),(1091,1139548160517644349),(1093,1540282755446382614),(1094,279807698323500494243930701892),(1096,28412966809682178847457288),(1097,136354408882380),(1098,3383639),(1099,3416445),(1100,37782916796576829731733536),(1103,37783433323428041827393568),(1104,11806479192865823432752),(1105,14093884496544566927422),(1106,8302034752147771941024),(1107,9445746394417000456352),(1108,1013430876867526816),(1109,11806425167262682431505),(1111,1148557009912430812),(1112,126034501659974902866935813),(1114,3383679),(1118,13208364209916567396422),(1121,1121528813736173783),(1122,13134644792563942072388),(1124,137454054760658),(1125,29319919505397767626555414),(1127,123709823836368),(1128,139104932995287),(1131,1855536379099480096),(1132,11806425149670160539665),(1133,4169401061503622692881),(1134,102762568938409255967694868),(1135,1860038328989663302),(1136,10367642179909597126688),(1137,122060220498065),(1138,29319919527907518755242016),(1139,19647332235247982129446932),(1141,1720444885033402462),(1142,3449173),(1144,13208440776058035019846),(1146,108505778346419773397311553),(1147,15101255815),(1148,3137857),(1150,38387896273750158727315488),(1151,239478005787934450217542915456459301486157282133819396),(1153,1720444884026400827),(1156,262470492037476332793191841836),(1157,118210855846020),(1159,14093884491596093440062),(1160,1139529467276443796),(1162,3416373),(1163,1153060609002676412),(1164,18135842874288826065534996),(1165,77077876473537965256589472),(1168,118761685926023),(1169,119861197504711),(1170,38388006967746293205090369),(1171,38387453479834795660148768),(1172,38388006967746293205270608),(1174,7261637493191042538686624377397346),(1175,1153060607593250925),(1180,140204511707358),(1181,20937633108370245921905885530626293826),(1182,140754602909886),(1183,1148539965535903891),(1186,1148550411231936725),(1189,38388006873149807692054560),(1190,1148557009375387855),(1191,21103766337811040899765554716277588012),(1192,11843381705806361255968),(1194,945894393560867997995703713862),(1195,3449175),(1198,9187577550725990121598),(1207,12618144956902162448454),(1210,16980091054),(1215,1144031964371361887),(1216,1711437685778513980),(1217,9335178530961013309619),(1218,17181909205),(1220,37783433354935644281241632),(1221,9445881515601102094555),(1222,14020088513050473668653),(1223,1148557009375371469),(1224,762659319474267695125717221380),(1225,1441249191900200992),(1227,2031680),(1230,1153061708514443436),(1231,51344007512730298545539453113579569196),(1233,37783433354950489835978772),(1235,14610298737421724516418),(1236,2031809),(1237,140202833780944),(1238,986405429000274068),(1240,9445881515601102069975),(1241,11363577184513824161817),(1242,131955690741894),(1246,9445746397715736731808),(1247,1751936540138848260),(1248,1126034062429560979),(1249,314468808911066865745063632902),(1250,555406626740433578801424519068819323617297),(1251,11363685274753373151252),(1253,1745043),(1256,11363577191111498047513),(1262,990910679572709445),(1264,19647258394216945212899348),(1265,1441240395807178812),(1268,14093884496544566927454),(1269,13245334269153927553118),(1270,127008962560166),(1271,1148557009912447198),(1272,1720444884026613847),(1275,12987016787981436035104),(1276,14020097521898996146236),(1278,279807698323500495343442067494),(1283,14020088513050473963580),(1291,1153054011597529264),(1293,13208364209916567396390),(1295,314470019275912684102266372134),(1297,119860593524904),(1300,1148548762098712766),(1301,136353871487108),(1302,115464222261428487545389103),(1305,3099395315889445421062),(1306,122060220833942),(1310,1459212464192790532),(1311,886471457437845056170932953120),(1312,13134568226422474448964),(1321,115465402853036562720612384),(1322,118210252128422),(1325,19647332235236435579551764),(1328,37783433336941040001228877),(1331,136355616866513),(1336,122408425186410819356295234),(1337,12987070831176427241489),(1338,8523395679381877997718),(1340,118761685926095),(1342,8412688191692588777604),(1345,1387190604416909365),(1346,77380661434356521609445582),(1352,11806208974138261053457),(1353,1148550411634622662),(1356,14020088513050138124341),(1358,756688859836784772),(1363,29319919527919614859411478),(1368,1661881594988331040),(1369,118761685311583),(1370,309514329740872988338164072470),(1371,92369245610118),(1374,11275526276),(1381,131957436235919),(1384,13134590746619634556964),(1389,14020088505352482988085),(1392,120960776315013),(1393,8302034753247350751377),(1396,140203236540623),(1398,9445881516150522241214),(1408,36875853429412795251048468),(1409,1148557009912316094),(1410,1080994217999245484),(1411,2150098842092411620113823582699524),(1416,15053034108739421585474),(1419,12987016787982039588881),(1426,7969930297429825101957),(1427,1153045214430691536),(1428,1013431976714764496),(1432,38387453493361538668937248),(1437,16644120592),(1442,96718677692073663508422681),(1446,136349240860804),(1447,1148550411634393254),(1450,123314344747336099095494722),(1465,1031445275242807444),(1472,2941237),(1480,123706870472837),(1485,9445818456959444811989),(1491,1022438075987951764),(1492,1585320401457225760),(1493,12876304794493026664514),(1498,38387564200851427920691238),(1499,2435051291319650533380),(1501,3910970977696532979718),(1508,1148555359906676908),(1511,14093884498193834369086),(1515,101552757571491348361781273),(1516,15089914069593136472110),(1517,4612122914324849532953),(1518,11806353092076257017881),(1523,314474553079777614144354091056),(1524,1387177408666705956),(1525,12987016787981905371153),(1527,6896247072203837819571025601413124),(1530,15089828501747556081668),(1532,18777495616067495222851165422361100332),(1533,14093884498193834369118),(1540,14905541226988472623148),(1546,15237452008780970213426),(1555,172881056005580874663032708443925809012742),(1557,247614304797877565876598923268),(1559,11363649248705133256724),(1562,14093884491595489198127),(1565,119688268305299409180672066),(1568,14905446628856040955950),(1570,13134550211474074664996),(1575,10330320810210796642311),(1577,1564844),(1580,1932095923027591238),(1582,124807321796758),(1583,11806425149670295044143),(1593,16644235396),(1597,1384500),(1598,136354543149262),(1601,140204377366732),(1605,2150175607069896720337864199553028),(1606,3023169),(1608,8438495061204280295303905735229444),(1609,34155954870289456265691158),(1615,1148554259522642124),(1622,631424986754742959875395158166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4162548583031d 0x21ac014809500f1 0x1fe4016800f007a 0x2dc029886301a2) (w 0x84405040958116 0x24e4053873901c6 0x21fc31180d3016e 0xf4435808b020a)) (q (w 0x1e40298863005a 0x21ec06887f9001e 0x1743bb40a18052 0x33c0db8594814f) (w 0x2dcc5d385f90252 0x522067c0d1060a 0x56409680cf00a2 0x24e41678acb195a))) (q (q (w 0xf400480290c46 0x25405b802d001e 0x3443fc805310c6 0x27c4284872280a3) (w 0x12a405bc583038a 0x2fd428e805110fe 0x20e405080ef01da 0x212404588b5012a)) (q (w 0x1e4044803110e2 0xf4435802910f6 0xb4007805310c6 0x220a028c0d10ff2) (w 0xd5406788871506 0x320c1b384990ae6 0x1dfc35b862301d6 0x1b8c35687cf09be)))) (q (q (q (w 0xf443586df0112 0x21c4424802d001e 0x14c43180d10ff2 0x1e4018802910f6) (w 0x2dca045c0510942 0x4541ed80c1093a 0x1dfc36e808b082a 0xc443887cf09be)) (q (w 0x1b8c356802910f6 0x21ac36f88490112 0x144250802d007a 0x3c03c805310c6) (w 0x29a045c0d10ff2 0xea432b409581ae 0x33c44380c1012a 0xc5464184990ae6))) (q (q (w 0xf8c04b841301d6 0x2dc43f86230116 0x2401888711072 0x1ab445a802910f6) (w 0x1b8c4df86bb0a3a 0x225436f88490112 0xb4007803d10d6 0x14c43180510942)) (q (w 0x26a406887f900f2 0x188c33182cc801f 0x11f42268248807b 0x18c401483f50c8a) (w 0x21c44248657073a 0x2ea426e802d0012 0xeac1d48b170fd6 0x1fe4007877309be))))) (q (q (q (q (w 0x144250803101a2 0x2603c802910f6 0x11fa007c68115d9 0xcc21040318992) (w 0x29e449080310492 0x10bc1f3852f109e 0xcc440640319032 0xc640c803108be)) (q (w 0x1ed2019c4bf1019 0x1e4c17082590b72 0x1f7c39286b7006a 0xc5c4f487e50fba) (w 0x1462c18617095e 0x149415b831b0041 0xb7417089f90b72 0x1c9444b80350f26))) (q (q (w 0x160c3f287dd0fbe 0x8612c82410bc2 0x200c4c486f50631 0x185c40c843f04f2) (w 0x173423b40538922 0x14c2ad85590042 0x135c1fa88051026 0x200c018880b00a2)) (q (w 0x2064005881104f2 0x267c3eb828c8043 0x1bc203cc6170d6e 0x1f7415b80530b9a) (w 0x964358894b0482 0x160c03c80510042 0xc4405800b1022 0x201440c82791006)))) (q (q (q (w 0x6c40e940219026 0x12443008749080e 0x1f9a028c819087e 0x304010815d0dea) (w 0x9e4401826d00a2 0x10fc248816b09d6 0x2062010c7ed1032 0x86010805184fe)) (q (w 0x14e40c868f1735 0x8601088170922 0x5ac0cd81d309d5 0xa6c0d884910e92) (w 0x200c30080210876 0x8640c843f04f2 0x206421f860112b9 0x98c27440218042))) (q (q (w 0x1a1c247831300a6 0x206421f80210ee2 0x14e4c288188043 0x16ac09e80810671) (w 0x9c3f3806302ce 0x203c29e80f5157a 0x160c4bf82791006 0x205c22080150682)) (q (w 0x2c40880530d0a 0x12740d9881d0062 0x1804010880d005e 0x39c03b40899032) (w 0xd04044830504da 0x2034017849d0882 0x5ba010c8190042 0x2064182826d093a)))))) (q (q (q (q (q (w 0x714160851c80ef 0x22638d86d30f06 0xaa432c89031385 0x160c1968089116a) (w 0x2260b0853d09ee 0x6bc1438abd04dd 0x3fc22a87a7160a 0x188c339803d115e)) (q (w 0x5842788089103a 0x5406e80390fda 0x204c060849d0682 0x9e44018601100a) (w 0x2c40880311016 0x11042d880210942 0xf640c8077101e 0x822044c7411031))) (q (q (w 0x18c0b3813b0596 0xd0400a87e7157a 0x200c3008027093a 0x203c29e84a104f2) (w 0xc426b802100ee 0x224339881d0b06 0x2c4088441007a 0x9e40c826d1032)) (q (w 0x20642208687164d 0x1a1c1bc8263091e 0x180403b8027101a 0x205a013c5b11032) (w 0x9e40c80270a5e 0x138c273843f0839 0x9c017880d00a6 0x2772018c0211032)))) (q (q (q (w 0x10fc13388c50876 0x1f743c2881709c6 0x1a3c13c844911d6 0x2034029867d103a) (w 0x206c01084a1005e 0x20640058811004e 0x84018880e8043 0x202c1ee80b28043)) (q (w 0x1f9c0b6842b07a6 0x111c3f2872511b2 0x225c4c0846f101a 0x844048bfb0fba) (w 0x200c40c841b08ae 0xb9c49640278746 0x27a42ec88190fb6 0x160c32c810d0566))) (q (q (w 0x77c2e040319016 0xf614c822304ae 0xb541fe87690b81 0x264412c825b004a) (w 0x1e8c3738493007a 0x1eb401e86fd0dee 0x9b401887070e9a 0x240c2ee85db056e)) (q (w 0x160c40989e90cb2 0x8440482c71032 0x6d4308804e807b 0x192c32485f101d2) (w 0x87c2a882db0522 0x13e0fc82b70e1a 0x32c4d9883b1321 0x177c2f086f70dce))))) (q (q (q (q (w 0x204c496845700a7 0x2024163880b09fe 0x2062031c26d0042 0x193422b407785ce) (w 0x13c03b80630526 0x20642c1851f04da 0x1f9435b87251016 0x1f7c3c987dd0e9e)) (q (w 0x200c01e87e10f66 0xb1c40d86050746 0x13fc01380211012 0x202416381f2809f) (w 0x10c29240638042 0x14c1364043943e 0x1d3c3f286b71032 0x1f7c3c980430fba))) (q (q (w 0x204c2c184ff007a 0x206422b80211012 0x1fb44e8826c8087 0x2064010880900a2) (w 0x2f7402887ec80a7 0xa443248687101a 0x1c3410f855105b6 0x13c15980530086)) (q (w 0x1adc392881900c6 0xf43f087b30fca 0x9c40d83a31006 0x124c12e404389fe) (w 0x17040ef81e104da 0x20642c180430446 0x1f843d987e50d6e 0x20241d18803007a)))) (q (q (q (w 0xf627f80270042 0xc5412e8b810a59 0x10940bf8291033a 0x13d428b864b04de) (w 0xc042f785f70bea 0x434070836d0ae6 0x16f4159826d0196 0x914406858302c2)) (q (w 0xe8c4018819086e 0xb1c405881b0c0a 0xf40108809004e 0x1302013c81908ae) (w 0x117c406403d8d0a 0x1a3c42340439186 0xf4017880d009f 0x9e01388171032))) (q (q (w 0x288a029c3a31005 0x22bc26684c70ae6 0x17fc01781b30f76 0x9c40e80211032) (w 0x1de33e881880c7 0x2064044c67d108d 0x9c40e8063101a 0x18a41f688c8804f)) (q (w 0x22e15b8c3480c7 0x278a013c0270811 0x1a1c32384ed0522 0x2f3c32a881b0c2a) (w 0x1c9413c88030b06 0x3ec3d688b50f72 0x10cc2c187ad0fb6 0x28610f85c4812b))))))) (q (q (q (q (q (q (w 0x233a01ec03d0085 0x17d404e404387a2 0x103c17380270942 0x128404e40a79032) (w 0x206420782e7004e 0xa0c01587bc813b 0x2ce18485ff04e2 0x1464491802b0ffd)) (q (w 0xbc418487510166 0x2741f783ed1566 0x17fc01e82e7014e 0x103c01384a11032) (w 0xbc044880c8057 0x8401587bb1032 0x8940ae8044807b 0x6f437a88170fce))) (q (q (w 0x9e4401800b088e 0x128402887ed008b 0x20340b58809058e 0x843dd8819005e) (w 0xac405803d103a 0x24c02a4027804e 0x127c17381dc8057 0x206401780010f76)) (q (w 0x601380211012 0xf61c3829b07e5 0x1f7444b841b1301 0x200c013846513d2) (w 0x185c005881104f2 0x20642ff841f066a 0x20241638001101a 0xdc41fb40518042)))) (q (q (q (w 0xb1c1ee874f112e 0x1fb4065826c8113 0xadc378827f1346 0x2243ee88a31206) (w 0x9c23284ff100a 0x185c13c880307ba 0x2c4088583058e 0xcd402884af095a)) (q (w 0x202440c85ff083e 0x146000880d0042 0x2064028804f102d 0x2062027c001101a) (w 0x1214511405184da 0x44068027092a 0x206c1d180de8113 0x11940108809092e))) (q (q (w 0x1fb4000880d004e 0xc24592405180a2 0xeec31780f90e32 0x125424280891246) (w 0x202c21880510202 0x9c000880d009e 0x248c1dd80d88003 0x8424a84851446)) (q (w 0x22a2013c4390002 0x3f408e84350676 0x9c0b88439156e 0x2a7453e402791ee) (w 0x10e400080210ae2 0x245c1058974809f 0x6ca028c3c90ada 0x22601785fd09a2))))) (q (q (q (q (w 0x1f9c18c87db0e21 0x10e418a807311e2 0x203c29e8027101a 0x1b402785830002) (w 0x2c408843901fa 0x234440b82791006 0x2064044881d005e 0x13e0b28027101a)) (q (w 0x2062036c8d1005d 0x5041818089805e 0x13c013880d0872 0x1b60368818809f) (w 0x9e013880d009e 0x22a424288a50e89 0xf4421884bf02d6 0x362027c06d101a))) (q (q (w 0x8424a84851246 0x10c459484310002 0x1dc4c5406d897a 0x12f403682630f3e) (w 0x9ac41a406d809e 0x134458189ef150a 0x2c01782e70ce6 0x1b4406804f081e)) (q (w 0x240c150406d9032 0x1f8438981f707b2 0x1f3c53887250f5a 0x1e643ed87950196) (w 0x1c9c43684e109ba 0xdec2c1884313ee 0x1e143a7853d09ee 0x1fa41ec890880ef)))) (q (q (q (w 0x7fc48184a50956 0x1f6c45a80310f66 0x1dfc3b987790e4a 0x14f427b88051026) (w 0xc62c18001101e 0x12ac26c80a11211 0x22c5fc84de8127 0x1f841ec89030126)) (q (w 0x1dc3ed87950f5a 0xc442189f70e4e 0x202440288130f0a 0x203c29e84f70042) (w 0x1c9a018c5830002 0x160c01887750f22 0x204431884f70a7a 0x204c40c800b005e))) (q (q (w 0x103c000880f100a 0x1b440e804f102e 0x9c3f680211012 0x584029402f80a6) (w 0xbe01387ed005e 0x4407853d0811 0x2541884031902e 0x201400580651022)) (q (w 0xcc37a83191032 0x263431a8a990a46 0x10c401088090a8a 0xe8c401802f101a) (w 0x440785530062 0x207430b804f102e 0x1284022403380da 0x2064005881117f6)))))) (q (q (q (q (q (w 0xcc3e588b502d6 0x13c40b80270fda 0x207440d802f101a 0x764204402780da) (w 0x204c40d802708ca 0x205c2078001101e 0x200c036881d009e 0x5ac1ab40278746)) (q (w 0x203401384970d0e 0xb82013c819005e 0x832017c0990136 0xce005868f06c2) (w 0x121410684b709d1 0x288a027c3d106b6 0x8dc00080210066 0x420f83d1009e))) (q (q (w 0x2064347800b0f76 0x112019c0270042 0x5ac06289a308ca 0x12bc145831b06aa) (w 0x207430b8925095a 0x201440984a10406 0x200c005881107ba 0x205c2a9881904f2)) (q (w 0xb1c000880f0066 0x8440480271016 0x88c14a80ae808b 0x99c2bd87dd043e) (w 0x23d42c188eb02a2 0x2072027c2c70aa6 0x204c022804f0406 0x2044000880f100a)))) (q (q (q (w 0x206413c88030016 0x9c40580211012 0x115c0198031102e 0x22440640019032) (w 0x8401387bb0002 0x862b982488003 0x212a013c9eb11e1 0xc6000806900c2)) (q (w 0xce07e80f704bd 0x2022cc7b0001 0x1c4000404f8356 0x18613e800080a7) (w 0xd12032c4ab09b5 0x6b400040698db2 0x1c60d3800080db 0x203bc00910d1))) (q (q (w 0x70c00040898352 0x24e0e580cc8117 0x1a9204ac3d104c5 0x10f4453409982ce) (w 0x2862a08560813b 0x1b22053c5430f49 0x10e403940af85ca 0x8e172802280e7)) (q (w 0xd2005c00b049d 0x132c48d40358536 0x2de23482468167 0x35a062c6171459) (w 0x58405d40cf876a 0x32606481da8177 0x2068c2310001 0x62c00040d38466))))) (q (q (q (q (w 0x36611d800081af 0x206ec2290001 0x1d400040df8372 0x19e033800080eb) (w 0x2070c27b0001 0x64400040e38346 0x6037800081cf 0x14da037c54103e1)) (q (w 0xbbc29940f7809e 0x1d0c17980b90b32 0x3ee030884a81f3 0x3f60ae829d08f5) (w 0xee411384711389 0xd8c38586ad0e06 0x24c10b80c70186 0x2d140fe81610536))) (q (q (w 0x3640ba83d68127 0x6c12d40ff80fa 0x13e2080c0c7022e 0x46c01d801b0782) (w 0x7e4065875304ba 0xaac4ba80db1072 0x1b7439288710522 0x1e5c4aa40db8d6e)) (q (w 0x248415641058fc6 0xf9c24e842d1222 0x30c121825a8213 0x43e4378ae08217) (w 0x1b6195806d0a71 0x1e208ec3270615 0xa5c1c741238b06 0x105c1c58414824f)))) (q (q (q (w 0x2861b980a08257 0x13e2096c04f13d9 0x972002c0050186 0x12a436f41338286) (w 0x35e06b808a826b 0x175a036c59900d9 0x3ea09bc56b01a6 0x360098011001a)) (q (w 0x32b2008c43d1379 0xd52009c4d1059e 0x7d400640a38146 0x114460a41418742) (w 0x3c49e800c8287 0x23c006400f8d02 0x2084028800c811f 0x1463118675129a))) (q (q (w 0x196a0a2c0d301e1 0x67c4c84149844a 0xfe41fd846d004a 0x21cc2d38020829f) (w 0x2084098812f0e72 0x188c26889390c0a 0x22a2010cacb02b2 0x11940b58063012a)) (q (w 0x3c0a2899c80c7 0xd2c24288a4801f 0xf4c03a86f502ea 0xdd4124412f8862) (w 0x192c33082c48263 0x14e42f485f70896 0x5164ba86230a6e 0x19e033800101f1)))))))) (q (q (q (q (q (q (q (w 0x59c04080d10155 0x23406e821881a3 0x1c62d2807105a2 0x19a407586d70721) (w 0x92417f842d146a 0x2a206ec2bb1362 0x23e0b383cf011e 0xf1400640a981b2)) (q (w 0x3606c83cf011e 0x16fa07cc241061d 0x13c0a241518b12 0x32b40a081cf064e) (w 0x13443118167027a 0x5220a0c2cf021a 0x5043f588ab191a 0x188c26889390b02))) (q (q (w 0x17920a2c06110fe 0x18840a783fb0a06 0x1b041f082430216 0x7c02c807b000e) (w 0x1d4c4e883c1013e 0x1adc362874f0236 0x12cc1c987250dba 0x16d43dc87af0f62)) (q (w 0x160411283b50292 0x13440a086710fd6 0x2124207872d0c62 0x32c030887f0c46) (w 0x119c0a282b302c2 0x3843fc846508da 0xeac051407b80c2 0x81c09f8b31124e)))) (q (q (q (w 0x614435413f81f2 0x171c2e285510b06 0x85405187210f66 0x43409f84ab09b2) (w 0x3e403088490d32 0x119c26b82d308ca 0x1ec327872d08da 0x5420a2c1610196)) (q (w 0x71432486f90aa2 0x137c3bf872501b6 0x21a20a4c84902c2 0x24544498c2f0c8a) (w 0x7140eb871d11c6 0xed437c89090fd6 0x53e424872d0756 0x12ac10a80a30ca1))) (q (q (w 0x212434c814f0292 0x51415a82b700c2 0x119c26b82d308ca 0x1ec327872d08da) (w 0x1fe203dc1610196 0x1ec0a2c06101c2 0x1ec030887a80f7 0x1c944c980aa80f7)) (q (w 0x1dfc0b383cb0106 0x236c26f8b3b0fd6 0x526012872a8157 0x53e39286b70781) (w 0x1b6c48a87230169 0x208400640b58daa 0x56c0b187eb00a6 0x14e2f98982801b))))) (q (q (q (q (w 0x360b0800d0ff1 0x1f1412e8c2f0291 0x23c3f54149922a 0x2a4410d808f9676) (w 0x2f640a4871d05c2 0x11b42338b551212 0x299c065884910e2 0x1f945298a3e82a3)) (q (w 0x1cf20aac77f0f32 0x13c59d87eb01a2 0x55426f886b075a 0x3ea0aac4ab0efe) (w 0x3cc0acc089015a 0x302401d8a550d56 0x53c08d875300a6 0x2140aa86dd01b6))) (q (q (w 0x5441c187810ada 0xadc086882114ce 0x21c420782b3056a 0x32c028887f1092) (w 0x1194468800d028a 0x5243e6415b80f6 0x119c5aa890917b2 0x2cc20b2c0f908da)) (q (w 0x89c2e883ad0b02 0x15b439282df0436 0x2084533878102aa 0xe0c00685b1021a) (w 0x1c0c028887f0956 0x12ac10382990d8e 0x21fc424887102ca 0x32c0ad80f900a2)))) (q (q (q (w 0x1ec468800d028a 0x86c10e808e82ab 0x15b4042408f94ce 0xbd41a389231216) (w 0x3cc3e180ad07f6 0x46c02b803b0192 0x1c7c48a874f0d46 0x23c5ee80bb0e3a)) (q (w 0x21c4207882114ce 0x2d5436880cb001a 0x2124438846d08ca 0x208404740ad828a) (w 0x2b42558593124e 0x340ad8155011f 0x1ec468805110fe 0xeb414c86a880f7))) (q (q (w 0x163c5988207124e 0x2b607c81650956 0x299c59d80a90fd5 0x1c0ac8a548153) (w 0x1b7406d875300a6 0x1ddc3bf805900b6 0x21405483ad09be 0xe0c25587810ada)) (q (w 0xad44108a6702a2 0x34424840f0566 0x32c028887f08ca 0x2f643ce4053828a) (w 0x2b4255853f040e 0x2124438805302ca 0x21fc03d800d0b62 0x14e0a280cb00a2)))))) (q (q (q (q (q (w 0x21fc02982b7011d 0x1592006c00d00a2 0x78c1f0810b11ba 0x27c2e18059000e) (w 0x1b0c3d9811b003e 0x1c8448a874f0d46 0xe4c05d871d0e3e 0x160405582251156)) (q (w 0x50449c87810fd6 0xe0c1d584d11042 0x514065816501f2 0x11b43188465081e) (w 0x21ec424887100f6 0x4a00fc623001a 0x21ac29e88690042 0x1344311893910f6))) (q (q (w 0x13c53a4013821a 0x13440868013064e 0xb4c00f80138566 0x7e006807b09ae) (w 0x3172010c73910d1 0xc9c02780f70cce 0x3ac010853d10d6 0x51406586230176)) (q (w 0x7c0fc821f0026 0x1ec26b82d308ca 0x170a009c00d10f6 0x162c3d98975125e) (w 0x594051872103f2 0x3e425584d9042a 0x11b42338465027e 0x10a42fc826e803f)))) (q (q (q (w 0x44437480e31126 0x3da010c10d1042 0x21ac193804f18ba 0x43401088690a7a) (w 0x514065801f0566 0x1194009887f0d32 0x21c403d84d705a6 0x4e006887b1092)) (q (w 0x10e441083c70261 0x1fac3fc803300e6 0x4c0b181611676 0x216a006c061001a) (w 0x36030800d0212 0x4e435853d00ed 0x2b8449089cb01f5 0x216c1f38465085a))) (q (q (w 0x184006887d08de 0x7e04a84ea801b 0x86040807510b1 0x12fc0b58821003d) (w 0x11940068867003f 0x34433843100c2 0x1194021403380c2 0x14e030800d10ce)) (q (w 0x34433816b0455 0x18401980530d2a 0x21fa019c64f05a6 0x184433803300c6) (w 0x360308997001a 0x35a019c0bf1245 0xc8403440538002 0x43c000830706be))))) (q (q (q (q (w 0x85406e887e80c7 0x2cec26e811d0942 0xed439286dd0ef6 0x22643eb87d5075e) (w 0x21a414d855315b6 0x24216887d0d36 0x2124438800d0212 0x219c41c887b02c2)) (q (w 0x27dc53884dc80d3 0x1b74391877f038a 0x1dd45f540738db6 0xc058805d0e9e) (w 0xec35f86ab01e6 0x1d3c0648bee8007 0xc0e2871d122a 0x1cc08d87530076))) (q (q (w 0x24ea001c0cb02c2 0x27dc26e84e107be 0x1b743a7877f07f2 0x1d3c5f7405d8daa) (w 0x4f2039c775100e 0x1fac1d4807581a2 0x15c0398beb09c2 0x1743a9811b0076)) (q (w 0x34207810d09a2 0x21fc065884910e2 0x21ec034885b0006 0x2124438800d081e) (w 0x1fe43b7883902c2 0xf4270400390ce 0x225c391877f09ba 0xee36a86db0dba)))) (q (q (q (w 0x109406a83850065 0x18c4908a2b01f6 0xd92019c3e7085a 0x1941b48a710392) (w 0xffc26e84e11086 0x1c8c3bf83c113a2 0x1b6c36e89150e9e 0xf606581610daa)) (q (w 0x1c940a78a7106c9 0x13843ab83b10136 0x1c03980b109ba 0x1d4c08d805900b6) (w 0x103c41080a9007a 0x5844248871001a 0x2f6c43e80cb0b62 0x2f6c43e805110fe))) (q (q (w 0xc41c803310b6 0xe3b788670ff2 0xc2188497003d 0x1a5425e812e800f) (w 0x23643f581750456 0x21f414d86b10e3a 0xb4c006887b000e 0xcc442d80cb132e)) (q (w 0x10a003c7f90006 0xc003873718fa 0x14a001c06101c2 0xdbc446400781a6) (w 0x3623e863306e6 0x1f6c38b81790a4d 0x269c37681070f96 0xdbc1b5888c803f))))))) (q (q (q (q (q (q (w 0xf65d584748067 0xf2019c3730065 0xf6163844f0952 0xedc1a887050e8d) (w 0x7fc0fd8bdd02ba 0x286c5dd82b7043e 0x1bfc3c987b30482 0x1f7c3f0831b0e4a)) (q (w 0x173401387e50fba 0xf4006861d08a2 0x13dc019832d058e 0x176c62c403d8b06) (w 0xc5c2578027020a 0x24434803d0087 0x5ec12f886b0026 0x218c438884910fa))) (q (q (w 0xf643f87f90006 0x13dc2e68033003d 0x212443580130b06 0x185c001886310e2) (w 0x27e43e588b50aa6 0x1a9c433401f90fe 0x1fac00f804f0376 0x1c9445a88d9018a)) (q (w 0x21a44fc87d70f96 0xa6c3188465005a 0x7e001886310fe 0x30240a481811921) (w 0x974051824317ce 0xa6c09189d104b2 0xd5437c83dd0196 0x1db425080408067)))) (q (q (q (w 0x64c01a87eb0eb6 0x218c1ee80cb10e2 0x216c5ed88670006 0x23e445040418ff2) (w 0x2c0412080a300de 0x154c2ad817d1812 0x30ec37c80330082 0x32c1ee847308d6)) (q (w 0x21c4424801f10b6 0x18c434a861708ca 0x218c43f829b05a6 0x265c01e87f90006) (w 0x94615401f90f6 0x222c3e2825d0826 0xb442d80cb07ba 0x225c4ab8a0710d2))) (q (q (w 0x1e447587dd0fbe 0x7c1a78589095e 0xf4318829b0c2e 0x1fe44388849132e) (w 0xc431887f10f6 0x1c2c0c3825c803f 0x255c09a86e30c86 0x12a43f287df0d6e)) (q (w 0xebc3db87e88067 0x1c5c32188e6807b 0x236447e871b0bba 0x1062c1815d044a) (w 0x12a4433848f0d79 0x190c0f540518942 0x1ecc1db86df03f6 0x1f8401986b712ae))))) (q (q (q (q (w 0x243c5da87e50fbe 0x302402087eb00a2 0x1bcc37c83550e8e 0xcb44388849134e) (w 0x160c12f800910d2 0xce001886310fe 0x5ac20680f50129 0x10625084a910ce)) (q (w 0x10417c8bd70425 0x1d1c60482930146 0x212437986f90066 0x10c2c1832d10e2) (w 0x21fc12f800910d2 0x130a019c00310c6 0x10e0ae82250766 0x1fac1e981a115c5))) (q (q (w 0x123c21e804300a3 0x1fe4020803d10ce 0x24434855506ce 0x27f44e189268087) (w 0xcb427b815d044a 0x5401c80510b06 0x10401e8867087a 0x15540218293093a)) (q (w 0x4c438803306ce 0x97c00488690ff2 0x5ec435887f0b06 0x1b3c00f800310c6) (w 0xc431887d058e 0x317a00ac99710f6 0x1402019cbbb056e 0xbd44398887087a)))) (q (q (q (w 0x2b44622849d0aa2 0x904019829104a2 0x9c50d86ff0636 0x2443484f7065a) (w 0x1f7c39287850f26 0xf8c2e687e50fba 0xb4c00a861d095a 0x21ac0098583132e)) (q (w 0xb1c0bd825f0d9e 0x21fc43d887110fa 0x216a00ac00310c6 0x9405740279066) (w 0x24a44628ad114c2 0x4c434855309ee 0x18c443883f5005a 0x12bc013851f0c2e))) (q (q (w 0x22d4476878717f6 0xc43187cb0fa2 0x2740d08010804b 0x13c0dd886702da) (w 0x92008c00310c6 0x216c008886b0b9a 0x22d446c87eb1046 0x1a543eb87cb0e4a)) (q (w 0x265c169829b1302 0x21fc00f80150c62 0x21ec3fc800310c6 0x21c2bb83808023) (w 0x22c405788c4802b 0x154c08a86d50f0a 0x964da833e803f 0x290200fcc93003d)))))) (q (q (q (q (q (w 0x30c011805f0f16 0x7e6498553003e 0x17c43c084790049 0x19b42d185e70bde) (w 0x1284167869f0016 0xf2c03f400b89ae 0x59c3c080b9032e 0x1a7c4e581c10b9e)) (q (w 0x33c3f585cf136a 0x1a6c00884650016 0x216c14d84d705a6 0x5ec43e87f917b6) (w 0x21ec4cb800310c6 0x86c17b400b90d6 0x1f5c3f5872505c2 0x226431e83a9076a))) (q (q (w 0x2443485530016 0x21f414d8bdb10b6 0x218c43d886b02f6 0x1fe44cb81610006) (w 0x1c8c0ff81ea8017 0x1b6c48a87db0e2e 0x9608a86d50da6 0x1e5c183876102ed)) (q (w 0xe424e88bd0172 0x31c06186430b1a 0xd5437c80250182 0xc43188711092) (w 0x21a428f887b0026 0x961fa86cf0012 0x941d78ab10fd1 0x128c49c8581001a)))) (q (q (q (w 0x4c43888490942 0x188c4e0886909ee 0x13f41fa887d0d9e 0x584649851f0012) (w 0x36001886310f6 0x94c26f85bb15a1 0x1bfc3b9811504aa 0x225439286dd0f0a)) (q (w 0x114404b87630eb6 0x324c27b847d08a6 0x1adc080402582c2 0xf943bf858d0dba) (w 0x2a9c26e85e307c6 0x960b08025017a 0x643718735176d 0x1b7444a87b30232))) (q (q (w 0x1dfc3b987790636 0x15541d78ba91196 0x21c4424800d004a 0xfd4001886302c2) (w 0x21a428f887b0026 0x1fa4645400d8012 0x1b743c287ad0582 0x16043cc87910fb6)) (q (w 0x128420889390a52 0x3b407780eb09ee 0xeac46b4019859e 0xb045834025809a) (w 0x1e1437f87db03fe 0x1dcc39286dd029e 0x9e27b877f0eea 0x2e409c806b0295))))) (q (q (q (q (w 0x1e0404c8083136a 0x1fac0b38389195a 0x21ec26f8b170752 0x28cc12a8c44805b) (w 0x1dd401387850dfe 0x11342298451005a 0x21c4424846508fa 0x2443484f707ea)) (q (w 0x3bc075887d0c46 0x147c009802501da 0xc431887b02c2 0x5e42d98a1a804b) (w 0x310417d88e50a1a 0x2fd428e87310dde 0x1e143ed81ff0582 0x1dd43b987250dba))) (q (q (w 0x212401284dd0efe 0x4c1fa816110e2 0x21a427b851f10f6 0x218c07680ef0012) (w 0x47c2df40258006 0xd9c2aa83af1906 0x341678019004a 0x21f436786231382)) (q (w 0xc43188711092 0x21ec00983f502c2 0x147c00484fd10d2 0x1c5c0028036801b) (w 0x1f2c3ea82010d6e 0x2a643c788370fae 0x19b433786150b02 0x21c442484a1059e)))) (q (q (q (w 0x154c001886302c2 0xa6c3be81870306 0x2ad4238801e800b 0xa6c4388849000a) (w 0xc4318553016e 0x11c4011400582c2 0x22641bf8035009a 0x1dac3e787750ee6)) (q (w 0x2dc0c3800517ea 0xa6c2a9877d0d36 0x24434800d0c62 0x21c442483f50026) (w 0x218c26b82d310f6 0x1628f81610006 0x1442d8bdb058d 0x1fe400188630016))) (q (q (w 0x26aa002c9970022 0x219c008869f012a 0x9040f34009800a 0x2e48c8a5b13c2) (w 0x3607582cf02a5 0x21449c81e90c55 0x2943c08acb011a 0x2e44035807d055e)) (q (w 0x2cc3f5809504ea 0x21c400582cf02ba 0xa6c065864f10f6 0x208c0b584c508ca) (w 0x219c0018863058e 0x74095872a8027 0xfec36a875b022e 0xf740658265006a))))))))) (q (q (q (q (q (q (q (w 0xb1c411846b08e6 0x145c0738c728033 0x2cec0688337027a 0x642a887eb025a) (w 0x32c005815d10d2 0x21ec32782c70536 0x66001886310e2 0xc542e184b10831)) (q (w 0xbd443083470436 0x1d6c3d785810206 0x18ac5e4813d07f6 0x3440388265006a) (w 0x1bd400c85531676 0x2c0ae87eb07a6 0x21ec43888490026 0x11cc1ee80cb0c9e))) (q (q (w 0x1314232829b08d6 0xc43182c71046 0x2fd4394400b90ce 0x2e44308017041e) (w 0x32b4074804b01be 0x3409088711092 0x4e07582cf02ae 0x2e43c083090029)) (q (w 0x187c23c8ae903aa 0x1d43f5401589f6 0x21a42a980670326 0x49404a8013002a) (w 0x3ac00682c90242 0x21ec262816b0016 0x1443380110c9e 0x119423584730196)))) (q (q (q (w 0xb1c4cb87f91046 0xc431800910b6 0x261ea8860800b 0x1faa005c15f189d) (w 0xa9405340098012 0x1b4c47088b501ca 0x263c6418048801b 0xb3c51485348023)) (q (w 0x142cc84a1009e 0x1a04167800e8027 0x77c06286fc801f 0x22d439181271622) (w 0x1b6c48a86b1006a 0x45c09986d50da6 0x85c05040158536 0x1ac401a87230782))) (q (q (w 0x46c36a86db122a 0xc407f40178536 0x4f200cc10318e6 0x13c39e401f8972) (w 0x18a4134866c8047 0xd840f787810116 0x34c09b8a1701e2 0x96340899d07a2)) (q (w 0x1274020804910fd 0x21f4163825f0d9e 0x3022013c4a110c6 0x46c0a686d50292) (w 0xa6c05a402d8196 0x6c00e82b08063 0xb4018811517ea 0x1be41ee80cb0536))))) (q (q (q (q (w 0x6e411847306aa 0x1fac07580210279 0x103442d801b02ba 0x219c1e884a102d6) (w 0x9c25684af0952 0x21c40018863000a 0x764cb87f91092 0x4946298c7302a5)) (q (w 0x1fac05480d101fe 0x15c256801b02ba 0x32c257801d002a 0x12840b5840d10b6) (w 0x218c254886707a2 0x265c0018005004e 0x5642488710ff2 0x6e01d84710061))) (q (q (w 0x1d94238870914e5 0x8ba00ec05b0e16 0x1fac0b388610592 0x3ac07780ed003a) (w 0x272c00d811b022a 0xa6c25088711092 0x299c25384a302c2 0x265c5ed885b0d3e)) (q (w 0x5443f87f9004e 0x76002800310c6 0x2a645f485070a49 0x2fd414081cd063a) (w 0xd542c6821d0f52 0x2d141708a910df2 0x22543ed872308e2 0x1b6c01d8915112e)))) (q (q (q (w 0x58414d86d50da6 0x11c4023402189ee 0x4645fa802d86aa 0x2a4009886b0042) (w 0xa6c2d888711092 0x1a7c25384a302c2 0x21a4431801510fe 0x265c5ed885b0052)) (q (w 0x31c0028003004e 0x4e3fc801d0186 0xb602c86430059 0x21a400e80130152) (w 0x2f6c42d80290d3e 0x21240b084a3094e 0xa6c3fc886310e2 0x265c0018005004e))) (q (q (w 0x2d32009c01510fe 0x463e8781127e 0x4dc069836101e2 0x1a044ce83d1004a) (w 0x1401386310942 0x219c00a887f0006 0x113405440018026 0x13742ce802f08fa)) (q (w 0x1c7408d84df1752 0x1c3c48a86db0ef6 0x3bc15b82170e0e 0x21c44248333040e) (w 0x97c0148869058e 0x1fe44cb8161000a 0x4001886310fa 0x2f640c4850e8027)))))) (q (q (q (q (q (w 0x104c12885910a42 0x11f41f1814313e2 0x225445a877f09ba 0x1b5436986dd0f0a) (w 0x1ddc08d83ad0762 0xa640b084f7058e 0x7606c8860802b 0x1ddc00a83a90fd6)) (q (w 0xa443480010b62 0x272c0098161000a 0x21ac12f884910e2 0xc431887d02f6) (w 0x2a200ac7f9132e 0x11f422687c9184e 0x1dfc09a8ba909ba 0x1b744708895116a))) (q (q (w 0xb1c43888490da6 0x16441a9402582c2 0x1c2c28e86f71812 0xf5400e402780b6) (w 0x3bc01387eb003b 0x1400a8025022a 0xa64000816109e2 0x21c44e580130526)) (q (w 0x5ec435825f1092 0x265c001886310fa 0x194c43f40138ff2 0xb1c36780050026) (w 0x21f412f849d10c6 0xba417e40138006 0x4c43383d10d16 0xc43e825f093a)))) (q (q (q (w 0x157c4a74013800a 0x1dec3eb88eb0b3a 0x1c1c38786b7116a 0xadc15a889f042e) (w 0x212443f824b0c2e 0x3bc06685b110e2 0xa6c00081610666 0xa4434800310c6)) (q (w 0x4c4cb8bdb10b6 0x6a00ac0050ff2 0x3343bb811b075a 0xb8200dc29b02c2) (w 0x1c8c3bf8c2f0126 0x1b6c36e8915112e 0x960b0829b0daa 0x227c38d858d11bd))) (q (q (w 0x49c2ee85e311fe 0x9407680cd04b2 0xa6c0b0833301de 0x1c7401784de804b) (w 0xc638789150ef6 0x16c2d8802510d5 0x21c400d8031185e 0x5434f80a91092)) (q (w 0xa6c001886302c2 0x216c01488690002 0x143fc801317b6 0x13c0944025932e) (w 0xc412c8025047e 0x21c442480a90036 0x5434f80eb000a 0x5841998bdb10b6))))) (q (q (q (q (w 0x265c009829b0002 0x563fc800310c6 0x1c741918915138d 0x147437b80fd0442) (w 0x6e14d805b0e16 0xf4405480d1003d 0x15c00d801f8fd6 0x13c407580ef002e)) (q (w 0x16c443888490666 0x219c0018863000a 0x81c15a82b7002a 0x4009829b0ff2) (w 0x7a009c87f132e 0x219c3f58b3b0032 0x4c0ae8005002a 0x3a009c9970ff2))) (q (q (w 0x544338005098a 0x25c3fe400f8026 0xc6c44a877f0c86 0x224436986dd11c2) (w 0x1c9401740138232 0xc5420a88cb0ec6 0x15c205834707b6 0x5e192802a802b)) (q (w 0x51c04889751359 0x3d40d8833700aa 0x31cc04480170f02 0x272c17f830705da) (w 0x299c00a80a8802f 0x15c00b840b07d2 0x443888490026 0x127436781610182)))) (q (q (q (w 0x21ac00780cb10b6 0x21fc001886302f6 0x5600287f9132e 0x6616e8a911811) (w 0x25bc12a85211889 0x28f41f1814313e2 0x1dec26f84dd0226 0x254444a88b50f0a)) (q (w 0x32c38d871d0e46 0x1cc407784f70186 0x2200dc0c717ea 0x6c17080190436) (w 0x212400a80ef0a3a 0x30c063800110e2 0x584002802910d2 0x218c0bd886b1396))) (q (q (w 0x216c4cb887f0006 0x263fc800f0196 0xfa40548059004d 0x212402b80170816) (w 0x1faa00ac49d10e2 0x7e45ee813b043a 0x1c2c28e86f71812 0x5400980ef0036)) (q (w 0x212400482990526 0x31c060800110e2 0x1401488690186 0x216c24e86cf02c2) (w 0x5ec435800f0196 0x265c43f800310c6 0x1c6c07e40098ff2 0x13c00581bb0a3a))))))) (q (q (q (q (w 0x21c4424886b001a 0xeb4016400b82c2 0x2c2c680131196 0x31c2d888711092) (w 0x227c14d80cd0186 0xc431887f0c2e 0x21a4000899702c2 0x3c065885b0052)) (q (w 0x14004887d0ff2 0xd544a880fc8017 0x2c0778bf50a3a 0x21c4424801d0fd6) (w 0x227c06680c3018e 0x21a400081610c2e 0xa6c4e580050052 0x265c43f800910fa))) (q (q (w 0x32c42d800310c6 0x1032004c7f9001e 0xf44246816b0342 0x304002800910ce) (w 0x1fe400780cb10b6 0x1b3c24e80108013 0x3c065885b000a 0x21aa005c0090ff2)) (q (w 0xc5418b8ba71526 0xeb43c088cb05fe 0x13c5a7400d8706 0x2244010831510d6) (w 0x1194006802d0232 0x16c44388849156a 0x193c06180c70182 0x218c0b08001019a)))) (q (q (q (w 0xa6c01488690006 0x2a44cb800b10fa 0x3c065885b0d3e 0x3600280090ff2) (w 0x8c02780071095 0x185444f400780da 0xe0c2cf83551272 0x21c44248c830f02)) (q (w 0x148c2838be88023 0xb8454881fd0dee 0x1adc44b803f168a 0x1dfc3ba87730e4a) (w 0xd542c683ad09be 0x1c435801106ce 0xd8c38589cb0dd6 0x3407580ef17ea))) (q (q (w 0x31c43888490152 0x58400080cd0186 0xa4434800310c6 0x2c43e829b000a) (w 0x32c42d869f132e 0x600487f9001e 0x219c2468c9f1289 0x32c42d80090002)) (w 0x1fe4002800f0182 0x22806101c2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h78 h79 h81 h91 h92 h100 h116 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have good : Claims4 f s2536143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4017 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1140 21),Z2156,(R u121 Z2975 121)⟩,⟨⟨(R u78 Z287 78),Z4167,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u92 Z1435 92),Z2356,Z3298⟩,⟨Z547,(R u100 Z1750 100),Z2548,Z3545⟩,⟨Z900,Z1957,Z2806,Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4037,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1196,(R Z2217 u123 123),Z3129⟩,⟨Z391,(R Z1525 u14 14),Z2382,Z3319⟩,⟨(R u79 (R u78 Z645 78) 79),(R u100 Z1796 100),Z2600,Z3617⟩,⟨(R (R Z960 u20 20) u27 27),(R u101 Z1997 101),Z2841,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4082,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1242 57),(R u100 Z2263 100),Z3204⟩,⟨Z459,Z1588,Z2416,Z3372⟩,⟨(R u78 Z723 78),(R u100 Z1862 100),(R u37 (R u21 Z2710 21) 37),Z3668⟩,⟨(R u92 Z1032 92),Z2045,(R Z2881 u64 64),Z3854⟩⟩,⟨⟨⟨Z173,Z4128,Z173,Z173⟩,(R u92 Z1328 92),(R u101 Z2320 101),Z3246⟩,⟨(R u78 Z502 78),(R (R Z1632 u28 28) u64 64),(R (R Z2461 u44 44) u64 64),Z3449⟩,⟨Z796,(R u101 Z1896 101),Z2776,Z3722⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),(R u57 Z2927 57),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4023 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),Z2167,(R u121 Z2980 121)⟩,⟨(R u79 Z331 79),(R u85 Z1481 85),(R u78 Z2362 78),Z3303⟩,⟨(R u91 (R u79 Z555 79) 91),(R u100 Z1754 100),Z2557,Z3564⟩,⟨(R Z906 u20 20),(R u37 Z1961 37),Z2814,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4047 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1214,(R Z2222 u123 123),(R u121 Z3143 121)⟩,⟨Z404,(R u78 Z1540 78),Z2388,Z3325⟩,⟨(R u78 Z651 78),(R u100 Z1800 100),(R Z2618 u59 59),Z3632⟩,⟨(R u91 Z970 91),Z2011,Z2854,Z3824⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4097 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1271 121),(R u100 Z2269 100),Z3208⟩,⟨Z474,(R u79 Z1595 79),(R u79 Z2421 79),Z3410⟩,⟨(R u79 Z761 79),(R (R u100 Z1868 100) u116 116),(R u101 (R u85 Z2736 85) 101),Z3694⟩,⟨(R u21 Z1052 21),(R u100 Z2049 100),Z2887,Z3868⟩⟩,⟨⟨⟨Z179,(R Z4145 u60 60),Z179,Z179⟩,(R u92 (R u91 Z1372 91) 92),Z2332,(R Z3258 u123 123)⟩,⟨Z509,(R u37 (R u1 Z1677 1) 37),Z2482,Z3495⟩,⟨(R u79 (R u78 Z806 78) 79),(R u37 Z1906 37),Z2791,Z3746⟩,⟨(R u85 Z1106 85),(R u121 Z2096 121),(R u121 Z2932 121),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4027 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1168 85),Z2188,(R u92 Z3097 92)⟩,⟨(R u79 Z343 79),Z1500,(R u78 Z2368 78),Z3308⟩,⟨Z565,Z1758,(R Z2565 u58 58),Z3570⟩,⟨Z925,(R u37 Z1972 37),Z2824,Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4069,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1220,(R u100 Z2254 100),Z3158⟩,⟨(R u1 Z421 1),Z1548,(R Z2406 u15 15),Z3331⟩,⟨(R u78 Z701 78),Z1811,Z2639,Z3641⟩,⟨(R u91 Z980 91),Z2026,Z2859,Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1293,(R u37 Z2281 37),Z3231⟩,⟨Z489,(R u79 Z1599 79),(R u79 Z2427 79),Z3430⟩,⟨(R u79 Z772 79),(R u37 Z1875 37),Z2753,Z3710⟩,⟨(R u85 Z1062 85),(R u100 Z2054 100),(R Z2908 u116 116),Z3876⟩⟩,⟨⟨⟨Z184,(R Z4156 u60 60),Z184,Z184⟩,(R u92 (R u91 Z1422 91) 92),Z2343,(R Z3263 u123 123)⟩,⟨(R (R Z533 u15 15) u27 27),(R u101 (R u65 Z1703 65) 101),Z2486,Z3506⟩,⟨(R u78 Z816 78),(R u37 Z1911 37),Z2795,Z3756⟩,⟨(R u85 Z1110 85),(R u121 Z2109 121),(R u121 Z2940 121),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4031 u20 20) u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1180,(R (R Z2195 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨Z371,Z1511,Z2372,Z3315⟩,⟨(R (R Z590 u28 28) u44 44),Z1783,(R Z2591 u116 116),Z3613⟩,⟨(R Z932 u81 81),(R u101 Z1987 101),Z2837,Z3792⟩⟩,⟨⟨⟨Z88,(R Z4076 u60 60),Z88,Z88⟩,Z1226,(R u100 Z2258 100),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u65 Z441 65),(R (R Z1579 u15 15) u27 27),(R u79 Z2412 79),Z3341⟩,⟨(R u78 Z719 78),(R u100 Z1849 100),(R (R Z2645 u116 116) u123 123),Z3661⟩,⟨(R u92 Z1020 92),(R Z2034 u36 36),Z2872,Z3832⟩⟩,⟨⟨⟨Z146,Z4120,Z146,Z146⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2304 101),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u78 Z496 78),Z1614,Z2437,Z3436⟩,⟨(R u79 Z776 79),(R u101 Z1890 101),Z2767,Z3716⟩,⟨(R u21 Z1077 21),Z2061,(R u57 Z2923 57),Z3880⟩⟩,⟨⟨⟨Z188,Z4161,Z188,Z188⟩,(R u92 (R u91 Z1427 91) 92),(R Z2352 u14 14),Z3294⟩,⟨Z542,Z1732,Z2511,Z3522⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1936 101),Z2799,Z3761⟩,⟨Z1129,(R (R Z2140 u44 44) u58 58),(R u121 Z2944 121),(R Z3937 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4019 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1142 21),Z2164,(R u121 Z2976 121)⟩,⟨(R u78 Z288 78),(R u92 Z1438 92),Z2358,Z3299⟩,⟨(R u91 (R u79 Z550 79) 91),(R u100 Z1751 100),Z2551,Z3546⟩,⟨Z901,Z1958,Z2811,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4040,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1197,(R Z2219 u123 123),(R u121 Z3132 121)⟩,⟨Z400,(R u78 Z1529 78),Z2383,Z3321⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1797 100),Z2606,Z3618⟩,⟨(R u91 Z967 91),(R u101 Z1998 101),Z2849,Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4084,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1245 57),(R u100 Z2264 100),Z3205⟩,⟨Z462,(R u79 Z1589 79),(R u79 Z2417 79),Z3395⟩,⟨(R u79 Z751 79),(R (R u100 Z1865 100) u116 116),(R u37 (R u21 Z2716 21) 37),Z3670⟩,⟨(R Z1038 u116 116),Z2046,(R Z2883 u64 64),Z3861⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4130 u60 60),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1339,Z2325,Z3247⟩,⟨(R u78 Z503 78),Z1656,Z2464,Z3488⟩,⟨Z797,(R u101 Z1898 101),Z2777,Z3724⟩,⟨(R u21 Z1086 21),(R u57 Z2076 57),(R u57 Z2928 57),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4024 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1157 85),Z2168,(R u121 Z2981 121)⟩,⟨Z333,(R u85 Z1490 85),(R u78 Z2365 78),Z3304⟩,⟨(R u79 Z556 79),Z1755,Z2560,Z3566⟩,⟨Z921,(R u37 Z1969 37),Z2815,Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4049,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1215,Z2250,(R u121 Z3144 121)⟩,⟨Z405,(R u78 Z1542 78),Z2390,Z3326⟩,⟨(R u78 Z654 78),(R u100 Z1801 100),(R Z2619 u59 59),Z3635⟩,⟨(R u91 Z971 91),Z2019,Z2855,Z3825⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4098 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2272,Z3209⟩,⟨Z475,(R u91 (R u79 Z1596 79) 91),(R u79 Z2424 79),Z3424⟩,⟨(R u79 Z765 79),(R (R u100 Z1869 100) u116 116),(R u101 (R u85 Z2742 85) 101),Z3696⟩,⟨(R u21 Z1057 21),(R u100 Z2050 100),Z2893,Z3873⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4151 u60 60),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u92 (R u91 Z1373 91) 92),Z2335,(R Z3259 u123 123)⟩,⟨Z512,(R u37 (R u1 Z1678 1) 37),Z2483,Z3500⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1907 37),Z2792,Z3747⟩,⟨(R u85 Z1107 85),(R u121 Z2100 121),(R u121 Z2933 121),(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4028 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1169 85),(R (R Z2191 u44 44) u59 59),(R (R Z3099 u116 116) u123 123)⟩,⟨(R u79 Z344 79),Z1501,Z2369,Z3311⟩,⟨Z566,Z1763,(R Z2588 u116 116),Z3604⟩,⟨Z927,(R u37 Z1973 37),Z2826,Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1221,Z2255,Z3166⟩,⟨Z429,Z1553,(R Z2408 u15 15),Z3333⟩,⟨(R u78 Z709 78),Z1817,(R (R Z2641 u116 116) u123 123),Z3645⟩,⟨(R u91 Z982 91),Z2027,Z2863,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1294,(R u37 Z2284 37),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u78 Z491 78),Z1606,(R u79 Z2428 79),Z3432⟩,⟨(R u79 Z773 79),(R u37 Z1879 37),Z2764,Z3712⟩,⟨(R u85 Z1066 85),(R u100 Z2055 100),Z2909,Z3877⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4157 u60 60),(R u100 Z185 100),(R u100 Z185 100)⟩,(R u92 (R u91 Z1423 91) 92),Z2346,Z3291⟩,⟨(R (R Z538 u15 15) u27 27),(R u101 (R u65 Z1704 65) 101),Z2487,Z3517⟩,⟨(R u78 Z817 78),(R u37 Z1913 37),Z2796,Z3758⟩,⟨(R u85 Z1111 85),Z2112,(R u121 Z2941 121),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4032 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1182,Z2197,(R u57 Z3112 57)⟩,⟨Z372,Z1513,(R u78 Z2373 78),Z3316⟩,⟨(R (R Z591 u28 28) u44 44),Z1785,Z2592,Z3614⟩,⟨(R Z933 u81 81),(R u101 Z1988 101),Z2838,Z3794⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4077,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1227,Z2259,(R Z3183 u58 58)⟩,⟨(R u65 Z447 65),(R u79 Z1582 79),Z2413,Z3351⟩,⟨(R u78 Z720 78),(R u100 Z1851 100),(R Z2646 u123 123),Z3663⟩,⟨(R u92 Z1023 92),(R u100 Z2042 100),Z2875,Z3833⟩⟩,⟨⟨⟨Z152,(R Z4121 u60 60),Z152,Z152⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2310 101),(R Z3237 u59 59)⟩,⟨(R u78 Z497 78),(R (R Z1628 u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3437⟩,⟨Z777,(R u101 Z1891 101),Z2768,Z3718⟩,⟨(R u21 Z1078 21),Z2064,(R u57 Z2924 57),Z3881⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),(R Z4162 u60 60),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u92 (R u91 Z1428 91) 92),(R Z2353 u14 14),Z3295⟩,⟨(R u79 Z543 79),(R Z1734 u36 36),(R u121 Z2516 121),Z3524⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1937 101),Z2802,Z3762⟩,⟨(R u21 Z1130 21),(R (R Z2141 u44 44) u58 58),(R (R u121 Z2945 121) u123 123),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4020 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1144 21),Z2165,(R u121 Z2977 121)⟩,⟨(R u78 Z291 78),(R u92 Z1446 92),(R u78 Z2359 78),Z3301⟩,⟨(R u79 Z551 79),(R u100 Z1752 100),Z2553,Z3560⟩,⟨Z902,(R u37 Z1959 37),Z2812,Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4042,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1202,(R Z2220 u123 123),(R u121 Z3137 121)⟩,⟨Z401,Z1533,Z2385,Z3322⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1798 100),(R Z2615 u59 59),Z3619⟩,⟨Z968,(R u101 Z2000 101),Z2850,Z3820⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4086,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1256 u27 27),Z2265,Z3206⟩,⟨Z463,(R u91 (R u79 Z1591 79) 91),(R u79 Z2418 79),Z3399⟩,⟨(R u79 Z757 79),(R u100 Z1866 100),(R u37 (R u21 Z2719 21) 37),Z3689⟩,⟨(R u21 Z1044 21),Z2047,(R Z2884 u64 64),Z3865⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4136,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u92 (R u91 Z1369 91) 92),Z2329,Z3252⟩,⟨(R u78 Z504 78),(R u37 (R u1 Z1666 1) 37),Z2467,Z3489⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 (R Z1904 u69 69) 101),Z2778,Z3742⟩,⟨(R u85 Z1103 85),(R u57 Z2080 57),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4025 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1159 85),Z2169,(R u121 Z2982 121)⟩,⟨(R u79 Z334 79),(R u85 Z1493 85),Z2366,Z3306⟩,⟨(R u91 (R u79 Z557 79) 91),Z1756,(R Z2562 u58 58),Z3568⟩,⟨Z922,(R u37 Z1970 37),Z2816,Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4066,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1216,(R u100 Z2251 100),(R u121 Z3150 121)⟩,⟨Z406,(R u78 Z1545 78),Z2394,Z3327⟩,⟨(R u78 Z698 78),Z1808,(R Z2620 u59 59),Z3637⟩,⟨Z972,Z2020,Z2856,Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2276,Z3210⟩,⟨Z479,(R u91 Z1597 91),Z2425,Z3427⟩,⟨(R u79 Z768 79),(R (R u100 Z1870 100) u116 116),(R u101 (R u85 Z2745 85) 101),Z3707⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2051,(R Z2906 u116 116),Z3874⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4154,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u92 (R u91 Z1375 91) 92),Z2340,(R Z3260 u123 123)⟩,⟨Z516,(R u101 (R u65 Z1692 65) 101),Z2484,Z3501⟩,⟨(R u79 Z812 79),(R u37 Z1908 37),Z2793,Z3749⟩,⟨(R u85 Z1108 85),(R u121 Z2102 121),(R u121 Z2934 121),(R Z3922 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4029 u20 20),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1170 85),(R (R Z2193 u44 44) u59 59),Z3105⟩,⟨(R u79 Z346 79),Z1504,(R u78 Z2370 78),Z3312⟩,⟨(R (R Z588 u28 28) u44 44),Z1765,(R Z2589 u116 116),Z3608⟩,⟨Z929,(R u101 Z1985 101),Z2829,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1222,Z2256,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u65 Z434 65),Z1557,Z2409,Z3337⟩,⟨(R u78 Z717 78),(R u100 Z1845 100),(R (R Z2642 u116 116) u123 123),Z3649⟩,⟨(R Z985 u81 81),Z2031,Z2866,Z3830⟩⟩,⟨⟨⟨Z139,Z4118,Z139,Z139⟩,Z1296,(R u37 Z2285 37),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u78 Z492 78),Z1608,Z2429,Z3433⟩,⟨(R u79 Z774 79),(R u37 (R Z1888 u5 5) 37),Z2765,Z3713⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u100 Z2056 100),(R Z2910 u116 116),Z3878⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4158,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u92 (R u91 Z1424 91) 92),Z2350,Z3292⟩,⟨(R u79 Z539 79),Z1712,Z2488,Z3519⟩,⟨(R u78 Z818 78),(R u101 Z1932 101),Z2797,Z3759⟩,⟨(R u85 Z1112 85),Z2117,(R u121 Z2942 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4033 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1190,Z2201,(R u57 Z3117 57)⟩,⟨Z375,Z1515,(R u78 Z2374 78),Z3317⟩,⟨Z613,(R Z1787 u36 36),(R Z2593 u116 116),Z3615⟩,⟨Z936,(R u101 Z1995 101),Z2839,Z3800⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4078,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1228,(R u100 Z2260 100),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z450 65),Z1583,Z2414,Z3352⟩,⟨(R u78 Z721 78),(R u100 Z1855 100),Z2648,Z3665⟩,⟨(R u92 Z1026 92),(R u100 Z2043 100),Z2878,Z3835⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4123,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2316 101),Z3239⟩,⟨(R u78 Z498 78),(R (R Z1629 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3439⟩,⟨Z794,(R u101 Z1894 101),Z2770,Z3719⟩,⟨(R u21 Z1080 21),(R u57 Z2067 57),(R u57 Z2925 57),Z3882⟩⟩,⟨⟨⟨(R u78 Z284 78),(R Z4165 u60 60),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u92 (R u91 Z1429 91) 92),(R Z2354 u14 14),Z3296⟩,⟨(R u79 Z545 79),(R Z1735 u36 36),(R Z2537 u81 81),Z3525⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1939 101),Z2803,Z3763⟩,⟨(R u21 Z1131 21),(R Z2142 u58 58),(R u121 Z2973 121),(R Z3981 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4021 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1154,Z2166,(R u121 Z2978 121)⟩,⟨(R u78 Z293 78),(R u85 Z1475 85),Z2361,Z3302⟩,⟨(R u91 Z554 91),(R u100 Z1753 100),Z2554,Z3563⟩,⟨Z903,(R u37 Z1960 37),Z2813,Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4046,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1205 u20 20),(R Z2221 u123 123),(R u121 Z3138 121)⟩,⟨Z403,(R u78 Z1536 78),Z2387,Z3323⟩,⟨(R u78 Z650 78),(R u100 Z1799 100),(R Z2616 u59 59),Z3620⟩,⟨Z969,Z2009,Z2852,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 (R u91 Z1265 91) 121),(R u100 Z2266 100),Z3207⟩,⟨Z473,(R u91 Z1592 91),Z2420,Z3403⟩,⟨(R u79 Z759 79),(R (R u100 Z1867 100) u116 116),(R u37 (R u21 Z2720 21) 37),Z3690⟩,⟨(R u21 Z1046 21),(R u100 Z2048 100),(R Z2885 u64 64),Z3866⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4138 u60 60),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u92 (R u91 Z1370 91) 92),Z2330,Z3257⟩,⟨Z505,(R u37 (R u1 Z1672 1) 37),Z2469,Z3491⟩,⟨(R u79 (R u78 Z805 78) 79),Z1905,Z2790,Z3743⟩,⟨(R u85 Z1104 85),(R u121 Z2093 121),(R u121 Z2931 121),(R Z3900 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4026 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1167 85),Z2170,(R u92 Z3094 92)⟩,⟨(R u79 Z335 79),Z1496,Z2367,Z3307⟩,⟨(R u91 Z558 91),Z1757,(R Z2563 u58 58),Z3569⟩,⟨Z924,(R u37 Z1971 37),Z2823,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4068,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1218,Z2252,Z3155⟩,⟨(R u1 Z408 1),(R u78 Z1546 78),Z2399,Z3328⟩,⟨(R u78 Z700 78),Z1809,Z2636,Z3639⟩,⟨(R u91 Z979 91),Z2025,Z2858,Z3827⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4102,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,(R u37 Z2278 37),Z3211⟩,⟨(R u78 Z486 78),(R u91 (R u79 Z1598 79) 91),(R u79 Z2426 79),Z3428⟩,⟨(R u79 Z771 79),(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101),Z3708⟩,⟨(R u85 Z1060 85),Z2053,(R Z2907 u116 116),Z3875⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4155,(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R u91 Z1393 91) u123 123),Z2341,(R Z3262 u123 123)⟩,⟨Z521,(R u101 (R u65 Z1698 65) 101),Z2485,Z3505⟩,⟨(R u78 Z814 78),(R u37 Z1910 37),Z2794,Z3752⟩,⟨(R u85 Z1109 85),(R u121 Z2106 121),(R u121 Z2939 121),Z3926⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4030 u20 20),Z35,Z35⟩,(R u85 Z1171 85),(R (R Z2194 u44 44) u59 59),(R u57 Z3106 57)⟩,⟨(R Z349 u69 69),Z1507,(R u78 Z2371 78),Z3314⟩,⟨(R (R Z589 u28 28) u44 44),Z1782,(R Z2590 u116 116),Z3610⟩,⟨(R Z930 u81 81),(R u101 Z1986 101),Z2830,Z3791⟩⟩,⟨⟨⟨Z87,Z4075,Z87,Z87⟩,Z1224,(R u100 Z2257 100),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u65 Z437 65),Z1562,Z2411,Z3339⟩,⟨(R u78 Z718 78),(R u100 Z1846 100),(R (R Z2644 u116 116) u123 123),Z3651⟩,⟨(R u92 Z1017 92),(R Z2033 u36 36),Z2869,Z3831⟩⟩,⟨⟨⟨Z141,Z4119,Z141,Z141⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2287 37),(R (R Z3234 u59 59) u64 64)⟩,⟨Z495,Z1609,Z2435,Z3434⟩,⟨(R u79 Z775 79),(R u101 Z1889 101),Z2766,Z3715⟩,⟨Z1076,Z2057,(R Z2911 u116 116),Z3879⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4160,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u92 (R u91 Z1425 91) 92),(R Z2351 u14 14),Z3293⟩,⟨(R u91 Z541 91),Z1729,(R u57 Z2490 57),Z3521⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),Z2798,Z3760⟩,⟨Z1128,(R (R Z2138 u44 44) u58 58),(R u121 Z2943 121),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4035,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1191,Z2211,(R u57 Z3118 57)⟩,⟨Z377,Z1518,(R u78 Z2375 78),Z3318⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1788 u36 36),Z2594,Z3616⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1996 101),Z2840,Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4081,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,Z2261,Z3198⟩,⟨Z455,(R u79 Z1587 79),(R u79 Z2415 79),Z3357⟩,⟨(R u78 Z722 78),(R u100 Z1859 100),(R (R (R Z2672 u20 20) u36 36) u60 60),Z3666⟩,⟨(R u92 Z1029 92),(R u100 Z2044 100),(R Z2880 u64 64),Z3837⟩⟩,⟨⟨⟨Z172,Z4124,Z172,Z172⟩,(R u92 Z1325 92),(R u101 Z2317 101),Z3245⟩,⟨Z500,(R (R Z1631 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3443⟩,⟨Z795,(R u101 Z1895 101),Z2771,Z3721⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),(R u57 Z2926 57),Z3883⟩⟩,⟨⟨⟨Z286,(R Z4166 u60 60),Z286,Z286⟩,(R u92 (R u91 Z1430 91) 92),(R Z2355 u14 14),Z3297⟩,⟨(R u91 Z546 91),(R u100 Z1749 100),Z2541,Z3543⟩,⟨Z883,(R u101 Z1941 101),Z2804,Z3764⟩,⟨(R u21 Z1133 21),(R (R Z2143 u44 44) u58 58),(R u121 Z2974 121),(R Z4011 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

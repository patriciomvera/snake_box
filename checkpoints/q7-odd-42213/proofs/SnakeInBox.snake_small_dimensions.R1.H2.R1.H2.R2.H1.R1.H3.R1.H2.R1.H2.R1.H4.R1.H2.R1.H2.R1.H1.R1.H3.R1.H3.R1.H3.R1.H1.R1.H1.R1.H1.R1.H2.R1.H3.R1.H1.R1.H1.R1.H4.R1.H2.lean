import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2720569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275567132) (lf 57349) (lf 57349)) (lf 1044931881915957384) (lf 132505178595473) (lf 1859795)) (node (node (lf 9887797121270329483268) (lf 139650057355316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482931) (lf 68725987057741) (lf 3260675)) (node (node (lf 117110136348821) (lf 983147) (lf 117110136348821) (lf 117110136348821)) (lf 1135011022429847708) (lf 53332555735073) (lf 3522881)) (node (lf 18144022470673) (lf 1477237857080344584) (lf 62129722662957) (lf 3408241))) (node (node (node (lf 2483101701) (lf 10603724830) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 14430134419) (lf 8523833403)) (node (node (lf 113810124972175) (lf 14362894422) (lf 113810124972175) (lf 113810124972175)) (lf 1098981675319574692) (lf 139103322218653) (lf 3211543)) (node (lf 10268876937) (lf 1144019321196232862) (lf 827491) (lf 3359055)) (node (lf 88521357631641) (lf 5436448837) (lf 8855504637150434525356) (lf 3375485))) (node (node (node (lf 1006706695) (lf 14227767331) (lf 1006706695) (lf 1006706695)) (lf 4228259887) (lf 1540278906820018198) (lf 9445872513900345131196)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (lf 4228341811) (lf 53332689936415) (lf 3309861)) (node (lf 120407194820755) (lf 1859779) (lf 9003074085041038983332) (lf 3178845)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 1144045712696787118) (lf 86871082516496))) (node (node (node (lf 1122313) (lf 16107503728) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 8255168603) (lf 1153061709118423230)) (node (node (lf 46732801122309) (lf 139652339056726) (lf 46732801122309) (lf 46732801122309)) (lf 68723839311925) (lf 123710025097375) (lf 3375413)) (node (lf 1302559) (lf 1630279) (lf 8121032805) (lf 3457381)) (node (lf 3154436103) (lf 13893165199) (lf 9445818464106941382832) (lf 98966247473176)))) (node (node (node (node (lf 548871) (lf 116558702215196) (lf 548871) (lf 548871)) (lf 1433773) (lf 1080987069898670284) (lf 16980549861)) (node (node (lf 112711552835717) (lf 14362001472) (lf 112711552835717) (lf 112711552835717)) (lf 1466515) (lf 51132995575837) (lf 3416479)) (node (node (lf 17044108140563) (lf 17046683755) (lf 17044108140563) (lf 17044108140563)) (lf 69823350956079) (lf 1585320401457250336) (lf 3375433)) (node (lf 53328528793625) (lf 745539) (lf 68726792429613) (lf 3359091))) (node (node (node (lf 4630683653) (lf 123155906297886) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 51132995510293) (lf 17114816731)) (node (node (lf 113811198828687) (lf 15302418532) (lf 113811198828687) (lf 113811198828687)) (lf 1098981675319459988) (lf 9298167940976811344076) (lf 3375385)) (node (lf 32437673631771) (lf 4362592289) (lf 59930162520101) (lf 3424597)) (node (lf 123705863954585) (lf 6241755205) (lf 7584211023) (lf 3473789))) (node (node (node (lf 1543626759) (lf 983075) (lf 1543626759) (lf 1543626759)) (lf 7449468967) (lf 14430150809) (lf 9445872510601273245884)) (node (node (lf 945853788618653843) (lf 15772319828) (lf 945853788618653843) (lf 945853788618653843)) (lf 12685107355) (lf 69825364451359) (lf 3309863)) (node (lf 1286173) (lf 6778691653) (lf 1612349146718289958) (lf 3244383)) (node (lf 99517413531813) (lf 7449747535) (lf 62129722499121) (lf 116557896908816))) (node (node (node (lf 1677795333) (lf 12080119860) (lf 1677795333) (lf 1677795333)) (lf 11216124826914795126800) (lf 14832853147) (lf 141304359002337)) (node (node (lf 99516071190675) (lf 131956428636256) (lf 99516071190675) (lf 99516071190675)) (lf 68723570810909) (lf 140202699612319) (lf 3522869)) (node (lf 86440483642843358226989070) (lf 5839052807) (lf 1925227) (lf 3424615)) (node (lf 11342766215) (lf 1712209) (lf 1007667) (lf 116558433779736)))) (node (node (node (node (lf 1597573) (lf 10469859356) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 6107603027) (lf 16443547829)) (node (node (lf 1171471) (lf 1925184) (lf 1171471) (lf 1171471)) (lf 29140480991253) (lf 105181121517887267174711324) (lf 3358983)) (node (node (lf 47830433718279) (lf 139654083887216) (lf 47830433718279) (lf 47830433718279)) (lf 11732417495893935505438) (lf 17248821471) (lf 3490121)) (node (lf 35736342732825) (lf 1794253) (lf 139104396091621) (lf 3408249))) (node (node (node (lf 10000375941) (lf 131951999451166) (lf 10000375941) (lf 10000375941)) (lf 11611185293) (lf 12544200348022960848916) (lf 68727732019261)) (node (node (lf 44533509398537) (lf 16107044931) (lf 44533509398537) (lf 44533509398537)) (lf 1556646) (lf 1826911) (lf 3326235)) (node (lf 10404369013426501148690) (lf 1597507) (lf 13134550210374361710628) (lf 3359063)) (node (lf 123705863905425) (lf 14027432133) (lf 8523735119) (lf 3383707))) (node (node (node (lf 4765048839) (lf 1376320) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 123159665344664) (lf 1720444884832075838)) (node (node (lf 46731190509587) (lf 139652204838996) (lf 46731190509587) (lf 46731190509587)) (lf 9224227824150620029082) (lf 105784551419033653416149022) (lf 3244331)) (node (lf 85837127663781805736280076) (lf 55531042021381) (lf 7584161893) (lf 3440993)) (node (lf 125906229469349) (lf 7449862223) (lf 13577312604388730732592) (lf 131951059927056))) (node (node (node (lf 92919001325703) (lf 117659824472116) (lf 92919001325703) (lf 92919001325703)) (lf 97318390276241) (lf 68725987057755) (lf 141304291885280)) (node (node (lf 117110136283283) (lf 15301697636) (lf 117110136283283) (lf 117110136283283)) (lf 139100906021045) (lf 140202699514015) (lf 3178813)) (node (lf 122608365592731) (lf 118211393151111) (lf 1007723) (lf 3195245)) (node (lf 92919941079177) (lf 6510223437) (lf 1666398938913718322) (lf 10201423896)))) (node (node (node (node (lf 106662426886276) (lf 138548935098396) (lf 106662426886276) (lf 106662426886276)) (lf 4094042157) (lf 14430150867) (lf 8523849851)) (node (node (lf 43433863667727) (lf 17046683712) (lf 43433863667727) (lf 43433863667727)) (lf 33538661720085) (lf 139103053766813) (lf 3326221)) (node (lf 1253401) (lf 12819226783) (lf 17248821457) (lf 3244363)) (node (lf 53330676293661) (lf 1925327) (lf 139104396091565) (lf 3506553))) (node (node (node (lf 13221666949) (lf 1376291) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 1761367) (lf 14020088513050138345532)) (node (node (lf 7674638256168252850316) (lf 16912449603) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8120606745) (lf 53332690001999) (lf 3440927)) (node (lf 102814874558611) (lf 811075) (lf 9003074085041039229092) (lf 3490135)) (node (lf 319523) (lf 15906480325) (lf 140203907735759) (lf 3506559))) (node (node (node (lf 11208351879) (lf 14362673238) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 15034122392) (lf 141304358756543)) (node (node (lf 46732801155093) (lf 15772336214) (lf 46732801155093) (lf 46732801155093)) (lf 68723570860085) (lf 123710025195679) (lf 3244337)) (node (lf 8117288054694580748428) (lf 125908377182341) (lf 925801) (lf 3539297)) (node (lf 125906229436549) (lf 14966989007) (lf 9445818464107210014928) (lf 85772107743256))) (node (node (node (lf 92919001391241) (lf 15772057652) (lf 92919001391241) (lf 92919001391241)) (lf 1466419) (lf 68725718605853) (lf 3187075)) (node (node (lf 99516071190661) (lf 138553766936676) (lf 99516071190661) (lf 99516071190661)) (lf 139100905971869) (lf 1843297) (lf 3375425)) (node (lf 999903581619609742) (lf 5436399685) (lf 2056427) (lf 3260783)) (node (lf 128104447402121) (lf 7583965201) (lf 2007219) (lf 138548666662936))))) (node (node (node (node (node (lf 155653) (lf 98966515908636) (lf 155653) (lf 155653)) (lf 1044931881915941000) (lf 132506252353741) (lf 1859763)) (node (node (lf 86321394720901) (lf 548928) (lf 86321394720901) (lf 86321394720901)) (lf 12550840499) (lf 53332555702301) (lf 3293443)) (node (node (lf 117110136283269) (lf 1925240) (lf 117110136283269) (lf 117110136283269)) (lf 1135011022027194524) (lf 1585320401457348688) (lf 3547567)) (node (lf 35736342749213) (lf 1477237857751449608) (lf 68727060930637) (lf 3441009))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (lf 7315365933) (lf 14698569875) (lf 17114833147)) (node (node (lf 113811198713999) (lf 15033172035) (lf 113811198713999) (lf 113811198713999)) (lf 1098981675319574676) (lf 139103053717709) (lf 3227927)) (node (lf 10805780617) (lf 4362592317) (lf 128658163130562) (lf 3178833)) (node (lf 88521357631633) (lf 6241787981) (lf 9298226494919463764140) (lf 3391869))) (node (node (node (lf 1543577607) (lf 15301640227) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 1540282755446259734) (lf 9445872513900345000124)) (node (node (lf 1812111379) (lf 123159530176596) (lf 1812111379) (lf 1812111379)) (lf 94905178124558541550665754) (lf 69825498701855) (lf 3326245)) (node (lf 981886983952629915) (lf 1613893) (lf 7449944103) (lf 3195229)) (node (lf 55528894275589) (lf 1695823) (lf 1974385) (lf 98965710602256))) (node (node (node (lf 13745036271623) (lf 1376376) (lf 13745036271623) (lf 13745036271623)) (lf 35737416605713) (lf 6376087579) (lf 1153061708313116862)) (node (node (lf 83417800140907063963435012) (lf 125359358771296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 68723839311917) (lf 140202833862815) (lf 3391797)) (node (lf 52229017165847) (lf 5839118407) (lf 8121098345) (lf 3506533)) (node (lf 1324083581831888902) (lf 16040845519) (lf 9445818463007429755056) (lf 10201071640)))) (node (node (node (node (lf 548883) (lf 117658213859356) (lf 548883) (lf 548883)) (lf 1532077) (lf 1008921229322190992) (lf 16980549845)) (node (node (lf 112711552966797) (lf 15033172032) (lf 112711552966797) (lf 112711552966797)) (lf 12550824083) (lf 68725718556701) (lf 3449251)) (node (node (lf 47830433718291) (lf 17047576702) (lf 47830433718291) (lf 47830433718291)) (lf 69823350956063) (lf 1585320401323032608) (lf 3408201)) (node (lf 35736342749201) (lf 12175328519692063703106) (lf 110016382146554406048989228) (lf 3391859))) (node (node (node (lf 4630814725) (lf 125354929586206) (lf 4630814725) (lf 4630814725)) (lf 11879686285) (lf 1531274456545771588) (lf 17114816699)) (node (node (lf 927837190414786694) (lf 1925187) (lf 927837190414786694) (lf 927837190414786694)) (lf 12752142502) (lf 9298167940976811344028) (lf 3408153)) (node (lf 50029859676187) (lf 4362575921) (lf 59930162274341) (lf 3473749)) (node (lf 123705863954577) (lf 7315497029) (lf 7584210991) (lf 3506557))) (node (node (node (lf 2617368583) (lf 16912449571) (lf 2617368583) (lf 2617368583)) (lf 7449600047) (lf 15101255833) (lf 2089087)) (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (lf 16845873339) (lf 69825364418639) (lf 3326247)) (node (lf 33537319477275) (lf 5704818693) (lf 1612345847780524070) (lf 3318163)) (node (lf 95119098552453) (lf 6375989319) (lf 13577312605488510992464) (lf 117657408552976))) (node (node (node (lf 9739988966106397196292) (lf 12080144436) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 97318524493969) (lf 9224371956933029675162) (lf 141304358904033)) (node (node (lf 117108257235091) (lf 15033368672) (lf 117108257235091) (lf 117108257235091)) (lf 68723570745373) (lf 140202699579599) (lf 3227961)) (node (lf 86441664369572614550798358) (lf 581639) (lf 893035) (lf 3457383)) (node (lf 11745419399) (lf 6510223439) (lf 811091) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 15771861020) (lf 1204359) (lf 1204359)) (lf 128655344124076) (lf 5704933395) (lf 16443416757)) (node (node (lf 17043571204103) (lf 16107044928) (lf 17043571204103) (lf 17043571204103)) (lf 4094074917) (lf 139103322218715) (lf 3383707)) (node (node (lf 47830836371475) (lf 16912449656) (lf 47830836371475) (lf 47830836371475)) (lf 12819325087) (lf 15101305041) (lf 3539273)) (node (lf 53328528777241) (lf 1925325) (lf 132507057823949) (lf 3424633))) (node (node (node (lf 11074117765) (lf 10604183582) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 1531274456545656852) (lf 1711436586065690716)) (node (node (lf 6493974569610265067656) (lf 16107724912) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12752142502) (lf 53332690034775) (lf 3440925)) (node (lf 87421711769747) (lf 565315) (lf 130307497681061) (lf 3408215)) (node (lf 725166411895472272) (lf 14832771277) (lf 8523735087) (lf 3408255))) (node (node (node (lf 79187223900077411688054791) (lf 1376323) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11745419407) (lf 123159665344664) (lf 1720444884831944766)) (node (node (lf 46732801122323) (lf 123159664394326) (lf 46732801122323) (lf 46732801122323)) (lf 1548349) (lf 105785658228184424664121374) (lf 3309867)) (node (lf 85837127663780156267462668) (lf 97926681115943859833552900) (lf 8121032805) (lf 3473761)) (node (lf 125905424130181) (lf 7449731087) (lf 132507192107217) (lf 9664659472))) (node (node (node (lf 84122371432581) (lf 123157382692916) (lf 84122371432581) (lf 84122371432581)) (lf 132503030833321) (lf 53332555816989) (lf 141304291786976)) (node (node (lf 86321931657349) (lf 15772450916) (lf 86321931657349) (lf 86321931657349)) (lf 139100906021021) (lf 8265145767599913156766) (lf 3211583)) (node (lf 122608365592719) (lf 117661570228418) (lf 1941739) (lf 3309933)) (node (lf 128104447402149) (lf 62128917192781) (lf 2056437) (lf 15771828248)))) (node (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 14698586323) (lf 8389615707)) (node (node (lf 87420906365063) (lf 14227767363) (lf 87420906365063) (lf 87420906365063)) (lf 11363464594523139899412) (lf 139103322218709) (lf 3178773)) (node (lf 13745439023113) (lf 17114325167) (lf 17248821409) (lf 3260747)) (node (lf 35736342700049) (lf 1794243) (lf 132507057627309) (lf 3539321))) (node (node (node (lf 13221798021) (lf 12080021539) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 52232641372183) (lf 1711436585126035516)) (node (node (lf 7674638256168252850312) (lf 16913031292) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8120705049) (lf 69825498701911) (lf 3522847)) (node (lf 120407060603027) (lf 1614019) (lf 8707908163813707907236) (lf 3539287)) (node (lf 417827) (lf 13758931085) (lf 140203907735727) (lf 3539327))) (node (node (node (lf 13355835527) (lf 15033761888) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 1794139) (lf 140204578693311)) (node (node (lf 29139004465157) (lf 131955757547606) (lf 29139004465157) (lf 29139004465157)) (lf 68723570860061) (lf 140202833862871) (lf 3309873)) (node (lf 8117414157133615939732) (lf 954875284410613892) (lf 991337) (lf 3375461)) (node (lf 1026915284316102788) (lf 16040730831) (lf 9445818464107210014896) (lf 86871619387416))) (node (node (node (lf 684626317392527492) (lf 131953475846196) (lf 684626317392527492) (lf 684626317392527492)) (lf 3959857203) (lf 53332555767885) (lf 3195139)) (node (node (lf 117108257235077) (lf 139653278580836) (lf 117108257235077) (lf 117108257235077)) (lf 139100905906333) (lf 53332690051153) (lf 3408193)) (node (lf 999903581552459918) (lf 7047094341) (lf 1941613) (lf 3285391)) (node (lf 792726454291169416) (lf 62128917192721) (lf 2056419) (lf 139648178307096))))) (node (node (node (node (node (lf 548869) (lf 10469507100) (lf 548869) (lf 548869)) (lf 876603) (lf 132505178579089) (lf 1728691)) (node (node (lf 95118293082253) (lf 1597504) (lf 95118293082253) (lf 95118293082253)) (lf 12148170899) (lf 68725987057693) (lf 3326211)) (node (node (lf 7822122132367603810436) (lf 16912449643) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1564735) (lf 1585320401457348640) (lf 3227973)) (node (lf 53328528793629) (lf 1477237857751433224) (lf 68727060930605) (lf 3457393))) (node (node (node (lf 2483134469) (lf 116558836432926) (lf 2483134469) (lf 2483134469)) (lf 7315234829) (lf 8043744303020015894674) (lf 16980599003)) (node (node (lf 96217938911367) (lf 15033983072) (lf 96217938911367) (lf 96217938911367)) (lf 1098977826827436180) (lf 139103053717661) (lf 3277079)) (node (lf 87971199090824) (lf 35738356260897) (lf 1876069) (lf 3375445)) (node (lf 123705863954589) (lf 7315529805) (lf 1957999) (lf 3416479))) (node (node (node (lf 2617319431) (lf 1925155) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 122060220809414) (lf 9445872513899808129212)) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (lf 12819341499) (lf 69825364451415) (lf 3211559)) (node (lf 981886983818403986) (lf 5704884293) (lf 7449894983) (lf 3277149)) (node (lf 10773132750418740527108) (lf 5436465223) (lf 62129856716849) (lf 9664200720))) (node (node (node (lf 1140924423) (lf 16912810108) (lf 1140924423) (lf 1140924423)) (lf 62126769446957) (lf 104576584825608357357961242) (lf 1148555359906676926)) (node (node (lf 83418980732527781374738436) (lf 15033262176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 68723839311901) (lf 140202699612375) (lf 3424565)) (node (lf 52228882915351) (lf 647239) (lf 132506789388457) (lf 3359079)) (node (lf 11745435815) (lf 16040714383) (lf 1007715) (lf 10201096216)))) (node (node (node (node (lf 9518817198302440767492) (lf 123155772080156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 1728595) (lf 16980549813)) (node (node (lf 918828891648401540) (lf 15301640256) (lf 918828891648401540) (lf 918828891648401540)) (lf 1482805) (lf 68725718491165) (lf 3514795)) (node (node (lf 17044108140551) (lf 16107110512) (lf 17044108140551) (lf 17044108140551)) (lf 69823216705567) (lf 15101321437) (lf 3424585)) (node (lf 53328528793617) (lf 1695949) (lf 110016824881924623630434348) (lf 3252619))) (node (node (node (lf 10000343173) (lf 10604077086) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 1531274456545771540) (lf 2072701)) (node (node (lf 927837191354310790) (lf 1597547) (lf 927837191354310790) (lf 927837191354310790)) (lf 1556658) (lf 9298167940976811278492) (lf 3522841)) (node (lf 32437673615379) (lf 35738221944865) (lf 13134568226422340206660) (lf 3490133)) (node (lf 88521223381137) (lf 7315628109) (lf 69826572574799) (lf 3539325))) (node (node (node (lf 2617434119) (lf 17046683683) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 15101239449) (lf 69826438225983)) (node (node (lf 46730922074131) (lf 14228062292) (lf 46730922074131) (lf 46730922074131)) (lf 12819325083) (lf 52232641437727) (lf 3162411)) (node (lf 51129237069845) (lf 6778560517) (lf 1612349146718060582) (lf 3375457)) (node (lf 125905692598437) (lf 7449731143) (lf 13577312605488510992432) (lf 123154966773776))) (node (node (node (lf 84122371432583) (lf 13087703092) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849705) (lf 1810525) (lf 141304224686305)) (node (node (lf 99516339626131) (lf 138553498501216) (lf 99516339626131) (lf 99516339626131)) (lf 95507501207548606221221916) (lf 122609976598687) (lf 3309881)) (node (lf 86441664369572614550798350) (lf 5839118407) (lf 909419) (lf 3506535)) (node (lf 95668787273862) (lf 7583965263) (lf 811059) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 131951865233436) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 6107619411) (lf 25233924200)) (node (node (lf 25840603766799) (lf 983104) (lf 25840603766799) (lf 25840603766799)) (lf 4094074901) (lf 123709890977949) (lf 3293449)) (node (node (lf 47830836371463) (lf 17046683768) (lf 47830836371463) (lf 47830836371463)) (lf 17114325179) (lf 17248821469) (lf 3162443)) (node (lf 35736342732817) (lf 1695939) (lf 132507057823917) (lf 3449251))) (node (node (node (lf 13221601413) (lf 138549069316126) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 121510330785941) (lf 1711436586065690684)) (node (node (lf 7674566190327676371080) (lf 983107) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4362510361) (lf 69825498701915) (lf 3522845)) (node (lf 102815008792731) (lf 581699) (lf 130307497435301) (lf 3424599)) (node (lf 1008894837821505680) (lf 15906513101) (lf 7449731119) (lf 3441023))) (node (node (node (lf 11208302727) (lf 1597608) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 14363033752) (lf 1720444884026638398)) (node (node (lf 46731190542357) (lf 125358687682646) (lf 46731190542357) (lf 46731190542357)) (lf 35738222026805) (lf 105785658223678075989245982) (lf 3326251)) (node (lf 85837127663781805736230924) (lf 125908377247941) (lf 860261) (lf 3490145)) (node (lf 99517413499013) (lf 100949364644900102929432590) (lf 141303419363561) (lf 138548129792016))) (node (node (node (lf 92918464454789) (lf 125356405981236) (lf 92918464454789) (lf 92918464454789)) (lf 132503030800529) (lf 68725718605909) (lf 141304157569248)) (node (node (lf 99516339658901) (lf 131956697071716) (lf 99516339658901) (lf 99516339658901)) (lf 103915996946589) (lf 9371954918371161194654) (lf 3309887)) (node (lf 999887088878043278) (lf 113263053914246) (lf 1958123) (lf 3342701)) (node (lf 97318121824393) (lf 7584096337) (lf 2007267) (lf 131951596797976)))) (node (node (node (node (lf 872488965) (lf 11275583518) (lf 872488965) (lf 872488965)) (lf 4094009381) (lf 14295916691) (lf 8389615675)) (node (node (lf 113809185431687) (lf 14228676692) (lf 113809185431687) (lf 113809185431687)) (lf 103915996881045) (lf 139103322218701) (lf 3293461)) (node (lf 10330320810210796666888) (lf 17114325151) (lf 9445746397716005126304) (lf 3293515)) (node (lf 53330676293657) (lf 1053962173398220994) (lf 139104127590573) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 524323) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 1540282755446358086) (lf 139104127525053)) (node (node (lf 7674638256168252833928) (lf 17046683715) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 171531867422744) (lf 53332690001951) (lf 3178789)) (node (lf 120409073885339) (lf 1630403) (lf 9003056068993060733092) (lf 3391835)) (node (lf 811043) (lf 15906611405) (lf 132507191861423) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 15302197348) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 6376104027) (lf 1153061709118554334)) (node (node (lf 46731190509573) (lf 14362280022) (lf 46731190509573) (lf 46731190509573)) (lf 35738221977645) (lf 123710025162911) (lf 3227955)) (node (lf 8117414157133615939724) (lf 1026932878448541828) (lf 66528037642341) (lf 3391845)) (node (lf 1026919682631049348) (lf 14027448463) (lf 8892402629997261095088) (lf 10200834072))) (node (node (node (lf 42333143965709) (lf 12080578612) (lf 42333143965709) (lf 42333143965709)) (lf 3959840787) (lf 68725987057749) (lf 3227907)) (node (node (lf 117110136316053) (lf 16107044971) (lf 117110136316053) (lf 117110136316053)) (lf 851282596235411612) (lf 53332690051105) (lf 3440961)) (node (lf 1318945) (lf 1477237857751449668) (lf 68727060930661) (lf 3309935)) (node (lf 1044931881915957412) (lf 101553901350691461298487312) (lf 2056403) (lf 86871887822876))))) (node (node (node (node (node (lf 155655) (lf 13087506460) (lf 155655) (lf 155655)) (lf 10994736881380318609442) (lf 132506252353681) (lf 1126034062429536434)) (node (node (lf 112710479126669) (lf 14227767360) (lf 112710479126669) (lf 112710479126669)) (lf 1532083) (lf 68725718556749) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 16913358972) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 69823350956091) (lf 12986944728738600452128) (lf 3293509)) (node (lf 35736342749209) (lf 647235) (lf 68726792429645) (lf 3482023))) (node (node (node (lf 2483200005) (lf 117658348077086) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 1744981) (lf 16980598971)) (node (node (lf 113810124955783) (lf 15301640259) (lf 113810124955783) (lf 113810124955783)) (lf 9002857884217955877012) (lf 139103053652125) (lf 3326231)) (node (lf 17044376608787) (lf 4362592305) (lf 59930162520133) (lf 3391829)) (node (lf 88521357598865) (lf 5436448781) (lf 8523751535) (lf 3441021))) (node (node (node (lf 4764803079) (lf 16107044899) (lf 4764803079) (lf 4764803079)) (lf 3154436111) (lf 15101255893) (lf 9335178535360133824700)) (node (node (lf 10403094675) (lf 14227955796) (lf 10403094675) (lf 10403094675)) (lf 12685107379) (lf 52232909938719) (lf 3227943)) (node (lf 981886983952621714) (lf 6778626117) (lf 1612349146718289990) (lf 3211615)) (node (lf 10773348923200854310916) (lf 6376005711) (lf 62129722695729) (lf 13087408144))) (node (node (node (lf 1677795335) (lf 17047027838) (lf 1677795335) (lf 1677795335)) (lf 62126769446929) (lf 14967087323) (lf 141304359002353)) (node (node (lf 86321931657363) (lf 15772418144) (lf 86321931657363) (lf 86321931657363)) (lf 68723570810925) (lf 122610245099679) (lf 3506485)) (node (lf 52231030431767) (lf 712775) (lf 16108036324) (lf 3408231)) (node (lf 96218610196615) (lf 8781650092566125265038) (lf 1007699) (lf 13087473688)))) (node (node (node (node (lf 1106053) (lf 125354795368476) (lf 1106053) (lf 1106053)) (lf 1925295) (lf 5839167571) (lf 16443547861)) (node (node (lf 918828892453707908) (lf 876608) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187621) (lf 105181121531399715726917660) (lf 3547567)) (node (node (lf 47830836387863) (lf 138554572243056) (lf 47830836387863) (lf 47830836387863)) (lf 69823216607263) (lf 15101321425) (lf 3457353)) (node (lf 53330676293663) (lf 1679555) (lf 110016824868412175078228012) (lf 3375481))) (node (node (node (lf 11074084997) (lf 15771877406) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 1531270608053633044) (lf 68727732019293)) (node (node (lf 44533509398541) (lf 1925315) (lf 44533509398541) (lf 44533509398541)) (lf 1458342) (lf 9298167940976408625308) (lf 3293467)) (node (lf 10404369013426366930962) (lf 11806208975238779502624) (lf 13134568226422340206628) (lf 3539285)) (node (lf 123705863938201) (lf 7315496973) (lf 69826572574767) (lf 3359103))) (node (node (node (lf 4764917767) (lf 12080971828) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 15034138836) (lf 1720444884832075870)) (node (node (lf 29139004465171) (lf 138552693194836) (lf 29139004465171) (lf 29139004465171)) (lf 16845856923) (lf 69825364418591) (lf 3195179)) (node (lf 85837127663781805736280084) (lf 55531042086981) (lf 1908841) (lf 3408225)) (node (lf 99517145063557) (lf 5302181903) (lf 13577312605488242360368) (lf 15771762704))) (node (node (node (lf 92918464454791) (lf 116560312827956) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849681) (lf 53332555817045) (lf 141304291885296)) (node (node (lf 117108525670547) (lf 139653010145376) (lf 117108525670547) (lf 117108525670547)) (lf 103916399665309) (lf 140202699579551) (lf 3391803)) (node (lf 86441664369572614550765582) (lf 5839052807) (lf 876643) (lf 3178861)) (node (lf 97318121824421) (lf 62128917192783) (lf 679987) (lf 125354526933016)))) (node (node (node (node (lf 1597587) (lf 10469965852) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 5839151123) (lf 2056315)) (node (node (lf 43432789811215) (lf 16912449600) (lf 43432789811215) (lf 43432789811215)) (lf 3557072917) (lf 139103053766869) (lf 3178765)) (node (node (lf 10256524826167014998022) (lf 139654889193596) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 140200551866527) (lf 15101304993) (lf 3195211)) (node (lf 53328528777233) (lf 1794255) (lf 139104396091597) (lf 3473785))) (node (node (node (lf 11074183301) (lf 139648580960286) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 9003002017000365523092) (lf 1711436586065559612)) (node (node (lf 7674638247921714299016) (lf 1597560) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8120705077) (lf 53332690034719) (lf 3359007)) (node (lf 120407194837147) (lf 680003) (lf 9003074085041039229124) (lf 3473751)) (node (lf 303139) (lf 14832738501) (lf 110621361578709332567638062) (lf 3473791))) (node (node (node (lf 13355786375) (lf 14228455508) (lf 13355786375) (lf 13355786375)) (lf 12819226767) (lf 15034138776) (lf 141304358887615)) (node (node (lf 46730922074117) (lf 14362173526) (lf 46730922074117) (lf 46730922074117)) (lf 68723839311931) (lf 140202833862875) (lf 3211569)) (node (lf 6936696433977169445004) (lf 117111747289221) (lf 8121098345) (lf 3514795)) (node (lf 125906229502117) (lf 14027448519) (lf 141303419314353) (lf 139647641436176))) (node (node (node (lf 92919001325701) (lf 12080472116) (lf 92919001325701) (lf 92919001325701)) (lf 1080961229026328744) (lf 51133398294557) (lf 3162371)) (node (node (lf 117108525703317) (lf 15301804132) (lf 117108525703317) (lf 117108525703317)) (lf 139100905971885) (lf 9371954918370892693662) (lf 3350935)) (node (lf 999903581619609754) (lf 117661100425350) (lf 1925347) (lf 3211631)) (node (lf 128104984289447) (lf 6510223377) (lf 2007251) (lf 10201530392)))) (node (node (node (node (lf 1409359877) (lf 98966650126366) (lf 1409359877) (lf 1409359877)) (lf 3020201997) (lf 14698602707) (lf 8523833435)) (node (node (lf 96217938927759) (lf 14362001475) (lf 96217938927759) (lf 96217938927759)) (lf 846776247694688404) (lf 123709890863261) (lf 3326229)) (node (lf 10805780629) (lf 140200551768223) (lf 1859683) (lf 3342667)) (node (lf 53330676293649) (lf 1679437) (lf 139104127393965) (lf 3219847))) (node (node (node (lf 1105927) (lf 1597475) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 1540282755446358038) (lf 9445872513900345131228)) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (lf 4228358203) (lf 69825498701903) (lf 3227941)) (node (lf 102815008776339) (lf 1728707) (lf 9003074083391570215076) (lf 3440987)) (node (lf 1351717) (lf 15906480269) (lf 1080995317913600174) (lf 85771570872336))) (node (node (node (lf 891803995215036551) (lf 1925288) (lf 891803995215036551) (lf 891803995215036551)) (lf 1450033) (lf 6376087635) (lf 1153061709118554302)) (node (node (lf 46732801187861) (lf 138552827412566) (lf 46732801187861) (lf 46732801187861)) (lf 35738221977629) (lf 140202833862863) (lf 3277107)) (node (lf 8117414157133615890572) (lf 1026937276495052932) (lf 7584161893) (lf 3424613)) (node (lf 1368103) (lf 16040714439) (lf 9445818464107209818288) (lf 11275534360))) (node (node (node (lf 42333143932933) (lf 138550545711156) (lf 42333143932933) (lf 42333143932933)) (lf 11289668610479358230546) (lf 53332555767837) (lf 3252619)) (node (node (lf 99516339626117) (lf 16108052592) (lf 99516339626117) (lf 99516339626117)) (lf 1135011022429913244) (lf 53332689952801) (lf 3506497)) (node (lf 18144022470681) (lf 1477224662940811272) (lf 62129722662989) (lf 3375473)) (node (lf 1044928033423917192) (lf 132506252353743) (lf 2056371) (lf 10469269532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa248cc3670879 0xbd414fc29f0bf2 0xab20eac0ff03aa 0x73c14f42a98502) (w 0x1864329491b81fe 0x247e207843e923b 0x2486117823102ad 0x1d72491c5e70ca5)) (q (w 0x17cc32249258f4a 0x1ec439846458c92 0x1e8a493c7090c93 0x24ae3a789298f4a) (w 0x1204496c5050c66 0x954159492f8b0e 0x24ce18d865f1263 0x191417982fb0426))) (q (q (w 0x14ec2fa8540926b 0x150612d80aa8a77 0x2da49bc5a70ca1 0x2761ce808f013a) (w 0x18fa354c6490d51 0x10b249cc60b0c46 0x1ec43d7493b881e 0x194c49fc7a1127b)) (q (w 0x250630c84cf0c6e 0x21d24a1c9290f01 0x251643d887f0b22 0x151a4a3c60d1225) (w 0x1ec43c749498a42 0x1ec4392494b8f5e 0x1e242f8494d8e62 0x164449c47898d26)))) (q (q (q (w 0x225c44c8893111a 0x1e7c38b494f910e 0x215c226885a92a3 0x2556311864292a7) (w 0x1ebc4abc7b10e99 0x10ba4adc50912b3 0x6a4419495d929a 0x188c17b864292bf)) (q (w 0x1d5428449618cd2 0x10f24b1c6ff0d1a 0x1e1c39b49658bd6 0xc7415849678ed6) (w 0x25ae2f5853092d3 0x1c9a4b6c31d0559 0x25c63a7896f8f4a 0x1cc24b9c5910a6d))) (q (q (w 0x1d3c285495792ae 0x10f24bac7270d12 0x1ebc32a497792ae 0x1d524bcc74d0d26) (w 0x258c19747558eae 0x1ee43aa850692c7 0x25f630c864e92f7 0x1ca24bfc7ab0c6d)) (q (w 0x260e35989818f2a 0x193a4c2c1550862 0x194a4c3c43d0bce 0x1864328498992b6) (w 0x263631186409317 0x7240e888f30425 0x26463d886f8931f 0x238a4c9c66912a9))))) (q (q (q (q (w 0x1a8408b49958aa6 0x265e0e482128d43 0x266640180fd1011 0x191a4cdc1a102e9) (w 0x15ec323499d877e 0x3f4427499f88da 0x1ec43bf49a190ae 0x26962c886449347)) (q (w 0x232a4d3c60b1199 0x1c724d4c87b01fa 0x81c1c586d30e96 0x26b60f482ae9357) (w 0x26be07882850545 0xf3e1e783d3130d 0xab24c3c1c9053d 0x1a1c36a49b1860a))) (q (q (w 0x248c21e46d5840e 0x26d60f482b09367 0x17a4dbc2890559 0x183432149b983d2) (w 0x3dc43749bb85f2 0x19524ccc99901ea 0x68441949bd8b4e 0x270614082a2937f)) (q (w 0x1a8e351878d0e91 0x84a353c6870d4d 0x1e943714749844e 0x22de45b80188dc7) (w 0x270e25385970c89 0x271639687570dcd 0x271e3b087870e55 0x1fba4e4c531085e)))) (q (q (q (w 0xa8a4e5c7f50aba 0x79415849cd85f2 0x274618a8212939f 0x10ca4c8c9910f5d) (w 0x1d5c396497592ea 0x27560d7888a93a7 0x275e0d781a11051 0x1e424ecc7950f25)) (q (w 0x1ec43b249db92de 0x277e30f865293bb 0x11aa4f0c605055d 0x1b4c10349e38c4a) (w 0x1ebe4d187ae8da7 0xf7c2e049a38ca2 0x279e2fc863e93cb 0x276c30a4935926a))) (q (q (w 0x27ae139820293d3 0x27b62cc82730bc5 0x2732411c8230031 0x1e9a4e6c2810c1a) (w 0x121431b49ef8f2a 0x3cc073801893e3 0x27d60c787da93e7 0x1ed44fbc7950e69)) (q (w 0x1c324fdc43d13f3 0x27fe3a889fd8f2a 0x1972500c5090706 0x1c341c14a038c46) (w 0x1e3433e4a058d16 0xbc417b8212940f 0x34503871885e3 0x17fc3324a078716)))))) (q (q (q (q (q (w 0x282e49586369413 0x265c1524a0d8a16 0x283e2f2852e932f 0x1c2a508c4bb0879) (w 0x11aa509c7270f4a 0xcba50ac1370932 0x28663238a1785a6 0xbce17982fb0425)) (q (w 0x262250dc9590ca5 0x1a124c4c30b0986 0xa1406446858d0e 0x10ac2f5852c8d0f) (w 0x1d7634487270eba 0xa8c189822f0425 0x287614082a9054a 0x273239cc7570e71))) (q (q (w 0xa1c1094a1f81da 0x288e07f89cc9443 0x141431b83251239 0x1a2c3a687a10f6a) (w 0x10f439887350d26 0xc9623e8619081e 0x10b239ac6190c65 0x18da512c47f01be)) (q (w 0x24ac2854a278c32 0x25de4bb85049257 0x142a514c3491119 0x282c2824a2b87ea) (w 0x178411685d89417 0x28b64ab85048bc3 0x168e2ec85e10b45 0x1c422f0c62b0425)))) (q (q (q (w 0x1a3c35647118eae 0x1d5e1fd85088d5b 0x200a517c3490855 0x26043d34a3181aa) (w 0x18dc2f3842c9467 0x1a343d3872d146b 0x1a2e37286e70d16 0x19f633f867d0019)) (q (w 0x21d233fc13502ed 0xeac319468d8692 0x1cb614082a08dcb 0x1ba251bc3f70f85) (w 0x75c396468f8d1e 0x28e64ff850a8dd3 0x81a51dc3f506f9 0x28cc21646d18da2))) (q (q (w 0x28fe2f2852c947b 0x84a38cc7190715 0x2014520c2f505de 0xb2c4cb4a439122) (w 0x18da165c5790bfe 0x1e8c21589978bce 0x1e12344c6890e4e 0x1e8e3a987858f0e)) (q (w 0xdf2522c50b0ba2 0xdf2523c50b13fe 0x25d2524c3490abe 0xdc1514a4b88fe) (w 0x293e11782a2949b 0x1c3a528c02d0405 0x364518470f8f0e 0x294e23f88029463))))) (q (q (q (q (w 0x201252ac59d0a71 0x194a52bc19d0326 0x25bc3554a598bd2 0x297623d842a94b7) (w 0x19de33c86770019 0xc9233cc47f0a09 0xc1415443258976 0x17862bc85e094bf)) (q (w 0x110252dca5b0859 0x10b439286930e62 0x12ec5168a108d27 0x2986311865e945b) (w 0x2e2531c31d0cc9 0x255c2844a65810a 0xa2430349578886 0x4cc0644a67883a))) (q (q (w 0x107414480ef14d3 0x2ec043840881df 0x1c22535c1ad0166 0x4e41904a6d8f62) (w 0x1e405d4a6f8266 0x29ce514842a94e3 0x18d253ac57d0c65 0x10f253bc58505ce)) (q (w 0x25443a34a7993ee 0x135626a89518716 0x201253dc267065d 0x8bc1804a7d85d2) (w 0x29c613a8a7094ff 0xbfe17f820b0605 0xc0e32787af0b99 0x10aa3d7c57b0b99)))) (q (q (q (w 0x2a061a4863b1466 0x1d6a541c4210c0d 0xc2c3294a858f62 0x28cc31b4a87899e) (w 0xba406f848b1276 0x2b612980ac9513 0x110a4d1c9a30b99 0x24ea545c367099e)) (q (w 0x47249dc0d50916 0x2ea354ca8b0d52 0x169c3274a8d813e 0x2a46245842c951f) (w 0x2a4e094812b1355 0xc8254ac7950f69 0x1d7a54bc2090416 0x29343964a9993de))) (q (q (w 0xd244b5842e949b 0x247c4a6842c9537 0x2a7e2718660953b 0x1f0a550c6ad0239) (w 0x296c08e4aa387f2 0x2a96514842e94b7 0x122c51eca3d0c6d 0x1102554c619154f)) (q (w 0x2aa24b3c54d12ce 0x76c1504aa981aa 0x1d9a555c20b0506 0x1741574aad8f4a) (w 0x16c42d989aa955f 0x2ace2f5854a9563 0x1e0a493c9270701 0x77c2a447838f2a))))))) (q (q (q (q (q (q (w 0x103c1b38692956b 0x2ade2d2854c8d27 0x18e255cc5e50a8d 0x1d7a55dc4311466) (w 0x271c296475f8f2a 0x2afe095814e957b 0x1daa54aca950ed1 0x2ab4393476b8f0e)) (q (w 0x2b06346842e955b 0xaba561c57d0c69 0x1e1c3b04ac583be 0x221c54488048ec3) (w 0x1e1e44280fb13e6 0xa9415182c514fd 0x1c363c1870c93e7 0x1e4a3c1c5ff0545))) (q (q (w 0x185431b879393de 0x1e3a53fc61913df 0x18542218ac78c92 0x252c30a4ac986ce) (w 0x1854563843e9297 0x4d41684acb881e 0x2b3e4a5891c959b 0x10b2568c3430a61)) (q (w 0x19024edc61513b6 0x169c4654ad38b22 0x2b5e2678ace95ab 0x11042988a850e61) (w 0x1cc629083670692 0x18523a4c24f0e91 0x180c1504a85958e 0x180c1524ac78bea)))) (q (q (q (w 0x1a1400645f58bea 0x2b66116853e8d0b 0xc8256dc09b0175 0x5940a74add858a) (w 0x1e5439986b3087a 0x1ace39387290f4a 0x2742393c30b1281 0x122c31b47298636)) (q (w 0x18440ec82a49283 0x24ce311893283b3 0xa041548251055d 0xcbc4c8865484a3) (w 0x94410949918b4e 0x1c341c149d18c4e 0x1c361fc85a70b9e 0x2b7256fc5210a91))) (q (q (w 0x2a4256ec2a904a2 0x2b8e2078ae193d2 0x1852527ca4f0549 0xc141584ae58f22) (w 0x1732574c1df15cf 0x1c0c3804aeb8b4e 0x5e2576c32f0e03 0x94e18c82b104a6)) (q (w 0xaa2577c3f90ba1 0x14842a54af18e52 0x191a57ac36715e7 0x27e421f4af78c2e) (w 0x2be630c84cf150e 0xa8c1288a1d15b9 0xd9c1c04afb8502 0x169c1b3896695fb))))) (q (q (q (q (w 0xa0449982f092cf 0x2aa62078aa89267 0x2bfe02a80590165 0x1d963b28a6d0701) (w 0x1534536ca950ca9 0x1da2580c3670b4e 0x37c54847698f2a 0x2a762078a9c8f2b)) (q (w 0x29e63da84cf14f1 0x2a1a35dc7030d75 0x16ec2f04b038c32 0x25b2582c6630cc2) (w 0xd2447c4b078502 0xcc11881da9613 0x76e1f285408067 0x1702056c0590159))) (q (q (w 0x15d42df45418aea 0xdce19e83728b7f 0x148a1bac33d06e9 0xcfc21245238682) (w 0xd6e19d835a884b 0xd7a1aec33b06b9 0xcf41bb435f8676 0x16862b985a086ef)) (q (w 0x163a2e0c57513c9 0x15ac2c6458f8ad6 0x162e2b5858a8b1b 0x9fa0f1c1b903c5) (w 0xccc1a9427f8376 0x7160db81c486a7 0x71a2dbc56d0b6d 0x18344b041c7836e)))) (q (q (q (w 0x27963048a5492c3 0x2a2a52ac55515e9 0x17cc1654a8b821e 0xf3e26583ce8597) (w 0x259a57ac5591601 0x15b455849678ab2 0x28761288a1c9563 0x24d2386c5590e19)) (q (w 0x5404e49358c46 0x1e1e0078786813b 0x32341c6830019 0x1a04006467b8cf6) (w 0x14e3488052801b 0x81a340c6cd040d 0x1b7413f42078d9e 0x9fe36f827e8d23))) (q (q (w 0xe2a161c6ef0585 0x1c5c1c546cd8e2a 0x1b7638d838a8d9f 0xe2a36fc71d0715) (w 0x1c841ea438b8e3e 0x1bbe39e846487ab 0x17c2232c73f08c9 0x1ec435b45f18f16)) (q (w 0x14e3d880528d6f 0xb0a1eac7b107a9 0x1e9437742c38f4a 0x17c63d285f08ddf) (w 0x1a0235ac7030d69 0x1e7436646818f3a 0x1c0e3cf87428d9b 0x19ea38ac79f0ee1)))))) (q (q (q (q (q (w 0x1e7c103467b8f3e 0x1b3e3cf86ce840f 0x1b1a35fc78d0d7d 0x1e3437546c78f1a) (w 0x1c163c687048dd7 0x1de2348c78d0d21 0x1dec00647178ef6 0x1b763bd86dc801b)) (q (w 0x1a7234ac74b0d29 0x1d2c357469d8e96 0x1c1e3a587068d5f 0x1b7a341c74b0d05) (w 0x1bdc36146df8e96 0x1ac637b86b08d87 0x1a7a365c6f70d95 0x1bdc34c469f8dee))) (q (q (w 0x1bde45780188d33 0x621cac3950031 0xcec00c433f867e 0x1c6e41f80188677) (w 0x6238ec8ad0031 0xcf400c43318662 0xd061a08018867b 0x621c7c38f0031)) (q (w 0x215400c439b8736 0x1c8645480188e3f 0x6239ec89d0031 0x22ec00c473f910a) (w 0x1d2e45f80188e87 0x623b8c8b30031 0x1f9c00c47799142 0x1e2e45280188ef7)))) (q (q (q (w 0x623c6c86d0031 0x201c00c479d8f8e 0x5e00b839c8033 0xe72008c0110739) (w 0x63c4c44015802a 0x1e7e2ad8ac8873b 0x1cc204ec00f0139 0x15ec29f47318aaa)) (q (w 0x5c45b47a58c76 0x1ec64818011002a 0xba43ca86b30d25 0x122c1b3840f01be) (w 0x1f1e11b86428d67 0x18ac52783010545 0xa1415243018bfe 0x1ca4156462b83a2))) (q (q (w 0x99c2be8aee8fcf 0x105c1b4867c900f 0x1b7a41fc43f0886 0x21ea42ac4cd098e) (w 0xd2447d486d8b4e 0x22760e782a4910b 0x20aa450c60d0502 0x158446248a58ac2)) (q (w 0xc062f983009153 0x22b6462855d1195 0x22be17082e51005 0x22ce4f081e9067d) (w 0x10da45dc56110e9 0x2bfc15748bf8686 0xa0c01b82a09313 0xcc0af4aab9556))))) (q (q (q (q (w 0x10445034033853e 0x3542194ac98826 0x2bfe1fa838495df 0x14c251cca390709) (w 0x32c2f5829f037e 0x25bc49284330856 0x2c2e25884449603 0xa8a586c6230cc1)) (q (w 0x277a555c2831556 0xfcc1c549df896a 0x267c2e843ef87de 0x12dc28243f38a16) (w 0x2c3e1418acc933f 0x2c462d284b10cb9 0x1894273841f1429 0x2c4e21080c8942b))) (q (q (w 0x3b40998b15850a 0x1b7c3b9858e962f 0x2c6e4ac85049633 0x2c7623784b513be) (w 0x141258fc46f0855 0x267a590c46f096a 0xef42d0499f88de 0x24f4491842c9647)) (q (w 0x14143a7874d12de 0x2c9e27287b0964b 0x190a293c5270f11 0xef43214b298c4e) (w 0x13b427387b0877b 0x14842d385469657 0x5400b873e965b 0x20c05e4b2f8022)))) (q (q (q (w 0x2cce2bd85ca9663 0x2cd604d80850165 0x229c45c857d0a59 0x2b0a59bc3330672) (w 0x1bc41764b398c32 0x1bc62b8863285db 0xb6c59dc61d0c6d 0x9041218650967b)) (q (w 0xcdc199842a8483 0x1b343b7858c967f 0x15ac10d83a51683 0x2d062b58b409687) (w 0x199c5014b458436 0x2d2618e8b0c968f 0x2c325a5c56f0a5d 0x1a443684b4d8cce))) (q (q (w 0x15ac37846918582 0x86610c863a8de3 0x2d3e2c3834f0eb9 0x226259dc2d71675) (w 0x152a5a8c82109de 0x8fc56f404f809e 0x1d843cb4b538486 0x2d5e1e8854696ab)) (q (w 0x1340274b598796 0xc742778660809f 0x14842964b5b8c46 0x2d161d68b4496bb) (w 0x2d7e2b8856d0c9d 0x22645b0c6671125 0xeb42964b63912e 0x2d9e30988ce96cb)))))))) (q (q (q (q (q (q (q (w 0x18fa5b4c521009d 0x15ac5a54b6b8af6 0x2db651f86349697 0x1c825b7c03b0675) (w 0x2dc60088017002a 0x2d9a10cc21b0431 0x1c443cc4b678c1a 0x2dd6182865296e7)) (q (w 0x1d72597c891165d 0x14b25bbc3a1074a 0x19425bcc56b0ade 0x16e45014b7b8c42) (w 0x2dfe3b5879696fb 0xbdc5c0c5991319 0x199c4aa4b838c1a 0x162a5c2c60d12ab))) (q (q (w 0x178a5c3c6df0ee6 0x199c5c14b898af6 0x4400a87789717 0xe125c6c8d9002e) (w 0x19824ffc50913fe 0x188c3338b830e52 0x2e3e208842a9707 0x1ec25c8c3130425)) (q (w 0x191a5c9c4a70932 0xd341c04b958c4e 0x2e6631287b0972f 0x111258dcb1b1239) (w 0x2d142824b9b8842 0x130c30c8a0a968b 0x12fc25a86de973b 0x12fc25a8718973f)))) (q (q (q (w 0x11fc06a8b249743 0x2c7e2088b1e9747 0x14125d2c46d0a09 0xd842224ba788fa) (w 0x2c0416986889753 0x40408180189757 0x2ebe078833c975b 0x148a5d6c0f11759)) (q (w 0x25c421645238aee 0x16fa5d8c50512e3 0x2c345018bb384b2 0x14144ac864e976b) (w 0x2ee62dc85a2976f 0x2eee2cb84a31271 0x27e137809f0171 0x2ef62dd831f0cbd))) (q (q (w 0x2efe0808a410545 0x2ca5e0c25105e1 0xf2c2844bc38136 0x2a425e2c3eb06fa) (w 0x161c2964bc781aa 0x2cfc44d4bc9868e 0x2d665ac85089797 0x151a383c7070ee5)) (q (w 0x2d645e6c3c9078a 0x26c041873e96b3 0x16da5e7c0bb017a 0x6fc15247778eee) (w 0xcd4199837c97a3 0x2f56260850897a7 0xaaa5ebc1df0401 0x8840e24bd983ca))))) (q (q (q (q (w 0x19942d2854897b7 0x277431b86170bca 0x18543c8878f1252 0x27be2f389ee97bb) (w 0x2f7e3a889d90c29 0xb8431a4be18a0a 0x12bc1c884aa97c7 0x12be07a89cc8957)) (q (w 0x14225f2c6a5022d 0x66433c4be787ee 0x2fae2f3891897d3 0xc0e2d386190605) (w 0x2fb63d989291585 0x268e2be86191345 0x18fa5f7c40f13b5 0x8cc4c64bf18cda))) (q (q (w 0x1cb414086690fce 0xc841564bf38c1a 0x2fd6140862704a2 0x1834140811f0545) (w 0x185208fc85f1782 0x10943034bf78ab6 0x3a455584930a66 0xc8439686410c86)) (q (w 0x9441568add15f6 0x2fd4306828110be 0x19b457a8860884b 0x109c157842503be) (w 0x10e418581610502 0xaba212c867099e 0x75c5c845338502 0x2bcc258885d02f2)))) (q (q (q (w 0x1e3c32489dd087a 0xd9c431855b0c2a 0x7ac02c82f10e5a 0x3e438f853303be) (w 0x103c306885f01d2 0x287427c811f12a6 0x216442f8425103a 0x13e44a9860d0896)) (q (w 0x19a44998bf280b3 0x16642f885100b2 0x214208fc5910c7d 0x1644278863056e) (w 0xd245d58ae480b3 0x218652787e6884b 0x18444f48a910196 0x29fc433842510ba))) (q (q (w 0xa04245885f13de 0x2bd64f982a89557 0x2aaa5c8c6110502 0xadc4278aab8ab6) (w 0x200442882e510c6 0x2fce02c8865035e 0x2684140861315e9 0x6bc42882b7109e)) (q (w 0x218c5f9885700b2 0x2fce55589a095eb 0xcc5fac2511481 0x11b424580cb1002) (w 0x1e444b78bab085e 0x21641a4840f0c2a 0x21742b0844b12a6 0xce42784f910be)))))) (q (q (q (q (q (w 0x217c07a8bf50545 0x216642786110502 0x20041728bf31721 0xadc427803310b2) (w 0x218c57a805910ca 0x17942f58aba8067 0x1d8c4e9843080b3 0x16431c852d0bce)) (q (w 0x18e64928ae480b3 0x2462386c3670e19 0xd241c048598c92 0x2aee019885092a7) (w 0x10fa57ac055055d 0x2e46282874d0c92 0x14225f9c36712ed 0x18141564bf597be))) (q (q (w 0xba42f38a0a97f3 0x14143a7896f0f2a 0x158c30a4bfb88fa 0x158c1fa8bf497fb) (w 0x99c1fd8a4497eb 0x16a41b28546948b 0xc2c26189bc97ff 0x173c3d1850a9803)) (q (w 0x300e5ef86788f47 0x142a602c56110b9 0x2c442a34c0797be 0x2072588c3671232) (w 0x24ac31d481d960e 0x30260ed86649257 0xab2605c59d0c8d 0x2ac0bc4c0d850e)))) (q (q (q (w 0x30262ff8c088157 0x2462607c6130545 0x27740ef8ab39566 0xc143c782b10c92) (w 0xd9c2ad8acf0c2a 0x1ed44fb89189823 0xa0430682a29827 0x2c2a60ac2b7109e)) (q (w 0x1d542168505081a 0x18543c8879912de 0x11fc0cc8aaf0ab6 0xa04400844f0e3e) (w 0x3a44d080fd01f2 0x305442780cb01ea 0x2aec42d8863056e 0x12f4284471f90a2))) (q (q (w 0x9541584c15831e 0x3066213844e982f 0x213a60dc78f0c29 0x217c43182b71782) (w 0x200238fc71f10a2 0x217c1698a411556 0x20041728aaa9783 0x200614082a301ea)) (q (w 0x2174555c5610849 0x11f45e088010c22 0x184c5df89f29003 0xaa440088571342) (w 0x2194428885f04a2 0x218c15b884f0502 0x2aec42d88510e3e 0x17941bd854a8e3f))))) (q (q (q (q (w 0x1dac3a686370a06 0x1cdc32489290d12 0x11f420789190e66 0x1cc092480186ce) (w 0x964498485781e6 0x1f7c15d886290bb 0x77c52a471f8e3e 0x15ec1f485de8fbf)) (q (w 0x26861a48aee9263 0x141255dc3670885 0x8845a04a1b9436 0xf3e1e783d495df) (w 0x24f432485ad06c6 0x1c7e38f88509783 0x198c330885d0bc1 0xd244e44c1d8e52))) (q (q (w 0x30862908555183f 0x1ba2611cabd085d 0x103c4b346e985ea 0x309607f81d892cf) (w 0x14ba613c3490865 0x10b2614c5210aa2 0x2cda22fc45d08be 0x2cde453855d0c72)) (q (w 0x2cfa615c1930a15 0xa145b74c2d88fa 0x2dbe21b829f0546 0x2fa2617c42f1135) (w 0x16ec3314c318976 0x1d5e0c687569867 0xccc19a85631475 0x30de34b8080986b)))) (q (q (q (w 0xe0261cc1d1053d 0x2d542984c3b96e6 0x188c5de4b558c2a 0x30f603c8124977b) (w 0x63c2824c3f834e 0x310e2d285469883 0xb3e16782cd0cc1 0x28ea622c7110701)) (q (w 0x198251dc333066a 0x18525d9c65d1766 0x158c623c7110f32 0x182408f4c35986a) (w 0x31265bf8546823f 0x185258ac0e91629 0x93c2ef4c4b8aa6 0xcd461d8614989b))) (q (q (w 0x18245694c3b8666 0x99c1fc85ce95a7 0x256e4ad8654989f 0x314620280870179) (w 0x176a5dec6671779 0x12f428245db8b7a 0x27a42154c53830a 0x312a62bc47d18ab)) (q (w 0x3f46174c598f22 0x1844074862a985f 0x316e14482ae8c57 0x30ba62ec2b710d5) (w 0x30be19983370196 0x45a62fc2b71105 0x241c384d30d46 0x25ca1c4c3890016))))))) (q (q (q (q (q (q (w 0x312430a46a38c12 0x156c19c83350b4e 0x1ac34a86c892e7 0x2400280b103c6) (w 0x220c0e88c5c80d7 0x77c429856503fe 0x1e3c03089dd0a96 0xce419a86151876)) (q (w 0x2c64b988b10ab6 0xcc1698c3910d5 0x59c0b1832f056e 0x227c220843d0712) (w 0xcdc19a84f90896 0x199c31f40338232 0x59e30486230b22 0x30b451d88b91162))) (q (q (w 0x228c01988828713 0x32c124806b0712 0x152c2a38bd308da 0x27743888bcb085e) (w 0x1e64380896f0c92 0x30ec3cd87910f1e 0x109c05888bd0c2a 0xce41998337066a)) (q (w 0x16da019c55b0232 0x27742a585470492 0x30d430a87170f1e 0x10f425e81170d4a) (w 0xe1c19a8a850882 0xce40058009066e 0x2842004c55b0232 0x228c44f8009150a)))) (q (q (q (w 0xcc44d844d0892 0x22d419b83350ab6 0xce14885f08013 0x2bcc035cb7f0c29) (w 0xe1e62f88b48163 0x22e4217848b01c5 0x183434e889b1796 0x71415286c10c26)) (q (w 0x14b429881bf0442 0xcdc4b78925185e 0xce4199800b000a 0xa0400488a70232) (w 0x22d4572838710d6 0x3f430982a4800b 0x242b088a68017 0xa92002c005116a))) (q (q (w 0xa92004c2810c22 0xce630881d101d2 0x4921c3c06b0a95 0x137c5be4389835e) (w 0x108c09d80c88d2b 0x108e18e82b28277 0x2ee234ec1d10011 0x1c5e335838d07fe)) (q (w 0x5400880170e79 0xc5c58748539192 0x3a407c873c9137 0x39c079873c9147) (w 0x74414182a0914f 0xeb422e838a9163 0x11f430c892c92e7 0x28ee17c8804925b))))) (q (q (q (q (w 0x151c2a5824903c5 0x15f431c852c961f 0x11f430c8bb696fb 0x2ee62ac8bfe976f) (w 0x2f2e0cf818f0f81 0x2e524fac19d13e9 0x1a125cac21305e6 0x1a225e9c0d301c2)) (q (w 0x5c3bd4bff88fa 0x30b63f98011002a 0x30be20e80f10d0d 0x298261ac2cd0289) (w 0xb141094c498e52 0x190c31f823718bb 0x5d661a817498bf 0x27c630c82e913e1))) (q (q (w 0x30d61fb818d0a11 0x96e12d83e50b7d 0x282a398c40f0e61 0x762630c48505ca) (w 0x169c2a44c6381f2 0x6e441c8565108e 0x1e3c4ee854f037a 0x211e1a485308373)) (q (w 0x1e4449281b91086 0x153c0de81b70c2a 0x40c44e4c659092 0xb2c151489d8c26) (w 0x184c14080f104a2 0x319e4d6871a8597 0x148c303889d0596 0x6e42f8840d1072)))) (q (q (q (w 0x210430986150f22 0x6f40dd861918ca 0x6e6424854f0502 0x293c0f987290555) (w 0x6ee1408845054a 0x3f43ee82bb1079 0x6e442688490376 0x6e642088390c26)) (q (w 0xabc07c81e90e35 0xa0434e833903e7 0x210c1a48b548597 0x153c0de81b70596) (w 0x1f720dbc1b91092 0x21240db81b98576 0x7ca0dbc83d1072 0x183414081bb01d2))) (q (q (w 0x15220ddc1b71096 0x3e445041bd96fe 0x18344228afa83e7 0x6dc42588390376) (w 0x20f442482bb0fba 0x6ec0748c668377 0xaec3ee883903e6 0xa040db884b107a)) (q (w 0x8a462e41b79092 0x73c03b829f0406 0x122c21241bb908a 0x1834520884b0ffe) (w 0x2c152829f1082 0xa042a98251108a 0xb2e42482cb1086 0x2bec19cc5f70191)))))) (q (q (q (q (q (w 0x7245788213059a 0x21140dd871b0596 0x7a41548251036e 0x1c6a0dbc281055e) (w 0x7a40db80e901f2 0x18520dbc281055e 0x6dc0dc41bb837a 0x6de41c883d1092)) (q (w 0xa7a0dcc3ab06f9 0x29b42a441bd81f2 0x10961dc835a8597 0x1c6e33285fd0889) (w 0x193a3eec3611615 0x18d23ffc6190976 0xfdc28548398b16 0x210e03881249083))) (q (q (w 0x20f40db82b71075 0xa1c15541b79092 0xefc11c85a09077 0x20f62508642877f) (w 0x1242422c26b1519 0xa1c56644918746 0xee01d835a9093 0x2a3a425c5990c89)) (q (w 0x143f2484d952a 0x1f9607e88a2800b 0x2b7a450c55315e5 0x154c5b448a38aa6) (w 0x1ba630886e894db 0x22c24b9c56b12e5 0x154459648b18c22 0x157e2af8806959b)))) (q (q (q (w 0x2d0a180c6230601 0xe6438b45c98b92 0x201e5b1894e8e2f 0x2efa4a7c56b1631) (w 0x184c5b74af38c26 0x2c662ae8b7c9617 0x2f02596c1a3179d 0x64c5d14b438996)) (q (w 0x13d41cb84f696ab 0x13de2438b4e89eb 0x2d0a5a7c3a316ed 0x11ec1c54b4387da) (w 0x1e0c4dd4b6388de 0x182c252810105f2 0x2dbe019842e8f07 0x1d9c39985f31621))) (q (q (w 0x19141df815e9623 0x2dde3348a02877f 0x181a5bec4a11009 0x42c2204ba38a46) (w 0x151a5dfc367082e 0x2f3e2908bc186ce 0x10f41be840d117d 0x1e64388878f0c92)) (q (w 0x2dc64798b70917f 0x1912632c6230c0d 0x1532633c59905ee 0xda42d38441009a) (w 0x17ac5a1838b0d0a 0x2d0e0db89dd0c92 0x78a4edc5eb13b5 0x2c1c41a4c69808a))))) (q (q (q (q (w 0x31b643f891718d7 0x31be03881e903fd 0x31c6009800f020d 0x10f4085836d140d) (w 0x134a503c1b7123e 0x2424639c6cf0e8e 0xd9c2204c75917a 0x2ebe0818bae98ef)) (q (w 0x51263cc41f0889 0x5160bc817b0342 0x25bc24386e50855 0x1a6c071417b9252) (w 0x227263dc1b70cee 0x65c603489d8502 0x238263ec48507ee 0x20da63fc4c3097a))) (q (q (w 0x31fe63f88270976 0x2b0a640c4bd17e9 0x2dfc4504a0f941e 0x1f040cb87fc96ff) (w 0x6140c687be9907 0x8842c64c839906 0x32162f585310a5a 0x5400880170f39)) (q (w 0x136c2224c878f9e 0x100c24f851c9913 0x173c10d894e9917 0xb8c31b494f8b96) (w 0x95c11a8c5c991b 0x5dc4cd815902b6 0x43c263843e82b3 0x131426589aa98bb)))) (q (q (q (w 0x19a45a44c8f836e 0x14241d185049923 0x2a4e0db8a929927 0x19da558c1b71561) (w 0x6dc0064677836e 0x19ee0db867a801b 0x1a12564c1b71591 0x6dc33e4685836e)) (q (w 0x1a0e0db86828cfb 0x1b52369c1b70da5 0x6dc36846d5836e 0x1a060db86808da3) (w 0x20fa103c1b7040d 0x6dc4d5483f836e 0x1a460db86909357 0x23720dbc1b717a5))) (q (q (w 0x2f5a5e9c7f70892 0xdec47b854b0aca 0x10bc03c834906f2 0x23343fb890d0fa6) (w 0x26ac131891917a6 0x142464985c50792 0x97c00285e50ada 0x7a4100437b8486)) (q (w 0xdec19745c580e2 0x27744e987550df6 0x1b8437386e30c92 0x277c32a8923031e) (w 0xc2c26186530c42 0x14b41d6850686f7 0x7044d5834707e2 0x159447b85b10b66))))))))) (q (q (q (q (q (q (q (q (w 0x24943aa8991121a 0x15b419786fb0dfe 0x130c61a45078a9e 0x10c422488cc8dc3) (w 0x14b448c83ad11ba 0x1d344b789250c92 0x2ac41a386e10e9e 0x2434134856511ee)) (q (w 0x142f289df1246 0x81c36b854f0fee 0x188432a82430ada 0x300418584c30ca6) (w 0x277c32a8507042e 0xa6c00286210bca 0xadc15a871f06f6 0x63c2618a590ca6))) (q (q (w 0x48406444318616 0x10841568321059a 0x1d34324891911ba 0x22dc3e982890dc2) (w 0x7f403b807903ca 0x584325825f0406 0x31bc261830b1246 0x3cc45b45078fee)) (q (w 0x9d410146e381ce 0x1b8448687d300f2 0xcbc37f87550b4e 0x6fc3fb84310a0e) (w 0xad438f837b0536 0x195452c818f056e 0x1f4a1bdc30b0986 0x1a12218c079186a)))) (q (q (q (w 0x33c0b5816d0092 0x5b2067c0db029a 0x6dc097816b0092 0x1d04067849101a6) (w 0xf241c586cd0d62 0x15b428285091926 0x1bfc3aa86f90d6e 0x4bc049816c8093)) (q (w 0x1aec06dc6af0d06 0x30d413187590da6 0x63c09281ad0fa6 0x36c369412f902e) (w 0x1d643e986bb04c6 0x384097843100f2 0x32c0c780df01a6 0x233448c8bd281b7))) (q (q (w 0x124197824301b6 0x63c4fb82b70fee 0x247432a856d1246 0x141bd862113be) (w 0xc2c2618653056a 0x34c070812e8093 0xe2c3a080cf0922 0x142464983c90d9a)) (q (w 0xadc3fb84310a0a 0x1ae43a8832f0486 0xad400280490dfa 0x247432a856d031e) (w 0x130c329862113be 0x1c7c1bd80cb0616 0x1a0c36481e28093 0x36e060804f019f))))) (q (q (q (q (w 0x5bc061804b019d 0x12e2a180db02d6 0xa6a067c6bd038d 0xfdc3ea40db84f6) (w 0xfdc1fa87d0825f 0x23c1f280b682db 0x18242c88b950bba 0x2e2431a408f871a)) (q (w 0x192c48986710c32 0x23e04781dc816f 0x148429883790a95 0x1da43d989250aaa) (w 0x15042ee41c78f6a 0x74c2c8808f04c7 0x2dc0e388f7039a 0x8040df81df03ca))) (q (q (w 0x1f4c48680790406 0x11b41f48c3507ea 0x192c14685050a12 0x1ecc49484c309f2) (w 0xcbc12f87b90eaa 0xadc3fb89030e3e 0x1243dd8701056a 0x2432047c18f0616)) (q (w 0x81a05bc56507ea 0x151c36b804b01b6 0x86c1a6837904d2 0x71c5a9852f0a62) (w 0x130c1fa83f70a42 0x24943dd868f0d76 0x24043da87690f66 0x12e05b88f70a9e)))) (q (q (q (w 0x163430e812d0585 0x19f42968715040e 0xdac1bc86d70db2 0x77c5a9854b04d2) (w 0x1f4c03c81fb0a42 0x70c1fa83f707e2 0x12c0df828f042e 0x1ecc49280b711ee)) (q (w 0x240412f87b50ed2 0x1fdc04785090a9e 0xadc15a871f000a 0x1ee43808755065e) (w 0x130c18580490f76 0x7941094049831e 0x12e2ff8627055e 0x14842d385510595))) (q (q (w 0x2de34186c0811f 0x36e36886c703c5 0x2c92096c3f50b9d 0x11bc5d841c78976) (w 0x148460f41d38966 0x4400a878a8437 0xe2a13dc8e7002e 0xd8c1be428f8d0a)) (q (w 0x17fc4f342c387d6 0x8e411b815e8597 0x193c1e385ca86f7 0x1e143c7893d0b5a) (w 0x16cc2a644318f2e 0xe2c0db836903c2 0x19ec35041e19356 0x150e0608c7a8a0f)))))) (q (q (q (q (q (w 0x301c21683eb1591 0x1c6233dc3450696 0x2882350c4b90966 0xac415686af83ca) (w 0xac435787e68d6f 0x1ae639486648d5f 0x310236bc345051d 0x43c21f46d988fa)) (q (w 0xec29c443f899e 0x15dc2b983930a6e 0x1b8629d88f28077 0x1fca373c1f710bd) (w 0x17dc22246ff81ea 0x1f561fd8c068e2b 0x268a4c8c619126d 0x16144d549a38b4e))) (q (q (w 0x28861b3837c93cf 0x15dc2bc84190c0d 0x49252cc6130502 0x3e437b4b5381e6) (w 0xd244794b8981d2 0x181c30988c897af 0x15dc2bc840d081e 0xd0c1a486e0983f)) (q (w 0xc7441746e18ae6 0x15e425884bd0cca 0xadc43c4c7b8aea 0x325e140800a992b) (w 0x83c479898f0a71 0x8462bb85730422 0x1fca37fc6ff1025 0x2b4421b4c998576)))) (q (q (q (w 0x326e15b889095a3 0x84264ec53310f1 0x14ba108c8f30c22 0x327210ec21d0446) (w 0x5c40ad4c9d856e 0xb5416e86d482e3 0x2462650cb63193f 0x328e324893d1246)) (q (w 0x26aa4d1c5511345 0xd9c55942e385c6 0x1bfe0cc86fe9567 0x18ca64ecc9d1205) (w 0x2a7a652c61b08ea 0x2b9c4914a9f863a 0x32a64f08444994f 0x326264ecc9d1121))) (q (q (w 0x2aca655c8910892 0x14e2559c64913ba 0x2aca656c1f703de 0x77c30a878f18f6) (w 0x32b2657c55b193a 0x15de64e85770ae6 0x15dc13b866b0cb9 0x17ac307843d0962)) (q (w 0x277452a854b11e6 0x15d42bc820d0c92 0x156c64e81df041e 0x306c65788e706ce) (w 0x8362ad8cab11b2 0x23cc307857710bd 0x277464e81df14aa 0x83e2ad86150f1e))))) (q (q (q (q (w 0x83e107844711b1 0x286213bc60f0aed 0x19c4236864d0c16 0x67c2ec8c070a12) (w 0x9d43e7840b07ee 0x23cc56f85a711fe 0x15d42bc81f704ee 0x97c2b983990726)) (q (w 0x1e6c3808c9d03be 0x1e643aa878f13ba 0x224430a820f11ce 0x217c106890b0ab6) (w 0x17602e8374841b 0x83e0fb81ef0a75 0x325213bc2bb1121 0x153c2a9885f0422))) (q (q (w 0x112c1b388d88727 0x21e410885530162 0x224438f82b703ee 0x3272058cc9d03be) (w 0x2c464c42118dce 0x3252058c89111ce 0x834108803b0c22 0x16ac4d5403b9122)) (q (w 0x83437088c88423 0x2ffc64e81f703de 0xa94169860d120e 0x7a41408b89053e) (w 0xaec0f788790fe6 0x18543c8871f056e 0x2c401d88f30aa6 0x3274448820d1192)))) (q (q (q (w 0x67437f403b9206 0x7de30c86348163 0x1b22106c64918ed 0x15de58783998d06) (w 0x1da448c85eb1781 0x12ec3ff87b513ee 0x18645f686508af3 0x15fc4d5464d8b4e)) (q (w 0x28cc517457f8b02 0x1b9e4fd8a8e8dc3 0x1ed42f587691781 0xd9c2d38a8f0dce) (w 0x16e02d83748dcf 0xe0a37fc349085d 0x11f455547ff96e6 0x286625d8c1093f7))) (q (q (w 0x2dce2988bdb0a59 0x2fb625f85b10c9d 0x30461a48475171d 0xd9c20a84c50879) (w 0x3276340876e9933 0xfc41a38b650a15 0x1fcc13b8902868f 0x1fce1838b7a84ef)) (q (w 0x1a12655c4170cf9 0x18d2085c10b0222 0x2a3a088c61d05b2 0xd2458c4cad8c32) (w 0x31ec4854b198a42 0x11ec285490b8976 0x32be13089aa98f7 0x1b4e18483070da5))))))) (q (q (q (q (q (q (w 0x23ca55ccab9126d 0x7a44508b890d3a 0x32c613b890303be 0xaba0bdc40f02f5) (w 0x1e3c4ee83671962 0x32c614089030c2a 0x9dc658844b11b1 0x77c2a64cb18e3e)) (q (w 0x32d62d38cb38562 0x240c6588c9b10f1 0x156c481487991ce 0x2c845a0487990f2) (w 0x326e2f2854891cf 0x1e3a658c5a7151e 0x307c65bc61510b2 0x21e448589030502))) (q (q (w 0x242e4818891192a 0x152260fc07716a5 0x1bda65cc2450496 0x1f3c02a8073162e) (w 0x2c4092882f1026 0x5f40c78199033e 0x241a058c87904ee 0x11f44098907939a)) (q (w 0x1e643aa85050cf2 0x1c7c4d68b890c2a 0xa0446482af0162 0x9dc481887914b2) (w 0x240c64a890b11b2 0x2f5c1c240b19122 0x1f3c37b83f70c56 0x18403b807900e2)))) (q (q (q (w 0x240a37bc87904ee 0x1dc0924a598c2a 0x25ae1a4896a97af 0x241a534c28914d1) (w 0x1f3c1fb850b08fa 0x1bdc092817d035a 0x3d43cc87110eaa 0x21e442f827714b2)) (q (w 0x1bde4818891192a 0x2e24219803f0cf5 0x9dc45585690196 0x321233dc8791206) (w 0x28bc3668bab0ede 0x20bc47984b70692 0x1f3c2ee8c3f0aca 0xfc41fa83f711fe))) (q (q (w 0x142c1f483c70cf6 0x1e644b789250eaa 0x15a42ba8a590f22 0x9dc01d88ab0ae6) (w 0x22440cc885f0162 0x21e437b881308fe 0xee4818891192a 0x2322058c3750889)) (q (w 0x236413b803b0892 0xee48183931216 0x224213bc0e10cf9 0x138c648403b8076) (w 0x12de17289408727 0x1a142b4c36f0881 0xbe441e45738216 0x2d9421545758cda))))) (q (q (q (q (w 0x9fc3c4467b869e 0x2d5a102c571040a 0x81438c8a0706da 0x1924207800d0cfa) (w 0x1d14247420593ba 0x30441c5427f8dba 0x2ccc44946f78d0a 0x22643118b850c8e)) (q (w 0x1d0424747458c1a 0x191c30b864e891f 0x1dbc30e88388e83 0x1dbe23a86cd1356) (w 0x123a3e7c61d0c69 0x23f2247c6cd0ede 0xe4c440476f8b96 0xe4e40f887f10e6))) (q (q (w 0x132c30c817b0715 0xec5784813898a 0x20e6311811e905f 0x11d44d582d7091d) (w 0xd2c1b1828e891f 0x217e257881a907b 0x1d1243ccb071061 0x26f23a2c8971476)) (q (w 0x2742448ccb115d2 0x2dd415648ab8076 0x122414748c98c2e 0x172a46cc0dd08ee) (w 0xe2a479c3c5079a 0x1cd448248ff868a 0x187c1c549038ad6 0x241e32a8653079a)))) (q (q (q (w 0x312202fc09b00bd 0xec394490b8076 0x121c23a87188e53 0x281e5be888a93a3) (w 0x296641a84a10ff9 0x18ea47fc8ff0855 0x59c47e4ae98756 0x21fc0b3887a95e3)) (q (w 0x20f2599c88110ea 0x6da41ec34506d2 0x20f41c58441022a 0x131c069840f068a) (w 0x6a43fe4b57899a 0x29be53780c896cb 0x11025bac66d1115 0x19a44454b7d822a))) (q (q (w 0x298c4104b899132 0x2d244104bab8c46 0x133408b84409823 0x341c586a50796) (w 0x384002840f036e 0x2e0c484400d81a6 0x19b443d46a591fa 0x2df42694c4990e6)) (q (w 0x134e367874706d2 0x245c308828110c1 0x1d1e01d887f11f2 0x14da352c03b0d49) (w 0x34446c48618bf6 0x84e01d821291b3 0x27249ac03b1269 0xec50e409d8076)))))) (q (q (q (q (q (w 0xbce01d82f2943b 0x168a520c03b1481 0xec3a445a38076 0xbc601d82f08e93) (w 0x24ca57dc03b15f5 0xec3f349338076 0x4601d80108fcf 0x5a00ac03b0029)) (q (w 0xec5c140178076 0x2bce01d8af296fb 0x317a5c1c03b1839 0xec5ca4c1d8076) (w 0x56601d8158972b 0x1ae235bc03b0d6d 0xec35746b98076 0xee01d804a8d5f))) (q (q (w 0x141a025c6f11209 0x38a283c0050182 0xe2c34f8c770182 0x2bf2378c029000a) (w 0x20840d4812500c2 0xe0a62fc7e31116 0x1e32642c12500c2 0x2c1c40d4c918022)) (q (w 0x5ec4d54c958ffa 0x32c64948b3b191a 0x150e00281150a85 0xbb2293c62f0a4d) (w 0x217435c42ed8d02 0x17cc17a8a410d03 0xa0407a82a5053e 0x1fb443988ef101a)))) (q (q (q (w 0x1ae442e82f09977 0xa043118a4f0546 0x32fe30688ef197b 0x2584660c7290cc1) (w 0x1fe44b0c6690c46 0x330e3f087ed0ff6 0x21a4662c2b90fc5 0x33260658bee998f)) (q (w 0x332e20789e9145d 0xbb24a6c94d18ed 0x546484ccd8c3a 0x165429c4c91802e) (w 0x14ea667c565039a 0x15940e68cd18b2a 0x17d416987a499a7 0x1e960e886111872))) (q (q (w 0x331c42880cb0d39 0x30e65f78ccb111a 0x2084428831d0d5d 0x25b42ff866099ab) (w 0x334c33a8cd7863a 0x315c410834319aa 0x12c420784f9097a 0x315e446889710a2)) (q (w 0x80a582c7291609 0x5e266ac35b00ee 0xc744b68c3f1812 0x33664108c099086) (w 0x192444184b116ae 0x37c40289d50f1e 0x10ac1a187a510d2 0x1e44494840f12de))))) (q (q (q (q (w 0x225c44680cb0c2a 0x332c44c8c5710a2 0x20123d2cbef1872 0x32c06a8c39939a) (w 0x1e945f78cc70fc6 0xbc418f8c3298af 0x13e421c844e9867 0xc7c1094cc7884e)) (q (w 0x183449989c0863f 0xefa66ec0cb19b7 0x19143048b770ba6 0x337e28e86230c86) (w 0x275466f82fb1981 0x21a406f8805140e 0x188c25880cb19ba 0x5d40bc49d59116))) (q (q (w 0x174c2df40a7814e 0x5d628e864507b6 0x315c44c89d517dd 0xf6e66387a51712) (w 0x174e3ed80d9103d 0xa7c3d2c1c9105d 0x109c21c845293ab 0x13c587445389f2)) (q (w 0x306621c8c1898af 0x25a445781df17b9 0x207c604831d0342 0xb8431d48af90fe) (w 0x330615b888097bb 0x337634e8a2f0fdd 0x1c7c66e82bb07b5 0x1e444b78bef0196)))) (q (q (q (w 0x1bc266ec40f0c2a 0x1c64269867d01a2 0x2c1c41584cd0de3 0x1c7c34e8ccb11f6) (w 0x1e3c32480cb198e 0x25bc2158029167e 0x2fbc20786150f22 0xd1466e8119051a)) (q (w 0x18543c8896f0856 0x2aac4154ccb881e 0xa8c3088885160e 0x131c230863705a6) (w 0x2fbc06582811996 0x1e444b7842b1252 0x1f82230c40f0c2a 0x332e15d8885856e))) (q (q (w 0x1f8266ec46107b6 0x103c3784cdf8576 0x133426383450052 0x12c444088af0053) (w 0x10ac2308119167e 0x1e3c324840f12de 0x2fbc06586150f22 0x337438f83db198e)) (q (w 0x3152230c3db056e 0x118420785251612 0x23e4664869c8de3 0x1bc623088650de2) (w 0x6bc6048b571069 0x36406f87f91032 0x1924216842b0196 0x21fc3c8878f12de)))))))) (q (q (q (q (q (q (q (w 0x245c47686f10c2a 0x331c23088651172 0xbc2230c4b1081e 0x164429d46f18b76) (w 0x148429848af8aca 0x207640e88669173 0xac2340c6230d01 0x1a0463f8b3f8632)) (q (w 0x293c178881d03ca 0x12f45f780cb0546 0xa0430684b10872 0x32fc3348cda903b) (w 0x28bc47d4b579992 0x3324207869d13d2 0x12c440e871f16ae 0x36443d481d88c2))) (q (q (w 0x37c3f04b578fea 0x1682518ca310fb2 0x57c3238085010e 0x14de2b28536997f) (w 0x275e4eb8b651019 0x68c60383fb0f79 0x96c0bc4b6582fa 0x19945ab8b651993)) (q (w 0x174c5a4831d0cce 0x12f431184b11462 0x199c66b45d397de 0x12c415b881f10f6) (w 0x1f543e14a31897a 0x207c60481a702fa 0x69c3df47d5909e 0x6b43e04b578342)))) (q (q (q (w 0x1f525abcb570ffa 0x32c2e98a31056e 0x12c425e82bb17de 0x18b401483928ba7) (w 0x174c6658119000a 0x19245f78461103a 0x1e444b7842b0f1e 0xadc20783db0c2a)) (q (w 0xf6c40e8cc107b6 0x199c6198b848053 0x118634082f087b7 0x2eaa2e9c60d1979) (w 0xaaa3a2c7450b4a 0x1684394838f03d2 0x1cb432381c903a2 0xbe450f8a23170a))) (q (q (w 0x168630686230502 0x1d142d082bb0fb1 0x11b4258871f18d6 0x13ec23f847d097a) (w 0xa430a87970f0a 0x32542578c6c8b43 0x12f423e847f0b42 0x1c4464245a18052)) (q (w 0xaec44547458f32 0x11823eac5a10fda 0x23b4306872d05ee 0x4643d28cbb0916) (w 0xa4258885b0faa 0x2012230c2810b42 0x1cfa3eac7d90576 0x1ca4357481d8576))))) (q (q (q (q (w 0x216e3948bd88d5f 0x28c614082f51486 0x3b45b2c9ad0e7d 0xa04518891b13aa) (w 0xbd442d8a409463 0x1c7a4eac28113aa 0x28c6014848b1462 0xaec5c2c9ad0ef5)) (q (w 0x275407680ff1462 0x122c3ea82810e3e 0x29044c347d58052 0x27524c3c31b0e52) (w 0xd9c4504a3181ea 0x1a74407853303be 0x3e44d680189757 0x1e3c4ee8bab01d2))) (q (q (w 0x1f5451882810c2a 0x1f56014848b0e3e 0x264a518c2bb112d 0x206430686691266) (w 0x330c4b08a309757 0x14c406e81c49463 0x1d9c4b78925085e 0x20bc10a8b0914aa)) (q (w 0x103c29981df0a42 0x1d0a5ecc7470d3a 0x30ce07480f9135a 0x122442a86c117b2) (w 0x1c7c14081af1756 0x4644b08c6d000a 0x168423087d51462 0x2156258802908da)))) (q (q (q (w 0x4943b680611889 0x14cc0ef8a5506ce 0x215461987470692 0x1f5438f8a3112c2) (w 0x12c42d0828108c2 0x3322230c02908da 0x173c13387c30346 0x19943c2887b0b4a)) (q (w 0xc7431187970cce 0x21a430a88031692 0x11fc27d881f10fe 0xa425884bd08fa) (w 0xaec43445a188c2 0x11843a3c7e10b9f 0x1e455183848edb 0x1f56427812500c2))) (q (q (w 0x19ac28e83e91441 0x31da3eac7d510f6 0x134c34288558226 0x12c420787d50696) (w 0x1e3c32481af08da 0x1db430a87990e22 0xe2c439848b1006 0x1684243845d18e6)) (q (w 0x134e230886b0052 0x1a340e68ad903f5 0xabc39485f90c06 0xd0c0f480710562) (w 0x39c079842f0f1a 0x133440f47d58196 0x25bc3ea8c0909a6 0x1db40d786150f22)))))) (q (q (q (q (q (w 0x12c4207848b1006 0x1684439884f0052 0x24c0b444d388c2 0x2b0446c814d022a) (w 0x1e6c3c886bb12de 0x200c0be886b081e 0x24e0d887c3035e 0x18520a6c96f1621)) (q (w 0x21fc30484cd0126 0x2ddc17981748127 0x19a431186610636 0xdf41b488d882d3) (w 0x1e644b78711085e 0x200c30a840f0f22 0x14741f4868d02d2 0x30743048cdf0126))) (q (q (w 0x133433083050636 0x21a41c986230cd2 0x168443984d310fe 0x11b4258846110d6) (w 0xadc44540938052 0x9b4139821282eb 0x118615b87e28727 0x168604984d38572)) (q (w 0x21423b6c1a11041 0x26d23eac76d19b2 0x2144410873f063a 0x20143ea80e701e6) (w 0x5e412d86648fab 0x11fc15b87d490a3 0x12c42d084bd0052 0xe5c0a249618126)))) (q (q (q (w 0x24a518c25b0b7e 0x20824b0c96102ea 0x6bc4024aa3834a 0x2ff403283fc9583) (w 0x1c3c3c7837d0702 0xda422087370c92 0x103c21481b7022a 0x121c08c800509f2)) (q (w 0x4541a5867c87fb 0x10bc1b384410226 0x1e443c7896f0c92 0x185408c8005081e) (w 0x1b3439187d507fa 0x117424387190716 0x46400280930052 0x168425887d5099a))) (q (q (w 0x5a440243fd92c2 0x12c456083fd112e 0x16844b0802908da 0x15a608a856887fb) (w 0xff604982b707f9 0x2a9439289dd179d 0xc6c60e8609111a 0x19a432e86610b4a)) (q (w 0x12c420788970c46 0x122c04980df08da 0xadc4b0802907fa 0x74439640938126) (w 0xc4c10943fd8c22 0xac437485a18632 0x15344a481df11f6 0xf2c1e884cd106e))))) (q (q (q (q (w 0x1f562908b0e8e47 0x1a7447d856906ce 0xaec36387fb01ea 0x27743918c7513a2) (w 0x226430a878f0c92 0x219c22e840f1102 0x206c23e8487117a 0x1c8e04980290916)) (q (w 0x22f41a588550cf9 0x226242ac40f0ad2 0x24c3918961856e 0xaec04988988e47) (w 0x3302560c0930ff6 0x2b0444c847f10be 0xa40498723122e 0x103c2b488d8961f))) (q (q (w 0x21542174569917a 0x1854207879112de 0x117438c8c730ad2 0x217c2448b0f117a) (w 0x2b0439189170052 0xc6417840298126 0x77c1fe82b10ad3 0x1ac4a4854d11f6)) (q (w 0xf2c1e884cd106e 0x2a14014483790ce 0x24c3918917106e 0xa604988991982) (w 0xa7c2ff81d1197d 0x24e30682f90546 0x13ca391c10f1595 0x13ce5868a6107c6)))) (q (q (q (w 0x24d241bc499165d 0x1cb242ac6670b32 0x20bc30682f70392 0x5c00a801890bf) (w 0x1a7447148678022 0x1a7453948bd90e6 0x2fbc3c880cb12de 0x562539c40f0c2a)) (q (w 0xaec3f64a858266 0x3b407f877a9583 0xa044d64b0f8fb2 0x2dde2078cb69623) (w 0x1dc03881330f19 0x2dda0acc12502b2 0xaec3fd40298052 0x2f6661c88969757))) (q (q (w 0x72404685ff1339 0xa7c0af82a30126 0x204a046c91b0c1a 0x35c2b940938216) (w 0x220c3f18813019a 0x1e3c3248791081e 0x84a066c0290c2a 0x56c0e4813504a2)) (q (w 0x9f42b9491b853e 0x8f42938589191e 0x246c1698a430c6a 0x103c34e888d06a2) (w 0x11b419986490c32 0x9f640284cf1042 0x9f407680ff16c9 0x1f8c4028aa30502))))))) (q (q (q (q (q (q (w 0x2b8c19988131116 0x103c066842f085a 0x25bc26784530e3e 0x18643c8817b1252) (w 0x21a401486150f1e 0x17fc2ba808c819b 0x281c40282a31546 0x225c06a860d1476)) (q (w 0x236065888b0fc6 0xbc413ec1e5167d 0x15d630689c10a4f 0x1a1439d80631541) (w 0xd441c5810b0ae6 0x2fc29089c9069e 0x293444681bf020a 0x103c21383fd0e5a))) (q (q (w 0xa0401484cb098a 0x1f1429388830fc6 0x18340be81a50356 0xa426788210aea) (w 0x1cfc063817680c7 0x29340e485a1136a 0x273a085c2810e5a 0x42a0d5c2f10b42)) (q (w 0x18342ba80630a4e 0x23444588971042 0x133c25884530e3e 0x18e43480cd0052) (w 0x1e22046ca5f159d 0x24f432782c10a8a 0x44c41e40cd8c32 0x1b7c37a824b0622)))) (q (q (q (w 0x24f432783cd0666 0x3342078649087a 0x25bc324842f087a 0x1e443c7848708ea) (w 0x2b3c30a8bef1596 0x336014840f0c32 0x32c06a808d17b1 0xb061688212811b)) (q (w 0xac439f81e5018e 0x7242d0803b136a 0x1834140872d149a 0x2082168c5270aea) (w 0x33444b82d10e46 0x1c7c01487e3011a 0x23fa031c86900c6 0x317a046c8d90d0a))) (q (q (w 0x201407a869d1452 0x1c4408c8a730916 0x12ec26786150f32 0x34404640cd8052) (w 0x15d4410408d81ba 0x33444b8029099e 0x42c2b489b488a7 0x3a407c873f0c1a)) (q (w 0x151613681fa8217 0x33444b810b08a5 0x1c7c44588210352 0x133c25d84b100c6) (w 0x273a031c8690052 0xbc40f381fb049e 0x18e0318b76819b 0x7ec100856503b9))))) (q (q (q (q (w 0x6a42508a848217 0x15a61a586d688a7 0x18344e08a4f0355 0x12ec56080628357) (w 0x9c5ed46d78052 0x1fbc29085310a5a 0x103c106878e8deb 0x6ac3fc47238c2a)) (q (w 0xaec0d5c7db0502 0xd2436186f48f13 0x249400287ef1026 0x1bd601486150f22) (w 0x46c06b8c3b0125 0xa430a87910dea 0x46e38f87230d3a 0x1bd63f78a6d0fa9))) (q (q (w 0x56c14f8135131d 0x20ac0d282531482 0xd4447fc69d101e 0x204c36586f50126) (w 0x10bc571846d0666 0x25bc207811b17de 0x18543c789dd0f22 0x1b5c01484cf0962)) (q (w 0x1c7c391869d0876 0x133c38f80630f12 0x16cc24740938052 0x2c44587411b9322) (w 0x123e0658ae30576 0x31da36bc52707f9 0x1bd2391c649081e 0x1fe4391843b0dae)))) (q (q (q (w 0x1b2426789dd0fb6 0xa426584c50dbe 0x1e3c24782bb0666 0x32c2178bef0752) (w 0x18543c8896f081e 0x24e38f80630126 0x1b4c2c585af0ca1 0x323465887350692)) (q (w 0x1dcc49e89290852 0x123e30c817b0dbe 0x30408b800101c5 0x123c215848b041a) (w 0x133c4b7878f081e 0x1a9c34f84cb098a 0x24c08c80051026 0xa403186150f22))) (q (q (w 0xd2447f88bc8003 0x2fbc2178ae308da 0x1e444b7840f0002 0x133c25d84b10c2a) (w 0x492000c71f0052 0x1c44071c38500c2 0x9fc1d186150f32 0x45e08c800513ae)) (q (w 0xda422080430701 0x1e64388878f0c92 0x10a408b88d9041b 0x133c25d8615081e) (w 0x1401484cb098a 0x45e00080930232 0x6a412982f11381 0x22f4584882b0c1a)))))) (q (q (q (q (q (w 0x12c434fc3490d3a 0x24c38f84cf0976 0x25bc08b842b0002 0x103c01486150f22) (w 0x1a9e2d082b0822f 0x408b869f085d 0x18543c8896f081e 0xa426784bb0962)) (q (w 0x46a000c71f0126 0x168432882150692 0x1ff400c89b5060a 0x24f4494861915c6) (w 0xea408c80050f1e 0x1e444b7840f085e 0x45e0148bef0c2a 0x168208dc2f107f9))) (q (q (w 0x26d40f481fb0452 0x1d0c0e883fd00e2 0x7242d0469f91f2 0x1c8417889b50e5a) (w 0x1b4e30680f901d2 0x1b5e5e085e5126d 0x3e434f811b0da5 0x33208dc27d01d2)) (q (w 0x208c0e883fd00e2 0x3a408d88351056 0x32c217834901f2 0x18543c8896f081e) (w 0x3d407480f9022e 0x12ec03180010196 0x1c7c01484cb099e 0x213a000cb770126)))) (q (q (q (w 0x200c0d2845502b2 0x10e4213820d011a 0x132c26284b110d6 0x133c40f84bb10e6) (w 0x11b421780cb0002 0x18543c8896f0856 0x14da046c40f0052 0x13c43d89450a3e)) (q (w 0x20f4220838307f2 0x18243c680bf0ad2 0x21fc3e1806100ee 0x123c61f81251086) (w 0x19243c8840f0196 0x1e64388878f13ba 0x131443580630c2a 0xd2434683430996))) (q (q (w 0x207c25d88730352 0x44278029099e 0x334c4364093811a 0x26d418285a10ca2) (w 0x56407980e70f1a 0x11b430c848b1006 0xfe4624851c819b 0x2fc41e838307d2)) (q (w 0x1f0c03080770f1a 0x21ac61f81251086 0x13a08bc8730352 0x1474624811b9686) (w 0x15a4021838307d2 0x21ac3cc871113ba 0xd141a5800110e6 0x18543c786490882))))) (q (q (q (q (w 0x83a021c40f0052 0x9c42e686a70af6 0xfa43e180bd04be 0x21ec2d3894f189e) (w 0x1dc0188037115e 0xd9c02180bf0f1a 0x9fc0a4811718e2 0x2fbc23680cd10fe)) (q (w 0x1a341a283490126 0x1e3c49e84270352 0x1e5c3c287990e22 0x213c43580630c2a) (w 0x21cc26584c50962 0xa4267881f0976 0x337c04683430002 0x65bb800100c6))) (q (q (w 0x344eb83a301c5 0x1c4421780cb01be 0x1e64106896f0c92 0x103c30a87910f1e) (w 0x131426784bb0002 0x1152006c1190052 0x315400684270872 0x275c092400d881e)) (q (w 0x201bc0cb01be 0xffc28e4043856e 0x19fc10940638cda 0x2a94669808d8b42) (w 0x26d2049c253100a 0x39c39f8991060a 0x14741f487450f0e 0x224c402866f06ce)))) (q (q (q (w 0x25bc49e82b70126 0x122c30a87910f1e 0x192c207862d0c32 0x11b41a180010052) (w 0x225a049c1a90852 0x168405540bf8cda 0xe0c030812518e2 0x14741f483ff080e)) (q (w 0x6a41298cd3017e 0x2ae1b3888d1126 0x1340f182450ca1 0x169c5e0854d0bca) (w 0x2aa05fc3670882 0x2fa055c4b1188e 0x1e3c32489dd127a 0x52402180ab0c2a))) (q (w 0x109c1a4809304fe 0x12ec000828d081e 0x1b3c362846d0686 0xa426584c50752) (w 0x10e258800d0666 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4464589504578656575540),(2,548888),(4,125906229428372),(5,959366238378950809),(6,36573917221512752847822916),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(20,4649124500410815144021),(25,126035018141776923609833493),(27,46246430547039911959314453),(29,139105066647721),(33,306282213395537546671406384897225149571157),(36,4685909879624235917343),(37,208924121587804),(39,1612345847780139015),(41,124824173590529663033212935),(44,63140865368410444705342629295335899156),(45,13826056335),(46,13826056359),(47,7305658338148032249991),(49,76473450434700800018735264),(53,24093073512),(70,8191138089630942093469),(71,4685981957011764920358),(78,4422080338314117699579800034803847),(79,72845455265533977341075596),(83,549711271537550549223010877575),(86,113260906135695),(88,999917328870785158),(91,1319590975911280644),(103,1747451633954234372),(109,3910970977696532979718),(119,117108659953811),(133,596741507091464576815783280772),(136,1711436585125765173),(141,309075992738829831775396558712409026519610942250082308),(143,9445872513900143747292),(150,13577312605488242499632),(151,1134986279256858705),(157,986386185466314899),(162,549711270910478344306996428942),(166,844352487454027600430143037522),(179,1148557009375502556),(180,77078356066365883634942109),(182,131951059804241),(184,552187755488861408068214431892),(186,123153423269941),(189,15385147574503235821645),(213,54710129021687399526416408),(219,15089819494550180372486),(220,12101555061892823228486),(221,544996035031482406),(222,846776246755074181),(226,1315079681447600132),(227,314466089824205014045408100372),(233,29319808824936074953621524),(234,99517413433477),(236,1031423832416747653),(237,131401304367238),(240,267899005967532563279317726437322131848590615181099029),(249,1139510222869700741),(251,1711437685778645052),(258,37726170785759898581276540879451865729101782368260),(259,1769972931565568044),(263,8707894634869595381927),(264,2292187139941215097370564656316460),(265,12483674284),(268,1711436584051941421),(269,3837377677628698558484),(270,13134550210374361653293),(288,1720444884831576111),(296,1482927),(297,122057536045215),(301,16108085391),(305,628946386445513113324024627374),(315,119989023840511190087385094),(317,1008926177124515936),(318,11745435807),(327,262470492037476332790507159556),(335,103366241058964),(340,1556661),(352,75564874335436931207626906),(353,12101532540046865457220),(357,1153060608667254963),(359,1153061707239088283),(360,1139510222869749824),(369,20771337592410081520240230993746149422),(374,262462633392378466706752110620),(376,139100905971886),(377,139100905914525),(383,138551150149788),(384,1148555905836744852),(385,38388006967749042185682992),(399,1148522920823586975),(402,38388006895679902000398401),(408,80273342496835),(412,1103479775576621203),(413,108311694327940),(414,109411205955716),(415,116008275722372),(416,124804368744580),(419,881519697280694527872081698848),(425,11953940565911115702276),(429,116561924366468),(430,125358017388676),(431,125358554259588),(441,14362984647),(442,13826056326),(443,14362927238),(445,8744747577974843482260),(451,544992736093716518),(452,1013396238090010760),(453,15053020595190753755202),(455,112709740839044),(457,132503634845865),(458,113809252466820),(460,1328598175166021636),(461,120406322233476),(462,4686022487208448499743),(478,77380587633871627382005948),(479,5192923328738667914020240177209492),(487,68629144009654251201440942259461283910),(490,124825649582289029129879566),(493,77078356138423477673042079),(503,123314603042287727034376258),(505,4103816276144165912669568846023497614201585696),(510,125906699329705),(529,140199679279263),(530,130306356584580),(536,113945944521174806136946767),(543,12618144951404268347417),(553,626465670146826269379758555283),(559,1531276106215890964),(560,83571004317720),(562,126941712488478997090025498),(584,105181121517887267174752284),(597,1135030266232471708),(599,139100368904345),(603,14020088513048594620445),(617,10201538613),(618,2555846082063747991168796903096350),(633,633902378470176560832933511326),(634,1144037465621446814),(635,15385147564608570695757),(643,1106912743459423043588),(657,1868003),(659,1139514621721649311),(665,1482918),(669,1062977070777794724),(672,139654017433774),(673,215417284015135404566960578564),(674,8892118866382667677832),(687,13577366650332836798481),(692,262470492295739758674184388614),(697,1012738318503120915942388940804),(698,1139510222869749908),(699,886396503815519383892395081732),(700,4686036005155767066711),(703,2292182188181463838263381710028846),(709,13429734148748914294828),(710,13429788193594314162220),(711,13429788191944442740780),(720,12819202207),(721,633901471333153050184327495884),(731,13503584177088541343790),(735,131957436039342),(736,139654017376430),(738,1044931881915850887),(740,37480722203630075017445425),(743,98964167098393),(745,1148557008100040852),(749,77380144848956864486310063),(752,140204578291884),(760,1878068121400131634),(762,124806717800596),(789,1031423831812808851),(796,23958855784),(802,1153060608667254972),(804,3383639),(806,4686036006804832895036),(827,1751936540138848260),(828,12986944728738130296861),(829,881516070503235683983752314957),(830,1787965337157812228),(831,8191210155471317229725),(832,9408979010355333554348),(833,1823994134176776196),(834,1842008532686258180),(835,945855437886095507),(836,15385147558010427047996),(837,11400650838089163833364),(838,1026919676791791668),(839,3547445),(840,32038858743756181790359570),(841,414379000178327572),(842,9445881522748665897167),(844,3350797),(846,125906229469332),(848,119687567288493311217205314),(849,9335137996365948010692),(850,9335052399928568316011),(851,11544084639),(852,314463065295794454060159107080),(854,3547417),(855,17114169513),(856,3350811),(857,37782141979261094703915037),(858,3547421),(859,12752093353),(860,1148555359906676908),(861,3547423),(863,3252517),(865,3350821),(867,3252519),(869,3350823),(870,14352044320389790793794),(871,14499618272979467206722),(872,1783483730447679532),(874,1842030525603495980),(875,945894393560868001294305648702),(876,106390084249006641368277023),(878,14794766178158820032578),(879,14942340130748496445506),(880,1715926989540073554),(881,707149264137011320),(882,14020088513049064480837),(883,4686022496006152372311),(884,125906229502109),(885,3252537),(887,126035018123768025208995866),(888,9408979020804787773621),(891,462804790350095957188268001042685331816452),(895,1531279404348096532),(896,3547457),(897,3219805),(898,3252549),(899,2990405),(902,4685981949312096149512),(903,3481929),(904,3514697),(906,134705074331846),(907,77078319244940828349309135),(908,14610298737421724516418),(909,9408911456363406213310),(910,80273342496875),(911,168),(912,1026900988382969956),(915,38388006873161902521286687),(916,17114325164),(918,134153036538020),(920,454911396824776726),(922,1711437685778645084),(924,3514711),(926,954843394345042004),(927,80273342496832),(928,7748506940007999354957400151801950),(929,1134987379439861884),(931,98966248038452),(932,105015844151461),(933,1143994578694602878),(938,3514721),(939,12987016787982039638033),(942,126034501659974905484714052),(943,3449189),(944,3481957),(946,1616849445528829960),(948,3449191),(949,3481959),(950,725165861937610782),(951,111230030337156604477898832),(952,1080944183911415920),(955,14462814868921438027822),(956,963850593599782998),(957,684627416702812184),(961,1153060607123431581),(962,3481969),(965,1008886589873487968),(966,810728206269186100),(969,3121529),(970,12544348966810663952413),(974,657604719426961424),(975,66526762426390),(977,279807698175895011507852148768),(978,140199880630437),(983,13577871053491706593328),(984,119860593524856),(995,77380587633871627382128813),(999,1711436585125773371),(1002,13209192872247869095942),(1006,118211593625671),(1007,196823789379671),(1010,815235655193903188),(1011,17114218668),(1017,1720444884026400827),(1023,1697914239492603912),(1024,37782510954693660795961382),(1027,66495569216819112572518464),(1038,657599221734514713),(1041,711649014467035166),(1047,17114243244),(1051,9335047910078071152704),(1052,9445881522748665929948),(1053,12752216230),(1054,262470492369558261266127536146),(1055,119998505593084561080893444),(1056,1585320401322639377),(1057,761196308224704647),(1058,62870599741582824055120008),(1059,13134550210374361849892),(1060,9224227824150619873437),(1061,9445872508950931800237),(1062,1616862093402579038),(1064,77078245453455433774923935),(1065,981901280825409620),(1066,9408979020803512574109),(1067,720662262310903941),(1068,227055460081746),(1069,1148515773259808937),(1070,16040476847),(1071,140204712566953),(1072,9261364533069216522436),(1075,981897982155915292),(1078,1080962875139153972),(1084,1148549858522431518),(1090,810731503931105304),(1096,14094924830807268589662),(1101,77078245219249011094184093),(1102,117110136447109),(1104,1612355193830686758),(1105,1612355194434920486),(1106,1026907584580100126),(1107,7822126636516986896468),(1108,1026937271394050132),(1109,139105066721452),(1110,8855464092651978825812),(1111,9335137994714465509540),(1112,1031427681311695017),(1113,116009819324548),(1115,80273342496888),(1116,1603338648727093284),(1117,1026919679208005684),(1118,8264902534729476866100),(1119,62644818754065449564341822666352230470),(1124,1720513058311233630),(1139,3925104038989091344091778979019548262719127584),(1145,13577312604388730724423),(1153,1711506405389590620),(1155,8276168942867201469388755357417534),(1157,1153061709319880876),(1164,188022797295698),(1166,1720444885033271358),(1167,1540282755446382614),(1168,6383316631413488566420),(1169,1720444882952806462),(1170,3416421),(1171,1544791851490902024),(1172,3416445),(1173,37782916796576829731733536),(1174,38388006945224996063715360),(1175,37783433323428041827393568),(1176,9445818464103182475345),(1177,1153061709319479477),(1178,9445881522748330311837),(1179,1720444884832100414),(1180,9445881522748330311893),(1181,12544348967910376710169),(1182,3383679),(1183,3137917),(1184,14020088513048594579485),(1185,3121521),(1187,134702322122872),(1188,1612349146718314566),(1189,25703686248),(1190,187472571678742),(1191,500916249433740747871160036878566971506754),(1192,12950091770787864870978),(1193,12101532542245754421256),(1194,9408979022454189686972),(1195,29319919505397767626555414),(1196,3137889),(1197,38387453493361538668937248),(1198,1544781406935744532),(1199,1013398437113036830),(1200,139646433435701),(1201,240188780329896536974230421536),(1202,1540285504695230534),(1203,4685981949314579349526),(1204,17114120351),(1205,13134550210373489418276),(1206,17114218655),(1207,3416405),(1208,1589821251701587988),(1209,15053034108739421585474),(1210,29319845709414273399390228),(1211,29319919527919614859722784),(1212,1589840494832894014),(1213,14130642861308592652320),(1214,1720444885033402462),(1215,1927609368179343420),(1216,3449173),(1217,2793757),(1218,1866192158128120523177374324523020),(1219,9408699764637844086932),(1220,6567833611745679736967),(1221,1720444885033402430),(1222,9445881522748867313852),(1224,1720444885033427006),(1225,9408979022453115945148),(1226,1026943868463816800),(1227,1711436584052219964),(1228,689132662241525788),(1229,8191070527389791625358),(1231,12986944727088862855199),(1232,12544240884268098887705),(1233,4686036006804832895024),(1234,9445872508951536042172),(1235,139104663568468),(1236,8855126288044705611828),(1237,262470492037476332793191841836),(1238,11946762375),(1239,1098995419684708499),(1240,1458239),(1241,115465033918152339079348286),(1242,12752068743),(1243,1556627),(1244,891805644482478215),(1245,9445872513898734067869),(1246,1720444884227964990),(1247,725165861938069534),(1248,134153036538004),(1249,9445872508949925167261),(1250,2793781),(1251,2924885),(1252,257522057164249056065618214932),(1253,8855464059666629992472),(1254,139100368904340),(1255,12752117929),(1256,119688268305299409180672066),(1257,3514709),(1258,1148517422124474516),(1259,725163659088871452),(1260,3449209),(1261,4464580494630958309396),(1262,3383655),(1263,1720444883154198590),(1264,1728678),(1265,9335052421375286984858),(1266,9335097462319832473764),(1267,20771479616327491572077834781940203566),(1268,22885113960),(1269,8892375573760652378248),(1270,77380587593332631719485609),(1271,4612231011163079073852),(1272,14020097521897922011165),(1273,76171329507116654844412052),(1274,711652310518341665),(1275,3449175),(1276,3137879),(1277,6678284371163511267413),(1278,3449161),(1279,31435650401713008196976648),(1280,31435650401713008331194376),(1281,1153061709319880926),(1282,1896072623096905736),(1284,1148548761762906291),(1285,37783433305411993916112928),(1286,37783433305410893599178784),(1287,7708197100478707265419444872511524),(1288,12618144956902162448454),(1289,2793801),(1290,1139531116677685405),(1291,11806767423241975103520),(1292,572025880273756247),(1293,38387896215219308503482400),(1294,134152566595732),(1295,139100368904339),(1296,1477237858221293636),(1297,139100368904325),(1298,12544222866021097578525),(1299,1711437685778513980),(1300,125350030385216),(1301,1585329197751697440),(1302,38386973855493775927328800),(1303,1531279404817883218),(1304,4868370107317572902643869789921426),(1305,3121493),(1306,114860497212360430753120276),(1307,810727104274112564),(1308,31435650392705808942235656),(1310,37783433282889047305846804),(1311,13134635782615975370820),(1312,103915996954781),(1313,851279847052804124),(1314,279807093712985204192258031633),(1315,31435650392705809076748320),(1316,12101573074642400837702),(1317,29319587432472643843104788),(1318,1098981675319574661),(1319,1098977826827509908),(1320,8560081976655388778629),(1321,6641530481409864146996),(1322,196819360079910),(1323,85768416796697),(1324,8302030215556687446044),(1325,227806659927586938473215590408),(1326,12544222866021097775172),(1328,1153061709319880894),(1329,1148555359906676895),(1330,62870636653085369849487502),(1331,1126034062429560979),(1332,945843343459516563),(1333,4868332964280174423327107244474504),(1334,1612355193830301703),(1335,628937015609960920239196766355),(1336,72845455238512379174199438),(1338,14020088513050473963612),(1339,14020088513050473570349),(1340,14130777965448451899423),(1341,96718234826099057001496593),(1342,702630265642000437),(1343,4686036011203080978492),(1344,37782916814591228576940092),(1345,9224471039423098011795),(1346,549711874266461908909560070291),(1347,14093884496542821785631),(1348,4612235505416387600413),(1349,1540300897387798553),(1350,62870636662092569238446216),(1351,1720444884832100446),(1352,12544348966810663755796),(1353,2150128559605231334346751075393563),(1354,3137895),(1355,139650795937950),(1356,3121509),(1357,107606942200102011332231188),(1358,3468402264857574031380),(1359,1153061709118447775),(1362,12544812837572283203604),(1363,37783433251362199170162708),(1364,38388006850642804537008153),(1365,6678284371163511226453),(1366,2941269),(1367,13356122247),(1368,38387490355314592152240172),(1369,1860043827017605158),(1370,1612380483202383970),(1371,1612420065218052134),(1372,945894393560868001294305509438),(1373,188022797295638),(1374,12581165904211053658180),(1375,703177750965524787600768081940),(1377,14020088513050473963580),(1378,1458215),(1379,124807187701924),(1380,262468981064678267941168398340),(1382,1612358493171130438),(1383,4686036011203080994878),(1384,59155595265130047685563758155202838564),(1385,9445872513900143747260),(1386,1080980467325198420),(1387,38388007003775639040278559),(1388,73752924623199418436657316),(1389,62870636594538024132477063),(1390,139650661785758),(1391,1612349146718314534),(1392,37783396443444095414935572),(1394,27918278760),(1395,1359935),(1396,14020088496555383365692),(1397,13577375657532561621040),(1398,15975173135897138167840),(1399,307042983687519092713074475045),(1400,9408979014206442307691),(1401,959366238379032733),(1402,11946500231),(1403,9335151509363249086587),(1404,38388006850641155605127190),(1405,139654352773268),(1406,1477237858221195272),(1407,12101573076292473487368),(1408,1032498818955718821412696924228),(1409,14093884498192089227295),(1410,1153061708514443436),(1411,17114243231),(1412,1135032458745126981),(1413,66498779337639292866560134),(1414,1153061709319749822),(1415,6678405983748827086872),(1416,12148088967),(1417,968371786755506323),(1418,968373436022988947),(1419,968373436358566035),(1420,563016481458921557),(1421,38388006895683750760792096),(1422,4685909893919564873760),(1423,1531277205727518788),(1424,12987079838376621940768),(1425,1080994217999442092),(1426,314466089898014508338383159316),(1427,9408843898520101027960),(1428,9445872510600199241915),(1429,1004420928095117432),(1430,515036254945552998896938057792),(1431,119860593524800),(1432,62870636594536924620849285),(1433,66497561474192870334038068),(1434,435807185773826451725500874887),(1435,1135032458544029763),(1436,14020097521898996146236),(1437,1711436584052072507),(1438,1711436584052023325),(1439,11745411231),(1440,307042983687519092713074475052),(1442,479138177930515798609932275562850868928544),(1443,1148557009375576286),(1444,1153061709319749791),(1445,1603340298196131876),(1446,1148557009375445182),(1447,15385052987366054699085),(1448,1004420922859847710),(1449,720662262310830213),(1450,38386973864499874327928857),(1451,725163654659670032),(1452,108211847831765446487040032),(1453,1153061709319692447),(1454,1603340847951945796),(1455,210015244607582),(1456,1157565308946219072),(1457,123314344747336099095494722),(1459,134702322122836),(1460,1612345847981465607),(1461,9445872513900345000045),(1462,940942028867007175288410374204),(1463,8458606640825314068308624958464037),(1464,1026940575633997924),(1465,881501563393400308432514744324),(1466,1157564208629153856),(1467,544992735825420373),(1468,1603340298196131908),(1469,1720444884026376251),(1470,1148557009375445173),(1471,1697923586750726182),(1472,77380661434358721370620077),(1473,1153061707239014572),(1474,6567802082150308675608),(1475,2271899778577775274351287710793772),(1476,1157564200911634496),(1477,1148557009375109293),(1478,981902380337037398),(1479,1531274456948449348),(1480,29319919527919614859411478),(1481,1139532215585316984),(1482,76473561164703735578198173),(1483,12101532542244747280389),(1484,1139548708260118648),(1485,122060220711059),(1486,38388006895682649101434911),(1487,122408425186410819356295234),(1488,119688342092277903713206338),(1489,1126034062563754162),(1490,1585388571379613728),(1491,12987070831177568526368),(1492,122060220809287),(1493,1143997876692525121),(1494,959366236432547868),(1495,959376134184804486),(1496,29319919527918515347783700),(1497,9445881521099331322062),(1498,9445881522748598763726),(1499,38388006954232195318456352),(1500,196820165476431),(1501,9445881522748665798861),(1502,1148557009375060127),(1503,188022327025683),(1504,1612349146718290007),(1505,53198639737299335484866695),(1506,106397573658627413702639648),(1507,12544348966810663755801),(1508,13134644787616005505101),(1509,711647912471830561),(1510,1612345847780614223),(1511,1612349146718314583),(1512,1098977826827304997),(1513,117106042126360),(1514,12986944721041146249247),(1515,761196308224704645),(1518,14020088505352482988085),(1519,23690420328),(1520,4464580493531580956704),(1521,14020088513050138124341),(1522,14757530380152145592326),(1523,1585320401456857105),(1524,12986944728738130567197),(1525,188024743510103),(1526,1720444884831969359),(1527,4464580490782332067860),(1528,76473782561672966145056988),(1529,3579091739247999860768),(1530,544997683829129248),(1531,3080313),(1532,1728702),(1533,37782510954692559136620573),(1534,25233924209),(1535,15385147560759206117436),(1536,14093884491595690549279),(1537,36573843403010710727557149),(1538,125355600846953),(1539,4464580493531446640672),(1541,76473782561666368001245357),(1542,1556667),(1543,959370086871089300),(1544,9445881522747389509662),(1545,210562785665106),(1546,12986944724889504325663),(1547,16040575151),(1548,15033098325),(1549,27649843304),(1550,77380587633871626241040558),(1551,761196308493181061),(1552,454910297111822356),(1553,267426484283635822124312592404),(1554,1031423832416821381),(1555,1531279404817883156),(1556,1603343596999450660),(1557,12986944727638283100185),(1558,981897982155882520),(1559,117110136324243),(1560,106390158035979087915786269),(1562,1585320401456848913),(1563,14315015698960621871108),(1566,761196308224704657),(1567,761195758468890769),(1568,12986944728738600329247),(1569,1612420065218281542),(1573,25233924197),(1574,77380144857966262831538351),(1575,13577312605488242237457),(1576,72845344589573134576918664),(1577,12986944727638752878621),(1579,13209192872247667769367),(1580,27918278757),(1581,1360019),(1582,12617982821817683009561),(1584,37783433305411992103944221),(1585,1031423832416788613),(1586,9408979022453182972082),(1587,9445872508950931742893),(1588,161631296610313),(1590,1134976383651840030),(1591,1044928033289609351),(1592,954862087519248519),(1595,188022327492630),(1596,122060489285830),(1597,12986944723789992796192),(1598,4612231011163414175761),(1599,1144031963700273247),(1600,4464621025927757037599),(1601,711654512695975969),(1603,981897982155816976),(1604,1148541614467727558),(1605,77380144799411770892746909),(1608,981897982156111924),(1609,1585320401457225760),(1610,815237302916988956),(1611,117110136406169),(1612,188025011920983),(1613,1612356293946572838),(1614,1643872141999194156),(1615,15089914069593136472110),(1616,17614238568164229386743457245607403566),(1617,1860056471401324606),(1618,1711436585126027349),(1619,1720466325644230739),(1620,122060220711078),(1621,14647106653327127003140),(1622,1720444885033427038),(1623,18777495598732707710884520403124232236),(1625,1612393127586103366),(1626,13208724510531811868742),(1628,1612345847780466735),(1634,83571004407861),(1635,6510272597),(1637,98966248038465),(1638,2535605765745018684318307206922268),(1639,9003096601389706879145),(1640,8892375604548789969060),(1641,1085493417432424617),(1642,574468258824014910867908100249),(1643,140754602934431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720569,get4 s2720569 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720569 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c00082b71041 0x782021c0430052 0x1e443c7817b13ba 0x18545f782e705b2) (w 0x4014861914fe 0x19b43a140938666 0x2ae0d48a850a3a 0x334c09985a102ed)) (q (w 0x2ac2508b090e86 0x2ae0d488430686 0x2ac48784530ee1 0x1a9a055c1a91086) (w 0x205466988af03e2 0xd0c0558819101e 0xe0c1f4811b00ee 0x1c4441e80610882))) (q (q (w 0xdc0db864913ba 0x1e6406580d301be 0x103c30a8bef0f1e 0xd2c19980010052) (w 0xd141c58349068a 0xccc26784bb0962 0x132c00680430126 0x2082049c029098a)) (q (w 0x40148a7f05c2 0x147433688308157 0xe0c3e083e907f2 0x20f452c806100f2) (w 0x34c06f80370e22 0x430a8bef0f32 0x37c4eb88350666 0x10c04980ab17de)))) (q (q (q (w 0x133c25d84b10002 0x360068029098a 0x12ec00681750001 0x16bc2e6400d8052) (w 0x400684d28053 0x19f44e840018e3e 0x10bc21580d301c2 0x10e6068212801b)) (q (w 0x24e1b389270879 0x2182000c00116ed 0x47c2b285910c12 0x2fe1d1837c8157) (w 0x2ad2066c2bb111d 0x2774157856f0ada 0x38e00086150f1e 0x6fc0e88b4b11e1))) (q (q (w 0x46e0118398822f 0x1e442f8827901c5 0x15bc20785710c2a 0x6bc0b440018002) (w 0x17dc34340e38942 0x22dc52081331382 0x94c092807710fa 0x56641981af1086)) (q (w 0x1a7451386e111ed 0x205c43e848b05ca 0x566475815902f7 0xa7c0e485a10551) (w 0x21f20f0c2531482 0x6940f081e38002 0x1fda106c0cb0962 0x834122c81701aa))))) (q (q (q (q (w 0x12ec26781591066 0x103c00080cb0962 0x56625d800111d6 0x20cc06589471439) (w 0x4267815910fa 0x8364ea891482b3 0x443e82798002 0x7ec114872884ff)) (q (w 0x1a243b342d98556 0xabc0ef8a550692 0x174c489848b05ca 0x448a881711ee) (w 0xb9e065869d0502 0x56413f887d0962 0x7820acc0010196 0x249445c41e1834a))) (q (q (w 0x150c3d98351004e 0x103c57c8a87021e 0x18640a4869d11ee 0x406589cd1226) (w 0xaa4520817084ff 0x13643d8849f04a2 0x20cc0d281e109c2 0x109c13f844f02e3)) (q (w 0x78600080cb0872 0x23244a38b6b1225 0x5ec28d85170a5a 0x1ce409289250f72) (w 0x24c21e80610e66 0x148414083670692 0x1a7400088f7081e 0x109c0f08245089e)))) (q (q (q (w 0x32c0ac80010872 0x28ba0acc00110fa 0x293c32c8521029a 0x205c24586af055a) (w 0x4207891511ee 0x536065869d0502 0x251c527882f1229 0x32c00082e7029a)) (q (w 0x53606582790502 0x78a0f0cab30e99 0xbb20a6c159029a 0x53444a41598446) (w 0xd24049414d8002 0x5c409284cf00c2 0x1a7447b840f035e 0x10e4213844f0002))) (q (q (w 0x88e0878af883c7 0x24bc184830705c5 0xdb40e981c71416 0x12ec192819d08fa) (w 0x1fdc111817111d6 0x23dc489861903c6 0x534207869d139a 0x22da0b8c001116a)) (q (w 0x3b407f81c7935a 0x4140817103a7 0x86c4a38bd082e3 0x1a7447b828102f6) (w 0x25c20bdc001081e 0x78e2078c3108fe 0x71e07c80e9038d 0x2a9a13cc0010502)))))) (q (q (q (q (q (w 0x261213fc61905ca 0x1f6244834f00fa 0x168445589cf0581 0x1cb408281c9018e) (w 0xa042138527149a 0x9fc489894704f2 0x416000840f102e 0x49c1e98041051d)) (q (w 0x5bc21786550046 0x25bc3dc811d02d6 0x1ccc39c86ad0d76 0x247c24484770e76) (w 0x133c185810f153a 0x1fdc0c881051066 0x5c440b817b04f2 0x445a814d081e))) (q (q (w 0xa040e9820c8083 0x2a4a082c0010082 0x18ec12183af06da 0x53c0aa8adf0a96) (w 0x1ad44ee87ab065e 0x1cbc39289d30e02 0x251c290848b1522 0x85452781df060a)) (q (w 0xb4c35782af055a 0x60c45a8281081e 0x1a7447b8b071066 0x1e9440b829f0002) (w 0xa0400081c70002 0x741b7820482e3 0x110431d8127075e 0x19243d5814f02aa)))) (q (q (q (w 0x1c944e984c70d6a 0x2a4452d8a9d0e5e 0x25fa00ec40f0916 0x2a4400e89d30bca) (w 0xb4c17889130916 0x43c00088b5081e 0x1484172801c82f7 0xff415088f7128e)) (q (w 0x724419810f02f6 0x644357896d04a2 0x41440b81710fee 0x445a8041122a) (w 0x27ca00ec281029a 0x2252020c2a305e2 0x7600e81058002 0x304a0a6c1a11085))) (q (q (w 0x2c0a0b8cb03099e 0x7443e417b94f2 0x7344f2401d8002 0x74e4a18ac2838f) (w 0x1f4a102c4950f61 0x226a106c55f00f2 0x210213cc2130bc2 0xce4151428f833e)) (q (w 0xb0614280ed0266 0x18a171c4e10f61 0x16f42ef42e789c2 0xbb6178863d04da) (w 0x28ba183c4e90f61 0x22da19cc40f129a 0xdbe421812500ee 0x47a1ccc06f1669))))) (q (q (q (q (w 0x159429c43a38cda 0x167410943d38b22 0x2b1c4f2821288a7 0x80c12682f11162) (w 0x1b8431b424d83fe 0x123e51f8a7488ab 0x125603b80710e85 0x145e3d0893d1321)) (q (w 0x149e07a8a41053d 0x93229bc77f189d 0x904014424d83a2 0x31dc4fc89368053) (w 0x14e401c84248a87 0x72410940398a7a 0x1096151829f0506 0x279a1ccc2710731))) (q (q (w 0x2af421545d38b06 0xbb61ff82ec8bc3 0xf4c03b80710681 0x7443158565049a) (w 0x81624f8204849b 0x1782183c4f1060d 0x25bc5b745e18692 0x103c63b87310e66)) (q (w 0x14c231ec5210692 0x24942f8842f0522 0x6dc10d429192de 0x7ec34fc38b037e) (w 0x13c0308bcd03be 0x1d9c1c0837d14aa 0x11d431e82910e16 0xd9c22a8521090e)))) (q (q (q (w 0x7420785d70692 0x7fa2ebc001116a 0x1845e681df0d3e 0xe041be8a55009e) (w 0xd9c148870b0ece 0x7420785210c7a 0xad43fb404f8692 0x121c23a804e8523)) (q (w 0x175c45a840f08aa 0x19ac00089150c32 0x447b801d05c2 0x23cc1b486f6809f) (w 0x19244e987810882 0x3843ad8763124a 0x1794611852d01a6 0xd2454084870c7a))) (q (q (w 0x2f72070c57d081e 0x1e5424589d30f56 0xb8445a80e08883 0x30f2070c001003a) (w 0x157c21787d30196 0x260420781af0692 0x157e3d487850f4e 0x83409245d78522)) (q (w 0x308c49280cb0f02 0x103c0d783490a5a 0x2142106c57d0002 0x20cc18e84e3034a) (w 0x179410687f7021e 0x3842eb8be30c2e 0x742078441102e 0x386000890d0afa))))))) (q (q (q (q (q (q (w 0x244c47b804f0cde 0xd9c566404f8002 0x1106542836e841b 0x26d463781cd0b41) (w 0x110407380f3116e 0x20cc0d785150a22 0x103c544881702e2 0x19bc14885650c32)) (q (w 0x244c027801d0c96 0x96c50441718002 0x138c0d48179055a 0x316c45b425b863a) (w 0x494421807703f2 0x51c1c8835a8baf 0x17e4301815d0a7e 0xabc11682290456))) (q (q (w 0x39c45b81e903f6 0x1aca115c1cd0416 0x3cc115463d8306 0x14542eb81210457) (w 0x1abc31e88170a36 0x96c419801d084e 0x49228dc0010cd6 0x2bb4389422b8456)) (q (w 0xfe41568383060a 0x1f4c144818b04ce 0x18403b8079116e 0x19bc28a822a8cdf) (w 0xd9c31e8817035e 0x441982e1084e 0x146c35781cd18de 0x19ac12d890d003a)))) (q (q (q (w 0x5c448a82910002 0x740008913009e 0x14542888a84809f 0x1fdc0b8c1a506de) (w 0x1ada06cc0cb01b2 0x17942a141a58b42 0x1dac1588bc1060a 0x31dc4b3873703be)) (q (w 0x1b621b7c5a7081e 0x1f7c4b48833097a 0xd245ff874f0ece 0x244c170867111ee) (w 0x402788eb003a 0x1843858afc8a37 0x7341a1820317fe 0x1594357827319a6))) (q (q (w 0x23ac33882e10a36 0x7400089130cea 0x12f4620404f809e 0x150e0cf8a448a37) (w 0x246234fcaaf0679 0x1ab6207834912ba 0x307a2a5c0450a95 0x18404946b78342)) (q (w 0x12f40f08c148127 0x13e027810483c3 0x41624384751355 0x2242243cc9d0b15) (w 0x1cdc39c876b0f72 0x6fc10d88f68da7 0x80410dc1fb0aca 0x26d40f483130726))))) (q (q (q (q (w 0x49401b80e7116e 0x20cc47581af183e 0x76c66985a28db3 0x2a144cd835b0a26) (w 0x4cc07381af1916 0x143c1bd85e283b7 0x7d42d081db0a1a 0x3244f082ad0bae)) (q (w 0x22dc14480e70266 0x109c36c807100f2 0x20cc47581af183e 0xb842af8ac283b7) (w 0x7d630c8a89102e 0x1edc3e98785189d 0x7ec2d3893704e2 0x7a418285a1039a))) (q (q (w 0x49407388b7136a 0x1c321bdc90d183e 0x1e4286c7d304ce 0x7d447b837b00c2) (w 0x6bc41981db121a 0x23ac2078a89102e 0x76e00089130c32 0x10f41b1883d0019)) (q (w 0x1ed423a896f13ee 0x1c9c08981150f66 0x76c57c8b03099e 0xb8445a804f081e) (w 0x36000801d1226 0x17120edc4e319ad 0x39c45b81e90436 0x6bc60f81250196)))) (q (q (q (w 0x9cc207863d102e 0x1f7a0fac0010d5e 0xd6a10dc3490eca 0x165466985e30806) (w 0x7e41b3821b11ee 0x1c445b8289055e 0x9cc0fa806100ee 0x76c41986af084e)) (q (w 0x180c56c41f58002 0x7a415781fb0bf2 0x39c24f88b706b6 0x6bc60f81250456) (w 0x20cc213863d102e 0xd9c337421b839a 0x38447b821b00e2 0x20cc357801d05c2))) (q (q (w 0x740fa8001121a 0x3448a81db1226 0x13c00088eb112a 0x19fa006c0010fee) (w 0x331c006404f862e 0x38618c82b2801b 0x444a82b50019 0x2164392400d803a)) (q (w 0x86e2d38bce83eb 0x315c115c6c70d41 0x37c06c8816893f 0x1c944ee821a81b3) (w 0xd2420780d9085e 0x143e000890d122a 0xc2c10d8a951379 0x24342878833099e)))))) (q (q (q (q (q (w 0x19a43368915112a 0x4006801d11d6 0x185c1bd421b998e 0xbcc2ce81210c8e) (w 0x19b4304808d02e2 0x145444a8669122a 0x5c60d4851104a6 0x17940ef8ae7126d)) (q (w 0x277449e8bc10a9a 0x7ea1bdc5a706ce 0x1e435381cd04e2 0x167411a8af68a1f) (w 0x5dc18285a10ca2 0x18240188107018e 0x97c3d7820e818f 0x1dac3db80c7017a))) (q (q (w 0x30fc28781df0a9a 0x313c1a187d300f2 0xdec392877f085e 0x14441b385a702e2) (w 0x103c21385190a2a 0x243444a8669122a 0x3640d480010cda 0x10f2063c001051a)) (q (w 0x245406cc3670da6 0x20cc2678171921a 0x19a43368915018e 0x1d02063c001081e) (w 0x11b423d87b91562 0xd9c48c89770e72 0xb7416a8b1d0b22 0x124185867305a6)))) (q (q (q (w 0x192c30488b5031e 0x83e475840f0976 0x10e421380c7089d 0xe02063c0010fee) (w 0x31c47b40218042 0x4006801d0436 0x277449e8890818f 0x8d615a88948437)) (q (w 0x31e00e80c70002 0x20ca288c2970e61 0x5a448a84cf0882 0x11060d784a10962) (w 0x10ba288c5110039 0x103c1a48513929a 0x27242f6829a8a2b 0x144628885148a33))) (q (q (w 0x1456249849d0f61 0x32c06f8441102d 0x1a9a2afc0010883 0x65441987d304e2) (w 0x7ec12f832f02c6 0x205c16f8519037e 0x184182851d0942 0xdf41c082b107d2)) (q (w 0x1a3c4ee870f0fbe 0x1cbc392872b0e02 0x42078349085e 0x58e2af843b0962) (w 0x70c21789c50a31 0x44c1c5868506a2 0x1f426384cd022a 0x205c3e9883305be))))) (q (q (q (q (w 0x5f40d781b10352 0x1f600088b5081e 0x1fdc47581631129 0x14442af807d0002) (w 0x3400e88eb112a 0x1f600087f7018e 0x3425d8b491229 0x12c406384bd1066)) (q (w 0x49203ec07d0002 0x32c03e840f0126 0xd2406f8817035e 0x400e87f711d6) (w 0x24c03e86ac8127 0x135c2cf87b080fb 0x6bc0b4893509be 0x3072049c6af0942))) (q (q (w 0x331c03e41638bf2 0x34220801c80fb 0x5a600088eb0fee 0x11b4055836f1219) (w 0x25bc217842d0686 0x103c48a8c770e66 0x11b434941b18002 0x1abc5868209183a)) (q (w 0x12c430481b10c46 0x403e88f7018e 0x2e620b4c169001a 0x6c617383a30806) (w 0x1dfc1be8345129d 0x24341bd85a70e12 0x18b428e83e90362 0x448a88f7116a)))) (q (q (q (w 0x16841f281788363 0x16441ff89ed0bb2 0xdec48642e78aca 0x10b43d8872505ce) (w 0x6c42368493093a 0x132c26784c51066 0x12c447b840f122a 0x260c21641b18002)) (q (w 0x60c0b2846d029e 0x205c4198c1d05be 0x38c0ed8b0d0412 0x38e25886230d5e) (w 0x24540d884cf12bd 0x1824207844101c6 0x5a421d800111ee 0x1f43fb80c7003a))) (q (q (w 0x38e00088eb001a 0x18241d185fb07a5 0x6c618589bc82d3 0x2fc40b481cd0075) (w 0x5c21a8c6090b22 0x7d421641718c96 0x128440b80df03eb 0x103c0b8835108da)) (q (w 0x11b40fa41718002 0x205c31f80df03eb 0x188c35780930b3a 0x1fdc2078171122a) (w 0x38c00088eb0c12 0x1f447b80c7003a 0x444a8001001a 0xfbc11e86d4801b)))))))) (q (q (q (q (q (q (q (w 0x24342ce839d0426 0x269432286170c4e 0x1f630488b50c86 0x7415a8cc70019) (w 0x24e0008895001b 0x20da063c2f30c85 0x274c51240e3894e 0x197c1f18b0c82e3)) (q (w 0xccc2b4436f8c46 0xdee2ff88c88667 0x1ec2052c0a50425 0x11fc40b439d88ce) (w 0xf8e2d789aa87a7 0x23da1f7c53b11ed 0x155c43d443b8c12 0x119e2ab88f48883))) (q (q (w 0x2432263c55511ed 0x155c44944cd8ab2 0x17ec0e3803a8a23 0x14660e689ea8077) (w 0x228ec5531119 0x15a644a855f8ab6 0x2a322d1c5990425 0x4f4235426f84de)) (q (w 0x84a09ec5f70be6 0x16ec48545af9092 0x19822e2c2f305f6 0x242c39485b9073a) (w 0x263432185990b2e 0x14521cec6670c46 0xc7a2ebc8390d2a 0x8e40ab4317862e)))) (q (q (q (w 0x17662df8a60863f 0x16ba229c62708a5 0x16be323859d0b42 0xbcc32184530c89) (w 0xdbe1b785d888a7 0x19122ecc2c505f9 0x17b617982130b3e 0x10a2f9c1ad0249)) (q (w 0x16a410840438b42 0x18f618e88508423 0x31e2337c0f7114d 0xa04631467f89ca) (w 0xcde19b8ac88d2b 0x2baa369c41518b9 0x290413c46d98aae 0x171633385c484f3))) (q (q (w 0x29a229c60908a5 0x82434040a78026 0x174e2b585d28d03 0x8422bfc56b0afd) (w 0x156437342118ada 0x3662ac80d88dc3 0x241a176c66d05d9 0x18242d74335866a)) (q (w 0x3c1dc835c8b5f 0x181421b85351616 0x129415185ff0c8e 0xbe4080829f0c1a) (w 0x1b9e2aa8bce8a6b 0x9321ccc1a30731 0xe5c053424d8c12 0x1bd60738a84814f))))) (q (q (q (q (w 0x16ba19acb5f0669 0x11fc28545af85e6 0x2de05b81c48def 0x190c32286270b45) (w 0xad42b4470985e6 0x1c4e1ad853a8e1b 0xaca391c4cf0361 0x136417142b38bfe)) (q (w 0x21f438687f685c7 0xb8c17387b08e1b 0xe8c3368493093a 0x23dc01d8559121a) (w 0x1c3460c81a90aaa 0x15a438f800d0a9e 0x133c356403b9202 0xb8e01d8833122a))) (q (q (w 0xb74236820f00f9 0x2c7459282d305aa 0x2404475818f0092 0xb8c47b830b099e) (w 0x15a401d8833122a 0xd0c055407d90fa 0x25bc216842f08da 0x103c33689190e66)) (q (w 0xb8c47b871f099e 0x1f401d8833122a 0x1f406c890c80fb 0x20cc2078915099e) (w 0x1554006407d8076 0x1c7c107c9010ad2 0x103c0fa816685c7 0x12f417188f700fa)))) (q (q (q (w 0x133401d883311d6 0x24042b4871f001a 0x19a42eb84c68077 0x3403e803b099a) (w 0xee2b489010e3e 0xec25781e3102d 0x28b203ec569122a 0xff41b382f907a6)) (q (w 0x12ec20786ad11ee 0x1f43fb819d122a 0x23ac431803b0ad2 0x5a4176851480fb) (w 0x23dc43181d107fa 0x1f603e803b05c6 0x240443185590019 0x1f603e890d0ad2))) (q (q (w 0x18341ce86f11215 0xf6a0b4cb8b0cce 0xef44c641e389c6 0x15640b4890c83eb) (w 0xec03e8863001a 0x5da006c9010ad2 0x98436a403b826e 0xbc4212407d84ca)) (q (w 0x15541a888f6826f 0x205c48080930942 0x3438f8c1901be 0x1c7c4808093099a) (w 0x32c4e6416990fa 0x23da171c169001a 0x91438f824d041e 0x13340b4800d05c6)))))) (q (q (q (q (q (w 0x36480871f0126 0x23ea049c6030559 0x146435741698aa6 0x362af800c841f) (w 0x1fba09bc60d026d 0x2ca410942e38aa6 0x119a173c60d05e2 0x1f1c49c42ed8aa6)) (q (w 0x1ec217cc60b0c46 0x84a1a8c4970946 0xadc443424f849e 0xef615c8868873b) (w 0x31a02fc06f00bd 0xcea063c60b094a 0xd641aa8015002e 0x8d615c823486ab))) (q (q (w 0x270a1accccb10f9 0x1a6c07243d38b8a 0x26aa072c0050cee 0x3ec3c543db8906) (w 0x26c05a442581d6 0x7b60f682b088cf 0x2b42249c2f90d5d 0x27224ec40d0bd6)) (q (w 0xb1c303409d80ae 0x59c17c852305fa 0x182c27984970836 0x8a42ef42c78c46) (w 0x31c16342fd8b32 0x298424b85bb0c86 0x31e311860b09e6 0xd52163c3d905f9)))) (q (q (q (w 0x2ae08f80ab0c4a 0x31a08fcc670b41 0xb1c50140c78e52 0x2952163c5b91216) (w 0x21ca1ecc9dd158a 0x23bc42f888b056e 0xe4c2ed82128943 0x16442fd8627038e)) (q (w 0x135c58644a38aca 0x2eec17c8729185a 0x131e226849b0ff6 0x1dea26bc2b90b9d) (w 0x113466244e38576 0x18435444f390d2 0x10dc065829d03f6 0x5fc44e81e506ba))) (q (q (w 0x26d439f417f821e 0x22741aec5a1053b 0x208426c846b0282 0x189420d864302fe) (w 0x1e0c402860b0722 0x126c63382e704da 0xb2c42e85de8283 0x50459785970806)) (q (w 0xb9c136844d0fc6 0x50624d84f318ce 0x135c3fd82c71325 0x5fe24d860b089a) (w 0x2761f3809d06ed 0x198c03181b304ae 0xe5c1c684df03c6 0x319c17385bd07fe))))) (q (q (q (q (w 0x18c5d5889880c7 0x319c21c82e704da 0x126c0bf8783089a 0xe34051809c80c7) (w 0x128c055409d872e 0x2ae24d84928147 0x3620bfcc6705cd 0x10da06cc6e10bce)) (q (w 0x169437341b381fa 0xb2e036812483c7 0x21ea173cb5f1211 0x315c221437790f2) (w 0xf9e48c83670bd6 0x1242187c30f0ca9 0xf9c20a86c50e06 0xffe4ee86491232))) (q (q (w 0x2acc48c81df194d 0x1c6220dc93d0c92 0x179c20a86c717da 0x2774324891907ce) (w 0x31a235c93d16be 0x31e440866705f2 0x4da248c0f7187d 0x1cfa249c87b1352)) (q (w 0x3dc0a68c1f01de 0x1ff20a6c821100a 0x1502251c7bf187e 0x1e453888450142) (w 0x201a26cc5dd034e 0x129426fc5c30836 0x7a400c4515900a 0x128c28780fb01d6)))) (q (q (q (w 0xffa287c7fd0f7e 0x18543c7800d0c5a 0xe2c36583e687ff 0xffc239888f07cf) (w 0x14242828c9307d6 0x1e6432489dd0eaa 0x46400286150f1e 0x10e423580c68a33)) (q (w 0x45c1f340c789f2 0x2c31c8119000a 0x19244ee80c70502 0xadc08c80050e3e) (w 0x14241f58c930a32 0x306c0b0850508da 0x31c23983fe818f 0x802063c5050a12))) (q (q (w 0x1e413581e50ace 0x1c7c00687d10926 0x1443b83e6822f 0x9ae4ee86490232) (w 0x794353882d07cd 0x9ac07e81370412 0x27743248119000a 0x9ac20a891884d7)) (q (w 0x45c0638c1b0c92 0x324c1fa83eb07ee 0x146415b871f0a12 0x3dc61e40c797be) (w 0x6140c688050f8a 0x45e38f80c702fa 0xc141b089b31131 0x7a44da805f12d2))))))) (q (q (q (q (q (q (w 0x30fc07d80eb0e7e 0x17e0cb88210f8a 0x1e3c49e8649018e 0x53408b871f0c2a) (w 0x31c0be871f022e 0x207c61f87c2822f 0x266425181978a6a 0x63c0cc819f056e)) (q (w 0x1c7c00680c7022e 0x45e5fa8892818f 0x1e3c5f0846d09bd 0x1494006862d0c2a) (w 0x306a135c117018e 0x11b4599830b1946 0x18b42e1824d17c2 0x1a721f3c2b70a4a))) (q (q (w 0xffe5fa887b1352 0x3413582b707ce 0x13621f3c0c70e3e 0xfdc3e1847384ea) (w 0x106c3a6850907d2 0x2f8423681671666 0x15942c8824d103e 0xadc292862d0b86)) (q (w 0xf9c13582b707fe 0x936063871f001a 0x614292862d0a29 0x9340c786150f1e) (w 0x224a135c00d018e 0x9ae135824d031e 0x129407b8367117d 0x185413583f5100a)))) (q (q (q (w 0x934305818f030a 0x5f402f814c84d7 0x18543c7893d0c92 0x17e135824d0e3e) (w 0xadc4cc81970a1d 0x9ac02f8199033e 0x1c7c00680c7049a 0x31e2b686e680bf)) (q (w 0x5362b5856d0edd 0x65e40f80fd026d 0x295436782490eed 0xd4a126c0c70dce) (w 0x8e1c1837d0046 0x223441081e314c5 0x1e3c4ee88990c46 0x12f425d84b10c2a))) (q (q (w 0x8ac63441e380be 0x14842d58383068e 0xfd41b386e714aa 0x46400280c70457) (w 0x78e15b81e284d7 0x199c5a48b7d103d 0x65c140868087cf 0x1c441354197903e)) (q (w 0x1e3c3cc892513ba 0xddc43a86150f22 0x65c1f38b07097a 0x17c25884bd03c6) (w 0xd1a0f1cbdf0e3e 0x142e1824d0a42 0x8ac488426b8232 0x2774388875504d6))))) (q (q (q (q (w 0x1e443c78799124a 0x78c48488fb0c2a 0x12e425d8119000a 0x1a820f1c05f0966) (w 0xdf41d480230e0a 0x208415b81968457 0x17c25e84b10e3e 0xf9c15b8c10832f)) (q (w 0xa1c518426b8cce 0x24c15689cf14ce 0x65c135831d14c6 0x12c438f860b0c46) (w 0x301a0cbc05f097a 0x18543cc87110456 0xfdc23987d68457 0x16441b3822b07d2))) (q (q (w 0x464002800d0aca 0x31fc25d89090a4a 0xfd4488426b8872 0x14006826b0456) (w 0xd9c48485250232 0x1c7c0f181970976 0x65c44c41e380be 0x1f5a115c05f0976)) (q (w 0x6640cf881b0922 0x10e40cb8c7f0456 0x78c02f84bb0e3e 0x3c44da877a80bf) (w 0x78e02f87e2832f 0x22cc632422b856e 0x1c7c305852314ce 0x216c178426b8c46)))) (q (q (q (w 0x9aa1a3c28105ee 0x1c7c44e834707fa 0x120c5f0426b8502 0x3c43bd437788d6) (w 0xac44e781e9026e 0x141bb43e7913a 0x9ac3fd85350fb2 0x306c02f822b0fc2)) (q (w 0x86e10d8c1a8457 0x9ae02f8ccb03c5 0x9ac44e81970355 0x12f43fd87db063a) (w 0x1c7c316822b0976 0x14d4135419780be 0x78c0cb81990fb2 0x21a415c805f80be))) (q (q (w 0x31920cbc05f0576 0xff432184350a46 0x2d8414083470546 0x20820d5c6230c16) (w 0x17c3cf810f05a2 0x17c15d871f032e 0xc74078829c83c7 0x2264410889d0aea)) (q (w 0x78c25d84bd0576 0x17e02f871f032e 0x17a0cbc5570fe9 0x133c5f5405f8ab6) (w 0x78e49e8649150e 0x1f8a115c05f1115 0x1b9a135c22b089a 0xc6412e406b80d6)))))) (q (q (q (q (q (w 0x2a2c0a088210152 0x5fc13681ab1132 0x29542d281df09e6 0x2dd42e1871f0dce) (w 0x1924115849b00be 0x147430a878f13ba 0xef2054c88d04d6 0xd1c4344141851a)) (q (w 0x126c30589930282 0x22620a0c05f1116 0x27744498141041a 0xbb444686150f1e) (w 0x2a638f826b0152 0x295441481df0d4d 0x3f409b820903c6 0x1e3c4ee82b710e6))) (q (q (w 0x238c250805f0c2a 0x1c7c05487ed00be 0x131a0a0c05f132a 0x1dea031c66d00c6) (w 0x47c1f3417f8206 0x1e3c0f187db110a 0x1134336849b0c2a 0x504054871f00c6)) (q (w 0x47e226814080c7 0xbe448585a500d5 0x47c3f787fb0cd2 0x1aa08fc1410936) (w 0x11343f787f50b4e 0x156c0a08063023e 0x1ae0348b9680c7 0x47e1b38bbf0aed)))) (q (q (q (w 0x18e05482bb00c5 0x28e24d80a30745 0x2e2411580ab1131 0x9942e640a980be) (w 0x1c7c15b80a88157 0x6ae5ba80a28283 0x27741b38cb51125 0x18c0d586150f1e)) (q (w 0x504182805f0e3e 0x17945e0420d8456 0x24f444985a70ca2 0x6ac30a878f13ba) (w 0x83402f871f00c6 0x28a0a0c1410456 0xadc0a040a38cda 0x21cc07e88bc8283))) (q (q (w 0x156c0a085250fda 0x17e02f871f00c6 0x169c4ee893d0dad 0x836226805e8357) (w 0x36426781a50fb5 0xff417b83470ff6 0x28c10687f50fc2 0x1c7c2ad814100be)) (q (w 0xaec115405f80c6 0x2a6054871e8283 0x3c417b835d1041 0x1a7444e83fd099e) (w 0x28c449886901b2 0x17c05482b90282 0x17c15d871f00c6 0x19244ee811e80bf))))) (q (q (q (q (w 0x6640cf87be80c7 0x2a61ef85be8147 0x17f4159844504aa 0x12a208fc6610cc6) (w 0xfd40a6414188d2 0x40c0ec414d91fa 0x1fc40668900834b 0xabc18d8162819b)) (q (w 0x23c20b1c6230562 0x1524451855715e2 0x15bc2b6816303be 0x7660c7888e82c7) (w 0x58a106c2b710ed 0x1e644ee8755174a 0x12c44808bf70f1e 0x58e277882d03b2))) (q (q (w 0xac42ab81df0375 0x199c32c890111fa 0x58e2b7856d02c6 0x1e1447e85570299) (w 0x2df410641bb8f2e 0x1a9443b41bb8376 0x6ec30a82b70aae 0x2404484888f02c6)) (q (w 0x6ee22588e482c7 0x834447416382c6 0x18543c9804a83b3 0x231c480855b08fa) (w 0x241422588e50892 0x12e46b80cd02c6 0x1e9c0b1c9d917ed 0x11f422488c6841b)))) (q (q (q (w 0x6ec482820d1206 0xe5c1f081448377 0x2394261882d00ba 0xac425884450896) (w 0xab414382890c0a 0x228c0e388f080bb 0x1c7c2a789cf0426 0x1ed44ec87690c2a)) (q (w 0xa1c0ef805d05ce 0x15b415682b10126 0x152202ec1bb0c96 0x5162b7856d0ab6) (w 0x77c157828103b1 0x19443da8769028a 0x15b42b8805d060a 0x159438f405d9202))) (q (q (w 0x12c02e80cc828b 0xd245bc404b91ae 0x6ee2068444819b 0x71e24282e91415) (w 0x162a0ecc3af0101 0xf1c4b2420d8756 0x14cc638422b979a 0x17c444425583d2)) (q (w 0x4c058425d910e 0x21bc00688708027 0x17c006873c84d7 0xace1a48b5c853b) (w 0x214a168c3df0bbd 0x1c7a173cb8d001a 0x16b432a42ed83f6 0x15645104347897e))))))))) (q (q (q (q (q (q (q (q (w 0x45e08b888a86bb 0x191432386230ce5 0x18ec666863286ef 0xef600088888747) (w 0xb7c024425d84ba 0x187430d85d287cf 0xe341d8826287ff 0x21c402f826a84c7)) (q (w 0x2fe1d480be84d7 0x9321c6c95109a1 0xdf221ac6190c36 0x11ae5e6846986ca) (w 0x11ce311866715a5 0x1c6a1e5c3cb1355 0xf960bc83e107ca 0xdd213bc0d304ed))) (q (q (w 0x27bc216448387ae 0x124e4a5897c8923 0x169c30c81d30b99 0x22da0e9c57d0aa2) (w 0x27bc570449b8576 0x112c27144a18916 0xadc3c644a9916e 0x140c30b846d1376)) (q (w 0x1d0c49e87550ca6 0x1854567878f0f32 0x19cc45b83f50ac6 0x111425884ef0e96) (w 0xe5413d833f067a 0x219c2e1839b071e 0x9ec0c781991046 0xe3c1ca839b0952)))) (q (q (q (w 0x11d623a86368953 0x22da194c3290951 0xca4225827b17ea 0xe541c7849b185a) (w 0x1112194c4b10736 0xca419ec33f067a 0xe6c1c78395165e 0x12a614086068653)) (q (w 0x2cba263c47d0a05 0x2eb421b44d1856e 0x1366309846d090a 0x26aa113c22715b1) (w 0x11e416d82eb0052 0x207445b44df891a 0x113413d44f38ef6 0x140a28ac4710a1f))) (q (q (w 0x113413d83f50966 0x158c000873d0a2a 0x1d0c5fe87990eaa 0xe541948b8d053a) (w 0x13cc45b839b071e 0x1c141b380228a2b 0x18cc28185830d42 0x4198871d14ea)) (q (w 0x1c443c889290ac6 0x1d0c5fe87990eaa 0xe541948b8d053a 0xfd445b839b071e) (w 0x172c08882108047 0x10dc30787210afa 0x1e344338a770cde 0x11b424084d9090a))))) (q (q (q (q (w 0xcec19883f50046 0x158c000873d067e 0x1e5c3c287911252 0x2e3414e874317fa) (w 0xe6c1c783950652 0x143c28a84f3116e 0x2e342b180010e7a 0xe6c1c783950652)) (q (w 0x1342011c4f3116e 0x4461cd838f072a 0xcb41d144d9916e 0x172c2e882190486) (w 0x75c13c42198c62 0xffc5b8823d0a7e 0x86431d857b0afa 0x52425c84bd1046))) (q (q (w 0x12b41fa850b0a06 0x3f421b844d04f6 0xd0426c878d0c26 0xcfc19d83310e3a) (w 0x24a42b180010e7a 0x1e143cc87550f22 0x1d2c2798bfd0f2e 0xa743a180230c32)) (q (w 0xe541948b8d116e 0x6ca011c39b071e 0x13443c641b38c26 0x13cc011846d0366) (w 0x22dc2b180010e7a 0xe3c19f8329171a 0x8e1cd833b072a 0x29a0ebc5f91359)))) (q (q (q (w 0xd72053c4e10352 0x7a40fd42199426 0x179c2f285e083f7 0x10c426f8ac284f3) (w 0x24a42be86190e6a 0x1e143c7893d0f22 0x9e4319429d8f2e 0xca62458aaa84f3)) (q (w 0xb640f285271016 0x7cc460829f11be 0xa0444e81cf00ee 0xadc438869d11aa) (w 0xb6638f82bb0fd6 0xcb607480f90ef1 0xaec3f580f905b1 0x2a16cc2b710e2))) (q (q (w 0x6d2198c2810f4a 0x12bc1b983d7013a 0x95c12c88df1372 0x31fc1098749159e) (w 0x1a9c18282c509ea 0x7a403889b51086 0x72430982a311a6 0xcc447082810016)) (q (w 0x3f434e88d50aa6 0x30044ef8b44813b 0x1d54197852f16b2 0x1c0449289dd127a) (w 0x1e6c3c8878f0f32 0x154c2908615159e 0xc1463f8827031e 0xb2410989cf04fa)))))) (q (q (q (q (q (w 0x238404e8779185e 0x72446a82d30662 0x227434e82a3037e 0x113c07e800b0c26) (w 0x21c4140889f11a6 0x1c7c15d87eb056e 0x6d607e8c0e813b 0xa8414f81d70659)) (q (w 0x151446d41d78502 0x24a45208ac303ca 0x185424587911016 0x237c30c85611556) (w 0x1a5403b81f311aa 0xb4c140800b1182 0x3d41c441f383ae 0x3a412a877884af))) (q (q (w 0x2b7212ac2810016 0x95c12a81250352 0x122c405425583ae 0x94446f86891482) (w 0xa9446a860d0692 0x1c43bc80e90c56 0x156c30a879104aa 0x75c46082d303e6)) (q (w 0x75e47082810016 0x14c422683491181 0x148430a8791124a 0x6fc0e888d50aa6) (w 0x1fac15b887103ae 0x27604e871f0576 0x4dc405832911bd 0xab412888d5130e)))) (q (q (q (w 0x1de446080e90c56 0x27458882d90662 0xadc3f588710502 0x1de204ec2bb0e3e) (w 0x28f209bc07100ee 0x1a2c14d85e90bde 0x24944b5842a83af 0x19c03141f392de)) (q (w 0xf74059406380d2 0x161431d4255817a 0x68437a42a185d6 0xcc61d0835285b3) (w 0x186c232814b0c6d 0x1a8438c8505082a 0x29b4221414b890a 0xb94434435386d2))) (q (q (w 0x18ec112808086d3 0x1a64098836902a2 0x12f427f838b0d62 0x31f433e83530966) (w 0x2774324879b0d6a 0x52c2428b3d0f1e 0x24a43cc875507d6 0x21fc30a89d90f22)) (q (w 0x21ac43b843904d6 0x1ac40988152844b 0x14c41c58027004a 0x10d2098c34d0586) (w 0x170c43585030972 0x4c411242c3890a 0x542098c87710d6 0x141a061c1550186))))) (q (q (q (q (w 0x20fc0628153030a 0x76406184ff0326 0x4c2001c003000e 0xe2c34c800318a6) (w 0x21ec16183eb0296 0x186c2c385890afa 0x2cf431b863b0bca 0x19244ee87110eaa)) (q (w 0x276435a89251252 0x1e6c3c8878f0f32 0x21ac45d8c7d0c2a 0xe242887510ee) (w 0x1e3d3875f0565 0x268203bc0770e3d 0x85c61440c39466 0x6ea062c5810db2))) (q (q (w 0x15445ae413186c2 0x103c5d8414b8afa 0x1c13c415188fa 0x54e14580c8800f) (w 0x64e03480670cf9 0x1134438800110dd 0x135c43e41d98896 0x8962268cca842f)) (q (w 0x169c4ee893d1571 0xb0e4f4849084f3 0x12141a9c3f5180d 0x13b464843698332) (w 0x1814222438989ce 0x36e02880da8743 0xfec1338a1707e5 0x191409e85a28747)))) (q (q (q (w 0x270c64884990e12 0x13ac5a3413d85e6 0xd1452e43dd8b72 0x21a418486d487ff) (w 0xf3432a864f0c42 0x12fc1f5877506fa 0x21dc4358b410b1a 0x2da1e6c62d0b86)) (q (w 0xe141be8027008e 0x11ec5a784130866 0x14b411083cd0cf6 0x24f4492886b108e) (w 0x2c7c3cc87110f1e 0x158430a879112de 0x21d4346852110fa 0x2de0368466804f))) (q (q (w 0xfc41f58b410eb9 0x66430a8c070f22 0xb3c109821510d2 0x1584435845b13c6) (w 0x2d3460e85f70b86 0x199c3118b470b76 0xb3e23f862d10fa 0x1d741978b1f0b91)) (q (w 0x1e441f5870112de 0x66430a8c070f36 0x165c32282d310d2 0x200c23f82cf1922) (w 0x2d342dd8305027a 0x199c2b0886b168e 0x2f8209ec62d10fa 0xfac28142cf8ac2))))))) (q (q (q (q (q (q (w 0x1d459843cd897e 0x35c19b842a80eb 0x10c60d6874681af 0x16c448c8cab0e31) (w 0x1e438f44358976 0x4fe09f8b1288cb 0x119e43e84490e8d 0x2eea248c6291765)) (q (w 0x96450144b38cce 0x9663118661183a 0x71a25cc3eb17a9 0xeec1ad41c78c32) (w 0x2a545664035806a 0xaec46643bb8362 0x8ae1e2822a89a3 0x93a1e2cc4b1189))) (q (q (w 0xcc2127c2c50452 0x884295820d0e0e 0x664630402b8056 0x10545b48434841b) (w 0x14c448c8443069a 0x24944fb87691792 0x148425d87b30f6a 0x8862aa857906ce)) (q (w 0x105421a834d0041 0x1b9c2218bc9009a 0x8842aa8a551232 0x1ecc49284bb06ce) (w 0x1ed43b489fd13ee 0x1da400280c70a42 0x17ac62b40218f6a 0x27743248443087a)))) (q (q (q (w 0x424086867c818f 0x221c17288088213 0x8e01187708443 0xa0452787e715f5) (w 0x3b407f80228663 0x1f340c58828886b 0x137e394883a8887 0x21c20ecc1d910f9)) (q (w 0x1386437887d0002 0x139e466800d11b9 0x5fa279c2870e91 0xafc0ac417f81e2) (w 0x35e06b843282b3 0x185c2f28c430cc9 0x1cd41d281b889eb 0x1c443c88929017e))) (q (q (w 0x25f205fc6150f32 0x26ba0dcc91d0496 0xa2c09f43a58c26 0x5fe07e817e827f) (w 0x17b2145c6671701 0x199c16344a7894e 0x141e2b08952858f 0x5621f2c4f107c9)) (q (w 0x15640d541598ad6 0x98e1dc82628357 0xcf20f9c34903e5 0x157414e433d8962) (w 0x83e2b2820e853b 0xee60e68cd519a5 0x18da09dc2890275 0x31ea278c61b08ba))))) (q (q (q (q (w 0x166c1e0450f87e2 0x221c2af88888783 0xf1c4be4515912a 0x333c10943c98792) (w 0x14ae04989cf0a33 0x146630182870a31 0x14ae15682870a55 0xee27481a10075)) (q (w 0x1bfa274c40f0a25 0x2c241c24513881e 0x25bc4928a9a8a5b 0x14c62af89128a5f) (w 0x1d0a29fc0cb0249 0x150658880f901d2 0x151630980fd15f5 0x151220dc4bb0835))) (q (q (w 0x3f41408a4f0fce 0x150443245458c26 0x2dfc5fb45638662 0xb3c258844506c2) (w 0x158c2fb861111f2 0x192c1468c6d031e 0x237c15781df112e 0xa042a288cf0a62)) (q (w 0x3d44c38864859f 0xa04156847f1032 0xb3e1678545119e 0x4bc07a81ad02b5) (w 0x1414284881908da 0x158e2a288cf17d2 0xb142b181630ea1 0x94454b8213059a)))) (q (q (q (w 0x63c0b08281055a 0xb3c48b84c3112e 0x4bc315852c82c7 0x156c0308079092a) (w 0x1c440928545119e 0xb3e2ad86150f32 0x68409786f71031 0x20d2097c17d187e)) (q (w 0x1514467812f02c6 0x112c4768bdf059e 0x233c2ad853111be 0x4be2a089130a8a) (w 0x10b420884130665 0x4bc43241638866 0x1bfc1d68336825f 0x21d2167c3490866))) (q (q (w 0x8740fb43339142 0x7de49489250b12 0x8761fd818d0a15 0x26621d6c4410c29) (w 0x1d5428188bf090a 0x28642db43fb8f32 0xfd41f886df0efa 0x2f0412483fb0456)) (q (w 0x246455985eb082a 0xd9c437886b10ee 0x2fdc3c789dd0c92 0x2a1c36e8be48457) (w 0xd9c2ad80bf0b62 0x92620b84150bce 0xfee2c182111781 0x21fc43e844b04d5)))))) (q (q (q (q (q (w 0x63c2618a1a8827 0xd9452344158616 0x1f74282449587d6 0xe2c2c58ca48a5b) (w 0x182460545418eea 0x21c417280028a8b 0xe43e826b10fe 0x207a2b1c4851855)) (q (w 0x12c42778509031e 0x15b622583588ad3 0x42a2b7c44b1995 0x39c042878d03d2) (w 0x1e403a8125017a 0x332c38f843104ea 0x142440187c307d2 0x1d540c78679186a))) (q (q (w 0x15b44398bf70f32 0xd0c669407590fa 0x42e613843310ea 0x7140f9820f10e9) (w 0x494218880301ba 0x1f0c03c810b0196 0x25bc43e83f709f6 0x200a085c6af042a)) (q (w 0x11f423f887f10aa 0x1abc085850b08da 0x1d543c88ccb0e3e 0x42e43e8bf70f32) (w 0x2ccc1ee83490279 0x170c236847d10fe 0x42c440413d9102 0xe2c36180750986)))) (q (q (q (w 0x1d544cf850f0972 0x63c2ad8bf70f32 0x21ac43b856d10e6 0x156c270407590fa) (w 0x1d6213887d00ea 0x63c085c47d06a5 0x1d443e844110f6 0x7142b78872838b)) (q (w 0x1d4220842709c2 0x16741bb41c590fa 0x18242d286b905f6 0xdf4524868d129e) (w 0x1e14388862310d6 0x21ec1fa85690f2e 0x109c22084e110e6 0x21fc5fb87990eaa))) (q (q (w 0x6b40ae420f90fa 0x51c1bb87c30472 0xc1418a82fb0746 0x21f422086650d72) (w 0xfd4285846d0c46 0xab211cc87310f6 0x108412c82390cae 0x19fc22285f70c0a)) (q (w 0x1e140b0820f06c2 0x12e4287899f0f2e 0xfd4285846d0ad2 0x63c3cc875510f6) (w 0x1e6c380841310e6 0x109c22084e117ee 0x21f40e2887f00ea 0x63c1fa850b14a6))))) (q (q (q (q (w 0x1d443d841310e6 0x7145fb87990eaa 0x71643e8ccb10fa 0x24f4600844b10e5) (w 0x83c3c783ac841f 0x13840e2888106b2 0x109c03a887b0882 0x170c1d6407590fa)) (q (w 0x155c65941c590fa 0x83e2e1886d10fa 0x224211ccbf90889 0x1e3c49e89dd0962) (w 0xc5643e8557038a 0x85409683ff195d 0xc142d089df068e 0x21ac43b82390376))) (q (q (w 0x1e5c3c2879112de 0x155c270844b10e6 0x170c43687f3084e 0x207c0e2878f127a) (w 0x6ee18a887d00ea 0xd8413c8305041d 0x7143c789dd0376 0x1f0a0ddc87d0aae)) (q (w 0x298c0d385a5189e 0x47c33a86230c7a 0x6ec440831d09de 0x7143cb87850896) (w 0x21f42e1855709c2 0x6ee03a881f084e 0x5f40d38a370a15 0x1114302896c838b)))) (q (q (q (w 0x83e27785b906ea 0x83c1f283750e35 0x5e414787c30136 0x6ec43d813d038a) (w 0x207c44084ef063a 0x2fdc3cc875500ea 0x4f6225887310fa 0xacc1be86711261)) (q (w 0x192c43a868d004e 0x98c1dc402790e6 0xe4c013856519a6 0xd8421383130b42) (w 0x9e13e864b0b82 0x17e40ef85190665 0xd8401382ad0562 0x10aa013c27d10fa))) (q (q (w 0x200c667847f0d1a 0x22cc15686b70b42 0x181420686010842 0x138401384450bee) (w 0x1c444278873084e 0x1e644b7892513ba 0x21f430a87910f1e 0x6ec43d8075103e)) (q (w 0x112c21384e1027a 0x2f9a013c42709c2 0x9d438f413d833e 0x5cc03c81ec838b) (w 0x2dc0e280b9017a 0x1f0c2028087013e 0x2fa440181a1027a 0x21cc30a87990eaa)))))))) (q (q (q (q (q (q (w 0x9c25884dd0712 0x207c43e842709c2 0x156c0dd887b00ea 0x17e4323402790fa) (w 0x21f40138cca80eb 0x21e295871e804f 0x156c10b81d90fc1 0x134124409f90fa)) (q (w 0x1e3c3248ab31422 0x156c1b38bf70f3e 0x12ec43b886b0576 0x119c135887f10e2) (w 0x13643e802710de 0x25f205bcbf710f9 0x2dc3c7893d009a 0x9ac43f88710976))) (q (q (w 0x21f4013886f08ce 0x13404f8872809b 0x21ec22083688173 0x183c043417390fa) (w 0x9ac43f81730006 0x21f4013886f0892 0x30fc38f4003863a 0x1d5414787c3010f)) (q (w 0xc4cc80b70f32 0x1f8405c8881103e 0x183c43a4173804e 0xfac27d824d0456) (w 0x1204236887110d6 0x1124135887f08e2 0x21d20ddc87d10de 0x17e430784230fbe)))) (q (q (q (w 0xd0c27d837c83b3 0x5cc23684370456 0x1e644ee871103b2 0x2dc2ad83670f1e) (w 0x220440f80031332 0x9ac43f88710172 0x21f4013886f0892 0x6ec60a40038fc2)) (q (w 0x1e644ee87550a36 0x156c5fb8bf50f1e 0x112443884bd10fa 0x1f84001818f10de) (w 0x21cc26b80b9004e 0x90c2a6400390fa 0x89400140b7847e 0xe43e802710de))) (q (q (w 0x108c53181df156d 0x220425884bd103e 0x19244ee804d1232 0x156c5fb83670f1e) (w 0x21c420686050bfa 0x9c43780030832 0x21a443e809f10e6 0x292409886fe8007)) (q (w 0x1e64388879112de 0x1361b08b9a804f 0x1242034c0690709 0xf8402d409f872e) (w 0x2e61d486e480b7 0xcc2098c47f119d 0x13ac59341738bee 0x76618080028377))))) (q (q (q (q (w 0xba451285e71419 0x11f4285874f12de 0x86010891c83db 0x83e46f8531119d) (w 0x10b204fc4e5013d 0x12ec0a8421788fa 0x896588800282a3 0x2c12115c2a90005)) (q (w 0x157c404423989b6 0x157c42942499016 0x154158424d971a 0x9d64da871e84d7) (w 0x202213cc12f0ff1 0xc4213ec47d090a 0xc7a103c2070de6 0x8de4908539046e))) (q (q (w 0x274c3b087ab16d9 0x283a154c5130e56 0xc062be89251252 0x123a0a0c14102ad) (w 0x55e2be89251252 0xc4657f8047066d 0x2ffa18ac6190829 0x664525431f85a6)) (q (w 0xcde1728aa88667 0x14121a3c5ad12b5 0x12fc0b1435992f2 0x24fc59c436992de) (w 0xb6c5584375995a 0xe4e1b283d48713 0x120a1d1ca4d0005 0x21453280b300ae)))) (q (q (q (w 0xd9c063405780b6 0x4060808002818f 0xea62dd8c4d0cbd 0x188c32f82fd0bb1) (w 0x3d607a800285fb 0x282a142c2850005 0xffa1d6c61b08e2 0x1eb451a43b992de)) (q (w 0x1ad40aa43e18e5e 0xa1f2c48b07c2 0x72400142f585ea 0xa9615280028393) (w 0xa0eac1d50005 0x3f400142a38546 0xa9e153800281fb 0xa14fc29f0005))) (q (q (w 0xa3408340ff81fe 0x3b60768002820f 0xa074c0e90005 0x3e400140f181e2) (w 0x40e081800281f3 0xa202c60d0005 0x184400144138c26 0x73e0e780028847)) (q (w 0xa140c2810005 0xbbc00142838506 0x7460e8800285df 0xbfa0eec28d03b9) (w 0xbdc00142ff851a 0x10c6396800285ef 0xa21bca430005 0x290400144419446)))))) (q (q (q (q (q (w 0x11c6583800288cf 0xa247ca4f0005 0xbc4001449193e6 0x135e57d800285e3) (w 0xa26ec9330005 0x94400144e1905e 0x1466563800284a3 0xa295c5f50005)) (q (w 0x2c04001454d962e 0x15b65b380028ad3 0xa2b7cb7d0005 0x1ba4001457195e6) (w 0x15de58a80028aeb 0xa2bccc250005 0x2c00145818fca 0x161634380028017))) (q (q (w 0xa2c5cc2f0005 0x24001458d8d3a 0x166e55580028013 0xa2d1cbaf0005) (w 0x1a5400145ad913a 0x16f64fd80028b6f 0xa2dfc8ab0005 0x14cc00144af895e)) (q (w 0x170658780028a67 0xa020c0410005 0xff400142c18582 0x17264c3800287fb) (w 0xa2e5cc950005 0x14d400145278a4e 0x173650f80028a6b 0x17620dac1b50005)))) (q (q (q (w 0x95c00145cf851a 0x12a6254800284af 0xa0d9c1b30005 0xcc400143a5874a) (w 0x5fe0bf80028663 0xa21ac4350005 0x4bc00141a5834a 0x6f60de8002825f)) (q (w 0xa194c3290005 0x9e400145d1992e 0xcb6196800284f3 0xbf2001c1730005) (w 0x117c1c64173851a 0xbf62f58548851b 0x164c2f183b10a75 0x17c0068824871b))) (q (q (w 0x26ac1a781568763 0x15f44948ca5020a 0x55e2e4822a820b 0xa0e14182ef054d) (w 0x162153c52b0a79 0x83202ccb5d1532 0x8d43fb420d8bce 0x18a4272865c85df)) (q (w 0x117e0068530869f 0x205a295c2e91281 0x15f400342498492 0x22e2003c47d0ab2) (w 0xadc44445318ec2 0x17660e8871e8baf 0x1c7a2edc58d0e3d 0x32c00445dd87fa))))) (q (q (q (q (w 0xb141564009823a 0x11e02386848bbf 0x131a0d8c97b0361 0xfc41be44c787ea) (w 0x8fc64d45e1868a 0xfc0b1423f8482 0xd41db81408483 0x9dc0b141418956)) (q (w 0x41616b810484ef 0xb5e3d9826104ca 0x23721dbc4db0add 0x33447844ab9576) (w 0x1140288506819b 0x146357871e808b 0x1c7a283c84d1599 0x6f60de856f839e))) (q (q (w 0xd242aa85310e55 0x2c8c3214531984e 0x148c25445e98c82 0x1dec2c681d9083a) (w 0xa0415581e902fe 0x5fa20ec5ad0826 0x104c20e8491135a 0x16fc541441d8502)) (q (w 0xe8c29181c90ef6 0x101417883fd0862 0x12461288281135a 0xb94245855b0585) (w 0x32c0bf85c10fd2 0x1fe414089ad0662 0x1f8c38f82b70922 0x17d617284a08bdb)))) (q (q (q (w 0xadc302c0cb0b82 0x119c19487d88c0f 0x84c0e4829f0c17 0xb8c3038585059a) (w 0x104c21187e90fde 0xab44d684210bda 0x12443fc82510502 0x16163f1871f056e)) (q (w 0xb8c3058605053d 0x29422f6c1cf0fde 0xff42c68565049e 0x16b40e787e90bda) (w 0x12443fc85850ef6 0x1c7c4d682ad04a2 0x73e3f182b70502 0x7a40fe824f0561))) (q (q (w 0x15942af87e902fe 0xadc1fe858d03a2 0x1b7c36487d483a3 0x1e3c23c84cb13ba) (w 0x312c53f8acf017e 0xac43fd830506ce 0xfc0f487d9083a 0x1fc4002817f0202)) (w 0x1fa402f87f90fde 0x1c7c0e882e30002 0x1f8c0e787eb056e 0xbf85a6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,14161182772),(2,548888),(3,563012082607071317),(4,693315639053752152414981636104),(5,959364588171894836),(6,16979255381),(8,119860593524869),(9,999917328870785171),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(14,6235476935654773530676),(16,314474552637028750722156970008),(17,131951194325124),(19,933473892936774253177178030100),(20,945897415875457571913424764975),(21,4132561611055247695909),(25,126035018141776923609833493),(26,14228693133),(27,46246430547039911959314453),(28,73753035317191154599231637),(29,9408825870374541697177),(32,73751522454464938359554100),(33,11678351519),(34,12101609103439419465735),(35,15089756444153048276996),(36,4685909879624235917343),(37,876630),(38,122060220293191),(39,9408839379524223492253),(40,2089132),(41,124824173590529663033212935),(43,7342596869989313257617),(44,2535568626940742411793932019531796),(45,1630351),(46,118207768682603),(47,139102516093015),(49,124825428239378390542655497),(52,12101532530699741110277),(53,12101532542244747419653),(58,9335178530961013309619),(59,10268778629),(62,15089945617330784911409),(67,87421443276945),(70,8191138089630942093469),(71,4685981957011764920358),(73,1859774),(78,117655865049153),(79,1153061708447310039),(81,702640713217089569),(82,837764099362381959),(83,8301967165713808564359),(84,131957435981998),(85,111225344864161882050142253),(86,113260906135695),(88,999917328870785158),(91,1612345845901303855),(92,1711436586065436741),(95,8892181907430460825624),(97,14056873898312282120217),(98,111234310058350045987381293),(99,1860148281293389911),(102,1603406818850963541),(103,1747451633954234372),(107,6896281736338326593711902633959430),(108,69826572435543),(109,3911029531088892821543),(112,97868280283295),(113,1139532215585316928),(114,25388475337673277540712452),(116,84122639949876),(118,86321663205428),(119,117108659953811),(120,117107988783156),(122,86321931657268),(124,84122639835188),(126,117108257234996),(127,86321663090740),(128,117108525670452),(129,117107988668468),(130,38091780373336809698458905916082491790810849591340),(131,7822122130718134927413),(132,14647012049144898576388),(133,37783396483986938428825632),(136,657599221734514741),(139,8855446028223878004768),(141,10883889788148015767558),(143,9445881515600565166270),(150,13577312605488242499632),(151,138548733771828),(152,9298113844446847803421),(155,7895967656007152246870),(157,120407060545683),(158,1585320401457127441),(159,968376734893375635),(160,623989487800145829798079627412),(162,16175145189),(165,1603350194404761668),(166,1657456611449176161),(168,38388006895679902000087060),(169,945858736420978835),(171,1148510824249327668),(172,32945590051500394952376348),(177,102762605791365006471888902),(179,1148557009375502556),(180,1144039658134380649),(182,131951059804241),(184,15827743311141397766173),(185,5192928284428313665710591394938933),(186,123153423269941),(189,38388006850641155940950047),(191,959348643239198744),(201,1787965337627672585),(203,1080947481573662744),(210,1031441424602669108),(213,1860056472676393022),(216,2576145823432560167699193543262239),(217,8117526774614708133940),(218,959370086669557812),(219,15089819494550180372486),(220,1720444885033271343),(221,1148540514956050552),(222,103364361756724),(226,16174686353),(227,38388006895683748143300637),(228,95119098552372),(231,1085485717897814040),(232,596756316174410340605111050264),(233,4686036006804832878640),(234,95118292983860),(235,37782326446705681499455508),(236,1148555904158957620),(237,140754602959007),(238,1026915284114505781),(240,31435650370187810604105759),(241,1860056470931382303),(246,37782510914157413711216669),(249,15385052987366524493860),(250,77380661434362020106969276),(251,126035202730826948493983789),(253,792726454156722311),(258,1013431426018943096),(259,32038895686787773401235486),(262,4612122919273859915805),(263,138552828133500),(264,34156249986663390040768556),(265,12483674284),(267,12544348973407935283220),(268,1535789601179435076),(269,572023680713687134),(270,12987016787981905420305),(272,954848891298807869),(273,38388006850641155605127193),(274,11342503988),(275,9003042556542897758381),(277,1556532),(282,434201),(283,4949482416688577880360226479358100),(284,9445881516150522306732),(287,115465624213971495018700847),(288,102763675765575525170003988),(290,702645112807268373),(292,117661972529180),(294,8043744303019680432249),(295,12819341489),(296,1433652),(297,122057536045215),(298,7637744768020833730696),(299,1013396238089912372),(300,9445881522748867199196),(301,1148549861475606681),(302,1139528361589932096),(305,76775681921120307311411374),(309,12751806599),(311,72845455265533977341075592),(314,1556615),(315,8052958443916356020440079561826310),(316,138546787024920),(317,1008926177124515936),(318,954848891298914397),(319,38388006841633956350369812),(320,1466420),(321,9002853371271070253108),(322,12013690932),(325,9408979022454189424813),(326,462801633230767016998571444031535125348372),(327,1585320401322909713),(328,83570937307189),(334,7646782895130054720405976321114141),(335,103365100077108),(336,14020088508101261893661),(337,1098981675118002228),(338,1098976176620339252),(339,73753035317174658703458356),(340,2535568626940742389275933882679316),(345,1603340847951945813),(352,846764151657357364),(353,37783396443447943907213332),(355,1148557009375322301),(357,720660062952104071),(359,6896289168210393001981406527668228),(360,77380144848943670346965168),(363,4270762865479570434237802202949266403081297969),(364,8191345248066774179987),(369,1026904286045216792),(371,9335034403677772824780),(374,96768164659336),(375,10201530421),(376,139100905914420),(377,139100905914525),(378,103915459944500),(379,139100905906228),(380,9445881522747256512685),(382,1612349146718167078),(383,138551149953077),(384,126035128889807458127020068),(385,38388006967749042185682992),(387,1148540514217484408),(391,14093884489946221633567),(392,3657476037803251014332318689277847502380892164),(394,4686035998008135917599),(395,140200551743647),(399,15385435806529326063684),(402,38388006895679902000398401),(404,4612231009513341616157),(406,7895895596213285339188),(408,16375775284),(409,29319587432472646057697300),(410,123324527485173324740878398),(411,38388006850642804872552473),(412,454914145738465302),(413,108311694327940),(414,968354193227153503),(415,116008275722372),(416,124804368744580),(419,314470925711982435748956061728),(423,1153061708313092311),(424,1139532216055480440),(425,4464621029776719314976),(426,1031444175731146949),(428,38387453493361539474243616),(429,116561924366468),(430,1477242806023618628),(431,125358554259588),(436,8458079273532838369406348786040838),(439,9445881522748598501550),(441,14362984647),(442,4686036006804833157180),(443,76473561182726933536538812),(445,210023566270558),(451,544992736093716518),(452,2576175538224595739459112669642781),(453,15053020595190753755202),(454,77380144830940816575168676),(455,112709740839044),(457,15237506052525516251150),(458,113809252466820),(460,6383334645262242160775),(461,120406322233476),(462,116556353404981),(464,122060220711091),(465,1098981675117879348),(466,117110606028852),(468,77380661420846272885686447),(470,4612122919274396745760),(472,1139497575264215070),(475,9408979020803848462388),(476,1878054376632369229),(477,38387564191840378764664863),(478,963836847690784832),(479,5192923328738667914020240177209492),(480,72845898136035275568423052),(482,1693478818444943444),(484,1720444885033164879),(485,2150170653798176453410861072367660),(486,1585336894333091919),(487,68629144009654251201440942259461283910),(489,9445881522748665733277),(490,124825649582289029129879566),(492,227061097341015),(493,17614238568165740544017971682778382365),(494,1148557009375387855),(496,15938549880221713530900),(497,21103786620225480697445307646606786604),(498,37782068079683264107937804),(499,4685909879623765975069),(503,8707908145667604676708),(505,4103816276144165912669568846023497614201585696),(509,487305120910400206566956807824181626880044),(510,125906699231284),(511,1531277205324841037),(514,16980549684),(521,16443416628),(522,4686022487209253806111),(525,1860056472072495191),(529,16443547700),(530,8265100695865148883040),(536,134153036398644),(538,1080950232232017972),(539,851275991380033564),(541,139104663568484),(543,12618144951404268347417),(544,139098758094900),(545,8264852992934283845665),(553,9445872502353861918877),(554,37783433323425292444385340),(559,8322211925),(560,83571004317720),(562,10268844169),(563,103915527053364),(564,1477237857751523396),(565,13209345994634998440004),(568,17114062900),(569,1148557009375502524),(570,14020088513048997437500),(577,14027382918),(579,277331515939669825596911108140),(583,1098976177224319028),(584,9335020868135851294744),(585,4686036011203483730014),(586,3837359667078278709280),(589,657599221734055961),(590,7221142000137944994869303342424100),(591,487301963811341294162298470793951178145815),(592,37783396443444093938540564),(593,51082871952001188873076752),(595,9445872489157440684189),(596,1126034062429536308),(597,1540348728358715414),(599,139098758258740),(601,1148557009375371469),(603,14020088513048594620445),(604,1585320400450224159),(611,12987070839973862948949),(614,16107110505),(616,116553870221337),(617,10201538613),(618,2555846082063747991168796903096350),(619,139654352502836),(620,80273342496821),(622,1153061709319479348),(623,140200283308198),(624,17114169396),(625,5608467797629438206017),(627,139102583947384),(628,391859901388996628),(632,1711436584253612092),(633,105015374389413),(634,108208269694890482143658054),(635,15385147564608570695757),(643,4686022496005951045702),(646,43526015519615456045965320),(647,1585320400853245984),(648,131949516365888),(649,1531279404482338836),(650,14363033664),(651,1715941285406056510),(652,124807187562548),(653,12986944727638753157151),(654,125352446599232),(657,1868003),(659,783716505653289012),(661,14020088513048594522141),(662,106393405171848316717686816),(663,15385052987366054330388),(664,454914145603846164),(665,1359924),(666,139102516387892),(667,15200626083974682779665),(669,1062977070777794724),(671,87971198992405),(672,555403963680349886941672969790262272868396),(673,34156139369260889183625233),(674,9335178527112722612397),(677,13208337185018052943879),(678,968361341596360756),(687,8120885333),(689,12987070831176628543513),(692,1032498816114906718314271637556),(694,134698496589876),(695,11074052148),(696,959364588843016244),(697,1012738318503120915942388940804),(698,125905692500020),(699,968358592548855860),(700,1031422181739896884),(703,279807395833728110513388732462),(704,689132665597231156),(709,117108324327476),(710,125905423990836),(711,13429788191944442740780),(717,4612231009513811648564),(720,12819202207),(721,959376132037197876),(726,117109330845748),(727,76473782494107422701117597),(731,125904350126132),(734,4612231009514147192884),(735,139105066647604),(736,5608481308422950846488),(738,1148557009375174813),(740,9408699758039968940084),(741,702630814592253980),(742,139098758209588),(743,860291444220592181),(744,117108995465268),(745,309519165997544756919495245870),(747,117655865049141),(748,15369281588),(749,15369142324),(750,15369470004),(751,12685107378),(752,12101532540046731223110),(756,633901773896676373164203671724),(760,1878068121400131634),(761,707149264069992584),(762,37783396443444094274084884),(798,9408965509455008759967),(804,3383639),(806,4686036006804832895036),(823,707149264137011284),(827,1751936540138848260),(828,12986944728738130296861),(831,140202431144134),(833,1823994134176776196),(834,1842008532686258180),(836,15385147558010427047996),(839,3547445),(840,32038858743756181790359570),(841,414379000178327572),(847,109413353537668),(849,9335137996365948010692),(857,37782141979261094703915037),(858,3547421),(860,1148555359906676908),(861,3547423),(863,3252517),(870,14352044320389790793794),(872,1783483730447679532),(873,1540281106178498585),(874,1842030525603495980),(879,14942340130748496445506),(881,707149264137011320),(885,3252537),(887,126035018123768025208995866),(895,1531279404348096532),(896,3547457),(903,3481929),(904,3514697),(905,71335183677954199131553924),(906,134705074331846),(907,77078319244940828349309135),(908,14610298737421724516418),(911,168),(912,1026900988382969956),(913,14093884491595019460639),(916,17114325164),(922,1711437685778645084),(926,954843394345042004),(927,80273342496832),(929,1134987379439861884),(932,105015844151461),(933,1143994578694602878),(938,3514721),(939,12987016787982039638033),(942,126034501659974905484714052),(944,3481957),(946,1616849445528829960),(950,725165861937610782),(956,963850593599782998),(957,684627416702812184),(962,3481969),(965,1008886589873487968),(970,12544348966810663952413),(974,657604719426961424),(977,279807698175895011507852148768),(984,119860593524856),(999,1711436585125773371),(1011,17114218668),(1017,1720444884026400827),(1023,1697914239492603912),(1024,37782510954693660795961382),(1038,657599221734514713),(1041,711649014467035166),(1057,761196308224704647),(1061,9445872508950931800237),(1064,77078245453455433774923935),(1067,720662262310903941),(1096,14094924830807268589662),(1104,1612355193830686758),(1106,1026907584580100126),(1108,1026937271394050132),(1110,8855464092651978825812),(1115,80273342496888),(1116,1603338648727093284),(1139,3925104038989091344091778979019548262719127584),(1157,1153061709319880876),(1164,188022797295698),(1166,1720444885033271358),(1169,1720444882952806462),(1170,3416421),(1172,3416445),(1173,37782916796576829731733536),(1174,38388006945224996063715360),(1179,1720444884832100414),(1181,12544348967910376710169),(1182,3383679),(1188,1612349146718314566),(1191,500916249433740747871160036878566971506754),(1194,9408979022454189686972),(1195,29319919505397767626555414),(1196,3137889),(1197,38387453493361538668937248),(1200,139646433435701),(1201,240188780329896536974230421536),(1204,17114120351),(1206,17114218655),(1207,3416405),(1209,15053034108739421585474),(1210,29319845709414273399390228),(1211,29319919527919614859722784),(1214,1720444885033402462),(1216,3449173),(1220,6567833611745679736967),(1221,1720444885033402430),(1224,1720444885033427006),(1227,1711436584052219964),(1228,689132662241525788),(1229,8191070527389791625358),(1231,12986944727088862855199),(1232,12544240884268098887705),(1233,4686036006804832895024),(1235,139104663568468),(1237,262470492037476332793191841836),(1238,11946762375),(1240,1458239),(1243,1556627),(1244,891805644482478215),(1247,725165861938069534),(1251,2924885),(1253,8855464059666629992472),(1256,119688268305299409180672066),(1257,3514709),(1259,725163659088871452),(1261,4464580494630958309396),(1262,3383655),(1264,1728678),(1268,22885113960),(1271,4612231011163079073852),(1272,14020097521897922011165),(1274,711652310518341665),(1276,3137879),(1278,3449161),(1279,31435650401713008196976648),(1280,31435650401713008331194376),(1281,1153061709319880926),(1282,1896072623096905736),(1286,37783433305410893599178784),(1290,1139531116677685405),(1292,572025880273756247),(1298,12544222866021097578525),(1299,1711437685778513980),(1300,125350030385216),(1301,1585329197751697440),(1303,1531279404817883218),(1304,4868370107317572902643869789921426),(1305,3121493),(1308,31435650392705808942235656),(1316,12101573074642400837702),(1322,196819360079910),(1323,85768416796697),(1329,1148555359906676895),(1331,1126034062429560979),(1332,945843343459516563),(1333,4868332964280174423327107244474504),(1335,628937015609960920239196766355),(1341,96718234826099057001496593),(1342,702630265642000437),(1343,4686036011203080978492),(1348,4612235505416387600413),(1351,1720444884832100446),(1352,12544348966810663755796),(1355,139650795937950),(1359,1153061709118447775),(1362,12544812837572283203604),(1366,2941269),(1368,38387490355314592152240172),(1369,1860043827017605158),(1375,703177750965524787600768081940),(1378,1458215),(1383,4686036011203080994878),(1386,1080980467325198420),(1387,38388007003775639040278559),(1389,62870636594538024132477063),(1394,27918278760),(1396,14020088496555383365692),(1399,307042983687519092713074475045),(1402,11946500231),(1409,14093884498192089227295),(1410,1153061708514443436),(1414,1153061709319749822),(1420,563016481458921557),(1421,38388006895683750760792096),(1422,4685909893919564873760),(1423,1531277205727518788),(1424,12987079838376621940768),(1429,1004420928095117432),(1430,515036254945552998896938057792),(1431,119860593524800),(1435,1135032458544029763),(1436,14020097521898996146236),(1437,1711436584052072507),(1438,1711436584052023325),(1439,11745411231),(1440,307042983687519092713074475052),(1447,15385052987366054699085),(1448,1004420922859847710),(1449,720662262310830213),(1450,38386973864499874327928857),(1451,725163654659670032),(1453,1153061709319692447),(1454,1603340847951945796),(1457,123314344747336099095494722),(1465,881501563393400308432514744324),(1469,1720444884026376251),(1473,1153061707239014572),(1474,6567802082150308675608),(1475,2271899778577775274351287710793772),(1479,1531274456948449348),(1480,29319919527919614859411478),(1481,1139532215585316984),(1482,76473561164703735578198173),(1485,122060220711059),(1486,38388006895682649101434911),(1487,122408425186410819356295234),(1488,119688342092277903713206338),(1489,1126034062563754162),(1491,12987070831177568526368),(1492,122060220809287),(1498,9445881522748598763726),(1499,38388006954232195318456352),(1500,196820165476431),(1502,1148557009375060127),(1503,188022327025683),(1505,53198639737299335484866695),(1506,106397573658627413702639648),(1507,12544348966810663755801),(1509,711647912471830561),(1513,117106042126360),(1515,761196308224704645),(1518,14020088505352482988085),(1520,4464580493531580956704),(1524,12986944728738130567197),(1526,1720444884831969359),(1529,3579091739247999860768),(1530,544997683829129248),(1531,3080313),(1533,37782510954692559136620573),(1534,25233924209),(1535,15385147560759206117436),(1537,36573843403010710727557149),(1538,125355600846953),(1539,4464580493531446640672),(1546,12986944724889504325663),(1547,16040575151),(1551,761196308493181061),(1552,454910297111822356),(1555,1531279404817883156),(1562,1585320401456848913),(1563,14315015698960621871108),(1573,25233924197),(1575,13577312605488242237457),(1576,72845344589573134576918664),(1580,27918278757),(1581,1360019),(1595,188022327492630),(1600,4464621025927757037599),(1601,711654512695975969),(1603,981897982155816976),(1604,1148541614467727558),(1612,188025011920983),(1613,1612356293946572838),(1615,15089914069593136472110),(1616,17614238568164229386743457245607403566),(1617,1860056471401324606),(1620,122060220711078),(1622,1720444885033427038),(1628,1612345847780466735),(1640,8892375604548789969060),(1643,140754602934431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720569 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc142d08ad70fb5 0x104c05f8330883b 0x74417180010fd2 0xadc0e787eb0e3e) (w 0x107415840bf8fc6 0x5fc3f381e90ff6 0x2fc21882a30392 0x1fa402f84130ff2)) (q (w 0x1fac0e882e30002 0xadc140871f039e 0x316c5c240bf8fc6 0x16b414082f103ca) (w 0x12443fc41cf856e 0x65c000809d0942 0x2fc38f83fd05a6 0xadc2e080cb0fd2))) (q (q (w 0x17d43fc41d18fc6 0x272c000809d0922 0xadc38f85c103a2 0x32c3f480bf0fc6) (w 0x124458c87f883a3 0x26b40e8858d0fde 0x1c7c3f48001013a 0x2fc0cb87f50502)) (q (w 0x2b920e8c7e3056e 0x73c0df87f90602 0xa8c15287ef05a6 0x65c3fa82810b1a) (w 0xadc0e88413017e 0x5fa0cbc71f0fc6 0xadc0e88197044a 0xf3a0bfc7e30e3e)))) (q (q (q (w 0x19241e485b10996 0x7ac0704197927a 0x7360e6871e81c3 0x14620e7c61b08e9) (w 0x155415941d185a6 0xdf400f804683d7 0x4c440c401f870a 0x34470404784fa)) (q (w 0x5040af400d91a2 0x237406c89148263 0x50612882f081b3 0x1c7a159c2030e3d) (w 0x1c438f42e38392 0x3a414282a480e3 0x23ec51788d0850b 0xc0653f89e913de))) (q (q (w 0x23444658ad50259 0xd241fb8974825b 0xf2625e8bf2870b 0x20a440681810f99) (w 0x7fc38f41819906 0xafe15f8b7a83ff 0x3d42a682cb116d 0x35425042cb90ae)) (q (w 0xff617a84e0879f 0x108c41285bd1055 0xa041fe82a3036a 0x9e441980f508e2) (w 0x192c23885cb095e 0xff423889f487fb 0x55a1fec199031e 0x7ea0abc7d90b82))))) (q (q (q (q (w 0xaac39482710392 0x1c7c0ab81e900de 0x1f6c0c1818b0f7a 0x202a0abc28108e2) (w 0x2044406801d0896 0x112c41341fb9012 0x20a44168825003a 0x149c2a781fb0306)) (q (w 0x9c40e482030016 0x138403c82810412 0x2e0ab847107fa 0x7260be80f917ad) (w 0x7ee3ce818b1045 0xcc42e484130491 0x112c0c042038456 0x8ac07485c90406))) (q (q (w 0x89423881c903f6 0x6540c187c08303 0x55c238800b0302 0x20942af88328017) (w 0x2c38f4157904e 0x61c23887fc8017 0x208a0c0c00b0322 0x17240f481d501da)) (q (w 0x8ac4b682af09c2 0x61c14081810e3e 0x100c1e0400b8016 0x66400c41818116) (w 0x63c3fe41c98f16 0x60c0ab41fb8332 0x55e226844b0492 0x1f2c3e9855f0f91)))) (q (q (q (w 0x8961408af48407 0x80c04d89b90e3d 0x49407e8249032a 0x29c2258373044a) (w 0xcb2053c15702fa 0x160422588b70abe 0xcb609280f901d2 0x9240ca80870405)) (q (w 0xcb4090844d0896 0x29e0be8157014e 0x307c2af88430e79 0x95c0be871f026e) (w 0xc534844b089a 0x8aa090c0a701ea 0x89445b81d50b42 0x95c0018a690242))) (q (q (w 0x72090c0a701ea 0x20cc4128827114a 0x1e4101818b105a 0x112c22681210b1a) (w 0x49438f80a701ea 0x29e0be80a701ea 0x2032090cbcb0885 0x149c05187cd032a)) (q (w 0x494039802f04a2 0xbe053817d01f2 0xc1128a690f15 0x1f32039c0f5024a) (w 0x1cc4068195010e 0x21e053817d005e 0x1c7a09bc2311311 0x3a40e48157935a)))))) (q (q (q (q (q (w 0xa044148073010e 0x1ce01780a702fa 0xc4c2188749026d 0x38411582f10b42) (w 0x1e42043c281080a 0xc145fb8acf06d2 0x2044065822b0ab6 0x205c4cc80f5007e)) (q (w 0x724043812f008e 0x3a40fd80a31036 0x2c0be80f501fa 0x21e0cc802f014e) (w 0x67c0cc84a30e3d 0x15c2051c073010e 0x4de051828104a2 0x20cc3e982cb089d))) (q (q (w 0x1d2c19e8ace832b 0x108c1828a6f180a 0x113c26b82510456 0x494140806d00f2) (w 0x1b6257812f0006 0x4841128a690f39 0x28c09b819500da 0x67c04381250006)) (q (w 0x29c005817d00e6 0x1194092400b805e 0x48440680f5005f 0x2c0b08183031e) (w 0x55a005c17d014e 0xe6438f406d8502 0xaec0bf40738b42 0x1c7a043c00b00f3)))) (q (q (q (w 0x66c3e940a383d2 0x21c00587f7010e 0x21c00587f6814f 0x75416088b68243) (w 0x8ac18c85a108ce 0x4dc039822a826f 0x29c09081871066 0x6443fb4073810e)) (q (w 0xb8c21840a7902e 0x29a09bc2f10243 0x2e0058073010e 0x1a8a039c62303e9) (w 0x51401140878aca 0x61e27883ac814f 0x1ec20c8c2cf03d5 0xe54224877900be))) (q (q (w 0x6563a1838f0736 0x1cfc0ca849b0ef5 0x1c7c0438720832b 0xcec1a080230ac2) (w 0x66e49d845e810f 0x215a0e4c32508bd 0x54422f41e9835a 0x7d6544845e82a3)) (q (w 0x4a0fdcba708bd 0x19ac11c40138842 0x89619b845e8407 0xa9a11cc56b090d) (w 0x1acc22f42578846 0xb062b58b86854f 0x117a11fc243047d 0xa2453742439002))))) (q (q (q (q (w 0x65e1b681968597 0x5ca10dc5570435 0x103c0b841738cce 0x117c30c852b0f56) (w 0x7ac317803282e3 0x1c7c00e85210672 0x22e42748525019a 0x103c63b8733124a)) (q (w 0x761a4845f0aaa 0x1c7a019c2710e3d 0x72c38f40cd84e6 0x7be0f7871e8397) (w 0x1c7a136c26d0e3d 0x7e438f406f80de 0x7960f2871e83f3 0x1c7a0f3c1e70e3d))) (q (q (w 0x7f438f41f183e2 0x806100871e83fb 0xe541cd844b05cd 0x9c63a18195071e) (w 0x12bc19e8be90031 0xe3c1ca839b05ce 0x1e643aa84d90e7e 0x21c0ca873d0c2a)) (q (w 0xe6c138827b0e86 0x138c45b838f072a 0x14f200cc73f116e 0x3342043c4230bb2) (w 0x4440434195839a 0x22dc053833b0682 0x9c640e877a814f 0x1cfa139c1250ef5)))) (q (q (q (w 0x21c390427b8146 0xfdc3ff8614859f 0x6d614081b485cf 0x1854625854f059d) (w 0x9ca167c3410676 0x146c6438b5708ca 0xb3c3cc8755051e 0x11b4256878b0292)) (q (w 0xe6c1ca81b3089a 0x1cfc3bc833f071e 0xcec08880fd0892 0x6ce08c80190c5a) (w 0x1cf2043c145010d 0x1c8400c81b30b36 0x8c19d8341010e 0x1e2c225824c8047))) (q (q (w 0x6cc39e802308fa 0xe541cd838f0032 0x2ffc14c8c268047 0xd2423e896f03e6) (w 0x1c842b08c59010f 0x8a00cc019014e 0x9c4011c8b70222 0xb4c16140a7916e)) (q (w 0x316c05341118196 0x93615b88968367 0x2afa138c0a3014d 0x84a139c817048a) (w 0x111214cc0cd04da 0x21440bc85fd00b6 0x2f72161c1a109de 0x7e40d942cf88fa))))))) (q (q (q (q (q (q (w 0x1620d9c07700e2 0xf4a02cc48b0692 0x28c15541f98cce 0x1fe402f87e8864b) (w 0x4e609c8152865b 0xa620a9c56f0ba1 0xcde1578201050e 0xa9a19cc305136d)) (q (w 0x13cc10041838306 0xaca19dc2b1055e 0x28c45b433d819a 0xcfe4b689690512) (w 0x22da1a0c1e50085 0x5e40998135014a 0x1b405340a582ee 0x23aa09ac0f901d2))) (q (q (w 0xa040bbc88b056e 0x5dc2ed88e282f3 0xabc051842514aa 0x277400088c302f2) (w 0x5de47586150f1e 0x23ac44582b70a65 0x5e40ef817682f3 0xacc0e6805082ef)) (q (w 0x23ac2ad817682f3 0x4d609a85da82ef 0x23aa1b4c2e309c1 0xdce0bb87ed0576) (w 0x7fa1c7c06f1785 0x93c0fe433b8676 0x16cc4c543958556 0x32e41e543098612)))) (q (q (q (w 0x2ac4328894912fa 0xb421ccc6190a42 0xecc1d442d187ae 0x165c039863f05e2) (w 0xd3a039c4050c46 0x1cc1788b2f0b76 0x2b142a4407387ba 0xd0c219872513ba)) (q (w 0x14e429d86030a3e 0x37c117839b828a 0x2c342d288870b9e 0x1644272834f092e) (w 0x38c402846d0c12 0x11cc03983dd02ce 0x7bc26f8298845f 0x5141cd85e3039a))) (q (q (w 0x221c0b980df0b4a 0x8bc59784b30766 0x201423686090b22 0x1cc1ee816701c6) (w 0x2bba039c55b08e6 0x14840f588b908d6 0x84c17182b281c7 0x29a02ac1e700aa)) (q (w 0x460088015002e 0x1c440718477171d 0x1e644b7892513ba 0x2c1200ac7910f1e) (w 0x3342f140179096 0x32220b9c1450b2a 0x754218869f0bee 0x8241408805086e))))) (q (q (q (q (w 0x79c076829e83cf 0x14ea0f3c805086e 0x79a0f7c1450bb2 0xdac45041e78412) (w 0x13dc23580d7008a 0x223c514888d0a42 0x7ba022c96f0ab6 0x1ea06bc3550b26)) (q (w 0x1540fe402d805a 0x191c179880480ab 0x18f203dc46d08fe 0xcc11d41ef89de) (w 0x1112117c1cd010a 0x1034019880500ae 0x10b43e281850962 0xfd410e8c070a06))) (q (q (w 0x221c449882100f6 0x1441048623056e 0x1e643aa879112de 0x32c0ba855b0c2a) (w 0x6cc0f781250b3a 0x159c304862300a2 0x5042ee434f8cea 0x50633a8567069e)) (q (w 0x77c2228361070d 0x147c04982af0cb2 0x14e21a7c6030c02 0xd56304859d039a) (w 0xe1e038807709b1 0x8b611682330565 0x25cc0e181b70321 0x87445c8bc506d6)))) (q (q (q (w 0x29240f5818d0eae 0x208444687c51452 0x5b415b88871126 0x1441aa862303de) (w 0x1c443c8892512de 0x156c30a87990eaa 0x95405680b282db 0xcc15982010462)) (q (w 0x5b40ba40ad88ca 0x14431181ef015a 0x19d42ad834f0282 0x10e40258119000a) (w 0x224c03d8352815b 0x156c15b807b910e 0x18240be82090c46 0x5d433a80510b3a))) (q (q (w 0x17dc5d440b38ace 0xfd452481418962 0x224c446811700f6 0x18543cc8711110e) (w 0x82431182b70ab6 0x19d42ad834f06aa 0x2cc0ba8051045a 0x1ee056812302fa)) (q (w 0x1ec056c2b704b9 0x138203dc6750ab6 0x2ce2028251026e 0x9c2091c0e90661) (w 0x48c198853301f2 0x19d403d84050247 0x28c03782ec80f7 0x4de0c48c0680df)))))) (q (q (q (q (q (w 0x48203dc07b09a5 0x2ca090c40505ee 0x1c5203dc67500f6 0x280c5da825907be) (w 0x45c60384b108da 0x5b644983f50ab6 0xcc0428255165d 0x20143e284a708ca)) (q (w 0x5b40be8185031a 0x82c104809f1042 0x8241b7831d056e 0x2b40ba807b00a2) (w 0x13bc66b40ad8ab6 0x2e6c037873e82db 0x12c401981e900ae 0x63426388050f8a))) (q (q (w 0x7343aa817d030a 0xfd44468799180e 0x208423e800717ee 0xadc44b88871126) (w 0x1ec2ad805102da 0x221a056c175015a 0x156c15b816d877a 0x6460bb88d2830b)) (q (w 0x17a2056c0ad0309 0x101426e81210bba 0x2b403d81b78c46 0x6f411482b283d7) (w 0x50c2bb80a700ee 0xb8c21185270ace 0x94403681230416 0x1ec04f847109c2)))) (q (q (q (w 0xd4c46d409f815a 0x20920a1c00108fa 0x50c46588c11902 0x5b4238800b0322) (w 0x2b40f5812f013e 0xc7408f409f8ab6 0x27c26940ad89de 0x1f603e838a823f)) (q (w 0x208423e83f5026d 0x225c44388930fc6 0x11c40db855b00f2 0x10d41e7880c826f) (w 0x238c2ee85db05a6 0x23a43f688ed1632 0x156c03681371186 0x1ec04f811f036e))) (q (q (w 0x34c214801e80f7 0x27e2d48392803f 0x24a44ee84f50c6d 0x301c3c8878f06f2) (w 0x10ac5f084b10c2a 0xc8c23e89e913de 0x2dc19740d3860a 0x203c36a836105ca)) (q (w 0x17dc2118541088a 0x48c10a82e30a4e 0x141425884e104a2 0x24a44ee87551676) (w 0x1e641f883eb0e02 0x301c3cd87910f1e 0x142e186150b7a 0x34c23e804b0232))))) (q (q (q (q (w 0x404e80b3025e 0xff205bc07b056e 0x156c05b8119056e 0xa7c1a1831e816f) (w 0x34e0a285d904ae 0x10cc16980cb0261 0x25bc1a1803517fe 0x2dc03c411f88fa)) (q (w 0x4c615b80b2816f 0x149c450827d0a59 0x48c17181df0bee 0x9440058533118a) (w 0x29a091c13509c2 0x9b402a82b300ee 0x51407a85270506 0x1562ec8423050a))) (q (q (w 0x27743aa82b70245 0x233c30a878f0f32 0x48e05b855b0262 0x4d414083d91189) (w 0x4c630a878f056e 0x2dc2ad81231182 0xd8433f40b780f2 0x38c1cf85e1165e)) (q (w 0x1cc514888d163e 0x170c316866707ba 0x156c0b6888300f6 0x27743c8892512de) (w 0x2fdc3cc87110f1e 0x5e2039c0b7110e 0xfdc3e281c508ca 0x22340a2847d180e)))) (q (q (q (w 0x156c5fb8791010e 0x47c17f823a81c7 0x16540e6853b006a 0x5f40288145019a) (w 0x1ec043888d01c6 0x225c5fb87910ab6 0xd605b888700e6 0x32c01c81d10941)) (q (w 0x108c02a80d3100a 0x16f444681450bb2 0x1e442ad807b006a 0x1cc44b888717ee) (w 0x4440694035816e 0x114269847d0bba 0x225c23e80350fc6 0x1e644ee871100e6))) (q (q (w 0x156c5fb87910f1e 0xd603d80b7110e 0xb8c19485271019 0x4d4270825111c6) (w 0x1e40ba80b3025e 0xd601a88c31116 0xadc02ac44b0a29 0x1e2039c4d3006a)) (q (w 0xd42af809d0896 0x21e22587e280f7 0x176a05bc669036d 0x2234402806d086a) (w 0x2dc44b8b19079e 0x21e449855b010e 0x225c58c85dd1119 0x224c04382d3016e)))))))) (q (q (q (q (q (q (q (w 0x1cc01a807b0a2a 0x1e4225803480e7 0x2de0398887010f 0x231452a81df0a65) (w 0x27744438079026a 0x221c15b86150f1e 0x156c03980b71182 0x2de050801080e7)) (q (w 0x1e4460855b0261 0xd203dc07b010e 0xeda02ac07b00aa 0x112043c5150572) (w 0xf3c24582d30bba 0x156c15c82e303ce 0x1c443c789dd0f22 0x225c1018bf70f32))) (q (q (w 0x145402a87e3010e 0xd4039807b110e 0x13641c38b52806b 0x1562ca8712808b) (w 0x442728499002d 0x199c1ee81f90b8a 0x1ce2ce822e802f 0x85a03dc2e30679)) (q (w 0x11f44b78929132e 0x34e12782ec810f 0x95411d83b50811 0x2f2071c085017a) (w 0x4460d180850066 0x1ae208fc38f0cdd 0x48e104831b182e 0xab433280a90741)))) (q (q (q (w 0x48e2ff80a98246 0x1b7a056c6750159 0x4be4cf850f0972 0x2ffc59d83ab0471) (w 0xb84494847d059e 0x4d622480348263 0x4de080848f1705 0x2ca09ac13500f1)) (q (w 0xd422487e30572 0x104c09b40b3826a 0x121440282350502 0x1e640c487551456) (w 0x225c0568bfd1042 0x11243f180b30cea 0x4d44458893006a 0xd422487e2815b))) (q (q (w 0x2cc0c481168167 0x222c05684b116a2 0xd4223864b026a 0x2ce09182ac815b) (w 0x134a091c2b71009 0x111209ac0350892 0x104c20c83310b46 0x4de01a813500da)) (q (w 0x8aa011c0fb0045 0x35c29184a90cb6 0x13940088419015a 0x4d4209813709d6) (w 0xb8453e40ad806a 0x130c50a882081af 0x2b408b8899112e 0x224a08bc2b709f2))))) (q (q (q (q (w 0x45c15b88870216 0x9e013894e8217 0xf6a08bc47f0245 0x202411f82650fe6) (w 0x45c096888715aa 0x24f44ee8961097e 0x1e5c3c2814d0f1e 0xfd46038bf50c2a)) (q (w 0x12c401f80b0825b 0x37c33c83cd02c6 0x232c488881508fe 0x1e444b7841f072e) (w 0x1e140a687990eaa 0x4b405686150f2e 0x14085845b015a 0xdc40518ca88217))) (q (q (w 0xe1c0268382825b 0x2b44b0404d80c2 0xfd42d38026826b 0x7c013c7970f0a) (w 0xf0c23e847b16c6 0x1e64388845d0962 0x1e5c3c2814d026a 0x2fd41fa8c070c2a)) (q (w 0x224a09bc005073a 0x4409b8143856e 0x4b400c410b8216 0xae4085413781e6) (w 0x18541cf80268217 0x301c00f847d0962 0xe7c25a838b07ea 0x1e643888bf5097e)))) (q (q (q (w 0x1e140a680050c2a 0x42c09a86150f2e 0xae40a182b7110e 0x4409b8124804f) (w 0x208444b8a1505b2 0x1db423e846d0962 0x14bc446410b8986 0x22c11d81bf039a)) (q (w 0x94c179808d019a 0x208444b810b0b2e 0x1db425886150f22 0xadc02684c308fa) (w 0x1c44002838b003e 0x1e643aa850f1642 0x301c25f84b10c2a 0x39c09f405d80ba))) (q (q (w 0x444596826f0426 0x20843e28465038a 0xadc045c14916ae 0x130c02e83f707d2) (w 0x17609a802708c2 0x1bc19b814503b9 0x494073801904f6 0x1be0e281ad08ca)) (q (w 0x71405e8083010a 0xfa43e28465035a 0x18543cc87550a12 0x14241fb82b70fc6) (w 0x1e643aa802700ba 0x2dc05d405d8c2a 0x17602e839c811b 0x2360d18c510119)))))) (q (q (q (q (q (w 0x23202ec2b900b9 0x201205bc465038a 0x45c285410b88fe 0x44630a87990eaa) (w 0x2ec20680a10161 0x289423281c5034e 0x25bc40287c51042 0x1f8c26184b10f22)) (q (w 0x13ec13b803f056e 0x2e8408883e907ee 0x143c3c8896f000a 0x12fc30a87990eaa) (w 0x12c013805d026a 0x19e409140278872 0x18543cc8755004e 0x9e1ce82b900ba))) (q (q (w 0x314404684010021 0xa240224011838a 0x62022c275055a 0x39c0798163007e) (w 0x224444940198196 0x13f43c7893d13ba 0xe1a02ec615004e 0x172046c15b0266)) (q (w 0x1ba02ec135056e 0x1143e28a9703d2 0x5f40568821031a 0x16bc4918aa480df) (w 0x1141bd83050632 0xcd41be40a1912e 0x11400f8429060a 0x140be806f0142)))) (q (q (q (w 0x1e3c49e879112de 0x4d430a87990e22 0x13f4280846d056e 0x17423d847d004e) (w 0x1760268124803f 0x2860be84b109fe 0x224c03781610115 0x140c1f483f707ea)) (q (w 0x10e402580190142 0xf34388879112de 0x4d430a87990eaa 0x1f8c15b8027003e) (w 0x49200cc2b9056e 0x11940428033023e 0x67c41287c90b42 0x114443817d031e))) (q (q (w 0x6401387e902fa 0x66444c40198572 0xe0a00fc0ad1036 0x103422283610a96) (w 0x32c4ed842d02c6 0x27743c8896f00ba 0x18543cc87110f1e 0x12c40be84f908b2)) (q (w 0x7c27e84ff097e 0x6421c804b004e 0x41c19c892280df 0x2f40658031085a) (w 0x224c0e28465024a 0x24f43c8896f0f8a 0xfd41fb83e90f1e 0x1d540be810b0a06))))) (q (q (q (q (w 0xadc03786150f32 0x1f8c0138019003e 0x640138a57056e 0x20240cc8886803f) (w 0x156c0138019003e 0x2ac418789aa8033 0x2a42cf81ba803f 0x188c15685f906ee)) (q (w 0x6b4071402780a2 0x99c29787d3037e 0x258c3a7806104be 0x13e426084b913fe) (w 0xc60c7834907ea 0x39c0a383910811 0x57c0ae80bd04aa 0x1f4c0d6808508ca))) (q (q (w 0x1be105825f04ce 0x1bfc0e183111491 0x1bf44b7852f13fa 0xfd4018832f0df6) (w 0xfca018c18f0692 0x1e0452485090282 0x22e1fa870b0e9e 0x1fdc01882930a5d)) (q (w 0xa5c45c4031856a 0x1bc04589250062 0x1fdc1a48833031e 0x9c47b8305063a) (w 0x188c02882fb0a8a 0xad423d846d09f2 0x10e40258915121a 0x9a018c47d1226)))) (q (q (q (w 0xd1a013c05105f6 0x4b4371406f897e 0x129c1df8b2b0f62 0xc6418982f308a6) (w 0x22e50a81a1008a 0xc2c4ad806f07c5 0x1240c782dd05aa 0x19cc04588330986)) (q (w 0x13e423683f50fee 0x10e4025847b08de 0xad400280310c96 0xc5c0524031921a) (w 0x42037c083010a 0x285400840838346 0x63c3e9883308ca 0x112050c17d033e))) (q (q (w 0x296182830b137e 0x12fc1f585b112b5 0x1d62ff80748153 0x28c371808d0249) (w 0xbcc2cc8075055e 0x68402283190b42 0x16440398b9480eb 0x14ba039c8f70876)) (q (w 0xfdc3e98073052a 0x7c11e895b0f66 0xb7416a8c9f1562 0x130c02482d30526) (w 0x2a45b180751066 0x240415a87f7014a 0xc400b8915116a 0x7e236846f08f6))))))) (q (q (q (q (q (q (w 0x1ce0ce80a10fed 0x1f4a00fc031003e 0xc61f483f7016e 0x20cc0548ca10091) (w 0xad43fb8075014a 0x11b403988b51202 0xd52046c017122a 0x16443238b950bf6)) (q (w 0x155417988f70876 0x153c236808d047a 0x156400f408d803e 0xa4200fc08d121a) (w 0x7c046c8cd0892 0x205c23f808c803f 0x10e45e9401f803e 0x244c23e808c8143))) (q (q (w 0xd541a0401f803e 0x24da046c0930562 0x112c47540938bce 0x225a00fc291003e) (w 0x2c6443888b08fa 0x2d602d84830169 0x1a200fc01f1129 0x30dc0aa40698696)) (q (w 0x1ad41f883f70d9a 0x1eb450684b5097e 0xba44f88619038e 0x24f4049842c816f) (w 0x1d3419380df12de 0x142c3d188cd0e9e 0x46400f843917a6 0xfd42d3819905de)))) (q (q (q (w 0x85406740938ab2 0x14414d8bb90d9a 0x10b42f785eb0822 0x27741a4834b068a) (w 0x37c4ba868f12de 0x23343ac874f0e9a 0x7c21c8bd30a16 0xbbc08c88b51202)) (q (w 0x24541fa82df0332 0x243444a88170126 0x112c177409391d6 0x46405040938126) (w 0x239c5ae40a185de 0x12543b0874f07e2 0x704395896f12ea 0x14c461383490aaa))) (q (q (w 0x1dc131835a817b 0x3340e682b30a76 0x51404683190b42 0x2f447b40cf8b22) (w 0x170c45a862d019e 0x2da05ec915119a 0xf940eb821f004a 0xf9c41980bd1226)) (q (w 0xb7c45a8901122a 0x2de46680df0332 0xacc1d984650815 0x5140b38173039a) (w 0x11a2071c667019a 0x4ac1d78b4107d6 0x1d840a7815516ba 0x1cbc39586b50e1e))))) (q (q (q (q (w 0x23dc61383490aaa 0xf745ad883301c6 0x170c45a862d0cce 0x38e028821511d6) (w 0x53c34b84630d99 0xfdc01286b50102 0x2fec1f083f107d6 0x244c0f683e503ae)) (q (w 0x2404028821501c6 0x37c0cc82df116a 0x23ac05080b7119a 0xbbc40b8093112a) (w 0x96177844b003e 0x4cc222805b1335 0xe1c092405b8842 0x4b402d86e30103))) (q (q (w 0x22c2538b931656 0x68402283190626 0x289a022c2ef004a 0x11448982e10a2e) (w 0x94177801f014a 0x22543398915121a 0x63c26181b0808b 0x22c02288328117)) (q (w 0xfd400f8915112a 0x1b8a022c8eb121a 0x22e48080cb0482 0x7c1e184eb00ba) (w 0xbbc22488cd004a 0x1d444fe874f12de 0x130404b809e80bb 0x130404f409387ea)))) (q (q (q (w 0x25bc535808b0122 0x7c3a7874d00ba 0x24341fa8559004a 0x49422488cd11d6) (w 0xb0a02ec2ef08ca 0x24601282ef063a 0x14c44ba83450b1d 0x327c14982950eea)) (q (w 0x150c3ac870114f6 0x1e142ac8c4f0b56 0x25e1fa850b0ea6 0x2cc01384eb1725) (w 0x6b4019805c804f 0x9a02ec2ef004a 0x7c4898097060a 0x23ac48680251202))) (q (q (w 0x174a013c051042a 0x9c1708b3b030e 0x313c2a180930b56 0x1e14028805d0fa6) (w 0x1d3c3a687531252 0x7c224850b119a 0xfd42ac82ef116a 0x244419818f121a)) (q (w 0x9e44a88eb008a 0x1165f689590799 0x13b409285550099 0x33c5c980cb11ee) (w 0x1d444fe8075017a 0x1cc50a80310a16 0x6842248895003e 0xe1a018c2ef004a)))))) (q (q (q (q (q (w 0x22c258812500b6 0x29449e8981123a 0x289c02287a10f4e 0xc448982e10c32) (w 0x2254012801f0342 0xbbc22488cd122a 0x16cc1dc89aa8063 0xb5405485e70e9e)) (q (w 0x2c74282835905ba 0x130c024830b082a 0xc44194045831e 0x7c22488cd008a) (w 0x22541778901116a 0x129c3d84031922a 0xf743338a15177a 0x19fc1c780b4808b))) (q (q (w 0x13c14c801100de 0x14fc043401189de 0x443e9828f0e9e 0xe1c022891305c2) (w 0x684277804f00b6 0xc444a8025003e 0x461778449119a 0xf5200bc0171225)) (q (w 0x2542da83650982 0xffc51781310582 0x1d342f3861b12de 0xa3c506892b0e9e) (w 0x116170818f07ee 0x314433f82550f61 0x11940d68057010a 0x85406680450fa6)))) (q (q (q (w 0x44419801700a2 0x170c01288b5003e 0x11244668031112a 0x112c475802705de) (w 0x271c0a5401185de 0x141a00bc3490866 0x7e30c836d0996 0x133c21f89f91959)) (q (w 0x6e41034025881e 0x192449e86d3123a 0x17144aa4027898a 0x8e07580228063) (w 0x119405d81250136 0x97c3e983e9034e 0x1d34197813d0a12 0x245425d8ca30df2))) (q (q (w 0x153c04688f6808b 0x77c4ee8ab314aa 0x8c09240498562 0x4f43e981a708ca) (w 0xac405180490e9a 0x23344898045060a 0xf9c0b881c71066 0x12ec44a819905be)) (q (w 0xbbc00888dd122a 0x68407780808047 0x6b4017404581ee 0x1d3409e802f8fa6) (w 0x3dc022883303c6 0x22541b381c9119a 0x4446e89150976 0x8e011881705de))))) (q (q (q (q (w 0x28c406685d50565 0x17fc0288cd714c6 0xc741568289050e 0xf2024c96903ca) (w 0x22446680fb06ae 0x12425883070486 0x1440ef80770396 0xbbc01ec969067e)) (q (w 0xb7c00888dd0046 0x45408d4049912a 0xd740638a01082e 0x22d41b389190956) (w 0x19241fa88dd097a 0x1d444fe84cd009b 0x24341fa8c150e9a 0x225402488330332))) (q (q (w 0x25da027c01111ba 0x15e0cc8485041a 0x16e33382f900a1 0xb1c2dc828b1215) (w 0x269c333805b06a2 0xa9c46680571226 0x664011804f06ce 0x22540248833097a)) (q (w 0x132024c01111ba 0x30543a6875113fa 0x114026c833031e 0x205c46e889509ce) (w 0x133448683f50092 0x132027c01105de 0x13c48982e1007a 0x225401182ef099a)))) (q (q (q (w 0x24341fa801111ba 0x13e2328082809b 0x109c4d384a50061 0x153c0ef81e08063) (w 0x22e202bc2b305da 0x23dc0728555069a 0x4640df81cd0536 0x15541f7405b85de)) (q (w 0x6cc1bf8a010686 0x15ec02d805700c2 0x3342f785e70c6a 0x19244fe8051087a) (w 0x45434789251252 0x1d3c3a687510226 0xfdc61a89570eb2 0xc448982e1084e))) (q (q (w 0x8c0268367112a 0x205c0228833097a 0x4446e82ef0092 0x12440b80f7005e) (w 0xf24419402f85de 0x103c01182ef007a 0x233422f82e108fa 0x225400888dd005e)) (q (w 0xc7401d804e805f 0x67c0c787d31066 0x12440b804d005e 0x8e44a802305de) (w 0x8c475844d1199 0xfec5ee402f85de 0x27743d584cd0542 0x186c30e872513a6))))))))) (q (q (q (q (q (q (q (q (w 0x122c0fa87950bca 0x2254207890d116a 0x4446e802f08be 0x169c0d585368063) (w 0xbb42a780330fa6 0x144a01dc1cd03fe 0xec47b8b391466 0x28c15883050b42)) (q (w 0xb8409280370dc6 0x6bc00888dd08be 0xbbc0b0802311d6 0x184232850c8077) (w 0xbbc00888dd0076 0x20cc26780d88077 0x4446e89150076 0xfe410c842e8077))) (q (q (w 0xcc11387d30686 0x237420781cd05da 0xd242be82a88067 0x17e4301803311ee) (w 0x32c37180a3055e 0x14446e845f024a 0x1bf41b38a048067 0x62c1fc830514f6)) (q (w 0x119414487d3055a 0xb840198061070e 0x6bc00888dd08be 0xec177802311d6) (w 0xec266825b1066 0xbc44a8031102e 0x2434177802311d6 0x8c22688ea805f)))) (q (q (q (w 0x308447b403185de 0xbb40df81cd0067 0x28c15885a1019a 0xdc40b81250dc6) (w 0x5ec0fa883313ae 0x103c44a80230c32 0xd9c01888cd08be 0x4446e82ef005e)) (q (w 0x5140df8032806f 0x1b8c051833b05da 0x205c0d781250196 0x14441980cd0306) (w 0xdc48a866b03b6 0xbc177802311d6 0xc4466840f112a 0x2952019c01111ba))) (q (q (w 0x23dc1a485550eca 0xab40ef85a1046e 0x17dc30089e10366 0x205c09986e30192) (w 0x5ec0fa883313ae 0x103c44a80230c32 0x18401888cd08be 0xe1c1b3828900e2)) (q (w 0x4446e82ef0066 0xee1c68054806f 0x1c5c10281810f61 0x1b8c09d803b06be) (w 0x3340f88183102e 0x1440d982af1066 0xdc48a866b03b6 0xe1c03880770512))))) (q (q (q (q (w 0xc446684e70066 0x23ac00888dd112a 0x4601782ef0046 0x42011c0630701) (w 0x36c2a4402f856e 0x79415540318a8e 0xde1f6807c8067 0xee46980ad11dd)) (q (w 0xfc42408ae906f9 0x1262698010807b 0x13647d80ad11a9 0x2342006c0350019) (w 0x161c5ae404f806a 0x117c19640558172 0x16e2eb801080af 0x18423282e70f89))) (q (q (w 0x1f1202ec0490022 0x208425e8c350be6 0x11602480f7008a 0x246463b85e5093d) (w 0x121401e89ef0c6e 0x174022880501ae 0x12408c888f000a 0x19243c8892906ce)) (q (w 0x1d54388878f13ba 0xf600886150f32 0x156c01e844d0321 0x93401780110092) (w 0xbe02d801100be 0xbe01781850021 0x6201ec55b0835 0xbc02480110892)))) (q (q (q (w 0xab40f283208033 0xa242108c5b0272 0x642258174808b 0x4601780490022) (w 0x176c0d280f1014d 0x66008828100da 0x9aa017c48d0e69 0x28c0fe81ff049e)) (q (w 0x16e00884708093 0xbd202ec6db04d1 0x4415240618022 0x1ce00881d480df) (w 0xa8a03ac0110455 0x4414f407d8022 0x20e00881008103 0x3c2042c01101d1))) (q (q (w 0x4407c40898022 0x23600881028117 0x1012048c0110579 0x4420940938022) (w 0x25e0088422812b 0x110204dc0110501 0x44233409f8022 0x296008848e8143)) (q (w 0x942054c01105e1 0x442a640b38022 0x2de0088568816b 0x15b205cc01103b1) (w 0x4434840bb8022 0x31e0088570817b 0x15d2064c0110745 0x442bb40cf8022)))))) (q (q (q (q (q (w 0x366008857881af 0x16da06fc0110b15 0x442de40e38022 0x39e00885be81cb) (w 0x135a074c0110a65 0x4402040eb8022 0x3be00885268083 0x14d2078c0110b99)) (q (w 0x441d240f38022 0x3e6008833081ef 0x2dca07dc01102b1 0x4419441018022) (w 0x41e00882788207 0x3b2001c0110005 0x442c040ed8022 0x3d600880f48217))) (q (q (w 0x10d207ec01101f9 0x4407f41118022 0x26008800881ff 0x15ba089c0110bb1) (w 0x4400541158022 0x45e00882e28017 0x177208dc0110509 0x442ed411f8022)) (q (w 0x4b600881b48247 0x482098c0110379 0x4403d41218022 0x4ce008836880f7) (w 0x54a036c01100d9 0x3fc05340118022 0x277417e8bc6826b 0x4de3c8878f12de)))) (q (q (q (w 0x1bba09cc01908a1 0x132423b84110256 0x139c107413b8c3e 0x13e02788cc827b) (w 0x238201dc03b11d5 0xea09fc8dd006a 0xaba01dc7ed02ee 0x41c0a0c0a903ca)) (q (w 0xe520a1c11f0136 0x51e0a280a903ca 0x44c04d890d1226 0x50e0a182bb023e) (w 0x25c071811b014d 0x5fc3fb40e38226 0x52e03680e30237 0x1d20a6c01909a1))) (q (q (w 0x5340a54153860a 0x55615d814a829b 0x19c441981730085 0x794316864b062a) (w 0x47c0898145072a 0x22021c8eb0136 0x13540b281270326 0xe9c23187190086)) (q (w 0x2e9c0a783e9078e 0x1aac3a786b50ac6 0x11f404383e507c2 0xb4c45a88eb102e) (w 0x52c00581230196 0x12c0aa8143029a 0xe540f280a10872 0x47c04d8113028a))))) (q (q (q (q (w 0x84a004c155121a 0x10cc1a181950bbe 0xb4c51387a71302 0x205c24581230196) (w 0x5141ca81e50142 0x10e08f809b0226 0x5cc03d84070059 0x10c48a866b0406)) (q (w 0x1b4004890d028a 0x52c08c81430246 0x4e2004c155029a 0xb60a580090232) (w 0x26c06c80ed014d 0x2a7c41940438246 0x1a4c48c85fb02ca 0x1924335814f0072))) (q (q (w 0x1cbc39289150d6a 0x924245819b04fe 0x103c0a280490086 0x6404b88dd121a) (w 0x32c08f82d30226 0xb40a1800b0246 0x52c0a681550012 0x2400c88868013)) (q (w 0x224c0a38896805b 0x2408f81130136 0x22542ad83ce8073 0x38c02187e3100a) (w 0x2408f82d300da 0x2a2004c039005a 0x554489802d8166 0x179c25b4039823e)))) (q (q (q (w 0x1264b789291522 0x1e8449e89b11321 0xda03dc09b144e 0x474084806900fe) (w 0xcbc13086d10326 0xab40288305042a 0x49c2ac800b0136 0x1ad40a782730252)) (q (w 0xf8437d86ab0e16 0x25b441983e50092 0x205c245807b122a 0xe40a582bb116a) (w 0x12c0718043029a 0xb4c04d843900da 0x2409180cb023e 0x34c19240378016))) (q (q (w 0x26c07180710146 0x442034c11f0226 0x92441980a101c2 0x26c00c8225004a) (w 0x242e1811f0246 0xdc46e8039029a 0x960aa80690fee 0x33c08887290649)) (q (w 0x242e181230136 0x960aa8025122a 0x77c19785c71935 0x84415682af060a) (w 0x18dc31d82a10b06 0x1d9c3d581cf1676 0x122c02489d30df6 0x1fdc01282490336))))))) (q (q (q (q (q (q (w 0x55445a88dd00d2 0x47c169809b0032 0xdc00581230196 0x960a680390012) (w 0x225c44a8511079d 0x221c40280b30152 0x1b407180430fc6 0x170c08f82d30032)) (q (w 0x2252004c0250012 0x3409e4019806a 0x9fc40b400d841e 0xde06580f5004b) (w 0x29a012c2450049 0xe604a80f70192 0x1b4021c131014d 0x84c16282cd01ae))) (q (q (w 0x12603a80b3152e 0x29a034c0790c96 0x3e403dc089011a 0xc0203fc09500da) (w 0x3bc46780470442 0x2cc08b81211152 0x192c03a85a10012 0x1a6034807f00f2)) (q (w 0x254046811500dd 0x29c04480f880df 0x233404a806d00de 0xe2034c09b00d2) (w 0xac40f280a30152 0xe604d81210b42 0x1a4044c09d11b9 0x1a403f88c280d3)))) (q (q (q (w 0x25e03f888680d3 0x224444406980d2 0x33e3608100813b 0x33a05bc2d3016d) (w 0x7cc3ae86830a52 0x3740688065124a 0xa3c1c28a390e9e 0xd240cc847f07ee)) (q (w 0x29c1f48ada80cb 0x32c042808b0666 0x71423281a7024a 0xb2c05080428117) (w 0x1d405980f50006 0x10e036864b00f2 0x20416681170425 0x4c4053808501ae))) (q (q (w 0x41c0238300810b 0x156c04282d30152 0x10c03c80750166 0x24213864b00da) (w 0x29c03985a08087 0x1b404d80b5055a 0x1a415d8042808f 0x203408181068087)) (q (w 0x1b404280a10152 0x1fb4059807511c6 0x27c05340738012 0xaec039409f81e2) (w 0x41a021c0690086 0x1b404280a901ca 0x1f8c0598075111a 0x92c07d40b58012))))) (q (q (q (q (w 0x2e745db892d1636 0x2c444b81890986 0x524023809f1042 0x2c6036888b084e) (w 0x32e004851d1805 0x2d3c1e78389026d 0x185460388970f22 0x168428e82150242)) (q (w 0x208407482ad03be 0x11fc06584c3096a 0x2d40588a57100a 0x10c44688831116) (w 0x10e004809b00d2 0x1c3e9808b1219 0x205c083832100ca 0x2a416283490aaa))) (q (q (w 0x225403680850142 0x2cc03a88f7116a 0x19632580090fee 0xc2c261847d1635) (w 0x11c04f88331226 0x172045c06d0016 0xcbc1848b9f015e 0x283437d87b3074e)) (q (w 0x1864172808707ca 0x8540908913000e 0x130c41982ad0b42 0x91423f815316aa) (w 0x19408c808b102e 0x22d447b88eb0016 0x26c0258043112a 0x1e04e800900d2)))) (q (q (q (w 0x29c04681150101 0x3b409a404381ee 0x196172845480bb 0x1ea034c0c3144d) (w 0x1a22043c2af0146 0x122c034408b816e 0x1bb4048406985ca 0xf1401e878e811b)) (q (w 0x41c004805f08be 0x2334016812c807b 0x41c22f803d0fee 0xc14010403d800e) (w 0x8625d81e50562 0xb2415880df04e1 0x8410980c70082 0x3f4008812d014a))) (q (q (w 0x17c2008c09b012a 0x1d3c2d98589017a 0x24b458d8b910182 0x11f40a881fb176e) (w 0x148400888cd081e 0x1fdc48086190976 0x2444a800b11ee 0x46003803d1432)) (q (w 0x115a010c1e5167d 0x10a01ec4390232 0x1060f280a30152 0x46008803d000d) (w 0xf604d8041055d 0x10644a805f112d 0x2232021c0570fed 0xdcc00340578576)))))) (q (q (q (q (q (w 0x1e008888b0022 0x26c04a808701d5 0x21e22580068023 0x235404380791119) (w 0x27e00488f70012 0x157c462844d0fdd 0x27e004809f000e 0x28e04d8021018d)) (q (w 0x15e0048057013d 0x15204fc00911ee 0x39c5d140558aa6 0x48406480a70842) (w 0x24049809b00da 0x17402280a68127 0x2cc050404580da 0x11408a80ff0102))) (q (q (w 0x2fc3fb40458c96 0x1263258049014b 0x28a44d084890029 0x18543c8896f1106) (w 0x56004809f012e 0x13dc59e82eb0731 0x24f400a848b079e 0x1e3c494813b13ba)) (q (w 0x25c44186150f22 0xaec04f8821100a 0xb4049404b8096 0x18da057c913005b) (w 0x2334172848b0186 0x186440b889500fe 0x114024804b015e 0x13dc1464045813e)))) (q (q (q (w 0x1e4409b83d112de 0xc1400a8615159e 0x1d440280d503be 0x26c0238097055e) (w 0x1e40bf888f1106 0x112c0b0809f09f2 0x1a440b4015800e 0x111c02380af119a)) (q (w 0x112c00a87f7112a 0x274003809f008a 0x1162aa809e802b 0x21c46d4015802a) (w 0xaec4494047802a 0x243400a80470fea 0x9d40854015802a 0x48405485a100fa))) (q (q (w 0x8404d820f0176 0x1c22685148043 0x122c03240478872 0x157c02088868093) (w 0x2040ab805c8097 0x1d42d0811700c2 0xbe2c3802e80c3 0x19629081f70731)) (q (w 0x42024c0490491 0x78c3c740118c96 0x8446688251896 0x5421c809f08be) (w 0xd9c56288a080d3 0x18543c789dd0136 0x157c4548015013e 0x22a043c009002a))))) (q (q (q (q (w 0x5ec3d9836313a2 0x1441980451606 0x103c04f83491202 0x29a40244005802a) (w 0x49403b8071014e 0xdc00281a90006 0x24446686eb081e 0x2940348619010e)) (q (w 0x1c00a8439013e 0x18441940038022 0x117c20780250446 0xc08c82bb119a) (w 0xe04d80150022 0x5400180470149 0x9c02a8ab0800b 0xc34492892903ee))) (q (q (w 0x124c56787910f1e 0x186429085530c2a 0x133c4478883013e 0x1ec24e4025802a) (w 0x1a14015846d007e 0xb6c3e78b3d0ae6 0xe041c180650716 0x65c64c8bbf00d6)) (q (w 0x109c290836700c6 0x19244928561012a 0x1c443c7893d13ba 0x1e44494802f0f32) (w 0x201404f80151896 0x223c01288210146 0x1444a80031106 0x145400180150082)))) (q (q (q (w 0xe00180150872 0x24342af844d1195 0x1e40018015000e 0xc4498003121a) (w 0x1c225811a8007 0xcac32640058112 0x2ba00ac0031346 0x1415d88dd0576)) (q (w 0x54c00a88f6804b 0x74a013c0090576 0xc8c0018015064e 0x9c0124015802a) (w 0x9644a8005800a 0x9e002802d112d 0x9c0018b191119 0x940048005012e))) (q (q (w 0x86a002c0051112 0x17c01083b1099e 0xc2af81070086 0x12c15d80050872) (w 0x20c4024021800a 0x9604d809500fa 0x142af844d1189 0x9e0048079000e)) (q (w 0x9a003c44d000d 0x9200ac021002a 0x2ce4169888f053a 0x2cdc30a87911252) (w 0x18b400180570aba 0x5600480150042 0x148406282bf0061 0x277449288c70b4e)))))))) (q (q (q (q (q (w 0xa43c889291672 0x15f430c87970f0a 0x18543c7893d118a 0x170c00a88ad0042) (w 0x24002855f0006 0x15fc05580da802b 0x5bc0958129048e 0xdb435d878502d6)) (q (w 0xeec04787bb0f6e 0xc2ac85a70e46 0x2c47b88b51202 0xc2c26780f3102e) (w 0x1c021810f112a 0x117c46680391066 0x2400280151226 0xc0c16b8894800f))) (q (q (w 0x24042678375151e 0x7c2be8619116a 0x23dc2a88007000a 0x860048003002a) (w 0x8543d982610209 0x264432689a3112a 0x20cc03a83050b42 0x240400f85510042)) (q (w 0x23dc0018007116a 0x1400a8011119a 0x2b43fd40038012 0x24a002c0030fd6) (w 0x26c01e800d0282 0x1ca003c003020e 0x13c09f844b01ca 0x1c026800500fe)))) (q (q (q (w 0x299a002c0090006 0x3e2003c0a70172 0x3604a817f01fa 0x13c01a81690001) (w 0xc0048005001a 0x26c18d80328003 0x25403d8006800b 0x615d8000800f)) (q (w 0x1bc0638157000d 0x24a003c0050136 0x4bc046400d8152 0x11f41a486890e9e) (w 0x112c042803b05a6 0x240400587f700ea 0x1c02788f7116a 0x16c419806d0a46))) (q (q (w 0x2454002800d1226 0x4600480030002 0x5600181331229 0x7e02e80a10101) (w 0x19ac06682d10025 0x15ec48684db1912 0x155402c801708b2 0x23dc05380510842)) (q (w 0xb940088119048a 0x5400f88170916 0x4fc006891300da 0x2454003804f000a) (w 0x2400185230002 0x43403380528027 0x1b3433b809906ca 0x4a435e86bf0da2))))) (q (q (q (q (w 0x9cc0a78101024e 0x1cac2c386b50ec2 0x268402c872f0e4a 0x77c10a85550692) (w 0x240400580e900a2 0x20cc47b8521116a 0x4408c824500b6 0x7c40b848b05ca)) (q (w 0x34489806d002a 0x1c0278005027e 0x6c2918001122a 0x2e00480030026) (w 0x122c52a8aad145d 0x77c08b80ef102e 0x1447b80e900a2 0x1c027840f08be))) (q (q (w 0x2400189150a46 0x36000800b0fee 0xcfc419810f0039 0x1c027800d11ee) (w 0x2c2918001122a 0x8a008c0090006 0x1c3c2aa83670692 0x205c0cd87250e56)) (q (w 0x440078115003e 0x1c027800b001a 0x23dc48a8521000a 0xc2918001116a) (w 0xc44c80018012 0x13c2918006800b 0xe0018009000a 0x1400184270031)))) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h20 h28 h36 h44 h51 h58 h59 h64 h75 h81 h91 h96 h108 h115 h123 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3943 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u92 92),Z2047,(R u121 Z2942 121)⟩,⟨⟨(R Z270 u5 5),Z4049,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 (R u91 Z1265 91) 121),Z2343,Z3323⟩,⟨⟨Z504,(R Z4156 u124 124),Z504,Z504⟩,(R Z1550 u96 96),Z2450,Z3619⟩,⟨Z779,(R (R u36 Z1842 36) u44 44),Z2766,Z3827⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3966 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨⟨Z335,Z4084,Z335,Z335⟩,(R Z1336 u92 92),Z2371,Z3424⟩,⟨(R u108 Z606 108),(R Z1603 u96 96),(R u57 (R u51 Z2490 51) 57),Z3680⟩,⟨Z804,(R u37 Z1906 37),Z2802,Z3873⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3995,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1131 21),(R (R Z2194 u44 44) u59 59),Z3206⟩,⟨⟨(R u1 Z408 1),Z4114,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1458 21),Z2391,Z3495⟩,⟨Z657,(R u101 (R u65 Z1704 65) 101),Z2593,Z3742⟩,⟨Z901,Z1957,(R Z2858 u115 115),Z3897⟩⟩,⟨⟨⟨Z141,(R Z4030 u20 20),Z141,Z141⟩,Z1191,(R u37 Z2290 37),(R Z3260 u123 123)⟩,⟨⟨Z479,Z4132,Z479,Z479⟩,Z1513,Z2417,Z3563⟩,⟨Z724,Z1765,(R u36 Z2661 36),Z3780⟩,⟨(R u51 Z955 51),(R u101 Z1997 101),Z2910,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3950,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1060 85),(R Z2058 u100 100),(R u121 Z2977 121)⟩,⟨⟨Z292,(R Z4069 u96 96),Z292,Z292⟩,(R u121 (R u91 Z1277 91) 121),Z2347,Z3331⟩,⟨⟨Z513,Z4160,Z513,Z513⟩,Z1562,(R (R Z2460 u44 44) u64 64),Z3652⟩,⟨Z784,(R u37 Z1882 37),Z2771,Z3833⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3972,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),Z2135,(R u121 Z3143 121)⟩,⟨⟨Z346,Z4088,Z346,Z346⟩,(R Z1340 u92 92),Z2376,Z3432⟩,⟨Z621,(R u28 Z1612 28),Z2548,Z3710⟩,⟨Z810,(R u37 Z1910 37),(R u51 Z2812 51),Z3877⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4011 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1142 21),(R u108 Z2253 108),Z3210⟩,⟨⟨(R Z455 u75 75),Z4119,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u85 Z1481 85),Z2398,Z3505⟩,⟨Z671,(R u36 Z1726 36),(R (R u51 Z2616 51) u59 59),Z3753⟩,⟨Z920,(R u37 Z1961 37),Z2875,Z3907⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4035 u96 96),(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1205 u20 20),(R u101 Z2311 101),Z3293⟩,⟨⟨Z488,Z4137,Z488,Z488⟩,Z1519,Z2424,Z3570⟩,⟨Z745,(R u36 Z1774 36),Z2700,Z3787⟩,⟨(R u91 Z970 91),Z2011,(R u57 Z2925 57),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),(R u57 Z2070 57),(R u121 Z2981 121)⟩,⟨⟨Z300,(R Z4074 u96 96),Z300,Z300⟩,Z1296,Z2354,Z3340⟩,⟨⟨Z521,Z4164,Z521,Z521⟩,(R Z1574 u27 27),(R u108 Z2467 108),Z3658⟩,⟨Z789,(R u101 Z1891 101),Z2790,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3977,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1108 85),(R Z2142 u58 58),Z3167⟩,⟨⟨Z372,Z4095,Z372,Z372⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2382,Z3449⟩,⟨(R Z644 u5 5),Z1659,(R Z2565 u58 58),Z3716⟩,⟨Z821,(R u101 Z1932 101),(R u51 Z2823 51),Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4019 u20 20) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),(R u108 (R Z2271 u100 100) 108),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z466,Z4123,Z466,Z466⟩,Z1496,Z2404,Z3521⟩,⟨Z695,Z1732,(R u51 Z2648 51),Z3760⟩,⟨Z924,(R u37 Z1972 37),(R Z2885 u64 64),Z3914⟩⟩,⟨⟨⟨Z175,Z4040,Z175,Z175⟩,Z1220,Z2332,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z495,Z4142,Z495,Z495⟩,Z1533,Z2428,Z3598⟩,⟨Z766,Z1809,(R u37 (R u21 Z2720 21) 37),Z3811⟩,⟨Z1018,(R u36 Z2022 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3959,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1078 21),(R u121 Z2093 121),(R u57 Z3106 57)⟩,⟨⟨Z320,(R Z4078 u96 96),Z320,Z320⟩,Z1305,Z2365,Z3380⟩,⟨Z565,(R u91 Z1596 91),(R u108 Z2478 108),Z3665⟩,⟨Z793,(R u101 Z1896 101),Z2794,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3981 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),Z2170,(R Z3183 u58 58)⟩,⟨⟨Z403,Z4099,Z403,Z403⟩,(R u28 Z1410 28),Z2387,Z3463⟩,⟨Z650,(R u37 (R u1 Z1678 1) 37),Z2589,Z3722⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1937 101),Z2840,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4024 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),(R (R u108 (R Z2275 u100 100) 108) u124 124),Z3247⟩,⟨⟨Z475,Z4128,Z475,Z475⟩,Z1507,Z2412,Z3547⟩,⟨Z719,Z1758,(R u51 (R u36 Z2653 36) 51),Z3764⟩,⟨Z929,(R u101 Z1986 101),Z2906,Z3918⟩⟩,⟨⟨⟨Z184,Z4045,Z184,Z184⟩,Z1235,Z2339,Z3318⟩,⟨⟨Z499,Z4146,Z499,Z499⟩,Z1545,Z2435,Z3614⟩,⟨(R Z775 u75 75),(R u36 Z1819 36),(R u101 (R u85 Z2746 85) 101),Z3822⟩,⟨Z1025,(R u36 Z2030 36),(R u121 Z2934 121),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3944,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u92 92),Z2051,(R u121 Z2943 121)⟩,⟨⟨Z284,(R Z4065 u96 96),Z284,Z284⟩,(R u121 Z1268 121),Z2344,Z3325⟩,⟨⟨Z505,(R Z4157 u124 124),Z505,Z505⟩,(R Z1552 u96 96),(R (R Z2456 u44 44) u64 64),Z3620⟩,⟨Z780,(R (R u36 Z1843 36) u44 44),Z2767,Z3828⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3968,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1085 21),(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨⟨Z336,Z4085,Z336,Z336⟩,(R Z1337 u92 92),Z2372,Z3425⟩,⟨(R u108 Z609 108),(R u28 Z1607 28),(R (R Z2537 u81 81) u115 115),Z3689⟩,⟨Z805,(R u37 Z1907 37),Z2804,Z3874⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4001,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),(R (R Z2195 u44 44) u59 59),Z3207⟩,⟨⟨(R u1 Z411 1),Z4115,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1470,Z2392,Z3496⟩,⟨(R Z668 u69 69),Z1712,(R u51 Z2601 51),Z3743⟩,⟨Z903,Z1958,Z2859,Z3901⟩⟩,⟨⟨⟨Z146,(R (R Z4031 u20 20) u124 124),Z146,Z146⟩,Z1196,(R u37 Z2291 37),(R Z3262 u123 123)⟩,⟨⟨Z480,Z4133,Z480,Z480⟩,Z1515,Z2418,Z3564⟩,⟨Z731,(R u36 Z1770 36),(R u36 Z2664 36),Z3782⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1998 101),Z2911,(R Z3925 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3951,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1062 85),(R Z2059 u100 100),(R u121 Z2978 121)⟩,⟨⟨Z293,(R Z4070 u96 96),Z293,Z293⟩,(R u121 Z1280 121),Z2348,Z3333⟩,⟨⟨Z516,Z4161,Z516,Z516⟩,Z1563,(R (R Z2461 u44 44) u64 64),Z3653⟩,⟨Z785,(R u37 (R Z1888 u5 5) 37),Z2776,Z3835⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3973,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1105 85),(R (R Z2138 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨(R Z349 u69 69),Z4092,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2378,Z3433⟩,⟨Z622,(R u28 Z1617 28),Z2560,Z3712⟩,⟨Z812,(R u37 Z1911 37),(R u51 Z2813 51),Z3878⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4013,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1144 21),(R u108 Z2256 108),Z3211⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,(R u85 Z1482 85),Z2399,Z3506⟩,⟨Z674,(R u36 Z1727 36),(R (R u51 Z2618 51) u59 59),Z3756⟩,⟨Z921,(R u37 Z1969 37),(R Z2880 u64 64),Z3908⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4036,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1214,Z2325,Z3298⟩,⟨⟨Z489,(R Z4138 u124 124),Z489,Z489⟩,Z1520,Z2425,Z3583⟩,⟨Z747,(R u51 (R u36 Z1775 36) 51),(R u37 (R u21 Z2710 21) 37),Z3789⟩,⟨(R u91 Z979 91),(R u36 Z2016 36),(R u57 Z2926 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2074 57),(R u121 Z2982 121)⟩,⟨⟨Z305,(R Z4075 u96 96),Z305,Z305⟩,(R u28 Z1299 28),Z2358,Z3341⟩,⟨⟨Z525,(R Z4165 u124 124),Z525,Z525⟩,(R u91 Z1591 91),(R u108 Z2472 108),Z3660⟩,⟨Z790,(R u101 Z1892 101),Z2791,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3978 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R (R Z2143 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z400,Z4096,Z400,Z400⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2383,Z3454⟩,⟨Z645,(R u37 (R u1 Z1666 1) 37),Z2574,Z3718⟩,⟨(R Z824 u96 96),(R u101 Z1933 101),(R u51 Z2824 51),Z3882⟩⟩,⟨⟨⟨Z113,(R Z4020 u20 20),Z113,Z113⟩,(R u85 Z1167 85),(R (R u108 Z2272 108) u124 124),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z469,Z4124,Z469,Z469⟩,Z1500,Z2406,Z3524⟩,⟨Z696,Z1737,(R u51 Z2649 51),Z3761⟩,⟨Z925,(R u37 Z1974 37),Z2888,(R Z3915 u124 124)⟩⟩,⟨⟨⟨Z178,Z4041,Z178,Z178⟩,Z1221,Z2333,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z496,Z4143,Z496,Z496⟩,Z1536,Z2430,Z3608⟩,⟨Z770,(R (R Z1812 u100 100) u115 115),(R u101 (R u85 Z2736 85) 101),Z3816⟩,⟨Z1019,Z2025,(R u121 Z2931 121),Z3935⟩⟩⟩,⟨⟨⟨⟨Z35,Z3960,Z35,Z35⟩,(R u21 Z1080 21),(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨⟨Z331,Z4081,Z331,Z331⟩,(R Z1313 u58 58),Z2367,Z3412⟩,⟨Z567,(R u91 Z1597 91),(R u108 Z2480 108),Z3666⟩,⟨Z794,(R u101 Z1898 101),Z2795,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,Z2188,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z404,Z4100,Z404,Z404⟩,(R u28 Z1413 28),Z2388,Z3467⟩,⟨Z651,(R u101 (R u65 Z1692 65) 101),Z2590,Z3724⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1938 101),Z2841,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4025 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),Z2276,Z3253⟩,⟨⟨Z476,Z4129,Z476,Z476⟩,Z1510,Z2414,Z3550⟩,⟨Z720,(R Z1760 u100 100),(R u51 (R u36 Z2655 36) 51),Z3775⟩,⟨(R Z932 u81 81),(R u101 Z1987 101),Z2907,Z3919⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4046,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u57 Z1242 57),Z2340,Z3319⟩,⟨⟨Z500,Z4147,Z500,Z500⟩,Z1546,Z2437,Z3615⟩,⟨(R Z776 u75 75),(R u36 Z1830 36),Z2753,Z3823⟩,⟨(R Z1036 u92 92),Z2031,(R u121 Z2939 121),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3946 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1057 21),Z2053,(R u121 Z2944 121)⟩,⟨⟨Z287,(R Z4066 u96 96),Z287,Z287⟩,(R u121 Z1271 121),Z2345,Z3327⟩,⟨⟨Z507,Z4158,Z507,Z507⟩,Z1553,(R (R Z2458 u44 44) u64 64),Z3635⟩,⟨Z781,(R (R u36 Z1844 36) u44 44),Z2768,Z3829⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3970,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1086 21),Z2112,(R u121 Z3137 121)⟩,⟨⟨Z343,Z4086,Z343,Z343⟩,(R Z1338 u92 92),Z2374,Z3427⟩,⟨(R (R Z612 u75 75) u92 92),Z1609,Z2541,Z3707⟩,⟨Z807,(R u37 Z1908 37),Z2806,Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4006,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),(R (R Z2222 u75 75) u123 123),Z3208⟩,⟨⟨(R u1 Z417 1),Z4116,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1475 85),Z2394,Z3500⟩,⟨(R Z669 u69 69),(R u36 Z1723 36),(R u51 Z2606 51),Z3746⟩,⟨(R Z904 u20 20),(R u37 Z1959 37),Z2869,(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4032 u20 20),(R u36 Z148 36),(R u36 Z148 36)⟩,Z1197,Z2299,(R Z3263 u123 123)⟩,⟨⟨Z481,Z4135,Z481,Z481⟩,Z1516,Z2420,Z3566⟩,⟨Z737,(R u51 (R u36 Z1771 36) 51),Z2686,Z3784⟩,⟨(R u91 Z967 91),(R u101 Z2000 101),(R u57 Z2923 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),Z2064,(R u121 Z2979 121)⟩,⟨⟨(R Z296 u69 69),(R Z4071 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1288,Z2349,Z3337⟩,⟨⟨Z517,(R Z4162 u124 124),Z517,Z517⟩,Z1569,(R u108 Z2462 108),Z3654⟩,⟨Z786,(R u101 Z1889 101),Z2777,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3975,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),(R (R Z2140 u44 44) u58 58),Z3158⟩,⟨⟨(R Z352 u69 69),Z4093,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2379,Z3439⟩,⟨Z630,Z1620,(R Z2562 u58 58),Z3713⟩,⟨Z814,(R u37 Z1913 37),Z2814,Z3879⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4015,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R u108 Z2262 108),Z3231⟩,⟨⟨Z463,(R Z4121 u124 124),Z463,Z463⟩,(R u85 Z1487 85),Z2400,Z3517⟩,⟨Z678,(R u36 Z1728 36),(R (R u51 Z2619 51) u59 59),Z3758⟩,⟨Z922,(R u37 Z1970 37),(R Z2881 u64 64),Z3909⟩⟩,⟨⟨⟨Z172,Z4037,Z172,Z172⟩,Z1215,Z2329,Z3304⟩,⟨⟨Z491,Z4139,Z491,Z491⟩,Z1521,Z2426,Z3586⟩,⟨Z748,(R u51 Z1782 51),(R u37 (R u21 Z2716 21) 37),Z3791⟩,⟨(R (R Z985 u81 81) u115 115),(R u36 Z2017 36),(R u57 Z2927 57),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3957,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R u57 Z2076 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z308,(R (R Z4076 u96 96) u124 124),Z308,Z308⟩,(R u28 Z1300 28),Z2359,Z3357⟩,⟨⟨Z530,(R Z4166 u124 124),Z530,Z530⟩,(R u91 Z1592 91),(R u108 Z2473 108),Z3661⟩,⟨Z791,(R u101 Z1894 101),Z2792,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3979,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),Z2150,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z401,(R Z4097 u124 124),Z401,Z401⟩,(R u28 Z1406 28),Z2385,Z3458⟩,⟨Z647,(R u37 (R u1 Z1672 1) 37),Z2586,Z3719⟩,⟨(R Z827 u96 96),(R u101 Z1934 101),(R u51 Z2825 51),Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4021 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z472,Z4125,Z472,Z472⟩,Z1501,Z2408,Z3525⟩,⟨Z697,Z1755,(R u51 (R u36 Z2650 36) 51),Z3762⟩,⟨Z926,Z1983,Z2890,Z3916⟩⟩,⟨⟨⟨Z179,Z4042,Z179,Z179⟩,Z1227,Z2335,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z497,Z4144,Z497,Z497⟩,Z1543,Z2431,Z3611⟩,⟨(R Z772 u75 75),(R (R Z1814 u100 100) u115 115),(R u101 (R u85 Z2742 85) 101),Z3817⟩,⟨Z1021,(R u36 Z2028 36),(R u121 Z2932 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3963 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1081 21),(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨⟨Z333,Z4082,Z333,Z333⟩,Z1331,Z2369,Z3418⟩,⟨(R Z587 u44 44),(R u91 Z1598 91),Z2485,Z3668⟩,⟨Z796,(R u101 (R Z1904 u69 69) 101),Z2797,Z3866⟩⟩,⟨⟨⟨Z87,(R Z3987 u96 96),Z87,Z87⟩,Z1129,(R (R Z2191 u44 44) u59 59),Z3204⟩,⟨⟨Z405,Z4101,Z405,Z405⟩,(R u28 (R (R Z1418 u20 20) u27 27) 28),Z2389,Z3488⟩,⟨Z654,(R u101 (R u65 Z1698 65) 101),Z2591,Z3735⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1939 101),Z2842,Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4026 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,(R u37 Z2278 37),(R Z3258 u123 123)⟩,⟨⟨Z477,(R Z4130 u124 124),Z477,Z477⟩,Z1511,Z2415,Z3557⟩,⟨Z721,(R Z1761 u100 100),Z2658,Z3776⟩,⟨(R Z934 u81 81),(R u101 Z1988 101),Z2908,Z3920⟩⟩,⟨⟨⟨Z262,(R Z4047 u124 124),Z262,Z262⟩,(R u57 Z1254 57),Z2341,Z3321⟩,⟨⟨Z501,Z4154,Z501,Z501⟩,(R Z1547 u96 96),Z2439,Z3616⟩,⟨Z777,(R (R u36 Z1839 36) u44 44),Z2764,Z3824⟩,⟨(R Z1037 u92 92),Z2035,(R u121 Z2940 121),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3948,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2057,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z288,(R Z4068 u96 96),Z288,Z288⟩,(R u121 (R u91 Z1274 91) 121),Z2346,Z3328⟩,⟨⟨Z510,Z4159,Z510,Z510⟩,Z1557,(R Z2459 u64 64),Z3639⟩,⟨Z783,(R u37 Z1878 37),Z2770,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3971,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),Z2117,(R u121 Z3138 121)⟩,⟨⟨Z344,Z4087,Z344,Z344⟩,Z1339,Z2375,Z3430⟩,⟨Z619,(R u28 Z1611 28),Z2547,Z3708⟩,⟨Z808,(R u37 Z1909 37),(R u51 Z2811 51),Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4009,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1141 21),(R u108 Z2250 108),Z3209⟩,⟨⟨(R u65 Z437 65),Z4118,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1478 85),Z2395,Z3501⟩,⟨(R Z670 u69 69),(R u36 Z1724 36),(R (R u51 Z2615 51) u59 59),Z3752⟩,⟨(R Z906 u20 20),(R u37 Z1960 37),Z2872,Z3905⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4033 u20 20),(R u36 Z150 36),(R u36 Z150 36)⟩,Z1202,(R u101 Z2304 101),Z3292⟩,⟨⟨Z486,Z4136,Z486,Z486⟩,Z1518,Z2421,Z3569⟩,⟨Z743,(R u51 (R u36 Z1773 36) 51),(R (R (R Z2694 u100 100) u115 115) u124 124),Z3786⟩,⟨Z968,Z2009,(R u57 Z2924 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1068 85),(R u57 Z2067 57),(R u121 Z2980 121)⟩,⟨⟨(R Z298 u69 69),(R Z4073 u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 Z1290 28),Z2353,Z3339⟩,⟨⟨Z519,Z4163,Z519,Z519⟩,Z1573,(R u108 Z2466 108),Z3656⟩,⟨Z787,(R u101 Z1890 101),Z2778,Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),(R (R Z2141 u44 44) u58 58),Z3166⟩,⟨⟨Z369,Z4094,Z369,Z369⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2381,Z3447⟩,⟨(R Z643 u5 5),(R Z1630 u64 64),(R Z2563 u58 58),Z3715⟩,⟨Z816,(R u37 Z1915 37),Z2815,Z3880⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4017 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z465,Z4122,Z465,Z465⟩,(R u85 Z1493 85),Z2401,Z3519⟩,⟨Z694,Z1729,Z2647,Z3759⟩,⟨Z923,(R u37 Z1971 37),(R Z2884 u64 64),Z3913⟩⟩,⟨⟨⟨Z173,Z4039,Z173,Z173⟩,Z1218,Z2330,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z492,Z4140,Z492,Z492⟩,Z1532,Z2427,Z3591⟩,⟨Z749,(R u51 Z1785 51),(R u37 (R u21 Z2719 21) 37),Z3810⟩,⟨Z1016,Z2019,(R u57 Z2928 57),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3958 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),(R u57 Z2080 57),Z3105⟩,⟨⟨Z309,(R Z4077 u96 96),Z309,Z309⟩,(R u28 Z1302 28),Z2361,Z3372⟩,⟨⟨(R Z533 u27 27),Z4167,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1595,(R u108 Z2474 108),Z3663⟩,⟨Z792,(R u101 Z1895 101),Z2793,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3980,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),Z2168,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z402,(R Z4098 u124 124),Z402,Z402⟩,(R u28 Z1407 28),Z2386,Z3460⟩,⟨Z648,(R u37 (R u1 Z1677 1) 37),Z2588,Z3721⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1936 101),Z2830,Z3884⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4023 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1169 85),(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3246⟩,⟨⟨Z474,Z4127,Z474,Z474⟩,Z1504,Z2411,Z3546⟩,⟨Z718,Z1756,(R u51 Z2652 51),Z3763⟩,⟨Z927,(R u101 Z1985 101),Z2903,Z3917⟩⟩,⟨⟨⟨Z181,Z4044,Z181,Z181⟩,(R Z1230 u96 96),Z2336,Z3317⟩,⟨⟨Z498,(R Z4145 u124 124),Z498,Z498⟩,Z1544,Z2433,Z3613⟩,⟨(R Z773 u75 75),(R (R Z1815 u100 100) u115 115),(R u101 (R u85 Z2745 85) 101),Z3820⟩,⟨Z1022,(R u36 Z2029 36),(R u121 Z2933 121),(R Z3937 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3964,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1082 21),(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨⟨Z334,Z4083,Z334,Z334⟩,(R Z1335 u92 92),Z2370,Z3420⟩,⟨(R u108 Z604 108),Z1599,Z2488,Z3670⟩,⟨Z797,Z1905,Z2799,Z3868⟩⟩,⟨⟨⟨Z88,Z3990,Z88,Z88⟩,(R u21 Z1130 21),(R (R Z2193 u44 44) u59 59),Z3205⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,(R u21 Z1449 21),Z2390,Z3491⟩,⟨Z656,(R u101 (R u65 Z1703 65) 101),Z2592,Z3737⟩,⟨Z883,(R u101 Z1941 101),(R Z2855 u115 115),Z3896⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4029 u20 20),(R Z139 u75 75),(R Z139 u75 75)⟩,Z1182,(R u37 Z2287 37),(R Z3259 u123 123)⟩,⟨⟨Z478,Z4131,Z478,Z478⟩,Z1512,Z2416,Z3559⟩,⟨Z723,(R Z1762 u100 100),(R u36 Z2659 36),Z3778⟩,⟨Z936,(R u101 Z1996 101),Z2909,(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z265,Z4048,Z265,Z265⟩,(R Z1256 u27 27),Z2342,Z3322⟩,⟨⟨Z502,Z4155,Z502,Z502⟩,(R Z1549 u96 96),Z2444,Z3618⟩,⟨Z778,(R (R u36 Z1840 36) u44 44),Z2765,Z3826⟩,⟨(R Z1039 u92 92),Z2045,(R u121 Z2941 121),Z3941⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

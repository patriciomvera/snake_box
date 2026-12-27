import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2733369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771861020) (lf 57349) (lf 57349)) (lf 1384489) (lf 1695939) (lf 2023635)) (node (node (lf 92918464454789) (lf 14362001475) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 120960373522580) (lf 3252619)) (node (lf 47830433718279) (lf 1116998273120764056) (lf 6376087639) (lf 3473719)) (node (lf 4362346513) (lf 139650863194298) (lf 136904835915945) (lf 3342703))) (node (node (node (lf 4630683653) (lf 15301640227) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123400) (lf 15906513101) (lf 136905775456441)) (node (node (lf 113809185431687) (lf 123159664394326) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766673) (lf 16711868569) (lf 3457297)) (node (lf 1261025489527668744) (lf 33539064504349) (lf 1585320401323032608) (lf 3424585)) (node (lf 123708011454617) (lf 869299194305052832) (lf 68726792429613) (lf 3359103))) (node (node (node (lf 4764803079) (lf 117659019165736) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 14966989007) (lf 2072701)) (node (node (lf 12013707411) (lf 15301697636) (lf 12013707411) (lf 12013707411)) (lf 1387141674136125476) (lf 1810525) (lf 3178789)) (node (lf 51129237069845) (lf 139100906021045) (lf 128108474179749) (lf 3391835)) (node (lf 55528088969221) (lf 15369609413) (lf 69826438094895) (lf 15771762704))) (node (node (node (lf 7305658333200028598407) (lf 12080472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228259887) (lf 15101206673) (lf 1720444884832075838)) (node (node (lf 99516339658901) (lf 17047683198) (lf 99516339658901) (lf 99516339658901)) (lf 170428463464486) (lf 16980353229) (lf 3309867)) (node (lf 6375858199) (lf 4362592315) (lf 9076870068535266394310) (lf 3424613)) (node (lf 8412526040113556504708) (lf 1035941177349128326) (lf 15906709681) (lf 15771828248)))) (node (node (node (node (lf 1204357) (lf 11275624488) (lf 1204357) (lf 1204357)) (lf 10920940892388331929636) (lf 1925339) (lf 2056371)) (node (node (lf 24740957888517) (lf 15301640259) (lf 24740957888517) (lf 24740957888517)) (lf 35737416605713) (lf 1540282755446358038) (lf 3350935)) (node (lf 5838659603) (lf 4228358203) (lf 140202833862871) (lf 3350935)) (node (lf 53328528777241) (lf 35738356260913) (lf 16712016041) (lf 3506547))) (node (node (node (lf 10000343173) (lf 1335403) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 15906611405) (lf 2056315)) (node (node (lf 82209907429036952849072136) (lf 15772336214) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879653521) (lf 16711950489) (lf 3293461)) (node (lf 6789122479188201341064) (lf 68723839311925) (lf 1859683) (lf 3195211)) (node (lf 319523) (lf 565315) (lf 16980484325) (lf 3506559))) (node (node (node (lf 2617434119) (lf 11275165736) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 16040714439) (lf 1711436586065559612)) (node (node (lf 15944596496403) (lf 15435915366) (lf 15944596496403) (lf 15944596496403)) (lf 101716973740181) (lf 68725987057741) (lf 3227943)) (node (lf 51131384569877) (lf 139101174472885) (lf 1044961022799544484) (lf 3293533)) (node (lf 88255274414894044026257412) (lf 5839118407) (lf 16040911055) (lf 10200834072))) (node (node (node (lf 1677795335) (lf 139650057355316) (lf 1677795335) (lf 1677795335)) (lf 7449468967) (lf 5839151123) (lf 140204578824415)) (node (lf 99516339626117) (lf 1396149972701069334) (lf 9298167940976811278492) (lf 3244337)) (node (lf 10551960982613844508694) (lf 8523358271) (lf 9076870068535266164902) (lf 3359079)) (node (lf 2751782919) (lf 1477237857751449668) (lf 130857723101360) (lf 10469269532)))) (node (node (node (node (lf 1597575) (lf 12886237248) (lf 1597575) (lf 1597575)) (lf 92919941079177) (lf 6241787981) (lf 1126035161941164210)) (node (node (lf 112711552868493) (lf 876611) (lf 112711552868493) (lf 112711552868493)) (lf 11215908654132681342992) (lf 14967038151) (lf 3457285)) (node (lf 5838659591) (lf 12819325107) (lf 1008928926708973774) (lf 3473729)) (node (lf 53328528744465) (lf 1441187619047604256) (lf 876643) (lf 3219847))) (node (node (node (lf 13221601413) (lf 16912449571) (lf 13221601413) (lf 13221601413)) (lf 1532079) (lf 6376005711) (lf 8523833435)) (node (node (lf 7674638256168252850312) (lf 125359358771296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 434227) (lf 6241869851) (lf 3473689)) (node (lf 6107144219) (lf 33538661785629) (lf 1876069) (lf 3342667)) (node (lf 1368227) (lf 1614019) (lf 16980484269) (lf 9663963152))) (node (node (node (lf 10134560903) (lf 139649252048936) (lf 10134560903) (lf 10134560903)) (lf 11611185293) (lf 1712209) (lf 139105000063196)) (node (node (lf 29139004497941) (lf 139653412798566) (lf 29139004497941) (lf 29139004497941)) (lf 103915996881045) (lf 12839492372788972978204) (lf 3424553)) (node (lf 121508719730829) (lf 103915996946589) (lf 61029808136231) (lf 3408225)) (node (lf 125906229469349) (lf 56630687948871) (lf 16040714415) (lf 105563317338136))) (node (node (node (lf 1677795333) (lf 123158187999296) (lf 1677795333) (lf 1677795333)) (lf 11879702695) (lf 1728659) (lf 1148555360443547838)) (node (lf 6641530511650192507012) (lf 101716973658265) (lf 6510338139) (lf 3391797)) (node (lf 1318945) (lf 516155) (lf 57731273498665) (lf 3506535)) (node (lf 6912532487) (lf 1477237857751433224) (lf 1007699) (lf 105563585773596)))) (node (node (node (node (lf 1089541) (lf 14362001443) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 7315497029) (lf 17114783975)) (node (node (lf 3154255887) (lf 16912449603) (lf 3154255887) (lf 3154255887)) (lf 12953460911) (lf 1843415) (lf 3383707)) (node (lf 18143619751945) (lf 1548349) (lf 1585320401457348688) (lf 3178821)) (node (lf 106113677893777) (lf 106115691389089) (lf 1925347) (lf 3441021))) (node (node (node (lf 1105927) (lf 98967321215016) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 5302181903) (lf 16980598971)) (node (node (lf 1812111379) (lf 16644833376) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 14832853147) (lf 3359007)) (node (lf 119859250946194) (lf 106115557187765) (lf 13134550210374361710628) (lf 3424599)) (node (lf 29140078370853) (lf 1613893) (lf 9298226494919463764140) (lf 105562780467216))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 15101206735) (lf 139104060407996)) (node (node (lf 10182836931262867980292) (lf 16913358972) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 846776247694688404) (lf 16980386013) (lf 3162411)) (node (lf 8117414157133615939724) (lf 7084401006900703232156) (lf 13208364209916567142438) (lf 3514795)) (node (lf 6641602578041397330052) (lf 118211393151111) (lf 9372022478413690945710) (lf 123155503644696))) (node (node (node (lf 2751602697) (lf 15772155968) (lf 2751602697) (lf 2751602697)) (lf 16040452263) (lf 1810629) (lf 3162371)) (node (lf 1677910023) (lf 136902151184553) (lf 69825498701903) (lf 3522869)) (node (lf 6509830173) (lf 1040447) (lf 136904835916005) (lf 3211631)) (node (lf 127004935774343) (lf 1695949) (lf 679987) (lf 123155772080156))))) (node (node (node (node (node (lf 155655) (lf 16644276252) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 1794255) (lf 2023603)) (node (node (lf 92919001325701) (lf 14362894422) (lf 92919001325701) (lf 92919001325701)) (lf 35737416622121) (lf 1761367) (lf 3260675)) (node (lf 5838675991) (lf 1116994424494424216) (lf 69825364418639) (lf 3506487)) (node (lf 6509830161) (lf 139650863194286) (lf 16712016101) (lf 3482023))) (node (node (node (lf 4630814725) (lf 15302156388) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034107016) (lf 14832738501) (lf 16712130745)) (node (node (lf 113811198713999) (lf 125358687682646) (lf 113811198713999) (lf 113811198713999)) (lf 12953460909) (lf 2040033) (lf 3358995)) (node (lf 10805780617) (lf 68723570860085) (lf 15101321425) (lf 3457353)) (node (lf 123708011454609) (lf 869299194036617376) (lf 68726792233005) (lf 3383707))) (node (node (node (lf 1543626759) (lf 123156577386536) (lf 1543626759) (lf 1543626759)) (lf 4094009381) (lf 16040730831) (lf 68726792364093)) (node (node (lf 10403111059) (lf 15772450916) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125460) (lf 68725987057755) (lf 3227941)) (node (lf 51131384569883) (lf 139100906021021) (lf 130307497435301) (lf 3440987)) (node (lf 55528894341157) (lf 15369543813) (lf 13503516619794991923246) (lf 16644177936))) (node (node (node (lf 1122313) (lf 15772057652) (lf 1122313) (lf 1122313)) (lf 3288719375) (lf 1008921229322190992) (lf 1720444884831944766)) (node (node (lf 10537345173) (lf 139654889193596) (lf 10537345173) (lf 10537345173)) (lf 170428463464470) (lf 14832738461) (lf 3326251)) (node (lf 6375858191) (lf 69823350956091) (lf 9076870068535266394278) (lf 3457381)) (node (lf 1368103) (lf 4765294601) (lf 130857723298000) (lf 16644243480)))) (node (node (node (node (lf 1335429) (lf 12080021539) (lf 1335429) (lf 1335429)) (lf 10920940888539839889416) (lf 1053962173398220994) (lf 1859795)) (node (node (lf 86321394720901) (lf 15302418532) (lf 86321394720901) (lf 86321394720901)) (lf 35737416572945) (lf 1540278906820018198) (lf 3375365)) (node (lf 188423) (lf 4094124083) (lf 140202833862863) (lf 3375425)) (node (lf 53328528777233) (lf 11806208975238779502624) (lf 1117020816129425576) (lf 3252619))) (node (node (node (lf 11074084997) (lf 1925283) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 15906480269) (lf 8523849851)) (node (node (lf 6493974569610265067656) (lf 16644751446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460881) (lf 136354475983000) (lf 3375385)) (node (lf 1269787) (lf 35738221912093) (lf 6913040483) (lf 3244363)) (node (lf 417827) (lf 581699) (lf 15906676941) (lf 3539327))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 13893165199) (lf 14020088513050138345532)) (node (node (lf 29138736029715) (lf 15772467302) (lf 29138736029715) (lf 29138736029715)) (lf 103915996995749) (lf 53332555702301) (lf 3309863)) (node (lf 88521223397525) (lf 106115557073053) (lf 1062975421309026468) (lf 3342685)) (node (lf 99517413531813) (lf 6912860231) (lf 16040911023) (lf 10939990040))) (node (node (node (lf 2751537159) (lf 12885450816) (lf 2751537159) (lf 2751537159)) (lf 4228243471) (lf 12470404365078690807826) (lf 140203773386943)) (node (lf 10537312389) (lf 106115288703145) (lf 1826911) (lf 3309873)) (node (lf 10551960982613844508686) (lf 4362592303) (lf 9076870067985174806694) (lf 3408231)) (node (lf 6912548903) (lf 1477224662940811272) (lf 130857454665904) (lf 10940022812)))) (node (node (node (node (lf 1335443) (lf 548899) (lf 1335443) (lf 1335443)) (lf 101716705222823) (lf 7315529805) (lf 17114800375)) (node (node (lf 918828891648401540) (lf 1597547) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783081) (lf 14967038103) (lf 3482023)) (node (lf 117657878806662) (lf 12550824091) (lf 1843297) (lf 3506497)) (node (lf 53330676293657) (lf 1441187618913386528) (lf 1007723) (lf 3375485))) (node (node (node (lf 11074183301) (lf 16912769148) (lf 11074183301) (lf 11074183301)) (lf 1925295) (lf 7449747535) (lf 8523833403)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 6376087635) (lf 3490073)) (node (lf 6107389979) (lf 68723570810925) (lf 55531981545509) (lf 3277139)) (node (lf 1466531) (lf 1630403) (lf 15906480301) (lf 10939924496))) (node (node (node (lf 11208302727) (lf 105565196386356) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 6510223439) (lf 139105000063164)) (node (node (lf 29138736029701) (lf 2031723) (lf 29138736029701) (lf 29138736029701)) (lf 846777897163571364) (lf 16980353243) (lf 3457321)) (node (lf 6936696433977169445004) (lf 139100905971885) (lf 13208364209916567371846) (lf 3440993)) (node (lf 125905424130181) (lf 56630687883271) (lf 140203773452495) (lf 10201096216))) (node (node (node (lf 2751537157) (lf 125357211287616) (lf 2751537157) (lf 2751537157)) (lf 12819243183) (lf 14698602707) (lf 1148555359906676926)) (node (lf 1677910035) (lf 136901614280873) (lf 53332690001999) (lf 3424565)) (node (lf 2214830105) (lf 8523341883) (lf 7047274537) (lf 3539303)) (node (lf 88859811084653856798556166) (lf 647245) (lf 1007667) (lf 10469531676)))) (node (node (node (node (lf 1409359877) (lf 14362632278) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 7315628109) (lf 17114783959)) (node (node (lf 5301739535) (lf 16913031292) (lf 5301739535) (lf 5301739535)) (lf 11879702673) (lf 2040023) (lf 3211535)) (node (lf 1261025489527685140) (lf 35738222026805) (lf 12986944728738600452128) (lf 3227975)) (node (lf 123705863938193) (lf 7121298999747529801888) (lf 2056427) (lf 3473789))) (node (node (node (lf 1006706695) (lf 105564391079976) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 7449862223) (lf 17114816731)) (node (node (lf 5570256915) (lf 138553498501216) (lf 5570256915) (lf 5570256915)) (lf 12148170899) (lf 14967070875) (lf 3440927)) (node (lf 1286173) (lf 106115557187741) (lf 13134568226422339960868) (lf 3473751)) (node (lf 55528357437477) (lf 6778626117) (lf 1957999) (lf 9664225296))) (node (node (node (lf 13355835527) (lf 123157382692916) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488437388) (lf 14027448465) (lf 2089087)) (node (node (lf 99516071190675) (lf 17046683755) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163456660) (lf 15101304989) (lf 3195179)) (node (lf 8117414155484147122316) (lf 9298023808194401632412) (lf 13208364209366475784230) (lf 3539297)) (node (lf 8412526040113757855906) (lf 127007486173319) (lf 16040960177) (lf 125354526933016))) (node (node (node (lf 2751668233) (lf 16644571200) (lf 2751668233) (lf 2751668233)) (lf 12819226767) (lf 1810581) (lf 3187075)) (node (lf 204823) (lf 136902151184537) (lf 6510338127) (lf 3359031)) (node (lf 2214797329) (lf 140200686117051) (lf 128108608659625) (lf 3244399)) (node (lf 127005338427527) (lf 1679555) (lf 1666398938913718322) (lf 125354795368476))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139648446742556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 1925327) (lf 2056419)) (node (node (lf 92919001391241) (lf 15033172035) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622097) (lf 52232641372183) (lf 3293443)) (node (lf 188435) (lf 1116998273120665752) (lf 8523604055) (lf 3522871)) (node (lf 6510092321) (lf 139650796044462) (lf 15638241449) (lf 3359091))) (node (node (node (lf 78582687194285503361908741) (lf 15435874339) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 483375) (lf 15906480325) (lf 16712016057)) (node (node (lf 113811198697607) (lf 126458199326806) (lf 113811198697607) (lf 113811198697607)) (lf 106114751733905) (lf 1843353) (lf 3178773)) (node (lf 12416458905) (lf 35738221977645) (lf 15101321377) (lf 3539273)) (node (lf 1008894837687255184) (lf 869298094524989600) (lf 13429720636300764741676) (lf 3408255))) (node (node (node (lf 2617368583) (lf 125355600674856) (lf 2617368583) (lf 2617368583)) (lf 7315234853) (lf 14027448463) (lf 1711436586065690716)) (node (node (lf 12013756563) (lf 16644866148) (lf 12013756563) (lf 12013756563)) (lf 1387137825643986964) (lf 53332555816989) (lf 3309861)) (node (lf 33537319477269) (lf 106115557138605) (lf 1062977070778040516) (lf 3178845)) (node (lf 55528894275589) (lf 1026932878448541828) (lf 13503584176538449985582) (lf 139647641436176))) (node (node (node (lf 13745036271623) (lf 16644472884) (lf 13745036271623) (lf 13745036271623)) (lf 7449485359) (lf 1728595) (lf 1720444884026638398)) (node (lf 99516071190661) (lf 170427658059798) (lf 16980353181) (lf 3178801)) (node (lf 10551816850932691550222) (lf 4362592303) (lf 8781695141208057757862) (lf 3506533)) (node (lf 3154452519) (lf 5436399625) (lf 130857723297968) (lf 138548666662936)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (lf 10920940892388331929608) (lf 1679437) (lf 1859763)) (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 11215908654132681343016) (lf 1540282755446259734) (lf 3416479)) (node (lf 5838659591) (lf 12819341499) (lf 140202699612375) (lf 3408193)) (node (lf 53330676293661) (lf 1441187619047702576) (lf 893035) (lf 3449251))) (node (node (node (lf 13221568645) (lf 2031651) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 1695823) (lf 8389615707)) (node (node (lf 7674638247921714299016) (lf 138552827412566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7084346957107568115856) (lf 1794139) (lf 3408153)) (node (lf 1946378259) (lf 68723839311917) (lf 15504023779) (lf 3260747)) (node (lf 811043) (lf 680003) (lf 15906676909) (lf 83572547584016))) (node (node (node (lf 4765048839) (lf 16644374568) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 16040845519) (lf 1711436585126035516)) (node (node (lf 29139004465171) (lf 16644882534) (lf 29139004465171) (lf 29139004465171)) (lf 103916265447589) (lf 68725987057693) (lf 3375401)) (node (lf 103914654638229) (lf 139101174472877) (lf 1062977070777794724) (lf 3318163)) (node (lf 125905692598437) (lf 6912925767) (lf 17114718415) (lf 92369177608216))) (node (node (node (lf 1140924421) (lf 13087801408) (lf 1140924421) (lf 1140924421)) (lf 7449600047) (lf 1761491) (lf 1148555360443678942)) (node (lf 12147990677) (lf 106115288703129) (lf 53332690034775) (lf 3326257)) (node (lf 10551960982613844475918) (lf 69823350956079) (lf 1908841) (lf 3424615)) (node (lf 56627600613383) (lf 1477237857080344584) (lf 129757943038128) (lf 92369446043676)))) (node (node (node (node (lf 1597587) (lf 1335363) (lf 1597587) (lf 1597587)) (lf 97318121808009) (lf 5436448781) (lf 16712130791)) (node (node (lf 918828892453707908) (lf 2031683) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702697) (lf 16577650887) (lf 3514795)) (node (lf 1253401) (lf 16845856923) (lf 53332690051153) (lf 3522881)) (node (lf 53330676293649) (lf 106115691421873) (lf 1941739) (lf 3391869))) (node (node (node (lf 13221798021) (lf 17046683683) (lf 13221798021) (lf 13221798021)) (lf 1532067) (lf 6375989319) (lf 17114833147)) (node (node (lf 1204243) (lf 15033262176) (lf 1204243) (lf 1204243)) (lf 483379) (lf 104576584825608357357961242) (lf 3522841)) (node (lf 10404369013426366930962) (lf 68723570810909) (lf 13134568226422340206660) (lf 3359063)) (node (lf 1859747) (lf 1728707) (lf 139104127590605) (lf 92368640737296))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 6510223437) (lf 139104999932092)) (node (node (lf 29139004465157) (lf 2031851) (lf 29139004465157) (lf 29139004465157)) (lf 846777897163571348) (lf 14832853149) (lf 3506473)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 13208364209916567371814) (lf 3473761)) (node (lf 125906229502117) (lf 98531217821735768159698950) (lf 140203773452463) (lf 13087473688))) (node (node (node (lf 22541666230281) (lf 126456722931776) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 1810643) (lf 1148553160883421374)) (node (lf 1677910035) (lf 136901614280857) (lf 69825498701911) (lf 3473717)) (node (lf 2214830097) (lf 516143) (lf 7047258153) (lf 3178861)) (node (lf 96218610196615) (lf 745551) (lf 811091) (lf 13087506460)))) (node (node (node (node (lf 2483101701) (lf 15033172003) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 14027432133) (lf 16577781975)) (node (node (lf 9961593105863934074886) (lf 17046683715) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751766697) (lf 1761433) (lf 3293455)) (node (lf 1261021641035644936) (lf 35738222026781) (lf 1585320401457348640) (lf 3375433)) (node (lf 123708011454621) (lf 869299194305118384) (lf 1941613) (lf 3506557))) (node (node (node (lf 1543577607) (lf 11274838056) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 7449731087) (lf 17114816699)) (node (node (lf 82814444134824463330082835) (lf 139653010145376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 837768498751226002) (lf 16846119067) (lf 3490079)) (node (lf 18143888236565) (lf 139101174472891) (lf 125909316706469) (lf 3490135)) (node (lf 29139809902597) (lf 6778560517) (lf 69826438291535) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 125356405981236) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 15101206733) (lf 69826438225983)) (node (node (lf 10537312403) (lf 17047576702) (lf 10537312403) (lf 10537312403)) (lf 3422871575) (lf 123709890863261) (lf 3244331)) (node (lf 8117414157133615890572) (lf 1564735) (lf 128108608413863) (lf 3375461)) (node (lf 8412490009117514285188) (lf 127008023044231) (lf 16040927409) (lf 126454038577176))) (node (node (node (lf 92918464454791) (lf 138551351017536) (lf 92918464454791) (lf 92918464454791)) (lf 16040583343) (lf 1613973) (lf 3195139)) (node (lf 5838675991) (lf 136901614182553) (lf 8523620447) (lf 3408183)) (node (lf 4362346521) (lf 140200686117039) (lf 16712016103) (lf 3285391)) (node (lf 783718705347707014) (lf 1794253) (lf 2056439) (lf 126454307012636))))) (node (node (node (node (node (lf 1106053) (lf 11274616867) (lf 1106053) (lf 1106053)) (lf 26940786647049) (lf 1794243) (lf 2056403)) (node (node (lf 756688309476966532) (lf 15033983072) (lf 756688309476966532) (lf 756688309476966532)) (lf 35737416605737) (lf 1540282755446358086) (lf 3326211)) (node (lf 5838659603) (lf 1531963) (lf 140202833862875) (lf 3277117)) (node (lf 35736342732825) (lf 1581121) (lf 136904835899561) (lf 3391859))) (node (node (node (lf 9463472261) (lf 15436374118) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318609442) (lf 13758931085) (lf 136905708339384)) (node (node (lf 113261375774854) (lf 14362173526) (lf 113261375774854) (lf 113261375774854)) (lf 12953460905) (lf 2039961) (lf 3277077)) (node (lf 12416393353) (lf 35738221977629) (lf 1013431976714698912) (lf 3162443)) (node (lf 303139) (lf 1597507) (lf 13429788191944845393964) (lf 3441023))) (node (node (node (lf 4764852231) (lf 126455112319016) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 14966972615) (lf 1711436586065690684)) (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (lf 1387141674136010772) (lf 68725718605853) (lf 3211559)) (node (lf 51129505521685) (lf 106115557138589) (lf 1062977070778040484) (lf 3277149)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 17114718439) (lf 85772107743256))) (node (node (node (lf 22541666164743) (lf 138550545711156) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 6107619411) (lf 14093884496544365527102)) (node (lf 12147957909) (lf 170428463366166) (lf 139103053652125) (lf 3211569)) (node (lf 10551960966120767406094) (lf 532543) (lf 9076843046387410583718) (lf 3539301)) (node (lf 56628003282983) (lf 7047094281) (lf 1071986469257216176) (lf 139648178307096)))) (node (node (node (node (lf 1335431) (lf 12885426211) (lf 1335431) (lf 1335431)) (lf 10920940892388331913224) (lf 5436448837) (lf 1728691)) (node (node (lf 112710479126669) (lf 15436636262) (lf 112710479126669) (lf 112710479126669)) (lf 11215841098488869093392) (lf 12617996332616565440534) (lf 3449251)) (node (lf 712727) (lf 12685107379) (lf 140202699579599) (lf 3440961)) (node (lf 35736342700049) (lf 1441187619047702560) (lf 909419) (lf 3187075))) (node (node (node (lf 11074117765) (lf 2031779) (lf 11074117765) (lf 11074117765)) (lf 1433763) (lf 5436465223) (lf 8389615675)) (node (node (lf 7674638256168252850316) (lf 139652339056726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 6376104027) (lf 3424537)) (node (lf 3959660571) (lf 68723839311901) (lf 8634112179769926238370) (lf 3293515)) (node (lf 1351843) (lf 811075) (lf 16980484301) (lf 85771570872336))) (node (node (node (lf 9597689991) (lf 138549740404776) (lf 9597689991) (lf 9597689991)) (lf 12684992677) (lf 14966972559) (lf 139104127525053)) (node (node (lf 15944596496389) (lf 138553901154406) (lf 15944596496389) (lf 15944596496389)) (lf 103916265447573) (lf 68725718491165) (lf 3408169)) (node (lf 103914386137229) (lf 139101174472861) (lf 1892455) (lf 3375457)) (node (lf 99517145063557) (lf 5839052807) (lf 17114718383) (lf 98966247473176))) (node (node (node (lf 22541666164741) (lf 117660629778496) (lf 22541666164741) (lf 22541666164741)) (lf 7449468943) (lf 1794259) (lf 1148555360443678910)) (node (lf 12147925125) (lf 136902151184565) (lf 69825498701915) (lf 3375413)) (node (lf 10551960982613441822734) (lf 8523358271) (lf 7047274597) (lf 3457383)) (node (lf 6912598055) (lf 1477237857751449608) (lf 1007715) (lf 98966515908636)))) (node (node (node (node (lf 873787397950718084) (lf 1597603) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521160329) (lf 6241755205) (lf 16712130775)) (node (node (lf 1140973575) (lf 2031811) (lf 1140973575) (lf 1140973575)) (lf 106114751783057) (lf 9076798001593970114710) (lf 3547567)) (node (lf 13745439023113) (lf 9224227824150620029082) (lf 53332689952801) (lf 3547567)) (node (lf 106113677893785) (lf 106115691389105) (lf 1958123) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 17046986878) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925307) (lf 7449731143) (lf 16980599003)) (node (node (lf 1543675923) (lf 15772418144) (lf 1543675923) (lf 1543675923)) (lf 417811) (lf 14967087323) (lf 3244315)) (node (lf 120407060603027) (lf 95509714816837451367415836) (lf 13134568226422340206628) (lf 3408215)) (node (lf 1351717) (lf 1859779) (lf 139104127590573) (lf 98965710602256))) (node (node (node (lf 10134610055) (lf 13087703092) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 6510223377) (lf 1139548160517701820)) (node (node (lf 10182728842672787832836) (lf 16912449643) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 828761849185206420) (lf 15101305037) (lf 3522857)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 13208337187768711561254) (lf 3490145)) (node (lf 125906229436549) (lf 127008023109831) (lf 131407143362735) (lf 117657945423896))) (node (node (node (lf 1677860873) (lf 12885778496) (lf 1677860873) (lf 1677860873)) (lf 12819226791) (lf 1728709) (lf 9408965512754617893054)) (node (lf 47830433718291) (lf 106115288604825) (lf 6510338135) (lf 3506485)) (node (lf 4362346525) (lf 8523341871) (lf 15638257893) (lf 3309933)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 811059) (lf 117658213859356)))) (node (node (node (node (lf 2483200005) (lf 15033720928) (lf 2483200005) (lf 2483200005)) (lf 8560118005452542083208) (lf 14832771277) (lf 16712130793)) (node (node (lf 96216999387271) (lf 17047249022) (lf 96216999387271) (lf 96216999387271)) (lf 11879686313) (lf 16711950551) (lf 3326223)) (node (lf 1261025489527685128) (lf 68723839311931) (lf 1585320401457250336) (lf 3408201)) (node (lf 106113677861009) (lf 869299194305118368) (lf 68726792429645) (lf 3539325))) (node (node (node (lf 2617319431) (lf 13087604776) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 14027448519) (lf 16846119099)) (node (node (lf 10134659219) (lf 126459138850916) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 9224371956933029675162) (lf 3522847)) (node (lf 33537051025429) (lf 103916399665309) (lf 130307766132901) (lf 3539287)) (node (lf 55528894308389) (lf 11953940561512599404548) (lf 69826438291503) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 14027432081) (lf 1720444884832075870)) (node (node (lf 12147925139) (lf 16913465468) (lf 12147925139) (lf 12147925139)) (lf 4228177943) (lf 139103322218653) (lf 3260715)) (node (lf 6375858203) (lf 4362592315) (lf 131407143297191) (lf 3391845)) (node (lf 8412526037914533249156) (lf 963883583311200390) (lf 15906709713) (lf 10201423896))) (node (node (node (lf 92919001325703) (lf 139650862661696) (lf 92919001325703) (lf 92919001325703)) (lf 8781505959783715618958) (lf 14832672917) (lf 3227907)) (node (lf 1677910023) (lf 864792845361676440) (lf 69825364451415) (lf 3424567)) (node (lf 6509830169) (lf 105565935583406) (lf 15638257833) (lf 3309935)) (node (lf 1035923583015338118) (lf 1925325) (lf 2023651) (lf 10469859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23960bb8367071d 0x200a473c3cd090d 0xc9c32b88e989ca 0x1e343a948eb8632) (w 0x23be28e88ed8d5e 0xde4478c62b0cc5 0xdec1be823891e7 0x23d62f8866286f7)) (q (w 0x12323afc7970ebd 0x23de35586990e6a 0x23ee27b88f9823e 0x123247ec4270125) (w 0xbb416a48ff89ee 0x240e3d187349203 0x1c0c2ab85f705c9 0x1cf434986950ede))) (q (q (w 0x15cc0f5848d0e76 0x1e8c37d4693879a 0xb8c483c6ab120b 0x23ca484c2b10236) (w 0x1e5c3ca490b89fa 0x12487c751121b 0xb82488c06700de 0x71c113837703ca)) (q (w 0x19ec34086c10dba 0x244e00286790cfe 0x2b248ac1030235 0x28620580950142) (w 0x122448bc9030d55 0x246e03b811f1233 0x247633185f305c5 0x1a3c34a87a70e06)))) (q (q (q (w 0x122248fc7390e7a 0xac417149218bf2 0x18d43284923821e 0x249e3d187a0924b) (w 0x141432486630f26 0x34416149298c56 0x24b62fc83271257 0x20ea47fc0fd11fd)) (q (w 0x1942497c87b05fa 0x18d432a49318bfa 0x24d63cb870c9267 0x249249bc2fb125d) (w 0x1e4439449398b52 0x24f61fb869b1277 0x24bc49b82f71099 0x24de3d1874e925f))) (q (q (w 0x250628f893f8f42 0x1e1634c87850bf5 0xbc617882f51099 0x1cea379c78d0de5) (w 0x1bba4a1c76f0f06 0x24dc39a4945920a 0x1d5a4a3c487126f 0x252638987578eb2)) (q (w 0x24d4378494b8a3e 0x1f4417c87e2929b 0x197a4a7c92f0f9a 0xbf443249518be2) (w 0x194a178c2f11072 0xda433149538c6a 0x255e3d1870a92ab 0xb524acc9050e15))))) (q (q (q (q (w 0xa7411c495b8c06 0x257e37d82e092bb 0x25863098617115d 0x19624b1c0e710c9) (w 0x25641c849658b52 0x1b843a6872e92cf 0xb524b4c22707ee 0x17924b5c0df0576)) (q (w 0x19524b6c5a90b9e 0xc6432a496f8692 0x89c34486e292e3 0x25ce47a84868dc7) (w 0x19524bac5f70a71 0x18e411c497786aa 0x147c4a4839092f3 0x25f6124823892f7))) (q (q (w 0x5a4bfc7970de1 0x196244bc82f112e 0x1bda273c4e70b5e 0xd5416a49818eb2) (w 0x255c3d0498381da 0x2616309862692af 0x87a4c3c2f30c4d 0x19624c4c1af0362)) (q (w 0x1e8c3b4498b8b3a 0x263e3188662931b 0x89a4c8c5a90bc5 0x136449946e18dc2) (w 0x265647a84889327 0x1cd634c87350f42 0xe924cbc2530bc9 0xe3a4ccc197069e)))) (q (q (q (w 0x1bec172499b92b2 0x1334324499d8d32 0x26861b482e0933f 0xb824d1c70b071d) (w 0x1e524d2c3691336 0x269e1c78935926a 0x26a6368878d0e1d 0x14724d5c63f0c21)) (q (w 0x24ec3bc49ad830a 0xdb449dc5c307ee 0x1e9c39e8972935f 0x1bfc381868f0d2a) (w 0x1a3e1b484f505c2 0x1e9c34ac78d0e71 0x17cc2fc8955090e 0xe42347c4f50d1e))) (q (q (w 0x25ce0c2873986de 0x1d4c390c78d0e41 0x147c4d9c3ef1363 0x26de31a866c936b) (w 0x1e9c37fc78d0dfd 0x26ee33182e11373 0x1b744dec78b0cfd 0xd4c11c49bf800a)) (q (w 0x1b463c686d09383 0x23c24e0c3411381 0x26f439549c386de 0x19224dec3f7000a) (w 0x19224e2c68d0f2a 0x272629089c7921e 0x121a4e5c2b10581 0x16d42a349cd89ea)))))) (q (q (q (q (q (w 0x274615882e0939f 0x274e1a183570471 0x147c4eac93f0cc5 0x1a1a4ebc36f09fa) (w 0x6c40fe46878d12 0x1cf63ac873c8d13 0x6fc10449d98e06 0x27761b489d093b7)) (q (w 0x17924efc6370c21 0x11442f549e18b3a 0x13f41bc89ba93c7 0x243c29049e58c56) (w 0x6fc2ba8538921f 0x27a64a4838e93cf 0x251c28e49eb8a3a 0x27b61d983de928f))) (q (q (w 0x16ac2a249ef888e 0x27ce18c83a093e3 0xe3a4d3c9a70c91 0x27d6161894d929a) (w 0x178a4fbc9c70a39 0x14724fcc5eb049a 0x27f647f89fb926e 0x14424ffc9d90919)) (q (w 0x27e42dc4a018c76 0x84c0fe4a038bc6 0x18f411c4a0584e2 0x282649a8646940f) (w 0x1234505c9d905c9 0x17aa506c1030562 0xf7e1ef8a0f887e 0x6c41d981fd04e2)))) (q (q (q (w 0xecc1ef41fd80be 0x5fc07e88fa87bf 0x15742af81fc91f7 0x7f410983de83fb) (w 0x7f62ae855f00be 0x4842afc6970d69 0x189c24d81fc8d6b 0x120fec55d0c2a)) (q (w 0x257a2aec6810cfe 0x118c2f1495f8d32 0x23be47781209423 0x284e03d817f09fa) (w 0x17942f584210b71 0x285e2ba83ec942b 0x26aa50cc075023d 0x1ec50b49ab88e6))) (q (q (w 0x1b5e34b86d6942f 0x8e2382c6970e09 0x1a5c37c4a1b83ee 0x1be64df82268d2f) (w 0x89a4dfc9b10a41 0x17bc29a46dd8dba 0x287e03d83ec943b 0x8e2395c72b07ed)) (q (w 0xcfc11c4a218672 0x115c3e2435186a2 0x2896115837e9447 0x1ab2513c5a90a8d) (w 0x1b3a514c6f10f2e 0x93c16a4a2b8ebe 0xda44b389a0945b 0x1c8e3c1872292cf))))) (q (q (q (q (w 0x31415e4a2f8d62 0x28c62f98954818b 0x1a6437d87a11342 0x64c28f874f0d33) (w 0x28ce15782d88f43 0x1ed251ac70f0721 0x148251bc07b00ee 0x244251cc12111da)) (q (w 0x151a51dc6810cfe 0x3ec1734a3d8b6e 0x290630a8626947f 0x290e0c981890fe1) (w 0x47a522c5f30cc5 0x19e40024a47920e 0xde451f46798cf6 0x292648186ee8cf7))) (q (q (w 0x1ac4369c7830da5 0x29360c4851c9497 0xac4505ca0b0915 0x5fc48a4a4f8206) (w 0x281e2cd8a0694a3 0x14529c0ff023d 0x19fe340867f1222 0x1c3c340c78d0d5d)) (q (w 0x24461b382e68d5f 0x281252ac6350cdd 0x126c4f64a058362 0x296651482c494af) (w 0x1c40904a5b8242 0x297e15882e494bb 0xfaa530c1490a39 0x1472531c4810772)))) (q (q (q (w 0xf0c2a44a658e9e 0x29a62fc848a94cf 0x29ae1c986af023d 0x269a536c07b023d) (w 0x47a537c62b06d2 0x13345324a7181f6 0x34c0904a658312 0x6fc2ba820a94e7)) (q (w 0x29de07d899c94eb 0x192253cc08d015d 0x1bc43ca82c30be6 0x2604161468d8d1a) (w 0x24dc28f46f18d66 0x28bc08f4795891a 0x28be27b87949303 0x29ee42084f510a1))) (q (q (w 0x1b3235ac6b50eb5 0x1bee37d8a7d8f46 0xb0253fc1e313c9 0xc4c308494d929a) (w 0x115428c4a81862a 0xba44ec848a9507 0x28861a28a20950b 0xb9a543c9450585)) (q (w 0x2552544c39112b2 0x17dc29b4a8b8a0a 0x10842f24a8d858a 0x291c51f4a8f8bd6) (w 0x482548c0fb148f 0x1ec1064a939496 0x154c2f78666952b 0xf34282848c952f))))))) (q (q (q (q (q (q (w 0x122c2fa85529533 0xe7c14b8a209537 0x160c3134a9d8746 0xe94150837a953f) (w 0x9241694aa1873e 0x2a8e12686530c12 0x25a2552c2990745 0x189a553c12f0262)) (q (w 0x2aae30a8aa98afa 0x18542bc852d0acd 0xe9412482da955b 0xcec1a58238955f) (w 0x2ace15183a49563 0xb4a55ac9430915 0x2ade11582b903ba 0x155a55cc19d0749))) (q (q (w 0xd145594abb8bea 0x1d863c687609567 0x121a55ec59d0ca5 0x1e0c3b74abf8e76) (w 0x1da653e87688edf 0x4b404b80990df1 0x5d40b4816d025e 0x2661e3856a812f)) (q (w 0x1d8a53ec35d11e1 0x182416a47638f06 0x78c1e385669583 0x2b161dc85389587) (w 0xa6014802b05b5 0x25f2563c5a90ca5 0xb5416d82b904e6 0x1814337497d874a)))) (q (q (q (w 0x2a92564c6190ad6 0x18341694aa586f6 0x2b362e3866c9597 0x19ba567c60d05ad) (w 0x10ac04a427584ea 0x1a1e343800495a3 0xd6a569c6190ac5 0x14ac2aa4ad58462)) (q (w 0x28b651682d695af 0x44a56cc5a90a95 0x1c52089c009000e 0xbc0ae47158e2e) (w 0x2b76291866c95b7 0x2b7e1e6852b0aad 0x2aa570ca070cdd 0x1db2571c05300b2))) (q (q (w 0xcf411c476d8f1a 0x14b42b0478d869a 0x1afe38b86be95cb 0x2a2a38bc62b0cc1) (w 0x173c5034ae78c56 0x19c2574c6750ce2 0x17cc31482e306ba 0x1944302854a95d7)) (q (w 0x18242ca86528a97 0xd241cf82d512fa 0x19cc2fe867492fb 0xbc12881dc8ce7) (w 0x23f601888fc8ceb 0xaf233ac1af0ce9 0x165c2ec42bd8366 0xf861d983e08bb3))))) (q (q (q (q (w 0xf12297c3b70a5d 0x6c40ff43c58762 0x16e62ca85b883ff 0x7620eec1af03b9) (w 0x6bc0ef41d9835e 0x7860d781e083bf 0x3120edc1af03b5 0x16342d340c58626)) (q (w 0x16962c685a48627 0x11aa0f9c1a903e5 0xea41df446b875a 0xf561d583d4877f) (w 0x170a2d3c58f0b89 0x69c0e345c38b1e 0x7260d381c8838f 0x2a622e2c56f15bd))) (q (q (w 0x43c4884a9981fa 0x2a8e1a98aa295bf 0x28255bc235156d 0x69c48940a18022) (w 0x1a1634280049227 0x1233ec67d0009 0x1a4401240058d06 0x9634580248d07)) (q (w 0x89a05ec6a30179 0x1b6c113468b8db2 0x89e36f82268d23 0xfda351c72707ed) (w 0x1cb41fb46d98e52 0x1b7e39783f68db7 0x11aa1fbc73107ed 0x1d0425a446b8e66)))) (q (q (q (w 0x12d63a184b48e4f 0x17ea394c7870bf5 0x1e8c35c45fb8f12 0x2f63d180bc8d73) (w 0x1ca2393c7970e4d 0x1e0c35047298f2e 0x1a0e3c186828d43 0x1af2359c7590d65)) (q (w 0x1e3c34546bd8eb2 0x1a8e3c786a28d17 0x1a4233ec7910cf9 0x1e4436c46918f22) (w 0x1b0e3c586c28db3 0x1c6a364c78b0d91 0x1df4002471b8f16 0x89e3be8226800b))) (q (q (w 0x1a7236dc77d0db5 0x1d34354469d8e9a 0x1cb63a687488d53 0x1b7a342c74d0d09) (w 0x1c2434f46df8e9a 0x1bb638486ec8d3f 0x5a200c401002d 0xec400b43b5876a)) (q (w 0x1c2644980168763 0x5a1d3c3a7002d 0xedc00b43b38766 0xfee1fd8016876f) (w 0x5a203c407002d 0x222c00b472f907e 0x1cce43680168e63 0x5a3a0c89b002d)))))) (q (q (q (q (q (w 0x220c00b4743913e 0x1d3644780168e93 0x5a3acc7d5002d 0x215c00b477d910e) (w 0x1e1e3de80168f07 0x102a00bc7f5002d 0x205c2054015802a 0x36006840a8f13)) (q (w 0x1e22008c0110815 0x6d4297440b9056 0x3160d980c48a5f 0xe9a384c8290e11) (w 0x6d41db43a7902a 0x1cbe404872e876f 0x1cca398c8230e61 0x20cc3a047339022))) (q (q (w 0x1d0e41b87428e83 0x1d323a4c81b0e91 0x1f2c3ac474d904e 0x1df640f877c8eb3) (w 0x1e1a3c1c80d0f05 0x1fac00b47878f66 0x1e260c289d6802f 0x2a32050c0070141)) (q (w 0x25641c5478b837e 0x14ea3c7c3671246 0x25d41604791837e 0xac0ee4797837e) (w 0x1e5a3d1c2d7145a 0x225a3cbc97f0ebe 0x23540068011002a 0x1ef63af85368f67)))) (q (q (q (w 0x1f561b3810f05c5 0x1fd63d5870505c5 0x20562d5845d0bc5 0xb5240bc2570ca9) (w 0x182431e8a2d06b6 0x20ae15d82d69053 0x10644b4483383a2 0x14dc29c858d0482)) (q (w 0x20fe1e6885e8833 0x26dc338827d06fd 0xf3c2ae48578c6a 0x21b6244848d08d2) (w 0x1e3a441c1cf05ad 0x2a1c491478f864e 0x1962443c3670562 0x3ec171488b89ca))) (q (q (w 0x224e1be83a2911f 0xb8a44dc3b90901 0xc641c9489f855e 0x9cc13d80aa93af) (w 0x2a3601982d2950f 0x8e455bcab70572 0xe941cf8aa304e6 0x26fc1f84aed92fa)) (q (w 0x19541268978937f 0x7b437c424d8cb2 0x18d4338497983ce 0x2bb61a48aec95df) (w 0x77244fc0fb113d 0xb4c16a803304a6 0x2bc632c86550c12 0x2ade15c8ab705a9))))) (q (q (q (q (w 0xa8615082970471 0x263a579c0f50ab9 0x33c090498f89de 0x2bde0f58ad695eb) (w 0x83257cc4f10a39 0x26f257dc11f05be 0xad437c49bd81ea 0x2bf610582e10382)) (q (w 0x2bfe0d481a70411 0x20bc46a82a10f85 0x1b5c2af8afa8543 0x1bc033868695f7) (w 0x24fe49f851c9603 0x1a1c15a80f505c5 0x6ec0f481e50dc6 0x2c0e107820d0382))) (q (q (w 0x3d4582c2b705c5 0x2c1c5808b02960f 0x2c0e277851c9603 0x1ca2584c61b15dd) (w 0x83c10682dd0a66 0x14343d942dd823e 0x2954584844d0a67 0x17e41714b0b8c36)) (q (w 0x2c3e31c8654961b 0x89e19b82270e0d 0x3fc19bc0050d4d 0x83c583801f01b2) (w 0x1c1457d8121023e 0x2c0a353c6d70abe 0x109c04a4707898a 0x2c4601a83c49607)))) (q (q (q (w 0x2c4e07a80c90235 0xd9457d8a3b0db9 0xe4c195839106be 0x2c4c36b8aff0e2a) (w 0x10945884a3b8abe 0x2c460f5855695f7 0x2c4e1bc84fd0cc9 0x2c0258acb0107ed)) (q (w 0x195258bc7050dae 0x18d44a98b0b0852 0x10a426987b29633 0x2c6e31a89530caa) (w 0x1cca58ec0c90d09 0x2c7e0068011002a 0xb92590c5f305c1 0x443a14b2383d2))) (q (q (w 0x2aa592c8dd001a 0x19c5294b27811a 0x6b429b88209653 0x3fc5794b2b834e) (w 0x198c49386aa95e7 0x1eac35f8168965b 0x1c14493891c965f 0x235a48ec75b0e9e)) (q (w 0x2cc62c685930c8e 0x120421380310789 0x1912599c0ed02ba 0x18bc3244b358b26) (w 0x98413286608c5f 0x2ce60638120966f 0x82a59dc30505b5 0x157c033811f0092)))))))) (q (q (q (q (q (q (q (w 0x1dd41894b3d8dae 0x90420983138d46 0x16341894b3f8b1a 0x2c8459b43138482) (w 0x197a590c26104be 0x1a2c3724b418b86 0x14ea5a2c2911687 0x8141724b478042)) (q (w 0x8162af8705023e 0x285a5a4c0210241 0x29c25a5c3ab0752 0xfda5a6c55f00f6) (w 0xb9a376c2910dda 0x82a5a7c26104be 0x9841704b518382 0x2cd62c68b3496a7))) (q (q (w 0x2d560d481a70415 0x2d525abc23f0c99 0xc7c3174b5580f6 0x2d6e2e385e896b3) (w 0x167c2078a1d0c89 0xcde19b80d8943b 0x147259dc1b71675 0x12c2ab4b5d82fe)) (q (w 0x99412f8ad68097 0x10d421d855296bf 0xcdc03d8120886b 0x2d260378b488877) (w 0x48408f80b70d0d 0x12a103c2070382 0x1574374404b8092 0x2d8e2e385ea96c3)))) (q (q (q (w 0x1caa5a3c1c1168d 0x2d9e22a8b6588a6 0x2da620b841b0a75 0x15743a380c909a1) (w 0x8125b5c72b0db6 0x17dc2c88b49137a 0xc4c59585370a76 0x8162af8b3d16d2)) (q (w 0xc4e16c86090ca9 0x16462c9858f0cbd 0x164e1b186330cc5 0x26f6130826302d9) (w 0x19ca595c41b0a69 0x157c5384b3d8b8e 0x2db6236848096d3 0x197a5b7c07b07dd))) (q (q (w 0x2dc627c851f0866 0xfba5b9c363071d 0x2dc19b4b7588a6 0x2de601a83b096ef) (w 0x2dee18f8361071d 0x2df616f8643071d 0x596130826302c9 0x772131c1eb0415)) (q (w 0x7c1054b7f8b62 0x2d5e1208b569703 0x2e0e0e0806f041d 0xe425c2c36b0721) (w 0x1245bb4b8786ce 0x2bfc106811f0242 0x2e26359811a95ff 0x46a5c5c0ef0e81))))) (q (q (q (q (w 0x17bc5b84b8d81f6 0x83c0638b3a971f 0x114c28f4b3b8242 0x56c00481389723) (w 0x11b407684809727 0x2de60d78b78972b 0x2cea5cbcb8315fd 0x80408a855f0dae)) (q (w 0x2c7e43c8b1e9677 0x19825ccc77b0b85 0x3ec1724b9b8c66 0x2e7e27883f6973b) (w 0x2e861a985b112a5 0x16925d1cab70471 0x170a3bbc6df0eee 0x1c6c3954ba58f02))) (q (q (w 0x23b408f4ba787aa 0x2dce18f8b729753 0x2eae14182870dc1 0x5400680110e91) (w 0x26c41f84bad9152 0x1b445cb49b18a3e 0x2e5e1c9870f0d02 0x2ebe38589270cc5)) (q (w 0x4845a480b701b1 0x4ec03d89bf023e 0x1aa43ad855f057e 0x1d444868b591756) (w 0x36641688d30a42 0x25a45ac893516f5 0x11545a4c4f10d53 0x2d6449a8b729763)))) (q (q (q (w 0xe444d4820c926b 0x2d1c5be820a9767 0x47c0908b770382 0x157c36b875f1652) (w 0xfc4392871f0e2a 0x200c5ca83b900f6 0xafc26084cd0a2a 0x23925bbc895105a)) (q (w 0x200c197875b0e2a 0x157206cc52101b2 0x2d4616f86dd16a2 0xa1c06c84311761) (w 0x2254469882d0506 0x2314455887b16ee 0x1aa40f28b9c81b3 0x19342f9862d0b42))) (q (q (w 0x1d7c4868a1d0c92 0xe4c385870d120a 0x28ec57f46a98862 0x1d6c1de855f0dae) (w 0x287603d8521137e 0x28ee0f283651765 0x1154354832d1692 0x36403d8a1d0862)) (q (w 0x234c41682bf16ee 0x21ec46288ab112a 0x1c3c3408a7081b3 0x1aa618f835f071e) (w 0x28ec5cb832d0dc1 0x114c36f86a91756 0x2db41dc807b1362 0x1324261880301da)))))) (q (q (q (q (q (w 0x20b415f84c1099a 0x1d6a50ec89511a6 0x36450e851d169a 0x36643d88ab118a) (w 0x1c943548bab162d 0x145436f83f707e2 0x130c264836909f2 0x2dcc5d546a980f6)) (q (w 0x114c38a86a70dbe 0x28764aa89b10f56 0x7040378b470d05 0x14842ae840f082a) (w 0x1d843ab8b071652 0x1e6c3ce87050abe 0x167c322879f0f32 0xa0c14386dd12d2))) (q (q (w 0x2c042cf83f6882b 0x241448686d10c8a 0xe44385870d0e1e 0x18ac27c84ef082a) (w 0x255220ac93506d2 0x200a341c415127e 0x15d406c4761865e 0x1c541c740d9918a)) (q (w 0x1c544eb8b3a8f33 0x1e7e23684968f37 0x1b8249ac9b30a41 0xe4c1b1836d0656) (w 0x2ebc1c749b38722 0x18cc268831d13af 0x1a8c4b4874506c6 0x157c59c8b6c95ff)))) (q (q (q (w 0x147c4d8875b0772 0x2ce63d586629603 0x2e0c106804916d5 0x1a04368811f0242) (w 0x1d1426889b30e1e 0x1ec2ba86a30dbe 0x164e2c989689367 0x194259dc9c11745)) (q (w 0x1ecc2d785e9083e 0x19bc286850f04e6 0x2e8459d85cf136e 0x2354417861b0c6a) (w 0x1c3c1c74b3b91be 0x2c1c33f4b478d02 0xeec382855f0e56 0x14844df875b077a))) (q (q (w 0x2bfa33fc07b0aea 0x227a57fc2870506 0x200c3d589830e0a 0x20b457f84c5131e) (w 0xda446f889511a6 0x227e1008b3b11c2 0x263c48286d11629 0xe443d5870b0e1e)) (q (w 0x1044229889f0f36 0x234c41684c11602 0x1ec4628575112a 0x238427e887b06d2) (w 0x80408a83051676 0x2eac0678684913f 0xa1c4aa8633044e 0x2c1c59481210506))))) (q (q (q (q (w 0x157c3cd8927071e 0x1d6c3a787150e0a 0xda427e889f0a3a 0x1ec1828b3b11c2) (w 0x80415f81150aea 0x231444a88d3105a 0x36606c887b1156 0x19923cdc6af0241)) (q (w 0xdbc44fc39112ae 0x2bfe34d809c9307 0x24144938a3105c5 0xfc407d89809463) (w 0x14544018b950772 0x1bb258ac4c1099a 0x2d3c290845708aa 0x2434482875316ae))) (q (q (w 0x47c35686ab0d02 0x234c07d84f109f6 0x2c5403d8387112a 0x1bb603d88c50aea) (w 0x233258ac37b15d1 0x7ac228859d16b6 0x2bac10685210c8a 0x243448286d30ea6)) (q (w 0x1ab435586b10d02 0xeec5d34aeb823e 0xfc41f781eb03d2 0x1ac43698723041a) (w 0x3ec27884fb023e 0x83259dc07b0aea 0x7ac57b8b498ed2 0x2d362dd85c7119a)))) (q (q (q (w 0x3ec59d851515d5 0x15d444a88d30dda 0x2c54151807b118a 0x2384455861b09d6) (w 0x1bb606c882f11aa 0x2c543768ba111bd 0x186c46a882f09d6 0x1bb606c88e11156)) (q (w 0x2bae358872307e1 0x3ec3e1811f08ae 0x2e5459983b90332 0x1334401846d068e) (w 0x17bc3254b3b8982 0x90411e823f0a6e 0x1b625adc90d0ebe 0xdc437381690266))) (q (q (w 0x11545ad8b450522 0x26f428d845708a6 0x1aac34086b90ea6 0x2cec07d811f0d5a) (w 0xe1c44a88d3105a 0x4ce03d88c50aea 0xa8c14c837b15c1 0x1ecc1eb856a95c3)) (q (w 0x19b42d986050c76 0x186c46a882f162a 0xdec2488ac896b7 0x143428787b30b66) (w 0x114446685e916b6 0x83428d81e303d6 0x1ac434086d30ea6 0x186c2ba8b4d15c2))))))) (q (q (q (q (q (q (w 0x2cec538882f11aa 0x1ec46285750266 0x2e841bd8b188267 0x1bb409988df0692) (w 0x22ac46a882f11c2 0xef41f6413381b2 0x14e4515820a8ddb 0xf54515c52b03d6)) (q (w 0x13f40994b1987da 0x115c0cc87c29677 0x11b458083471666 0x2c0626084cd1006) (w 0x1684136837316a1 0x191432f88f101ea 0x24344938b29023e 0x1d443a7855f0dae))) (q (q (w 0x2cec580851d0eb6 0x2254469882d0c56 0x23142ba80d91156 0xf52580c13300f6) (w 0x263457b871b1652 0x1d3c32e872b0abe 0x148433f83bb0eb6 0x1ec2ba8935137e)) (q (w 0x47a33fc4ef09f2 0x18a41bc80fb165a 0x26fe03d84c10caa 0x1ec28d8b690eb5) (w 0x1a743bf85c2965b 0x7942f9809d0cce 0x19ec171804503d6 0x1ae4482892702da)))) (q (q (q (w 0xde407d811f0d56 0x26fc596845708a6 0x2c0446f83491676 0x11606c807b0266) (w 0x19ea06cc5bb0cbd 0x8e2099c11f120e 0x18e42b3856104f2 0x196432a85b10c0a)) (q (w 0x4ce07d8132937f 0x26e44854b0183d6 0x11233dc67b165b 0x18e4329404582fe) (w 0x24fe49f88f09677 0x15a25a6c907160d 0x16c43294b518b96 0x27da5adc2391382))) (q (q (w 0x2dde27e8b698c56 0x158a5bec00d0789 0x15f42e3866d0c0a 0x19b430285609707) (w 0x15f45c185c703fa 0x2e5e38287729707 0x269e266832f134d 0x1b7a504ca09071d)) (q (w 0x10525cec4f909de 0x82a20ac5750d52 0x1b5c58b8b29040e 0xa0c51d42078abe) (w 0x28ee48382e68d53 0x2e8e27c84ef0e55 0x157c36b8bab05b9 0x1eac3d285f9056a))))) (q (q (q (q (w 0x1cac318898f1376 0x1a145d187a108a6 0x15d41de83bb15e6 0xda452380ff01ea) (w 0x1b5c1438afc85bb 0x132c39286a70e0a 0x1aa422a867f07e2 0x291c07f80f50aea)) (q (w 0x2c625d3c2dd06d2 0x2bcc10381c10e4a 0x2e9c5d183f70e36 0x3fc2ba84f909de) (w 0x81e16e8369148e 0x1d7c29c81bb15f9 0x1e942fb87050dae 0x2bf633189bb0f56))) (q (q (w 0x26944b3823f12d1 0x2bf42f986330c62 0x81c3d0845308aa 0x291c07a80ff05ba) (w 0x81e2ba86a906d2 0x2bcc2ae8b4d023d 0x484530843a8f43 0x157c3ab838f160e)) (q (w 0x1eac3d487150e0a 0x10dc22989b48877 0x10ec4c786650e56 0xef41dd87a11746) (w 0x2eaa21dc3690aea 0x1c7458b89271736 0x170c1ea8a170e4a 0x2e8c1fb877f0e36)))) (q (q (q (w 0x13e41b48575173a 0x80c10243d589de 0x1c9438f86a70ebe 0x115433f83f10996) (w 0x1aa427c84ef07aa 0x7a421d81eb0aea 0x1c1c1134205840e 0x1ea4183875712d2)) (q (w 0x16ec2e586650472 0xa042f685eb0b62 0x89e1c78391047e 0x1b32183c49b0089) (w 0xd9c54843d592be 0x237400a8b248cff 0x1c6e1ea820a8d4f 0x19923d0c35d1521))) (q (q (w 0x2d242ab49678f56 0x29862b8852b03d6 0x834525ca4b023d 0x2bf6260851c9523) (w 0x8e258bc4490ced 0x237258cc2a30532 0xb4a592c59b0cda 0x2c925a4c1b3035e)) (q (w 0x2e841bd4b258b2e 0x2e6e30482d6969b 0x147a5d3cb190739 0x19ba5d7c12111da) (w 0x5a5d8c9f70c52 0x1a0a5dac0ed01de 0x241417146838c56 0xe3c2f98bb78e16)))))) (q (q (q (q (q (w 0x37c1d94bb9934e 0x2ed606f8bb49777 0x1a22518c3691461 0x2ef62b3856104f2) (w 0x14ba51ac6811469 0x7ac33d452f8b32 0x2f060f58bb2977f 0x822546ca8d05a9)) (q (w 0xc6455e4bc383d6 0x2f16315865e957b 0x1154256893d0139 0xfbc288845708a6) (w 0x15a40b683c7088e 0x22945c185c709d6 0x7940f486b90e46 0x1aac35881e303d6))) (q (q (w 0x3ec1b3811f148e 0x64c45388810a26 0x57249ec61300f6 0x173c3374bc7811e) (w 0x16bc27089249793 0x15d449e886e9797 0x24f618380451146 0x19fa515c3b91455)) (q (w 0x1ec0c98bcd83d6 0x1142be88a510de 0xb5249ec307127a 0x28725e7c0ed06a2) (w 0xda44d3807b082a 0x1a0c26184c90c56 0x10ea20ac1930aea 0xafc20a82dd03d2)))) (q (q (q (w 0x64c45388811032 0x24f445788a300f6 0x26ca16ec30710de 0x263c2c9851d050e) (w 0x1c2c38989270eae 0x11442298455044e 0x7a4452843b1362 0x22a4102820703d6)) (q (w 0x229c44088191036 0x15d403d86a9115a 0xb741b481931146 0x21bc49e88af057e) (w 0x7ac1034205860e 0xafc102857d114a 0x229c4408819008a 0x22bc451807b0326))) (q (q (w 0x816183886f127a 0x2292103c4fd1305 0x189c30a8961177e 0x11410282ef060e) (w 0x6dc5158480844f 0x3b416a82db0c1e 0x130426687f7068e 0x173c2758bb085bb)) (q (w 0xc641a28a21162a 0x17745704415873a 0x22a430987a1082a 0x22ba20ac2ef1036) (w 0xb740f584150cf6 0x15b42be88a500f6 0x2adc5d342dd85de 0x228c16e8226882b))))) (q (q (q (q (w 0x114183820502fe 0x2a345bf82d2844f 0xb762fe86030ca6 0x1c6a21dc6fb0415) (w 0xb5416d82af036e 0x229403d847b03d6 0xb74313856d0afa 0xd24578841506ba)) (q (w 0x22a41008227115a 0x81417783071036 0xa145c24045808a 0xd945af8390840b) (w 0xeec2cf8534844f 0x3ec1b382e2850b 0x105621283c4860f 0x1a0e22984fb0a3d))) (q (q (w 0x2ee2354c4350a3d 0x5b237dc0fb06ce 0xa3a38dc0fb06ce 0x7bc17047a19686) (w 0x7c4172493d86ca 0x1b8436e868515e6 0x10cc21785529307 0x20439946a98d52)) (q (w 0x1de42d3408180fa 0xa2614483929367 0x158a488c0fb1221 0x28ae2b08a1d83fa) (w 0xca43234b438c26 0x2e1622b851e96ff 0x9c04a4ba78322 0xe0a013c0af0162)))) (q (q (q (w 0x2aba04ac3810462 0x19421c0c37b068a 0x2abe31b83838b52 0x2ec630c85c715c1) (w 0x12225dcc3cd1369 0x24dc2444bbf8be2 0x176c4a94bd18a3a 0x29542e7878d073a)) (q (w 0x2f562d8865897a7 0xe7a5ebc5f113ed 0x2f425eccab306f6 0x2f764fb8bdb8be2) (w 0x772487c90f0c99 0x11bc2404a2d945a 0x2aee55d88e697bf 0x2f862d681d50a8d))) (q (q (w 0x2f8e0c284f70a3d 0x15125f2c52d0a8d 0x2f4a5f3c5790a5a 0x11442f44b4d969a) (w 0x2fae1e6848c97d3 0x24ca5f6c613153d 0x2fc61a78bef89ca 0x28aa4eac9d50a39)) (q (w 0x2fce30a85790a5a 0x2fd630a85790c4d 0x21b407b81010d0d 0x154a5fbc72b07ee) (w 0x2a7a5fcc48d1286 0x155a5fdc5a91262 0xa40564bfd9286 0x2bba014c27b03ba))))))))) (q (q (q (q (q (q (q (q (w 0xa641ce4bff8c26 0x240c4c68a9a9803 0x300e26c86589537 0x13b4602c46717a1) (w 0x2d5c1c94c078986 0x122a604c32d16af 0x14b43084c0b8206 0x303e15882c2981b)) (q (w 0xb0c5c4cb890ded 0x29be0c38a6e9823 0x1eac35f837902d1 0x1482609c90b09fa) (w 0xa943dd4c158312 0x305e03180770442 0xb6c16a82bb16f1 0x306e15887d49833))) (q (q (w 0x46a60ec0d10235 0x30642404c1f8326 0x47c03d883c9833 0xc1c4354c2185e6) (w 0x13d41b4891e9847 0x2234588883c984b 0xeac2b6857d0b12 0x302a613c76f075e)) (q (w 0x19ca614c3ad0756 0x11842934c2b8b9e 0x2b3630c8acc985b 0x1962617c50b0ce5) (w 0xeac5884c31869e 0xd3c32a4c33875e 0x30de2728656986b 0x18d461cc34d0ca5)))) (q (q (q (w 0xbbc54645b78b6e 0x245e48b811a951b 0x30f60688c3b91fe 0xd9c07d891d0a39) (w 0x245c2474c3f8326 0x2154081818901a2 0xeac17d82ef0fa6 0xbbc16a448f875a)) (q (w 0x3106158888e922f 0x30ca621c2a90441 0x64c4354c338ae6 0x2ede5db838e988b) (w 0x1c14623c3791881 0xeb415885fa9893 0x47a2fdc62b075e 0x1af43814c4b82fa))) (q (q (w 0xc1c1b38169189b 0xbe46114c4f81f6 0x2e0e30a8b829847 0xeb41d58c27157d) (w 0x30841778c44957f 0xd3c4b288889843 0x20f43f989e709ca 0xda443582f9091e)) (q (w 0xac42fd82e31132 0x157c3af8c2110aa 0x1cdc39e86270e0a 0x27340818abf0e7e) (w 0x129c44287d309ea 0xea41d683ab0946 0x123e4408615075e 0x2d0a2fdc5c71685))))) (q (q (q (q (w 0x151a3f9c66f0c0a 0x279e3298899859a 0x1a3a55fc077023d 0xaa42f54c2183d6) (w 0x115c2dd87bb188b 0xeac1f4855308a2 0xb8a1d4c3af0752 0xe3a1d7c169189a)) (q (w 0xd1c0ab47bb830e 0x5f41c74c51833a 0xc6462ac36718a7 0x2cee2d48b3a98af) (w 0x152262cc2730bd1 0x110c3394c5b8a5a 0xda41714c5d8882 0x3186251889498bf))) (q (q (w 0x259a631c3290581 0x250433249678e0a 0x180c31182d498cb 0x31a631a8ac698cf) (w 0xb5a635c49b1101 0x7442a48c6d88fa 0xea42b7888918df 0x17fc3018615111a)) (q (w 0x23e21d4c98705e6 0xa9c60b83a302e2 0x227427a8c2510d6 0x293c0f186270c26) (w 0xb8c1ae83ab075a 0x215439f87050562 0x1c8c3b78c270752 0x31844428c290e76)))) (q (q (q (w 0x21ae25387d30206 0x117c527c08f0165 0xac4611886a982f 0x1cfc38283a910aa) (w 0x1cec613876f0e46 0x221425387d31852 0x123c44e43a998c2 0x22344448bf30b8e)) (q (w 0xea441e8c331696 0x30a439d87230ede 0xea625387d30906 0x2592247c2ef0c4d) (w 0xea463547d386aa 0x17b422185e48753 0x224440987a090d7 0xea61d488948f43))) (q (q (w 0x162a409c5d10bc9 0x6341c748858402 0x223627b851c9113 0x2246193818d1345) (w 0x19b25a5c0e705ad 0x11f42a44c238a12 0x30a6194838e984f 0x2572619c92105c9)) (q (w 0xa542f2495d8526 0x318632c89d30b96 0x31ae0fb82950441 0x27b2638c6190ac1) (w 0x31ce2b185650c3a 0x106e20d84af07ed 0x31d62e386190ad1 0x93c63bc03503b1)))))) (q (q (q (q (q (w 0x31ee2a38c798a8a 0x16a44b286510c0a 0x6440818abe98fb 0x4400a875898ff) (w 0xb8a640c7e1001a 0x240c48281031242 0x95c18682389907 0xaf2642c6550ca2)) (q (w 0x3072164c0c10592 0xcd44cf4c8782e6 0x60c28f499f8c56 0x2c8c0e34c8988ae) (w 0x1b7434286c30222 0x91432646c38dc2 0x24344bf83330582 0xda427a8994848b))) (q (q (w 0x1a3e1e6868e9647 0x184c30a8835104a 0x128c40e4c8b8352 0x69c0d58c62991b) (w 0x17144a1848c98c7 0xcbc4fb4943879a 0x15f42474c8f899a 0x324e27e89429923)) (q (w 0x155a5a3cb470235 0xf3447d4ab5956a 0xf342ab4c9580f6 0x220a64bc1ad0352) (w 0x5dc5a3488381de 0x167429b4c99865e 0x32760bf811a9937 0x254a4a8c9510911)))) (q (q (q (w 0x40c1724c9f8b5e 0x20d464988249943 0x324e0d486130c2a 0x1f22651c5890c4d) (w 0x12340818ca5894e 0xf3464b87710e7a 0x206441284f50ae6 0x184c30b8615106a)) (q (w 0x75451e4ca78c4e 0x32ae03d867e9953 0x2952656c10f05c9 0x32c62e38caf8c32) (w 0x32ce2dd84eb0ce5 0x32b60d581a91959 0x1dcc382849b1032 0x20642be8825192e))) (q (q (w 0x328264bc56d0936 0x197a650c1ab0352 0x208265ac62b09ea 0x20640818c9318de) (w 0x189c30185ff0936 0x20741778ca7100e 0x31be6528c970946 0x47c03d8987100d)) (q (w 0x64c3818c8b0d66 0x129c3e481031942 0x207464b8c6f101e 0x31be24d88190946) (w 0x31ca5a8c1f716a1 0x2882639c565087e 0x2a965ec8ab3154a 0x2082559cc6f1059))))) (q (q (q (q (w 0x11244f64bd98b06 0x20b2637c5630893 0x2ea45d34c8b894e 0x1ec407e84f700ee) (w 0x202a3d8c1710332 0x328a631cab318c6 0x1ec41d24c9385f2 0x20b464682f9054e)) (q (w 0x128c0bf881c8f63 0x201c03d811f105a 0x1c0c3f486b30f62 0xb0417280d10632) (w 0x318c4078103058a 0x6ac0d48c8b0f92 0x25fc559880b034e 0x22360bf888c8f63))) (q (q (w 0x1ec63d886fd1959 0x1fa24c5c3191315 0x34463e8c6389ca 0x1ec2ba811d1042) (w 0x1c0c36986b316aa 0x201c65081030e02 0x202c17d82f90f92 0x201e3d888311566)) (q (w 0x208627a83cd1419 0x129c41a88250f92 0x6a431386130c2a 0x128c40e8ab31016) (w 0xc6416041a9900e 0x2c8c41a86350caa 0x307c06887e909ca 0x25fc359873d0f56)))) (q (q (q (w 0x40c37e87030e0a 0x202c0d381ab1942 0x1fa63d888311566 0x1f22403c47917cd) (w 0x128c40e84a70fd2 0x12020d4c1a9101e 0x318c32c47e98c0e 0xb042ce80d10632)) (q (w 0x25fc3af8537058a 0x129c3e48ca10dfa 0x202c0d681a70356 0x15b43d888311566) (w 0x69e0d48bd90352 0x1e320d4c4e50ca9 0x69c41641ab8b9e 0x6b620884d0834f))) (q (q (w 0x17ea3d8c4510a3d 0x126c40c45fb8afa 0x110c2ec41a7834e 0x14723e4c5e50bda) (w 0x139a405c149028a 0x69c41644e7869e 0x109e21383c4834f 0x28aa407c6191551)) (q (w 0x184c33848198c2a 0x209630a8c0c903b 0x106a416c57f18d5 0x15fc5a8441b8b1a) (w 0x1e3e0bb878e9063 0x1c6a414c6351051 0x604102471b82fa 0x8160c689a68303))))))) (q (q (q (q (q (q (w 0x313a103c185040d 0x15fc630483582fa 0x15942ff8568934f 0x15a62b88af68acb) (w 0x2d12515c58318f9 0x2aa60d383230666 0x2ace0d380cf1639 0x12023e9c4df0fa5)) (q (w 0xc4c32c860715f6 0x1394076835512ee 0x2dc02586f892ef 0xb1416082610612) (w 0x1a5c4e882e50412 0x7ac15887050dae 0x8fc16046f9834e 0x1b5c34b86f90412))) (q (q (w 0x82237cc1eb0562 0x15c45af826d07aa 0x1a121eac56903d6 0xb94010804b016e) (w 0x1d7c48282c50a72 0xac436786cd12fe 0x15c40df852b0752 0xb12010c1a703d6)) (q (w 0xac434b86f90036 0xf8c29c404b8752 0x82c025c04b0ece 0x15c42ab86e10042) (w 0xac41ea852b03d6 0x69c2b4858f037e 0x15a42c7804a8043 0x7ac2b885570416)))) (q (q (q (w 0x1dec2d3404b8a56 0xf560e282c4816f 0xf8e1aa896512ed 0x1be656386050a8d) (w 0x19621f1c4e507c5 0x126c4374977884a 0x128c47d887095ef 0x15f443a8af7079a)) (q (w 0x1f442c4883b00f6 0x134c58f4af7894e 0x17244e089bf09c2 0x30cc0f185650b96) (w 0x1aac30a89051206 0x23e408f8875078e 0x21e4408807b0d26 0x21c427b83e31486))) (q (q (w 0x126c43781030946 0x240c6194afb95ee 0x2bec41d4b1d920a 0x17144394afb8fa2) (w 0x88411181e303a2 0x278e2dd89e2963f 0x14ac2b78bf907de 0x20406f883310e6)) (q (w 0x1ee41548b1f00c6 0x157c391876f18fe 0xf34246873f0e76 0xbcc4c3861510ea) (w 0x21bc27b810315f6 0x2bdc251849b10e2 0x122a040c4a70fa2 0x20ce1e6846901ee))))) (q (q (q (q (w 0x69c14787a116c1 0xc2418582e08f43 0x154e1e685528617 0xd4c32c4af78a56) (w 0x3dc24443538b62 0x2c7e1e6848a95f7 0x2d462e28b9705c9 0x125a5aac0ef1775)) (q (w 0xb925b0c61b08e6 0x7225ddc109056e 0x28b45a541c9847a 0x13345bb4a2d81ce) (w 0x2f661e2848096ef 0x30ce27e84f7115d 0x1232627c4a711a9 0xde44ca4937926e))) (q (q (w 0x1eba630c10f0a0a 0x1e1a3d7c1790306 0x1f04008800d002a 0x117426e852698c7) (w 0xa260c7828889bb 0x31ae1bc810f05cd 0x31f607e85010911 0x312a63fc60b0901)) (q (w 0x104428e4c8b81fa 0x69c04b4c8d8a3e 0x2a9e0d38aa6812f 0x10624bcc1a712f1) (w 0x69c33c4419834e 0x160d380048cf3 0x1a1a33ec1a70cf9 0x69c2ae4687834e)))) (q (q (q (w 0x1a160d386848abb 0x1b8a370c1a70dc1 0x69c36e46e3834e 0x1a2e0d3868a8dbb) (w 0x21b2348c1a70d21 0x69c2c9486d834e 0x25a60d389688b27 0x2d125d5c1a71755)) (q (w 0x69c5b54b45834e 0xcde0d3833696d7 0x260a579c1a715e5 0x69c5fb4983834e) (w 0x69e0d386c297ef 0x25a2361c4b70a21 0xdbc6294c9788a6 0x1f8c24e88aa98a7))) (q (q (w 0x126c25387d69943 0x14d2653cca1194b 0x27d2656c9690776 0xdbc27e8a45030a) (w 0x1a1436581f2996f 0x1b6e36d87469973 0x10c3434747835a 0x504066816902d6)) (q (w 0x1a8c3a281ad01aa 0x147c646843307ee 0x1c2c35c858f0a3a 0x1b82021c7130eae) (w 0xea402141418d0a 0x23c44c78cb7071e 0x13f41b78665030a 0x228c0df88408087)))))) (q (q (q (q (q (w 0x6b62ec85e682d7 0x10c219c7990f55 0x56a021c18506de 0xcc01785d98272) (w 0x1a1436246a38012 0x184c4db41c7838e 0x184c30a88d08d73 0x34008877c8d8b)) (q (w 0xfda3a2c8b7002a 0xd7c5d547998d0e 0x2ae265bc38f0726 0x6641d04ab99562) (w 0x32f61ae89229977 0xb12211c42312ed 0x32fe1588977837e 0x86a0d5c1ab14a9))) (q (q (w 0x286a660c2210056 0x330e2b28a1b8362 0xb04161801f038d 0x8a41188358838f) (w 0x13cc276872a998b 0x33264ac88e4998f 0x262665c0ef0901 0x1854648409983c6)) (q (w 0xac408182e29923 0x333e1cb8aaa999b 0x194a668c2a71095 0x27b2669c5950b36) (w 0x15dc2b14cd580aa 0x333e66788d499af 0x33662b1805f0ac1 0x2c9266dc0e705a9)))) (q (q (q (w 0x337620484050a22 0x274266fccd311b1 0xaac5084ce183d6 0x165420283ff0b2e) (w 0x28fe0f58a3e99c7 0x218c54681dd05a5 0x24141708ce1055e 0x8b40f5820d0d9a)) (q (w 0x1d4298835d1096 0xaac1538c631096 0x313c64083970502 0x232c1ff84050812) (w 0xe561ca88d5199e 0x232c1ca857119a1 0x128c2314395999e 0x230c15585830bc6))) (q (q (w 0xffc2cb88d5072a 0x338a1cac595080a 0x230c46a85830946 0x2a362fb8552872f) (w 0x2354627c6130cdd 0xe562cd8597072a 0xb041b982470041 0x24144bf82b119c2)) (q (w 0x1d7c29b86cd131a 0x15c429581bf0d9e 0x212c1ca88dd0043 0xa040df8bc3072e) (w 0x1b3e42583970ae2 0x127c64080450e89 0x10245d685310942 0x218a24fc3ff080a))))) (q (q (q (q (w 0xe5c425849f0d9e 0x197456b449f91aa 0x24144c68b1d05ce 0x40c03a820d0d9a) (w 0x1f8232ec1eb0ae2 0x318c32e86cf894e 0x10141ff82810556 0x23741cb884b0812)) (q (w 0xe5646a849f072a 0xe521cbc6b3190d 0x15f44654395854e 0x16642cb8819072a) (w 0x19ba1cac3951196 0x40c58e449f8c32 0xe561ca88d48cbb 0x2e9256bc1030919))) (q (q (w 0x17e46054ba58dc6 0x15f440c4bad85ca 0x2f0e2cc859711aa 0x318e2a38c770a89) (w 0x178a667c1090911 0x33462ca859708c2 0x338e27a8c250919 0x337a672c07b1915)) (q (w 0x149a66fc3190652 0x2c346054ce789b6 0x2b16562848099d3 0x90e12182470a6d) (w 0x165c2cd861b1845 0x166c1bf866e848f 0xe5411b82330b2e 0x235211bc8d50c26)))) (q (q (q (w 0xaa45084c238946 0x165420283ff0b2e 0xc6c19286e287ff 0xffe61183fe9423) (w 0x240c49388f511cd 0x1ec5d94c238e16 0x1a3c4544bb38326 0xda45d987e10942)) (q (w 0x118445b857303d6 0xa042ca85970bc6 0x212c5e188cb10f2 0x8cc1ca822d055a) (w 0x2ee627a8bb88d1f 0x25a2347c3ff0d1d 0x33b618f8ceb865a 0x2aea347c68f11a9))) (q (q (w 0x64c4bd4abb879a 0x13ac22884a70fc2 0x19bc33685e306ba 0x334445b88d50c26) (w 0xffc156868f11ba 0x8cc2cb859b045a 0xe5443c82810b2a 0x8ce0c98390845b)) (q (w 0x23e2156c10f0d25 0x1a3e0be83ff81fa 0x298403d84a90fc1 0x160c461884b0502) (w 0x2f0c465822d079a 0x12a461088b68953 0x2f0c4658879079a 0xe54425823711ba)))))))) (q (q (q (q (q (q (q (w 0x12a425088a88953 0x1b344828a3e8943 0x1ec0f58369041a 0xa0442584a10fc2) (w 0x2f0c465839510f2 0x8dc46e822d0ada 0xb4a116c22d0b12 0x8b446a42378c06)) (q (w 0x240c4c68aba845b 0x12863718780872b 0x3332254c05f07c1 0x165c2f2497b9336) (w 0x19924cdc22d0b2a 0xda461289210fea 0x26ea5e1c4f50206 0x309467189210aa2))) (q (q (w 0x40c1b48bc309ea 0x1b3e06886ce9377 0x624668c4a3116d 0x129c3f0807b0242) (w 0x1b3c16386f70d66 0x15e442588c3037e 0x33be400899b0b02 0xb0c37b86b31229)) (q (w 0x11d44548611055e 0x16642cd81890936 0x129c3f088010d9e 0xd24431831919a2) (w 0x16543288cd3069e 0x16244cd44758b36 0xb041ca86ee8b33 0x166442581bf03d6)))) (q (q (q (w 0xac44cd856d09ea 0xe5426c88b6872b 0xd3c18c8cef1196 0x23742cd85950ca2) (w 0x11d430b88a90c26 0xe56669834910c6 0x230a23ac5831335 0x266a1cac475072a)) (q (w 0x29f41d144758afa 0x2ee438e8171124e 0x212c2288b6f00f6 0x165c2c485e9079a) (w 0x266c2b6822d0b2a 0x144c2418cdd09ea 0x166424d88a88b33 0xe5446c84a70fc2))) (q (q (w 0xe5666884751196 0xe561ca861f1335 0x1db447385f50aa5 0x13d465a87a70d2a) (w 0x266c2c4884a88eb 0x184c288866c8aa7 0x102420285970b36 0x308446e44058a26)) (q (w 0x154c1ca8879080a 0x15f446588a9079a 0xa2c53044059336 0x22dc23087c100f2) (w 0x21e445483cd080a 0x15f44658553072a 0x17a44cd85831186 0x126c11685950b2e))))) (q (q (q (q (w 0x10161e68c20872b 0x10261c886af1915 0x1fd22a9ca9b0d55 0x1abe48f85999242) (w 0x1b3e1b481031386 0x6fc03d81eb0875 0xbec43187e119c2 0xd741ca856d05de)) (q (w 0x15f446585891096 0x10ee4cd85831186 0x1c544318cdf071d 0x147c1e6875b008a) (w 0x13ac2b68193136a 0x232c2c1835d164a 0x16542f484510afa 0x19bc21d8879045a))) (q (q (w 0x166c1ca862111ba 0x1624425807b0b2e 0xf341ff476d9336 0x91c3e088a9031e) (w 0x1ec3b688b708c2 0x16542f48b2509d6 0x232c2c4884b045a 0x19bc21d88790afa)) (q (w 0x266c1ca862111ba 0xb02123c5970b36 0xac4670876d928a 0xbd443181bf19be) (w 0x10ec43c82470fc2 0x160c42588cb1186 0x19bc1ae85890afa 0x266c1ca862111ba)))) (q (q (q (w 0xb02123c5970b36 0x8453a443b837e 0xe54177886303d6 0x218c66f80428043) (w 0x15b40c98bb9008a 0x16542cb85e908a2 0x1ec0108879045a 0x232c2c188c30fc2)) (q (w 0x266c2c4884b0afa 0xda45e0459b848e 0xe4c4d4820e8c43 0xa2c0c786208feb) (w 0x166c45b84610f82 0x230c03d802110f2 0x160c2f4884b1196 0x16542cb85890afa))) (q (q (w 0x91c4cd856d045a 0x16c1f040218fc2 0x33840df876c80b7 0x15f42c188cb1186) (w 0x91c1b482fd1096 0xbec43c899b19be 0x8417a88630562 0x32c4c14021872a)) (q (w 0x91e27a8ad6845b 0x2aa45a282b30581 0xb8615a82e0872b 0x165627c85bd0cbd) (w 0xe4a2cbc68b0ee9 0xa1c107459b9756 0x105c29041bb8376 0x14823bac45507e2)))))) (q (q (q (q (q (w 0x1f0622a83bb1656 0x1c4034867d0dcd 0x8446a47e1851e 0x1b740f4855c8043) (w 0x3dc08086869003 0x218e1ae86729097 0x293243cc1931851 0xeec1f448a9899a)) (q (w 0x10401f8bac87d3 0xc40ae48b78206 0x249c4818c609187 0x23562f785549197) (w 0x13dc08789210fa9 0x130429048d99206 0x239e0f0821c91bb 0x245607e807b0239))) (q (q (w 0x832330c3690cc1 0x21a20e4c20b0392 0x6c5c0420b9962 0xac40dc8912928b) (w 0x14b46384913837e 0x32c24cdc5770b8e 0xdac36e49a986ba 0x1ba4148436186c2)) (q (w 0x24e4433436b8aba 0x293617682da8dd3 0xb1a530c5a91861 0x127a53ec1b90662) (w 0x171c66b4aa98b8e 0xfb2592c6190a5a 0x1512595c3cf00d6 0x17544db4b458c0a)))) (q (q (q (w 0x15dc2a24b818c32 0x2c160848b04975b 0xbb40d08381073d 0x51c1c741a18042) (w 0x14b45d643818292 0xdee010837a975b 0x28211cc0210471 0x8450a40a18042)) (q (w 0x274e01089d2942b 0x28821a8c02106a1 0x845584a218042 0x280e0108a029563) (w 0x27023c6c0210f19 0x8454e49c18042 0x36010800c953b 0x2a82576c02115d9))) (q (q (w 0x841264aa18042 0x460108010849b 0x26fa00ac0210029 0x8457049bf8042) (w 0x2d6e0108b5a95c3 0x2df258ac0211629 0x845e74b7d8042 0x2d360108b4c9773)) (q (w 0x2c625e0c02117a5 0x845524b198042 0x2ec60108bb0954b 0x25725e7c0211909) (w 0x844d3495d8042 0x2ae60108ab8934f 0x286a5e9c0211985 0x840d54a1b8042))))) (q (q (q (q (w 0x20dc59288268043 0x1e0a0d5c1b11046 0xd943704783801a 0x54008874c9047) (w 0x18143364c29801a 0x32161a2837a98c3 0x1e0e00a80110f05 0x1cbe00680150e5d)) (q (w 0x32d630182b910ad 0x193201bc08b006d 0x17cc1604cc38652 0x316e2bd8c5a99a3) (w 0x334e18d83250dc1 0xb5a668ccd10c91 0x316a66bc1b3035e 0x30c0ab4c5b83a2))) (q (q (w 0x196032811e99bb 0x337e14a829f0471 0x1442677c0fd190d 0x33c65778a55089a) (w 0x3400a8011002d 0x1c9e316872699e7 0x33d619281c30581 0x7ca397c0110e5d)) (q (w 0x2eec5828cf784ce 0xd24560896e9777 0x33e62c285e49583 0x2d12293c4590a4d) (w 0xe0c2c28b458b52 0x31be637856699f7 0x33f62c482951981 0x28f2520c5811481)))) (q (q (q (w 0x172c2b14a3d839a 0x2ff65fe8c0a99ff 0x2f4221ec43d154d 0x14c44b4d0182fe) (w 0x341603b87c29a07 0x341e2d485850a8d 0xb6a684c6131945 0x261a685c0e106a2)) (q (w 0x72c11c4d0d8c26 0x343e16a82db0572 0x2fb44714d1186a2 0x340627b8d009a27) (w 0x30b2575caeb023d 0x9f45e74c2d8336 0x18d45ff8d15936e 0x142c3d94d178c26))) (q (q (w 0x173c50a4d198a0e 0x33fa68dcab10696 0x18e468ec2391436 0x2a341714d1f8c0a) (w 0x1cfc39d87050ede 0x26dc1ae85bb163e 0x1592546c61317fe 0xf3c3cc4d218b76)) (q (w 0x26b627b89ac9a47 0x252629089490725 0xb92692c27103fd 0x165c2d24d2783c6) (w 0xd862ae83608b2f 0xe3a2d2c27b0745 0x5f408d479b8f36 0x1aac4828c1a9a53))))))) (q (q (q (q (q (q (w 0x3f40be811b1a57 0x34be2c386269a5b 0x34c60cb8ab10749 0x34ce0d781b10435) (w 0x1e6269ac3791999 0x34821e8c3d307a2 0xac462f4799878e 0x34862d8823898bf)) (q (w 0x27ca411c35f1045 0x115c1f749f386ba 0x4d609a816e9a6f 0x5be41889d3137d) (w 0x34a269cc6ab0235 0x274c32a4d2981fa 0x341e0d78d069a77 0x12a06cc0d91031))) (q (q (w 0x6f44894d3d931a 0x34fe139824c9227 0x35060f483cf1415 0x175e11c85d71901) (w 0x22fa6a1c605158d 0x34f26a2c57d0b06 0x14dc3b3875d0dae 0xdea69ec52b037e)) (q (w 0x177457045b78b6e 0x19bc2268aee8bbb 0xc443084aef8c6a 0x352604088529a8f) (w 0x2862224c4491779 0xd2416e4a198322 0x12dc3c14bbd85de 0xd245a48b4c9a97)))) (q (q (q (w 0x262c3c54d4d85de 0x244c162478b858e 0x262e2d8837a9227 0x7826a7ca290239) (w 0x262c4a94d51869a 0x17926aaccb11aa7 0x2ec42e38cb11316 0x26244ae82209317)) (q (w 0x26262ea8cae92bb 0x1c04369876f0095 0xb745a64caf837e 0x21144b6885085bb) (w 0xafc100830292db 0xd341bd89888607 0x28a416349898f1a 0x2cee59d8b189aaf))) (q (q (w 0x172c2e4840b0471 0x181431b86391032 0x1a9a6acc5af0b62 0x17aa6adc5c70b92) (w 0x92c2f2429b8536 0x9c42f24d5d8b62 0x34f62b88d3c9abf 0x291213cc2791abd)) (q (w 0xda44d2838f12ae 0x17fc63d8ac69abf 0x31ee2c185a90bfa 0x151a6b0c1870ff1) (w 0x1e626b1cc630492 0x356c40c4d6583c6 0x2f962bb8be49acf 0x366302862901b1))))) (q (q (q (q (w 0x19526b4c68519a5 0x2ffc5778c9f1a96 0x8cc1c9835d0632 0x352e0c986130c6a) (w 0xd626b5c9d90911 0x18a44b84d6d861a 0x35be64186aa92e3 0x4e26b8c1b90581)) (q (w 0x4446a04d738976 0x2c0e0188b029a83 0x341a5b0c50d16c1 0x119c63e4d07836a) (w 0x344666b8d1098fb 0x3562687cb491a1d 0xeac1e84d598afa 0xe0018bba87a3))) (q (q (w 0x5ba025c1bf0095 0x1c20a416f8afe 0x12042a18c191777 0xb5430486570c1e) (w 0xd5407682db09ca 0x2bde2b78af69833 0x346a680c0fd1a01 0x320c3e64d1b869e)) (q (w 0x2b3417a835d09d6 0x35d631a880f1962 0x34824f3c5a913cd 0x348632a86590c72) (w 0x2aac42f4d7793a6 0x2634369804a9af3 0x35ee0be87e28097 0x46a2abcb970aad)))) (q (q (q (w 0x26743554d7d830e 0x6340c987c6933b 0x2ff42fb8a0a9aff 0xd0455b4bfd8206) (w 0x32c413b8b249b03 0x15e42e98b429b07 0x35ac6354b438a5a 0xdfa6b5c505021e)) (q (w 0x320c3854d85861a 0x22dc08f4d878466 0x1c3c48289030d02 0x259c49e4d898e16) (w 0x2f924b3c3690b7e 0x269a63cc52d18f2 0x362e68385a909be 0x36364e08b0f0471))) (q (q (w 0x6d441b85c715a5 0x33545e94ad38362 0x363e11885cb105a 0x4400a800d076d) (w 0x364e30286549b23 0x24626cac3270085 0x26ba6cbcd2901fa 0x164447a865f16e2)) (q (w 0x17c43ad87ab191a 0x128c470465f875a 0x296a5b8c8bd135f 0x366603d8a5b837e) (w 0x6fc4bf875f0f15 0x366e17f8aaa8f17 0x1e2c32a87a501b1 0x246648c811a8f4b)))))) (q (q (q (q (q (w 0x24626cecb890589 0x46a07bc46901ee 0x128c42148f791ee 0x16a44038a2a9233) (w 0x16a463c89649b3f 0x13843974c798aee 0x23b408d4da189a6 0x368e27b80fd0a3e)) (q (w 0x24ca6d2c4e51861 0x172c2f54da79312 0xe8414b824c9b53 0x18d440b8924849b) (w 0x6a60d487c6852f 0x205e04580eb02b9 0xe7e1cf8d3f0749 0x34fe2af875b1119))) (q (q (w 0x86c660825303c1 0x1224233865e9b57 0x13843d94dad89ea 0x9cc11c4daf89a6) (w 0x36ce694887a9b63 0x23826dacd590ca9 0x2a2c4704db798a6 0x136432a89330c52)) (q (w 0x36e617c8a409517 0x33ce26984e119e5 0x11846d44dbb89ca 0x1b826d4cd770552) (w 0x12d218ec31d0656 0x12d627f84670c62 0xc8619083310dc1 0x7141ea83bd12e9)))) (q (q (q (w 0xace15982c28663 0x25424bac4691971 0x35961238b1d1aca 0x128c41784d91b51) (w 0x15fc25187c31006 0x21ea6d4c1031afa 0x1dc6d48dbd8946 0x36f26d4c103023a)) (q (w 0x36a4355890518be 0xddc4ba4da98206 0x240c6418b1d0912 0x21c24bac1030752) (w 0x40c08d8d2902fe 0x91c3cc89509b7f 0x21ec438858109ea 0x249c1728c5f03c6))) (q (q (w 0x36fc35589051206 0x36a615881031b52 0x1aac6dfc9050fa9 0x37061588dbd1a52) (w 0x14841e7841707d5 0x25a4364845503e6 0xfae27684f30dba 0xc94163823d0725)) (q (w 0x22dc1f5886c9b87 0x1b7436481f30002 0x3332000c1030752 0x46c35589051352) (w 0x34b4438887f02fe 0x7ce0818da91b82 0x40c48189271ac9 0x1c1459c43eb89ea))))) (q (q (q (q (w 0x18a46668505116f 0x20bc126865506ba 0x33bc4014b3989b2 0x5c43e18b39069e) (w 0x47403b81030236 0x1aaa59ccdb90206 0x22e2465cb391196 0x25d2528c8cb14a2)) (q (w 0x15ec02688c507aa 0x240c1f58b1d048e 0x294435686ab12fe 0x40c2a788b909ea) (w 0x232e46582b10402 0xd7408d89071999 0x36bc45c8aef0312 0x2fc46d3880309b2))) (q (q (w 0x20bc46588e10c32 0x7ce08181f31b72 0x232e1b3817d12f5 0x2d1c15a823f0001) (w 0x240c0c982e305ce 0x157c3ad86b10e46 0x307c3558905169e 0x21a46a589a90206)) (q (w 0x1aac35983eb0e26 0x128c429885b183e 0x219443085811b72 0x40c2a7820103e6) (w 0x1c0c35989148003 0x21ec60d81f3909a 0x26a600082ff1556 0x369c47081f31a69)))) (q (q (q (w 0x244a0f9c82f09b2 0x13d41b9848908d2 0xac417281e90752 0x369c5778dae86e7) (w 0xd741b988e10c32 0x25fc4828903199a 0x234c08186ad0d56 0x7cc45c8c9d105e)) (q (w 0x26a40008103109a 0x3332489c4a303e7 0x934314835d116e 0x1fb41a784e50caa) (w 0x1dc0b881890f6a 0x2024081811d0236 0xcc44ba424d89ea 0x15b42bc804d108a))) (q (q (w 0x240c1f58b1d048e 0x1ab4355897f0ebe 0x40c2a784f5049a 0xcc64c48d54849b) (w 0x2024421824d10a2 0x22c66cf88b0849b 0x164627a859106e5 0x1b7245bcd9f118d)) (q (w 0x6e40de88c110da 0xb0c1628aad0612 0x2ffc275848d078e 0x99c4588591116e) (w 0x3334172835d03c6 0x2414481892712ee 0x245435686ab12fe 0x408183a9049a)))))))))) (q (q (q (q (q (w 0x244c0f989a90562 0x82c2be83ea83e7 0x216c27b8c8306ba 0x20e448a86ab0946) (w 0x600081f310ca 0x25520f9c40d12d1 0x18a431a87e709ea 0x93600087e28417)) (q (w 0xf1c1ea8a491399 0x78c13485651972 0x317c4ee8b050222 0xda415883a90a9e) (w 0xc9c0d443098b76 0x25fc16181a98632 0x2fcc3ed83090dfa 0x82c47a86650b76))) (q (q (w 0x8041b484f50562 0x356432c420b8b02 0x1a5c16183190caa 0x1f4410587ab0562) (w 0x14740c687c68613 0x1d5c18484c109ca 0x1f4427a820b0f52 0x93425187d91b36)) (q (w 0x1522105c0010f9e 0xc640db865508f2 0x15e406c82c3058a 0xc264bb87db0a5a) (w 0x172c29b85291031 0x1e94328878d0b3a 0x17aa2c8c57d037e 0x11442e487ad0556)))) (q (q (q (w 0x14643e38c810316 0x139426984e10a3a 0x15f406c85910982 0x1bd43b187cb0aea) (w 0x1f3418486f70eae 0x36615884f51b72 0x36e40c5cd9f0fb5 0x364000824d0416)) (q (w 0x82c3e784a30fb2 0x62a06cc001049a 0x3643d5869712ee 0xac41058db90f9a) (w 0x366000824d0f9e 0x1bba0c5c4e51a75 0x1f440d482c31b7e 0x1f9c31a87cf0562))) (q (q (w 0x1f9c198800101b2 0x600087cb01b2 0x181c31b8b7d0901 0x4400a83b081b3) (w 0x82e1e183c10816 0x348a126c2951b55 0xc261f883ef0776 0xeae1d583ad090d)) (q (w 0x254443684371731 0xf3c47c43ad891a 0x5fc08f448780d2 0x1e9608084868b23) (w 0x2544244826d11e9 0x7dc12643ad875a 0x15fc6c58d77134e 0x22c60818b22849b))))) (q (q (q (w 0x6fc16083191515 0x9344268c79118a 0x1cf43d588b11172 0x1bf4381870512fe) (w 0x200c43d84e518be 0x40c15880d1105e 0x936000830110ca 0x69e0df81b9034d)) (q (w 0x12ac20a819d1185 0x259432a86070902 0x200c1a784e51b4a 0x4063848301a2) (w 0x295a126c865049a 0x31fc21f83c5000e 0x33fc2d785a90bd6 0x1ea45a04301852a))) (q (w 0x1cf43bc863104ba 0x123433e8b6b1aee 0x20f442488090fda 0x1ec1f2848708a6) (w 0x32c06980d10c82 0x323408f84c109ea 0x13d42a7851d0a3e 0x116f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9335092931777203462164),(1,11438305440071300743187),(2,1805979735667294212),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,77078356160925530878091426),(18,124521868339641412000743429),(19,515044718053547161499015979150),(20,20828717869472982687118714755260691850276870693004),(27,59243416400319521383055493),(33,572010483352567861),(34,8412530502476195242009),(37,15681592505930850148393),(45,126457663250575),(50,10330320810210796642311),(64,1139547607808778304),(74,17047224511),(75,47522051017481406482645613344060481540),(76,9076870067985173766183),(80,4422080338314117699579800034803847),(91,1783494729120989230),(94,124824616366432827151122451),(98,12081062043),(108,76473819383091972640702612),(123,3468379716618840866835),(137,14362534021),(153,571978045544669192),(154,47525620721578902731620965680362438670),(160,262463237744553761983627837444),(178,10551758312384275628054),(181,8412679160296561352741),(183,626472017339695381628029517981),(192,175926222905361),(197,1139548156356477085),(208,631417429234187251788138356884),(211,3456759799952514301658410600266530623431262212),(212,76473782147245031658266648),(213,89618654216292),(214,628944875140655635248625090734),(221,89464348029149190027550728),(227,51177306242105847302383458256748167174),(228,6004316231099598000573751083728900),(236,810742502202318980),(237,1026919682631073957),(238,1026915284316102788),(239,1026919682362613892),(240,1026919682631049348),(249,507587455961990950708201242668),(254,136904701436071),(255,126455515504774),(258,4612235510912603635741),(259,572017632325673008),(261,125908712800453),(275,886461786031288140784654999584),(278,3456759802610970293228242346074146392454111236),(281,11806353092076257017881),(283,1112492474403037348),(284,102266259734690),(289,13134550210374361653293),(290,15385147558008279416877),(291,12618144956902162350105),(294,626472621802425019665935425561),(305,10920940922624901677064),(314,9408965512751396298927),(316,129757942767783),(322,13134644787616005505101),(324,11806208974138261053457),(331,140204712886445),(333,1071984268623077521),(336,1116998822943662096),(342,56631157776425),(345,1387141674538803220),(350,102266662445202),(356,102266997989525),(366,5172640915506947368549860043456674),(368,170428463538214),(376,101715093651496),(384,23112771417949517847260486976688525315083435557012),(385,1116994422614433833),(387,170428664791065),(388,3657466509564609364549745593785629328673931268),(389,170428396429350),(393,9335043396581295685780),(398,14905446628856040898589),(400,14905446626656480772125),(408,1148557008704118946),(411,19949194611137382822494212),(424,851279847053607069),(425,139102986346669),(432,262463238002884740209226858500),(437,1338797504977077365557974624419844),(441,3813849430261572487108835267719996109708509204),(445,1148524020670759074),(448,11806335077677747380245),(449,139105000005852),(458,51177813401382350662789591059287801872),(459,1932073379146440726),(463,76472675527315822027751584),(467,80273342496835),(468,67),(469,188022797295683),(470,7748727257968967633997592195678212),(471,3468267136524231065622),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(479,1459221259950268420),(482,125358017388676),(488,262474421489161483201370275844),(490,11363649242107861958661),(495,8781695131860396802182),(496,126457663250566),(497,16980025501),(500,12101532542245418934342),(501,124830151204862002941583385),(507,15053020595190753755202),(509,923326993851793540),(511,3468379737510031597576),(512,932334193106534532),(514,4685936918815998222377),(515,986377388634980484),(516,26296534932597334115295240),(517,119860593524899),(522,130307430326404),(524,484579372508127609298420768501293839138852),(525,15053034108739421585474),(529,139101979844796),(531,125357547167876),(537,1724914395572043808),(538,13208337187768711766095),(541,11363649245956354228265),(542,2251609932265689667761881548546063),(548,609138741206458775317888958598),(565,1801489334743490578),(570,38388006954236044213231703),(579,3468379716618840883207),(583,1121531562716307637),(591,1148555359906750654),(592,1652879341253935148),(596,126457663250599),(602,15495837029652341907482),(622,1013431975707672733),(627,139101979811997),(659,1013431976714690720),(663,15436906723),(665,9408956492909435797708),(677,9335115476717939490980),(681,84931097580054907558871062),(683,11474343244840013709350),(686,1787965337157812228),(687,3547417),(690,1071984270166769830),(692,1612349146651205673),(712,1261061223655587848),(713,519972560299795235629690440237428496515116),(714,14093884496543895789647),(715,32947139744644019507281964),(716,14131746243216962732054),(717,1000352269719158943043914375200),(722,7121271971552091701391),(723,1648386740299874350),(731,9408979014204631015586),(732,1135037413527748780),(737,1648378493358686254),(738,1612345298226176038),(747,4848067889464883355353859535077400),(748,544759510679549845812714553484),(750,9408947491206262562978),(765,140204444541154),(784,314468205850118609733897420808),(791,1711436584052031547),(814,1860038328989302809),(815,8762315416378687601646229107777568),(816,1720444884832075841),(825,140203706269886),(826,125355601207437),(828,1751936540138848260),(829,572025878662660121),(830,1769950938648330244),(831,292754868647698440),(832,3449113),(833,193520556695584),(834,1823994134176776196),(835,1842008532686258180),(836,95668787273862),(837,1751958533056086060),(838,15385147558008749203476),(839,3468379737512246190088),(840,1769972931565568044),(841,463922444504473622),(842,3449175),(843,3547445),(844,1860056471401144358),(846,3318031),(847,3350799),(848,3481873),(849,66498963705999737574629509),(851,1144034165945630846),(852,886471457437845056170932953120),(855,14130777969297078075414),(857,3514649),(858,1589788262325714952),(860,1148557009912447198),(862,3514655),(863,3547423),(865,1008928926910300366),(866,136905774579814),(868,3252519),(871,4686035996358532931609),(872,3449129),(873,3481897),(875,3547433),(876,14499618272979467206722),(877,12876304794493026664514),(878,1783483730447679532),(879,14942340130748496445506),(880,1819512527466643500),(881,1842030525603495980),(884,9408870922864898834484),(886,12101532542244747280389),(888,1265544484197122068),(889,3449141),(892,9335115478367810846884),(893,37782510824074424638218265),(895,3449143),(898,3547447),(899,12987079838376621506589),(900,80273342496875),(906,3547457),(907,1720444885033402430),(909,1288081174836748302),(912,3449161),(913,3481929),(915,126035128804232467466305562),(916,1878068121400131634),(917,14610298737421724516418),(918,3318109),(919,981897982156013608),(920,1026900988382969956),(921,864771401797632064),(922,15237582613719651172374),(924,1441221704109391904),(926,3514711),(928,1134987379439861884),(929,1143994578694602878),(930,1008926177124515936),(931,2515281262251981717995589676318748),(932,963850593599782998),(934,1035908187637710950),(939,3514721),(940,684627416702812184),(943,3416421),(944,1116978477883990077),(945,3481957),(948,2941225),(950,1400652473018236964),(951,3481959),(954,106397573658627413568126984),(955,269902968788186869195566759980),(958,1008886589873487968),(961,981897982156111924),(962,1860053722890649650),(963,657604719426961424),(964,572024229395562561),(965,1032518465439133596883513319444),(966,1139516821281816738),(967,391848905266298909),(968,107598382910851808959569961),(970,29319919505397767626555414),(971,126034354072493372836585513),(972,1044962118283944007),(973,19647332235236435579535368),(975,1108007568553853078),(976,1176501089039917271056484411686916),(977,68915560935102388437680265),(978,423386195876323335),(983,85771571437601),(984,1585381974309847072),(985,136354073264332),(989,11806208975238779346969),(990,15385071003414905503780),(992,881519697280694527872081698848),(996,9372008966515296960686),(1001,1139536614907093149),(1002,170430141308978),(1008,1338760365869130634451910846971913),(1012,138003474841748),(1017,77078208586997683032219838),(1018,257511175429753319072771342344),(1024,2150098843603384418182525842767876),(1027,1121526065091354845),(1029,12986944728736519659541),(1031,140204444541112),(1033,1062977069301235887),(1034,1071984270032773325),(1035,8117414157133615865989),(1036,1121527164670107874),(1038,1148555360644874430),(1040,38387195238940656632381465),(1041,1819512527936544812),(1042,9224493560170953719986),(1044,77078282130749907755303060),(1045,828761848245551251),(1046,1040432680737775752),(1048,1108012515215138985),(1049,1540287703248216083),(1050,423374102456385561),(1055,1035926876180766772),(1061,15089828501747556081668),(1067,9408979023552426016954),(1073,140203706269759),(1077,129757943029936),(1078,119998505593084561080893444),(1084,96718677692073663508422681),(1089,828761849185247365),(1090,1117020816129425449),(1091,391848905736101908),(1092,11806353092076257116189),(1093,139104060145821),(1094,1585320401323089945),(1095,170428463464473),(1096,15200554001638814556189),(1097,9408708773486836179104),(1099,136349240836228),(1100,71335183677961894706487477),(1101,120960373129285),(1103,38387453479834795660148768),(1108,12987070831177568067609),(1112,115465033918153988346748953),(1115,32156158470011798677848175294201812997776034938901),(1125,391848905736101913),(1130,13208422760010325221414),(1132,1860157076916592705),(1134,1585388571379499040),(1138,175926223011869),(1139,4706083583113257583045430704406660),(1140,139104865722396),(1141,76473782579684604398510133),(1142,2892057),(1143,29319919527889374464344072),(1144,1720444885033271358),(1145,210015244755038),(1146,1720444882952806462),(1147,28412966809682178847457300),(1148,28412966809682178847457288),(1149,436896997308571656),(1150,108313439240333),(1151,1540284404713701401),(1152,7121289988699581522068),(1153,3383639),(1154,3383607),(1155,2547993),(1156,2287634973514098982932),(1157,210015244755041),(1158,3416445),(1159,37782916796576829731733536),(1160,170428664692761),(1162,1261055727171215380),(1163,9187347846801680384148),(1164,136900472733736),(1165,28412966863725374375903249),(1166,1589840493758890006),(1167,1544804497485185046),(1168,1540282755446104086),(1169,170430141284405),(1170,140204713017564),(1171,3383679),(1172,4686035995259021279292),(1173,11363464594523139842073),(1174,11363568183911840456729),(1175,101715093749800),(1176,139104798736604),(1177,140204712886460),(1178,31435650392705809076453384),(1179,1589822351347335190),(1180,140204712960220),(1181,274854729019115366590001463342),(1182,1396172513696170031),(1183,38388006895683750760792096),(1184,1724931989905735712),(1185,3800484194429417340950),(1186,10920940888539839766533),(1187,29319919527919614859722784),(1188,29319845686888028388589600),(1189,1445708813008764960),(1190,19647332235247982129479712),(1191,101709120864280),(1192,115465033918161135642271766),(1193,140204713017532),(1194,1720444884831944769),(1195,3137857),(1196,2629943),(1197,1112492474403037332),(1198,70124818818631641123307656),(1199,227053312294950),(1200,136905774579798),(1201,136349710721076),(1202,139103590645948),(1203,4685936917165254262831),(1204,262470492037476332793191841836),(1205,103366442524819),(1206,626467784069982203839075090472),(1207,1139548159443738805),(1208,139102985871421),(1209,1441221706257014832),(1211,11363649242107862130708),(1212,2150190453584585897409895756611588),(1213,26296534932603932594405401),(1214,76471679362599595298521236),(1215,3416373),(1216,1481701871268839432),(1217,421967749342159459622477478531062644752388),(1218,140204444549304),(1219,1121531562716209321),(1220,9408979015304142626978),(1221,9408979015856448610466),(1222,3383655),(1223,1720444883154198590),(1224,1139541563179573456),(1225,140204712927420),(1226,115465033918152339079282710),(1227,1071984266475577509),(1228,9334921797191997825177),(1229,140203236565190),(1230,154484739457046),(1231,14020097521897922011165),(1232,1396185707835703334),(1233,1855518784765788192),(1234,4685765761686709780512),(1235,76473265994280557752893597),(1237,9076816018191838306482),(1238,1585320401323089985),(1239,17047494782),(1240,31435650401713008196976648),(1241,1765480330611507246),(1242,31435650401713008331194376),(1243,1148557009711120606),(1244,3137847),(1245,38387896242242555199627289),(1246,10551960975468025610262),(1247,626472017376638421467923972258),(1248,1139514621721690274),(1249,1720444885033271361),(1250,1878069772278267964),(1251,1589839396126556220),(1252,37783433305410893599178784),(1253,169328817643556),(1254,12618144956902162448454),(1255,9335097462319832735908),(1256,170428463489062),(1257,1139514621251829917),(1258,38387896215219308503482400),(1259,38387896201692564689485856),(1260,2810167),(1261,89464348029142593159110694),(1263,9335160511064878760114),(1264,130857454403693),(1265,127555160891473),(1266,572025878662758438),(1267,76473782507623172875428021),(1268,1589806406750928928),(1269,29319919527907518889558048),(1270,117661570228358),(1271,122609909424262),(1272,1044961022799618244),(1273,869291495843684413),(1274,19647332235247982129446932),(1275,37783433305411993916112928),(1276,130857454665901),(1277,1544788004811014176),(1278,29319919527919614054105113),(1279,1400671166997774358),(1280,9408970004258610659534),(1281,9298230997419579539660),(1282,101716705206406),(1283,1148555905367113890),(1284,37783433354935644885319712),(1285,3210102802481169088534),(1286,3468379737511440990233),(1287,1071984268556165296),(1288,15089914069593136472110),(1289,4685909894466367594516),(1290,9298230997419579277484),(1291,12101519014403300991001),(1292,10330613552982870114321),(1293,1040433780048076967),(1294,75264709141079201391853767),(1295,12101532525202183102489),(1296,869298644079460514),(1297,1143993478645817425),(1298,105565935485101),(1299,1139538264443338916),(1300,2531609),(1301,9335174023513095176360),(1302,68915560935102388437721220),(1303,3579060207452397240342),(1304,1860056471401144342),(1305,846776246755033139),(1306,1265547233580154912),(1307,92368640614409),(1308,29319845686869884097691656),(1309,154485544763414),(1310,9335097462319832473769),(1311,1396172513494769689),(1312,136904701313193),(1313,864776896871931929),(1314,1720444882952634419),(1315,2287567419519688425480),(1317,1337586683192983560),(1318,7121289988698641997972),(1319,62871706577752443885592712),(1321,1261025489527570439),(1322,1148557009711120574),(1324,1265540635704983572),(1325,250079908047615781915729231880),(1326,1261025489527668741),(1327,170427859386390),(1328,1139536614571647133),(1329,99140034721629315506159624),(1330,15200680120022714261529),(1331,1044961022799282309),(1332,1540278906014556182),(1333,19647258394216945212899336),(1334,1261030437799796758),(1335,38388006873149807557582873),(1336,153933775577096),(1337,10330415389651463372805),(1338,10920927384338228887560),(1339,227052506890265),(1340,62870636653085369849487502),(1341,9371909852130196578344),(1342,11363433064927097757716),(1343,752170965148639282),(1344,1108009767241474203),(1345,1585320401457348685),(1346,26297162157932335048474646),(1347,7047444454062500708488),(1348,2398355979149968146454),(1349,115461750942714798480744513),(1350,5172640921854877454336033135673366),(1351,130857454641328),(1352,257506036793998641153001570312),(1353,1337586683192967176),(1354,10920940892388331929625),(1355,7748766872050519959116362566647870),(1356,1540300898461999129),(1357,124825649627337670324174870),(1358,58337681387915715420618897),(1359,136905708314808),(1360,77076142290422957662797969),(1361,1139511872942645421),(1362,9408708773487171616928),(1363,262466865186185465618499870747),(1364,140204511649982),(1365,16711999672),(1367,139103590645979),(1368,869298643609600157),(1369,14942159953224739758086),(1370,257522661627167870579594543126),(1371,8412562077158187901096),(1372,68009198625294443101831325),(1373,108211478896886720873816102),(1374,139104999022653),(1375,1261025489527685137),(1376,9335043399330276221076),(1377,9076843046387409543207),(1378,881479806639568661217031241764),(1379,139105000005820),(1380,9408911461310067622054),(1381,1022420481855627428),(1382,140204511650014),(1383,1022418282630906004),(1384,1067447680156934276),(1385,127558852305022),(1386,9298023808193663434908),(1387,1540282755446259737),(1388,1139536614974324900),(1389,66497856797758229383905413),(1390,9408965512754617917649),(1391,170430141308966),(1392,9408947493955041632418),(1393,6494006103054195196039),(1394,9076870068535266418886),(1395,1720444885033214017),(1396,9408947485158747242658),(1397,31435023095294520595759112),(1398,626466575771392427262316134560),(1399,1148557009710866622),(1400,76472970796818191319736488),(1401,1787965337627713540),(1402,10330320812410021150725),(1403,1612349146651205719),(1404,1585320401323122720),(1405,12617996332616565071891),(1406,1585388571379613728),(1407,14462598659849064669190),(1408,4685936888025981329416),(1409,108313439338637),(1410,170430141284371),(1411,170428463259667),(1412,1148557008100319422),(1413,9408979024651467980990),(1414,170429872848918),(1415,139102986404027),(1416,13208337187768711561257),(1417,210015244632161),(1418,9408947485158948569250),(1419,77078245480477032680317118),(1420,106115355779234),(1421,1148557009845076156),(1422,1860038328989302806),(1423,1540287703248683030),(1424,1720545490481061935),(1425,115465033918153988346748950),(1426,140203236565158),(1427,53199119357155448965939336),(1428,1261030437799796743),(1429,12101532534548031938567),(1430,170982581968993),(1431,14130629332913497522198),(1432,208924121587772),(1433,68916889231285583149793437),(1434,208915598762076),(1435,1720444884831576111),(1437,9335083931727190958242),(1438,140203236507838),(1439,37480722203630075017445425),(1441,1148554809681158351),(1442,1139548710005153988),(1443,19647332235236435579551764),(1444,103366442524835),(1445,828761849185206425),(1446,77078356160925530475372706),(1447,170427591024662),(1448,3800484190578643615766),(1449,1396143375564267558),(1450,896315842521899142),(1451,940931148534558564588571697184),(1452,1711436584052072507),(1453,9335178503470605254818),(1454,1585320401457348633),(1455,13208337187768912715823),(1456,1148538315932745878),(1457,1148545463832150192),(1458,119687567288490562035482690),(1459,14610298741270820560962),(1460,38388006895683750760775712),(1461,168797668150216573936684183442075429158916),(1462,120960709066900),(1463,12101532530699875459097),(1464,17046683744),(1465,11806488233050628382752),(1466,12101532540046328512520),(1467,4686035998005988163613),(1468,108312969494662),(1469,1441220604597854240),(1471,14020088513050138124341),(1472,1148557008704356527),(1473,140204444541150),(1474,1585320401456857105),(1475,175926222913568),(1476,1391629878721429524),(1477,9297974246605583335548),(1478,153933775577108),(1479,115465402853036562720612384),(1480,1585320401457242144),(1481,544759510679549845812714504325),(1482,990910128676315293),(1483,2941239),(1485,1130504673687797908),(1486,122408425186410819356295234),(1487,123314344747337198137344066),(1488,140204712566957),(1489,119688342092277903713206338),(1490,33551602663459632861003820),(1491,1585320401456799761),(1492,1589788262325731336),(1493,14905446628855839596585),(1494,129757876101316),(1495,29319919473846178935898120),(1496,1148544911525945506),(1497,257520847020840731086673985561),(1498,99515802632220),(1499,2398355985747843219478),(1500,6789217068525882196125),(1501,130307430326407),(1502,76473745681688467896443048),(1503,1540298698834763798),(1504,77078356160925530878050466),(1505,4685968444013389815833),(1506,1720444885033402462),(1507,66498484090639526938181777),(1508,1148555360443285679),(1509,17114833101),(1510,3800322035702082773000),(1511,9335178522162974015650),(1512,29319919527919614859411478),(1513,71939646596761015184359593),(1514,139102986404013),(1515,37782510954696409440813088),(1516,8412706204991989383300),(1517,37178048044889095121666070),(1518,309514329740872988338164072470),(1519,120960977502356),(1520,1044961022799421613),(1521,1585320400987488321),(1522,129757876101284),(1523,1121526065091354820),(1524,130857722839121),(1525,1540287703718486038),(1526,140204444524728),(1527,140204712624285),(1528,140204712665245),(1529,136905171460325),(1530,136904701681848),(1531,56826646987983072070380302455355416580),(1532,272378244514564324466885181462),(1533,1139547610292125880),(1534,31435871731117794965897241),(1535,1148557009912316094),(1536,869299194305118383),(1537,139104060448956),(1538,29319919527921814218211350),(1539,4612122917624860639254),(1540,114859759342597481028755488),(1541,1540278906820018201),(1542,9224480049372071608498),(1543,169328817643540),(1544,18135842874288826065534996),(1545,4686035998004109066262),(1546,12986944727638283100185),(1547,7563957791726800871560),(1548,139100570427549),(1550,10330415389651731947542),(1551,10330613566177009647636),(1552,38387195238940657773453353),(1553,11843381709105365966910),(1554,12655038445049581412374),(1555,1044961022799282325),(1556,1035947774888738918),(1557,140202632265903),(1558,1013431976714281105),(1559,1148548761964372158),(1560,1139540462862344349),(1561,139652338819167),(1562,1139548159443738781),(1563,1139548160517439645),(1564,1139548160517480621),(1565,29319661174393150728486932),(1566,240186664340723270208700227606),(1567,4685909895569302102041),(1568,170428463489049),(1569,8560118005452541927560),(1570,1071984268623028369),(1571,170432825565209),(1572,238052790673433),(1573,1261043631469543432),(1574,2547999),(1575,1148555360645005502),(1576,68010194790009567702106260),(1577,1441221704109490201),(1578,175926223011865),(1579,175934544551961),(1580,1071986467646464175),(1581,1040457421158785193),(1582,140201759989950),(1583,1396185707835727894),(1584,1148553160883462366),(1585,71335183677961894102401192),(1586,38387453493361538668937248),(1587,1121532109519233172),(1588,140204712960188),(1589,170432825843750),(1590,887310293809905828),(1591,74357498236005668575559814),(1592,9408911461862038323398),(1593,71939646596776409890603142),(1594,1148545463832068262),(1595,887308094182588581),(1597,9335174033409303806120),(1598,188022595969049),(1599,124809335308436),(1600,981897982155882520),(1601,1860038328989499417),(1602,9408708777335999340706),(1603,1261037034668236822),(1604,193520556818449),(1605,1261055728781828104),(1606,1585320401457225760),(1607,37783433305411992103944221),(1608,136904701386933),(1609,136905708019881),(1610,463924093771915289),(1611,2150175605558518084890695901233196),(1612,37781330218925865444753428),(1613,13135149190774271000612),(1615,140204712763580),(1616,16643702808),(1617,136905707946153),(1618,16710811672),(1619,704536),(1620,9335097462319832539309),(1621,292756518317850649),(1622,3969679664935341329451999059053977205614166060),(1623,1400676115739484201),(1624,140204712976574),(1625,140200484135007),(1626,9408979010356273127603),(1627,122113314174702019414401056),(1628,252559716987521837668862312452),(1629,7121298999746992775313),(1630,170437120811061),(1631,1387164214124421140),(1632,8560118009301034123397),(1633,14020088505352482988085),(1634,864795044384989340),(1635,119687567288493311217205314),(1636,170978420686877),(1637,990907379897245829),(1638,1396163717401845785),(1639,1540282755446358035),(1640,114859316620739711664037924),(1641,14905446628856040955950),(1642,117661570228361),(1643,101167217795220),(1644,9076870068535266394247),(1645,846777897163571353),(1646,66497856775238581576958099),(1647,102266461036706),(1648,1396172513494868009),(1649,4685909891719535009814),(1650,1261055728781959193),(1651,1013431975908999325),(1652,103374594950228149008539670),(1653,20771337592410081520240230993746149422),(1654,2535563670948496279326200072478766),(1655,1261055727976554521),(1656,77078356160942575187574974),(1657,1139532215585308700),(1658,11363649248705133297709),(1659,10847144917140509089798),(1660,1071986469055627433),(1661,1139536614571671721),(1662,9187307307257403064453),(1663,9076843046387410395302),(1664,436899747228958745),(1665,1116984526607818884),(1666,136349105725449),(1667,139103590228131),(1668,140204444156073),(1669,55617266207344130883035289),(1670,1148554809747873961),(1671,6936804533563708219540),(1672,6789217066326523355284),(1673,9298280535363259711612),(1674,631425893818114609917518667938),(1675,9408979025201693687970),(1676,1148554259522642124),(1677,631419546145666184945985667229),(1678,609136625549358421578226147490),(1679,626473529050426283463456137378),(1680,1139531664621682850),(1682,126455716831366),(1683,170435509895190),(1684,1261055728781828116),(1685,154487222706229),(1687,1121531562514907305),(1688,58337459990954185596313753),(1689,1044936280432255139),(1691,12101532540045724098568),(1692,1855500640340590612),(1694,486445391383273513),(1695,1265564827779784729),(1696,391858250913751047),(1697,139103590703292),(1698,136904834859108),(1699,9224480046622017315003),(1700,1139547607807819828),(1702,9408979025203304079541),(1703,1391626030229389320),(1704,76472970675221550867980420),(1705,9408978994413287473314),(1707,1265544484197007380),(1709,1076487319165960318),(1710,1139541563179245741),(1711,4685896368825353682976),(1712,8264843959344669401113),(1713,71335183677961894102442152),(1715,75264192600716640725336190),(1716,2150098845719558045365482201071620),(1717,69824827506726),(1718,7084410015749225414812),(1719,1265563178176593945),(1720,11363464594523139973161),(1721,122608030015634),(1722,8377266592201921038635446991249448),(1723,1139531663682060445),(1724,1121497474365440052),(1725,136349642924065),(1726,10330469431197724491796),(1727,702645111263600673),(1728,9335079424828760301736),(1729,1148557008704413871),(1730,105565935607982),(1731,29319919505389520752607257),(1732,11843201526082977316871),(1734,9335043392732535292066),(1735,574474001590633498625774551209),(1736,124809201172684),(1737,139103456428220),(1738,572010483352510493),(1739,3468379744109315956756),(1740,30527332525343723378384916),(1742,16020111946448387969302548),(1743,9335174024613210783912),(1744,1139532215585407016),(1745,3579060207449847046164),(1746,139104060186781),(1747,9408979015305954599074),(1749,586853704731351957705168593062),(1750,8762847738151551168705753575063574),(1751,139104865722574),(1752,860289795288826018),(1753,10331293679543891730452),(1754,9335174027911880212668),(1755,11807060257823269552153),(1756,136904701386921),(1757,139103053660188),(1758,15101067328),(1761,96725429056282854917668884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733369,get4 s2733369 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733369 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x317c61289b91329 0xeb2461c4f506d2 0xc021d6c903124e 0x18544d3816f03ee) (w 0x13946bb85cb0afa 0x17ac21f80d882df 0xd3c14c8655137e 0x5bc17f8d9f09ce)) (q (w 0x207c2728d770b96 0x15f455586150ff2 0x5bc3f840d98946 0xdaa180cdb91022) (w 0x83c0f281e9047e 0x6fc2ba8a750582 0xea415887ed0ff6 0xd3c6da8da4847f))) (q (q (w 0x64411f836b89ca 0xbfc6cf88b70232 0x1b34377874f0602 0x36446183eb0d56) (w 0x9340638aab0afa 0x406580d301a2 0x63c55f40d98206 0xdac0b782fe8233)) (q (w 0x35e4063880d02df 0x36412680010a9e 0xe3c1b18baa847f 0x114c5b543018726) (w 0x147c28e8c8d0e0e 0x40c1f584870e9e 0x8fc3f780cf0312 0x215443086410afa)))) (q (q (q (w 0x934251885b09ea 0x69a06cc0d90002 0x32e20d3c3a90562 0x1c2c62a423f84ce) (w 0x21ec6418319049b 0x2fc41ae84eb0caa 0x18d46588acd09ca 0x34406c88e11006)) (q (w 0x5bc55542678002 0x36441b880502df 0x4063826701a2 0x334c35e89bc916f) (w 0x248c6c3897b0e06 0x32c44c5835d0fe2 0x13dc24386850afa 0x1fac3ff87f902fe))) (q (q (w 0x14423f5c0fd0752 0x5ba489c3f907fa 0x22dc3f5857d15a6 0x34406c80c70946) (w 0x99c00080cb01a6 0x1fae270878284cf 0x1faa45bc26710c9 0xe0444647eb89a6)) (q (w 0x320c3f7870b0e9e 0x262c1ae816f10a6 0x216c27b857d1962 0x203443488b70946) (w 0x406380d904ce 0x22de233848881b3 0x1a9406b497589fe 0x21b206bc3a90cf2))))) (q (q (q (q (w 0x333a086c55d021a 0x1c1c5b246a588d2 0x1f8a4d3cc8d0a3e 0x1e644e649a981b2) (w 0x268447a866503c6 0x13d44828903124e 0xda4448879986d2 0x2d9c28c48918562)) (q (w 0x1bdc3798757096a 0x51c09e81450876 0x7944e8413d89ea 0x1a5c21d832106ee) (w 0x157409e89a70eb6 0x24141d681110d0a 0x33406a82b109ea 0x1d3c405843a827b))) (q (q (w 0x367c3ed813d0dde 0x22443e8894f1b72 0x15f40b782b10f8e 0x1f3c1d4854f1556) (w 0x1f6427a87df0f96 0x406389a90946 0x2f3a09ec0d90fce 0x27ac2608655198a)) (q (w 0x1f1c3e88327031a 0x32c40b7898b06ba 0x13dc31a87cb0afa 0x406384a30fb2) (w 0x3643e7813d1352 0x213421d88c48003 0x1c2c482892281b3 0x226a09ec327071e)))) (q (q (q (w 0x5163c58797018e 0xc8406680d50d09 0x51e158843a819b 0x1bf409f897f12ed) (w 0x43c1588923075e 0xc9c4748654827f 0xbec43f43218632 0x77416c43778fce)) (q (w 0x248c09f876c896b 0xd7415884eb02f2 0x2c6c2e98aef136e 0x200c41786191312) (w 0x2c7209fc1bf17e2 0x267408d46f383d6 0x1db608182b103d6 0x365c356897f1259))) (q (q (w 0x303a3cbc0d119de 0x118a405c11b1452 0x226e2f5889198ba 0x13043278be90a35) (w 0x6d44f7856a91d3 0x199a47ac00f0362 0x2fe439e85ef0f52 0x17be2dd83cd091a)) (q (w 0x262615382f70739 0x40c0c480d11821 0x2484161498b8562 0x1ab4355897f1206) (w 0x78c6d549a18236 0x179438285a905d2 0x36bc28d85c90eb6 0x29f24d3c57f0982)))))) (q (q (q (q (q (w 0x1de433e869101aa 0x17c4333826f0b86 0x12342448439008e 0x1af439e87ab02da) (w 0x1c14096812f12fe 0x248c1d786fd0e06 0x1de61588379021e 0x43c37949a9909a)) (q (w 0x17942d48daa8de7 0x27762bf8a1b05ee 0x1c0a4f7c10f0919 0xe5e0878ccd072e) (w 0x1db606881890ed9 0xcc42e388f51599 0x213250dc6190c6a 0x248a156c4f5055a))) (q (q (w 0x29261bc810f13fe 0x3541de806d0049 0x1a1c04481c3013a 0x4b41fb8aa70d3e) (w 0x11541f440258262 0x16a467c406d804a 0x2a5c2de806d118a 0x97446988950bde)) (q (w 0x1cec3b787231206 0x5b40b4873d0f52 0xf34246873f0d7e 0x2664401817909ea) (w 0x1792036c2a705ee 0x48c2d483a304fa 0x15b42b7895d118a 0xba40f181f100da)))) (q (q (q (w 0x43c246873f0e0a 0xcf43c682b106f2 0xbdc15384f5105e 0x94462406d879a) (w 0x26c26084cb12ca 0x5b428d81ef03e2 0x1afc3a782e902d2 0x115c39f89030e0a)) (q (w 0xac408787c3091a 0x26241d2835d033e 0xf34401817900da 0x234c44a82f71332) (w 0x12ac15682a709ea 0x26a2012c5130906 0x2c642e5817913ba 0xd3419e878d1006))) (q (q (w 0x234c44a82bf069e 0x1b646684f5105e 0x22627a81790ef1 0x12040ae80310829) (w 0x30c4071819712ca 0x1194044880309ca 0x248c381873d0912 0x234c44a8379021e)) (q (w 0x26e012806d09ea 0xac408789a7161d 0x1f0c4168457070a 0xd740b8819f0246) (w 0x24bc1538989074a 0xafc036809b109a 0x9446684f5070e 0x144c24184ab11c2))))) (q (q (q (q (w 0x11942fa8ac4804b 0x43c4ff87d480db 0x48e1e6809b8562 0x362156c87b119a) (w 0x1bf46c1883112fe 0x26c491837f078e 0xd7430c887b0562 0xc84658830d1962)) (q (w 0x366156863510f6 0x10ec04b83cf0f41 0x1af44de80d519ea 0x4b4097888712fe) (w 0x200c37e87030f1e 0xd9c04d8923075e 0x139446282b1021e 0x61406c8655158e))) (q (q (w 0xc84469889509ee 0x2eaa04bc63510f6 0x10e4023809d0d3a 0x5a40b6848d025e) (w 0xe2c35e873d0516 0x1bcc56f870b0e06 0x11e1b3810f03d6 0x2a1a06ac90511b1)) (q (w 0x120409281271606 0x49401340d988de 0x3643d940278882 0x2e845e583e3004e) (w 0x9ec1398635159a 0x31ca013c0e71962 0xd40568acf0bbe 0x2c0c20a802d000e)))) (q (q (q (w 0x2b2016c0e70902 0x1e8c2b1802f0bbe 0x183c3058a2d1696 0xf8c0738027005a) (w 0x360c30c85cf1742 0x32c413d827704e6 0x29b43f14027924a 0x23a414587c3004e)) (q (w 0x233465882730716 0x270412e85cf008e 0x13dc41788d30632 0x43c1f1880302f2) (w 0x1d3c355870b06ce 0x9e43d884d01aa 0x11c2d3832b0941 0x5a40b6812f04de))) (q (q (w 0x1c0c3b786bd0ad2 0x43c0f58adf0e02 0x9dc1bf402d86ce 0xbe30682b90ad6) (w 0x2b42f08a0518e9 0x1c01584570f86 0xb6416a867503ba 0x34a43f1402b88a2)) (q (w 0xbc01580c712c6 0x32c4566844f088e 0x146c01688cd0c32 0x10b42e684c1118a) (w 0x2c6c4a98933158e 0x354355874f004e 0x5e427b88d3109a 0x18d432d83e31006))))))) (q (q (q (q (q (q (w 0x9e43d88651742 0x5a435281310611 0x6435f89030e42 0x7743ad874f0ea6) (w 0x23142d8851b0aea 0x194c216845700f2 0xde408787c3158e 0x67c30484c11b5e)) (q (w 0x25f416a8ac105b6 0x234c44a82ed01ce 0x200c0bc84f7105e 0x66426834907c6) (w 0x5b42df85bd15fd 0x1af43d586670cfa 0x11a4037806700ea 0x4cc38187050be2))) (q (q (w 0xde40f58a3f1ad6 0x1aac536402b81fa 0xde4017cc83005b 0x200c0bc84f7008f) (w 0x643f180fd07c6 0x8ac1c24019909a 0xdec01040678452 0x11bc3084021869a)) (q (w 0x6cc0da840b00eb 0x184c0108d5280f3 0x215c1da8d4681b3 0x144400a800d0022) (w 0x496678863500f2 0x1c0c3b7873d1575 0x49e0f58ce10e02 0x1202096c6ef0875)))) (q (q (q (w 0xd6400480dd082a 0x2494308830f057a 0x494269846f052e 0xbfc5558bed0a5e) (w 0x120c5e586130c6a 0x184206ec4a70a26 0xa5c2978359061e 0x33c4269846f1272)) (q (w 0x33146c286351962 0x4be0048414824b 0x4ce16482bd0902 0x33540a7814d0155) (w 0x18442978bd302de 0x9ec231846f0266 0x215c52a85eb0a22 0x24e449285cf052a))) (q (q (w 0x13946bb83570686 0x3742c48d09024a 0x1e425385130906 0x37631a86131796) (w 0x33c4640835d072d 0x195427284d319e6 0x18d4289848301ba 0x3762538bcb0c26)) (q (w 0x48e09381231075 0x211c6a280d50259 0x15b4158812310ea 0x9cc2f5857d0b12) (w 0xc64186835d06fe 0x1104275861315de 0x48e06e85cd0d72 0x49615b80b91069))))) (q (q (q (q (w 0x49e3f6898b0f99 0x1a4c3fe898b0fb9 0x34ba093c127021e 0x8a4512412d85f2) (w 0x53e2e686b8829b 0x184424080c10579 0x21441e68a488183 0x1f6c6578c6a82df)) (q (w 0xe5a145c1eb0fce 0x230404442ad86f2 0x1f32164c8c70ff6 0xab642887ed055a) (w 0x2014015c17f0055 0xea42418c330eda 0x2243e3428b8516 0x2261d487df0fce))) (q (q (w 0x3446438a2912ed 0xc8402388048643 0x30cc08182b102fe 0xa2c04482c90906) (w 0x211a023c3a9055a 0xac3ed408982de 0x120c6198d3d118e 0x5fc017402b8752)) (q (w 0x23443ee810f06f2 0x30c42ce80890056 0x30cc02384e506d6 0xc646a1402b8906) (w 0x367c23c81270a8a 0x28ac2d4858309ca 0x129c2418c330056 0x6245c489768057)))) (q (q (q (w 0x22fc3fe802f81a2 0x240c1b98c82808f 0x1ab4355897f120a 0x34f455e843a8113) (w 0x32543f3416f8562 0x17143b48a748517 0xb266ab8120855b 0x194a190c32701a2)) (q (w 0x36ac10d8cc11aa2 0xac40818b50867b 0x139461a43578fce 0x231c41087da86b3) (w 0x2fec23c854486d7 0x2c7469c43738b52 0x33d41af822c870b 0x157c34b8ccd183e))) (q (q (w 0x23e439f80710e0a 0x40c0c982b1091a 0x26041f7422d879a 0x3443788c1e872f) (w 0x82a1f4c2b1064e 0x10e61c18cfb0c6e 0x172423c8aaf0415 0x113e2d48bf317ce)) (q (w 0x282c17285f50aad 0x155e69385668943 0x40c27a80891229 0x178603b87c48113) (w 0xa9611082a50f89 0x128427585f91519 0xf340f586930ae6 0x1a7625387cc8bdf)))))) (q (q (q (q (q (w 0x1a2423d80070969 0x12d613b89c11b1a 0x24cc20a82cf18fd 0x27b42698007124a) (w 0x12d463a84471902 0x17ec658844f0c1a 0x1f745c1880f0afa 0x2f2c241810f0d26)) (q (w 0x13dc3e5869d1742 0x1a4e25387e7094e 0x1cba34fc6131a99 0xb8c21682af00ea) (w 0x29543bf835d0b4e 0x16ec1348ab30e0a 0x2fe447b89430e7e 0x40c31a8487091a))) (q (q (w 0x153c29783cd0752 0x1d6422852b0ade 0x2704577827312d9 0x24e42c18ac71b42) (w 0x1fb427b80750a62 0x184c31a85ef1012 0x40c1f18a431796 0x120203ac6930d3e)) (q (w 0x36844f689251776 0x307c63a80c7088e 0x183430586ab096a 0x15f42fd8cb11aea) (w 0x2e8424188471706 0x121e081869f0102 0x47c25ac0d50d55 0x290c243807b0bdf)))) (q (q (q (w 0x1a7c081808107c6 0x182e23c854c890f 0x16a42c18ac7059a 0x209a34fc6351272) (w 0x121c378c1b50bf6 0x1a7e34f8bec890f 0x1a7c3498075090d 0x2ff42fc84a080eb)) (q (w 0x177c01481a48d3f 0x19d43298b5b0b62 0xe7448b82db0c12 0x2bc42478b1908f6) (w 0xf8c5768bbd1b02 0xd241778b49094e 0x2a7c2ff83728053 0xbbc01485830bbf))) (q (q (w 0xee43c840298102 0x206303859d0902 0x181c2fb8c9b0ca1 0x1d7c26c81450876) (w 0x20432a4145837e 0x31c0a283191806 0x2063af84d90f16 0x51657b89e316dd)) (q (w 0x202283c5071599 0x7ac2e2408192fe 0x1bce07389008ca7 0x15d40e083bd0a71) (w 0x1da63c68d20877b 0x3443b6c1031015 0x134c27087448ef3 0x337c40982388e8b))))) (q (q (q (q (w 0x16a43028639147a 0x1414524478f8b0a 0x335400388e68f23 0x1e3c21c47a193da) (w 0x1e3e68384398706 0x1a7a0a0c2b50281 0x1e8e0f5869f8206 0x1fee0f583cd0d3d)) (q (w 0x322a030c09f00c1 0x22ca04fcc830d56 0x296448a481383d6 0x61c0df83209043) (w 0x28ac3028898904f 0x16a41c18bfb12ca 0xf34459482d8b06 0x221e3568c8a90af))) (q (q (w 0x34a244cc40b0769 0x5ba460c3671ade 0x236632987730d2e 0x1f54473c5f9163d) (w 0x141404f47d5821e 0xf1c67448e986d2 0x1aac2b289051206 0x40c523811f03c6)) (q (w 0x24561a98d8c9203 0xcf2347c5050d1d 0xbe41538ca30bfa 0x15cc3fd433d8b12) (w 0xb761a482dc92a7 0x32ca14dc5cf0535 0x1b7c5d5496386ba 0x1ff40c487dc92db)))) (q (q (q (w 0x40c0b9811e92fb 0x32dc12e831c9303 0x131436f83531b1a 0x147464684530982) (w 0x32da4c4c18d0a3e 0x132c29049a7863a 0xa0c1c849a988aa 0x269e4d383650507)) (q (w 0x13cc27689a90dbe 0x20dc402818d1312 0x2cfc10749bd91b6 0x704039853b07e2) (w 0x1b7c1dd8b2b0d0a 0x247c2cc899480e7 0x13d40e0c379021e 0x3543a789ac8a77))) (q (q (w 0xa0e1b682828b33 0xb462a582d10901 0x4322a5cb491019 0x1342083c86d020e) (w 0x1bc57a410d8db6 0x26560378a728db7 0xcae19582870725 0x232238cc6790e31)) (q (w 0x26ca4eec58f15ee 0x2bdc2e286d904d2 0x12142ab46d993ba 0x40c60e4485878e) (w 0x34c06586868aaf 0x147c1f2848c93bb 0x3242ae89a9198e 0x11a419b49e38036)))))))) (q (q (q (q (q (q (q (w 0x123400d804113c6 0xeac08f811b0912 0x1ec63d885ea8083 0x1086210841d0a89) (w 0x247c355858f0081 0xda41f58bc3123a 0x287a020c10309ea 0x1a1418e491f879a)) (q (w 0x27fe0818c5e93c7 0x70218ecab30639 0x2c3458f41c18a0a 0x1bb603886ec940b) (w 0x10e2505c46915f5 0x35b221ccd0709b2 0x156250fc5cd1aba 0xb7e4c68a9b05be))) (q (q (w 0x1b2c33e8ab314b9 0x8c448a45598d8e 0xb3411046cb846a 0x34f44324a25843a) (w 0x28b625388c5119a 0x28b651684a71099 0x25dc21d82610199 0x1a5c0358ce113b6)) (q (w 0xab440187050dae 0x7ac1588da50ee6 0x219443d85710ca6 0x129c462884d119a) (w 0x28b42c6859d0752 0x1a5c31a816e80d7 0x194c202877311c2 0x231442688cd10ca)))) (q (q (q (w 0x1ac25380cd9172 0x364275881c80d7 0x1fb40c480d111ee 0x2024426863517e2) (w 0xf3401581031076 0x213442387cd1076 0x1f6a0b7c06b1086 0xab62b987fb11b2)) (q (w 0x1f745f88103008d 0x18d415688b310ea 0xac3e840478562 0x15cc3fd87e30fb2) (w 0x22cc0158874855b 0x5bc02382ad119a 0x254c41c402b80d6 0x5be42f87cf008f))) (q (q (w 0x2f02015c06b0056 0x320c0d442ad81b2 0x13dc28e81270e9e 0x24cc1ae84c109ca) (w 0x374091818515de 0x3761c386130c6a 0x22cc42187fb0fb1 0xbfc4c2856d01ba)) (q (w 0xac03580cd070e 0x21444b3822c819b 0x212442287cd14f6 0xac41d48483108e) (w 0x10141ab836a81bb 0x40c461412383d6 0x48c46887dd024f 0x254c3ec40dd81ba))))) (q (q (q (q (w 0x33406e88b31086 0x1ac0b7806b0056 0xa3c34586e48057 0x119c262894680d7) (w 0x336067884b07ee 0x1f8a06ec4a31099 0x5be25281238946 0xa640a241a98056)) (q (w 0x2043b4871f0ed6 0x20bc462858b10f6 0x5162b983cd09b2 0x51404086ad19c9) (w 0x3742b984a3118a 0x2332040c1a90056 0x20601580810946 0xac04084a310c9))) (q (q (w 0x20634e884c8057 0xb7400cc01911c1 0x9a0a2c82f05da 0x30844704027857e) (w 0x1f8c0a2887b004e 0xac04083cd1172 0x1f646108692828b 0x2040a284a70052)) (q (w 0x1e8a0a2c02b079a 0xf34462884d0ae2 0x1d442841a9828a 0xb760818ce2845b) (w 0xa41e68843045a 0xd5c2b987a286af 0xf3401581450352 0x30944938b22828b)))) (q (q (q (w 0x121c08f88d10d56 0x1f741f1897d0206 0x22cc01488cd094e 0x233425387dd00f6) (w 0xae0a2802b108e 0x2efa03ac65b00e9 0x13d408189bb184a 0x6a61b18968828b)) (q (w 0xac1abc4a50fc5 0x213446285710ff6 0xae01584a3119a 0x2134432813f0049) (w 0x25c29d88e0804b 0x2314432802b004a 0x120c50d8018804b 0xe3c4b889548033))) (q (q (w 0x1d6c3a78715124e 0xf940dd409786d2 0x249c36889cd0b26 0x1c5432f84531206) (w 0x147c646870b0e1e 0x97404b89890e0e 0x13d40c68575122a 0x269c4c78072812f)) (q (w 0x1d7c49387210212 0x1d4c48e87150dae 0x10b43ad87510e9e 0x25c2608daf0a3a) (w 0x234c44a864106d2 0x200c0c68575105e 0x36b2039c4f507c6 0x47c355855f1206)))))) (q (q (q (q (q (w 0x9c03988e08213 0x23142a7801910f6 0x22e40158025109a 0x25c48e8afc8033) (w 0x1f7c3e3818d06d2 0x9627a87db0f96 0x9403d81930211 0x249c5228798804b)) (q (w 0x25c260851d0e9e 0x1f7c3e3818d06d2 0x9408187db0f96 0x15f400083a90a9e) (w 0x64c020402589ea 0xf8c01282bf0102 0xac2be84a70002 0x172c3a28914804b))) (q (q (w 0x61c1b489010b92 0x210c3ec87f900f6 0x41f18025103e 0x64015857d094e) (w 0x61c1ae8900804b 0x1fe42e38cb100f6 0x15f44218b710fb2 0x1c4c3ad89bc804f)) (q (w 0x40c08f86b30abe 0x1a4c116807b0326 0xea4012802700ea 0x64253800107c6) (w 0x129c00040258056 0x640128029004f 0x9625180198056 0x249c3898c571515)))) (q (q (q (w 0x21ec67286ab0d66 0x9425287e3109a 0x70447040298032 0x120c0148a1b0083) (w 0x2b92012c0250056 0xcd44fb40298b92 0x2002015c189099a 0x5f4204407383ca)) (q (w 0x2bcc172407586ce 0xac406580d300e6 0x25e4f0864a8103 0xfdc07980f90d0d) (w 0x4fe1a68bd48213 0x1ec53a825f041d 0x186c4db422d837e 0x174c1eb8c70869b))) (q (q (w 0x47c00d811a86d7 0x7c41e9869e8037 0xa1c19687f487cb 0x6c34344098326) (w 0x1c3c4828681160e 0x313456f44878e16 0x14ee01d803f0e36 0x49400d811f066e)) (q (w 0x13dc06a88c10d56 0x15e42b0458b8206 0x2c922b0c6150a5a 0x35c22c9c99b00be) (w 0x15fc68f464b8666 0x75c5678a668ca7 0x1a4e2bc85488cbf 0x5dc27b84cd13d5))))) (q (q (q (q (w 0x2c7c25986d88e37 0x1d7c481898d050a 0xe5c35686ab0862 0x14ac2a788f9023e) (w 0x250a259c3cd0ade 0x10740d6474583c6 0x24b458f41ad87f2 0x1ab4355897f1206)) (q (w 0x343a20ec0d11afa 0x179a3a9c2eb1442 0x114420476b8b72 0x6c40da85668f33) (w 0x1e8e1538d328acf 0x1fd63e584a7105d 0x31ba3fdc5a917c9 0x20060da81b1001e))) (q (q (w 0x151a03cc63b00f1 0x2b6240ec1b5035e 0xf820dac1b5035e 0xd242a543e1887e) (w 0x6cc5a5454b901a 0x212e40682ed035e 0xb6246cc4fb0a31 0x1e248ec80d176a)) (q (w 0x1bd203cc40307fa 0x8ca025c6ef0096 0x24b6171840392b2 0xc64194832f1239) (w 0x6ce0d7800f0366 0x2eda48ec71518a9 0x5024aac2b10652 0x6c58382e300d2)))) (q (q (q (w 0x1bfe34086ff023e 0x132426184f312d1 0x122e2f8848a92b3 0x17e42758863111d) (w 0x24144818c0b091a 0x32c33e486381fa 0x2c1466683368cfb 0x2434326488f8752)) (q (w 0x243466849678e1a 0x15f42f5497192fe 0x9841af89589313 0xe4c1c785210a3e) (w 0x40c663848892b3 0x1b624dbc0d70aba 0x2fe229cc5390776 0x30ea4ddc5bb1866))) (q (q (w 0xf3425188bd02fe 0x126c45787e70206 0x16244dd85ea937b 0x26ee45783cd08a2) (w 0x1a7c0f1858912b9 0x231c2b782f300c6 0x8c424d88af079a 0x257606388370ea6)) (q (w 0x123421a84670a71 0x1d7c481898d1816 0x25741f7871f0e3a 0x21fc3a982931376) (w 0x22f4434889d106e 0x15bc295854f0946 0x22bc08183cd118e 0x1b62149c0c70936))))))) (q (q (q (q (q (q (w 0x115435584ed131a 0xe5c08f88f908a6 0x10d61e6856f0a9e 0x1dc3e285891885) (w 0x1a7c0f1843500c6 0x40c4de82930326 0x21a417987e7113a 0x231c2b784a3117a)) (q (w 0xa4e24d88af079a 0x7441498a4111a1 0x129c43481b705e6 0x254c457429391c2) (w 0x23e221ac8510936 0x148229cc4f30792 0x234238ec4550992 0x12d443f471f9556))) (q (q (w 0x3f438f82ef023e 0x22bc03d843502fe 0x1f9c251849b117a 0xf5c014443590a2) (w 0x1d4e6ad8bf28e3f 0x8a412482530f91 0x129c14984348f93 0x77a149c8e110d2)) (q (w 0xc8221ac0350a82 0x7ac52f4321830e 0x238c19489708a83 0x1304190880509ca) (w 0x2086158882092bb 0x94c5f38c9511a1 0xcc23e81df03b2 0x22bc25188bd057e)))) (q (q (q (w 0x25c642887e70936 0x2f9c4ddc28b11a1 0x26f6129849b115e 0x356c25e80c51049) (w 0xafc14588d11032 0x14f41e0815b117a 0x26f423b8479086a 0xafc0ec824f04a2)) (q (w 0x126c45784a3117a 0x21fc190880512e2 0x21443f3807b036e 0x16ac6b389ba818b) (w 0x120463f846f0a8a 0x221a29ec5830786 0x22f429e882592ba 0x128c06287e700f6))) (q (q (w 0x21fc4b8849b115e 0x4e2062c851036e 0x14f6240815b08de 0x93c0048035104a) (w 0x19d40ed81df0456 0x21fc1908805018a 0x126c45782bf036e 0x25c442887e700f6)) (q (w 0x2cc22280aa818b 0x356c2f243218332 0x111612982490f92 0x138c222857d1375) (w 0x111624d88af09aa 0x3440c483350591 0x76c4718445100a 0x22f415f81b70032))))) (q (q (q (q (w 0x1ec24d88af0946 0x482222c8510fce 0x1ec06881891a7e 0x28a408f48258fce) (w 0x2342443c1031396 0x1d4e3a9895d92a6 0x209440284d509c6 0x128c45e84c1088a)) (q (w 0x21443f3849b115e 0x12042378752888b 0x126c45787e710a2 0xa423185ec8ea7) (w 0x23ec46886c5078e 0x9440ae81990516 0x10d42a18249049e 0x22bc45e875318ee))) (q (q (w 0x21443f3807b0936 0xa2e2c189f08493 0x92612483c118fe 0x14f221ac4cd1049) (w 0x8ac1278009006a 0x92433a81db03be 0xafc4718435100a 0x22bc25188bd10a2)) (q (w 0x111406289710936 0x3144168018818b 0x128c24d88af088a 0xca44a6401991c2) (w 0x7ac1e684a0818b 0x2384253801883b7 0xd9c15880c48033 0x92625388e083bf)))) (q (q (q (w 0x126c45781031b39 0x10d63f381b70562 0x111627984530f29 0x1a40f8899d023d) (w 0x1dbc132855a8a7b 0x2a14380892d0bea 0x40c0f7893d06ca 0x32c0698d688ab7)) (q (w 0xf3429e8d9d0ab6 0x128c45e81030562 0x4468836712f6 0x236c0be849b115e) (w 0x1f9c15f81b7113a 0x4b435181e08ceb 0x17f431c863704a6 0x21fc1ac834f1b4a))) (q (q (w 0xafc47084e50cea 0xa92096c2490032 0x2834031807703c6 0x128c45e8c3311f6) (w 0xbe46dc88d1079a 0x126c651861f115e 0x8fa152c2f90fce 0x320c32e801b1416)) (q (w 0x21fc0be81de8c3f 0x6dc09688e3054a 0x9243f3801911c2 0x5cc06884348033) (w 0x92400c88050fce 0x98a00cc8e10526 0x1a4529412d80f6 0x47a0efc72b0aba)))))) (q (q (q (q (q (w 0x29d2024c0690092 0x54a131c07b1496 0x4e205fc0bf0186 0x1ca061c15d0972) (w 0x2acc4d341398646 0x404032828e8527 0x1b8434886850dce 0x1961c9838f04c2)) (q (w 0xefa080cab71631 0x14b434942a5881e 0x62403d89b4877f 0xac4025843a881f) (w 0xde1e18036886b 0x14b43628a1d0ac1 0x61c06889f48787 0x13d45b444b98562))) (q (q (w 0x110420f87828ac3 0x2b0c24644b7896e 0x197608189030cba 0x2fe22b5cc610ad5) (w 0x20fc295856f0206 0x129c3e7800110be 0x2ffc52a84eb0b76 0x126c42c88670c26)) (q (w 0x218c126467590ba 0xdec18c827d10a6 0x203414b8655179e 0x13ac4fe424d8c6a) (w 0x1fac3f78189029e 0x20fc12684c109ca 0x129c42d87cf0002 0x219c24d88590946)))) (q (q (q (w 0x1d3c446414f8cea 0x1ba40a7424d9906 0x160c50f8ac684fb 0x13943f58aef0b6e) (w 0x18d4309880d04fa 0x214a0a7c14f10ce 0xbc417c87cf028a 0x5143e7427d8402)) (q (w 0x21a4013885f094e 0x217a2dbc867029e 0x1d1419e4675804e 0x17fc081837310ba) (w 0x129c65185890f9e 0x21a427a802710be 0x219c2db8853029e 0x9463d8a9e867b))) (q (q (w 0x1ad219ec867067a 0x23e428e8455019a 0x10b403d8189081e 0x13943f587cf0fde) (w 0xf3441684a70982 0x13d443088550ae6 0x9441c814f10d2 0x336433867510ce)) (q (w 0x334013827d10bd 0x53c4348867067a 0x33624d8858804f 0x128c42d4027804e) (w 0x29c2013c027029f 0x20fc4f7427d82e6 0x185c3d388590d2a 0x9c6dc86271216))))) (q (q (q (q (w 0xdf45e4433d89fa 0x103e2ee83a486e7 0x16de309880d032e 0x20e430bcc9510bd) (w 0x19d64328589101e 0x184c31385b70f9e 0x67420745b790ca 0x189c40685b710b6)) (q (w 0xe8a207c8650c26 0x189c0ce85b78bba 0x2ac41be88650c26 0x189a349c80d081e) (w 0x216c43286130cea 0x65c2db46758d26 0x184c31386750f9e 0x103c558837d10ca))) (q (q (w 0x271c28c440f901a 0x103e20788588a33 0x26222dbc6130fe5 0x171c5d8860515ba) (w 0x20344a9885f0bf6 0xbe441c88590c26 0x219420782fb0f9e 0xe6425d81588ceb)) (q (w 0x12dc220851104b2 0x262468d85e50b6e 0x2ec42be852d142a 0x20342fd85c71706) (w 0x217a0acc0270c82 0x1f3c33a815912a6 0x103c17c82fb1072 0x219424d886510b2)))) (q (q (q (w 0x65c4498d3082b3 0x12de24d8864881f 0x171c480835d0b6d 0x20e403d895310be) (w 0x12dc42c82f90c4a 0x1fbc251885b0312 0x219425387cf02b2 0x3424023885e82b3)) (q (w 0x129c3e78159101e 0x11e25b885910ca 0x21a417c85890679 0x185a0acc865008e) (w 0x1f3c0ac88391556 0x219424d8859094e 0xd2c2e58a14867b 0x1abc47846179562))) (q (q (w 0x185c2e58bf28ceb 0x19d41ae83a11562 0x6243db87ef0556 0x1aac5368a1902e2) (w 0x40c4a9885f07d6 0x1f3c27a833d0c4a 0x203424d84a710b2 0x9c02388690c82)) (q (w 0x53c0ac883910ca 0x1e3459d404790ca 0x187438f414f8532 0x82c2d58bac82b3) (w 0x1c4034855c8533 0x266c2c989ec867b 0x1a4e1558cba8c2f 0xd362e6850f0699))))))))) (q (q (q (q (q (q (q (q (w 0x2c520acc57702b1 0x13c44b446a38c36 0x67c15580b28d5f 0x1ad627e8b5c8167) (w 0x19c2370c191157d 0x1caa374c6351a2a 0x3cc07c855d0d06 0x29e13d80a68e3f)) (q (w 0x125624884950ced 0x19de42782fd0fc9 0x36c233ec0d30cf9 0x1fda125c30d0496) (w 0x2164186c7d701a2 0x1b662a786d88e8b 0x1daa3a9c18d191d 0x20c46c783f9087e))) (q (q (w 0x20643068bb9052a 0x185417985890936 0x27b42238b168ed7 0x3cc07c83608f07) (w 0x11ce23989de8f1b 0x25a23d3c20b0a89 0xe3c32682610826 0x9866048b590726)) (q (w 0x325a1e1c5790785 0x323428e851f0986 0x1ede38e89688827 0x1fae1718cf705c9) (w 0xcb41c682410c8d 0x23c41368bc4871b 0xf0e2a783c284db 0x197a26fc4df1859)))) (q (q (q (w 0x15dc014464781de 0x194e2fe86528053 0x247a01bc0eb006d 0x163c5d2465f8ae6) (w 0x6b621281ac8fdf 0x4b2222c3c90889 0xeac436412d8ae6 0x20360bf8da28fe7)) (q (w 0x41a412c2291b1d 0xb4432c41078756 0xe16081838485a3 0x1c6a1d5c4110e8d) (w 0x13dc1264411865e 0x76e2b981da849b 0x14f22b3c567137d 0x2cd4130453d81fe))) (q (q (w 0x141e31d850684c3 0x158a144c32d0511 0x18643028a0704e2 0x1c6e1148ad484e3) (w 0x19223a3c589091d 0x314a257c62d095e 0x82241ccae712ae 0xcd4495420996a6)) (q (w 0x441ed802890bb 0xa630a852d0516 0x1982025c04b1395 0xa2e0c383690866) (w 0xa961f782a507d9 0x27e1b3807b013d 0x185a1edc07b11d1 0x254c46743ef9686))))) (q (q (q (q (w 0xa9638c82a48867 0x16da330c10f03b5 0x1d3c5f145b78b8e 0x217e26085988e33) (w 0x237a430c0fd11ed 0xbb45524863894e 0x21b603d88ee90cf 0xcb42d089670725)) (q (w 0x10ac2dc488d850e 0x17d41de442b84b2 0x22761e48b749127 0x2eda474c4f50d9d) (w 0x362215ac31f056a 0x29a417148ef8206 0x252248fc9051206 0x24ae0c6832f099a))) (q (q (w 0x24b627b89371359 0x251c3a885f11389 0x222249bc4f7135a 0x1d3c3d8494786d2) (w 0xd746c38c830502 0x2e0c2e385b709d6 0x9c42c88e910d2 0x128c42d87cf0326)) (q (w 0x12dc2be804710a6 0x13342c544b7894e 0x215407e892d0b17 0x128c42d8193004e) (w 0x20fc3e7804710a6 0x9e06684b7094e 0x3052023c4eb1705 0x6545c240cd899a)))) (q (q (q (w 0x9e0138864896f 0x7fa12cc25915a1 0x112c02d41ff80a6 0x112e31f831680b7) (w 0xa9c1a4814f0201 0x53e25388aa8203 0x79438286d70411 0x1ec643380268413)) (q (w 0x9a293c50b0a4d 0x1fa41ac47cf9442 0x214e1a48026907f 0x2f8242ac0df1715) (w 0xb6a42cc52d0aee 0x35a42dcacb184e 0x2edc00f81050216 0xd9c15880c513ea))) (q (q (w 0x13d44908bb6803f 0x1fba082c193184a 0x143c299410b84d2 0x35f40c38a3484d3) (w 0x20a641480268a67 0x4061a481010749 0xe52123c551048d 0x1a5c50c820f0c96)) (q (w 0x25e21a4c55f0dae 0x176c6b143958196 0x176e2e383c28aa3 0x311a432c49b1081) (w 0x17c44ea4867965a 0x23ca434c4f517a2 0xc5a479cc471372 0x10a42dc414b8296)))))) (q (q (q (q (q (w 0xd2c0618152862f 0x10540188b928187 0x20fc31c86370b52 0x120409785d882a7) (w 0x56c30384bd062a 0xc5643187e4825f 0xc061418cd30601 0x1232214c4a31175)) (q (w 0x2f6c3a944bd93f6 0x1d4c19b45d9899a 0x2f4400d811b0be2 0x240c505875b0abe) (w 0x1d4e0c9851d0e9e 0x45c19e84450e55 0x252c4b948bb8196 0x114013494989fa))) (q (q (w 0x255e0bf8a6c9297 0x17ec2e38605093d 0x259e4cb8a14893f 0x1e523b5c5cb0ed5) (w 0xf5c2b2497188a2 0xbcc52043d78b92 0x7dc67f4565804e 0x9a4bccd9312e7)) (q (w 0x95c2dc4989930e 0xaec06f82d884af 0xaa42f08a6a932f 0x40c0c983290502) (w 0x267611e80648bc3 0xb0400d83930196 0x25fc359870b181e 0xea437e8703120a)))) (q (q (q (w 0x40c1948bb706be 0x25624d3c1930562 0x1c4c3ad896908aa 0x221c359855f047a) (w 0x874031811f14d6 0x17844d382e503c6 0x301c5db836506be 0x415888e30652)) (q (w 0x40c2228987004e 0x160425387e70326 0x236c1d4861510a2 0x126c457887f0032) (w 0x80c17249ad917a 0x1aac4438a6b120a 0x40c471811f0652 0x1f9c000807b0326))) (q (q (w 0x21fc25380270562 0x26b445e849b115e 0x121418c8a328407 0x231c36f8a17196e) (w 0xea46ad820b081a 0x1c8c48283b911b6 0x197435987130d62 0x40c03d811f0d56)) (q (w 0x18fc606440d8b92 0x2f6442c82390572 0x172c003840d07fa 0x20dc30a88190892) (w 0x64c03d85390402 0x6425387e70206 0x11dc2be849b115e 0x32dc3ba86de881b))))) (q (q (q (q (w 0xb6446383190aea 0xea4206860d0a5a 0x1ac4391853911b6 0x157c3ad86b30e26) (w 0x40c0c9807b023e 0x22bc00c84a70fce 0x13b445b440d8936 0x47c3558903081a)) (q (w 0x1f9c03d81930206 0x22bc4d68203094e 0x21fc45e847d0936 0x2fcc50a42038946) (w 0x10362be82290b96 0x82615882090691 0xfc40368455136d 0x1c9439f87671656))) (q (q (w 0x208406580d30412 0xea42ba81bf005e 0xd26081807b0562 0xe8432e81710059) (w 0x12fc188830f09d6 0x8e431f8a810c22 0x40c2be8615081a 0xf042d68d5b0aa2)) (q (w 0x231c29683c30a8e 0x11f423b88510692 0x36e43f388e3117a 0x129c01380010946) (w 0x20dc30a857d091e 0xe1c1dc801911b6 0x126c457402d8406 0x2eda016c479005a)))) (q (q (q (w 0x1cac36f8af31046 0x19242d0859f0c5a 0xca415883a91986 0xeec6a089b68407) (w 0xbc1d4834900da 0x34c06580c70562 0x8243b3873f1042 0x40c03d81bf0aea)) (q (w 0x119c0c8891a80db 0x116c18487c509da 0x1a9c6ad8a0308a2 0x227403684d509c6) (w 0x32c06982090e4a 0xbc41088e3100a 0x40c15881bf004a 0x9c45788bd00f6))) (q (q (w 0x123c24d84a306ee 0x21442ba857d1556 0xea430a83871b72 0xb41df88c711b6) (w 0x7945d9402f8032 0x1b7c4b488231756 0x22346038b590eea 0x238c48687230eb6)) (q (w 0x9435686b10abe 0x8042ba807b14da 0x111446388db0752 0x2562036c1030326) (w 0x1d6c20982030a2a 0x7140e1890d0e26 0x221c35686b30abe 0x78c10e8063023e))))))) (q (q (q (q (q (q (w 0x3334172836506be 0x238c4d383290bc2 0x261c01380010562 0x231c46d83a910a2) (w 0x111400c802d077e 0x129c3f381030326 0x21fc30a84a3117a 0x15f424d88af005e)) (q (w 0xc7c5d582328323 0x6ec36f8cb71046 0x1b4c3898c070992 0x9435886b311c6) (w 0x15d403d8a6d00da 0x40c22281910402 0x22bc45e87e70326 0xea424d84a3094e))) (q (q (w 0xb41df88c711b6 0xb6017887f0032 0x187a017c1031af9 0x1d6c3a7855f1206) (w 0x3112036c1030752 0x6462c084510b8e 0xaa40a6c14d1429 0x1b40c8851e8377)) (q (w 0x153c3dc84f70f4a 0x1b60bf802d0402 0x157c3ad80470a3d 0x5fc03686e108ae) (w 0x203a036c02d0206 0xe4a0c8c02705e6 0x1c2c1608b31133a 0x24144bf890d0d66)))) (q (q (q (w 0x32c0c986fd0e06 0x19220e2c32901a6 0x122c3718b7f0836 0x13cc48689031662) (w 0x23e435686ab047a 0x13408f888714d6 0x7141728cb9007e 0xca44bd836506be)) (q (w 0xac40c981030752 0x16da01fc0d30196 0x16044bd804d86ba 0x716016806d0326) (w 0x13602684031999 0x2f8c63e842f0755 0x1d5c2cc84f70136 0xe2466687030e7a))) (q (q (w 0x16041d481c5009a 0xb4036803f11ae 0x99c068854f0402 0x307a01fc115057e) (w 0x1b401f8103096a 0x24343898b56807f 0x13619686ad0d66 0x1c62036c35f0569)) (q (w 0xfc0c841c581aa 0xbe4407403f805a 0x7a01fc02d007e 0x9c19481850822) (w 0x16dc4c3894f06ba 0x16041008615101e 0x4441e7848c8323 0x130c31685188223))))) (q (q (q (q (w 0x8260e8885a8407 0xca40c880430059 0x8044a782f3004e 0x46534191994a) (w 0xbcc10081910cee 0xca40c2801e8323 0x64617e81908467 0xbf40c884a30fb1)) (q (w 0xd9c5db41919482 0x1f6217ec10f056b 0x30ba184c4a3094e 0x90c65643118ba6) (w 0xea419981388487 0xd260e0802c8273 0x13f41bc817913a9 0xe26407834886ef))) (q (q (w 0xeee5508c851539 0xefe24183ef0691 0x14a42ce87bd0df9 0x17ec2e385e5197a) (w 0x7040168bb10b6e 0x6fc2ba87d10f96 0x1f341df87db004e 0x32442be8191094e)) (q (w 0x33fa1e1c4a70fa2 0x159c6bb8d9303fa 0x7f62be8615069e 0x129c1e1849b0fad) (w 0x7142288a028787 0x144c2e38b831226 0x1f5c1e183090c82 0x14c43eb83490afa)))) (q (q (q (w 0x7141df87da838b 0xbd41c441c58fae 0x6140878955004e 0x7141e1830906ce) (w 0x6fc06241c5994a 0x16dc01640c58562 0x7142418ca485eb 0x7144f387e4838b)) (q (w 0x2fd417f85790a5a 0xe261e183870322 0xe2431b86390bad 0xbfc6548bf30fea) (w 0xf0c1c3819117ea 0x14b42bc81c50fca 0x2f9c16684228713 0xbfc1c485b5139e))) (q (q (w 0xf0c1c3819117ea 0x15e429681c50fca 0x30341658656859b 0xb2e31b84d308de) (w 0x2522166c2cd0fb5 0x129c1664389830a 0xefe27287f6859b 0xb342988025194d)) (q (w 0x129c0e287e50322 0x716197828a8323 0x29ba166c00d1131 0x10a443887f9065e) (w 0x1d2416e8ad28787 0xf1c1d987330efa 0xece1b4886885bb 0xa21e7c5bb0515)))))) (q (q (q (q (q (w 0x21ba014c5c90416 0x71631587f7038a 0xfc6437832f0fed 0x2282201c91f0d55) (w 0x28c4355440d8f32 0xf0e1e181908837 0xece08181930765 0x27a211c0fb1895)) (q (w 0x171c302866d09d6 0xb2217c6150bf6 0x11de1ae8369093e 0x210a242c17d148d) (w 0x21c424d88a1085e 0x22841a484a30322 0x31b21a4c4a30936 0x316c0e88d1d061e))) (q (q (w 0x82629688590412 0xfdc1c788ef090d 0xf0c3fc84cf030e 0x9c1d4831906a2) (w 0x190408188b5103e 0x1b3c27f850306d2 0x126c450819110e2 0xcbc1e7430f8946)) (q (w 0x3b43be87f919b2 0xc3c4b58d0f01de 0x18ac0c8887112e6 0x15f4179880f005a) (w 0xf0e30a80270946 0x31c0768c990ff1 0x10fc12b85e6879f 0xa542e5882507f2)))) (q (q (q (w 0xf3c16a830f1062 0xda410483c30c1a 0xd24179880f005a 0x207c01386150c82) (w 0x126c450810310e2 0x95e251857d0322 0x942d488071059 0x95c2148aab05e6)) (q (w 0x128c24d88a1004e 0x2b2212bc0271922 0x3244013430f878e 0x213c47482f48693) (w 0x95c3558a6d1076 0xbd60c881030692 0xf0e2db83eb0059 0xf8c555862505ea))) (q (q (w 0x5fc01382570322 0x1daa17ac19104ae 0x344440082290412 0x3b430a858105e6) (w 0xbd4013848307c6 0xae4540844a8413 0xa41a8823908de 0x21645f984490b96)) (q (w 0x126c40d87990a5a 0x95c01381910c2a 0xa62b282090afa 0x320c1e384eb0ad5) (w 0x291c35581e3123e 0x82603d810314da 0xcdc381873d0d49 0x1aac038811b111e))))) (q (q (q (q (w 0x40c64189010f4a 0xa0454442f58752 0x1cbc0f18a8f01f6 0x1244286850f18ea) (w 0x20ec0c982f5081a 0xd7409d8513004e 0xd240c885650052 0x171c32d85db0afa)) (q (w 0xbd612b8b8309d6 0x114104c17f0411 0x196c2ed85c705ea 0xd7412b80270c2a) (w 0xb32022c1910052 0x11404a42cd8022 0xb2014c3490052 0x240464185c709ea))) (q (q (w 0x1162be82570322 0x15f4022835d0785 0x290c53686ab00f6 0x40c12b83490052) (w 0x11dc02240958322 0x153c4828003067a 0x64412b8a430752 0x1b2401483491076)) (q (w 0x47c064833c8007 0x1cac00186ab005e 0x40c12b8a430752 0x21241a4883b0322) (w 0x3012001c0290fda 0x2482022c4ed098a 0x1a42ac87eb008e 0x240c017811f0192)))) (q (q (q (w 0x1d3c01687050abe 0x132c4d483b30eb6 0x1fb422280450006 0x153c08180951076) (w 0xd240148a430752 0x22b2001c2570322 0xfbc227802d038a 0xc3cc8bf30b76)) (q (w 0xd2412b80270322 0xe2b2849b0052 0x1d143fb818914b5 0x11e19384b88053) (w 0x2560018c470321 0x99c0e2c4a31141 0x64408a8003057e 0x35dc4bc82fe84af))) (q (q (w 0x45430a857d1556 0x139400182bf0322 0x11c1c787f70632 0x206c437819306d2) (w 0x45400182bf04ce 0x13940fe40478322 0x36e442089770e8a 0x25fc3858257008e)) (q (w 0xac404a86fd120a 0xafc13388a31036 0x11e0c881150006 0x139403d80291141) (w 0x36e46d3884109b2 0x99c451881b0562 0x64408a8003057e 0xfa2014c047005a)))))))) (q (q (q (q (q (q (w 0x128c45087f701f6 0xafc133802910de 0x2560c881150006 0x31d417f84470f41) (w 0x9cc13b857d1556 0x1ba414b85d514aa 0x185404a84e50316 0xc15f82671036)) (q (w 0xb431a8191022a 0xa62278029008e 0x1c45398a2907a9 0x1c0c359811c808f) (w 0xa624d8028812b 0x98a023c0d3008d 0x25da0f4c0ff03d2 0x31243d541fd9a9e))) (q (q (w 0x99e28288f284af 0x1bc0fe42739142 0x1acc5c6406f81a6 0xd8214bc85d0dee) (w 0x3140f480cb0812 0x1ec2ba8d99037e 0xac40c980470752 0x47c065833c818b)) (q (w 0x7f603d81fc83d3 0x7f413180cb0271 0x4e615880fb02fe 0x1ab409c897f028d) (w 0x51e433802c8273 0x5fc037813914d9 0xb2037c2b101f6 0xd9c4aa413987de)))) (q (q (q (w 0xc433813883fb 0x128c4508029115a 0x6ea09cc49b0322 0x2104220846305f2) (w 0xc489806f1406 0x6444538029115a 0x171c40781391146 0x128c45085b71706)) (q (w 0xc0a3857d0936 0x128c4508029115a 0x47a09cc49b0322 0x57c05e4147867a) (w 0x6f40d387f308d2 0xea436e80811042 0xb940f28ccd1206 0x2061588103120a))) (q (q (w 0x213a05ec1731015 0x16dc01f835d0412 0x4e430a865b0b8e 0xa42be81910852) (w 0x255c4838c46807f 0x230c43e8db9109e 0xc214803f005a 0x64409c81030052)) (q (w 0xac43258080807f 0xc43382728103 0xb409c84830322 0x532016c4a3007e) (w 0xfbc0148db90426 0x31d42e3880f0906 0x1c0c39e848d078e 0xc24f835d199a))))) (q (q (q (q (w 0x17ec3028acd09d6 0x15f40c881390206 0x10ac571403f805a 0x1794291844108c6) (w 0x2ec41cc85eb151e 0x9dc01f82ff0d12 0x1cf424683c718ea 0xd742758ccd0e06)) (q (w 0x171c302849f159a 0x4541f785fb101e 0x120c0148003057e 0x153c01686f10206) (w 0xe2be81910272 0xa63778905060d 0x2822016c2f3004d 0x20aa01fc62b06ce))) (q (q (w 0x27d209cc2f301be 0x34da0a6c2b106d2 0x2da0afc7b5146e 0x1444064833d085a) (w 0x66447b88f90fda 0x313c1d1863b02e2 0xf34275865b107a 0x16ec00188471082)) (q (w 0xb8c11d8140816f 0x2dc1ae837b160e 0x128c312884302be 0x1cec38287230dda) (w 0xf940f7848d0e7e 0x21044a183cd17f2 0x15b4424883d0936 0x211c2c188450a56)))) (q (q (q (w 0x184c40485dd0006 0xd1c01340b789d6 0x57e24188648283 0x9fc62780a31401) (w 0xd2c5588b150b9e 0xb941ae81e30d26 0x40c30982b1199a 0xbbc1dd40a38556)) (q (w 0x1ed40cc80a3004e 0x1cfc382855f0dc2 0x211c1e6880911fe 0x210c42081030006) (w 0x5b421e8bf88147 0x1aec27b8169050a 0xd7448f86ff0eba 0x14ac11d8345073a))) (q (q (w 0x211458a884f03de 0x177405b82ad0d3e 0x123c177856d0b06 0x184c4048849107a) (w 0x211c1e681890206 0x30f401340b78006 0x28c3f68189016e 0xc42383cd1086)) (q (w 0x1a7425188410206 0x18cc36e40a382be 0x57e1778026816f 0x17fc63187c90a8d) (w 0x6460018a9f0b06 0x214424d81c11081 0x1c144e840a38146 0x6ee12b8b12834f)))))) (q (q (q (q (q (w 0x6f60cc82ab149d 0x79603880d30239 0x29e4055805507c1 0x98202ac05b011a) (w 0x3b4013405b895e 0x16a41058bac8157 0x173c62c866e81db 0x84e19e8a728413)) (q (w 0x9a12bc4f31721 0xaec01340e181c2 0x268445d88f884c3 0x18b426189f684c7) (w 0x12f41e9875284e7 0x40c2c584f7030a 0x211c41e84a70f9a 0x28c41d81850006))) (q (q (w 0x13241e88262850b 0xc4238849107a 0x268406980cb04e6 0x98e051883b0652) (w 0x3f41318bd71a01 0x20ec27b8329030a 0xf3449b42638146 0xca40c28003108e)) (q (w 0xab6051883b050a 0x98c15684cd003d 0x20ec0c282850652 0x213c24d88410146) (w 0xa16176802684c7 0xaf20e5c1cb004d 0xb4c01342ad857e 0xaf616b80268577)))) (q (q (q (w 0x9a169c2d5004d 0xd1401342d58672 0x39e073802685af 0x9a16cc2d9004d) (w 0xafc07842db85b6 0x3a6074802681e3 0x9a06dc0db004d 0x39401340df81be)) (q (w 0xb3e167802681cb 0x9a077c0ef004d 0x73c01342eb85d6 0xae615c8026839f) (w 0x9a176c33f004d 0x74401342ef8682 0x7560ea802683a3 0xbfa0ebc1d7004d))) (q (q (w 0xafc0ec42f3857e 0x78615f81e083b3 0x9a17ac355004d 0x2a8c01342ff86a2) (w 0xcfe4e080268673 0x9a1a0ca9d004d 0x2e540134345959e 0xd265998026868f)) (q (w 0x9a189c313004d 0x2d3401343519772 0xd86552802686ab 0x9a1ccc917004d) (w 0x25bc01343b398a2 0xf3e24780268787 0x28aa1e8c883004d 0x319c01343d3857e))))) (q (q (w 0xd4e1a9802687ab 0x9a1f0c7d3004d 0xafc63b43e387c6 0xfbe5aa802687d7) (w 0x9a204cccb004d 0x6840134237846e 0x10ae65a80268343 0x9a217c95b004d)) (q (w 0x342c013443d99ae 0x111e6868026887f 0x31ea224cc19004d 0x1bcc013444b857e) (w 0x30615f80c0889f 0x9a099c2bf0265 0x289401342d185a2 0x8d3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139537711398584407),(1,2040039),(2,1805979735667294212),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,17047003262),(13,1261025489527685125),(15,37781330209931860799356952),(16,9408979023550479835298),(18,139103523110999),(19,1474612),(20,169878908977177),(21,37783433305411991298613273),(22,136901614182452),(23,10330568530181004402708),(27,8449347462419258081413),(31,4686036004053637890080),(32,17047683159),(33,572010483352567861),(34,3579078225696647258134),(35,3726481021159518445573),(36,1261029338288168967),(37,3800484175735437991972),(38,10367633169960086642720),(42,69520577224711166858862737),(45,517282369375194297971451155817807286337568),(48,59848285179029953738506375),(50,239478005721006349672821270983615739864671376789094404),(51,17047216301),(53,32038674262801896899411984),(54,562985691508899862),(55,37782843027617680369983513),(57,262463237744544753136515039236),(58,391848904930566152),(60,140204243116195),(64,8377397775155182643885397751701529),(68,314468810091766570104551317524),(74,1400633229484130312),(75,940906369503238031822543355964),(76,9076870067985173766183),(77,423386198426787893),(79,423386198091046937),(80,4422080338314117699579800034803847),(81,136902151045160),(83,113262516625542),(85,10537312308),(89,7674714813513627435144),(91,14610393331157719957548),(94,2213847995569993334804),(95,6936696433976968110220),(96,619044376919515665840421158965),(97,477901076598062978133166014604),(98,309517050082244044188780142617),(102,12987070831176628543513),(106,227055661408321),(107,1033125766064871882756),(108,9408979025199747293346),(109,84122639949876),(110,15100870696),(111,10000425012),(112,86321931657268),(114,84122639835188),(115,10268876852),(116,86321663090740),(118,1139537714687459534),(119,10000310324),(120,5756068780064155664437),(123,3468379716618840866835),(128,9334921797192333410464),(130,314466089639638481471992438806),(131,1788117074863382532),(132,262470492037476332790977060868),(133,4095636594410358407207),(134,307041169708493860410606764060),(136,188022797295623),(137,14362534021),(140,1261043631469543441),(145,15100739608),(146,423374100778622995),(147,4685909891719199367193),(150,1333122117302255641),(151,621517536988779257672169062540),(153,586852495510501534786091638837),(154,47525620721578902731620965680362438670),(156,1121495824360308883),(158,3210026236889658556445),(159,139102986444973),(160,106115556941876),(162,4685936918815998222361),(163,119996218070688392208891922),(165,619027450555939875047811031189),(166,4685765761686911057940),(167,14362550358),(169,626473528718330826051508478100),(172,127008962699471),(175,136902151184436),(178,10551758312384275628054),(181,8412679160296561352741),(183,1843224),(192,175926222905361),(197,1139548156356477085),(200,76775977087053078440870056),(208,631417429234187241342173872180),(211,238048428597286),(212,21103644591356310488466182758950354988),(213,89618654216292),(214,76775349870719781284741294),(217,89618586804285),(218,139103590449315),(221,572017632325574681),(222,7674768878700193783944),(224,1040471),(226,136903559741526),(227,51177306242105847302383458256748167174),(228,6004316231099598000573751083728900),(229,95119098552372),(231,92919806599220),(232,125905424130100),(234,125905692565556),(235,125905155432500),(236,774711505958502453),(237,463918593730748438),(238,1026915284316102788),(239,46525130010742826557751474642319720452),(240,1026915284114505781),(242,1261037034399776773),(244,983009018435173888415909462037),(249,507587455961990950708201242668),(254,562985691106246678),(255,126455515504777),(257,4612122919274396909628),(258,4612235510912603635741),(259,572017632325673008),(260,9408965512754483560623),(261,125908712800453),(265,983009018435173888415909429253),(275,886461786031288140784654999584),(278,89464348029142593092001817),(281,4612122903328927744024),(283,1112492474402897972),(284,102266259734690),(287,252559717614711136174987067396),(289,3969679664935341329451999059053977205815590958),(290,15385147558008279416877),(291,846789374361613980964590247961),(292,17046904958),(293,105016045478050),(294,436899747228794905),(299,1585320400987480096),(300,130302598029444),(304,12013690932),(305,1135044006570106920),(307,572025877991694361),(308,1148554259388358860),(310,1720444885033271343),(312,631425288912419899384035377314),(313,4612122919274396745760),(314,9408965512751396298927),(316,129757942767783),(318,153933574250504),(321,11806488200064071442464),(322,106115288473652),(324,11806479192864682352657),(325,38387896273750158592942105),(329,53171269930242353736233300007479058438),(331,37780887443026550422970388),(332,1040457422635385037),(333,1148545462288375953),(336,1116998822943662096),(338,6652887871751647589935397692555268),(342,102266595065909),(345,1387141674538803220),(346,292766964483620886),(348,12550823988),(349,846777896962129972),(350,828760198978109492),(356,18135842811238431282331656),(357,626472017524212379006811938981),(358,981900731069595794),(359,103916265185332),(360,76473265985273361249894452),(361,846777896961998900),(362,106115557187636),(363,106115557072948),(364,846774597487591476),(365,846777896022474804),(366,38552297669042826323946995117030670361),(367,124825649627337670324174911),(368,170428463538214),(373,106115288604724),(374,103916399468596),(375,139100906020916),(376,101715093651496),(377,864792844556238901),(378,139100905775156),(382,391848905736077344),(383,851275997957562420),(384,1000352270494106844472881258528),(385,1116994422614433833),(387,170428664791065),(388,16710893592),(389,170428396429350),(390,7895909108658213396501),(391,9408911461309530554439),(392,1148544913673674942),(393,9335043396580154703924),(394,16912449560),(395,1135037413527888044),(398,2150098845719558013830939430526982),(400,62569032400989367489888392),(405,11806208965891655467037),(408,1148557008704118946),(411,19949194611137382822494212),(412,1139511872674177076),(414,1787965337627672585),(415,1139514621251829812),(416,58337681387905269925814324),(418,1022418281489924148),(419,990910128676118580),(420,68916889231285581740482612),(422,140204712845519),(424,6789203555527171481652),(425,139102986281012),(426,77078356160925530475216948),(427,16644841496),(428,139104999710877),(432,9408708773485896532020),(437,9408884439714182652111),(441,1148555360443310255),(443,572024229395660829),(445,1148524020670759074),(448,11806335077677747380245),(449,139105000005852),(450,3468379719917845553172),(452,572010484359241776),(454,114859759342613973703311405),(458,144296838723706290205792430200727596605444),(459,31435023104301719850500104),(460,9187347846801478811700),(463,76472675527315822027751584),(467,80273342496835),(468,67),(469,307041169708493862060008423452),(470,1022576859608056048777880059908),(471,3468267136524231065622),(472,887298196832829572),(473,68010194789996373361197108),(474,950348591616016516),(475,124804368744580),(477,77076142272406909885874321),(478,1603336999258103813),(479,1139532216121606172),(481,1139548159443738676),(482,125358017388676),(487,1121531562716307508),(488,828760199313530932),(489,9335174023513095077941),(490,1121532109518962740),(491,1044962121573064870),(493,572004985794273305),(495,8781695131860396802182),(496,1139536614906896436),(497,16979828788),(498,468430991934038023),(500,3578961113414436593686),(501,887303695867617333),(503,896305396288897076),(504,7896071240446439505981),(507,15053020595190753755202),(509,923326993851793540),(511,3468379737510031597576),(512,932334193106534532),(513,1265559328745046038),(514,4685936918815998222377),(515,986377388634980484),(516,990907379896852532),(517,119860593524899),(518,68917036823248722171969561),(519,77076142272404161106780313),(520,4612122915424361234461),(521,58488567378209363114481932416573603872),(522,130307430326404),(524,484579372508127609298420768501293839138852),(525,1265581320588238870),(526,31133049881308641494245398),(528,1044961022799651021),(529,153935990169608),(531,125357547167876),(532,138555176222816),(533,9408979010356273111092),(535,1112492474402766900),(537,9298194909239468957721),(538,463926290983329833),(540,139103590686889),(541,11363649245956354228265),(542,101166009712692),(543,55617007907890002828402740),(546,436896997912608790),(547,1148554809747775540),(548,139100570230836),(549,9335174033409303707701),(551,869298094122147892),(564,70124671199634808634409012),(565,1801489334743490578),(569,9335160511064878801074),(570,38388006954236044213231703),(578,2398355973651537510408),(586,9408965508355027689662),(592,31435871731111196553953302),(596,126457663250599),(601,20937876489859058136802284616439480328),(603,1585320401457127441),(622,1013431975707672733),(623,1139534415682314385),(627,139101979811997),(643,140203236532443),(659,1148541614803247264),(663,15436906723),(665,19647332181191590783664148),(668,29319661214925547374821384),(669,3468379734760782635015),(670,463898251557543943),(672,1396172512890789910),(677,1139516820946182196),(681,84931097580054907558871062),(683,10330568523584135995417),(685,255044967753962747923567861785),(686,1787965337157812228),(687,3547417),(688,38388006895682650913603616),(692,1612349146651205673),(712,1261061223655587848),(713,140203236565127),(714,14093884496543895789647),(715,32947139744644019507281964),(716,53332488675393),(717,1000352269719158943043914375200),(722,7121271971552091701391),(723,1648386740299874350),(732,1135037413527748780),(737,1648378493358686254),(738,1612345298226176038),(748,309514329740850458243520241686),(750,9408947491206262562978),(751,1139547610493526200),(759,29319661151875152591634440),(773,1062977070777999524),(779,1148544913942167758),(784,314468205850118609733897420808),(791,1711436584052031547),(803,1044961019980849285),(809,9335183031808640229538),(815,12101528030948404568089),(816,56630687711273),(825,140203706269886),(826,4686035996358532907030),(828,1751936540138848260),(829,572025878662660121),(830,14499438108649850052614),(831,292754868647698440),(832,3449113),(833,193520556695584),(834,1823994134176776196),(835,1842008532686258180),(836,95668787273862),(837,1751958533056086060),(838,15385147558008749203476),(839,4685864846377076596744),(840,1769972931565568044),(841,869299194304897169),(842,3449175),(843,3547445),(844,1860056471401144358),(847,3837386685926659637273),(848,3481873),(849,9408839394919600980130),(850,188022797295635),(852,886471457437845056170932953120),(855,2150175607069564678944540112306220),(857,3514649),(858,1585336894333091865),(860,1148557009912447198),(862,3514655),(863,3547423),(865,1008928926910300366),(866,136905774579814),(869,139102986395829),(872,3449129),(873,3481897),(875,3547433),(876,7261414630130764430353781572075586),(877,10330361346456203501573),(878,1783483730447679532),(879,14942340130748496445506),(880,1261061223655587857),(881,1842030525603495980),(884,9408979023552426246306),(892,9335115478367810846884),(893,37782510824074424638218265),(898,3547447),(899,12987079838376621506589),(900,80273342496875),(906,3547457),(907,1720444885033402430),(909,1135012671898640540),(910,1585335794821341216),(911,58488181990141856741339905920954720260),(912,3449161),(913,3481929),(915,126035128804232467466305562),(916,1878068121400131634),(917,14610298737421724516418),(918,3318109),(920,1026900988382969956),(921,864771401797632064),(922,15237582613719651172374),(924,1441221704109391904),(926,3514711),(928,1134987379439861884),(929,1143994578694602878),(931,1121531560098963625),(932,963850593599782998),(934,1035908187637710950),(939,3514721),(940,684627416702812184),(943,3416421),(944,1116978477883990077),(945,3481957),(948,1139531664957227170),(950,3210003713942310035476),(951,3481959),(955,269902968788186869195566759980),(956,3210003713942310068249),(958,1008886589873487968),(961,77078245480472634096861318),(962,1860053722890649650),(963,657604719426961424),(964,572024229395562561),(965,1032518465439133596883513319444),(966,262463238002884740209696759812),(967,139103590645929),(968,69824827408437),(970,29319919505397767626555414),(971,3468379734762661847065),(973,19647332235236435579535368),(975,1108007568553853078),(977,1044941228771451043),(978,423386195876323335),(979,8707908163813708087502),(983,85771571437601),(984,9408708761391134351412),(985,136354073264332),(987,479138343962291101425352928635105040498720),(989,11806208975238779346969),(992,881519697280694527872081698848),(996,1144041864137384101),(999,869298643609600052),(1002,1540401503775940673),(1008,1338760365869130634451910846971913),(1012,138003474841748),(1013,93702598165043754723098630),(1015,4095636594410358423596),(1018,1335320),(1021,139103724937380),(1029,2213847997219260776468),(1030,436896997979660308),(1033,1035951066040311847),(1034,1071984270032773325),(1035,8117414157133615865989),(1038,129757943210147),(1041,1819512527936544812),(1043,30527775260712291088408584),(1044,77078282130749906077515828),(1046,1139547610292125864),(1049,1540287703248216083),(1050,423374102456385561),(1052,4686035992508765798425),(1055,9335043400980147445908),(1061,106113812078644),(1065,139101174472756),(1066,1135006621899997308),(1067,1035951066040688711),(1068,127008962420909),(1069,8560320677882342318244),(1071,121502545141825),(1072,3468379737510031597588),(1073,16912687228),(1075,572025878662783001),(1076,38386973855493774584840214),(1077,129757943029936),(1078,29319919527894322736472084),(1084,96718677692073663508422681),(1090,1117020816129425449),(1092,11806353092076257116189),(1093,139104060145821),(1095,767549120781034768296862334980),(1096,9408848398821059182736),(1097,1603336998251470853),(1099,136349240836228),(1101,631421359682109179315149471888),(1103,38387453479834795660148768),(1108,12987070831177568067609),(1112,115465033918153988346748953),(1120,423386198090915860),(1125,391848905736101913),(1130,13208422760010325221414),(1132,1585320401323032655),(1134,1585388571379499040),(1138,175926223011869),(1139,1540287703248429078),(1140,4686035998007800373273),(1141,76473782579684604398510133),(1142,2892057),(1143,1445703311289425927),(1144,1720444885033271358),(1146,9076870067984973611171),(1147,28412966809682178847457300),(1148,28412966809682178847457288),(1149,436896997308571656),(1150,108313439240333),(1151,1540284404713701401),(1152,589329584920166268652518318088),(1153,3383639),(1154,3383607),(1156,2287634973514098982932),(1157,210015244755041),(1158,3416445),(1159,37782916796576829731733536),(1160,170428664692761),(1161,123160269340877),(1162,1139531664151920802),(1164,136900472733736),(1166,238048629981209),(1167,1860034479557951510),(1169,170430141284405),(1170,140204713017564),(1171,3383679),(1172,4686035995259021279292),(1173,4612122911576070422557),(1174,3579082729298825060374),(1175,101715093749800),(1176,139104798736604),(1177,140204712886460),(1178,31435650392705809076453384),(1180,140204712960220),(1181,274854729019115366590001463342),(1182,1396172513696170031),(1183,38388006895683750760792096),(1184,1724931989905735712),(1185,3800484194429417340950),(1186,10920940888539839766533),(1187,11806488217657465602077),(1189,8412152194057900466201),(1190,19647332235247982129479712),(1191,101709120864280),(1192,115465033918161135642271766),(1193,56630687637529),(1195,1261061224729354262),(1198,9371981886633818791961),(1199,227053312294950),(1200,136905774579798),(1201,140195182403647),(1202,139103590645948),(1203,9298230997419579277477),(1204,262470492037476332793191841836),(1205,103366442524819),(1206,2150158270771006118245676664365097),(1208,63169953166600872457928726),(1210,1540300897656692758),(1213,26296534932603932594405401),(1214,8486204919017993150497),(1215,3416373),(1216,1261055726365909000),(1217,421967749342159459622477478531062644752388),(1218,140204444549304),(1220,1121531562716110900),(1221,3579060196456140087321),(1222,3383655),(1223,1720444883154198590),(1224,1139541563179573456),(1225,140204712927420),(1226,10330415394599735599109),(1227,103366241058963),(1228,9334921797191997825177),(1229,140203236565190),(1231,14020097521897922011165),(1232,232759023736076107084845989908),(1233,1855518784765788192),(1234,4685765761686709780512),(1236,1585320400316006429),(1237,9076816018191838306482),(1239,17047494782),(1240,31435650401713008196976648),(1241,1765480330611507246),(1249,1720444885033271361),(1252,37783433305410893599178784),(1253,169328817643556),(1257,1139514621251829917),(1259,38387896201692564689485856),(1260,2810167),(1262,15089733919008555704326),(1265,2150098845719558013830938960642052),(1266,572025878662758438),(1268,1589806406750928928),(1273,869291495843684413),(1276,130857454665901),(1278,29319919527919614054105113),(1279,11437553330685716373529),(1282,12618969118932505968662),(1285,1540282755445891091),(1286,3468379737511440990233),(1287,1071984268556165296),(1288,15089914069593136472110),(1289,4685909894466367594516),(1290,9298230997419579277484),(1292,10330613552982870114321),(1297,1143993478645817425),(1299,1139538264443338916),(1303,3579060207452397240342),(1304,1860056471401144342),(1308,29319845686869884097691656),(1309,154485544763414),(1313,864776896871931929),(1315,2287567419519688425480),(1318,7121289988698641997972),(1322,1148557009711120574),(1328,1139536614571647133),(1329,99140034721629315506159624),(1330,15200680120022714261529),(1331,1044961022799282309),(1334,1261030437799796758),(1338,10920927384338228887560),(1339,227052506890265),(1343,752170965148639282),(1345,1585320401457348685),(1351,130857454641328),(1352,257506036793998641153001570312),(1353,1337586683192967176),(1354,10920940892388331929625),(1356,1540300898461999129),(1359,136905708314808),(1360,77076142290422957662797969),(1364,140204511649982),(1368,869298643609600157),(1369,14942159953224739758086),(1370,257522661627167870579594543126),(1372,68009198625294443101831325),(1379,139105000005820),(1380,9408911461310067622054),(1382,140204511650014),(1387,1540282755446259737),(1389,66497856797758229383905413),(1392,9408947493955041632418),(1396,9408947485158747242658),(1397,31435023095294520595759112),(1399,1148557009710866622),(1401,1787965337627713540),(1404,1585320401323122720),(1408,4685936888025981329416),(1411,170428463259667),(1412,1148557008100319422),(1413,9408979024651467980990),(1416,13208337187768711561257),(1418,9408947485158948569250),(1420,106115355779234),(1421,1148557009845076156),(1422,1860038328989302806),(1424,1720545490481061935),(1426,140203236565158),(1427,53199119357155448965939336),(1428,1261030437799796743),(1431,14130629332913497522198),(1435,1720444884831576111),(1438,140203236507838),(1442,1139548710005153988),(1443,19647332235236435579551764),(1447,170427591024662),(1455,13208337187768912715823),(1456,1148538315932745878),(1457,1148545463832150192),(1462,120960709066900),(1465,11806488233050628382752),(1467,4686035998005988163613),(1468,108312969494662),(1469,1441220604597854240),(1472,1148557008704356527),(1475,175926222913568),(1479,115465402853036562720612384),(1480,1585320401457242144),(1483,2941239),(1485,1130504673687797908),(1486,122408425186410819356295234),(1487,123314344747337198137344066),(1489,119688342092277903713206338),(1491,1585320401456799761),(1492,1589788262325731336),(1493,14905446628855839596585),(1495,29319919473846178935898120),(1496,1148544911525945506),(1497,257520847020840731086673985561),(1499,2398355985747843219478),(1504,77078356160925530878050466),(1507,66498484090639526938181777),(1509,17114833101),(1510,3800322035702082773000),(1516,8412706204991989383300),(1518,309514329740872988338164072470),(1519,120960977502356),(1520,1044961022799421613),(1525,1540287703718486038),(1526,140204444524728),(1527,140204712624285),(1528,140204712665245),(1531,56826646987983072070380302455355416580),(1533,1139547610292125880),(1535,1148557009912316094),(1536,869299194305118383),(1537,139104060448956),(1539,4612122917624860639254),(1543,169328817643540),(1545,4686035998004109066262),(1547,7563957791726800871560),(1551,10330613566177009647636),(1553,11843381709105365966910),(1556,1035947774888738918),(1557,140202632265903),(1558,1013431976714281105),(1560,1139540462862344349),(1561,139652338819167),(1563,1139548160517439645),(1564,1139548160517480621),(1567,4685909895569302102041),(1568,170428463489049),(1571,170432825565209),(1578,175926223011865),(1586,38387453493361538668937248),(1588,140204712960188),(1594,1148545463832068262),(1598,188022595969049),(1599,124809335308436),(1600,981897982155882520),(1601,1860038328989499417),(1604,193520556818449),(1605,1261055728781828104),(1606,1585320401457225760),(1609,136905708019881),(1610,463924093771915289),(1613,13135149190774271000612),(1615,140204712763580),(1616,16643702808),(1617,136905707946153),(1618,16710811672),(1619,704536),(1621,292756518317850649),(1631,1387164214124421140),(1636,170978420686877),(1638,1396163717401845785),(1641,14905446628856040955950),(1644,9076870068535266394247),(1645,846777897163571353),(1646,66497856775238581576958099),(1647,102266461036706),(1651,1013431975908999325),(1653,20771337592410081520240230993746149422),(1654,2535563670948496279326200072478766),(1658,11363649248705133297709),(1662,9187307307257403064453),(1663,9076843046387410395302),(1665,1116984526607818884),(1666,136349105725449),(1668,140204444156073),(1673,9298280535363259711612),(1675,9408979025201693687970),(1676,1148554259522642124),(1682,126455716831366),(1685,154487222706229),(1700,1139547607807819828),(1711,4685896368825353682976),(1712,8264843959344669401113),(1721,122608030015634),(1723,1139531663682060445),(1725,136349642924065),(1726,10330469431197724491796),(1727,702645111263600673),(1736,124809201172684),(1737,139103456428220),(1738,572010483352510493),(1740,30527332525343723378384916),(1744,1139532215585407016),(1746,139104060186781),(1751,139104865722574),(1753,10331293679543891730452),(1755,11807060257823269552153),(1757,139103053660188),(1758,15101067328),(1761,96725429056282854917668884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733369 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a23bc6cb004d 0x191c0134487922a 0x615f80008917 0x9a247ca4d004d) (w 0x25ac013449f99b6 0x12d63a38026895f 0x9a25ccbe1004d 0x40401344bd9736)) (q (w 0x12fe42d80268203 0x9a267c997004d 0x216401344ff90aa 0xeee1dd80268a23) (w 0x9a165c2cb004d 0x4e4013440d881a 0x4e615f8190804f 0xb1a0c8c10f03f9))) (q (q (w 0x2d1456341b98372 0x164445041fd8b06 0x1c0c359807b0946 0x3ec0f582b105ca) (w 0x21040af8003114a 0x25417242bf85f2 0x22b44f281c4812b 0x2fb454f88af0896)) (q (w 0x80415882bf02d6 0x71600188a503d6 0xac40968a770d99 0x71400188a503d6) (w 0xde40b98908838b 0x4543fb830d01f6 0x219c450417392c2 0xd6425188ad0897)))) (q (q (q (w 0x5ce4b085fd02e6 0x145631e82b90c21 0x146615c82ed05b1 0x1ec2291c61b0f3d) (w 0x14343364529833e 0x250a2a3c61b0c76 0xaf22a8c10f09ee 0xa8459345598c06)) (q (w 0x30a150c22b0f86 0xc9c5db40c38456 0x17cc145422b8562 0x22b2145c369176e) (w 0xefe1948327077e 0xbee15f82fb0fad 0x17922b2c4a31155 0x6a2125ca550496))) (q (q (w 0x63444482830656 0xcae65288aa8353 0x10322b3c2fb1a11 0x159c42084a3038a) (w 0x1f5c45582fb17da 0x22aa2b3c86f029e 0x10320e2c841038a 0x22ac17d8a9f0946)) (q (w 0xefc43742fb838a 0xcd4266868c881b 0x36442d487a68ad7 0x11bc16644e989d2) (w 0x7ec67f42cd88e2 0x11be27b88aa83f7 0x25422bcc4511019 0x15f6493890309ea))))) (q (q (q (q (w 0x1c7a2c0c4e3178d 0xb2c3fd458b8e0e 0x164624d884c8597 0x368209ec3670279) (w 0x184c35c86e90b9a 0x37442182631012 0x5143e6459f909a 0x21040018847094e)) (q (w 0x214442680a31076 0x37442185910b3e 0x37642f89388147 0x3684220844d0bc5) (w 0x28c2c185a9105a 0x16444208025109a 0x28c13189188147 0x97c46a40a3909a))) (q (q (w 0xca402d4263966e 0x104455405b8862 0x16465f588aa8863 0x30a217bc2f70145) (w 0x328a2cfc7b30006 0x346461545b582e6 0x104417837b1796 0x4fc251882f0ed2)) (q (w 0x16de24c856509b2 0x2d1c01c8b4f13c5 0x102406388970a66 0x8c1dc8313099e) (w 0x17dc29b8535036e 0x181c1d48b0705c6 0x200c0c388d30caa 0x1a418e403987c6)))) (q (q (q (w 0x47c3dd8739166e 0x1acc38587ab005e 0xea438189050e0a 0xc4e0c383690206) (w 0xbc0248b210639 0x157c49387bb0e72 0xea43b3875d0e2a 0x40c1b482e7030e)) (q (w 0x23341a986528813 0xc4c20480390ade 0x2314470880306d2 0x40c41788d310f6) (w 0x22ac32a862907c6 0x136460189930b3a 0xe60b784a30b6e 0x34645c087d51199))) (q (q (w 0xc4e48189051796 0xa2c50285030b85 0xc4c47083691462 0x128c417833f04ba) (w 0x24140c381030632 0xbc559877f1206 0x1c2c38788ef0d02 0xc641d4818718aa)) (q (w 0xc4e25188028517 0xbd4189828b0245 0x15942db8dbd0072 0xc644654039894a) (w 0x1f8c02089930247 0xe42b284a3094a 0x159201cc5b71b7a 0x4f2145c039004a)))))) (q (q (q (q (q (w 0xdc4491417782ee 0x3ec1bc89088627 0x1a14180435382fe 0x1a0c3574301932a) (w 0x3fc33c44098826 0x160c37c40ff81ea 0x136441644cf8b52 0xe2281c2010516)) (q (w 0xe628180a30872 0x804025c16b0095 0x228c01c88a11296 0x22940a787d70b06) (w 0xe5453a44398006 0x1b5c0908995072b 0x167429b87670abe 0xc6418d83250cb2))) (q (q (w 0x209c3fb84e50872 0x252c295816b00f6 0x229c2b685831146 0x64c00188a51102) (w 0x1f5c10080391142 0xe540904439829e 0x14dc3b3855f0dae 0x229c03d888b0b3a)) (q (w 0x14ac0a787d71102 0x6fc00188a50ae2 0xc6c19283270fee 0x53c3eb81930632) (w 0xfaa0dfc0391142 0x31a426781fd0f92 0x10343c543958006 0x6fc06989950d5a)))) (q (q (q (w 0xc641ca88a30ae2 0x22840c98003114a 0x80421c87d70072 0x228a0dfc14f070e) (w 0xc3427283d30096 0x53c1008003114a 0x1ec164404b837e 0xe44508193072b)) (q (w 0x12c0df814f0fae 0x16a4305882c8097 0x12c0db816b037f 0x252a025c4390402) (w 0x22840a787d7037e 0x10e402582010072 0x1ec549812c837f 0x139414987f687a7))) (q (q (w 0x1b4c35987111652 0x6dc09683d30daa 0x12c4a5882d037e 0x229444088a70402) (w 0x53c3eb81930006 0xb9a025c0391142 0x1d7c3ab87c10212 0x1c4c27784f9120a)) (q (w 0x251c6af870b0e1a 0x31c06782d30632 0x162a0dfc3690326 0x48408d89a900e2) (w 0x1062149c6b30eae 0x263c2aa830b0b7a 0x1dc411389470e72 0x1c4c38187a90eca))))) (q (q (q (q (w 0xda40c981bf0526 0x19520dfc56f0a56 0x17f41ea822788f6 0x33c084811e8617) (w 0x18c4c789a90d52 0x249c34087570526 0x1c3c3898469131a 0xcfc4a382950e16)) (q (w 0x6fc0f1830b0632 0x1fdc1b4852b0ade 0xf8c30189611146 0x229c016898903a2) (w 0x22840c9881b1102 0xc45285890072 0x53c3eb804b0146 0xd43f44109836e))) (q (q (w 0x24cc3e481e10066 0xc6420689650caa 0x28c2c483870006 0x25320dfc1090096) (w 0x64c49988af06d2 0x53c3eb80391142 0x1d8c64d43d38562 0x15bc3f486f50ca2)) (q (w 0x14ac01980350582 0xc45288a303c2 0x6fc1e9824f0562 0x28c3c781b70212) (w 0xa416340338096 0x6fc01984e5061a 0x1f5c0db81090562 0xa43eb4033829e)))) (q (q (q (w 0xa618682c3029e 0x13940a782b1077e 0xb42ac8988806b 0x28c2c4847b006a) (w 0x1d2201ac0330096 0x337c1e8821b03ea 0x9c23b84870c06 0x162440d802d1312)) (q (w 0x2f6467e89d2804f 0x2694063830d03c6 0x19542d78319029a 0x17f430089611262) (w 0x64c40d862717f6 0x1f5c2c480391142 0xd401382b1029e 0x188c02580a30066))) (q (q (w 0x70c05b87848213 0xe3c4a68af30e16 0x345c45780b7976e 0x9fc2f5835d0882) (w 0xb340fa80a50ba2 0x3042328471076a 0x229c118825d052a 0x14ac297881b1102)) (q (w 0x228c0238003114a 0xcc01382b10b12 0x22840a787d70326 0x42420a85af0072) (w 0xd4328804b0146 0x206c4e98028814b 0xcc01382b1029e 0xd432a804b0146))))))) (q (q (q (q (q (q (w 0x22bc1b480b68053 0x17442f584411a2e 0xab43088465059a 0x97414a80a50012) (w 0x19442d780290462 0x14bc40d8881114e 0x11c00188a50a56 0xac42c481091146)) (q (w 0x28c0198035004e 0x53c3eb81930096 0x11aa014c0391142 0x144938785131e) (w 0x2edc1c780f50e16 0x18a431a88af06d2 0x228c29580470052 0xc452853d1102))) (q (q (w 0x22840a787d70326 0xd401382b10072 0xa602580a30066 0x1a1457980cb1211) (w 0xda412e8cd30dba 0x24cc3fb88af1aee 0xc64193831b064a 0x1e3c4518029008e)) (q (w 0xd401382b10a7a 0x206c44088a70066 0x229401c88a10326 0x1f5c02580a30006) (w 0x328c17d4027829e 0x1f5c15f86550bfa 0xa6013886f029e 0xce051816b0729)))) (q (q (q (w 0xc343fb81890b6a 0xa418c8853069e 0x9c43782bf17f6 0x53c3eb80391142) (w 0x5cc42983988053 0xafc651860308f6 0x9c437814f0fae 0x4e401940358052)) (q (w 0xc64429864f061a 0x9c43782bf0ace 0x1fdc0c480350052 0x53c3eb80391142) (w 0x53c0e287d68067 0xe418582fa8073 0x1f5c013886f0066 0xa42728035029e))) (q (q (w 0xa65978662804f 0x22ba019c9390515 0x12740a740358ace 0x12e11180a28073) (w 0x19ba052c14105b5 0xa9c05140b7897a 0x4260e880a281eb 0x36c09cc2610579)) (q (w 0x536266837681b7 0xb4a0b5cb9705d1 0x9d41ce41738c12 0x15a20dfc37b0472) (w 0x171c46681eb02d6 0x1104231416b8b76 0x5ac33685e91226 0x72c1ae88c50146))))) (q (q (q (q (w 0x6fc1ce81d504a6 0x120c2948b19021e 0xa140b9842f0072 0xabc24781af0342) (w 0x5ae253844f0572 0x620b9c10f0ce9 0xe4247816b0382 0x6860e0803882d7)) (q (w 0x6be315814d1005 0x71601c81c11179 0x14a42e78a8f1135 0x5ac16b87cf06f6) (w 0x4543fa8b19094a 0x22420e8c16b05aa 0x156405b41d59226 0x7542f485b90a7e))) (q (q (w 0x14a42e78c2b1226 0xe424187cf06f6 0x12940b5885305ae 0xb5458c828503a2) (w 0x1efa05bc84b02d6 0x5d63d787f902ea 0x30cc253817311c1 0x212c1a081c506ba)) (q (w 0x218c01c8483050a 0x2dc252816b10a6 0x43c5ee4173833e 0x30cc0d08805099a) (w 0x50418c80390906 0x2dc0e2885310c6 0x504252817302ea 0x28a05bc0e702d6)))) (q (q (q (w 0x1624051407f80fe 0x5ce21a873082d7 0x283a0bac21f0145 0x266c2e386171762) (w 0x181456641a18aee 0x22e20e2c50f06d6 0x43c58e41d18006 0xd8c14386e283ab)) (q (w 0xa0c508838f0726 0x87e1bd83a083c3 0x2292111c5b11871 0x5f43ec42318006) (w 0x35843ec424f830a 0x64c3df42759afe 0x6543ec427f8f5a 0x61c3f14283831e))) (q (q (w 0x128c41741879006 0x128c44b42858762 0xab624d882e854f 0x225a15fc3b10e92) (w 0x1fd41d842d5894e 0xbee0a2874285d3 0xafc00189530e99 0x1e1a186c89705d2)) (q (w 0x18c10e82a900ee 0x162417481b116f2 0xec4417830d0146 0x40c25987408363) (w 0x20dc23c8415124a 0xba415f8731074e 0xec441780030e9a 0x1d545d343418362)))))) (q (q (q (q (q (w 0xfb415487230f0e 0xee41e283cd035a 0x28c2c482e9045e 0x20bc001874d061a) (w 0x13d432d81b10762 0x6b615f82850efa 0xbe439981930681 0x20bc0d688371a12)) (q (w 0x1df41d8830d0146 0x1d320d6c2e9050a 0x6b439880030ade 0xbe43d141ad912e) (w 0x6cc0c9803e8363 0x15cc05181b11022 0x20bc00187f50e9a 0x1df41d8881d0b3a))) (q (q (w 0x15b45138741050a 0xfe1db8b79035a 0x20440d9c1930321 0x15cc05181b11312) (w 0x20bc309849b0e92 0xfc41b81ab0fea 0xedc2b68a270e82 0xa143be83b116f2)) (q (w 0x1df201fc1ad0a62 0x6c440882850366 0xec43fa849b0e92 0x6b42c18a270e82) (w 0x1d220d5c3b716f2 0x6ac05189530936 0xec400187f50e9a 0x6b623e843c8357)))) (q (q (q (w 0xb434f81eb0145 0xf343fa803f035a 0xc3a6849b0e92 0xfe44b81ab0762) (w 0x1d220d5c49b112d 0x6ac01f81b5004a 0x102c1bf8aee835b 0x8bc3098bcb00f2)) (q (w 0xa2c3be4079846a 0x1d3403c8743028a 0xab43a4882f0006 0xfc0da87f51022) (w 0x16240d840798e82 0x1d2203cc079112e 0x139441f41b18356 0x1d0403c81ac8367))) (q (q (w 0x3446cc80a280f3 0x57c17c82af0e62 0x845e0861103fa 0xed401f83b70c26) (w 0x1e431a822306f6 0x1d042db877d0312 0x1d045f88017112e 0x6cc0638352835b)) (q (w 0x6b43a1803f07c6 0x6d63a085b70efa 0x130427a83cd13f9 0xfc24d84810e92) (w 0x167c0d68743076a 0xfec20084070f66 0x6d400b818900f2 0x6b63a085b70efa))))) (q (q (q (q (w 0x1d24012830b0969 0x3c442981fd0936 0x4543d981b5035a 0xfec2038401007e) (w 0x3202078c74100f2 0x101c20080f105aa 0xbea078c07907f6 0x13a20d6c589088e)) (q (w 0x6b4012882d0b06 0x3c439984a30efa 0xf8c2cf82d50eb2 0xfec20084070f66) (w 0x302012c74100f2 0x18d430989330686 0xfa43a180171b76 0x40c251877d028a))) (q (q (w 0xedc3d9859f004a 0x101c20083b5007e 0x1ccc3a0807907f6 0x6c416a875901e2) (w 0x1e664980a2804b 0x9fa02bc057014d 0xfe414c40a78506 0x3c622f81bc8183)) (q (w 0xd520d6c37d1801 0x15d411641b58a96 0x7f62c68596837b 0x24ea111c17d170d) (w 0x16343bb422d8b1e 0x4161b48104845f 0x4ca11ac26504c5 0xa7405141338c1e)))) (q (q (q (w 0x9fe14f80a284c7 0x28a0e5c1cb0145 0x161405142838b0e 0xa662bd80a2850b) (w 0x28a14ec57f0145 0xbac051429f85f2 0xaa615480a2855b 0x28a14ac2950145)) (q (w 0x2140514215842a 0x20e04180a2810b 0x28a03ec07d0145 0x85c05141cf839e) (w 0x7d60fa80a2842f 0x28a0fbc1f70145 0x73405141f983f2 0x74e0e980a2839b))) (q (q (w 0x28a108c2110145 0x86c051402d805a 0x86610c80a28437 0x28a110c2210145) (w 0x80434440a3843a 0x77610081dc843b 0xc120ecc20103b1 0x80404342bf8402)) (q (w 0x80610082f2810f 0x1522174c4c315f1 0x94c0ec42eb8212 0x103a0ecc5450a92) (w 0x9dc10e42f385ee 0x9de14282ea843b 0x1d620ecc58303b1 0x1d341e682d511fe)))))))) (q (q (q (q (q (q (q (w 0x7640b942eb8006 0x1a4c1d18319053e 0x1e1c1ae82ab0332 0x1d3c3d48ba711e2) (w 0x5c17589030e7a 0x9431584f50056 0xb543ac83b7007e 0x6ac3a480030e9a)) (q (w 0x184c64a8078802f 0xc3a680170e86 0xb543ac8733112e 0xa9c3be81ab0e92) (w 0x13242d1890e802f 0x1a141fb882308aa 0x32c29e84450d0e 0x2edc3b68c0701a6))) (q (q (w 0x1c241d382b10206 0xca416a87590326 0x94153877d002e 0x6ac3a480030e9a) (w 0x94c10d4017912e 0x16ec0f185e5142a 0x3d42b784751286 0x1d0c0a284f50e66)) (q (w 0xb413b89850e62 0x19041db803f02d6 0xc3a68017004a 0x254c16a87590206) (w 0xc3a682d50eb2 0x5c251877c802f 0xb1200bc1b1112e 0x76069811d003a)))) (q (q (q (w 0x9646980031191 0x30fa015c2ad0739 0x129c3ee403f89fa 0x9fc02541738006) (w 0x9fc14a82388357 0x22ac1e68ad68363 0x16ac1e0854c83b3 0xa9e1fe80c084a7)) (q (w 0xb1c37b86b31b65 0x31c3f1887b0652 0x3d414285ec858b 0x22ac4a9845d0b56) (w 0x233425287e30932 0x8c15242c78946 0x20cc54a820f03da 0x1ec1e686950da2))) (q (q (w 0xffa011c7210cbe 0x254c3f141ed89d6 0x126445588cd094a 0xb1446f420f8946) (w 0x31fc0db81090ca2 0xa143d3854d0c0a 0x12941fe83f90b56 0x135c1e084991156)) (q (w 0xa9c10782c70946 0x29605580a4841f 0xa6429681d314cd 0x3940e782da8533) (w 0xa960db80a281cb 0xa9e0258d2502e9 0x22e2159c3230565 0x208c17042c5894e))))) (q (q (q (q (w 0x189a143c2871756 0x5ac4c242c782d6 0xdb42df871685ab 0xbae419833c85c3) (w 0xbe62d081c30a6d 0xbee07a82f71331 0x194419f841f0411 0x82631a85af193e)) (q (w 0x14c11c81cb0095 0x13dc0ea430583ea 0xc6018812e83ab 0xd3c6d284e502a5) (w 0x31c068880506b2 0xaec304822682a7 0x89e42982ad05b6 0xc2e14e81f719fd))) (q (q (w 0x340088015002d 0x17a444281b0801b 0x9fc2f640118bc6 0x153200ac2850b5a) (w 0x205213fc2850212 0x27e4138430d8aee 0x2fda138c5c716c6 0x68c1dd4341877a)) (q (w 0xd560ce84dc8347 0x202182c3050435 0x116400640818626 0x3d45b18a8f06c7) (w 0xdb62e38507053a 0xe8c1d08303059d 0x17a421284810a4a 0x2c6426b845d094a)))) (q (q (q (w 0x181c31e800d11ea 0x2cf455483110a12 0xdb430c85c70a0e 0x12c0418016859f) (w 0x10fc28c8295060a 0xbc406d828501c2 0x114c46c40e18212 0x6ae0e581aa86ef)) (q (w 0x1f621bfc50d0019 0x11740064395858a 0x2b34302827106d6 0x321b5c5070a12) (w 0x7162e38547038a 0xd3410485470019 0xaee15c82ba8733 0xa7414a81f70441))) (q (q (w 0xec654781c4874f 0xed607a85c7053a 0xb621dbc5150471 0x26aa074c0e915b6) (w 0x1c7420443bb8572 0x45c36081c8877b 0xdfa07fc94501fe 0x186c584834d0412)) (q (w 0x2c942c9821c822f 0x87605b87da8393 0xcfa1bfc3230c5d 0x186c63483990b9e) (w 0x87610e8872877f 0x171c283830d0019 0xf0603b87e0861b 0x1ba41e8c4d30019)))))) (q (q (q (q (q (w 0xf4e30d8bcb069a 0xf56254805d092d 0xfa608482850145 0xf6424b805d00a2) (w 0x2c007801680a3 0x74c01b400b8026 0x14440fb83b6801f 0x4e0058b250a5a)) (q (w 0xde005829d06d5 0xe6a0e9c20b16d9 0xfda17bc19705ee 0x13bc22a851703c2) (w 0x1c5434b8dc283c3 0x1eac12f81a686d7 0x13e42e08665113e 0xa1446241a786d2))) (q (q (w 0x114c2de8c648737 0x2e3c35443b789f2 0xf663ad87730f56 0x321f5ca3b183d) (w 0x179430285d10842 0x2f2c13443ed8bda 0xfe6005861b0dd2 0xac427784b11069)) (q (w 0xc9409283c087f7 0x10c1a983891362 0x27a21e0c19309fa 0x69c3a5851f1422) (w 0x43426884f908a6 0x9941e041a786d2 0x105c22a81bb0712 0x4ec32083fb034e)))) (q (q (q (w 0x23840c9889511a6 0x12743f184c107f2 0x225446981a68783 0x99613287ee834f) (w 0xe2463283250636 0xff627e836f0086 0x10c3c4862911d5 0x23842b788c50b52)) (q (w 0xfcc22a83fd07f2 0x64c1fc83c111c2 0xf06260849d0fc6 0x23841e083fb034d) (w 0x4ec32084c107f2 0x126c24e87e30326 0x251c1498712834f 0x36544704293831a))) (q (q (w 0x69c260880307f2 0xca400f41a78936 0xf0611988de803f 0xad615880fb0569) (w 0xf041fdc1930652 0x69e0d388df099a 0x2bca0f4c1e9168d 0x1cac0f480f30426)) (q (w 0x1c4c34087570d06 0x64c19488790e1e 0x84e141862683d3 0x1eca0d3c49b034d) (w 0x8ca060c1590182 0xe22119c4cd07f6 0x1344229872d1756 0x9941c443c1821a))))) (q (q (q (q (w 0xdbc1f9845518ca 0x81c0858bb28713 0x9940dd410b86de 0x23142ba810b8216) (w 0x2384021831b064a 0x12b41fc88cd0182 0xc6c1c483c107ea 0x22544698043064a)) (q (w 0x13ac1fc88e10326 0x69c260823311be 0x15d406088c48377 0x237c26086e8840f) (w 0x23340dd861d0466 0x81c08541bb8016 0xe241e083f5095a 0x13f402183250636))) (q (q (w 0x234c11981bb11c2 0x69c4668193112a 0xeac20b89b08217 0x157c18041bb8782) (w 0x3e407982078e2a 0x12c44c780290f56 0xc6c1db81bb0c62 0x1ec0c9804306de)) (q (w 0xfe447080298ae6 0x225446984c109d6 0x42c0d3823311be 0x130430d86e88087) (w 0x6ee005823311be 0x6ec47084fd0051 0x225446981a70086 0x2312014c10b0466)))) (q (q (q (w 0xb2441381b70ff6 0x344193819300f6 0x23841ec81a88087 0x1acc2af83f90e26) (w 0x234c03d85730242 0x10c4668193112a 0x132c262832701a2 0x237c0d384c10052)) (q (w 0x12743f140298466 0x22e2014c49b0052 0xa424d80438932 0xe0c2d483ec8053) (w 0x69e19981b88217 0x28620d4ca6110f5 0x311c07d87030d66 0xd3c1cf81990f86))) (q (q (w 0xd4a0dcc00b0982 0x6e40ddc80301a2 0xa443d88b90606 0x120dcc49b0fc6) (w 0x5b408f846b0076 0x1af425880bb003a 0xebc394897f0d66 0xde429586fd0e06)) (q (w 0x13f40bf8c4701f6 0x22543b4830b119a 0x17f41a784c11b26 0x2c15883590c52) (w 0x130424181a9118a 0x1645c802910f6 0xe0c14286370215 0x76005876901ea))))))) (q (q (q (q (q (q (w 0xebc4bf81430585 0x311c07d83790dfa 0x62427e80d10562 0x6e400288031172) (w 0x2382002c49b0fc6 0x126c260800507f2 0x114c4a08594800b 0x237c43388b88077)) (q (w 0xcec6b981548177 0x240cc88170116 0x1405d400981d6 0x118a05dc49b0fc6) (w 0x96c1298443011a 0x16b40e680150bca 0x5614280f50696 0x2ac411c814b043d))) (q (q (w 0x1e9c2e786690c1a 0x143c2d58a8f03a6 0x1a8c1bd82690a1a 0x2c07a8285002a) (w 0xc8c1ba8968802b 0xfdc4ee880b1212 0x15c5b040eb81f6 0x15434982a10f66)) (q (w 0x1dc682819901e2 0x114c1e5839700c6 0x3ec29e80eb085a 0x234c11d834b0562) (w 0xed446680f5112a 0xccc405405782fe 0x3ec1fb80eb13ba 0x18c0788d0481d7)))) (q (q (q (w 0xf2c22983968217 0xac407d853d01d6 0x9a4085814382fe 0x225446980570d46) (w 0x15bc3f184c30992 0x13344018015118a 0x130445c800511be 0x2ec47083b5119a)) (q (w 0x2c24d802910f6 0xe740e488cc802b 0x225446983030286 0xa8c1a587e300f6) (w 0x231202bc00b0d46 0x234c02b806f80de 0x31c5d740578fc6 0x5fc260807b03a6))) (q (q (w 0x21a037c8d300de 0x3c404780af009e 0x1f0c0cc82ab0012 0x143c037845108ae) (w 0x15c27582690a1a 0xa443d84c30992 0x133440187e3002a 0x1446f80bb11c2)) (q (w 0x1624d84c11172 0x171c0e28bb1151d 0x142b68573119a 0x21ec05d88e1002a) (w 0x126400580290936 0x262418ca6800b 0x36ba002c005022a 0x7414285a910d6))))) (q (q (q (q (w 0xd3458d401581ea 0x6ec470861b0042 0xa5c46f401d8016 0x200c0688189003a) (w 0x763f188b90562 0x2424470835d1615 0xa607d817f06a6 0x4bc1e2808b11f9)) (q (w 0x369400a81b3027e 0xd3c06384e506b2 0x139c014404f89ce 0x1f8c45c801d009e) (w 0x138c26a800c8053 0x3c410b8a8e809f 0x341422b8a3880af 0xccc36e406f8f86))) (q (q (w 0x58c28d40878646 0x5fc68284570152 0x1b94146808b8f86 0x1a843ad86930d16) (w 0x1ac42af835d06ea 0x242418c83230666 0x234c002880b0236 0x23e07d817f070e)) (q (w 0xa3411e80871395 0x1d6c620808b06ea 0x157c4bf89050d42 0x1b8435686ab0d62) (w 0x22e07d88d30f86 0x30ac2e7805704d1 0x3d434983a31562 0x148a02bc00b0332)))) (q (q (q (w 0x16040618269017e 0xdec1a5808d00aa 0x1b9c045819900ae 0x32c29e867d0aba) (w 0x1404780c701a6 0xac407a8387112a 0x23841da88cd02fe 0x22e43f1800b10ce)) (q (w 0x7601488df003a 0xa61a68daf07f1 0x237c28e84eb07a5 0x1ab42af856b0eb6) (w 0x2e7a02ac00b000a 0x15e28e89a906ee 0x1c541b5878d1111 0x3cc34380570eb6))) (q (q (w 0x35f4090803d00e2 0x146ca88e100aa 0xc9c0c9889511a6 0x74401887b01a2) (w 0xfa01ec8b90fc6 0x13941fc4057800a 0x147402d85208117 0x157c48687130eb6)) (q (w 0x7a202dc6ad0d66 0x147438e836709e2 0x64c44a88d3000a 0x1d6a046c08b11be) (w 0x237c194808d123a 0x21ec02b88e10116 0x5840a340579172 0xddc17481e90e56)))))) (q (q (q (q (q (w 0x64c02d851d0e3a 0x7402b803c811b 0x1ad4470401d8fc6 0x4842af80550eb6) (w 0x62400e800500f6 0x200c3f180d11172 0x22c50988e0807b 0x25a40de822e80ab)) (q (w 0x69c15986450e3a 0x25fc48686d30eb6 0x13e435686b10abe 0x1ec436812109de) (w 0xc0c1d240578c56 0x13ac47086a30696 0x21b402b82ab0332 0x15446f817f00de))) (q (q (w 0x1f8c44a88d3000a 0x2c01e801d1172 0x784470405590f6 0x237c290808b08a6) (w 0x157c02d87130eb6 0x1ec43681210d66 0x64c44a88d3000a 0x7445c87e300aa)) (q (w 0xc41e24055807a 0x25946188b6d06b2 0xc627384e5069e 0xef40398375148d) (w 0x2434122875b06fe 0x3ec53686ad0abe 0x1ec06580d30562 0x1401888df02fe)))) (q (q (q (w 0x21ec063889511a6 0x5fc5d486b48063 0xc601888b880af 0x15c3ad80f9040d) (w 0x166a02bc1930d6a 0x3e438a868516f6 0xca40468a6d0eb6 0x238404588df00b6)) (q (w 0x234c002807b00ae 0x32c0188193112a 0x1f8c01e805501a6 0xdea002c01d1172) (w 0x2c11c401d8016 0xf600582fe8063 0x2ac202ac00b0f9d 0x2c19f40578016))) (q (q (w 0x1be0058ae880b7 0x2b82039c00b1541 0x2c58a408b8016 0x23e0058350811b) (w 0x2ec2054c00b06c1 0x2c1f740af8016 0x2fe0058ab88177 0x35da061c00b0661)) (q (w 0x2c06c40f18016 0x86005802081b3 0x62a079c00b0ed1 0x2c24340f98016) (w 0x4fe00585dc825f 0x1ba20a1c00b0d45 0x2c08041478016 0x52e005824a8203))))) (q (q (q (q (w 0x6fa0aac00b0341 0x2c07041618016 0x58e005820881c3 0x6c20b6c00b05e5) (w 0x2c182418b8016 0x69e00582708343 0x68a008c00b0021 0x2c1cc41a38016)) (q (w 0x45e00581168353 0x12005c00b077d 0x1624180390932 0xe605785c70761) (w 0x6c60f382350419 0x6ce001807910e9 0x12a002c49b0009 0x2f20dcc21b03fe))) (q (q (w 0x27744d040bd81a2 0x6ee3d2844507ee 0x25fc48f89f3181d 0x6f608e86ad0d56) (w 0x6fe37088ed174d 0x22ac3f1817f0aad 0xe6c05141c5800a 0xccc4e581b70386)) (q (w 0x32c5f8898311be 0x23840f181ef00c6 0x283447d811b03ca 0x225415887910626) (w 0x1f8c0bf80fd11a6 0x1445583cd09ee 0x714401887b01ea 0x1c142af8697192a)))) (q (q (q (w 0x1f8c46681d90e7e 0x70e00288ab09ee 0x24241c280f7047d 0x3de27b817f01fa) (w 0x146c1e484c901d5 0x1cf43ab88ff18fa 0x19f436387eb0e06 0x2314228804701ee)) (q (w 0x1e94470815516c6 0x234c44a82b110ce 0x13dc3f1817f01fa 0x22ac00088df0a9e) (w 0xa7443d80f5000a 0x241404040478386 0x20635686ab12fe 0x446f804714da))) (q (q (w 0x5fc07e88d30386 0x11e00288ab0fc6 0x298a05ec3350179 0x6f435880c70e46) (w 0xb342288d05023e 0x149c1aa8ce7185a 0xf343c888e109b6 0x3f405e8803033a)) (q (w 0x16dc46f80051156 0x11c45c887b0fc6 0x346408581ec81d7 0xf343c888e101d6) (w 0x22ac07e80bd1006 0x22e42db88df000a 0x3ae3f1887b008e 0x32c17c83131305))))))))) (q (q (q (q (q (q (q (q (w 0x15bc382875f01a6 0x1cdc0f781bd0a56 0x283408588c50e7e 0x13ac68c820f03b2) (w 0xac4469889519ce 0x6741e6879111c2 0x22ac07e80bd1006 0x21ec2db88df000a)) (q (w 0x3ac0bd87c308c2 0x233402388b90fc6 0x4d2075c87b01ea 0x1dec2e1822504de) (w 0x282c33381070d6e 0x1cf43d581e518fa 0x1c0c38286ab0d7a 0xde462383c91906))) (q (q (w 0x18ac07e8791017a 0xdb447080f78a0a 0x1445580eb0a9e 0x22e42db88df0fc6) (w 0x2fa075c87b008e 0x238416780af06fa 0x2f407b88cd1006 0x22ac07e830312a6)) (q (w 0x16dc46f87e3000a 0x3ac43d80471172 0x5a4135809c808f 0x323408684b102ce) (w 0x234c44a8445125a 0x32340dd409d89ee 0x1a6c04e8329180e 0x1dc33e86bf0e9e)))) (q (q (q (w 0x1e9447b873f1206 0x13dc3cb88ff11f6 0x225446683cd01fa 0x64c00288ab11a6) (w 0x2763f180471172 0x40c5ee84c90375 0x9cc45588d3112a 0x1402383290326)) (q (w 0x446f84f70fc6 0x22e400288ab013a 0x141401988e0813b 0x22ac46f809d09b2) (w 0x334c6db4033800a 0x305c342825d1a32 0x1c5426f819b0552 0x341403880cb01e2))) (q (q (w 0x23dc401873f00c6 0x1e5c0ec87a511f2 0x234c44a8d7b01fa 0x27426c87e3008e) (w 0x237c00088cd079a 0x2f601980051156 0x2f403d8d7b07fd 0x446683cd0066)) (q (w 0x1402388ab11be 0x61c3bc40018fc6 0x1f8c00288ab1006 0xce02380010652) (w 0x25fc48188e70585 0x2f608e86ad0d56 0x11c3f18d2b1915 0x22aa05fc0051156))))) (q (q (q (q (w 0xca43f180051072 0x339a000c0470002 0xcc0cd8c171a32 0x1184154800111c2) (w 0x2fc0318d0500f6 0x11ba000c7e3013a 0x48c4994033800a 0x1694058404789ca)) (q (w 0x1f0c2288085033e 0x1304644851f01e6 0x3d439a88690e9e 0xbec401817909ee) (w 0x22ac43d892f06f2 0x1b6204ec0050002 0x1cec3ca876f08aa 0x164422283cd008a))) (q (q (w 0x2334022c8ab112a 0x5e404e88e10186 0xbec27b88c51006 0x22ac43d8001002a) (w 0x7044554015800a 0x7ac250409d800a 0xcc2c840b18562 0x23342a087030e7a)) (q (w 0x5404e88e10186 0xce43d800511be 0x9b421b8a830459 0x1d5c2c8848d12ea) (w 0x1e7448189270afa 0x2254266899f0f26 0x1445588e109ea 0x5544b3804a813b)))) (q (q (q (w 0x2fe07a829d0b8e 0x2cc1d182550039 0x115c3e1819f00e6 0x240c3a7851b08a2) (w 0x3d405f88cd0b22 0xa742e3809680e7 0x164424488cd0be2 0x1d443a7890d1206)) (q (w 0x2143e184570a36 0x13340bc809d00e6 0x13dc07a86410002 0x242a039c0051156) (w 0x225a04bc73d0f52 0x44c02b81f919ba 0x233414e83a70442 0x13dc07a80970b22))) (q (q (w 0x22ac0cb80e30252 0xbdc0a8832080af 0x24a40c1835d0f86 0x15c260804f0ac2) (w 0x5b202bc8ab01ea 0x9b4116409781ea 0x13241e689270afa 0x272422287950e9e)) (q (w 0x115c0c18c890406 0x15a04ec62b09ee 0x238404e87c3010a 0x22540398803012e) (w 0x24bc00080051156 0xce019887b0002 0x12340f1835d061d 0x24144818b1d1246)))))) (q (q (q (q (q (w 0x171c462843b0dde 0xac40ed88cd02aa 0x13dc02080051156 0x10c202bc0051156) (w 0x15cc0584073800a 0x27600288ab079a 0x43c43d80570065 0x52019c0051156)) (q (w 0x5600288ab021e 0x54466810f0139 0x1445588df0186 0x35a00ac07310f6) (w 0x1a9408884891126 0x25fc3af873d197e 0xd7417186fd0e06 0x2bc0aa83a1118a))) (q (q (w 0x13dc087809d119a 0x200c0cb80970562 0x22ac0398015066a 0x21ec0008115000a) (w 0x12da00ac0330632 0x2222019c19513d2 0xbf202bc4f51846 0x22ac27289330632)) (q (w 0x5dc0c8880311be 0xac400288ab00e6 0x5600a8185002a 0x1ce28081310e4d) (w 0x5445c84a50001 0x237c2db887a8003 0x25e0818172802b 0x2762ab81030aa5)))) (q (q (q (w 0x27443089631211 0x1f9a04ec0d10206 0x9c45640af894e 0x132422a8934804f) (w 0x2ce15886608163 0x112a011c0230e1d 0x9c2b388af0946 0xea05fc001000a)) (q (w 0x64c15a403b89f2 0x2fc19484a31142 0x2fe0008005004e 0x1ff2061c2290371) (w 0x17f44c580d786b2 0x6cc45988cf10ea 0x38e05f80010006 0x1e4205ec1030179))) (q (q (w 0x2fc07180eb879a 0x3c607580be81c7 0x2fc07ec1031211 0x35c467410786ba) (w 0x5c408380d101e2 0x1e41d2839d0bfa 0xc6400180f5053e 0x21d206bc00101c6)) (q (w 0x400180d701e2 0x18c0f1809481af 0x12c10d82b10206 0xb54471801902a6) (w 0x2fc0b580f5053e 0x262c3f840958002 0x3e42bc829a81c7 0x2f403b87b901c6))))) (q (q (q (q (w 0x40018875017e 0x15bc04e40bd8c6a 0x139443987f11486 0x2761e6893318d2) (w 0x17ac30884410599 0x173c14a81330a5e 0xd0c49c8147124a 0x3443f884e501f2)) (q (w 0x261404e8319017a 0x21fc5e586130c6a 0x254438887d10ea 0x35c00180bf02d6) (w 0x91c58e40958002 0x27627a89030afa 0x25600084a30129 0x2f604a8267017d))) (q (q (w 0xf34025806311f5 0xb5436288bd0032 0x5ac07a829f00f2 0x2182068c0bf0002) (w 0xa9206bc4f702fe 0x1ee404389cb0552 0xcf40f181ef0d2e 0x283439f806300ee)) (q (w 0x32c27b88ff11f6 0x21d443b83cd01ae 0xc1d480d110e2 0x254000816b017e) (w 0x128c0004087817a 0x42518086812b 0xc54c88b2810f 0x1cf438287ab1162)))) (q (q (q (w 0x21c05f89ff0e06 0xc645f740bd8002 0xd9c115897b0ffa 0x22cc46788d10326) (w 0x2fc08180010006 0x64c61988f681a3 0x3441e68005117a 0x35e04380bf0206)) (q (w 0x235c31d81f30019 0x2ffc33885cd0476 0x13b4279867300de 0xd741af836509d6) (w 0xea40c980fd11ee 0x1be05f81030002 0x1bc21480470ff1 0x34420e83cd01ae))) (q (q (w 0x404380bf0206 0xe0c3028a26808f 0x33d416f86ee80df 0x208c03788c70ade) (w 0x1e0466985a712f6 0x14f422289dd0d0a 0x20140c984e50ab6 0x238c46d8019117a)) (q (w 0xf34158800102d6 0x21c05f8103083a 0x232a071c0cb01a6 0x3c605f87ff19a6) (w 0xa5427589710bd5 0x139407c81470b9e 0x156c29e868501e2 0xf34158816b0326))))))) (q (q (q (q (q (q (w 0x21c05f8103083a 0x26a078c6350002 0x13940a380f989d6 0x10741e680f10ff2) (w 0x3c604380bf0206 0x3c421484f70135 0x11c06980cb01c6 0x2f406883cd0752)) (q (w 0x11e04380bf0002 0x11c30980e301ad 0x405e80d10752 0x93c3b64047810e) (w 0x21a04dc329022a 0x7bc14740bd87f6 0xe2c08c81c70b8a 0x1c2c35586ef0ede))) (q (q (w 0x208c666891f0e02 0xac429e83cd0206 0xb0411e838a81af 0x1bf4482897f0e16) (w 0x1b9c06b830706ce 0xac429e867d0d0a 0x93c45a80cb01a6 0x45404d80bd1166)) (q (w 0x400180bf0752 0x11e02380870652 0x1ae40a385cd07a1 0x11a043cbcb0c26) (w 0xeb43554047812a 0x25c0448a6d01a6 0x11c00080031192 0x325405f84f50752)))) (q (q (q (w 0x2260bf80bf008e 0xc45985b710e9 0x11c05f89530002 0x25407b8432812b) (w 0x400180bf0112 0x2fc0238953008e 0x25625188b28113 0xc05f8089024e)) (q (w 0xf34347409b8002 0x22405f807b0136 0x1b0c4994089808e 0x364043802115de) (w 0x232404080468043 0x255c0008003017e 0x1b1404b80210866 0xc002887511a2))) (q (q (w 0x2fc04480470002 0x11c05f8c950a26 0x254c0008003012a 0x22fa010c047017e) (w 0x23440688bed018a 0x22400080031192 0x11c01083870402 0x2fc64a8513022a)) (q (w 0xc04a4021808e 0x2fc01089530002 0x117c0064021808e 0x5cc07580ae808f) (w 0x400280210656 0x405981728103 0x22600280210656 0x21a04bc94f05a9))))) (q (q (q (q (w 0x14010832b01f2 0x4f400f409b8002 0xf3404d87e5030a 0x25c002832b02e6) (w 0x404084a70042 0x401083090112 0x1f14154821a8003 0x11741b1400583c6)) (q (w 0x2e745c886de803f 0x3b2010c9a90e0e 0x13841e8408182b2 0x185c0e483108113) (w 0x142c0d38acc812f 0x30da04dc30d08b2 0x2382057c00105ea 0x53c0e084a701ba))) (q (q (w 0x2cc25282c48167 0x2cc6a4887a8167 0x405b8863093a 0x2f600083ba8167) (w 0xc2c13b820b0062 0x1874296851102b2 0x11c416e40bf8002 0x186414282990026)) (q (w 0x4e00085931336 0x14c27f8139002d 0x3d4245821b0096 0x41568109050a) (w 0x11fc16c40c590fa 0xfa2065c0010cae 0x414a81f500fa 0x1874165808081a3)))) (q (q (q (w 0x89a040c0010b52 0x34e00081090002 0x77a06bc49b11bd 0x1a043ab898f1352) (w 0x1c4c06480cf124e 0x2224149870b0e1e 0x2bc06588030632 0x2334302860d076e)) (q (w 0xa1405f827f144e 0x21ec0c983690b52 0x41d4810911a6 0x424d800b11c2) (w 0x35c06980d70012 0x2c02057c49b0086 0x2443d819300f6 0x204466800b11c2))) (q (q (w 0x10c00080af01ae 0x62458040098936 0x23841f188cd1006 0x22e403d800b0102) (w 0x2cc3f180010b6e 0x126c00480af01ae 0x5143fd88cc8013 0x1ba005c0010212)) (q (w 0x13640008109050a 0x2cc3f1800b1172 0x2e46f80091156 0x2cc037c5130955) (w 0x136449c40818012 0x2c47080811172 0xe4a005c87b11be 0x15dc14088cd0046)))))) (q (q (q (q (q (w 0x17444c885e90ada 0x18dc168820b08b2 0x4bc0c383190c0e 0x16a41f089650706) (w 0x2cc3f188950a62 0x2c43d80091156 0x237c04088b909b2 0x16dc255400b8002)) (q (w 0x2405988df0016 0x233c0a28d128017 0x401684290006 0x1f940048027018a) (w 0x9c64a800b0166 0x10a400188cf0012 0x8e00580b30fca 0x4141802d0bbd))) (q (q (w 0x57c20287d08103 0x160c25185df072a 0x404080030fba 0x8c00580b3004e) (w 0x113404440af8012 0x31a449c80870296 0x21e30985a90b06 0x2c05980af0fce)) (q (w 0x20400540af8046 0x106c53640c58046 0x22ca065c4f50206 0x352413a80cb12a6) (w 0x160c2ef83e302be 0x31400084a30006 0x2401380af0166 0x2572059c0230016)))) (q (q (q (w 0x2060018081010e 0x21e000802d0425 0x8c05780b30101 0x26004800b004e) (w 0xa1407084b906b5 0xb6c15e82b90002 0x190407382f1068a 0xb62005c1090012)) (q (w 0x2a011c2af036e 0xb9a005c001016e 0xe42040c91f0132 0x32345bd825712da) (w 0x614603870b0e9e 0xea416280d509ee 0x129404cc367021e 0x2446980b710f6))) (q (q (w 0x75c53340af8002 0x2bc65340b38002 0x131c039400b8016 0x2c3f1407388ce) (w 0x98406f82bc8017 0x415680a4815f 0x31607d800a814b 0xcdc1f482b714fd)) (q (w 0x46c00d806300d2 0xea400480c5023e 0x14640c5800b0326 0x408488030156) (w 0x2dcc1c687b68197 0x1c4c3ad82e1131e 0x1acc2af890d124e 0xea406586ad0d56))))) (q (q (q (q (w 0x64c01d836911a6 0x2405f88cd0c56 0x1c7467640cb8016 0x1d6c170898f071e) (w 0x1acc2af89270e26 0xee315803b0d56 0x18ac1b482050195 0x6ba065c8b90012)) (q (w 0x24065887b014a 0x32e00081091172 0x2d444b805107a9 0x341419b800f07d2) (w 0x46c00d806300d2 0x11b400583a9023e 0x2ac28c818b017e 0x3e00081091006))) (q (q (w 0xba434181ef19d5 0x1c741d4891118aa 0x2414389875b0326 0x3c35586b30abe) (w 0x233446980c500da 0x94c134861b017e 0x64c0048109050a 0x2442007c0010016)) (q (w 0xcbc00581e31992 0xaa41f440518012 0x33e00080631a0a 0x33c0c980c5023d) (w 0x146005800f00a2 0x1c741af836503f9 0x1c4c3ad864d1112 0x1acc2af804d121a)))) (q (q (q (w 0x133419780510d5a 0x242988193001e 0x30c046400f8016 0x3c43d82ad01ea) (w 0x32c470861b04d2 0x4241428253017e 0x22ac24c80011172 0x1e940388336801f)) (q (w 0x13dc47d88c1024a 0x22e400081930752 0x2c4026896880a3 0x78c0f780cf023e) (w 0x1b446983a90d3e 0x40c0c98445180e 0x904326408d879a 0x1d4438a890d00ca))) (q (q (w 0x324066892b0eb6 0x47c00d8c1f07ce 0x40c0c9806d0752 0x8ba032c32f099a) (w 0x24343ad864d0e3a 0x194356855f009a 0x144266832f011a 0x14c400988cd079a)) (q (w 0xe1c24188d30752 0x111460388e911c2 0x3c08181930012 0x2ba009c8b90016) (w 0x340c10d404d8002 0xa1407a848b0096 0x408482ad009a 0x4e009805190f6)))))))) (q (q (q (q (q (w 0x1f0c1b384030231 0x7044708d19185a 0x268a032c10309b6 0x1943b0808d923e) (w 0xf3408a8d7b0206 0xd9c005800f0012 0x4c142810904a6 0x26c02040658002)) (q (w 0x3c1428065119a 0x2764175400f8026 0x6c08d86dd111e 0x234355832d023e) (w 0x40c03683a9123e 0x3c0284013879a 0xc40fd8016801f 0x74c0ab80bd026e))) (q (q (w 0x14440558141009e 0x56429685770166 0x2e72020c0010c3a 0x1a643ab82870e3a) (w 0x3fc36686d5120a 0x188401d8a470242 0x1ec1d481eb0ae6 0xee00083690326)) (q (w 0x9e444b85430099 0xc42e58cff19b2 0x13c24580bd17be 0x187428885770182) (w 0xec466852d02b2 0x2ac46980090a62 0xe1c15f84991172 0x40058115001e)))) (q (q (q (w 0x14603d8bcc8077 0x126445c8193001e 0x18ec24a40658016 0x3044cd85c70392) (w 0x238403288cd0137 0x4b201dc00f0076 0x241436982e50046 0x40f586ab0d62)) (q (w 0x1ec07d817f023e 0x50424c88b90156 0x6fa011c0011006 0x1f0c47080fb09fa) (w 0x1042bb81990072 0xec43d8023119a 0x200c24c88b9001e 0x23741a340238016))) (q (q (w 0x2bac2af83b90eb6 0x407d817f023e 0x7ac0c48caa8073 0x1c745d188a88077) (w 0x3fc57986d50eae 0x1ec1d481210db6 0x42b981eb0312 0x115c37582908083)) (q (w 0x8342908021047a 0x1b4c3ad81b1025a 0x1ac42af898d124e 0x62403d83a90d56) (w 0x47a010c57303d6 0x62403d80210082 0xf2c4d94021899a 0x8f458885550d22))))) (q (q (q (q (w 0x1b4c172812d0bee 0xdd41b88905131a 0x291c54886ab0d62 0xec01080fb04fa) (w 0x1ec46980090a62 0x7ac00580230312 0x6ba010c00f0ae6 0x22ac01180090276)) (q (w 0x8c04d88e08047 0x22ac0078021119a 0x1ba010c8ab0086 0x2c08a80210906) (w 0x25c1ed88e08047 0x233401188b90906 0x3c005802112a6 0x12ec2e4800c8077))) (q (q (w 0xaac2308c2d0bd6 0x6741d9815d0126 0x2cc01d887b0282 0x233429685110aee) (w 0x3c005802112a6 0x8c45c820f09b6 0x82011c0010156 0x20a43c1403b8382)) (q (w 0x266c0e482bf0176 0x23840aa86190b26 0x233424181150076 0x3c005802112a6) (w 0x68a005c0010046 0x14c00b400f8002 0x3d4025821b0916 0x4084804d050a)))) (q (q (q (w 0x8e652800a8043 0x21a01dc49b0015 0xcf43cd80c70ab2 0x1d5c583871d1746) (w 0xe3c3858713120a 0x22bc315836913ae 0x64c00488a705aa 0x4084800b005a)) (q (w 0xb414184bf0632 0x128c45083a90212 0x4011803b0016 0x128c450819300a2) (w 0x2c001803b114a 0x8443740418046 0x4005849b005a 0x128c33d88a080a3))) (w 0xec452803503d6 0x2c001800900a2 0x11c0410046 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,2040039),(2,628943664443651306876809043984),(4,1876092),(5,2031845),(6,14631420108),(7,1148541612991119505),(8,74962182529262065777508538),(9,170158797820716992257293161179873148084230),(10,136354542354496),(11,9798992004),(12,17047003262),(13,1261025489527685125),(14,140200686117036),(15,15101280465),(16,125907034898472),(17,1876054),(18,876646),(19,136903559970902),(20,140204713115863),(21,7121298999746991915048),(22,136901613223976),(23,10330568530181004402708),(24,12483674284),(25,3579091724402914983953),(26,117656200593472),(27,1148544913673740328),(28,64985555550353155869057032),(30,103915527053364),(31,572010485164548121),(33,16644759648),(34,41210408616979596983938853288672469014),(35,119860794867857),(36,1261029338288168967),(37,8560118009300698333224),(38,12349374611),(39,14832746653),(42,106115557081140),(43,314467903397401865731149627421),(45,139100905914420),(48,59848285179029953738506375),(51,17047216301),(53,32038674262801896899411984),(54,562985691508899862),(57,1878069770197852189),(58,391848904930566152),(60,136905708019752),(62,79723788034088),(63,84121834545192),(64,8377402763490216417795196804644886),(65,84121834528808),(66,84122371432488),(68,16980353230),(69,1148553160883183793),(70,26296719413556568553422870),(71,828760199649271860),(74,136904633532512),(76,67705491165114022282928169),(78,124826276812129278286307350),(79,423386198091046937),(80,4422080338314117699579800034803847),(81,8560081975006121230376),(82,106113879220264),(83,1008889889078911009),(84,1148524020200898612),(85,10537312308),(91,12953264180),(104,1031420531667165224),(106,227055661408321),(109,828752501658509364),(111,10000425012),(114,6936804518167793008680),(116,66497856856305024539598900),(119,10000310324),(121,139102986444974),(122,12953460776),(128,1139516820946157620),(130,38386973832963681685807126),(132,125905154768936),(139,1148557007630352436),(140,1261043631469543441),(146,423374100778622995),(159,1148553160547639473),(160,106115556941876),(161,1148539965200146604),(166,572025880340865053),(167,14362550358),(175,136902151184436),(176,631424986975937236881731158188),(177,1148557009710850100),(178,10551758312384275628054),(181,16712015912),(183,1843224),(185,16710942744),(186,8560118003803140194344),(192,175926222905361),(208,574460400068223070638363279400),(212,9408979023553499947060),(213,8560118007649551155240),(214,1148524020469530799),(215,1116978478018699361),(218,9408979023550479794228),(220,70126183868681498664402984),(223,436900842579345425),(224,1040471),(229,95118829191208),(231,90718635196456),(232,15503982688),(234,227055661408294),(237,463918593730748438),(238,1026915284114505769),(250,96218475716648),(251,127005338427432),(258,4612235510912603635741),(264,91820295004200),(266,97317853143080),(268,6789194543930004275240),(269,8560118009300832780328),(270,1026875694917255192),(273,175926222913561),(280,136903559790678),(283,1112492474402897972),(289,3969679664935341329451999059053977205815590958),(292,17046904958),(294,436899747228794905),(295,123155503390753),(300,130302598029444),(305,106114751766568),(308,1148554259388358860),(314,1008892088639037473),(318,153933574250504),(321,136904835899432),(324,11806479192864682352657),(325,139103523578070),(330,11879702568),(334,15638257704),(339,70126183868674899044253736),(340,11879456808),(342,106115287646248),(348,12550823988),(349,846779546632224820),(350,828760198978109492),(355,136905707946024),(359,9408956497308153290942),(361,846777896961998900),(362,140204444155944),(363,106115557072948),(364,846774597487591476),(365,846777896022474804),(374,103916399468596),(375,139100906020916),(376,101715093651496),(388,16710893592),(394,16912449560),(395,1135037413527888044),(398,2150098845719558013830939430526982),(405,14362001432),(411,19949194611137382822494212),(412,1139511872674177076),(416,32522225002338045732422784296418543331418143268889),(419,990910128676118580),(420,68916889231285581740482612),(422,140204712845519),(427,16644841496),(438,1148544913673560104),(441,1148555360443310255),(448,11806335077677747380245),(458,15033171992),(467,1040432680737505320),(468,67),(474,1148544913002471464),(481,1139548159443738676),(487,1121531562716307508),(491,1044962121573064870),(495,8781695131860396802182),(497,16979828788),(498,468430991934038023),(501,29318849481628409024135188),(504,7896071240446439505981),(520,4612122915424361234461),(521,58488567378209363114481932416573603872),(522,130307430326404),(529,153935990169608),(531,125357547167876),(533,9408979010356273111092),(537,9298194909239468957721),(546,436896997912608790),(548,139100570230836),(569,9335160511064878801074),(578,2398355973651537510408),(581,1044961019980455988),(591,846777896962039860),(599,103366442246196),(601,20937876489859058136802284616439480328),(607,8560320677882342178868),(643,140203236532443),(650,9408947487359112798260),(657,1148539965200187542),(663,15436906723),(668,29319661214925547374821384),(669,3468379734760782635015),(680,463926293466636326),(684,1112490274037334068),(687,3547417),(690,15101247574),(716,53332488675393),(748,309514329740850458243520241686),(759,29319661151875152591634440),(825,140203706269886),(831,292754868647698440),(832,3449113),(847,3837386685926659637273),(857,3514649),(862,3514655),(866,136905774579814),(893,37782510824074424638218265),(898,3547447),(909,1135012671898640540),(939,3514721),(943,3416421),(987,479138343962291101425352928635105040498720),(1033,1035951066040311847),(1065,139101174472756),(1067,1035951066040688711),(1120,423386198090915860),(1138,175926223011869),(1149,436896997308571656),(1152,589329584920166268652518318088),(1153,3383639),(1154,3383607),(1160,170428664692761),(1167,1860034479557951510),(1173,4612122911576070422557),(1177,140204712886460),(1182,1396172513696170031),(1183,38388006895683750760792096),(1189,8412152194057900466201),(1193,56630687637529),(1198,9371981886633818791961),(1199,227053312294950),(1214,8486204919017993150497),(1216,1261055726365909000),(1239,17047494782),(1249,1720444885033271361),(1259,38387896201692564689485856),(1297,1143993478645817425),(1303,3579060207452397240342),(1304,1860056471401144342),(1330,15200680120022714261529),(1370,257522661627167870579594543126),(1380,9408911461310067622054),(1382,140204511650014),(1411,170428463259667),(1447,170427591024662),(1455,13208337187768912715823),(1456,1148538315932745878),(1462,120960709066900),(1467,4686035998005988163613),(1468,108312969494662),(1469,1441220604597854240),(1483,2941239),(1539,4612122917624860639254),(1545,4686035998004109066262),(1551,10330613566177009647636),(1578,175926223011865),(1594,1148545463832068262),(1599,124809335308436),(1601,1860038328989499417),(1616,16643702808),(1618,16710811672),(1619,704536),(1666,136349105725449),(1676,1148554259522642124),(1700,1139547607807819828),(1725,136349642924065),(1727,702645111263600673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733369 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1eb401dc0d10079 0x13d402b80330f8e 0x122c026801706d2 0xa0c08484bf0632) (w 0x129c00187dd005a 0x400584a3072a 0xcc16a87e68067 0x2c01684a70046)) (q (w 0xec05340338002 0x13400b84a704ea 0xb4141848b0212 0x23201dc0010016) (w 0x40c1b4810510ae 0xbb414a81a08083 0x24aa01ec001007a 0x6e414082a91446))) (q (q (w 0x22f401e88050e36 0xc004864105aa 0x5c1c384a3097e 0xa0c2458109009a) (w 0x104000800b005a 0xcc18c80230006 0x42425f84a30076 0x4005802d0506)) (q (w 0x17dc2fc8ab48067 0x43c1e681eb03b6 0xcc3ee803b8ae6 0x8c00584a70006) (w 0x8c01989530083 0x1ec0c985ee80a3 0xc25180511166 0x10408180330016)))) (q (q (q (w 0x843e840338046 0x400584a7005a 0xcc0b980230076 0x29943f8403b8016) (w 0x12fc27a803d013a 0x122c43a887f002e 0xb401082d5009a 0xcc00180090212)) (q (w 0x160c011803b0206 0x1b12004c0010016 0x254c43a83cf0382 0x2c00185830012) (w 0x4011803b0066 0x8425188708013 0x86000800b005a 0x25201dc3090015))) (q (q (w 0xc010803b12a6 0xcc01180090016 0x5c04182a68013 0x16c15d80308017) (w 0x12c0ba833903ea 0x16a010c00100fe 0x20c072817503ee 0x36c01080170016)) (q (w 0x17cc4af400b8002 0xcbc102838f0e16 0x1b141e74021831a 0x8e000800310ea) (w 0xb4a019c0010579 0x40af403b8002 0x10600082d6807b 0xb6a025c00105b1))))) (q (q (q (q (w 0x405540518002 0x15e00080de80a7 0xae2032c00101dd 0x4177406f8002) (w 0x24e0008852810f 0x16a02ac00100a9 0x41a3405b8002 0x25e0008348812b)) (q (w 0x252a04dc001066d 0x4047409d8002 0x29e00081b4811f 0xf0a054c0010151) (w 0x41f140ab8002 0x2c60008d48815f 0x10aa059c001046d 0x424f40bb8002))) (q (q (w 0x2fe00084ae817b 0x1122060c0010201 0x40a040c38002 0x31e0008514818b) (w 0xb2064c0010ab1 0x405b402d8002 0x32e00082f0816f 0x73a066c0010559)) (q (w 0x40e540cf8002 0x34e000816281a3 0x6aa015c0010055 0x40d040d78002) (w 0x36e000811681b3 0x6a206ec0010439 0x407440df8002 0x454127867e8003)))) (q (q (q (w 0x4546bd867e81c3 0xd9c07d848481c7 0x22aa072c07b03d6 0x31401d40e792a6) (w 0x3ae037803081d3 0x11a076c2311155 0x26a023c0ad08b6 0x46c0a4812500d2)) (q (w 0x315401f84230036 0x13f4518870b0d56 0x21ec1d4819301f6 0x5a01fc8b91942) (w 0xca02bc05700ca 0x862019c065019e 0x2b6066826301a2 0xae04980f50055))) (q (q (w 0x5c03280cf00a1 0x19602980e880a3 0x109a028c0bf00a1 0x29404a815b019e) (w 0x24fc09584c100a6 0x13f407d83791826 0x31405b87e302fe 0x6bc46f88b90012)) (q (w 0x22e404e88b911be 0xfc05b87e31156 0x2fe05780958012 0x1384269845b0141) (w 0x96402340898112 0x2ac32c827b0c6e 0x1c03e808901e6 0x334049805100ce)))))) (q (q (q (q (q (w 0x3040d2802b01ea 0x25406680b70cb6 0x1f8c04e80bf007e 0x2401f80b71172) (w 0x104a015c49b000f 0x1d5c01d82af127a 0xc6418f832d0e0a 0x270c4eb87ab0f52)) (q (w 0x64c4538881005a 0xda407680270c56 0x14c27e814f0fae 0xee015886f000e) (w 0x1fdc6bf83f116ed 0xac4378027029e 0x228201dc0070076 0xee01d80070936))) (q (q (w 0x180c032814d0fed 0x18ac01d802d00f2 0xac00380271142 0x53c04e87d6800f) (w 0x2401588a1000e 0xc403780bc800f 0xa741d380d700b6 0x35c075808e804f)) (q (w 0x1a015c29d074e 0xd7464140078382 0x7bc18e802e8077 0x1a7c04683e50d56) (w 0x40c1e6856f123e 0x159424c8006805f 0x772003c1c1000e 0x574000804b04a2)))) (q (q (q (w 0x25c307800900a6 0x240ce80c509b6 0x21ec05b87e28003 0xb406587e2807f) (w 0x19e00488c48097 0x1c195802911c1 0x200c27b804480df 0x43c06188b9030a)) (q (w 0x120c3f180cb094a 0x1c18a806700de 0x3405d8472808b 0x36c1a680d30cd6) (w 0xe1c006c61b01be 0x237c470854f0a5e 0x1be00480071156 0x354460870b0701))) (q (q (w 0x2261b384f7049a 0x1aac092801b0135 0x13dc04480d51182 0x22e4044c1930206) (w 0x120c145856f07ca 0xea402288df00de 0xe2022c00900ce 0x2d3a01cc07708ae)) (q (w 0xe40358b5f172e 0x3ec62a8223065a 0x1140c98b7b0ade 0x328403388ab11a6) (w 0x2c1c0f8809a8073 0xd9c488811b0036 0x1c3c482868101f6 0x64c1d480390e16))))) (q (q (q (q (w 0x1bea01cc13b1942 0x1be401832f0326 0x10c65080450072 0x7bc12140399156) (w 0x234222875d0c86 0x16642a88c0700da 0x43c1b3818501aa 0x10e1e6856f0a56)) (q (w 0x234c02280670752 0x129445c406d8072 0x4a036c7e300da 0x1a7c0f783e5005e) (w 0xd9c0be856f079a 0x1b446980450752 0x12ca009c0670072 0xbe003818f00ee))) (q (q (w 0x6045bd82890f6d 0x1acc2af87130eb6 0x6fc08c84f109f6 0x26a01cc0fb0326) (w 0x1c403481650172 0x1c0c07183eb0d7a 0xcb40358b4f04be 0x64c1c78b7b0446)) (q (w 0x234c01c836701f6 0x2d45bc40458752 0x26c0278c7f07ba 0xf5c2b18c750146) (w 0x6c0f1804900c6 0x1a041738c1f0846 0x114385870f120a 0xd9c01c87c30552)))) (q (q (q (w 0xa7446983a901f6 0x171c06f88df0326 0x22e4029813b0c32 0x233447088ab006e) (w 0x1bc0038ca70026 0x171c06f88df194e 0x22ac01b88b90c32 0x1c00988cd11c2)) (q (w 0xf1c0878a2e8037 0x65422b821118ea 0x21400b87c3009a 0x2384015808300fe) (w 0x233414e87e30096 0x5e003801b0026 0x237c47283191265 0x1664208870b0982))) (q (q (w 0x1c470836701aa 0x8541ef8c748057 0x9c005807f0422 0x237a005c5c7053a) (w 0x43c27b800b0bb2 0x238400b8803031a 0x6c2418013119a 0x2e00387e30096)) (q (w 0x13dc044853b1201 0xa742e3819306ce 0x238400988cd0752 0x2e003801b0016) (w 0x354355853b0845 0x22e200bc4f70112 0x1d2013c00b06ae 0x17ac14082a91a0a))))))) (q (q (q (q (q (w 0xa742e38507003e 0x6c4708013119a 0x1c013800b1172 0x1c3f384a70017) (w 0x4e005802d05aa 0x16c043829501b1 0xb1c06480b300ae 0x2c471802d02d6)) (q (w 0xbc002401b800e 0x40c2b783cd0d3e 0xb40b5849b115e 0x2c00188d10752) (w 0x6400d8013118e 0xb416a8009000e 0xb416a40058016 0x4e00388e08017))) (q (q (w 0x58200dc0b70955 0x314052860901a2 0x9a2013c0cd00ca 0x2d8429180470122) (w 0x2b402f805d00b2 0x1440d6807d0062 0x14bc06380f5019a 0x186c002887b076a)) (q (w 0xbe004846d0026 0x124c03e81f500c1 0xc5c5b680570922 0xcc22f8011082a) (w 0xdcc0a1860904d2 0xbc02a80410b9e 0x14bc0638027034a 0x11b401483b50c36)))) (q (q (q (w 0x4c054803f022a 0x24002887b019a 0x144c002887b0036 0x126425988aa8023) (w 0x5c446680fb1a0a 0x2a4007801506da 0xfc43d88b9019a 0xea40098005118a)) (q (w 0x3e00480070022 0x3c01682d510fd 0x15a002c007000a 0x3240dc821b03ea) (w 0xc0b5807901ea 0x64002800f005a 0x2c0074005800e 0x2404e4005800a))) (q (q (w 0xea400b400b800a 0x9243f3400f8016 0xc4704011800e 0x22f4008809d12ba) (w 0x460048005000e 0x129c4698099194d 0x4e00280af062a 0xc19580430fb9)) (q (w 0x1f7c3ec87e30936 0x2bc18a80130fb6 0x329a009c0090752 0x129c45c88030056) (w 0x8418a40158026 0x7ac2a8832b001a 0xd9c001852f0fba 0x1f6c3ec87c70fc6))))) (q (q (q (q (w 0x141c38013002a 0x204a006c0110012 0x3c45c80e10006 0x36006800500f6) (w 0x1f640f585511949 0x37401f84a702e6 0x3e0048005001a 0x320c0f1835d1591)) (q (w 0x47c1e386ab03aa 0x5fc27b88fb0b8e 0x120c07d80e7119a 0xec3554013800a) (w 0xf4062811f073a 0x21d409f817f09ee 0xc03d89530046 0x3ec00280070c26))) (q (q (w 0x17d422a8340802b 0x240c3ad84890a36 0x1aac2af875f00e6 0x9f426685390d5a) (w 0x22fc3fe897d09ee 0x1ec08a8953004a 0x3ec1d48009000a 0x1ec00980150006)) (q (w 0xf40534009800a 0x184c00484330162 0x1403d80130006 0x254c01a40098016) (w 0x22e40e888b30936 0x34008800f0012 0x202004c005000e 0x2b34339860506ba)))) (q (q (q (w 0x22005c5c70c32 0x1c4d7400d82de 0x394002400f8012 0x2a008c49901da) (w 0x1aac275800b920a 0x23346bd811f013e 0x254c081807b022a 0x3400884a3000a)) (q (w 0x2332008c009001e 0x4e00284a301ce 0x260468c800b0d55 0x17a4401801d0b66) (w 0x7c0818001059e 0x171c283887b0116 0xd400980030c32 0x1c002807b0932))) (w 0x440068009001e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h44 h58 h59 h60 h64 h91 h100 h106 h108 h120 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3956,(R u1 Z3 1),(R u1 Z3 1)⟩,Z989,(R u101 Z1894 101),(R u121 Z2937 121)⟩,⟨⟨Z179,Z4083,Z179,Z179⟩,Z1182,(R (R u106 Z2168 106) u122 122),Z3322⟩,⟨Z521,(R Z1443 u91 91),(R u15 Z2395 15),Z3577⟩,⟨(R u15 Z785 15),(R (R Z1602 u79 79) u91 91),Z2682,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4001,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1040,(R u101 Z1934 101),Z3087⟩,⟨⟨Z333,Z4124,Z333,Z333⟩,Z1222,(R u108 Z2259 108),Z3395⟩,⟨(R (R Z591 u28 28) u44 44),Z1506,(R (R Z2461 u44 44) u64 64),Z3654⟩,⟨Z822,(R Z1656 u128 128),Z2771,Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u101 Z1986 101),Z3158⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1310 u28 28) u58 58),Z2329,Z3488⟩,⟨Z678,Z1533,Z2583,Z3735⟩,⟨Z899,(R u106 Z1755 106),Z2826,Z3913⟩⟩,⟨⟨⟨Z139,Z4044,Z139,Z139⟩,(R u21 Z1131 21),(R u120 Z2057 120),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z497,(R Z4166 u60 60),Z497,Z497⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u106 Z2372 106),Z3524⟩,⟨(R u15 Z743 15),(R u15 Z1556 15),Z2641,Z3778⟩,⟨Z934,(R Z1814 u100 100),(R u120 Z2898 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1011 u28 28),(R u101 Z1901 101),(R u121 Z2941 121)⟩,⟨⟨Z264,Z4087,Z264,Z264⟩,Z1196,(R (R Z2193 u44 44) u59 59),Z3328⟩,⟨(R u27 Z528 27),(R u21 Z1449 21),Z2414,Z3613⟩,⟨Z790,Z1608,(R u120 Z2691 120),Z3840⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4007,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R u101 Z1939 101),Z3105⟩,⟨⟨Z378,Z4128,Z378,Z378⟩,(R u120 Z1227 120),(R u108 Z2268 108),Z3418⟩,⟨Z612,Z1513,Z2488,Z3663⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),(R u120 Z2790 120),Z3885⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z460,Z4148,Z460,Z460⟩,Z1317,Z2343,Z3501⟩,⟨Z690,Z1539,(R Z2591 u122 122),Z3747⟩,⟨Z908,(R u36 Z1770 36),(R u120 Z2838 120),Z3920⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4049,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1142 21),(R u57 Z2080 57),Z3251⟩,⟨Z502,(R (R u27 Z1367 27) u59 59),Z2379,Z3547⟩,⟨(R u15 Z747 15),(R u27 Z1560 27),Z2645,Z3784⟩,⟨(R u27 Z944 27),(R (R u36 Z1839 36) u44 44),(R (R u120 Z2909 120) u128 128),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3988,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1018,(R u37 Z1907 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z289,Z4091,Z289,Z289⟩,(R Z1206 u56 56),(R u108 Z2201 108),Z3334⟩,⟨(R u27 Z532 27),(R u85 Z1484 85),(R Z2430 u79 79),Z3617⟩,⟨Z795,(R (R Z1631 u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4013,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1066 85),(R u37 Z1960 37),(R u57 Z3117 57)⟩,⟨⟨Z404,Z4133,Z404,Z404⟩,(R u57 (R u27 Z1239 27) 57),(R u37 Z2285 37),Z3436⟩,⟨(R u15 Z622 15),Z1517,Z2541,Z3670⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1692 65) 101),(R u120 Z2794 120),Z3898⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4033,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1108 85),Z2011,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z471,Z4153,Z471,Z471⟩,Z1331,(R Z2354 u42 42),Z3510⟩,⟨Z717,Z1543,Z2613,Z3759⟩,⟨Z924,Z1782,(R u120 Z2842 120),Z3925⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4070,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1156 85),(R u121 (R u106 Z2100 106) 121),(R Z3260 u128 128)⟩,⟨Z506,Z1434,(R u15 Z2386 15),Z3564⟩,⟨Z777,(R u27 (R u15 Z1565 15) 27),Z2651,Z3791⟩,⟨(R u27 Z956 27),(R (R u36 Z1844 36) u44 44),(R u57 Z2924 57),Z3946⟩⟩⟩,⟨⟨⟨⟨Z35,Z3997,Z35,Z35⟩,Z1036,(R u37 Z1911 37),(R u121 Z3036 121)⟩,⟨⟨(R u15 Z308 15),Z4099,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u120 Z1217 120),(R u108 (R u106 Z2250 106) 108),Z3341⟩,⟨Z576,Z1500,(R (R Z2456 u44 44) u64 64),Z3632⟩,⟨Z817,Z1638,(R u101 (R u85 Z2745 85) 101),Z3876⟩⟩,⟨⟨⟨Z88,Z4017,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z411 1),(R Z4138 u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1268 121),(R u101 Z2311 101),Z3460⟩,⟨(R (R Z670 u69 69) u79 79),Z1527,(R Z2565 u58 58),Z3719⟩,⟨Z894,Z1712,Z2804,Z3903⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),(R u120 Z2045 120),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z484 u42 42),Z4159,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1339 u122 122),(R u106 Z2367 106),Z3517⟩,⟨Z721,Z1547,(R Z2619 u59 59),Z3763⟩,⟨Z930,Z1809,Z2858,Z3931⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4074,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1168 85),(R u108 (R u106 Z2154 106) 108),Z3317⟩,⟨(R u15 Z517 15),Z1438,Z2390,Z3570⟩,⟨(R u15 Z781 15),(R u27 (R u15 Z1572 15) 27),Z2675,Z3820⟩,⟨Z972,(R u101 Z1889 101),(R u57 Z2928 57),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3958 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,Z990,(R u101 Z1895 101),(R u121 Z2938 121)⟩,⟨⟨Z181,Z4084,Z181,Z181⟩,Z1187,Z2170,Z3323⟩,⟨(R u27 Z522 27),(R Z1444 u91 91),Z2399,Z3578⟩,⟨(R u15 Z786 15),(R (R Z1604 u79 79) u91 91),(R u120 Z2684 120),Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1041,(R u101 Z1936 101),(R u108 Z3088 108)⟩,⟨⟨Z336,Z4125,Z336,Z336⟩,(R u120 Z1223 120),(R u108 (R u106 Z2261 106) 108),Z3401⟩,⟨(R u108 Z609 108),Z1507,(R u108 Z2466 108),Z3656⟩,⟨Z823,(R Z1657 u128 128),Z2773,Z3881⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4025,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1081 21),(R u101 Z1987 101),Z3178⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1311 u28 28) u58 58),Z2332,Z3491⟩,⟨Z681,Z1536,Z2586,Z3737⟩,⟨Z901,(R u106 Z1758 106),(R Z2829 u56 56),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,(R u21 Z1132 21),(R Z2059 u100 100),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u106 Z498 106),Z4167,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u106 Z2373 106),Z3525⟩,⟨(R u15 Z744 15),Z1557,Z2642,Z3780⟩,⟨Z936,(R u36 Z1822 36),(R (R u120 Z2906 120) u128 128),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3983,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1013 u28 28),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121)⟩,⟨⟨Z284,Z4088,Z284,Z284⟩,Z1199,(R (R Z2194 u44 44) u59 59),Z3329⟩,⟨(R u27 (R u15 Z529 15) 27),(R u21 Z1452 21),Z2416,Z3614⟩,⟨Z792,(R Z1627 u28 28),(R Z2697 u100 100),Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u101 Z1941 101),(R u57 Z3106 57)⟩,⟨⟨Z400,(R Z4130 u60 60),Z400,Z400⟩,(R u120 Z1228 120),(R u108 (R Z2274 u100 100) 108),Z3432⟩,⟨Z618,Z1514,(R u57 Z2490 57),Z3665⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1672 1) 37),(R u120 Z2791 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R Z3183 u58 58)⟩,⟨⟨Z462,Z4149,Z462,Z462⟩,Z1319,Z2344,Z3505⟩,⟨Z698,Z1540,(R Z2592 u122 122),Z3749⟩,⟨Z920,(R u36 Z1771 36),(R u120 Z2839 120),Z3921⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4065,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1143 21),(R Z2086 u42 42),Z3257⟩,⟨(R u106 Z503 106),Z1431,Z2382,Z3550⟩,⟨(R u15 Z748 15),(R u15 Z1561 15),Z2646,Z3786⟩,⟨(R u27 Z945 27),(R (R u36 Z1840 36) u44 44),(R (R u120 Z2910 120) u128 128),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3989,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1020,(R u37 Z1908 37),(R u121 Z3026 121)⟩,⟨⟨(R Z296 u69 69),Z4093,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1213,(R u108 Z2203 108),Z3335⟩,⟨(R (R Z564 u79 79) u91 91),(R u85 Z1490 85),Z2435,Z3618⟩,⟨Z796,(R (R Z1632 u28 28) u64 64),(R u37 (R u21 Z2720 21) 37),Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4014,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1068 85),(R u37 Z1961 37),(R u57 Z3118 57)⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,(R u57 Z1242 57),(R u37 Z2287 37),Z3437⟩,⟨(R u15 Z634 15),Z1518,Z2551,Z3703⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1698 65) 101),(R u120 Z2795 120),Z3899⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4035,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),(R u36 Z2016 36),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z473,(R Z4156 u60 60),Z473,Z473⟩,(R Z1336 u122 122),(R u106 Z2361 106),Z3512⟩,⟨Z718,Z1544,(R Z2615 u59 59),Z3760⟩,⟨Z925,Z1785,Z2849,Z3926⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4071,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1157 85),(R u121 Z2102 121),(R Z3261 u128 128)⟩,⟨(R u15 Z513 15),Z1435,Z2387,Z3566⟩,⟨(R u15 Z778 15),(R u27 Z1566 27),(R u36 Z2657 36),Z3792⟩,⟨Z959,(R u37 Z1873 37),(R u57 Z2925 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3998,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1037,(R u37 Z1913 37),(R u121 Z3037 121)⟩,⟨⟨(R u15 Z309 15),Z4100,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u120 Z1218 120),(R u108 (R u106 Z2252 106) 108),Z3384⟩,⟨(R (R Z588 u28 28) u44 44),Z1501,(R Z2457 u44 44),Z3645⟩,⟨Z818,Z1653,(R u101 (R u85 Z2746 85) 101),Z3877⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4019,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,(R u37 Z1972 37),(R u121 Z3143 121)⟩,⟨⟨(R u1 Z424 1),Z4139,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u121 Z1271 121),(R u101 Z2317 101),Z3463⟩,⟨Z671,Z1529,(R Z2567 u58 58),Z3721⟩,⟨Z896,(R u36 Z1724 36),Z2806,Z3904⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1128,(R u120 Z2047 120),Z3211⟩,⟨⟨Z488,Z4160,Z488,Z488⟩,(R Z1340 u122 122),(R u106 Z2368 106),Z3519⟩,⟨Z722,Z1550,(R Z2620 u59 59),Z3764⟩,⟨Z931,Z1810,(R u120 Z2889 120),Z3932⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4076 u60 60),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1169 85),(R u108 (R u106 Z2156 106) 108),Z3318⟩,⟨(R u27 (R u15 Z518 15) 27),Z1439,(R u15 Z2391 15),Z3572⟩,⟨(R u15 Z782 15),Z1583,Z2677,Z3821⟩,⟨Z981,(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z995,(R u101 Z1896 101),(R u121 Z2939 121)⟩,⟨⟨Z184,Z4085,Z184,Z184⟩,Z1190,Z2188,Z3325⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z1445 u91 91),(R u15 Z2401 15),Z3579⟩,⟨(R u15 Z787 15),(R (R Z1605 u79 79) u91 91),(R u120 Z2686 120),Z3833⟩⟩,⟨⟨⟨Z61,Z4003,Z61,Z61⟩,(R u21 Z1050 21),(R u101 Z1937 101),(R u108 Z3098 108)⟩,⟨⟨Z345,Z4126,Z345,Z345⟩,Z1225,(R u108 (R u106 Z2262 106) 108),Z3412⟩,⟨(R u108 Z610 108),Z1511,(R u108 Z2468 108),Z3660⟩,⟨(R Z825 u79 79),(R Z1658 u128 128),(R Z2776 u56 56),Z3882⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4026,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1083 21),(R u101 Z1988 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4145 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1312 u28 28) u58 58),Z2333,Z3495⟩,⟨Z683,Z1537,(R Z2588 u122 122),Z3742⟩,⟨Z903,(R Z1761 u100 100),(R Z2830 u56 56),Z3917⟩⟩,⟨⟨⟨Z146,(R Z4047 u60 60),Z146,Z146⟩,(R u21 Z1133 21),Z2064,(R (R Z3236 u59 59) u64 64)⟩,⟨Z499,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u106 Z2374 106),Z3545⟩,⟨(R u15 Z745 15),(R u27 Z1558 27),Z2643,Z3782⟩,⟨(R u27 Z941 27),(R u36 Z1825 36),(R (R u120 Z2907 120) u128 128),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1014 u28 28),Z1905,(R u121 Z2943 121)⟩,⟨⟨Z287,Z4089,Z287,Z287⟩,(R Z1204 u56 56),(R (R Z2195 u44 44) u59 59),Z3331⟩,⟨(R u15 Z530 15),(R u85 Z1475 85),Z2420,Z3615⟩,⟨Z793,(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4011 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),Z1958,(R u57 Z3111 57)⟩,⟨⟨Z402,Z4131,Z402,Z402⟩,Z1229,Z2276,Z3433⟩,⟨(R u15 Z619 15),Z1515,(R u121 Z2516 121),Z3666⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1677 1) 37),(R u120 Z2792 120),Z3895⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4031 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z465,(R Z4151 u60 60),Z465,Z465⟩,Z1325,Z2345,Z3508⟩,⟨Z709,Z1541,(R Z2593 u122 122),Z3756⟩,⟨Z922,(R u36 Z1773 36),(R u120 Z2840 120),Z3922⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4066,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1144 21),(R u121 (R u106 Z2093 106) 121),(R Z3258 u128 128)⟩,⟨(R u106 Z504 106),Z1432,Z2383,Z3551⟩,⟨(R u15 Z749 15),Z1562,Z2647,Z3787⟩,⟨Z946,(R (R u36 Z1842 36) u44 44),(R (R u120 Z2911 120) u128 128),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1027,(R u37 Z1909 37),(R u121 Z3027 121)⟩,⟨⟨(R Z298 u69 69),(R Z4097 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1215 120),(R u108 Z2204 108),Z3337⟩,⟨Z565,(R u85 Z1493 85),Z2437,Z3619⟩,⟨Z797,Z1634,(R u101 (R u85 Z2736 85) 101),Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4015,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1069 85),(R u37 Z1969 37),(R u121 Z3132 121)⟩,⟨⟨Z406,Z4135,Z406,Z406⟩,(R u57 (R u27 Z1248 27) 57),Z2299,Z3439⟩,⟨(R Z643 u5 5),Z1519,(R Z2562 u58 58),Z3716⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1703 65) 101),Z2796,Z3900⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),(R u36 Z2022 36),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z476,(R Z4157 u60 60),Z476,Z476⟩,(R Z1337 u122 122),(R u106 Z2362 106),Z3514⟩,⟨Z719,Z1545,(R Z2616 u59 59),Z3761⟩,⟨Z927,Z1791,Z2850,Z3927⟩⟩,⟨⟨⟨Z158,Z4072,Z158,Z158⟩,(R u85 Z1159 85),(R u108 (R u106 Z2144 106) 108),(R Z3262 u128 128)⟩,⟨(R u27 Z515 27),Z1436,Z2388,Z3568⟩,⟨(R u15 Z779 15),(R u27 (R u15 Z1570 15) 27),(R u36 Z2663 36),Z3810⟩,⟨Z968,(R u37 Z1879 37),(R u57 Z2926 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3999,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,(R u101 Z1932 101),(R u121 Z3039 121)⟩,⟨⟨(R Z323 u5 5),Z4101,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1219,(R u108 (R u106 Z2253 106) 108),Z3388⟩,⟨(R (R Z589 u28 28) u44 44),Z1503,(R (R Z2458 u44 44) u64 64),Z3652⟩,⟨Z819,(R Z1654 u128 128),Z2753,Z3878⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4020,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u37 Z1974 37),(R u121 Z3144 121)⟩,⟨⟨Z429,Z4140,Z429,Z429⟩,(R Z1282 u91 91),(R u101 Z2322 101),Z3465⟩,⟨Z672,Z1530,Z2577,Z3722⟩,⟨Z897,(R u36 Z1728 36),Z2823,Z3905⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R u120 Z2051 120),Z3231⟩,⟨⟨(R u106 Z492 106),Z4161,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u27 Z1355 27),Z2370,Z3521⟩,⟨Z723,Z1553,Z2630,Z3775⟩,⟨Z932,Z1811,(R u120 Z2892 120),Z3933⟩⟩,⟨⟨⟨Z173,Z4077,Z173,Z173⟩,(R u85 Z1170 85),(R u108 (R u106 Z2158 106) 108),Z3319⟩,⟨(R u15 Z519 15),Z1440,(R u15 Z2392 15),Z3574⟩,⟨(R u15 Z783 15),Z1588,(R u120 Z2678 120),Z3823⟩,⟨(R Z983 u91 91),(R u101 Z1891 101),(R u121 Z2935 121),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3981,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1001,(R u101 Z1898 101),(R u121 Z2940 121)⟩,⟨⟨(R Z191 u100 100),Z4086,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1193,(R (R Z2191 u44 44) u59 59),Z3327⟩,⟨(R u15 Z525 15),Z1447,Z2411,Z3602⟩,⟨Z789,Z1606,Z2688,Z3835⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4127,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1226 120),(R u108 (R u106 Z2265 106) 108),Z3417⟩,⟨(R u108 Z611 108),Z1512,(R Z2485 u128 128),Z3661⟩,⟨(R u21 (R u1 Z836 1) 21),Z1659,(R Z2777 u56 56),Z3883⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4027,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,(R (R Z1314 u28 28) u58 58),Z2339,Z3500⟩,⟨Z684,Z1538,(R Z2589 u122 122),Z3746⟩,⟨Z906,Z1765,(R u120 Z2837 120),Z3918⟩⟩,⟨⟨⟨Z149,Z4048,Z149,Z149⟩,(R u21 Z1140 21),(R u57 Z2076 57),(R Z3237 u59 59)⟩,⟨(R u106 Z501 106),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2375,Z3546⟩,⟨(R u15 Z746 15),(R u27 (R u15 Z1559 15) 27),Z2644,Z3783⟩,⟨Z943,(R u36 Z1837 36),(R u120 Z2908 120),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3987,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1015 u28 28),(R u37 Z1906 37),(R u121 Z2944 121)⟩,⟨⟨Z288,Z4090,Z288,Z288⟩,(R Z1205 u56 56),(R Z2196 u59 59),Z3333⟩,⟨(R u27 (R u15 Z531 15) 27),(R u85 Z1478 85),Z2425,Z3616⟩,⟨Z794,(R (R Z1629 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4012 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1065 85),(R u37 Z1959 37),(R u57 Z3112 57)⟩,⟨⟨Z403,Z4132,Z403,Z403⟩,Z1235,(R u37 Z2278 37),Z3434⟩,⟨(R u15 Z621 15),Z1516,Z2537,Z3668⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1678 1) 37),(R u120 Z2793 120),Z3896⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1107 85),(R u101 Z1999 101),Z3204⟩,⟨⟨Z470,Z4152,Z470,Z470⟩,Z1326,Z2349,Z3509⟩,⟨Z714,Z1542,Z2594,Z3758⟩,⟨Z923,(R u36 Z1774 36),(R u120 Z2841 120),Z3923⟩⟩,⟨⟨⟨Z155,Z4069,Z155,Z155⟩,(R u21 Z1145 21),(R u121 (R u106 Z2096 106) 121),(R Z3259 u128 128)⟩,⟨(R u106 Z505 106),Z1433,Z2385,Z3563⟩,⟨(R u15 Z750 15),(R u15 Z1563 15),(R u36 Z2650 36),Z3789⟩,⟨(R u27 Z954 27),(R (R u36 Z1843 36) u44 44),(R u57 Z2923 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3992,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1035,(R u37 Z1910 37),(R u121 Z3028 121)⟩,⟨⟨(R u15 Z305 15),(R Z4098 u60 60),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1216,Z2222,Z3339⟩,⟨Z567,Z1496,Z2444,Z3620⟩,⟨Z815,Z1637,(R u101 (R u85 Z2742 85) 101),Z3875⟩⟩,⟨⟨⟨Z87,Z4016,Z87,Z87⟩,(R u85 Z1073 85),(R u37 Z1970 37),(R u121 Z3137 121)⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2304 101),Z3445⟩,⟨Z651,Z1525,(R Z2563 u58 58),Z3718⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),Z2797,Z3901⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4037,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1111 85),(R u36 Z2029 36),(R Z3209 u122 122)⟩,⟨⟨(R Z481 u42 42),Z4158,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1338 u122 122),(R u106 Z2366 106),Z3515⟩,⟨Z720,Z1546,(R Z2618 u59 59),Z3762⟩,⟨Z929,Z1808,Z2851,Z3930⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4073,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1166 85),(R u108 (R u106 Z2145 106) 108),Z3263⟩,⟨Z516,Z1437,(R u15 Z2389 15),Z3569⟩,⟨(R u15 Z780 15),(R u27 Z1571 27),(R u120 Z2674 120),Z3816⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4000,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1039,(R u101 Z1933 101),(R u108 Z3086 108)⟩,⟨⟨Z332,Z4102,Z332,Z332⟩,(R u120 Z1221 120),(R u108 Z2255 108),Z3390⟩,⟨(R (R Z590 u28 28) u44 44),Z1504,(R (R Z2460 u44 44) u64 64),Z3653⟩,⟨Z820,(R Z1655 u128 128),Z2770,Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4021,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R u101 Z1985 101),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z434 65),Z4141,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,Z2325,Z3467⟩,⟨Z677,Z1532,Z2580,Z3724⟩,⟨Z898,(R Z1737 u42 42),Z2824,Z3909⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u120 Z2053 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u106 Z495 106),(R Z4165 u60 60),(R u106 Z495 106),(R u106 Z495 106)⟩,(R u27 Z1358 27),Z2371,Z3522⟩,⟨(R u15 Z740 15),(R u27 Z1554 27),Z2639,Z3776⟩,⟨Z933,(R Z1813 u100 100),(R u120 Z2897 120),Z3934⟩⟩,⟨⟨⟨Z175,Z4078,Z175,Z175⟩,Z1180,(R u106 Z2161 106),Z3321⟩,⟨(R u27 Z520 27),(R Z1441 u91 91),Z2394,Z3575⟩,⟨(R u15 Z784 15),(R (R Z1600 u79 79) u91 91),(R u120 Z2680 120),Z3824⟩,⟨(R Z988 u91 91),(R u101 Z1892 101),(R u121 Z2936 121),Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

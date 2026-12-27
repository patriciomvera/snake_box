import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (lf 155653) (lf 15906513101) (lf 3195211) (lf 155653)) (node (lf 46732801122309) (lf 14698569883) (lf 126454307012636) (lf 46732801122309)) (node (lf 6912532487) (lf 1108016365720617126) (lf 6912532487) (lf 6912532487)) (node (lf 12550824091) (lf 17249050873) (lf 12550824091) (lf 12550824091))) (node (node (lf 13221601413) (lf 6510223439) (lf 3375457) (lf 13221601413)) (node (lf 117110136348821) (lf 139103053766869) (lf 116560312827956) (lf 117110136348821)) (node (lf 12483674284) (lf 16040911055) (lf 12483674284) (lf 12483674284)) (node (lf 139100905971869) (lf 3449251) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 7305658333200028598407) (lf 14698586323) (lf 3449251) (lf 7305658333200028598407)) (node (lf 1261021641035644936) (lf 15101321431) (lf 136353804124246) (lf 1261021641035644936)) (node (lf 401453) (lf 1728691) (lf 401453) (lf 401453)) (node (lf 1630279) (lf 3162407) (lf 1630279) (lf 1630279))) (node (node (lf 82814444134824463330082835) (lf 120960574849172) (lf 117657408552976) (lf 82814444134824463330082835)) (node (lf 123705863905425) (lf 1876069) (lf 123705863905425) (lf 123705863905425)) (node (lf 1387141674136010772) (lf 16980598971) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 13960265864) (lf 3506487) (lf 13960265864) (lf 13960265864)))) (node (node (node (lf 1204357) (lf 15906611405) (lf 3375445) (lf 1204357)) (node (lf 86321931657363) (lf 68725987057755) (lf 1736788) (lf 86321931657363)) (node (lf 95668787273862) (lf 991333) (lf 95668787273862) (lf 95668787273862)) (node (lf 4094074909) (lf 141304157634784) (lf 4094074909) (lf 4094074909))) (node (node (lf 1543577607) (lf 15101206735) (lf 3514795) (lf 1543577607)) (node (lf 1677910035) (lf 139103322218653) (lf 126455917625396) (lf 1677910035)) (node (lf 4094009381) (lf 7315529777) (lf 4094009381) (lf 4094009381)) (node (lf 1135011022429847708) (lf 3383707) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 10268778631) (lf 14698569875) (lf 3219847) (lf 10268778631)) (node (lf 88520954912905) (lf 53332690051153) (lf 138553498501216) (lf 88520954912905)) (node (lf 1466419) (lf 16712130775) (lf 1466419) (lf 1466419)) (node (lf 14430101703) (lf 3195179) (lf 14430101703) (lf 14430101703))) (node (node (lf 12013756563) (lf 1540278906820018198) (lf 98966247473176) (lf 12013756563)) (node (lf 55528894341157) (lf 129757741859012) (lf 55528894341157) (lf 55528894341157)) (node (lf 846777897163571364) (lf 1711436586065690716) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1695949) (lf 3440961) (lf 1695949) (lf 1695949)))) (node (node (node (lf 2483101701) (lf 6375989319) (lf 3539285) (lf 2483101701)) (node (lf 117110136283283) (lf 68725987057749) (lf 1884262) (lf 117110136283283)) (node (lf 101716168319113) (lf 8389501029) (lf 101716168319113) (lf 101716168319113)) (node (lf 8389107741) (lf 3227907) (lf 8389107741) (lf 8389107741))) (node (node (lf 79187223900077411688054791) (lf 1008921229322190992) (lf 3285391) (lf 79187223900077411688054791)) (node (lf 5838675991) (lf 9298167940976811278492) (lf 123159530176596) (lf 5838675991)) (node (lf 11611185293) (lf 679987) (lf 11611185293) (lf 11611185293)) (node (lf 14295867589) (lf 3375385) (lf 14295867589) (lf 14295867589))) (node (node (lf 10268844169) (lf 1531274456545771588) (lf 3416479) (lf 10268844169)) (node (lf 828750302635262088) (lf 193520556818512) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550840499) (lf 2039929) (lf 12550840499) (lf 12550840499)) (node (lf 14430036103) (lf 3375413) (lf 14430036103) (lf 14430036103))) (node (node (lf 46730922074131) (lf 1108007568553951382) (lf 125354526933016) (lf 46730922074131)) (node (lf 125906229469349) (lf 1892455) (lf 125906229469349) (lf 125906229469349)) (node (lf 846777897163456660) (lf 1153060609606910172) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5436448837) (lf 3178821) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 4630814725) (lf 16040730831) (lf 3539287) (lf 4630814725)) (node (lf 117108257235077) (lf 68725718556749) (lf 117659019165736) (lf 117108257235077)) (node (lf 828759099802157192) (lf 139104127590573) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 139100906021045) (lf 3318163) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 11208351879) (lf 5704933395) (lf 3252619) (lf 11208351879)) (node (lf 117657945956498) (lf 1576312652513886286) (lf 138552693194836) (lf 117657945956498)) (node (lf 11879702695) (lf 2056419) (lf 11879702695) (lf 11879702695)) (node (lf 15369543813) (lf 3522841) (lf 15369543813) (lf 15369543813))) (node (node (lf 114910844559503) (lf 120960574963908) (lf 3383707) (lf 114910844559503)) (node (lf 8117414157133615939732) (lf 1859683) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1482805) (lf 2056315) (lf 1482805) (lf 1482805)) (node (lf 13960265924) (lf 3506485) (lf 13960265924) (lf 13960265924))) (node (node (lf 29138736029701) (lf 6376087635) (lf 98966515908636) (lf 29138736029701)) (node (lf 810742502202318980) (lf 1108016365720846534) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 136901614280857) (lf 17248936159) (lf 136901614280857) (lf 136901614280857)) (node (lf 7315497029) (lf 3227975) (lf 7315497029) (lf 7315497029))))) (node (node (node (node (lf 155655) (lf 14832738501) (lf 3244363) (lf 155655)) (node (lf 83417800140907063963435012) (lf 9224371956933029675162) (lf 138548935098396) (lf 83417800140907063963435012)) (node (lf 1324114368224616454) (lf 843877) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1126003273486450842) (lf 17249050849) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 13221666949) (lf 5436465169) (lf 3408225) (lf 13221666949)) (node (lf 117110136283269) (lf 121510733455517) (lf 117659824472116) (lf 117110136283269)) (node (lf 3288703013) (lf 16040911023) (lf 3288703013) (lf 3288703013)) (node (lf 139100905906333) (lf 3514795) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 1122313) (lf 14295916691) (lf 3506553) (lf 1122313)) (node (lf 153933305790472) (lf 14967070935) (lf 138552827412566) (lf 153933305790472)) (node (lf 401449) (lf 1126035161941164210) (lf 401449) (lf 401449)) (node (lf 56630687948871) (lf 3211559) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 10134659219) (lf 1761367) (lf 123154966773776) (lf 10134659219)) (node (lf 1351717) (lf 7315693637) (lf 1351717) (lf 1351717)) (node (lf 101716973740181) (lf 2056411) (lf 101716973740181) (lf 101716973740181)) (node (lf 13960249480) (lf 3522871) (lf 13960249480) (lf 13960249480)))) (node (node (node (lf 1204359) (lf 15906480269) (lf 3391829) (lf 1204359)) (node (lf 99516071190675) (lf 53332555816989) (lf 1753174) (lf 99516071190675)) (node (lf 1384489) (lf 827433) (lf 1384489) (lf 1384489)) (node (lf 8389107765) (lf 3162371) (lf 8389107765) (lf 8389107765))) (node (node (lf 2617319431) (lf 15101206733) (lf 3539297) (lf 2617319431)) (node (lf 47830433718291) (lf 139103053717709) (lf 136351522422836) (lf 47830433718291)) (node (lf 7315365933) (lf 1657385143260282928) (lf 7315365933) (lf 7315365933)) (node (lf 21475328048) (lf 3391763) (lf 21475328048) (lf 21475328048))) (node (node (lf 11342520455) (lf 981902380739747986) (lf 3342715) (lf 11342520455)) (node (lf 101715631349909) (lf 1585320401457348688) (lf 126459138850916) (lf 101715631349909)) (node (lf 434227) (lf 2023655) (lf 434227) (lf 434227)) (node (lf 15503843527) (lf 3244331) (lf 15503843527) (lf 15503843527))) (node (node (lf 14161240211) (lf 1540282755446259734) (lf 116558433779736) (lf 14161240211)) (node (lf 10773348923201055662084) (lf 129757741858980) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 846777897163571348) (lf 1711436586065690684) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1794253) (lf 3506497) (lf 1794253) (lf 1794253)))) (node (node (node (lf 4630585349) (lf 6375989263) (lf 3359063) (lf 4630585349)) (node (lf 86321931657349) (lf 53332555767837) (lf 2031736) (lf 86321931657349)) (node (lf 6789194545579406164104) (lf 8389501005) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 68723570810925) (lf 3252619) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 10134560903) (lf 1728595) (lf 3482023) (lf 10134560903)) (node (lf 5838659603) (lf 1826911) (lf 125358553464916) (lf 5838659603)) (node (lf 15906218149) (lf 1666398938913718322) (lf 15906218149) (lf 15906218149)) (node (lf 15369609413) (lf 3408153) (lf 15369609413) (lf 15369609413))) (node (node (lf 11342585993) (lf 1531274456545771540) (lf 3441021) (lf 11342585993)) (node (lf 155037179543579) (lf 193520556802128) (lf 155037179543579) (lf 155037179543579)) (node (lf 12148170899) (lf 3080313) (lf 12148170899) (lf 12148170899)) (node (lf 15503777927) (lf 3391797) (lf 15503777927) (lf 15503777927))) (node (node (lf 46732801122323) (lf 1108003719927611542) (lf 126454038577176) (lf 46732801122323)) (node (lf 125905424130181) (lf 6912794663) (lf 125905424130181) (lf 125905424130181)) (node (lf 170427658059798) (lf 1153060609606779068) (lf 170427658059798) (lf 170427658059798)) (node (lf 6241787981) (lf 3227973) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 10000343173) (lf 16040714439) (lf 3277149) (lf 10000343173)) (node (lf 117110136316053) (lf 68725718556701) (lf 125355600674856) (lf 117110136316053)) (node (lf 2441260) (lf 130307430383788) (lf 2441260) (lf 2441260)) (node (lf 139100906021021) (lf 3326211) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 11208417415) (lf 6107619411) (lf 3375481) (lf 11208417415)) (node (lf 117657945956486) (lf 1576312102422495310) (lf 123159664394326) (lf 117657945956486)) (node (lf 11745419407) (lf 2056403) (lf 11745419407) (lf 11745419407)) (node (lf 125908377247941) (lf 3162395) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 6493974569610265067656) (lf 120960574963860) (lf 83572547584016) (lf 6493974569610265067656)) (node (lf 8117414157133615890572) (lf 194620404039779) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1387141674136125476) (lf 8389615707) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 114362498449544) (lf 3522869) (lf 114362498449544) (lf 114362498449544))) (node (node (lf 46730922074117) (lf 14967087323) (lf 117658213859356) (lf 46730922074117)) (node (lf 1026919682631049348) (lf 1108016365720846502) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 136901614182553) (lf 140754267586798) (lf 136901614182553) (lf 136901614182553)) (node (lf 7315628109) (lf 3260743) (lf 7315628109) (lf 7315628109))))) (node (node (node (node (lf 141838207991812) (lf 15906480325) (lf 3293515) (lf 141838207991812)) (node (lf 83418980732527781374738436) (lf 1810525) (lf 1376296) (lf 83418980732527781374738436)) (node (lf 127005338443943) (lf 991335) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548349) (lf 17249018081) (lf 1548349) (lf 1548349))) (node (node (lf 13221798021) (lf 6510223437) (lf 3440993) (lf 13221798021)) (node (lf 6641530511650192507012) (lf 123709890928845) (lf 123157382692916) (lf 6641530511650192507012)) (node (lf 4094042157) (lf 131407076245678) (lf 4094042157) (lf 4094042157)) (node (lf 851282596235411612) (lf 3547567) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 22541666164743) (lf 14698602707) (lf 3539321) (lf 22541666164743)) (node (lf 153933305774088) (lf 14967038159) (lf 125359358771296) (lf 153933305774088)) (node (lf 401425) (lf 2040055) (lf 401425) (lf 401425)) (node (lf 56630687883271) (lf 3309863) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 12013707411) (lf 1540282755446358086) (lf 85772107743256) (lf 12013707411)) (node (lf 29140078370853) (lf 6778560549) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916265447589) (lf 16846119099) (lf 103916265447589) (lf 103916265447589)) (node (lf 745549) (lf 3375425) (lf 745549) (lf 745549)))) (node (node (node (lf 9798992004) (lf 5436465223) (lf 3424597) (lf 9798992004)) (node (lf 117108257235091) (lf 68725718605909) (lf 1835104) (lf 117108257235091)) (node (lf 2751782921) (lf 991273) (lf 2751782921) (lf 2751782921)) (node (lf 4094009373) (lf 3187075) (lf 4094009373) (lf 4094009373))) (node (node (lf 4764803079) (lf 14027432081) (lf 3342691) (lf 4764803079)) (node (lf 1677910023) (lf 121510330736797) (lf 138550545711156) (lf 1677910023)) (node (lf 11879686309) (lf 1007699) (lf 11879686309) (lf 11879686309)) (node (lf 1613893) (lf 3178773) (lf 1613893) (lf 1613893))) (node (node (lf 10268778629) (lf 1744981) (lf 3375485) (lf 10268778629)) (node (lf 720660063086346376) (lf 193520556818524) (lf 138553766936676) (lf 720660063086346376)) (node (lf 3557187603) (lf 2023639) (lf 3557187603) (lf 3557187603)) (node (lf 13893165191) (lf 3309867) (lf 13893165191) (lf 13893165191))) (node (node (lf 1220629) (lf 1108007568553951430) (lf 117657945423896) (lf 1220629)) (node (lf 125905692598437) (lf 125909249589412) (lf 125905692598437) (lf 125905692598437)) (node (lf 828761849185206420) (lf 1711436586065559612) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14631420108) (lf 3522881) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 2483200005) (lf 14027448519) (lf 3408215) (lf 2483200005)) (node (lf 99516339658901) (lf 68725987057741) (lf 2064508) (lf 99516339658901)) (node (lf 792726454291169416) (lf 8389500973) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 68723570810909) (lf 3260675) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 11208302727) (lf 5839167571) (lf 3539313) (lf 11208302727)) (node (lf 5838659591) (lf 53332690034775) (lf 126458065109076) (lf 5838659591)) (node (lf 15906349229) (lf 2023651) (lf 15906349229) (lf 15906349229)) (node (lf 15369674949) (lf 3424537) (lf 15369674949) (lf 15369674949))) (node (node (lf 11342651529) (lf 1531270608053633044) (lf 3506557) (lf 11342651529)) (node (lf 120407060603027) (lf 1153045214564942032) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824083) (lf 17181909238) (lf 12550824083) (lf 12550824083)) (node (lf 1035945575865442438) (lf 3424565) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 29139004497941) (lf 1108007568553853078) (lf 138548666662936) (lf 29139004497941)) (node (lf 125906229502117) (lf 127008828350631) (lf 125906229502117) (lf 125906229502117)) (node (lf 101716973658265) (lf 17249034479) (lf 101716973658265) (lf 101716973658265)) (node (lf 7315529805) (lf 3293509) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 11074084997) (lf 16040845519) (lf 3211615) (lf 11074084997)) (node (lf 99516339626117) (lf 105181121517887267174711324) (lf 126455112319016) (lf 99516339626117)) (node (lf 1433773) (lf 138554371571884) (lf 1433773) (lf 1433773)) (node (lf 103915996946589) (lf 3350935) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 13355901063) (lf 5839151123) (lf 3408249) (lf 13355901063)) (node (lf 1253401) (lf 123710025195735) (lf 125358687682646) (lf 1253401)) (node (lf 16040452263) (lf 1859795) (lf 16040452263) (lf 16040452263)) (node (lf 125908377182341) (lf 3178789) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 7674638256168252850312) (lf 117112082825364) (lf 85771570872336) (lf 7674638256168252850312)) (node (lf 88521223381137) (lf 15504023779) (lf 88521223381137) (lf 88521223381137)) (node (lf 1387141674136125460) (lf 207816020156506) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 114362498449544) (lf 3359031) (lf 114362498449544) (lf 114362498449544))) (node (node (lf 46732801155093) (lf 16846135515) (lf 123155772080156) (lf 46732801155093)) (node (lf 1368103) (lf 1071983720075411622) (lf 1368103) (lf 1368103)) (node (lf 101716906541208) (lf 140754267586782) (lf 101716906541208) (lf 101716906541208)) (node (lf 14027432133) (lf 3293511) (lf 14027432133) (lf 14027432133))))) (node (node (node (node (lf 1106053) (lf 13758931085) (lf 3342667) (lf 1106053)) (node (lf 83418980840616371454885892) (lf 53332555817045) (lf 1474612) (lf 83418980840616371454885892)) (node (lf 127004935774343) (lf 843817) (lf 127004935774343) (lf 127004935774343)) (node (lf 4094074925) (lf 141304224751841) (lf 4094074925) (lf 4094074925))) (node (node (lf 1105927) (lf 6510223377) (lf 3490145) (lf 1105927)) (node (lf 1237015) (lf 139103322218709) (lf 125356405981236) (lf 1237015)) (node (lf 7315267629) (lf 892977) (lf 7315267629) (lf 7315267629)) (node (lf 1135011022429913260) (lf 3358983) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 22541666164741) (lf 14430134419) (lf 3187075) (lf 22541666164741)) (node (lf 101715094462601) (lf 1843297) (lf 126458870415456) (lf 101715094462601)) (node (lf 97318457409680) (lf 16712130791) (lf 97318457409680) (lf 97318457409680)) (node (lf 1468229558850871302) (lf 3162411) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 14161191059) (lf 1540282755446358038) (lf 1245208) (lf 14161191059)) (node (lf 55528894308389) (lf 13134568224772871192612) (lf 55528894308389) (lf 55528894308389)) (node (lf 101716973625493) (lf 2072701) (lf 101716973625493) (lf 101716973625493)) (node (lf 181425459019852) (lf 3408193) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 1409359877) (lf 6376005711) (lf 3490133) (lf 1409359877)) (node (lf 117108525670547) (lf 53332555767885) (lf 1867876) (lf 117108525670547)) (node (lf 101716168335497) (lf 1941613) (lf 101716168335497) (lf 101716168335497)) (node (lf 8389107757) (lf 3195139) (lf 8389107757) (lf 8389107757))) (node (node (lf 4765048839) (lf 15101206673) (lf 3457381) (lf 4765048839)) (node (lf 47830433718279) (lf 139103053717661) (lf 117661971955796) (lf 47830433718279)) (node (lf 15906250925) (lf 1007667) (lf 15906250925) (lf 15906250925)) (node (lf 1459221259950268420) (lf 3277077) (lf 1459221259950268420) (lf 1459221259950268420))) (node (node (lf 11342520453) (lf 51132995510293) (lf 3391869) (lf 11342520453)) (node (lf 828746454143238280) (lf 1585320401457348688) (lf 138553901154406) (lf 828746454143238280)) (node (lf 417811) (lf 16577781975) (lf 417811) (lf 417811)) (node (lf 15503909063) (lf 3326251) (lf 15503909063) (lf 15503909063))) (node (node (lf 29138736029715) (lf 999917328870719638) (lf 123155503644696) (lf 29138736029715)) (node (lf 99517145063557) (lf 129757741613220) (lf 99517145063557) (lf 99517145063557)) (node (lf 846776247694688404) (lf 1711436585126035516) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1679437) (lf 3547567) (lf 1679437) (lf 1679437)))) (node (node (node (lf 4630683653) (lf 14966989007) (lf 3490135) (lf 4630683653)) (node (lf 117108525703317) (lf 68725987057693) (lf 116559507521576) (lf 117108525703317)) (node (lf 828755251310133384) (lf 139104127590605) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 103916399665309) (lf 3293443) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 13355786375) (lf 6107603027) (lf 3391859) (lf 13355786375)) (node (lf 118207768879251) (lf 53332690001999) (lf 136353669906516) (lf 118207768879251)) (node (lf 15906218125) (lf 2023635) (lf 15906218125) (lf 15906218125)) (node (lf 14295801989) (lf 3490073) (lf 14295801989) (lf 14295801989))) (node (node (lf 918828891648401540) (lf 1531274456545656852) (lf 3539325) (lf 918828891648401540)) (node (lf 8117288054694580748428) (lf 1153045214430625952) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 102266662445202) (lf 16712122552) (lf 102266662445202) (lf 102266662445202)) (node (lf 13356277897) (lf 3473717) (lf 13356277897) (lf 13356277897))) (node (node (lf 46731190542357) (lf 6376104027) (lf 1277980) (lf 46731190542357)) (node (lf 125906229436549) (lf 131407143297191) (lf 125906229436549) (lf 125906229436549)) (node (lf 136901614280873) (lf 17249001711) (lf 136901614280873) (lf 136901614280873)) (node (lf 6241755205) (lf 3342661) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 13221568645) (lf 1712209) (lf 3318163) (lf 13221568645)) (node (lf 117108525670533) (lf 123709890978005) (lf 138549740404776) (lf 117108525670533)) (node (lf 1532079) (lf 1957999) (lf 1532079) (lf 1532079)) (node (lf 139100905971885) (lf 3416479) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 13356032135) (lf 14430150867) (lf 3424633) (lf 13356032135)) (node (lf 153933305790484) (lf 15101321435) (lf 126458199326806) (lf 153933305790484)) (node (lf 3288703017) (lf 1859763) (lf 3288703017) (lf 3288703017)) (node (lf 1026937276964839556) (lf 3227941) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 1543675923) (lf 990909030104334484) (lf 1179664) (lf 1543675923)) (node (lf 123705863938201) (lf 15436906723) (lf 123705863938201) (lf 123705863938201)) (node (lf 1387137825643986964) (lf 2072827) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 13289160840) (lf 3408183) (lf 13289160840) (lf 13289160840))) (node (node (lf 46732801187861) (lf 14967070875) (lf 125354795368476) (lf 46732801187861)) (node (lf 2751782919) (lf 1108012517094375590) (lf 2751782919) (lf 2751782919)) (node (lf 12685107355) (lf 137455464202462) (lf 12685107355) (lf 12685107355)) (node (lf 14832771277) (lf 3342663) (lf 14832771277) (lf 14832771277))))))
set_option maxRecDepth 65536 in
private def p2735175 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13460e182b704c9 0x134e1da84410849 0x27604e80ef02e1 0x942077c23504cd) (w 0x320b8c369065a 0x9aa26ac049009a 0x30c1d883a90826 0x15e103805689af)) (q (w 0x81e0a5807d02b9 0x13661a682c504d9 0xf7226dc4590825 0x114422744dd88b2) (w 0x12270c42309bf 0x2fa271c045008e 0x23c00644e58162 0x96412d802309cf))) (q (q (w 0xdc419d825a89d3 0x13b61af837089d7 0x9d2277c23504a5 0x972137c26f066e) (w 0x13c60518275836e 0x624279c07502b9 0x5dc1ab44f58662 0x13e622883e689ef)) (q (w 0xdca27dc4490801 0x116421044fd86be 0xd1c1c0835489ff 0x140e22083d48a03) (w 0x108c282c4510815 0x13fe27f84128a0f 0x109a284c1cf05fd 0x73c139450b8852)))) (q (q (q (w 0x143e0d882588a1b 0x982288c38309f9 0x52c0af45138362 0xd4c1d184428a2b) (w 0x107c2024517884e 0x146608d81e7079a 0x3228dc0910019 0xe741e7451d83a2)) (q (w 0xd241ab43cf8236 0xf4c228843c8a3f 0x1454291c3530a43 0x149e11f825a8a4b) (w 0x7b2294c2af04b5 0x782295c2a3055a 0xf4a296c1df03fa 0x10a41ec452f88a2))) (q (q (w 0xb4a299c40f0a63 0x23c13045078a0e 0x14de0d882ad0a6b 0x95a29cc30908e1) (w 0x37c24645078a0e 0xfa4220843e8a77 0x954282843c8a7b 0x95229fc23506a6)) (q (w 0xf3408d45418662 0x92406a82828a87 0x140e281845281ab 0xa5c0ca836d02ba) (w 0x14ac274454580ea 0x151e220845289d3 0xdba28dc0a30a35 0x740b745498622))))) (q (q (q (q (w 0xaac0ff81a903c6 0x7b400681b104c2 0x761a082410486 0x54c0d4c27d0685) (w 0x6dc0d8800d03da 0x146c00e825d04b6 0x6c404f8260803b 0x90c0f6800d055a)) (q (w 0x144a1a0c4e90482 0x9040f68513855a 0x78c0ff82608a97 0x90c0f684d50362) (w 0x9f41bf454d8482 0x96c0d881ed04f6 0x3213ec54d04ba 0x9f613e8099011a))) (q (q (w 0x12ca2a6c1430355 0x22400644b385d6 0x13e4227454f8126 0x15460a281aa89f3) (w 0xbdc01f81cb04f9 0x154e0da82ec84fb 0x152a1b2c3650685 0x47c00e84e90142)) (q (w 0xd5c0bb8109023a 0x13a60c881aa803b 0xc722a5c4390721 0x155617482ed0266) (w 0x6660cc819f0241 0x79c002854b0805 0x152e0a5815a833f 0xba22abc4390805)))) (q (q (q (w 0xd841a14317862e 0x68c090436182aa 0xe741cd419b8336 0x9440d682e88347) (w 0xe7621182cc8737 0x15661f08429082d 0x104c1d484210599 0x1fc129426584ca)) (q (w 0xd1c1aa455b8526 0x138627082d28abb 0xdaa2afc18b02b9 0x15860c581ab09f2) (w 0x9ac2acc55902e5 0xdaa2b1c0b10296 0xee22b2c18b062a 0x1dc23c43b9874a))) (q (q (w 0xdb419682528acf 0xe841d18453081e 0x122b4c3d507b2 0x94a2b5c3930722) (w 0x114c19883a1081a 0x15b62b4836d02ba 0xc3c18882e90979 0x15c60c5856c8adf)) (q (w 0x15ce1b4832f02e5 0xda22b8c07d0ae1 0xe941f1457583f2 0x2740a9800c87c7) (w 0x414090409d82d6 0x145603e851482d7 0xbb21d2c3a507b5 0x5721edc0e3035a)))))) (q (q (q (q (q (w 0x1f42b4c32f0ad2 0xa442b8c5710316 0xa442b884668aef 0x15ee1e5811a8af3) (w 0x482201c40303cd 0x5dc04e819d032e 0x65e27c836e813b 0x113c128832d06d9)) (q (w 0xdfa0cec39f0816 0x11441d9457d8566 0x1f40af457f87a6 0x159e03e85668b03) (w 0x5ba034c06902ad 0xc6417545838292 0x161e28283b28b0b 0xe2e1c6838b0009))) (q (q (w 0x9a21c6c2930599 0x1566058814b0ab2 0xda41b6812b0a31 0xadc15a81f1065e) (w 0x94416682d302e6 0x1024210844d07c2 0x104c20b83a90746 0x8d414880b104d2)) (q (w 0xb341ac857c8257 0xe8c227842706da 0x6ac1f383eb073e 0x3f40e0812a8747) (w 0x94c2c380be8257 0x105e12483428813 0x128c27bc34709ed 0x73c24a812b0af2)))) (q (q (q (w 0x2a4271458988ce 0x15ba2c5c0bf018a 0x113c12b8369035a 0x162c1d9839f0816) (w 0x46c1e583930722 0xa440a183a3031e 0xe7c159839c8747 0x94c205837f073b)) (q (w 0xa441d1832d06b2 0xbdc1a385890932 0x73c24a812b05ea 0x27408443a388ce) (w 0x16260d68250813b 0x12f4187832d0735 0x102c2a4836f06da 0x8dc2c4439b889e))) (q (q (w 0x15cc0fa81e70ade 0xc416682d30426 0xe841d383dd084a 0x30c1d883b50752) (w 0x10142718005015a 0xf341c983990722 0xe6c0c7811b0796 0xc6148840b089e)) (q (w 0x14109c0ad0185 0xf2c1c9839109c6 0xf9c2a6818f0236 0x1264018839f0766) (w 0x1dc23d809d020a 0xe8c036807100f6 0x70409585790946 0x119c17a803f01fa))))) (q (q (q (q (w 0xed2018c495039e 0x4ae1f4809d8882 0xc21c8c33102e5 0xd7c1bd40318702) (w 0xe66058848a8727 0xc61a3803106a9 0x12ba1d0c14b02e5 0xa1412d43a3839e)) (q (w 0x108405f82d300da 0x87c0f143a78762 0xd1c0e5801c876b 0x9a200ec2f5007e) (w 0x6f417643918722 0xf742098390837b 0x4ae09580c28723 0x7424443cb8356))) (q (q (w 0x113c1b4401d8062 0x38c25943cd873e 0xdac0ad830f0622 0xea40c583d1089a) (w 0x1564058832d0722 0x62c1b543dd8296 0x14041ee84b88817 0x12840e080fd05ea)) (q (w 0xe8c2338031003a 0xfc1a040318062 0x574197836c8683 0xe7c1e9844f0747) (w 0x15141ac837e873f 0xf741ce83d287bb 0xa5c03a818b02ba 0xeee22383ba873b)))) (q (q (q (w 0xf4e01881cb0681 0x11341d382c906d9 0x8cc19683910752 0x7042ac85630162) (w 0xb240e7847a8593 0x62c233803101fa 0xbdc1a3839d07a6 0x572164c4670296)) (q (w 0xe7605f83b70a62 0xb2628082c90929 0xe9e13584ff05a1 0x129c188819106dd) (w 0x10c10f81e3036a 0xec421080c305a6 0x11e422c8297089a 0x12b405883410722))) (q (q (w 0x70407e82c90946 0x72c00e850108ce 0xe8a00ec031039e 0x1252018c45507b2) (w 0x5ec1ab40fd8a02 0x103c21480308593 0xd062ad807f0063 0xe461b783290355)) (q (w 0xaec0f384fb0839 0x6b42068251046e 0x14422981e30882 0x89411384610722) (w 0xb34169821f041e 0x11441f384230522 0xaee148818b0736 0x3420bfc17f034d))))))) (q (q (q (q (q (q (w 0xe460bd80d180aa 0x9fc23b854f01b1 0x7b41b1837f04f6 0x4ec0d3805d045a) (w 0x14408e811f0272 0x1761c8810880a3 0x174036803104a5 0xfc1a381cb00a2)) (q (w 0x5641b3801d05ee 0xa441a080fd0522 0x11da01fc23501fa 0x7401f80dd0682) (w 0xaec11a80fd0522 0x3f40c582f5003a 0xb4c113845e807f 0x992028c291084e))) (q (q (w 0x11541b683590afa 0x62c01f80510852 0x8d414882f70382 0xbd400e80fd0576) (w 0xd1c13e403f868e 0xfe01f8489003a 0xfa028c34706ad 0x5e41ab403f839e)) (q (w 0x3660bc848680bb 0xd1c1ab803f003a 0x15741c2848d003b 0x3f61c2848c807f) (w 0x151c1b7413b8aba 0xa6c277417987aa 0x99614d8252834f 0x9f61a382dd05fd)))) (q (q (q (w 0x9fe12282bd04d9 0x10fa15dc433085d 0x10ea15ec36d0a8e 0x8d425f42f589b6) (w 0xdc17f42f7896a 0xd6619f81688683 0x121c8c34b05fd 0xb0413741a38346)) (q (w 0xb741a782fe8737 0xf4e0e981e08753 0x16a1eac3ef07d9 0x2e201cc0350072) (w 0x96a02dc0bb0016 0x1fc13240b9854e 0x79c2ab83f28177 0x8402b4265835e))) (q (q (w 0x15e0c080688043 0x12034c3970009 0xe540024181871e 0x1861d58060800b) (w 0x46a1c7c3c70235 0x10040f3411b8792 0xe5e20281e6872b 0xb6a0f3c40703cd)) (q (w 0x10dc19942db885a 0xd76225835c8667 0xcca030c45100c1 0x10a41db433388a2) (w 0xede22383c08757 0x6021c7c447071d 0x112408d41818892 0xe5622483948237))))) (q (q (q (q (w 0xfca1dfc439077d 0x10e41fc43c18872 0xf2621883fa878f 0xfd2002c4310009) (w 0x107c1fe43dd883e 0x1a620f806887db 0x321cbc41f072d 0x98412183ef836e)) (q (w 0x2ea1f9c2a704b6 0xc603f829b0062 0x2ee0c4818b0905 0xf9a1fac1b503c5) (w 0x62414d81ab073e 0x4d41b943f980fe 0xcec18dc31b06e7 0x96c130833b840a))) (q (q (w 0xff615383fb89d6 0x1332200c309094d 0x64423c44058612 0xc6c1b844078316) (w 0xd7c12c82050637 0xd4a102c2a709da 0x8dc0cf440d8a7a 0x161c12b419f8472)) (q (w 0x14142a0815c8473 0x15a42b6440f8a5e 0x107e1af837c8827 0x79a212c0a90ad5) (w 0x7b2213c221044a 0x141d744298586 0xebe0e484d8800b 0x5ca216c2ab0a1d)))) (q (q (q (w 0x89416940ff81fe 0x10960568424885f 0x9b2218c29105a5 0xdba219c34f039e) (w 0x140434125824a 0x21e1dc8444800b 0x84a21bc1cf05f1 0x49c0924213808a)) (q (w 0x49e11f850c824b 0x10e612e82030561 0x5c60f881f502e1 0x94209fc13f0a85) (w 0x8fc2194237846e 0x10fe14882cc8867 0x7b2220c2970599 0xc2c24741c98392))) (q (q (w 0x112618584ca888f 0xda2225c23f09e1 0x6b41da444d86b6 0xc540cb81aa876b) (w 0x4f40844197831e 0x8c2084c2ff05f2 0x76209ec1e10a5a 0x76200fc1e1003e)) (q (w 0x24412e4231837e 0x6160c2836e889f 0xb4a228c03303b5 0x4040b944538a2e) (w 0x150c2bd8069084a 0x1096161826c8203 0xbea22ac43d06a5 0xfe1a282f9007e)))))) (q (q (q (q (q (w 0x99a1a0c0350681 0x126a22cc2cd09fe 0xfc40d7445f8612 0x13841b743f18716) (w 0xbe400e82fa8937 0x128e16e82ea803b 0x9ca253c2dd05d1 0xb7400e44b3847e)) (q (w 0x73c0ec44b9868e 0x138611f825889b3 0x962271c345083d 0x8ec22c44fb836a) (w 0x6aa27fc289056a 0x94a092c18f024a 0x9a213cc27704f2 0xbd41a9450f8162))) (q (q (w 0x145e16e834285eb 0x96a298c14b02b9 0x2fa011c2590046 0x141412842398472) (w 0x27c0db82608a7b 0xbd617a82688a83 0xd2c19081cb05f1 0x10da2a2c2dd05f3)) (q (w 0x10f221bc2dd069e 0x97229ec3530a7a 0x1fc0ae4547836a 0x33e02a80ce8a93) (w 0x77a286c34f0a19 0x7c118454f839e 0x155e16e85528463 0xd522acc1b505dd)))) (q (q (q (w 0x9c22b1c381068a 0xe0427145698692 0x96c101825c89c7 0x10e621c825a8407) (w 0xd522b6c1cf0a59 0x9c21aac345070a 0xd2411f826d007a 0x85c12281ec807b)) (q (w 0x784296827304de 0xd601a803b0692 0x154a137c23f0859 0x74c0ef4271866a) (w 0xb74083839084e7 0x52c199439183a6 0x15be22183528667 0x96a2b9c1b504c1))) (q (q (w 0x10340d545798486 0x15f609b831c881b 0xbb22c3c2430a8d 0x1540f0458985ba) (w 0x16360c5836e8b17 0xbfa2c7c2470a19 0x73c1a48109006a 0xbba2c8c2dd006b)) (q (w 0x41c08b459381c6 0x165e0da84e08b2b 0xbb22ccc08d0b0d 0x78a2cdc2dd01e6) (w 0x22c0b6459d80aa 0x5440b4408b81e2 0x8d417a415181e2 0x7ec13b81e682d3))))) (q (q (q (q (w 0x49e1a7812682db 0x68a012c02501f1 0x6720fdc0730102 0x8ac0f6419d8522) (w 0x58c0ab42298452 0x914212415780ca 0x3fc0754163869a 0x15ec03483bf016a)) (q (w 0xbc134422b8a86 0x10ec1f184db02e6 0x71a17ac0b5088a 0x21c062420d841a) (w 0xeac2b7408786a6 0xea60e783a8877f 0x154a212c23f0a8d 0xa442774553867a))) (q (q (w 0x97e0da825e89df 0x15be08381d305fd 0xba22cfc20103c5 0xa3c21745a18402) (w 0x70410f81d88b47 0x148c0ad45a5835a 0x33602a80cc8a47 0x104a2d3c1c103bd)) (q (w 0x2dc2c745a98522 0x82e105857c816f 0x722b4c23f0ad1 0xd1c28b401d868e) (w 0x22e0ba808a8a2f 0xc2102c3830409 0x5040cb4031832a 0xbf419a8300832f)))) (q (q (q (w 0x22e0a9808a85fb 0x79a0b8c29902e1 0x302147c287051e 0x107415c43018162) (w 0x96a1cac3950573 0x53c0b9441d8a36 0x15d4128414f8166 0x15d626f85050532)) (q (w 0x20e1c583ad0105 0xdde1bb83750685 0x2c405980b50105 0xaf615e83528107) (w 0x9fe1a781cf04fd 0xb321ffc3ff038d 0x40a0f9c2d103e6 0x12fa2bec069078a))) (q (q (w 0x6aa2c7c4bd0aae 0x4d406d413f827e 0x47c0d24137826e 0x1fc1d1411d823a) (w 0x69626f852f0536 0x71a1d1c1890a91 0x3021e3c403078e 0xc5428c454980fa)) (q (w 0xffe0d183fe8b57 0x16b60b983310a1d 0x96175802505d1 0xd5a2d7c18b0819) (w 0x8d412845b1868a 0x40603781008b67 0x8da2dac0a9017d 0xa2421345b7851a)))))))) (q (q (q (q (q (q (q (w 0x68a2dcc2cd05a2 0x14fa2ddc0ab015e 0xac2d645bd835a 0x15d22d6c0b1005a) (w 0x2042b54575846a 0x68c0e282688ad7 0x11406145bf8b76 0xd6c15e45c1815e)) (q (w 0x4c1f845c3851a 0x84400982648b8b 0x3122e3c2690182 0x9e42e345c98026) (w 0x94c12a81f701de 0x60415c45c7846a 0xb406141818422 0x172e03e84868573))) (q (q (w 0x173614c828d0805 0x94c12a81f707e1 0xbd60a582f48b9f 0x6140b741fb83f6) (w 0xbb4177833f061e 0xcfe2e58466830b 0x56a0fdc23503f5 0x61c2a145cb865e)) (q (w 0x174e06f80d08ba3 0x1296237807d0949 0x11a22eac5cb06d9 0x11a62b3846500fe) (w 0x159e05385a704d1 0x34229dc53b08ed 0x3c42c445a782ea 0xe0c0cd84fc8baf)))) (q (q (q (w 0xcfe0ac833e8337 0x117227ec0190b9d 0x6aa22ec0df01c2 0xee427245d98246) (w 0x4a407545db888a 0x25604a85d28bbb 0x174e233807708ed 0x4822efc0ed0b09)) (q (w 0x6640a883590b0a 0x15408b81190272 0xf5421a411781e2 0x4e601783fe8233) (w 0x30a0a8c04b0b29 0x70c1d341998b5a 0x16aa0e1c2b70442 0x16b406043598626))) (q (q (w 0x9440d68184874f 0x78c10a81d4830b 0x84409c41d583be 0x8d413480ef02e6) (w 0x156c29983a28273 0x140c2c644358296 0x173c00c82548a07 0x14ce297850502be)) (q (w 0xa1c06983bb0779 0x2cc030818701d6 0x5740af82530002 0x52c29785050a66) (w 0x66a030c235086a 0x13f40b040d38552 0x3ae2978505081e 0x66e07181ad0b11))))) (q (q (q (q (w 0x34e25280d308d1 0xd7c1bd821d083d 0x6e407b82ec8553 0xeee186845e86f7) (w 0xbea207c3090989 0xc3424e42fb8646 0x10d60dc859a883f 0x11141f883b90b91)) (q (w 0x81a22fc3530a7e 0x14fa234c5150bba 0xd4a24ec52505ca 0xc1426544a58bb6) (w 0x14fc0cd852489fb 0x4840b582fa8337 0x6cc18b416b8696 0x9409682ea85f7))) (q (q (w 0xc5e18384c6825b 0x1212192c3250725 0x80418d4393888e 0xaa615483248637) (w 0x92a18dc31b06e1 0x252035c06b0502 0x5d408b409582ea 0x31e0638566822f)) (q (w 0x692125c02d0b89 0xe1c2ae41a5832a 0xc962b184928503 0xdc616e8321007d) (w 0x662154c11d0551 0xfa426e84db013a 0x1dc240419987ca 0x47c0b5407788e6)))) (q (q (q (w 0x2ae055845e823f 0x5821c3c30d0909 0x1fc0c4853f07b6 0x6261a98445074a) (w 0xc921edc1d30019 0xc2427e445f870e 0x1456252853889fb 0x127421e82f500c1)) (q (w 0x11fa030c23506a6 0xc24247449d8612 0x3322adc3250a67 0x136c09c853b014e) (w 0xb1c222843b07c6 0x171c05780aa8a77 0x136c22283b908e6 0x141412981f70876))) (q (q (w 0x14fc11a8353087a 0x159e18284a88157 0xc922c2c305098d 0x8da0cdc55b0336) (w 0xd740f28287035e 0x7b211bc2db0666 0xe440068155082e 0x5ac21a82fb05f2)) (q (w 0xb742ef835f0696 0xcca0b5c55b08be 0x794176835d05b2 0x56c0d683f101c6) (w 0x134414785d104a2 0xb840a58505046a 0x184039808100d2 0x2040fd83f7046e)))))) (q (q (q (q (q (w 0x11141d282e100c2 0xbd426d843d0a0a 0x161411a83530876 0xc941b3816b0ace) (w 0x1862ad845f0216 0x34a0b5c14b0a75 0x1cc040816b023e 0xb1c0c4819b00da)) (q (w 0x177c178835300c2 0xc942ad845f05ba 0xf742a140d3890e 0x640c381f7035e) (w 0x14fc292853104a6 0x10f42828445074a 0x11ca00cc23506a6 0x1cc04083050a76))) (q (q (w 0xe8c00c806d00fa 0xe9406985670296 0xb8422f8353088a 0x6619280610ab6) (w 0x6419285bd0bad 0x2aa030c45f0ab6 0xc940308305022e 0x117c2ad801905c2)) (q (w 0x5bc0d085d28157 0x2c403d81390292 0x136c07882f100e2 0xd4c22283e30876) (w 0x117c2ad801900da 0x45c233832500c2 0x18600c855b08be 0x1ec0d085830271)))) (q (q (q (w 0x11cc03b80710162 0x11141f180f1060a 0x1b41a9843b09b6 0x117c2ad80190156) (w 0x117c08b832500c2 0x7b200cc0190ab6 0x2fa030c2a10556 0xdcc276407789a6)) (q (w 0x3cc0de40ab86be 0x6342a140d385ba 0x46e08d83c2822f 0x14c42d681290206) (w 0xe9426d81730602 0x111421d83e30772 0x2c40a5852506a6 0x4a61408492823f))) (q (q (w 0x5260c385d902c1 0x106a0b5c4a50925 0xbc14e820d0792 0x7cc168823b09ea) (w 0xacc133826b059a 0x4a40b5848d09c6 0x137426d842b02e6 0xecc1d883b90a5e)) (q (w 0xbc400c836709ca 0x4a60a584a50162 0x129409485630955 0x15cc1fe412988ce) (w 0xcec275416b854e 0x61e157852904c2 0x12120c4c1450819 0x6ec0f6418d8286))))) (q (q (q (q (w 0xb601683fe8337 0x8aa0d0c24103d9 0xd5a072c0e701ca 0x52c07240e782fa) (w 0x11f41c1816a81cb 0xabc2b9818682d7 0x3540f641878706 0x79611985288377)) (q (w 0x1d40b581870919 0x64244812900da 0x61e2d6857c82d7 0xb20f9c07508ed) (w 0xb61338269056e 0xee417880c303ca 0xd4c21d84db088a 0x1bc03c806d0162))) (q (q (w 0x124c094816b03e6 0x5ae28080190912 0x97c17d82f90341 0x4a4036840105ba) (w 0x5ac25580190942 0x7b42a284008253 0x128409482a10556 0x14040b584ab0032)) (q (w 0x68611d82668253 0x7b20f2c12908cd 0x3fa0f9c1fd0432 0x90412c40b5816a) (w 0x15fc29840ff8542 0x1d41ce41fb817e 0x7ea0fec14b0162 0x26c1fd41fb8162)))) (q (q (q (w 0x51c089409b854e 0x47407d82a9020e 0xcdc00680e10196 0x25c04c808d0192) (w 0x14441fd820505ae 0xa9c1af831b0156 0x18c052408d8136 0x76c0e681ec8137)) (q (w 0x6ac0a085428157 0x32e02385ba8193 0x38615a828b0599 0x3ee1cb81170191) (w 0xbea089c1b50b39 0x17440644117867a 0x1bc0d1411d872e 0xfb41e2414780f2))) (q (q (w 0x8ae0f28472841b 0x16640da83db03bd 0x472069c0d300aa 0x7b415b82b503de) (w 0xf54285821505a2 0x110c10f81df01fe 0x15408981b5088a 0xe1c25484fd06a6)) (q (w 0xe1c0698532823b 0x476182822b023a 0x136c0b981870185 0x111421d83e30772) (w 0x47c1a9807900de 0x12a408fc0b10296 0x47405e8129060a 0x11ca08ec3870216))))))) (q (q (q (q (q (q (w 0xc142484129860a 0x14cc0788557030f 0x10b208ec11d070e 0x77c10a81ed022e) (w 0x6d402a811301fe 0x8ae1828480822f 0x155c06980f103c9 0x78c01b81d881a7)) (q (w 0x8de182841e8467 0x71605781c504d5 0x78a11dc55309f5 0xe0c046425f8452) (w 0x34025825e811b 0x8ec07f824301e6 0xa9c27e81b509f6 0x47411b8305098e))) (q (q (w 0x47608e840e81ff 0x8ee19e83370add 0x81205cc0b907e6 0x244051800d0476) (w 0x2341dd40a38172 0x23608e80ff03ca 0x47404680a30775 0x34c1c3408d81fe)) (q (w 0x9b2046c08d01fe 0x153424240a38582 0x34e187840a8173 0xf8c1d280e502b5) (w 0xd5424640e58296 0x38c187855881ff 0x14bc26f815b06de 0x52c05d81ab07ce)))) (q (q (q (w 0x79614b8476823b 0x5ec0f2818d0239 0xe4c07f80d9092a 0xfe4244411d82f6) (w 0x5ec23b84850286 0x47624a811d01b2 0xcaa0c6c3350aa9 0x53407541198232)) (q (w 0x4c401240eb8662 0xd34051413185d6 0x31400982568147 0x141421583b900f6) (w 0x3c05f414d8846 0x4942bd400f8186 0xa4009819e83cb 0x2fc062825704a6))) (q (q (w 0xdb41ad83588053 0x34c177419f852e 0x5840ae80e3065e 0x62c29140d38316) (w 0x8ee1628428840b 0x1132135c0730ad5 0xd3c28442818512 0xa2e146836c850f)) (q (w 0x1a2147c18f0a85 0x172a14ec07100f6 0x3a62b2819301d2 0xaf20c9c3470211) (w 0xcb413442a1865e 0xaa62d08554854f 0x153204cc09904b9 0x1752155c36f09f2))))) (q (q (q (q (w 0xb4a15ec52f09be 0x15fc06142cd852a 0x1632168c0b10a96 0x90c22742d788ae) (w 0xc0610883c685b7 0x36a102c14b0409 0x34a06bc0d702fe 0x111421e83a509be)) (q (w 0x2660db809881a7 0x78a06dc2a304b5 0xc0c266404d809a 0xc6e18384ce82ff) (w 0x5c6148817108a5 0xb4a003c0070149 0xefc061407780ee 0xd2411f826c814b))) (q (q (w 0xcce26885188657 0x151c0da833d0aa9 0xcde00b8264866b 0x3219dc1b50a69) (w 0xf601e856900c6 0xdf2003c00b000d 0xf4293406386c6 0x11d21aec23f0046)) (q (w 0x16221afc49f02f6 0x43c08882ff03ae 0x6a21b9c34705ba 0x9241b241a98492) (w 0xbac09a816e86cb 0x6f400640f581ea 0x4d407b800c826b 0x4ae095854c81ef)))) (q (q (q (w 0x1a09ac19b05d1 0x90412e82590546 0x13602680f882df 0x4941b781f50a31) (w 0x71c10681028337 0x40e0818172838f 0x320e3c02f038d 0x8361c881f5886a)) (q (w 0x133a0a8c15103e9 0x92c0b441f5860a 0x7dc22283b90182 0xd4c21e850504a6) (w 0x992060c53f046a 0x30407780010422 0xd4c21d84db02d2 0x3062de80d28003))) (q (q (w 0xd4a069c1f907e1 0xc3c2c940c18182 0x6b4127858d057a 0x35a0fcc18b09be) (w 0x35a09bc20b026e 0xbd40c040218042 0x159c06bc0730102 0x10ec26d80ef046a)) (q (w 0x92e07684a28303 0x60412580d70801 0x9dc11781370042 0x14fc128858b050a) (w 0x5a407781ad0382 0x34406680a7018e 0x10f42828235058e 0x641a9843b09b6)))))) (q (q (q (q (q (w 0x7d2010c387012a 0x74c2b384fd0182 0x14fc00681ad03be 0x8403680890126) (w 0xe1c02a8019012a 0x159c03685a68043 0x8ac0fa8031034e 0xd4c21e8505046a)) (q (w 0x22601083870032 0x34406681ad018d 0x69c14d806d04a2 0x136c21e8505046a) (w 0x24e1c383530876 0x22c1bd85950019 0x11e404ac17501e2 0x12b2063c2dd00aa))) (q (q (w 0x640638093012a 0xb74010838700aa 0x1fc29840958112 0x4e203fc4830176) (w 0x20406680a70296 0x1fc060806d00e6 0x11141d283e3012a 0x641a9843b09b6)) (q (w 0x2241788021070e 0x1014049849c8113 0x8600c80210112 0x29c0678175090d) (w 0x6b40ef81c104d2 0x69c14d806d04a2 0x10f42828235034a 0x1541a9843b09b6)))) (q (q (q (w 0x2ec0c44089870e 0x8ac24e80c708ba 0x22c0a8409381be 0x1fc256817501e2) (w 0x24c044840503ea 0x11141d2802101be 0x861c3801906a6 0x30203fc0190929)) (q (w 0x226010807f067e 0xb9407580af0001 0x5840ae853f03ee 0x62c03e85710b86) (w 0x11141d280890a72 0x8403f8353087a 0x22e01085148113 0x1ec03882b907fd))) (q (q (w 0x3bc108808b0127 0x13f417880b102d2 0x136c22283b90a72 0x22e01083530876) (w 0x11141dc80930bb5 0x10ec26d80ef0422 0x24e0b482f106a6 0x84414c828d0729)) (q (w 0x141411a806d030a 0x3bc0b4843d09be 0x3c41a9843b09b6 0x9e40fb8000812b) (w 0x159c04a853f04a6 0x8d416380ef0126 0x10ec26d843d0a0a 0x2241c3807f06a6))))) (q (q (q (q (w 0x6058808b05c2 0x6000802108cd 0x86128833704a5 0x2261ad827706d9) (w 0xb9a045c0b108b1 0x65427940938622 0x2be0dc82ec812b 0xb7413082090aa9)) (q (w 0x31e04785788183 0x2c4287830104cd 0x33e1798138819b 0x139414e828f027d) (w 0x3461dc83d50b82 0x35e00c808d0969 0x37e120829f09f5 0x53c0b482f3038d))) (q (q (w 0x13dc24340b38166 0x2fc06580c481d7 0x79c21382cc818b 0x32e2dc82b7056a) (w 0x4de1888281084d 0x150a09cc0b10331 0x804177413f853a 0x6cc29681d90222)) (q (w 0x5860b181ec82a3 0x155409982010099 0x16ca026c589094e 0x15c1a141758522) (w 0x66c169418180d6 0x62618184bc830b 0x9d20ccc09f09cd 0x1f42d4409f813e)))) (q (q (q (w 0xb0c06a851c8337 0x83c16940d586c6 0x65414b82a0834b 0x69e1a98521012a) (w 0x706235800108d9 0x12fa00dc01b0019 0x30425340d781ae 0x1442ab81b502ce)) (q (w 0x46608c81aa8183 0x145a0b3c36503d9 0x920e3c3630492 0xd542644025863a) (w 0x1504063800c83ef 0x8be1f781de818f 0xf3a125c15902f9 0x68c065424f831e))) (q (q (w 0x9de19e850c84eb 0x136c1d583a70199 0xf6414c828d09ba 0x1f4103857107a2) (w 0x12540c582350162 0x52c2af42078032 0x64277849484f3 0x68615a81a08503)) (q (w 0x48c146c3cf0195 0x142c1f2815b0356 0xf7c1f084dd0a5e 0x5b41b6415b8316) (w 0x136c15383cf0816 0xec409182b709be 0xb441e584d70766 0x15f4015802f0186))))))))) (q (q (q (q (q (q (q (q (w 0x2c40c5815b02e6 0x125403c806f0296 0x5640b582f10216 0x5ac24a402f817a) (w 0x14bc13c80bd02b2 0x2c401780bf0766 0x126a075c0eb005f 0x7cc0f0415b8626)) (q (w 0x119a0b5c1df05fa 0x12120b6c05102f6 0x17402641f38616 0x36a026c2dd068e) (w 0x4bc09640db8482 0x1741058130825b 0xf4a097c2dd068e 0x37401c41318682))) (q (q (w 0xd040e9827d027a 0x2e201cc2dd068e 0xf9c05c40dd87aa 0xc3c17580e3057a) (w 0xa1406e84570b1a 0x4b401c800d0376 0x1340d981b9004a 0xdc41bc83750316)) (q (w 0x4bc02e811d090e 0x5b41a3855d00a2 0xb742338367058e 0x96247813b0972) (w 0xe61d2829705ad 0x96012816d03e5 0xd2026c2910911 0x158c24a405d84ee)))) (q (q (q (w 0x78a012c0250173 0x169421840dd845a 0x136c21582510a1e 0xecc1d883b90a0a) (w 0x10c2096c2350522 0x14142108251076a 0x10c016841509b6 0x1ec038812d0186)) (q (w 0xbc414882350812 0x332016c0250162 0x8f41f2829509b6 0xc540d1854d0556) (w 0x13fc14680cb031e 0x1c602280470162 0x2fc002810d029d 0xf541f183b909d2))) (q (q (w 0x11c02280710856 0xa32022c1430162 0x4ac1dc818f0856 0xb424b80450186) (w 0x13dc01282f10162 0x5940c1402d890e 0x3d40d981210b12 0x71c035806703da)) (q (w 0xb741bb832306ea 0x340c9821b02a6 0x141a022c2dd06f6 0x87c0d68197027e) (w 0x74c1a0813103be 0xb7425c8045004e 0x12bc24c84470522 0x157427b8025005a))))) (q (q (q (q (w 0x158c24a834706ae 0x8a400f4027890e 0x157401380fc803f 0x58c2b681ec804f) (w 0xee40618043075e 0x127c24b843f0856 0x16442b18025088e 0x9b4159805d014e)) (q (w 0x73c27b8035067a 0x121c01380ff068e 0x74c1a081de804f 0xe040608392805b) (w 0x121c013855d09ee 0xcc01d816a804f 0x78410c8160806b 0x164421b815106e6))) (q (q (w 0x8e201dc051039e 0xbc257404380fa 0xa141cc80430962 0x6d412481810506) (w 0xd1c2aa81ed035a 0xdd417c803b0ac6 0x83416e803f06f2 0x9c0ac855d02fa)) (q (w 0xee01280bd00a2 0xec0d9859f094d 0x9405e817d06e6 0xee028802702b2) (w 0x122a021c15502cd 0x4240b1848d005e 0x2c1a38025004e 0xc440bc80948017)))) (q (q (q (w 0x12f423d8045880e 0x11f2023c1590986 0x3ac0fb84c5008a 0xa0c06d8285008e) (w 0xddc1bc805700ca 0x2f40be803f06ea 0x94013814b02b2 0x9241a383570ac6)) (q (w 0x15e04780da808b 0x6fc00581cf0089 0x7b4004855d0076 0x9740ab81a88013) (w 0x9241a3835704b2 0x12c410384ba8017 0x1762bb84ae808b 0x9c0128495005e))) (q (q (w 0x43c2a740678ac6 0x19c022406b850e 0xbc40be806b00cf 0x9c0ac8025017a) (w 0x7b402180090016 0x19a004c34706ae 0x2e013802505e2 0x7b400581cf02c5)) (q (w 0xd5c013815902fa 0x10e01280bd068e 0x19e02380eb0919 0x158c01280270296) (w 0x90412c809f050a 0x74c00681ed036e 0x5f4004803b039e 0xd1c1ab802702b2)))))) (q (q (q (q (q (w 0x1ae0218025017a 0xbfc083810f045d 0x240be804300d6 0x9c0ac8025017a) (w 0x2617c834706ae 0x9c021c05d0975 0x1762b18495004a 0xbc402280eb02f9)) (q (w 0x940138159017a 0x17602e834706ae 0x9b4118821702c1 0xec1a3805d039e) (w 0x5f2035c009067a 0x85c17e81e1021e 0x9c0ac80bd043a 0x73c1368357004a))) (q (q (w 0xcf40e78161068e 0xa14151806680e3 0x158c01280270296 0x27e04984bc80cf) (w 0x27c07580930989 0x1b40af83d70576 0x454071806704b6 0x784020813d00b2)) (q (w 0x52c0be81070096 0xd1c1ab82d9067a 0x6b40e9803b00e2 0x1ac01280bd02de) (w 0x24013815903da 0xc4428180948083 0x11c07584c508fa 0x2f402d8040808f)))) (q (q (q (w 0x1060048071004a 0x94013814b008d 0xa5c23d40478ac6 0x15c2468047005e) (w 0x5f40338023001a 0x9c0ac8025017a 0x7b4020834706ae 0x240358071067a)) (q (w 0x85c1bf40238076 0xc8417e810f03c2 0x9c0ac80bd02fa 0xd1c1ab8339004a) (w 0x8e00480230396 0x7dc261802f02f9 0x241ab80710046 0x56401280bd068e))) (q (q (w 0x1362004c563004e 0x8e0d884e103fe 0x106143810f0ad9 0x90c101806506ed) (w 0x742ae804f001a 0x10400581b1005a 0xb61a3800900a2 0x62c0a283110231)) (q (w 0x87c116802f08c2 0x2c0d8802d03c6 0x9c00e831f0082 0x14405c8009004a) (w 0xa1415680468017 0x6c4011801d84b2 0x8e05c80090076 0x9b4087837905f9))))) (q (q (q (q (w 0x174016c1cf0ada 0x241a3833d0046 0x12f2011c55d00a2 0x8c020800b005e) (w 0xec013802500a2 0x14c06e400b8012 0x137c07485188047 0xf9c1ad82230a5e)) (q (w 0x5142a885610232 0xbe013818b0622 0x118c017831f007d 0xbc402281b10046) (w 0x2e400481ef004e 0x94005803b098a 0x2c02080508017 0xb4004400b8012))) (q (q (w 0xd1c1ab855d067a 0x6c400e40238016 0x2c19e802300ba 0x2605c80090076) (w 0x24013815901cd 0xd541a38025017a 0x2e0c484be8013 0x121a00ec30308e1)) (q (w 0x37c12f402382ee 0xabc2a04025836a 0xd1415f8062804f 0x88415b82ca805b) (w 0xda41718020805f 0x8d426f85050aea 0xcbc06781728043 0x2cc0b480170042)))) (q (q (q (w 0xf8c14881750502 0x136c21e8505088a 0x121a010c3530876 0xcc4199403b8142) (w 0xfac0ae81490512 0xeac297839f09b6 0xfe0c583b30762 0xe7a020c18b0825)) (q (w 0xfe1d9803f052a 0x121a022c22502b5 0x244243404782a6 0x15e078848680a3) (w 0x121a02cc15901f1 0x112c243405b89e2 0x19620e848680bb 0x26a033c51b090d))) (q (q (w 0xb6c243406b82b2 0x24607b848680e3 0x1602003c159000d 0x4c00882550662) (w 0x12dc00484b48027 0x26e16e80ae8127 0x12fa04fc3070931 0x151a00cc0930032)) (q (w 0xdc0338091067a 0xde03881d903c6 0xd3c136833d05f1 0xa540224091839e) (w 0x24e11f83ae808b 0x15cc12180070035 0x139a00dc4fb004a 0x114425940258a82))))))) (q (q (q (q (q (q (w 0x2404f84be8143 0xb24260409f8982 0x12fa053c4c1068a 0x27a057c009060e) (w 0x7e40ce409f814e 0x29e14880410316 0xfd204bc0970a8d 0xac2059c59909aa)) (q (w 0xa5c1cf40c183fe 0x8540f640c3832a 0x6d417481df0402 0x166426a8241067a) (w 0x8a405540b38166 0x13ec0da80df054a 0x2642cc800d0092 0xe2403140ab8166))) (q (q (w 0x3040c6827b00c7 0x8dc08b811303fe 0x2ac024827306a2 0x13ec04c8599001a) (w 0x3360da80b3012e 0x18a067c11d0925 0x63413d80cf06ae 0x2ac10a806103da)) (q (w 0x7fc06681b5012e 0x1240ef80b309f6 0x2cc04c8599001a 0x3402481e3036a) (w 0x2cc04c81b50b32 0x18e0e981dc8093 0x161a04bc19503f9 0x144006408f811e)))) (q (q (q (w 0xda028c42500ba 0x2660da80df0452 0x32c06285c1028d 0x2ce11482d48157) (w 0x992062c0a708a9 0x94412981f100f6 0x95c0f88028819b 0x3bc15b80208053)) (q (w 0xa0421d84db0106 0x1fc1a9843d0a0a 0x17c08d81028043 0xa2a001c14b0006) (w 0x2b41c5405f86b6 0xac08140a98152 0xedc05483a10a92 0xee41d28469077a))) (q (q (w 0xae1a9844507c6 0xd4c19683cd0879 0x73c05140a98a7a 0xae0a5802a8147) (w 0x137c22283d50309 0x2b6221850b087a 0x1fa02bc0570909 0xa5c1b740cf82ea)) (q (w 0x2dc00640dd832a 0x38e29681ec816f 0x62016c3850059 0xb14048401981ae) (w 0x4e03d80128123 0x1212073c17b0909 0x154242405380a6 0x12e025848480ab))))) (q (q (q (q (w 0x1212074c1050909 0x3b424240eb820e 0x3be079848481db 0x1212027c04f0909) (w 0x8c24240f18222 0x16608580588047 0xfa079c10b0495 0x4cc02c403f8316)) (q (w 0xd5a02cc2e905da 0x3de1a480f581ce 0x2b207cc05503bd 0x83c21e84df0112) (w 0x226221850b05a6 0x11aa056c2910b19 0x3207ec475011a 0x150207fc05d00e2))) (q (q (w 0x36c0f641038a56 0x35206dc03b0a26 0x24c08181630546 0x2440b180e281ab) (w 0x15426381cf0123 0x32071c30d060a 0x3d2082c04f0096 0x3bc0de40f5868a)) (q (w 0x3040ed410785ba 0x7b413781b104b2 0x426049823f02c6 0x10e40e782df0351) (w 0x19c0288061008e 0x4240e880650a3a 0x24c11f834d00b6 0x6c40eb8160808f)))) (q (q (q (w 0xcc259405b8126 0x16c07f803383a2 0xd5a023c34d008e 0xc1c011405b8046) (w 0x16619e805880c3 0x99a032c30701e9 0x96207fc2690422 0xbaa02cc1b500b2)) (q (w 0x16da076c31901da 0xdba03dc07b035e 0x173402f84030626 0x42603f848a80bf) (w 0x2da085c2fb02c1 0x3ac0e780f90372 0x42c23a40b78752 0x26a07cc46f018a))) (q (q (w 0x9141b0800d01de 0xbec07681ed0242 0xea407480eb05ba 0xac00880868137) (w 0x2dc07c807d0a4a 0xbc417082dd05f2 0x1540484011839e 0x4429c8055839e)) (q (w 0x4c184802a8023 0x10f404383a50a0a 0x4403e8353088a 0x422008c18705e2) (w 0x4e008848d018a 0xbd4039808101a5 0x8d414080cf015a 0x137c28284bd00fe)))))) (q (q (q (q (q (w 0x4c1a98309087a 0x32008c011091a 0xe6c00f8247006a 0x4e13f81cf0146) (w 0x4c000c0010915 0x26a008c011030e 0x7e1a582dd05f2 0xbb418781ad0151)) (q (w 0xae16e805705d6 0xa4c1c681a501f5 0x7c299407d8b46 0x1ea00fc495030e) (w 0xa428c83c1026e 0x49411081e5079e 0xf5429c843102e2 0x142c28284450772))) (q (q (w 0xd4c21e84df0886 0x61c01580550522 0x123400f82910022 0x82014c109003f) (w 0x1f2010c0830342 0xa0400b802101c2 0x142c18484bd019e 0x110c1ea850509b6)) (q (w 0xd4c222843d0876 0x61c01482910056 0x46246801f0022 0x4e0088013030d) (w 0x600980010021 0x54042838f0759 0x424440038006 0xa542174001861a)))) (q (q (q (w 0x1a414e85b48023 0x165c295822a8027 0x5e0fa84fd034e 0x64422082970111) (w 0x61a00fc4430a16 0x722010c0010866 0x40c06a851d0a6e 0xc13c40298126)) (q (w 0xe941f18205003e 0x8142d78123088a 0x9bc23a400386a6 0xb0c0f6800100aa) (w 0xbc40018021058a 0xc34000824d030e 0x147406080a08007 0x1c412c803b00ce))) (q (q (w 0x17413781b10406 0x8fc1a680030057 0xb0c0f682c10002 0x1aa001c021058a) (w 0x13c0ff825b004a 0x49c0ef81d9006a 0x960d8823f039e 0x7b4000826f002e)) (q (w 0x2f401082c50586 0xd34015830d0006 0x7b41608001047e 0xe01082c50586) (w 0x7b42c280e30049 0xb0400182c50586 0xe18680010042 0xb1400180db008d))))) (q (q (q (q (w 0xe00080210582 0x8ea00bc05308b5 0xd7427080218362 0x540804025850a) (w 0x6ac2a582790282 0x62c1ea83e3074a 0x9402640158296 0x9619284950926)) (q (w 0x2ca015c3070921 0xb61c2802d0582 0xc5a012c0250919 0x3cc28f40358012) (w 0xa1401680248077 0xa4425a40258926 0x15c4264402d899e 0xe404a40478962))) (q (q (w 0xcac01082588073 0xf2010c0290a56 0xb3c17782b301de 0x6ac2c68329061e) (w 0xe941f3842308ae 0x2ec05c8279073e 0x6d42cb806d0a56 0xa60498563084a)) (q (w 0x8611f80930041 0x115c0d583270b19 0x9e41cf83a507ce 0x11fc1818480807b) (w 0xa405c803d00ea 0x158c01080bb0012 0x861aa848d08ce 0x158c24a85770911)))) (q (q (q (w 0x158c1aa80470042 0x124c01284670042 0xc6a010c4930076 0xc1c25a40258012) (w 0x2401580f68053 0x133a010c4930042 0x2fa015c4b50aee 0x115c02f403b807e)) (q (w 0x7540038546807b 0xbbc17480f1067a 0x12f41ab81b501e6 0xd14257830f0622) (w 0x240a5819b0072 0x130c0ca809f08da 0x1e24980210ac6 0xd142b1835f06ad))) (q (q (w 0xfe05c84928073 0xc1c23980490995 0x89c00b81e2808f 0x67c06e4017843e) (w 0xe941678457056e 0x65406182790846 0xcf409a404d852e 0x9840f481eb0412)) (q (w 0x13403683350a8e 0x741b381b5002e 0x241ab80e708e6 0x5c07a846a802f) (w 0xc200bc493068a 0x5e04b8017046a 0xfe40148009008d 0x5c00481430616)))))))) (q (q (q (q (q (q (w 0x124c003803f012e 0x16fc196836a800f 0x10ac22b80cb06b2 0x13fc03c806f0832) (w 0x120c05d803b002a 0x120405881c30ac6 0x19424040178012 0x5c24984650012)) (q (w 0x1c010847b0926 0x27c2364007891a 0x124c1aa8006802f 0x761aa8492800f) (w 0x133a014c5630985 0xaa2018c0090ac6 0x6d40f18259067a 0x31c025817f0077))) (q (q (w 0x1dc10f8232807f 0x6d419a806d0332 0xfc14282ad02fe 0xc419281f70162) (w 0x124c00380210052 0xc401c84928063 0x9c02c84488063 0x1c18382af0012)) (q (w 0x124a013c0310926 0x9e0188027004a 0x124c014807f0911 0x14aa013c0270042) (w 0xec0ef81d5039a 0x240da808f020a 0x32409c81468063 0x9d201cc18b03f6)))) (q (q (q (w 0x10ac03c806f038a 0x62c00a81fb0832 0x24010800a802b 0xe40f3400b8926) (w 0xad40c58045072e 0x124400ac015056e 0x2401080310016 0x9c1b380070926)) (q (w 0x2bc2494007891a 0x142c055400b8042 0x15341f483eb013a 0x1c013800b0316) (w 0x1e2498007006a 0x124c00380f508cd 0x124c07985b0800f 0x2c024848e8017))) (q (q (w 0x124c1aa80070616 0x5401584c6800f 0x84021800906ce 0x12342498027000e) (w 0x1e00384888017 0xbc072826b0079 0x52c1ef8423016a 0x132c0398081014e)) (q (w 0x11cc07a830b0082 0x56148818b0012 0x124c07a800b08cd 0x5c0038015060e) (w 0x124c010800b091a 0x133a003c01d004e 0xc261400b81ae 0x5e001848a802b))))) (q (q (q (q (w 0x36083833b0019 0x1a00bc017000d 0x1a00bc017023e 0x1a00bc017061a) (w 0x11b200bc017060a 0xe00b80070006 0xa94119800d0035 0x6d406f85550452)) (q (w 0x98c0e0808d05ba 0x14e400b80070006 0x11bc0948017000e 0x18a00dc017000e) (w 0x374232800d0096 0x1554154830f0412 0x137c16e81b505d2 0x1c00d8353087a))) (q (q (w 0x1a006c01706ce 0x400b800d0a72 0x5c0038129000e 0x3403f80fc801b) (w 0xc3400380170006 0x14cc0034003800e 0x1c00080030092 0xc142ab800a8007)) (q (w 0xc00a826300ae 0x12c0ef4007861a 0xc0da805103a2 0xb84182858e8017) (w 0x234005c00b00ae 0x1e1868003000e 0x77a006c00300b5 0x6d402881d10066)))) (q (q (q (w 0x124a00ac0030692 0xd140064007800e 0x1a00dc007002f 0xd5a00dc01b004a) (w 0x7602b802304e2 0x1e00385630035 0x119a00dc0030131 0xc00540218092)) (q (w 0xe5c12780c88017 0x1411e80ff0196 0x44052800f0b5a 0xf8c1ea801f017e) (w 0x110c28584450772 0xd4c21d84db0342 0x1c12680030162 0x6c24680210016))) (q (q (w 0x16249830d0926 0x74002400b802a 0x12fc007c3070006 0x2e00280090016) (w 0x1da008c01b098d 0x151c12c806d050a 0xdc10f82a9067a 0xc0038367036a)) (q (w 0x4400580210162 0x160028009001e 0x150a000c4930002 0x137c1098013024a) (w 0x108c0a683d50772 0x36423340078856 0x2e00085b10006 0x124400180610a3d)))))) (q (q (w 0x8c2d8400f8012 0xa2001c0030002 0xc1c001401180fe 0x10c420880cc8027) (w 0xadc006800701a2 0x2c427f808b068a 0x12fc17b8011005a 0x3c00984b50032)) (q (w 0x4004800505c2 0x400483170016 0x600083550006 0x111c00b84930a66) (w 0x2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2735175 : (runProg 5 (evenMask 217) (s2735175,get4 s2735175 0) p2735175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h16 h27 h28 h31 h32 h44 h52 h56 h58 h59 h64 h79 h100 h108 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u27 Z1554 27) 31) 32)
  have u23 := (R u32 (R u31 (R u27 Z1558 27) 31) 32)
  have u15 := (R u32 (R u31 (R u27 Z1559 27) 31) 32)
  have u63 := (R u32 (R u31 (R u27 Z1560 27) 31) 32)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u127 := (R (R (R Z3980 u15 15) u63 63) u79 79)
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u101 Z1934 101),Z3663,(R u1 Z5 1)⟩,⟨Z479,(R u101 Z2320 101),Z3954,Z479⟩,⟨(R u27 Z956 27),(R Z2645 u116 116),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u85 Z1490 85),(R u127 Z3291 127),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u56 Z2019 56),Z3758,(R u65 Z68 65)⟩,⟨Z504,Z2361,Z4039,Z504⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u127 Z2849 127),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1545,Z3333,Z1545,Z1545⟩⟩,⟨⟨Z139,(R u121 Z2096 121),Z3861,Z139⟩,⟨(R (R Z589 u28 28) u44 44),(R u127 Z2414 127),Z4130,(R (R Z589 u28 28) u44 44)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u121 Z2944 121),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z1765,Z3498,Z1765,Z1765⟩⟩,⟨⟨Z429,(R (R Z2169 u108 108) u122 122),Z3908,Z429⟩,⟨Z821,Z2541,Z821,Z821⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z3138 121),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z3578,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u101 Z1939 101),Z3707,(R u65 Z21 65)⟩,⟨Z486,Z2332,(R (R Z3970 u15 15) u79 79),Z486⟩,⟨(R (R Z983 u81 81) u91 91),(R u56 (R u52 Z2658 52) 56),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R u32 Z1512 32),(R (R Z3316 u96 96) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨(R u1 Z90 1),(R u100 Z2042 100),Z3763,(R u1 Z90 1)⟩,⟨(R u27 Z515 27),Z2371,Z4043,(R u27 Z515 27)⟩,⟨(R u21 Z1081 21),(R u56 Z2875 56),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R Z1550 u96 96),Z3341,(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩,⟨⟨(R u100 Z176 100),(R u121 Z2109 121),Z3868,(R u100 Z176 100)⟩,⟨Z602,Z2437,Z4139,Z602⟩,⟨Z1235,(R u121 Z3028 121),Z1235,Z1235⟩,⟨(R u100 Z1796 100),Z3519,(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2194 u44 44) u59 59),Z3923,(R u65 Z449 65)⟩,⟨Z901,(R (R Z2588 u116 116) u122 122),Z901,Z901⟩,⟨(R Z1336 u122 122),(R (R Z3179 u58 58) u64 64),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u101 Z1889 101),Z3616,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1969 37),Z3715,(R u1 Z38 1)⟩,⟨Z495,Z2341,(R (R Z3974 u15 15) u79 79),Z495⟩,⟨Z1029,(R u56 Z2764 56),Z1029,Z1029⟩,⟨(R u32 Z1516 32),Z3321,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z113,(R Z2061 u120 120),Z3823,Z113⟩,⟨(R u27 Z522 27),Z2379,Z4115,(R u27 Z522 27)⟩,⟨(R u85 Z1108 85),(R u57 Z2928 57),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u100 Z1749 100),Z3432,(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z2138 u44 44) u58 58),Z3875,(R u100 Z185 100)⟩,⟨(R Z617 u108 108),(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u121 Z1268 121),Z3052,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z1800 100),Z3563,(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩,⟨⟨Z463,(R Z2219 u108 108),Z3932,Z463⟩,⟨Z924,Z2594,Z924,Z924⟩,⟨(R Z1340 u122 122),(R Z3205 u122 122),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u37 Z1906 37),Z3632,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 Z1987 101),Z3724,(R u1 Z45 1)⟩,⟨Z500,Z2346,Z4024,Z500⟩,⟨(R Z1041 u116 116),Z2797,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1533,Z3326,Z1533,Z1533⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z2074 57),Z3854,(R u65 Z126 65)⟩,⟨(R (R Z561 u79 79) u91 91),(R (R Z2406 u15 15) u63 63),Z4122,(R (R Z561 u79 79) u91 91)⟩,⟨(R u85 Z1156 85),(R u121 Z2939 121),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u100 Z1754 100),Z3439,(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨Z389,(R (R Z2164 u108 108) u122 122),Z3881,Z389⟩,⟨Z720,Z2488,Z720,Z720⟩,⟨Z1288,Z3105,Z1288,Z1288⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z3569,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩⟩,⟨⟨Z473,(R u37 Z2287 37),Z3944,Z473⟩,⟨(R Z930 u81 81),(R Z2641 u116 116),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1436,(R u127 Z3245 127),Z1436,Z1436⟩,⟨(R u37 Z1911 37),Z3645,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u101 Z1936 101),Z3665,(R u1 Z9 1)⟩,⟨Z480,Z2325,Z3959,Z480⟩,⟨(R (R Z959 u17 17) u23 23),(R u56 (R u52 Z2648 52) 56),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R Z1496 u95 95),(R u127 Z3293 127),(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨(R u65 Z70 65),(R u56 Z2021 56),Z3759,(R u65 Z70 65)⟩,⟨Z505,Z2362,Z4040,Z505⟩,⟨(R u21 Z1077 21),(R u127 Z2850 127),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1546,Z3337,Z1546,Z1546⟩⟩,⟨⟨Z141,(R u121 Z2100 121),Z3863,Z141⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u127 Z2420 127),Z4131,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R u121 Z2945 121) u122 122),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z1782,Z3500,Z1782,Z1782⟩⟩,⟨⟨(R u65 Z434 65),Z2170,Z3909,(R u65 Z434 65)⟩,⟨Z883,(R u52 Z2553 52),Z883,Z883⟩,⟨Z1317,(R u127 (R u121 Z3143 121) 127),Z1317,Z1317⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z3579,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1941 101),Z3708,(R u65 Z25 65)⟩,⟨Z488,Z2333,(R (R Z3971 u15 15) u79 79),Z488⟩,⟨Z989,(R u56 (R u52 Z2660 52) 56),Z989,Z989⟩,⟨(R u32 Z1513 32),Z3317,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨(R u1 Z91 1),(R u100 Z2048 100),Z3764,(R u1 Z91 1)⟩,⟨Z516,Z2372,Z4047,Z516⟩,⟨(R u21 Z1085 21),(R (R u56 Z2883 56) u64 64),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3403,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨(R u100 Z177 100),(R Z2112 u97 97),Z3872,(R u100 Z177 100)⟩,⟨Z603,(R (R Z2456 u44 44) u64 64),Z4141,Z603⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u127 (R u121 Z3036 121) 127),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u100 Z1797 100),Z3521,(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2195 u44 44) u59 59),Z3929,(R u65 Z450 65)⟩,⟨(R Z906 u17 17),(R (R Z2589 u116 116) u122 122),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1337 u122 122),(R (R Z3180 u58 58) u64 64),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u101 Z1891 101),Z3618,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1973 37),Z3716,(R u1 Z39 1)⟩,⟨Z496,Z2342,(R (R Z3978 u15 15) u79 79),Z496⟩,⟨Z1036,(R u56 Z2767 56),Z1036,Z1036⟩,⟨Z1518,Z3322,Z1518,Z1518⟩⟩,⟨⟨(R u65 Z116 65),Z2064,Z3830,(R u65 Z116 65)⟩,⟨(R u27 Z528 27),Z2382,Z4116,(R u27 Z528 27)⟩,⟨(R u85 Z1109 85),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u100 Z1750 100),Z3433,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z2140 u44 44) u58 58),Z3876,(R u100 Z186 100)⟩,⟨(R (R (R Z642 u5 5) u15 15) u29 29),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z642 u5 5) u15 15) u29 29),(R (R (R Z642 u5 5) u15 15) u29 29)⟩,⟨(R u121 Z1271 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z1801 100),Z3564,(R u100 Z1801 100),(R u100 Z1801 100)⟩⟩,⟨⟨Z469,(R Z2220 u108 108),Z3933,Z469⟩,⟨Z925,(R u52 Z2604 52),Z925,Z925⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z3207 u122 122),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R u37 Z1907 37),Z3635,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1996 101),Z3746,(R u65 Z63 65)⟩,⟨Z501,Z2348,Z4026,Z501⟩,⟨(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53),(R (R Z2802 u117 117) u120 120),(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53),(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53)⟩,⟨Z1536,Z3327,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z2076 57),Z3858,(R u65 Z128 65)⟩,⟨(R (R Z563 u79 79) u91 91),(R (R Z2408 u15 15) u63 63),Z4124,(R (R Z563 u79 79) u91 91)⟩,⟨(R u85 Z1167 85),(R u121 Z2940 121),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1755,Z3441,Z1755,Z1755⟩⟩,⟨⟨Z400,(R (R Z2166 u108 108) u122 122),Z3895,Z400⟩,⟨Z723,(R (R (R Z2511 u17 17) u33 33) u53 53),Z723,Z723⟩,⟨(R (R Z1310 u28 28) u58 58),(R u57 Z3111 57),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R u100 Z1866 100) u108 108),Z3570,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩⟩,⟨⟨Z474,(R u101 Z2304 101),Z3951,Z474⟩,⟨(R Z934 u81 81),(R Z2642 u116 116),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1440,(R u127 (R Z3259 u95 95) 127),Z1440,Z1440⟩,⟨(R u37 Z1913 37),Z3647,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z1937 101),Z3668,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z481,Z2329,(R (R Z3963 u15 15) u79 79),Z481⟩,⟨Z969,(R u56 (R u52 Z2652 52) 56),Z969,Z969⟩,⟨Z1500,(R u127 Z3296 127),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z71 65),(R u56 Z2025 56),Z3760,(R u65 Z71 65)⟩,⟨Z506,Z2366,Z4041,Z506⟩,⟨(R u21 Z1078 21),(R (R Z2855 u117 117) u120 120),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R Z1547 u96 96),Z3339,(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨Z149,(R u121 Z2102 121),Z3864,Z149⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u127 Z2425 127),Z4133,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u127 (R u121 Z3026 121) 127),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z1785,Z3505,Z1785,Z1785⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2191 u44 44) u59 59),Z3918,(R u65 Z440 65)⟩,⟨Z894,(R u52 Z2557 52),Z894,Z894⟩,⟨Z1325,(R u121 Z3150 121),Z1325,Z1325⟩,⟨(R u37 Z1875 37),Z3614,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u37 Z1959 37),Z3710,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z489,Z2335,(R (R Z3972 u15 15) u79 79),Z489⟩,⟨(R u52 Z999 52),(R u56 (R u52 Z2665 52) 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u32 Z1514 32),Z3318,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨(R u1 Z92 1),(R u100 Z2050 100),Z3774,(R u1 Z92 1)⟩,⟨(R u27 Z520 27),Z2373,Z4048,(R u27 Z520 27)⟩,⟨(R u85 Z1103 85),(R u57 Z2924 57),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1712,Z3412,Z1712,Z1712⟩⟩,⟨⟨(R u100 Z182 100),Z2117,Z3873,(R u100 Z182 100)⟩,⟨(R Z613 u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),Z4146,(R Z613 u108 108)⟩,⟨(R u57 Z1245 57),(R u127 (R u121 Z3037 121) 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u100 Z1798 100),Z3524,(R u100 Z1798 100),(R u100 Z1798 100)⟩⟩,⟨⟨Z459,(R Z2217 u108 108),Z3930,Z459⟩,⟨Z922,(R (R Z2591 u116 116) u122 122),Z922,Z922⟩,⟨(R Z1338 u122 122),(R (R Z3181 u58 58) u64 64),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3619,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1985 101),Z3718,(R u1 Z43 1)⟩,⟨Z497,Z2343,(R (R Z3979 u15 15) u79 79),Z497⟩,⟨(R Z1038 u116 116),(R u56 Z2768 56),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1519,Z3323,Z1519,Z1519⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z2067 57),Z3832,(R u65 Z117 65)⟩,⟨(R u27 Z532 27),Z2383,Z4117,(R u27 Z532 27)⟩,⟨(R u85 Z1111 85),(R u121 Z2936 121),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u100 Z1752 100),Z3434,(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z2141 u44 44) u58 58),Z3878,(R u100 Z187 100)⟩,⟨Z651,(R Z2482 u108 108),Z651,Z651⟩,⟨(R u121 Z1280 121),(R (R (R Z3099 u108 108) u116 116) u122 122),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1817 u97 97),Z3566,(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩,⟨⟨Z471,(R Z2221 u108 108),Z3938,Z471⟩,⟨Z927,Z2636,Z927,Z927⟩,⟨Z1434,(R u127 Z3239 127),Z1434,Z1434⟩,⟨(R u37 Z1908 37),Z3639,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1998 101),Z3752,(R u65 Z64 65)⟩,⟨Z502,Z2354,Z4027,Z502⟩,⟨(R u85 Z1060 85),(R (R Z2803 u117 117) u120 120),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1543,Z3328,Z1543,Z1543⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z2080 57),Z3859,(R u65 Z129 65)⟩,⟨Z565,Z2409,Z4125,Z565⟩,⟨(R u85 Z1168 85),(R u121 Z2942 121),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1758,Z3488,Z1758,Z1758⟩⟩,⟨⟨Z404,(R (R Z2167 u108 108) u122 122),Z3896,Z404⟩,⟨Z814,(R u121 Z2516 121),Z814,Z814⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R (R Z3129 u29 29) u53 53) u63 63),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R (R u100 Z1867 100) u116 116),Z3572,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩⟩,⟨⟨Z475,(R u101 Z2310 101),Z3952,Z475⟩,⟨Z936,(R Z2643 u116 116),Z936,Z936⟩,⟨(R (R Z1441 u91 91) u96 96),(R u127 (R Z3260 u95 95) 127),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u101 Z1932 101),Z3649,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1938 101),Z3670,(R u65 Z19 65)⟩,⟨Z484,Z2330,(R (R Z3964 u15 15) u79 79),Z484⟩,⟨Z972,(R u56 (R u52 Z2654 52) 56),Z972,Z972⟩,⟨(R u32 Z1511 32),Z3302,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z88,(R u56 Z2031 56),Z3762,Z88⟩,⟨Z512,Z2367,Z4042,Z512⟩,⟨(R u21 Z1080 21),(R u56 (R u52 Z2872 52) 56),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R Z1548 u96 96),Z3340,(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩,⟨⟨Z155,(R u121 Z2106 121),Z3866,Z155⟩,⟨Z599,Z2435,Z4134,Z599⟩,⟨(R (R Z1232 u96 96) u120 120),(R u121 Z3027 121),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R Z1788 u33 33) u36 36),Z3517,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z2193 u44 44) u59 59),(R (R Z3919 u15 15) u79 79),(R u65 Z441 65)⟩,⟨Z898,(R Z2566 u58 58),Z898,Z898⟩,⟨Z1328,Z3158,Z1328,Z1328⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3615,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 Z1960 37),Z3713,(R u1 Z37 1)⟩,⟨Z492,Z2340,(R (R Z3973 u15 15) u79 79),Z492⟩,⟨Z1023,Z2753,Z1023,Z1023⟩,⟨(R u32 Z1515 32),Z3319,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨(R u1 Z104 1),(R u100 Z2055 100),Z3780,(R u1 Z104 1)⟩,⟨Z521,Z2374,Z4114,Z521⟩,⟨(R u85 Z1106 85),(R u57 Z2925 57),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R Z1735 u33 33) u36 36),Z3417,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩⟩,⟨⟨(R u100 Z183 100),Z2135,Z3874,(R u100 Z183 100)⟩,⟨(R Z615 u108 108),(R (R Z2459 u16 16) u64 64),Z4152,(R Z615 u108 108)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u121 Z3039 121),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u100 Z1799 100),Z3525,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨Z462,(R Z2218 u108 108),Z3931,Z462⟩,⟨Z923,(R (R Z2593 u116 116) u122 122),Z923,Z923⟩,⟨(R Z1339 u122 122),(R (R Z3184 u58 58) u64 64),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z1905,Z3620,Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u101 Z1986 101),Z3722,(R u1 Z44 1)⟩,⟨Z498,Z2345,Z4023,Z498⟩,⟨(R Z1039 u116 116),Z2796,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1532,Z3325,Z1532,Z1532⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z2070 57),Z3835,(R u65 Z118 65)⟩,⟨Z542,Z2387,Z4121,Z542⟩,⟨(R u85 Z1112 85),(R u121 Z2937 121),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u100 Z1753 100),Z3437,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z2143 u44 44) u58 58),Z3879,(R Z296 u69 69)⟩,⟨Z719,(R Z2487 u108 108),Z719,Z719⟩,⟨(R (R Z1282 u81 81) u91 91),(R (R (R Z3102 u108 108) u116 116) u122 122),(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩,⟨(R u100 Z1848 100),Z3568,(R u100 Z1848 100),(R u100 Z1848 100)⟩⟩,⟨⟨Z472,(R u37 Z2278 37),(R (R Z3940 u15 15) u79 79),Z472⟩,⟨Z929,Z2639,Z929,Z929⟩,⟨Z1435,(R u127 Z3242 127),Z1435,Z1435⟩,⟨(R u37 Z1910 37),Z3641,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2011,Z3756,(R u65 Z65 65)⟩,⟨Z503,Z2356,Z4032,Z503⟩,⟨(R u85 Z1066 85),Z2806,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1544,Z3331,Z1544,Z1544⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z2093 121),Z3860,(R u65 Z130 65)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u127 Z2411 127),Z4126,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u32 Z1193 32),(R u121 Z2943 121),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z1763 u97 97),Z3491,(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨(R u1 Z408 1),(R Z2168 u122 122),(R (R Z3897 u15 15) u79 79),(R u1 Z408 1)⟩,⟨Z816,(R (R (R Z2537 u81 81) u97 97) u117 117),Z816,Z816⟩,⟨(R (R Z1312 u28 28) u58 58),(R u127 (R u121 Z3132 121) 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z3574,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩⟩,⟨⟨Z478,(R u101 Z2317 101),Z3953,Z478⟩,⟨(R u27 Z944 27),(R Z2644 u116 116),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u85 Z1481 85),(R u127 (R Z3263 u95 95) 127),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z1933 101),Z3651,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2735175 ok2735175)

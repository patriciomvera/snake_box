import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2719865 : Store4 := (node (node (node (node (node (lf 155655) (lf 4362575925) (lf 16175145191) (lf 155655)) (node (lf 1220629) (lf 125358017388676) (lf 2007251) (lf 1220629)) (node (lf 125906229436549) (lf 7584096337) (lf 3350935) (lf 125906229436549)) (node (lf 106114751783057) (lf 6510338139) (lf 125358687682646) (lf 106114751783057))) (node (node (lf 11074117765) (lf 35738356244535) (lf 130307430383788) (lf 11074117765)) (node (lf 5838921751) (lf 4698177544) (lf 17114783975) (lf 5838921751)) (node (lf 127555161342116) (lf 1522266157846519826) (lf 3211569) (lf 127555161342116)) (node (lf 12282405043) (lf 123710025162959) (lf 12282405043) (lf 12282405043))) (node (node (lf 11208417415) (lf 106115691405495) (lf 140203907735727) (lf 11208417415)) (node (lf 8117414157133615890572) (lf 14027432077) (lf 8188166236) (lf 8117414157133615890572)) (node (lf 7315365933) (lf 51682885648406) (lf 3342685) (lf 7315365933)) (node (lf 9002857884217955877012) (lf 9445746397716005191840) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 113261375774854) (lf 141300197744817) (lf 9445818464107210014928) (lf 113261375774854)) (node (lf 123708011454609) (lf 16040730831) (lf 9445881521099197104318) (lf 123708011454609)) (node (lf 12819243183) (lf 1810525) (lf 1835104) (lf 12819243183)) (node (lf 4228358203) (lf 9003074085041038983332) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 1204359) (lf 4094074909) (lf 7584194661) (lf 1204359)) (node (lf 99516339626131) (lf 6912925767) (lf 2023635) (lf 99516339626131)) (node (lf 1324087980348203014) (lf 132506252353743) (lf 3178789) (lf 1324087980348203014)) (node (lf 16174686381) (lf 69825498701903) (lf 16174686381) (lf 16174686381))) (node (node (lf 1105927) (lf 4362592311) (lf 62129856897071) (lf 1105927)) (node (lf 100065692762246) (lf 1695949) (lf 16577781943) (lf 100065692762246)) (node (lf 127555161325704) (lf 14698602707) (lf 3178821) (lf 127555161325704)) (node (lf 12282388627) (lf 140202699579599) (lf 12282388627) (lf 12282388627))) (node (node (lf 1122313) (lf 140200686117039) (lf 140203773255855) (lf 1122313)) (node (lf 6375858199) (lf 15906611405) (lf 2089087) (lf 6375858199)) (node (lf 12684992677) (lf 122609976533143) (lf 3285391) (lf 12684992677)) (node (lf 34638307581975) (lf 6913040483) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 7674638256168252850316) (lf 1153027620231151776) (lf 9445818464106941382832) (lf 7674638256168252850316)) (node (lf 29140078338053) (lf 13893165199) (lf 141304358904001) (lf 29140078338053)) (node (lf 16040583343) (lf 6510321693) (lf 2080894) (lf 16040583343)) (node (lf 16845873339) (lf 60480052543558) (lf 16845873339) (lf 16845873339)))) (node (node (node (lf 4630585349) (lf 103916399665309) (lf 7315693613) (lf 4630585349)) (node (lf 10537312389) (lf 56630687883271) (lf 2056371) (lf 10537312389)) (node (lf 15503581351) (lf 132505178579089) (lf 3309863) (lf 15503581351)) (node (lf 16174817457) (lf 6376087639) (lf 16174817457) (lf 16174817457))) (node (node (lf 4765048839) (lf 8523358271) (lf 69826438291503) (lf 4765048839)) (node (lf 1286173) (lf 6241787981) (lf 1007707) (lf 1286173)) (node (lf 1532079) (lf 990910679371776148) (lf 3244363) (lf 1532079)) (node (lf 32988906012708) (lf 53332622934096) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 79174032212100) (lf 1144019871287689390) (lf 1974385) (lf 79174032212100)) (node (lf 4362346513) (lf 7449747535) (lf 69827176415294) (lf 4362346513)) (node (lf 1433647) (lf 9076798001593970114710) (lf 3187075) (lf 1433647)) (node (lf 34088551759894) (lf 59380406698052) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 1543675923) (lf 1613893) (lf 1007667) (lf 1543675923)) (node (lf 1315106069726666756) (lf 6510223439) (lf 141303352131776) (lf 1315106069726666756)) (node (lf 62126769446959) (lf 14832853149) (lf 126454307012636) (lf 62126769446959)) (node (lf 1548349) (lf 131407143297191) (lf 1548349) (lf 1548349)))) (node (node (node (lf 9463472261) (lf 103915996946589) (lf 132507057627309) (lf 9463472261)) (node (lf 1237015) (lf 117661570228358) (lf 9224480056518695862450) (lf 1237015)) (node (lf 127005875364007) (lf 1080987069898653840) (lf 3244331) (lf 127005875364007)) (node (lf 3691421747) (lf 8523604055) (lf 3691421747) (lf 3691421747))) (node (node (lf 13355786375) (lf 4228309039) (lf 140203907735783) (lf 13355786375)) (node (lf 6936696433977169445004) (lf 7315628109) (lf 17114816731) (lf 6936696433977169445004)) (node (lf 4094042157) (lf 1098999269854576788) (lf 3162451) (lf 4094042157)) (node (lf 846776247694688404) (lf 141302345490649) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 95118293082253) (lf 35738289143840) (lf 62129789829200) (lf 95118293082253)) (node (lf 53328528777233) (lf 7449862223) (lf 140203773386943) (lf 53328528777233)) (node (lf 4228243495) (lf 6241869907) (lf 1474612) (lf 4228243495)) (node (lf 1107989974220161174) (lf 9003074085041039229124) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 14161191059) (lf 1459221259950268420) (lf 67076786634802) (lf 14161191059)) (node (lf 12148056197) (lf 6510223437) (lf 3227907) (lf 12148056197)) (node (lf 11215908654132681342992) (lf 1008927827197264028) (lf 126456051843126) (lf 11215908654132681342992)) (node (lf 4094124085) (lf 9076870068535266164902) (lf 4094124085) (lf 4094124085))))) (node (node (node (node (lf 141838207991812) (lf 4362575917) (lf 16175145189) (lf 141838207991812)) (node (lf 29139004465171) (lf 1630279) (lf 2007219) (lf 29139004465171)) (node (lf 1368103) (lf 6510223377) (lf 3211529) (lf 1368103)) (node (lf 132504104607919) (lf 53332690001999) (lf 125359358771296) (lf 132504104607919))) (node (node (lf 13221601413) (lf 4362592315) (lf 1957999) (lf 13221601413)) (node (lf 47832446984199) (lf 5369282568) (lf 17114783959) (lf 47832446984199)) (node (lf 1044931881714614408) (lf 1761491) (lf 3244337) (lf 1044931881714614408)) (node (lf 12550840499) (lf 140202833862871) (lf 12550840499) (lf 12550840499))) (node (node (lf 13355901063) (lf 140200686117051) (lf 140203773452495) (lf 13355901063)) (node (lf 6375612439) (lf 14832738501) (lf 8188166204) (lf 6375612439)) (node (lf 11879686309) (lf 47834259308566) (lf 3318163) (lf 11879686309)) (node (lf 1098981675319459988) (lf 9445746397716005126304) (lf 1098981675319459988) (lf 1098981675319459988))) (node (node (lf 26940249612297) (lf 141300197744801) (lf 9445818464107210014896) (lf 26940249612297)) (node (lf 105563922071696) (lf 14027448463) (lf 9445881518900173848766) (lf 105563922071696)) (node (lf 16040468655) (lf 6510321755) (lf 1867876) (lf 16040468655)) (node (lf 4501284810151336230938) (lf 1892455) (lf 4501284810151336230938) (lf 4501284810151336230938)))) (node (node (node (lf 9798992004) (lf 4094009373) (lf 7584194637) (lf 9798992004)) (node (lf 10537312403) (lf 5839052807) (lf 2023603) (lf 10537312403)) (node (lf 1324114368627269638) (lf 123709085573265) (lf 3227941) (lf 1324114368627269638)) (node (lf 106114751766673) (lf 6510338127) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1543577607) (lf 69823350956087) (lf 69826572574799) (lf 1543577607)) (node (lf 117657878806662) (lf 1794255) (lf 16577650871) (lf 117657878806662)) (node (lf 163831125229612) (lf 14430134419) (lf 3227973) (lf 163831125229612)) (node (lf 837769598330101906) (lf 1843297) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 1188959098322862084) (lf 140200551866551) (lf 1080995317645164718) (lf 1188959098322862084)) (node (lf 1318945) (lf 1695823) (lf 69826438225983) (lf 1318945)) (node (lf 12684992653) (lf 9076798002144061571270) (lf 3309935) (lf 12684992653)) (node (lf 34088551858214) (lf 15504023779) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 7674638256168252850312) (lf 9445602264933595480224) (lf 9445818463007429755056) (lf 7674638256168252850312)) (node (lf 55528894341157) (lf 16040714383) (lf 141304358772929) (lf 55528894341157)) (node (lf 16040452239) (lf 6241755165) (lf 100066027552796) (lf 16040452239)) (node (lf 16845889723) (lf 60480052543526) (lf 16845889723) (lf 16845889723)))) (node (node (node (lf 2483200005) (lf 106115557138605) (lf 13429734148748914294828) (lf 2483200005)) (node (lf 12147990677) (lf 127008023109831) (lf 1859795) (lf 12147990677)) (node (lf 12282290311) (lf 132506252353681) (lf 3326247) (lf 12282290311)) (node (lf 16174686353) (lf 8523604059) (lf 16174686353) (lf 16174686353))) (node (node (lf 9597689991) (lf 4228341815) (lf 13503521126143398363182) (lf 9597689991)) (node (lf 33537319477269) (lf 7315529805) (lf 1007675) (lf 33537319477269)) (node (lf 12483674284) (lf 1098999269854691476) (lf 3260747) (lf 12483674284)) (node (lf 32988906012692) (lf 53332622934048) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 42333143965709) (lf 1144019321196298414) (lf 62129856946257) (lf 42333143965709)) (node (lf 6509830161) (lf 6375989319) (lf 69826371108926) (lf 6509830161)) (node (lf 3288719399) (lf 15101272279) (lf 3219847) (lf 3288719399)) (node (lf 105015642742935) (lf 59380406698020) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 5570207763) (lf 6778626117) (lf 811091) (lf 5570207763)) (node (lf 12148121765) (lf 7583965263) (lf 3162371) (lf 12148121765)) (node (lf 62125695688721) (lf 15101305037) (lf 139648446742556) (lf 62125695688721)) (node (lf 35738222026805) (lf 9076870068535266394310) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 10000343173) (lf 864795044787617948) (lf 130307497500845) (lf 10000343173)) (node (lf 3691175955) (lf 126457663250566) (lf 2007269) (lf 3691175955)) (node (lf 127005875298439) (lf 1728595) (lf 3309867) (lf 127005875298439)) (node (lf 3959857203) (lf 8523604047) (lf 3959857203) (lf 3959857203))) (node (node (lf 10134610055) (lf 69823216672815) (lf 132507192058063) (lf 10134610055)) (node (lf 8117288054694580748428) (lf 3984911095072614285324) (lf 17114816699) (lf 8117288054694580748428)) (node (lf 7315267629) (lf 1761367) (lf 3227987) (lf 7315267629)) (node (lf 1098981675319574692) (lf 123710025179297) (lf 1098981675319574692) (lf 1098981675319574692))) (node (node (lf 112710479126669) (lf 35738289045536) (lf 62129789829168) (lf 112710479126669)) (node (lf 53330676293661) (lf 7449731087) (lf 9445881521099734106334) (lf 53330676293661)) (node (lf 7449468967) (lf 4501428942933745877018) (lf 1490998) (lf 7449468967)) (node (lf 1107986125593821334) (lf 9003074085041039229092) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 10403111059) (lf 15369609413) (lf 2023669) (lf 10403111059)) (node (lf 15369412773) (lf 7583965261) (lf 3252619) (lf 15369412773)) (node (lf 11216124826914795126800) (lf 1826911) (lf 131953610063926) (lf 11216124826914795126800)) (node (lf 4094124061) (lf 9076870067985174806694) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 1106053) (lf 4362575901) (lf 131957033582820) (lf 1106053)) (node (lf 29139004465157) (lf 5839118407) (lf 2056439) (lf 29139004465157)) (node (lf 56628540203047) (lf 7583965201) (lf 3178773) (lf 56628540203047)) (node (lf 12953460909) (lf 69825498701911) (lf 131956428636256) (lf 12953460909))) (node (node (lf 11074183301) (lf 69823350956091) (lf 69826572574823) (lf 11074183301)) (node (lf 118209782145171) (lf 5369266184) (lf 17114783927) (lf 118209782145171)) (node (lf 127554490237064) (lf 1794259) (lf 3326257) (lf 127554490237064)) (node (lf 12148170899) (lf 140202833862863) (lf 12148170899) (lf 12148170899))) (node (node (lf 13356032135) (lf 106115691372719) (lf 140203773452463) (lf 13356032135)) (node (lf 6375858209) (lf 15906480325) (lf 8188035132) (lf 6375858209)) (node (lf 12685025453) (lf 51682885550102) (lf 3342701) (lf 12685025453)) (node (lf 1499191) (lf 9445746397715736690848) (lf 1499191) (lf 1499191))) (node (node (lf 6493974569610265067656) (lf 869299194305052832) (lf 8892402629997261095088) (lf 6493974569610265067656)) (node (lf 123156108116112) (lf 14966972615) (lf 9408965512754617893054) (lf 123156108116112)) (node (lf 12819226791) (lf 6241869853) (lf 1884262) (lf 12819226791)) (node (lf 12819341499) (lf 61029808365607) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 1409359877) (lf 106115557187765) (lf 7584194605) (lf 1409359877)) (node (lf 12147925139) (lf 6912794631) (lf 2056419) (lf 12147925139)) (node (lf 12282355879) (lf 132506252353741) (lf 3211559) (lf 12282355879)) (node (lf 132504104607917) (lf 8523620447) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 2617434119) (lf 4362592303) (lf 69826572574767) (lf 2617434119)) (node (lf 6107144219) (lf 14631420108) (lf 2056315) (lf 6107144219)) (node (lf 1433773) (lf 14161584277) (lf 3162443) (lf 1433773)) (node (lf 1482805) (lf 53332690051153) (lf 1482805) (lf 1482805))) (node (node (lf 9731907719) (lf 140200551833775) (lf 1144046262788145326) (lf 9731907719)) (node (lf 4362346525) (lf 5436465223) (lf 69827176546398) (lf 4362346525)) (node (lf 15906349229) (lf 9076798002144061571222) (lf 3342703) (lf 15906349229)) (node (lf 34088551858198) (lf 15436906723) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 7674638256168252833928) (lf 1153027620231053472) (lf 1007715) (lf 7674638256168252833928)) (node (lf 55528894275589) (lf 8781650092566125265038) (lf 141303419248833) (lf 55528894275589)) (node (lf 1450033) (lf 12839366271999406604316) (lf 117658213859356) (lf 1450033)) (node (lf 12550824091) (lf 56631426072614) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 4630683653) (lf 106115557138589) (lf 132507057823949) (lf 4630683653)) (node (lf 12147925125) (lf 118211393151111) (lf 1859763) (lf 12147925125)) (node (lf 15503646887) (lf 1080987069898670284) (lf 3162411) (lf 15503646887)) (node (lf 132504104607889) (lf 69825364418639) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 10134560903) (lf 69823216705591) (lf 13503584177088541343790) (lf 10134560903)) (node (lf 51129505521685) (lf 6241755205) (lf 8523833435) (lf 51129505521685)) (node (lf 1417261) (lf 1098997070428668052) (lf 3293515) (lf 1417261)) (node (lf 29140413874196) (lf 53332622835744) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 86321394720901) (lf 1581121) (lf 62129856946225) (lf 86321394720901)) (node (lf 6510092321) (lf 7449731143) (lf 141304358985919) (lf 6510092321)) (node (lf 4228259887) (lf 15034163414) (lf 1179664) (lf 4228259887)) (node (lf 855784546461073558) (lf 55531914428452) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 5570224147) (lf 5167947781) (lf 811059) (lf 5570224147)) (node (lf 11611185285) (lf 62128917192783) (lf 3187075) (lf 11611185285)) (node (lf 62126769446957) (lf 15101304989) (lf 105565330604086) (lf 62126769446957)) (node (lf 4362575931) (lf 9076870068535266394278) (lf 4362575931) (lf 4362575931)))) (node (node (node (lf 11074084997) (lf 851282596235411612) (lf 131957302001868) (lf 11074084997)) (node (lf 47832446984211) (lf 126458200121478) (lf 16443547829) (lf 47832446984211)) (node (lf 1035927981531652230) (lf 6107619411) (lf 3326251) (lf 1035927981531652230)) (node (lf 3959873587) (lf 123710025195735) (lf 3959873587) (lf 3959873587))) (node (node (lf 11208351879) (lf 8523341879) (lf 132507192058031) (lf 11208351879)) (node (lf 8117414157133615939724) (lf 14027432133) (lf 16846119099) (lf 8117414157133615939724)) (node (lf 4094009381) (lf 52232641470487) (lf 3178845) (lf 4094009381)) (node (lf 1098981675319574676) (lf 141302345441489) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 112711552966797) (lf 35738154827808) (lf 62129789599792) (lf 112711552966797)) (node (lf 106113677893777) (lf 4058707078566841466894) (lf 9445881521099734106302) (lf 106113677893777)) (node (lf 7449600047) (lf 14832853147) (lf 1572928) (lf 7449600047)) (node (lf 1107989974220062870) (lf 8707908163813707907236) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 14161207443) (lf 13758931077) (lf 2056437) (lf 14161207443)) (node (lf 15369281669) (lf 5436448785) (lf 3293443) (lf 15369281669)) (node (lf 12953460911) (lf 53332690034775) (lf 117660629778496) (lf 12953460911)) (node (lf 35738221977645) (lf 132506789404901) (lf 35738221977645) (lf 35738221977645))))) (node (node (node (node (lf 1204357) (lf 4094074925) (lf 1941613) (lf 1204357)) (node (lf 1243008891726479364) (lf 6912860231) (lf 2023651) (lf 1243008891726479364)) (node (lf 56628540137479) (lf 62128917192721) (lf 3227925) (lf 56628540137479)) (node (lf 11879686289) (lf 6510338135) (lf 11879686289) (lf 11879686289))) (node (node (lf 13221666949) (lf 35738356211759) (lf 62129856897103) (lf 13221666949)) (node (lf 118209782145159) (lf 181425459019852) (lf 16577781975) (lf 118209782145159)) (node (lf 127555161342088) (lf 1728659) (lf 3350935) (lf 127555161342088)) (node (lf 12550856883) (lf 140202699612375) (lf 12550856883) (lf 12550856883))) (node (node (lf 7305658333200028598407) (lf 140200686117047) (lf 131407143362735) (lf 7305658333200028598407)) (node (lf 6375563287) (lf 13758931085) (lf 7248511036) (lf 6375563287)) (node (lf 15906250925) (lf 119311441649815) (lf 3211631) (lf 15906250925)) (node (lf 34638307680295) (lf 9445746396616225063072) (lf 34638307680295) (lf 34638307680295))) (node (node (lf 7674638247921714299016) (lf 1153027620231151792) (lf 9445818464107209818288) (lf 7674638247921714299016)) (node (lf 1351717) (lf 16040714439) (lf 141304358904033) (lf 1351717)) (node (lf 16040452263) (lf 6510321741) (lf 1966192) (lf 16040452263)) (node (lf 12685107355) (lf 61029808136231) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 2483101701) (lf 106115557187741) (lf 7315693645) (lf 2483101701)) (node (lf 99516339626117) (lf 56630687948871) (lf 2056403) (lf 99516339626117)) (node (lf 11745419399) (lf 123709085556881) (lf 3227943) (lf 11745419399)) (node (lf 12953460881) (lf 69825364451415) (lf 12953460881) (lf 12953460881))) (node (node (lf 4764917767) (lf 69823350956079) (lf 69826438291535) (lf 4764917767)) (node (lf 119859250946194) (lf 1679437) (lf 1040507) (lf 119859250946194)) (node (lf 1532077) (lf 1098999269854691524) (lf 3195211) (lf 1532077)) (node (lf 33538661720085) (lf 53332690051105) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 9731907717) (lf 864796144299327662) (lf 1144045712428351662) (lf 9731907717)) (node (lf 6509830173) (lf 6376005711) (lf 69827176546366) (lf 6509830173)) (node (lf 8707709976289488437388) (lf 9076770979996205891734) (lf 3252619) (lf 8707709976289488437388)) (node (lf 30239925518358) (lf 59930162274341) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 1204243) (lf 1153027620096835744) (lf 1007699) (lf 1204243)) (node (lf 1315079681447600132) (lf 1712209) (lf 141304291786976) (lf 1315079681447600132)) (node (lf 35737416622097) (lf 15101305051) (lf 125354795368476) (lf 35737416622097)) (node (lf 9224227824150620029082) (lf 60480052314150) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 4630814725) (lf 106115557073053) (lf 132507057823917) (lf 4630814725)) (node (lf 810733704834072708) (lf 127008023044231) (lf 1728691) (lf 810733704834072708)) (node (lf 15503515783) (lf 1080987069898670224) (lf 3195179) (lf 15503515783)) (node (lf 1466419) (lf 6376054863) (lf 1466419) (lf 1466419))) (node (node (lf 11208302727) (lf 8523341883) (lf 13503584176538181550126) (lf 11208302727)) (node (lf 51131384569877) (lf 7315497029) (lf 8523833403) (lf 51131384569877)) (node (lf 3288703013) (lf 1098999269451923604) (lf 3342667) (lf 3288703013)) (node (lf 32988905898004) (lf 53332488618016) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 95117487743109) (lf 35738289143856) (lf 62129722499121) (lf 95117487743109)) (node (lf 35736342732817) (lf 5302181903) (lf 140204578824383) (lf 35736342732817)) (node (lf 7449485359) (lf 6376104027) (lf 1277980) (lf 7449485359)) (node (lf 1107989974220161190) (lf 59380406452260) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 10134659219) (lf 6778560517) (lf 679987) (lf 10134659219)) (node (lf 15369347237) (lf 53331750412305) (lf 3195139) (lf 15369347237)) (node (lf 62126769446929) (lf 14832738461) (lf 123157516910646) (lf 62126769446929)) (node (lf 33539064504349) (lf 9076843046387410583718) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 13221568645) (lf 1564735) (lf 131957301805228) (lf 13221568645)) (node (lf 3691175943) (lf 5369282628) (lf 2007221) (lf 3691175943)) (node (lf 96768164659336) (lf 5839151123) (lf 3178801) (lf 96768164659336)) (node (lf 3691405331) (lf 140202833862875) (lf 3691405331) (lf 3691405331))) (node (node (lf 13355835527) (lf 8523341871) (lf 140203907735759) (lf 13355835527)) (node (lf 8117414155484147122316) (lf 15906513101) (lf 7315628093) (lf 8117414155484147122316)) (node (lf 7315234853) (lf 51682885648454) (lf 3277149) (lf 7315234853)) (node (lf 1098977826827436180) (lf 9445746397716005191888) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 96216999387271) (lf 141300197744829) (lf 62129655382064) (lf 96216999387271)) (node (lf 123708011454621) (lf 14027448519) (lf 9445881521099733975230) (lf 123708011454621)) (node (lf 11879702695) (lf 9224371956933029675162) (lf 1753174) (lf 11879702695)) (node (lf 9076653868811560468630) (lf 9003056068993060733092) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 12013756563) (lf 15369543813) (lf 2007267) (lf 12013756563)) (node (lf 125906229502117) (lf 62128917192781) (lf 3326211) (lf 125906229502117)) (node (lf 16174686383) (lf 69825498701915) (lf 125357211287616) (lf 16174686383)) (node (lf 35738221977629) (lf 15638257893) (lf 35738221977629) (lf 35738221977629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161e066822904b1 0x7722c4c289067d 0x70a0eac1d50916 0x7620dcc1b90906) (w 0x3e40dc41c38342 0x12bc26841dd811e 0x4ca2c6c23d0b17 0xd2a121c2430492)) (q (w 0x73a2c7c4a30752 0x16322c8c3ed08ea 0xd9c1d94593871a 0xf7423f83e08b2b) (w 0xf8628480f087bb 0x142600184f309ea 0x165e245849507e9 0x1666244848f09b5))) (q (q (w 0x2ec06081e7015d 0x79e23881cc8177 0xcc22cdc4770681 0x732198c3390902) (w 0x167605083398332 0xfa22cfc4af0989 0x154c29745a18792 0x169625784cc8b47)) (q (w 0xcfc2d3c46f0999 0x16ae25784ce8b53 0x6d22d6c1850265 0x150c29a41b58332) (w 0x16be09582a70a36 0x6f22d8c11303b5 0x16a22d9c08d034a 0x99a16bc2d705b6)))) (q (q (q (w 0x3cc0dc42db8322 0x4ac280851c8b53 0x16d619183328a3b 0x6f22dbc4a503b1) (w 0x50c09945b98342 0x16ee12581328287 0x4aa25ac4b509a1 0x824262451b8a36)) (q (w 0xd8426245bd86d2 0x12f625e84988b7f 0x10cc15385a30a8d 0x168e138829e8867) (w 0xc28c854f09f1 0x170e1b083368b83 0x14c22e2c1990361 0x11b41e945c78a9e))) (q (q (w 0x172e23a81ca8b93 0x13fa2e6c1990395 0x69c24c44ff8a02 0x173e0d381328a03) (w 0x9a22e8c4af0981 0x106415645d38482 0x1756234846305be 0x175e234814708c1)) (q (w 0x130a2ecc4bb0265 0xc1c1da45db881a 0x13ec27c80028bbb 0x11a415f842089f3) (w 0xca425e442188c6 0x12f615b84c08653 0x13ee08c85cf03b1 0x4ca2e7c1a10375))))) (q (q (q (q (w 0x170409545df8222 0x178620384c08b83 0x4aa2f1c301053d 0x11b41e845198a32) (w 0x14c629882a68bcb 0x4ca106c20d0265 0x93a108c2190422 0x106c1ed424f825e)) (q (w 0x5260a481bc8837 0xa03fc07f0355 0x73a0d5c4f509e6 0xd8419944f38332) (w 0x9fc1ef44f58102 0x17a623b83428bcf 0xed22f5c05900d1 0x11c426245ed870e))) (q (q (w 0x6a424c45ef8366 0xb0418a45f1864e 0x17322f9c06b00ca 0x33c1d945f58452) (w 0x17e620484c08bef 0x130a2fdc3230699 0x8322fec40d040e 0xda42fb420d8426)) (q (w 0x17fe100825c8bef 0x1342300c3230669 0x118a301c3990462 0xfa2302c469057e) (w 0x18261a1860788e6 0x9b413481810419 0x9bc0c582428c17 0x1094266460d84d2)))) (q (q (q (w 0x18461d0834a8c1f 0x12ac12383a309bd 0x83c10b81328c27 0x185e06f826e8c2b) (w 0x113230cc0e70371 0x10c42d7461b85ce 0x11cc1f6461d885e 0x18861e583f48c3f)) (q (w 0x9b2311c3990b19 0x91430a46258306 0x174a313c26d04de 0x6340c181330c2a) (w 0x11b41f445d38c4e 0xc241d083c48c53 0x18b620484c28c57 0x18be211828307f5))) (q (q (w 0xd0a318c21f0b15 0xa241a246338c3e 0x18de12081328c6b 0x18e6252824703ad) (w 0x6e22fdc3530bf5 0x184a31dc01b003a 0xe642c5461389d6 0x50e0b081428c7b)) (q (w 0x6fa31fc03907ed 0xa320c47f092a 0x46c0ed44ff89fe 0x191614483ee8c87) (w 0x16ea128c1e504a1 0x4040df45bb849a 0x59c0eb4647893a 0x70c0b281da8c93)))))) (q (q (q (q (q (w 0xf241f541658342 0x193625481c28c97 0x5960e1816504a1 0x18620a4c149037d) (w 0xc1422f425183e2 0x193e1e483ec8c33 0x5940de46518512 0x12940e141658342)) (q (w 0x176426e4653848e 0xdc01e80648cab 0x4b4098821c807b 0x87624884dc8263) (w 0xf6a32bc3cb07e5 0x12bc3014659828e 0x196e102856a8c07 0x138c26f84410bb1))) (q (q (w 0xa9c2e3852a8cbb 0x84c0c6826e8b8f 0x138424284e28cbf 0x1fe0f6807e89c3) (w 0x13ea0f6c49b0bcd 0xe5416b44e38952 0x13ee27e800285af 0x4aa001c4f70005)) (q (w 0x145c09544f78a2a 0x13f629682a68257 0xa9a28ac52f054d 0x14d415345178a66) (w 0xa9e29b82a68a5b 0xc82297c53b0641 0x154427b43218a72 0x13f62a884fc89ef)))) (q (q (q (w 0xa190c5510641 0x154c09540038aa6 0x14562a985148257 0x142a283c54f0a0d) (w 0x153c287450b8a9e 0x14ae2a7852a8a1f 0x145a297c54f0a5d 0x150c27d45178a92)) (q (w 0x14b62a1852c89f7 0x1492289c5270a25 0x138c0ea45258a4e 0x8a405081cc89c7) (w 0x14ce25483f68a4f 0xc342304535822a 0xe941564461882a 0x8f42ce4537873e))) (q (q (w 0x52410d81bc8a73 0x6ca10dc4910976 0x16ec2db453b8332 0x152611882588a87) (w 0x10e4231454f83fe 0xbf415d45518802 0x103c1b5827300a6 0xaee0cc852680a7)) (q (w 0x68417ec0f9037d 0x86e23e821a8aa7 0xe942f3c309077d 0x161e10285868cc3) (w 0x18da331c24904d9 0x9bc13481810316 0x18de01281ba8317 0x19961e9846d0981))))) (q (q (q (q (w 0x12d2152c3010549 0xe041d9437f86fe 0x199e0cf81cc896b 0x1b2334c4770399) (w 0xbfc1db466b80aa 0x19b611b84d085ff 0xf42337c0af0179 0x12bc31646718812)) (q (w 0x99412384ee8ce7 0x8c140467584de 0x24c0608337058e 0x67423c4023893e) (w 0x19de25984c4858f 0x128c272467983f6 0x5540ab84ce8cf7 0x5540ab84d28cfb))) (q (q (w 0x99c109865c8cff 0x742340c4e9048e 0x131a341c15502a6 0x7d433b46858272) (w 0xbe01783ec8d0f 0x192e0ab81530c95 0x1a2616982d907d1 0x11a2017c02d005d)) (q (w 0xf241e8468b8872 0xd6403983208d1b 0x89425b84d08643 0x1a3e1e4802e86b3) (w 0x130a348c323066d 0x962349c4110272 0x17942614695844a 0x7d411182588d2f)))) (q (q (q (w 0x10442e486928d33 0x1a1609d86848d27 0x137c272843909e1 0x1a6e1c6858a89e3) (w 0x162a34ec4ab0385 0x8b412d469f86f6 0x1a560fa86948d43 0x1a8e21e811907e9)) (q (w 0x91c340818d0cb9 0x1392340c4e9094a 0xd642d746a5891a 0x13a4121865c86b3) (w 0x60c12186548d4f 0x16e232ac4e9031a 0x1aa624f82150126 0xccc19a82c30501))) (q (q (w 0x1aae003808d0503 0xd341a580430151 0xcd413882a08d5b 0x1ac6204845e8d5f) (w 0xeca359c2e709c9 0x60c09946b586d2 0x8540dc46b7831a 0x1aee046800a8d73)) (q (w 0x112a31bc6370379 0x16c06046bd82d2 0x24c10881bc8d7f 0x5be0b786a08d83) (w 0x1a0e114868304b5 0x96a350c20304b1 0x103c1e846c38c96 0xf2434443d184e6))))))) (q (q (q (q (q (q (w 0x89c08281ca8d13 0x1b1e08381ce8d8b 0x1b0a2a3c5470869 0x10e423246c3845a) (w 0x1b261c583b488cb 0x1312365c10d03ad 0x80426146cd88de 0x1b46173829a8d9f)) (q (w 0xdcc369c36f0559 0xa6236bc32f0dab 0xd2602182e50692 0xcfa36cc07b015d) (w 0x12a432146db86f6 0x1b7620486968c87 0x195625084390ca9 0x18fa36fc1f10b7d))) (q (q (w 0xe342fb463f806e 0x1b8e18083b48dc3 0x1b96213828707d1 0x1b9e32f824304d1) (w 0x1ba6067838d0dc5 0x754081861f0b11 0x162c31a821f0132 0x7c42cf461f8512)) (q (w 0x105c07f83da8dd7 0x1bbe06a85ec8ddb 0xd3a324c1690c91 0x87431c46f18646) (w 0xb72379c119088a 0x10ac14282d785ae 0x19c61e4867085bb 0x1bc22dac3530b69)))) (q (q (q (w 0x1a1412e46f1814e 0xf2c24c46f58406 0xcbc01383328def 0x177606985dc804f) (w 0x136a37cc3130785 0x138237dc4a10872 0x1bfe21f86fd874a 0x14ea1a7c4a7069d)) (q (w 0x142c07847018412 0xccc161833481e3 0x1c0e10082588587 0xd32382c42307d1) (w 0x96a383c34b0086 0x137a384c22901aa 0x183a35ec4db0d7a 0x123c383460f895e))) (q (q (w 0x10942d5470b890a 0x1c3e19383328e1b 0x176a388c3cb07bd 0xc1422e45db8406) (w 0x53420f471382ee 0x1c5e10081b08e2b 0x96238cc29b0695 0x56c21a471b81aa)) (q (w 0x1c7e08a81da8e3b 0x6fa2a7c0cd0a9d 0x1c8607d81a1093a 0x1702391c59b039d) (w 0x1b140e7822100e2 0x58c22645c18396 0x1c960be85ac82c7 0xfca393c4a903ad))))) (q (q (q (q (w 0xd5c15343f38942 0x12a428047298572 0x10e425083f88a03 0x8d411d85ae87f3) (w 0xfb40ad81088e57 0xf2c29a472d87d2 0x130415a829e8e5f 0x73217dc40b05f6)) (q (w 0x13fc39447318b36 0x13140d984c30026 0x6408f44ff8362 0x6c08f40198042) (w 0x12bc2de4021804a 0xc0c06983b4804b 0x1cbe1ff872e8b7b 0x131a078c0f10a31))) (q (q (w 0xbac2254733827e 0x1ccc0d8473582d6 0xc41a14733840e 0x1b2a018c0a3039e) (w 0x25417e4737848a 0x29c2d842fd893e 0x1ce606682588b63 0xdec1a0473b840a)) (q (w 0x188608c86208e7b 0xa7a2d3c5a70681 0xdec270473f856e 0x10e421047418846) (w 0x90c312474389d2 0x1896373865f041a 0x169a310c4a90c41 0x26424a83450c5e)))) (q (q (q (w 0x169e25481d503ae 0x1982317c361004d 0x12ac378466189ce 0x16c625585b08dcf) (w 0x5ba355c49f0d55 0x127c360416f81a2 0x189627486248d83 0x1a4a378c4a90de5)) (q (w 0xe5416e4693826e 0x13c625084f085bb 0xc5e18c82a9062d 0x1bc218cc3270d55) (w 0xbcc16e46ab849a 0x1bc627386f885bb 0x55c0aa85cb07d5 0x1bce20484c68b97))) (q (q (w 0xf241f4c28907d1 0x1d1625284988df3 0x1aea3a3c2890685 0x67c0e746bb812a) (w 0xa2414f419f813a 0xc0c06c83b68e93 0xe1c37140d986d2 0x10242e4862c8607)) (q (w 0x1d2e24b82808b93 0x1d360a9815b08b9 0x1d3e1c783950b5d 0x11fe23f8493066d) (w 0x42a249c2f10b5d 0xfd2288c4fb0a22 0x1d461e5811507fe 0x42628c850f0211)))))) (q (q (q (q (q (w 0x1ad23a9c30108b9 0x694005475581b6 0x185a31dc1bb0c76 0x16742ad46178c2a) (w 0x17323abc21f048e 0xdb23acc1050476 0x142229ec4fd0a7a 0x14260d881b30026)) (q (w 0x1d6e0a6814704d5 0x10ac26682cf08b1 0x1d7607581b08857 0x1d7e1c1837d0a61) (w 0x1d4238fc4a90e3d 0xe414c47618952 0x1d9604081b48ec7 0x18723b3c3fd07e9))) (q (q (w 0x1da6267858b0726 0xd023b5c40d0b5d 0x30c0e8476d813a 0x1dbe100825683a3) (w 0x75a3b8c0d50dc5 0x5041e947738342 0x120c0eb4775827a 0xa4405186328eef)) (q (w 0x3bc28585188523 0x11ec24581ba81df 0x142e28e854c8917 0x11414d4435886a) (w 0x18ce21485ae8a9b 0x18723bcc4af0985 0x11cc1f4477b86c6 0x8c4269477d8b12)))) (q (q (q (w 0xfe01f829a89a7 0x13321c2c3850c3d 0xcfa1c4c389085e 0x1336144831d071e) (w 0x187e25883570981 0x1dfe25981f90985 0x95a3c0c1390b5d 0x11623c1c20302ea)) (q (w 0x14323c2c45d0276 0xac422c47878256 0xa7a3c4c40b0982 0x42a3c5c2cf05a6) (w 0x89428d47878f0e 0x30c12c478d845e 0x1e4618984668f1f 0x149a3c9c2d10b5d))) (q (q (w 0x166e1c380a10b36 0x1c8a3cac0a309f1 0x41c14847238142 0x5640ae83ea8523) (w 0x1e5e20884c287d7 0x117a3ccc4b30985 0x80c3cb479b82ee 0x1e760fa87988f2f)) (q (w 0x4ca3cfc11b07ed 0x7643d0c241048a 0xb3416a84588f47 0xb5625b866c859b) (w 0xff421c83cb07e5 0x1e9625281de8cdb 0x130215bc2b7098d 0x2741a147a788e2))))) (q (q (q (q (w 0xf2c21c87668f53 0x91c26f47678942 0x27433347ab894a 0x2dc05a82588ccf) (w 0xb1e25982c6816f 0x131a259c2270a35 0x1612128c66504a2 0x9422c2c4eb09d2)) (q (w 0x66401842518812 0x1eb610982428063 0x9a413781850485 0x3dc20b83da84d3) (w 0xac15147af8806 0x90c392826c8f63 0xbe017872c8f67 0x6c23dac201098d))) (q (q (w 0xffc38847b788e2 0x142409b82568e23 0x1edc26247b98362 0xf561e483d48f77) (w 0xfda3dec42309c1 0xf5a3dfc727092a 0x8442d443d78812 0x1eca2d4c24d0b76)) (q (w 0x13ac134820f042e 0x5fc0c48132841f 0x9a632585ae82ff 0x173a107c0df041d) (w 0x136a3d9c49d01f6 0x23c00547c185ce 0xd6a044c5570112 0x7f43ae408f8962)))) (q (q (q (w 0x1c7e0d0871e86b7 0x1d76113817104b5 0x1f0e0cc82010365 0x12a4397861b0ea1) (w 0x1f1e09f81b08f8b 0x174a3e4c3090785 0x19f412b45d389da 0x1f36216845a8f97)) (q (w 0xfd2158c2b1053d 0x1cdc10647cf8c36 0x10f41fa420d8342 0x1cde159829e887b) (w 0x17e23e8c0dd04c9 0x19f43e645e58bca 0x1dae205876a8f9b 0x1f2a3e9c15b099d))) (q (q (w 0x110c14c47cb845e 0x3dc32c81228fab 0x1f5e17387628cb3 0x12ca1e3c30d078d) (w 0x110c3b044b38442 0xd0605083408fb3 0x112a3edc07703b5 0x11141fa416782ce)) (q (w 0x1f3e3e783f68fbb 0x128409985df0fb9 0x1f7622286208bbf 0xbf2319c4270c65) (w 0x12a435142fd8342 0x174e06f85d28d47 0x172a2eec38d0bb9 0x12440ef45cb820a)))))))) (q (q (q (q (q (q (q (w 0x142c21b4485890a 0x5d40b8851c886f 0x5fc2ea85de82eb 0x5860b081328a17) (w 0x17561e580fd03d9 0x177e2dd81a703bd 0xab20cdc19b0365 0x9c423f47df84f6)) (q (w 0x1f86294827888ff 0x6ac3f1c505010d 0x6ac00981b08357 0x1db618f876c8fcb) (w 0x75a3f3c2390f0d 0x6ea3f4c489092e 0x4bc12947eb81e6 0x11dc2c44253825a))) (q (q (w 0x93e096824e8fdb 0x1bf23f7c39f0df5 0xc3423342498492 0x1d063a08608861b) (w 0x1ef2124c4490491 0x25a224c609043e 0x11dc3a347bd80ee 0xd123f8c0a10a4e)) (q (w 0x33c2ab47f386f6 0x16823fbc3b30feb 0x6aa3fcc427051e 0x1f9429d47fb8026) (w 0x1e5604e87948fcb 0x73c11382210f0d 0x56c2a347fd8672 0x151e37c86510a2a)))) (q (q (q (w 0xa8c14f801104f1 0x9e4295875e84f3 0xc18f87a88ebf 0xa8c008804b0a06) (w 0xe1448291053e 0xfea025c0830a75 0x6643f24503891a 0x19a633487468f53)) (q (w 0x1b1a0ffc1ff0e71 0x12cc28c84fb0f2a 0x12a43b946c78442 0x1c40d54739822a) (w 0x12dc11a84d08ee7 0x4ac0f981b08f2b 0x42c288850d01da 0x199c0e680a306b6))) (q (q (w 0x191a076c1990b9a 0xd4c1a54647812a 0x10ec32b47e58646 0x1ffe240834a8caf) (w 0x13e429883650355 0x200e383829a9003 0x1dda402c04503bd 0xb7c156477788f6)) (q (w 0x1ffe23d87fe900f 0xa72404c0050151 0xa4c1f9429d868e 0x136422643478886) (w 0x19b40228766889b 0x120c24b82c2808b 0x40432081ec8907 0x127c04985b489b3))))) (q (q (q (q (w 0x190607a811e8b6b 0xac2319c63308b1 0x115c13c42b1856a 0xae429e44578812) (w 0xcc41b084c68ecf 0x203606b817a9017 0xf3e13883cf1015 0x5ea169c2d30b5d)) (q (w 0xa6c3f245238a46 0xec406283b69017 0x203e14d8350818b 0xd12408c2df0535) (w 0x18c0bc4285850a 0xe8c2fd41798546 0xe741b783c09027 0xaac1ce880a902b))) (q (q (w 0x16d61ba85b4873b 0x17f410380eb0f6d 0x1d160d087449017 0x7ec10587cd0b5d) (w 0xfea3e6c36b06ca 0xdf41d843fb822a 0x142c1f948178602 0x100424684b90976)) (q (w 0xfce27386fb0872 0x47a1a1c46f0685 0x82c261450b8226 0x18e240cc51d0ed6) (w 0x194e0d086530082 0x174421587cd0c59 0x16ba3e6c409095e 0x7ec105836506d6)))) (q (q (q (w 0xbe41b383b69037 0x195e1498656903b 0xb8e03682e300c9 0x185240fc41507b1) (w 0x66438b41818302 0xdbc1b988069043 0xab21b7c3c1078a 0x18421e2c37706e2)) (q (w 0xeda308c4a70526 0x56c21a4807819e 0x10d61e483ed0b42 0x1ca21e3c373078d) (w 0x972289c72d0a26 0xce20a0c1410276 0xf2c299472d843e 0x1dc03d80b89047))) (q (q (w 0x2be1ae80ae904b 0x82e105840d098d 0x1a2a1aec3710665 0xaac1bc437189ce) (w 0xad429e440d8552 0x5ae0b58060904f 0xa02002c005012d 0xdb426040978f7a)) (q (w 0x8fc11b88190ed6 0xa0615385170a7e 0x6040c544c1895e 0x129c32b41818c4e) (w 0x5ae175816a8a2f 0x11633680450531 0x163a175c4e90df5 0x14fe17082df0b32)))))) (q (q (q (q (q (w 0x145a269c38d09a5 0x8a438d451787fa 0x189e027866a8b33 0xd3a32bc4a30d4d) (w 0x2940ed434f852e 0x1e42335c4ab0352 0x16ba0cac19509da 0x2400247918702)) (q (w 0x1af625c86bc800b 0x1ef624d827f0d21 0x75a178c2f10d91 0x1b2625284e50922) (w 0x47c0f2814502c1 0xcfc239802e828b 0xb94359402f868a 0x88c27b41618532))) (q (q (w 0x5a40ef422d845a 0xb9625481190c42 0x19320f2c1e50b71 0x127403c81e500fa) (w 0x16e403b864c80f3 0x1e424c81e903d6 0x12740d083cb0952 0xf6c0a685ce80ef)) (q (w 0xf2c08c813301fe 0x1f6a03cc077093a 0x1f625480790342 0x3fc1ed814d0381) (w 0x19240994119893a 0x1e41fa807d0232 0x6841e584a900ee 0x1e624e86ec80ef)))) (q (q (q (w 0xc943ef881f0559 0x10c0ef81eb0932 0x12740d083f10532 0xf2c35180790266) (w 0x2a03ec43b0952 0x1f439741e583da 0x2c08081e480fb 0xf2c1fa811b0203)) (q (w 0xf7a0f2c4a900ee 0x126407f8119065a 0x77c30d84d70b76 0x46c299804305ca) (w 0x12740d083cb0202 0x1f40f284a900ee 0x1dc080407d83ca 0xa5c3cf40778796))) (q (q (w 0x1f403b81198952 0x190a03bc3ff0796 0x150c0b2407d814e 0xf620b2c1a10292) (w 0x177c09941df8fbe 0xffc38887dd01ee 0x10c24d87df0952 0x46e005872f0236)) (q (w 0x79627283b909b9 0x10ca0efc49b03bd 0x55c22a82d906ae 0xae412b84d1099e) (w 0x8042cf84af0d9e 0x50e0d3814282af 0x131c0aa82b30b5d 0x1bd4343825d04b2))))) (q (q (q (q (w 0x193c38e85a083d7 0xb9624d86f683db 0x124a196c4a31025 0x16541d983b506c6) (w 0x11b438284e48773 0x9d439b43d9895a 0x146c15884fb0ba2 0x130a13ac4310c3a)) (q (w 0x4ee10182570276 0x67416383e50395 0x19a41c78275067a 0xa44144858b0cce) (w 0x162418e8274867b 0xcf411a84cb0eda 0xa7a13ac2890522 0xb74168841304ee))) (q (q (w 0xacc39f42778a5a 0x13e2159c2b10ba2 0x16bc13b82d10f62 0xd1419f831d063e) (w 0x14643a785450b4a 0x169213bc51b0a3a 0x175219ec58b02ba 0x13ac124438f87fe)) (q (w 0x5a60b4844c8493 0x16ca14ec0430539 0x84c3f543e5893e 0x104e04a84d887e3) (w 0x1fda219c3a90a7d 0x12a41fd443b870e 0x139c25c87ee87f7 0x124e2038778889b)))) (q (q (q (w 0x126625285bb0cb9 0x12342ec815f07e9 0x4fc2e2415f8942 0x1312265c2070ef2) (w 0x203a268c4b106ae 0x135e2558009014a 0x1c1a26cc4af0bf1 0x1c3a299c4a30746)) (q (w 0x2d42cf453f8116 0xb3c2d240b38166 0x5741f740b585a2 0x200c3ff42d182b2) (w 0x151636286c687df 0x19022d9c4e90d15 0x175612087a10e4a 0x177e20887750ef1))) (q (q (w 0xc1e18380d3076d 0x73230dc27107ad 0x9f419845e98bd2 0xfbe24083ee84fb) (w 0x112e22585d909c9 0x123c18d86db09c9 0x4cc2ec85008903 0x8140f583b68a03)) (q (w 0x89c27b41eb86d2 0x7ae06d81ea89ef 0x18860c884010b65 0x1af208ec0370239) (w 0xba401f46418556 0xed409c8792807f 0x19fc1bf82d50b2a 0x35412d854909a6))))))) (q (q (q (q (q (q (w 0x18942ac41398462 0xba61d287c884b7 0x1e21bfc2b50979 0x205203cc3cb07fa) (w 0x12e426f44bd86a6 0x8d40f144d38942 0x4ca0f1c4b7033a 0xd3c00541e983d2)) (q (w 0x9f61b9827c869f 0x2a10dc21b0ab1 0x1d9225bc0910116 0xdd41e0462581ce) (w 0x140c27243c181be 0x10ee1b4843a8a07 0x29c321c0a50015 0x193610487788c93))) (q (q (w 0x1562327c6810ab1 0x126c348465d8d52 0x1de409f81b68cd3 0x8fc2d7467f840e) (w 0xd9c3bd4237846e 0xb8617083148d03 0x134a18ac4710d9d 0xb041704471873e)) (q (w 0xb8613885c28583 0x6ca2e1c2030a39 0x19241a74315862a 0x17b606585ec869f) (w 0x9a057c0af0171 0x2340e040b9878a 0x10242f2468b834a 0x156404986b88bcb)))) (q (q (q (w 0x28c14583448d47 0x3b60a980ec8517 0x12cc051801309f5 0x67c0d881b306b6) (w 0x28e0cc85cd039e 0x3c620f813501e1 0x1bf2003c0071011 0x1eb4305419f8886)) (q (w 0xc941ae41b18c1a 0x1a5c1e785c8839f 0x8142b643458812 0x206c26c435b8afa) (w 0x15621aec4af0c5a 0x7cc3c340938126 0x12ce27e87e083e7 0x182e10387c70985))) (q (q (w 0x11f43ff87c107dd 0x14fe1ba853e87df 0x156227bc22109ed 0x6c42ac4215842a) (w 0x102420582788363 0x119c25685e08c1b 0x30c19c45e189b6 0x1a5e1d883b7018a)) (q (w 0xcd231bc6370ab1 0x204219ac47d091e 0x1642f580650072 0xe3409c46a9807e) (w 0xbe144802e8273 0x15622dac5b50ab1 0xd8c1d941a5834a 0x1b3c09b87b68d67))))) (q (q (q (q (w 0x5060fe814104ba 0x15620fec2190ab1 0x6ec2ac40f381e6 0x6fe0df85588377) (w 0x15620e1c1c30ab1 0x84c2ac41bd837a 0x7060e085588427 0x15620dcc1b90ab1)) (q (w 0x2342ac41dd83ba 0x25604a8558811b 0x156210cc49f0ab1 0x3e42ac449d893a) (w 0x6860d0855881f3 0x15620d1c1a30ab1 0x3fc2ac40fb81f6 0x127e2e7855881ff))) (q (q (w 0x1fa108c2110ab1 0x197c2ac407f835a 0x5260a485588b9f 0x1562098c1ad0261) (w 0x8c2ac465f8d3a 0x16e62dc85588047 0x156218cc3190ab1 0x1c842ac469d8d82)) (q (w 0x1aee35d85588d73 0x156217ec2fd0ab1 0x122c2ac463b8c76 0x94612885588917) (w 0x1562106c20d0ab1 0x1c7c2ac40898112 0x1b063d985588d7b 0x15622d4c5a90ab1)))) (q (q (q (w 0x1ce42ac43f187e2 0x104e20985588d8f 0x156236dc7450ab1 0x6b404b43e587ca) (w 0x194e3298558812f 0x15620b2c1650ab1 0x6b400241018202 0x6b63238558800b)) (q (w 0x156203bc0770ab1 0x1a2c2ac45538aa6 0x1e603c85588c8f 0x1ce19080730fc5) (w 0x8de1cd8393046d 0x187c0f0867d0f01 0x16ac3bc842b08b6 0x78625787890b4a))) (q (q (w 0xc861c9839b0981 0x10ae2b186dd0acd 0x782260c1f50b85 0x156621281e18812) (w 0x3ba2e1c4af0ed1 0x19942f28679002e 0x98c27240ef8812 0xe9c26d426389b6)) (q (w 0x17aa2f2c4a30972 0x302332c2ef00c2 0x13dc1f040af815e 0x56c0ae85cc8183) (w 0x57619282ac82b7 0x1a921f0c0431009 0x2340df4487890e 0x197e324865e8cf3)))))) (q (q (q (q (q (w 0x131c26284530c51 0xa3c303833e88a7 0x1bfa19fc383084e 0xbd40bd44c789ce) (w 0x55428f85af05ee 0x16543598699045a 0x1bbc0a085ff04b2 0x5ee1c3820101aa)) (q (w 0x1afa116c38d05a9 0xb3c3aa42f586ee 0x131425883b703d6 0x8c409d41eb86d2) (w 0x2941a842cf895e 0xce217bc4ab0656 0x99a28fc5cd005a 0x108c176425384a6))) (q (q (w 0x403887fc85db 0xc7c3a340018332 0x17320e4c5450392 0x1b6a11dc23b0fa6) (w 0x1ae410d8327079a 0x75c08986bb0016 0x86425281a10d8e 0x16c4321432785fa)) (q (w 0x12942d481d68a8b 0x5140eb45958342 0x16ec01a80f3093e 0x684252832703b6) (w 0x1572193c1130432 0xe5416b46078c06 0x15a205ac0b5085e 0xbf42a242d78c0e)))) (q (q (q (w 0x15521cac1a10d7a 0x1a7c2fd454581a6 0x18c42b446078956 0x16fc1984629848e) (w 0xbf4010801f0412 0x12bc12087250baa 0x155c1a982470ad2 0x2c314837b0782)) (q (w 0x181c05280a703a6 0x91c2b4821f06a6 0xbf431e855e85fb 0xbf61238569043e) (w 0xbf41e0c69b0ac1 0xbf61238569043e 0x159a2dfc63d0ad1 0x1a6c2b084ed0ab2))) (q (q (w 0x158c17e821f0aca 0x53a2acc2470ad2 0x8400c827d083a 0x454335834f01ea) (w 0x158427683530646 0x16fc2af85590d36 0x87c17e825f04c2 0x6612385690f42)) (q (w 0x126c1e587af0f89 0xd4c40187e48043 0x157c18484ab0646 0x108c1bd839908ce) (w 0x1adc20b85ab0b16 0x159a12fc56909da 0x842b2825f0e1a 0x91412087a10032))))) (q (q (q (q (w 0x661238569043e 0x87c00c83c10ad1 0x24c0de4019848e 0x8042ab81a10432) (w 0x157426281f1040a 0x1582010c4af0032 0xb5c340855f0b6a 0x81410081f50aae)) (q (w 0x14f2120c4c90aba 0x1ca41d78525101a 0x9643bc82570572 0x10bc01083570482) (w 0x162c2d584310276 0x12bc00c855d043e 0xb5c1ca855e8043 0x1594264855d02ae))) (q (q (w 0x8600c821f0042 0x16d42d783670ac1 0x13642ab879d0c3e 0x157c2b1835d0812) (w 0x159416b80770f06 0xb64212842d02ae 0x1324010858b0b56 0x8600c855d043e)) (q (w 0x86404982110b71 0x14742a0836c8277 0x5c425882b50483 0x1dbc36787b50f3a) (w 0x804215825901aa 0x16ec09a824d0276 0x102439d855708a2 0x157401085690ac6)))) (q (q (q (w 0x17ea122c21f0032 0xe3c2b081690c92 0x96406a87610fb2 0x842b484a5043e) (w 0x157403b820108a2 0x13d426241698032 0x5a60b4824484bf 0x1cbc3ec87630cb1)) (q (w 0x126c0b4811507fe 0x15a42dd82450796 0x199415141698042 0xcba122c049009a) (w 0x5741388641077a 0xc3c3a48537055a 0x1144122806d05de 0x1594144837500b2))) (q (q (w 0x22c23f85f082bb 0x12400584d50542 0x1b431383c30066 0x57418583a50bd6) (w 0x158402c83750512 0x5dc0bd80cb0aaa 0x1dbc12c855702da 0x129410f820103fe)) (q (w 0x842b485bb049a 0x642ae81690aca 0xc9c35d40498936 0x12436086b903fa) (w 0x6401085690b76 0x5ec25888268093 0x155c09d86cf0f6a 0x102433887f90e76))))))))) (q (q (q (q (q (q (q (q (w 0x93410f80490ac6 0x5a42b280210ad2 0x902024c0190aba 0x5c425882b501aa) (w 0x1dbc36787b504b2 0x1e74058813b0402 0x19c42ae85630812 0x8440dc408b8ac6)) (q (w 0x2a058c0ff0126 0x163c29f80b90dce 0x15542b083530d52 0x5b40bb80cb01aa) (w 0x2c4100876f04b2 0x87c04583230936 0x15a42dd8135049a 0x15740b485650042))) (q (q (w 0x126024855f0032 0x124045c73b0aad 0x12600c855d043e 0xba41d283610bc1) (w 0x1b4019806102d6 0xc4c27380590bd6 0x3440b685610aaa 0x96412b80cb01aa)) (q (w 0x1e42058c73b0aae 0x1a7205cc3b905e2 0x8040d08557049a 0x157410f873b0162) (w 0x16ec12684a50032 0x1242b380210ad2 0x2c61d183f28043 0x146a07fc22b02ad)))) (q (q (q (w 0x1f541fb413b8efe 0xc143cd415d87ea 0x15ac2c6857282d3 0x13b40c1826e82e3) (w 0x5ee0d281be82ef 0x6f20c1c1a303dd 0x90a0f7c47d0922 0x97c29d41ff81e6)) (q (w 0x195416f84688483 0x13a43368439008a 0x1234175404587fa 0xafc15683a9068e) (w 0x19542a886210802 0x91621c84e90bca 0x53a076c0ed0b99 0x4c3b9414f831a))) (q (q (w 0x97e19c851f031b 0x6840eb810d0421 0x16441280ae8423 0x60a02cc12f03fa) (w 0x7bc099800b00f6 0x844086805903ba 0x2242d485950386 0x142a02cc557094a)) (q (w 0x75c2dd818701e6 0x155402c8113009a 0x32c0d080cd01a2 0x3342ab4059894a) (w 0x22606a856080f7 0x16416b85b50abd 0x16c202cc08904aa 0x16403d40af8342))))) (q (q (q (q (w 0x1ee26886b280b3 0x602066c2190c8d 0xcac26b40d181ba 0x60e23d83ee8303) (w 0x5720eec2010629 0x1224240415d8942 0x98625787ca8423 0x115a05ac28f0169)) (q (w 0x7a40f7426f8816 0x526248847d0292 0x12d20f4c0090cdd 0x3ec1ef427d86c6) (w 0x644093428f893a 0x129410e81d68543 0xad6201828e843b 0x131215fc11503a9))) (q (q (w 0x3dc09142d7895a 0x74335800a85bf 0x70610c81c0803b 0x138a174c1150c71) (w 0x14d43d082990086 0x13b4201846a8533 0xcc03442eb8322 0x65c0e0403380da)) (q (w 0xf2c1ff83da80db 0x7e427f41978936 0x4541cc85a685fb 0x183c10f855b0aca) (w 0xc161cc85390c7a 0x55a185c0fd0241 0x1e24190430f8462 0x12bc212870d0c1e)))) (q (q (q (w 0x44c05381d4862b 0xc86123826c814f 0xc9e1bb827b0661 0xcae29d80810689) (w 0x6f21a3c2470cbd 0xd3e10c83330dbe 0x7540ed8143024d 0x75408681328287)) (q (w 0xd762a185bb034e 0x1ee2017c399005d 0x95c33386c501da 0x3b611381990a3e) (w 0x89e08a8401024d 0x5600b80150369 0x72200bc1f90335 0x3243c7419b838e))) (q (q (w 0x492064c7470b12 0x10c42d541258286 0xfac1694143845e 0x187426785a10b4a) (w 0xf4a0e3c4af0792 0x1e82075c41101d6 0x91c16d41c981e6 0xb4e12380a6845f)) (q (w 0xb6e21f843308d1 0x195c0c1849107e1 0x128c21f83a904c6 0x43410e436d84b6) (w 0x7fc0dc421d8882 0x44421e41ff84ce 0xe842f341118802 0x105c0c4846a8743)))))) (q (q (q (q (q (w 0x3ec1ee41898806 0x14cc38c43bd8806 0xef21e0c4a30746 0x11821dec7df082a) (w 0x175c0af43c387fa 0x16b20afc43906e2 0x138413584bb088a 0x3840d8426b89be)) (q (w 0x4cc07b841a8363 0x11f425d82ad088a 0xf2c26f84d309c2 0x9240a4826286e3) (w 0x14cc17386bb06de 0xc8c1a987e50782 0xf020a4c3a30946 0xd4c3f284e105ce))) (q (q (w 0x1b4a124c3a30646 0x98e35d83330586 0xb0e0cf84710559 0x9b400283bb0905) (w 0x137c30981850156 0x12440d481a70266 0xba4355820f03aa 0x91c16184a1022a)) (q (w 0x1460878050800b 0x16cc30283090559 0x10e422684010322 0x12f41e382ac8157) (w 0x127a087c3530c56 0x64410682670392 0x1ac1608064834f 0x108c39a845d02da)))) (q (q (q (w 0x1ae07c81be80cb 0x10120bac175054d 0x49e08f812701f6 0x123c38586d10695) (w 0x72625184df09c2 0x2e2160c0590ab5 0x55612c81550d32 0x1a242d7434b903a)) (q (w 0x1ec11080c10772 0x8043818141103a 0x208400981990d8a 0x1b943b5407b8f86) (w 0x11bc239831d0d9e 0xa2416880c90446 0x1b3c22a83e88183 0x30423784730ede))) (q (q (w 0x41c2c840c18192 0x185204fc28d013e 0x155c123822f043a 0x19ea064c4e90ab6) (w 0x5f43a985d90846 0x41e132816d030a 0xa94007800d0369 0x5c28c400d802a)) (q (w 0x26c08284f90356 0x90c19c85cd026a 0x12fc319400f843e 0x15ba00ac36306ce) (w 0x74c0a241ab8b0e 0x74e0c787d0828b 0x14c40fb804b09f1 0x1a840f9404b8b5e))))) (q (q (q (q (w 0x1c242cc81530a3e 0x7ce2fa80d50452 0x57431f80430249 0x12841e583ff1046) (w 0x12443094043822a 0xd9c0ba412585d2 0x97411183570716 0xc0438d86e3076e)) (q (w 0x13dc28241f781aa 0x4009808704be 0xa2c3b685108003 0x16741c387230472) (w 0xc43c3421d801a 0x18b4051877f08de 0xc610084091016 0x2e2051c3ff06e1))) (q (q (w 0x1d7434c881d0406 0x1c52110c0d50b32 0x3140e84223858a 0x1dac3d341d18762) (w 0x30c3a681cd033a 0x74406283810716 0x68c19440c38762 0x74640e80b8818b)) (q (w 0x19da117c36705fd 0xf0c156423983f2 0x97e21c84e7089a 0x7241a680990e59) (w 0x2a0e4c3230946 0x156a132c04d009e 0x15742b085670442 0x80c0fa80148443)))) (q (q (q (w 0x22418083b703ee 0x15742b085670aca 0x17fc0a0834a83eb 0x1a842e581d08407) (w 0xa3611487090d32 0xa320f5c20503d5 0x15842ad85650112 0x1041a842058aba)) (q (w 0x1a4c05c428d8a9a 0xa9634c881d0d86 0x19ec23e84ad0481 0x8042ad8339043e) (w 0xcb404c83530646 0xbfe25187e505ce 0xf6423e862f0989 0x159c02482010cf6))) (q (q (w 0xc8c17f86490aca 0xb9c1418353065a 0xf042ae84a30fca 0xa7a024c3530646) (w 0x15ec2bc865b08a6 0x159c0f8845285ff 0x3ec13f800b019a 0x86419983610c02)) (q (w 0xc8c1a985330d76 0xf5409f843484ff 0xa7a09fc6710d1a 0x132409f81ab04fe) (w 0x1a1c30082710b6a 0x1aec10c833306c2 0x4fe19183530a66 0xb2c09f85870ae1))))))) (q (q (q (q (q (q (w 0x16d41a983230782 0xccc1b085b505fe 0x1aec10c860104e2 0x4fe1a983230a66) (w 0x15720d5c5530c91 0x86435d81ab027e 0x14cc3f282830092 0x128c0fa832d06a6)) (q (w 0x5c00a40498646 0xf242b1413f8a76 0x204039866908f2 0xf6413885fd027e) (w 0x664251833b0bc6 0xda41b08301001a 0x8cc3c2851c80e7 0x13cc19c810507ce))) (q (q (w 0xa1c1a882a70132 0xda400780730506 0x27c34b836706c6 0xc0400683230946) (w 0x156c2b385610aca 0x7242ad400f8092 0x124007835309d6 0x1b943bf8268801f)) (q (w 0xf2420486b101d6 0x155c04887bd0ac6 0xd841b3836306d2 0x43436440738602) (w 0x155c02780650c2a 0x32c0678555020e 0x2c03983b7060e 0x12416982470302)))) (q (q (q (w 0x159c2b083010aca 0x2441bc4065801e 0xa74324832f066a 0x9c423e849103b2) (w 0xa0c17385e30cf6 0xaac15483230946 0x13c02a82e28123 0x33c2aa8557031e)) (q (w 0x1cc1db83070196 0x19404882f70016 0xb4c12385610602 0x3c2b280490ace) (w 0x154275824880ab 0x124251800f048e 0x5f4121844a801f 0xe40934055830a))) (q (q (w 0x49a01cc29b0a9a 0xe41a8828d006a 0x3ec2e4856280cb 0xf940df81f101ce) (w 0x2a4039c219034a 0xe41a880650d76 0x159c19184a300aa 0x1d4c18b82ec8073)) (q (w 0xd4093816d031e 0xa541a880410076 0x158a02ac3230946 0x155c3de836904a2) (w 0x2c07c86a3081a 0xe402a86bb00e6 0x12400785670ac2 0x15627581488073))))) (q (q (q (q (w 0x6841068637068d 0x3c10c80550072 0x17ca007c4a30092 0x7da01cc03b006a) (w 0x36c0f5403b8402 0x77c03f835e8093 0x158c1ff83cb05ca 0x1e1a02ac4070812)) (q (w 0x90c2e6851f026a 0x108c0ad84e5043e 0x1a5a032c77f08b2 0x128c032805506c2) (w 0x15618083e30646 0x1f7c334862507bd 0x5e4371406587fe 0x4ac16c82cd0a42))) (q (q (w 0x1dfc22c815b086e 0x1ce18084090d62 0xffc0ef82c900c9 0x17f415680730ac6) (w 0x11f424684ad0972 0x9541f184c900aa 0x140a02ac567001e 0xce4279821f0206)) (q (w 0x110c14983510132 0x156c02a83230946 0x1562b0800f0442 0x12e41af807f05c9) (w 0x126c19184a300ca 0xcac2b140658796 0x157436a820100ca 0xc8c1a986110ace)))) (q (q (q (w 0x1962ad8055001e 0xdcc36b82bd077d 0x13ac26f82c308fa 0x156c19c821f00ca) (w 0xc8c1a986110946 0x1541968099001e 0xa5c0d4800a80ab 0x128c32483510f4a)) (q (w 0xec2b34065822a 0x158a01dc5610aba 0x19d40f885670de6 0x1a441b083c501ca) (w 0x47c132801b003e 0x1114280818501ea 0x1ddc24a838f0886 0xba4032866b0d92))) (q (q (w 0x454191803b048e 0x77200dc055001e 0x10ac13883310102 0x1b542b182010812) (w 0x4942ae838f0ace 0xd4c308832d0c92 0xc8c00780550036 0x1a4430d85628037)) (q (w 0x24c1e280e701f6 0x1562b382190d46 0xc042ab8369100d 0x90c27240658ace) (w 0x15407981ef0886 0x19435182150126 0x3c25182210ac2 0x184413140658036)))))) (q (q (q (q (q (w 0x86419183530a66 0x3c00d839500ca 0x9e41778188801f 0x152c29581ed0ac6) (w 0xbc413e852d0a62 0x6e22884c9103a 0x32c06986a90aa9 0x64414185650036)) (q (w 0x189405f406589d2 0xddc20c805d029e 0x12e421f82ad0db2 0xce410f84df09c2) (w 0x156c03283510132 0x4bc2748323042e 0x17600784a30d4e 0x6e2ab80cf0035))) (q (q (w 0x155c06782330171 0x12e421f82ad055e 0x87c0ac84df09c2 0xd4404c833909e6) (w 0x156c2b2801b0506 0x4d4274832300ba 0x158400784a30d4e 0x354101401b840a)) (q (w 0x1962ba805d8402 0xf8c03281f30ab9 0x6c2b0800f048a 0x12400087c28037) (w 0x47a000c55d1042 0x136c026843f051a 0x39404a84910016 0xf940ff86a30376)))) (q (q (q (w 0x1a9c10980f30b9e 0x128c102819109d2 0x6c00782190646 0x121c08885d88123) (w 0x6f2054c43909e2 0x13040a881330346 0x2a410f825903e2 0x24c12282190946)) (q (w 0x70424884f08153 0x2a4079824f03fa 0x9f440e8093054e 0xb04024856b05e2) (w 0x3c00d82450aea 0x1b40e540bf8122 0x2e4054815301e6 0x1a840f88093054e))) (q (q (w 0x155c178827d103a 0x8a438485990d32 0x9142ae858701aa 0x6c04880bf001e) (w 0x4dc000401b8ac2 0x62ad88210bfe 0x8040a0815504b9 0x246044881d00db)) (q (w 0x1eac104836905ad 0x7142ae84e90192 0x158400d800f0122 0x2a627483208123) (w 0x2e610c86bb02c9 0x294005809500d5 0x8640d080af0172 0x128c00d80910c9e))))) (q (q (q (q (w 0x1c04b401b801e 0x12ec0bf82db0806 0x10fc33084db06ea 0xcb419183c10306) (w 0x1e27384a306a6 0x25c02b804f00cd 0x91c0bf818901c6 0xcb4003824b0b76)) (q (w 0x139c1248183021e 0x1f942998811007e 0xf0433083750946 0x1e1a983230162) (w 0x1c1b686bb0435 0x10fc33084db06ea 0xd4c29980b10782 0x128c007801b09ce))) (q (q (w 0x1242ab40078646 0x1dc42b3400f8aba 0x19a200dc5610aba 0x1942bb403f8fbe) (w 0x22403d8000809f 0xe8c027855d0ac2 0xb942b14001800e 0x1fc25d80730aca)) (q (w 0x2f40f48207002a 0x20430a853b002e 0xf402380bb00be 0x9542648009009a) (w 0xf60c783610602 0x21c3bf85070a31 0x1024405853b02a2 0x158c0f8861500de)))) (q (q (q (w 0x16c01f82f50176 0x1c1d483a7055a 0xa5c2b2403f8aae 0xe41038015007a) (w 0x20425b853b002e 0x63c02d800d007e 0x33c1b085550aae 0x1b8c06180cb01a6)) (q (w 0x156c2b085670602 0xe8c1bd83230946 0x1c1d483a7055a 0x198c030400d8002) (w 0x16c06e803300d2 0x6442de85550622 0xda42ab401589d2 0x543fa837b0766))) (q (q (w 0xdec1d483a7055a 0x6000800d000e 0x3600383a30ac1 0xe8c01d40018002) (w 0x4343354039800e 0x16c0e980bb0c2a 0x1b8c06580d30aaa 0xab41bd83c5096e)) (q (w 0xb4c00383a9074e 0x401c82470ace 0xe42fb85568073 0xe8c2b0800706f6) (w 0x2240364039800e 0xab415783a30aba 0x3400383a9074e 0x32c35a80c88077)))))))) (q (q (q (q (q (q (q (w 0xec0c880a9001a 0xdec00081c50072 0xdec00d4001800e 0x1192006c0070746) (w 0x130412e401b8802 0x6c2b282a50d86 0xbbc3488193058a 0x24c1bb8555054e)) (q (w 0x16f4178827d076a 0x158c06a80490aae 0x864157837b0aba 0xab4000800d077a) (w 0x158400383a9074e 0x155a006c0070746 0x159c37180cf00aa 0x400383a906f6))) (q (q (w 0x542ab401b801a 0x96c06583b306d2 0xe9c156837b0036 0x400680070752) (w 0x600383a30ac2 0x156c00c81d30a89 0x59c26e40078aba 0x362db81d50922)) (q (w 0xa4c00581630615 0x14d408c866b07ea 0xffc25583cb022a 0x6e06f810e802b) (w 0xe60fc82070a31 0xcc034816b0329 0x9b43d0814b029a 0x13b418980e10316)))) (q (q (q (w 0x48408e81288067 0x4b422382988077 0x12a408a87cf07ea 0x185201ec3cb07fe) (w 0x37c13584e1088a 0x1201fc4a109d6 0xe94006400589d6 0x1eac24885b6801b)) (q (w 0x3600684eb048e 0x12a408a84010f7d 0xf842468160808f 0x13e1fc83f50b2e) (w 0x12bc2cf87670985 0x183421385c680ab 0x23a02bc45f08ba 0x1cba02dc391015a))) (q (q (w 0x61420f405f8506 0x1d7a030c12907b6 0x168c1ee4065875a 0x62407b841705de) (w 0x11242f440678512 0xdf41c1854680d3 0x1b62c9856880d7 0x5401e406f8ac2)) (q (w 0x155c27780d0802b 0x15742ee86e90aaa 0x156c2b485610ace 0x15a42b0813900de) (w 0xa243a08634807b 0x157c181856680df 0x1ce2b0803d0002 0x108c1fd83490d91))))) (q (q (q (q (w 0x158c24a840908b2 0x45402182e9057e 0xc043ab821d0ab6 0x42af85610ace) (w 0x2242ae8565007a 0xd8c40b404380e6 0x9bc349813a80e7 0x15c259852b0c96)) (q (w 0xa8c00885310a5a 0xb400181088023 0x10a4342806307da 0x116422f846d0686) (w 0x102c11782fb0472 0x1d24151801106ce 0x1cc021833f0512 0x159c2b0855f0602))) (q (q (w 0xb7a008c03d0002 0x46c1928501030e 0x1f7422187630012 0xffc3a8872f02ba) (w 0x12841e5849b071e 0xb442d54009822a 0xacc33f861d0b5e 0x5c14480b5099a)) (q (w 0x173428f810a802f 0x8ec01c850f047a 0x9a016c4af0a76 0x192426c836106a6) (w 0xafc3bb87e90ac6 0x156c0108115002a 0xb400ac4c90ace 0xc1400885650abe)))) (q (q (q (w 0xa2c3f340278ace 0x2841bd859d09e6 0x81c2ab8757007e 0x156c29d820903f2) (w 0x15a400080050abe 0x9e0088565004e 0xd4c191849b0481 0x15a425785570412)) (q (w 0xbf43c3402d8002 0x173428f839b0136 0x8ec11e858d039a 0x12bc00a85fd0332) (w 0x159c2af80010ad2 0x159a00ac0110aca 0xf600a8039860a 0xcdc1bd831b0681))) (q (q (w 0x128424d827b0146 0x10e1618373033e 0x137c02bc0a10e79 0x18e27584ad08de) (w 0xf4c01f847300ad 0x130c10481af0aae 0x10c2b1840900c6 0x14275855b0eae)) (q (w 0x5401e85690942 0x159c00880270102 0xc3c2b440058aca 0x15742af80158002) (w 0x17c13b4027800a 0x176c2ad85630816 0x19cc3bc8261044a 0x15940ab84af01fe)))))) (q (q (q (q (q (w 0x157401382010ace 0x1e74078403d800a 0x65c1ef8407058a 0x158c1e583ff0936) (w 0x3b407380130062 0x15942b387c31042 0x65c2b140318402 0x6dc203840901ce)) (q (w 0x155201fc20103ba 0x1d4400484230e26 0x5d2004c4a10ace 0x10e22c845b05e6) (w 0x12c4021842303c9 0xd14139879d095a 0x158c21584090c5a 0x8401f80810012))) (q (q (w 0x15a425080310ab6 0x9c19d8201007a 0x442b280050aba 0x17f411b40058ace) (w 0x183c257870d0f12 0x157c0008569084a 0xe4004c0050ace 0x1d5c050806e804f)) (q (w 0xe600884eb0063 0x1401c82bb0ab9 0xe601385690012 0x13ac03780990019) (w 0x841f180110aba 0x156c2528009000a 0x302006c0270ad2 0x159c01c800d0402)))) (q (q (q (w 0x1f2002c009000a 0x48400e8119092a 0x45420081910542 0x81c20887788013) (w 0x1dfc3b38238801b 0x6e276801a8023 0xb54268839b0021 0x4036401183f2)) (q (w 0x1574004855b003b 0x9e00285650abe 0xe600d87010aad 0x242ad80270ac2) (w 0x142b2855f0aba 0x14ec09e81b4807b 0x157c00a803c807f 0x134428f804a802b))) (q (q (w 0x167c1e782b90f16 0x158c2c6823d0b8a 0xb410480850c9a 0x158400d83530aae) (w 0x8ec00a8081004e 0x156c0008569095e 0x15942af855d0012 0x242ad84cb000a)) (q (w 0x15a42b280050aba 0x15a4187855f0002 0x188c004c55f0002 0x11c3eb8596802b) (w 0x45400c82270e4e 0x15740c884010ab6 0x142b2833b002a 0x17b42b040158012))))) (q (q (q (q (w 0x1d0c05582ef0eb6 0x13a42d9875708c6 0x6442008439008a 0x142b2833b0aba) (w 0x542b440278012 0x243018015804e 0x2415d8014804f 0x454010804e802b)) (q (w 0xb621c84a10802 0x15a401680150ab5 0x1594004833b004e 0x742af4009800a) (w 0x7601c8004802b 0x214041809f09f5 0x146c002801b0aae 0x6e00085690eb2))) (q (q (w 0x7e40f180c70399 0x7400d82350f2a 0x42b480150ac2 0x240cc855d0abe) (w 0x1a043758006802b 0xe3411f85a503a2 0x942ab822d0d36 0x1e00480010ad2)) (q (w 0xe84156844f0619 0xd4c1ce8361080e 0x824098859f0ef2 0x174c276855704ce) (w 0x241f180070ac2 0x140c880010ad2 0x156c00c80a70956 0x1e2af80150aba)))) (q (q (q (w 0xd642d783af0d29 0x56257838906c6 0x8c42a780110b85 0x1b3c100859f0572) (w 0x540008569095e 0x8042cf86cf0572 0x240038143095e 0x1e2af80010ad2)) (q (w 0x12ac05281a90f45 0x6e1e480ea8023 0x4a400f849307b9 0x6c2b1840301fa) (w 0x6405380110016 0x64410384cb0ab6 0x15a400480050aba 0x1c09a855f0002))) (q (q (w 0x42b48007059e 0x1cac2d540078abe 0xa2415980b504ea 0x1454286802f099a) (w 0xa2405a82b3099a 0x1a008c009000e 0x1427480090062 0x137421186448037)) (q (w 0x16dc0ea84910206 0x64252806f0132 0x15a4274801b0ab6 0x2400380050022) (w 0xbbc17540118aba 0x14a41c282790ac2 0x13f42ad8563080e 0x3415984cd0ef2))))))) (q (q (q (q (q (q (w 0xa2400280b50996 0x2400882070aba 0xb642c4400d800e 0x11b4237880107d2) (w 0x1ccc30580e90562 0xa4401f85c5013a 0x6610382890332 0x26400c835d0ab5)) (q (w 0x15a4274824300de 0x15740088135001a 0x360038009000a 0x1ea427c80d70a45) (w 0x66c333870304ae 0x1f0c41080130b82 0x8040cc82910d8a 0x1e3405b80548023))) (q (q (w 0x50c00b852d002a 0x2d415984cd0b3e 0x192009c2010512 0x18d43a386cd0562) (w 0x1943f640158512 0xa242f781b30037 0x142400d87ba803b 0x740388289031a)) (q (w 0xac357401b802a 0xab421f801b0422 0x740408327039e 0x5600a849b0512) (w 0xbe41b382b7053d 0x8400a85628037 0x4c2b480110ab6 0x954007800508a2)))) (q (q (q (w 0xcec1d583550092 0xa2400682010036 0x6ca007c009000e 0xc7c34787170ff6) (w 0x1ac2c4863508ee 0xa24024801b001e 0x1c00680130402 0x3e00284510012)) (q (w 0x1df4156842308c1 0x19c24c837b073e 0x137200ac4e70806 0x19442118103090a) (w 0x26400a85630df2 0x158427384c700de 0x4c2b484a5001e 0x1144008855b0042))) (q (q (w 0x340048007000a 0x4602e800c801f 0x133400b80b300a9 0x182a009c201016a) (w 0xa240cc80190686 0x158c2378796802f 0x131c1bd80150b12 0x5c2ad80210932)) (q (w 0x1584009856909ce 0x3c09a81410022 0x140048007001a 0xdfc207868c800b) (w 0xe940af86fa800f 0x26273825f0612 0x2d420884cd0b5d 0x4cc00280c4801b))))) (q (q (q (q (w 0x145c08882b50fbe 0x127425383cb00f2 0x5ec005400f800a 0xf9431f800a8023) (w 0xa3c162871500c2 0xf2c1ff8197071e 0x1407d849d094e 0x6b4046800a8027)) (q (w 0x140d080af0d72 0x15842da808a802b 0x8ac09c80050abe 0x14200cc55d002f) (w 0x48401d812901c2 0x644276810f0826 0x1407d800f0806 0x4c18a8564801f))) (q (q (w 0x1b842b0800f0ace 0x157c00c86a30aae 0x188c00280fb038a 0x122c31f863a801f) (w 0xa3c162871500c2 0x4e1e583ff032e 0xffc0cb822307bd 0x6600280fb093a)) (q (w 0x4a401b86bb0021 0x100c0c884130242 0x4600280fb093a 0x4407d849d0025) (w 0x166c2b04013800a 0x3c2b480010abe 0xc0406c80028037 0x1a8c2b385650aae)))) (q (q (q (w 0x6c2ae80110026 0x15a4000855f0ac2 0xe00280fb001e 0x100c00487f10ac9) (w 0x157a004c0010abe 0x462b480010fe2 0x155408b804d0245 0x3340b481470202)) (q (w 0xa3c20382c5083e 0xf2c1ff81970032 0x242b380110aca 0x26002856901f6) (w 0x28414487f300d1 0x157400984eb0aca 0x42af80030012 0x16a001c00f0ad2))) (q (q (w 0x157a004c31d06ca 0x3e2ab80010876 0x1a8a008c1a50cf1 0x13ac0d84013800a) (w 0x4600280108033 0x6e205836b0ba1 0x156a00cc0050031 0x44c35d4015802a)) (q (w 0x156c35c802103aa 0x144c261401d800a 0xd0c23986cd05b2 0xa243a380290c12) (w 0x15940f886bb0c6a 0x1dc36086b90132 0x542af855b003a 0xa02001c003000a)))))) (q (q (q (q (q (w 0x6c257863d0012 0x6e00281ba802b 0x70a00ec005037d 0x140de401f800a) (w 0x9e0028212804b 0x24a014c0050371 0x14046402b800a 0xbe0028094805b)) (q (w 0x682018c0050431 0x1424f4037800a 0xee002821a8073 0xc62011c0050045) (w 0x1434e403d800a 0x10e0028636807f 0x16d2022c00504a1 0x141f24047800a))) (q (q (w 0x12e00286528093 0x1aea026c00502c9 0x1432e404f800a 0x156002821480a3) (w 0x3e202bc00501dd 0x1402c405b800a 0x17600280f280b3 0x69a02fc005069d)) (q (w 0x140574061800a 0x16002820c80c7 0x1572012c0550049 0x2a032c5610272) (w 0x10e01880490086 0xc4017805b0039 0xb4052804c803b 0xdc031801d0016)))) (q (q (q (w 0x156a016c4ab0062 0xa2026c0510b26 0x14021402980b6 0x10e01b84ab00c6) (w 0x13602686e10aad 0xa6005802f0051 0x92017c04d00c9 0xa2012c0310056)) (q (w 0xbc2b040298092 0x9402d874a805f 0xc01880130056 0x13600185628093) (w 0x157a02dc6230ab5 0xd6c2a44063808e 0x9542ad802d00b2 0x5e00b802f00c6))) (q (q (w 0xb1c0e680750a5d 0x177c0e38531033a 0xe6c25783c9000e 0x1e11e858b0726) (w 0x1592013c02704a5 0x108c2108401000e 0x644013823d0b56 0x132401784ed038a)) (q (w 0x15742b3804d0006 0x13c02f4007802e 0x7c020832306a6 0xdc255802103ae) (w 0xbc25780070ab6 0xb42ba40078abe 0x1540bb8616803f 0x9e0c884ed01be))))) (q (q (q (q (w 0x1a016c047005d 0x14c00640418c06 0x12a42aa87790aca 0x99c030803303e2) (w 0xb5419e821f0ab6 0x155c1cc863d0c46 0xc427680270322 0xbc02680410aba)) (q (w 0x125c0114007800e 0xc02a8375004a 0x1e0038566801b 0x1c21281e10099) (w 0x1f3402385708047 0x5c2013c007005e 0xd4c01e86ad06f6 0x13243e6802d0646))) (q (q (w 0x1c01384a7005e 0x8e0018023009a 0x5c02181c5003d 0x37c006401f8046) (w 0x15f401787cd0ada 0x1c00f8581002e 0x5e301800d8006 0x5200fc05b0019)) (q (w 0x15fc028856f05ba 0x3401780070756 0x36001801f002e 0x1f342ae80510aad) (w 0x1c006801f002e 0x160028028800f 0x1c2af80010ad1 0x2c01d85f0801b)))) (q (w 0x44c01f8015809e 0x15a425281d7021a 0xdc00e80310042 0x9343654017800e) (w 0xfc4a5006e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2089175),(1,229),(2,135252883726470),(3,127),(4,6107619357),(6,86),(7,17114038369),(8,16375906451),(9,12953354397),(10,5172623589183318154807240060616836),(11,15168176311),(12,140202833617041),(13,134153036513444),(14,1458309),(15,17114259631),(16,1564855),(18,12953469085),(21,1286293),(24,245),(27,1499315),(28,134153036554404),(31,11946803357),(34,81371444584540),(36,14497095837),(37,140200686051463),(38,100),(41,55530504822801),(43,4169419074801345331229),(46,1417381),(85,9445881516150925041857),(162,7047507517102942773384),(183,4362461201),(243,67624126308374),(261,62128581353501),(263,140202833617053),(322,51682885623830),(368,1098993767732191301),(488,6778798157),(491,62129185521700),(659,47833118335026),(670,3542193746400837730332),(675,311994743623349231121865490508),(706,1157565304919687264),(707,4362526749),(717,53332152950839),(727,3320765255823988736044),(733,140200551833772),(764,67077793423452),(780,62129655119889),(794,56631157776406),(833,292764215503224854),(841,6778396717),(888,77077913344508114605703313),(915,1040435979809603750),(920,423386197889835030),(971,67076987822125),(972,7248248891)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719865,get4 s2719865 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719865 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x5625280310029 0x16ec02e81450071 0x44c0ed81d7006a 0xc400e803f002a) (w 0x5600f84a5006e 0x159a00fc0070ad1 0x17e406585550de2 0x16bc29e868302de)) (q (w 0xe5c1c8879707a2 0x79c23a819d06f6 0x28411485270e62 0xc2ab83750ac6) (w 0x7c006859b0ac2 0x8e2ad85870ab6 0x5e00183cd002d 0x5c08a80210e4d))) (q (q (w 0x5e0118255006e 0x6c00580350289 0x2e01b80310022 0xf5a008c3550091) (w 0x125c073804505c2 0xc401280130056 0x5e00b855c8027 0x5c1aa8049001d)) (q (w 0x3e1d5801f0002 0x6e2a383970c69 0x4600f820f0021 0x28400480530035) (w 0x156c2ab85550aca 0x2ac00180070ac6 0x42af85610032 0x442b3801f0b0a)))) (q (q (w 0x3c00f8001002e 0x1e10580568003 0x7c10780130b05 0x7ec3cc40098006) (w 0x16bc1cb82848023 0x1c1b280a10022 0x1864029869302e6 0x15842ab80190aaa)) (q (w 0x3402684090ab6 0x3c00f80170012 0x17400540018002 0x45439381db0b76) (w 0x1e01b801d094a 0xf3400a804b0009 0x7c00084a5000e 0x6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  intro h12 h15 h20 h28 h36 h44 h52 h58 h59 h60 h62 h64 h76 h79 h92 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2719865 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u62 Z1513 62),(R u84 Z2680 84),(R u1 Z9 1)⟩,⟨Z459,(R (R Z1761 u97 97) u100 100),(R u121 Z2933 121),Z459⟩,⟨Z929,(R u36 Z2028 36),Z3328,Z929⟩,⟨Z1216,(R u15 Z2386 15),Z4125,Z1216⟩⟩,⟨⟨(R u65 Z67 65),Z1554,(R (R Z2804 u117 117) u126 126),(R u65 Z67 65)⟩,⟨(R u15 Z531 15),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z3036 121),(R u15 Z531 15)⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R Z2086 u33 33) u42 42),Z3546,(R (R u84 Z1037 84) u92 92)⟩,⟨(R u121 Z1265 121),Z2413,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1580,Z2841,(R u65 Z128 65)⟩,⟨Z723,(R u101 Z1935 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z723⟩,⟨(R u21 Z1085 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3749,(R u21 Z1085 21)⟩,⟨Z1339,Z2484,Z1339,Z1339⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1641,Z2906,(R (R Z352 u69 69) u79 79)⟩,⟨Z823,(R u101 Z1987 101),Z3261,Z823⟩,⟨(R u85 Z1157 85),Z2329,(R (R Z3931 u12 12) u76 76),(R u85 Z1157 85)⟩,⟨(R u21 Z1449 21),Z2593,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u62 Z1519 62),(R u62 Z2764 62),(R u65 Z25 65)⟩,⟨Z491,(R u36 Z1773 36),(R u121 Z2937 121),Z491⟩,⟨(R (R Z957 u17 17) u20 20),Z2045,Z3488,(R (R Z957 u17 17) u20 20)⟩,⟨(R u84 Z1221 84),Z2390,(R u84 Z1221 84),(R u84 Z1221 84)⟩⟩,⟨⟨Z88,(R u15 Z1559 15),Z2813,Z88⟩,⟨(R (R Z559 u76 76) u79 79),(R u101 Z1889 101),(R u121 Z3040 121),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R u84 Z1041 84) u92 92),(R u121 Z2102 121),Z3632,(R (R u84 Z1041 84) u92 92)⟩,⟨(R u121 Z1277 121),Z2425,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z141,Z1588,Z2852,Z141⟩,⟨(R u15 Z743 15),(R u101 Z1939 101),Z3211,(R u15 Z743 15)⟩,⟨(R u85 Z1107 85),Z2214,Z3823,(R u85 Z1107 85)⟩,⟨Z1358,(R u57 Z2490 57),Z1358,Z1358⟩⟩,⟨⟨Z403,(R Z1655 u92 92),Z2910,Z403⟩,⟨Z900,(R u101 Z1997 101),Z3299,Z900⟩,⟨(R u85 Z1170 85),(R u62 Z2345 62),(R (R Z3939 u12 12) u76 76),(R u85 Z1170 85)⟩,⟨(R u85 Z1482 85),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1532,(R u62 Z2771 62),(R u1 Z39 1)⟩,⟨(R u106 Z503 106),Z1785,(R u121 Z2941 121),(R u106 Z503 106)⟩,⟨(R u84 Z969 84),Z2053,Z3505,(R u84 Z969 84)⟩,⟨(R u84 Z1226 84),(R u15 Z2395 15),(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩,⟨⟨(R u1 Z104 1),(R u15 Z1563 15),Z2824,(R u1 Z104 1)⟩,⟨Z671,(R u37 Z1907 37),(R u62 (R u57 Z3111 57) 62),Z671⟩,⟨(R u85 Z1066 85),(R u106 Z2165 106),Z3665,(R u85 Z1066 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z1603 u79 79),Z2859,(R (R Z189 u76 76) u100 100)⟩,⟨(R u15 Z785 15),(R u37 Z1961 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u15 Z785 15)⟩,⟨Z1129,Z2222,Z3866,Z1129⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z408 1),Z1712,(R u57 Z2925 57),(R u1 Z408 1)⟩,⟨(R (R Z906 u17 17) u20 20),(R u36 Z2016 36),(R (R Z3316 u124 124) u126 126),(R (R Z906 u17 17) u20 20)⟩,⟨Z1191,(R u106 Z2362 106),Z3954,Z1191⟩,⟨Z1500,Z2639,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1543,Z2795,(R u65 Z62 65)⟩,⟨Z512,(R (R Z1813 u97 97) u100 100),(R u121 Z2945 121),Z512⟩,⟨Z980,(R Z2063 u100 100),Z3521,Z980⟩,⟨(R u57 Z1239 57),(R u15 Z2401 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z118 65),(R u15 Z1570 15),Z2837,(R u65 Z118 65)⟩,⟨Z718,(R u37 Z1913 37),(R u121 Z3143 121),Z718⟩,⟨(R u21 Z1078 21),(R u106 Z2169 106),Z3697,(R u21 Z1078 21)⟩,⟨(R Z1335 u92 92),Z2467,(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩,⟨⟨Z287,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2880 u52 52) u64 64) u184 184),Z287⟩,⟨Z792,(R u37 Z1972 37),Z3257,Z792⟩,⟨(R u21 Z1140 21),(R u37 Z2281 37),(R (R Z3923 u12 12) u76 76),(R u21 Z1140 21)⟩,⟨(R Z1390 u92 92),Z2588,(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1737 u33 33) u42 42),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z441 65)⟩,⟨(R u84 Z923 84),(R u36 Z2022 36),Z3321,(R u84 Z923 84)⟩,⟨(R Z1203 u20 20),(R Z2379 u126 126),Z4058,(R Z1203 u20 20)⟩,⟨(R u62 Z1507 62),Z2645,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u62 Z1515 62),(R u84 Z2686 84),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z465,Z1765,(R u121 Z2934 121),Z465⟩,⟨Z936,(R u36 Z2029 36),Z3352,Z936⟩,⟨Z1217,Z2387,Z4133,Z1217⟩⟩,⟨⟨(R u65 Z68 65),(R u15 Z1556 15),Z2806,(R u65 Z68 65)⟩,⟨Z532,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u121 Z3037 121),Z532⟩,⟨(R u84 Z1038 84),(R u121 (R u106 Z2093 106) 121),Z3547,(R u84 Z1038 84)⟩,⟨(R u121 Z1268 121),Z2414,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z129 65),Z1583,Z2849,(R u65 Z129 65)⟩,⟨(R u15 Z731 15),(R u101 Z1936 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u15 Z731 15)⟩,⟨(R u85 Z1103 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3756,(R u85 Z1103 85)⟩,⟨(R Z1340 u92 92),Z2485,(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩,⟨⟨Z370,Z1642,Z2907,Z370⟩,⟨(R (R Z824 u76 76) u79 79),(R u101 Z1988 101),Z3262,(R (R Z824 u76 76) u79 79)⟩,⟨(R u85 Z1159 85),(R u62 Z2332 62),(R (R Z3932 u12 12) u76 76),(R u85 Z1159 85)⟩,⟨(R Z1470 u157 157),Z2594,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u62 Z1520 62),(R u62 Z2767 62),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u106 Z492 106),(R u36 Z1774 36),(R u121 Z2938 121),(R u106 Z492 106)⟩,⟨(R (R Z959 u17 17) u20 20),Z2046,Z3491,(R (R Z959 u17 17) u20 20)⟩,⟨Z1222,(R u15 Z2391 15),Z1222,Z1222⟩⟩,⟨⟨(R u1 Z90 1),Z1560,Z2814,(R u1 Z90 1)⟩,⟨(R (R Z560 u76 76) u79 79),(R u101 Z1895 101),(R u121 Z3041 121),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2106 121),Z3635,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1282 u81 81),Z2435,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1592,(R Z2855 u117 117),(R (R Z162 u12 12) u20 20)⟩,⟨Z777,Z1958,Z3231,Z777⟩,⟨(R u85 Z1110 85),Z2217,Z3824,(R u85 Z1110 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2516 121),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z404,Z1656,Z2911,Z404⟩,⟨Z901,(R u101 Z2000 101),Z3300,Z901⟩,⟨(R u85 Z1171 85),(R u62 Z2349 62),Z3945,(R u85 Z1171 85)⟩,⟨(R u85 Z1488 85),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1537,(R Z2776 u53 53),(R u1 Z43 1)⟩,⟨(R u106 Z504 106),Z1808,(R u121 Z2942 121),(R u106 Z504 106)⟩,⟨(R u84 Z970 84),Z2057,Z3506,(R u84 Z970 84)⟩,⟨(R u84 Z1227 84),(R u15 Z2398 15),(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨(R u65 Z115 65),(R u15 Z1565 15),(R Z2829 u53 53),(R u65 Z115 65)⟩,⟨Z683,(R u37 Z1908 37),(R u62 (R u57 Z3112 57) 62),Z683⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u106 Z2166 106),Z3666,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z262,(R Z1605 u79 79),Z2862,Z262⟩,⟨(R u15 Z786 15),(R u37 Z1969 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u15 Z786 15)⟩,⟨(R u21 Z1130 21),(R u106 Z2250 106),Z3868,(R u21 Z1130 21)⟩,⟨Z1384,(R (R (R Z2563 u52 52) u58 58) u178 178),Z1384,Z1384⟩⟩,⟨⟨(R u1 Z415 1),(R u36 Z1724 36),(R u57 Z2926 57),(R u1 Z415 1)⟩,⟨(R u84 Z920 84),(R u36 Z2017 36),Z3317,(R u84 Z920 84)⟩,⟨Z1192,(R u106 Z2366 106),Z3960,Z1192⟩,⟨Z1501,Z2641,Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1550 u126 126),Z2798,(R u65 Z63 65)⟩,⟨(R u15 Z524 15),(R (R Z1814 u97 97) u100 100),(R u121 (R u106 Z2980 106) 121),(R u15 Z524 15)⟩,⟨Z982,Z2064,Z3524,Z982⟩,⟨(R u57 Z1242 57),(R u15 Z2402 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z125 65),Z1571,Z2838,(R u65 Z125 65)⟩,⟨Z719,(R Z1931 u166 166),(R u121 Z3144 121),Z719⟩,⟨(R u21 Z1080 21),Z2170,Z3701,(R u21 Z1080 21)⟩,⟨(R Z1336 u92 92),Z2468,(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩,⟨⟨Z288,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2881 u52 52) u64 64) u184 184),Z288⟩,⟨Z793,(R u37 Z1974 37),Z3258,Z793⟩,⟨(R u21 Z1142 21),(R Z2299 u173 173),(R (R Z3924 u12 12) u76 76),(R u21 Z1142 21)⟩,⟨(R Z1391 u92 92),Z2589,(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨(R u65 Z443 65),(R u106 Z1755 106),(R u121 Z2930 121),(R u65 Z443 65)⟩,⟨(R u84 Z924 84),(R u36 Z2023 36),Z3322,(R u84 Z924 84)⟩,⟨(R Z1205 u20 20),Z2382,Z4061,(R Z1205 u20 20)⟩,⟨(R u62 Z1510 62),Z2646,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 Z1516 62),(R (R Z2694 u100 100) u124 124),(R u65 Z19 65)⟩,⟨Z476,(R u36 Z1770 36),(R u121 Z2935 121),Z476⟩,⟨Z954,(R u36 Z2030 36),Z3412,Z954⟩,⟨(R u84 Z1219 84),Z2388,Z4137,(R u84 Z1219 84)⟩⟩,⟨⟨(R u65 Z69 65),Z1557,Z2811,(R u65 Z69 65)⟩,⟨Z554,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z3038 121),Z554⟩,⟨(R (R u84 Z1039 84) u92 92),(R u121 (R u106 Z2096 106) 121),Z3551,(R (R u84 Z1039 84) u92 92)⟩,⟨(R u121 Z1271 121),Z2416,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z130 65),Z1584,Z2850,(R u65 Z130 65)⟩,⟨(R u15 Z734 15),(R u101 Z1937 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u15 Z734 15)⟩,⟨(R u85 Z1104 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3817,(R u85 Z1104 85)⟩,⟨Z1341,Z2486,Z1341,Z1341⟩⟩,⟨⟨Z400,(R Z1653 u92 92),Z2908,Z400⟩,⟨(R (R Z825 u76 76) u79 79),(R u101 Z1995 101),Z3263,(R (R Z825 u76 76) u79 79)⟩,⟨(R u85 Z1166 85),(R u62 Z2339 62),(R (R Z3933 u12 12) u76 76),(R u85 Z1166 85)⟩,⟨(R u85 Z1475 85),Z2607,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1527,(R u62 Z2768 62),(R u1 Z37 1)⟩,⟨(R u106 Z495 106),(R u36 Z1775 36),(R u121 Z2939 121),(R u106 Z495 106)⟩,⟨(R u84 Z967 84),Z2051,Z3500,(R u84 Z967 84)⟩,⟨Z1223,(R u15 Z2392 15),Z1223,Z1223⟩⟩,⟨⟨(R u1 Z102 1),(R u15 Z1561 15),Z2815,(R u1 Z102 1)⟩,⟨(R u15 Z622 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3105,(R u15 Z622 15)⟩,⟨(R u85 Z1060 85),(R u106 Z2152 106),Z3661,(R u85 Z1060 85)⟩,⟨Z1288,Z2437,Z1288,Z1288⟩⟩,⟨⟨(R u84 Z173 84),Z1597,(R Z2856 u117 117),(R u84 Z173 84)⟩,⟨(R u15 Z780 15),(R u37 Z1959 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u15 Z780 15)⟩,⟨(R u85 Z1111 85),Z2219,Z3825,(R u85 Z1111 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z405,(R Z1657 u92 92),(R u57 Z2923 57),Z405⟩,⟨Z903,Z2009,Z3310,Z903⟩,⟨Z1182,(R Z2351 u42 42),Z3951,Z1182⟩,⟨(R u85 Z1490 85),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1538,Z2791,(R u1 Z44 1)⟩,⟨(R u106 Z505 106),Z1809,(R u121 Z2943 121),(R u106 Z505 106)⟩,⟨(R u84 Z971 84),(R Z2058 u100 100),Z3517,(R u84 Z971 84)⟩,⟨Z1228,Z2399,Z1228,Z1228⟩⟩,⟨⟨(R u65 Z116 65),Z1566,(R Z2830 u53 53),(R u65 Z116 65)⟩,⟨Z684,(R u37 Z1910 37),(R u57 Z3117 57),Z684⟩,⟨Z1076,(R u106 Z2167 106),Z3668,Z1076⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z284,Z1606,Z2863,Z284⟩,⟨(R u15 Z787 15),(R u37 Z1970 37),Z3241,(R u15 Z787 15)⟩,⟨(R u21 Z1131 21),(R (R (R Z2274 u76 76) u100 100) u124 124),(R (R Z3895 u12 12) u76 76),(R u21 Z1131 21)⟩,⟨(R Z1388 u92 92),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨(R u1 Z421 1),(R u36 Z1725 36),(R u57 Z2927 57),(R u1 Z421 1)⟩,⟨(R u84 Z921 84),Z2019,Z3318,(R u84 Z921 84)⟩,⟨Z1197,(R u106 Z2368 106),Z4050,Z1197⟩,⟨(R u62 Z1504 62),Z2642,(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1551 u126 126),(R (R Z2800 u117 117) u126 126),(R u65 Z64 65)⟩,⟨Z528,(R (R Z1815 u97 97) u100 100),(R u121 Z2981 121),Z528⟩,⟨(R Z988 u81 81),(R u57 Z2076 57),Z3525,(R Z988 u81 81)⟩,⟨(R u57 Z1248 57),Z2409,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z126 65),(R u15 Z1572 15),Z2839,(R u65 Z126 65)⟩,⟨Z721,(R u101 Z1932 101),(R u121 Z3150 121),Z721⟩,⟨(R u21 Z1081 21),Z2183,Z3742,(R u21 Z1081 21)⟩,⟨(R Z1337 u92 92),Z2478,(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨Z293,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2884 u52 52) u64 64) u184 184),Z293⟩,⟨Z817,(R Z1983 u167 167),Z3259,Z817⟩,⟨(R u21 Z1144 21),(R u101 Z2311 101),(R (R Z3925 u12 12) u76 76),(R u21 Z1144 21)⟩,⟨(R Z1392 u92 92),Z2590,(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R u65 Z447 65),(R u106 Z1756 106),(R u121 Z2931 121),(R u65 Z447 65)⟩,⟨(R u84 Z925 84),(R u36 Z2024 36),Z3325,(R u84 Z925 84)⟩,⟨(R u84 Z1213 84),Z2383,Z4069,(R u84 Z1213 84)⟩,⟨Z1511,Z2674,Z1511,Z1511⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 Z1518 62),Z2753,(R u65 Z21 65)⟩,⟨(R (R Z481 u12 12) u42 42),(R u36 Z1771 36),(R u121 Z2936 121),(R (R Z481 u12 12) u42 42)⟩,⟨Z956,Z2031,Z3415,Z956⟩,⟨(R u84 Z1220 84),(R u15 Z2389 15),(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨(R u65 Z70 65),Z1558,Z2812,(R u65 Z70 65)⟩,⟨Z558,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3039 121),Z558⟩,⟨(R (R u84 Z1040 84) u92 92),(R u121 (R u106 Z2100 106) 121),Z3613,(R (R u84 Z1040 84) u92 92)⟩,⟨(R u121 Z1274 121),Z2420,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z139,Z1586,Z2851,Z139⟩,⟨(R u15 Z737 15),(R u101 Z1938 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u15 Z737 15)⟩,⟨(R u85 Z1106 85),Z2205,Z3820,(R u85 Z1106 85)⟩,⟨Z1352,Z2487,Z1352,Z1352⟩⟩,⟨⟨Z402,(R Z1654 u92 92),Z2909,Z402⟩,⟨Z883,(R u101 Z1996 101),Z3298,Z883⟩,⟨(R u85 Z1168 85),(R u62 Z2343 62),(R (R Z3936 u12 12) u76 76),(R u85 Z1168 85)⟩,⟨(R u85 Z1481 85),Z2613,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1529,(R u62 Z2770 62),(R u1 Z38 1)⟩,⟨Z502,Z1782,(R u121 Z2940 121),Z502⟩,⟨(R u84 Z968 84),Z2052,Z3501,(R u84 Z968 84)⟩,⟨(R u84 Z1225 84),Z2394,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u1 Z103 1),Z1562,Z2823,(R u1 Z103 1)⟩,⟨(R (R Z670 u69 69) u79 79),Z1905,(R u62 (R u57 Z3106 57) 62),(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1062 85),(R u106 Z2164 106),Z3663,(R u85 Z1062 85)⟩,⟨Z1305,Z2439,Z1305,Z1305⟩⟩,⟨⟨(R u84 Z179 84),(R Z1600 u79 79),(R Z2858 u117 117),(R u84 Z179 84)⟩,⟨(R u15 Z781 15),(R u37 Z1960 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u15 Z781 15)⟩,⟨Z1128,Z2220,Z3854,Z1128⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2560,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z406,(R Z1658 u92 92),(R u57 Z2924 57),Z406⟩,⟨(R (R Z904 u17 17) u20 20),Z2011,(R (R Z3311 u124 124) u126 126),(R (R Z904 u17 17) u20 20)⟩,⟨Z1190,(R u106 Z2356 106),Z3953,Z1190⟩,⟨Z1496,(R (R (R Z2619 u52 52) u59 59) u179 179),Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1540,Z2792,(R u1 Z45 1)⟩,⟨(R Z506 u76 76),Z1811,(R u121 Z2944 121),(R Z506 u76 76)⟩,⟨(R u84 Z972 84),(R Z2062 u100 100),Z3519,(R u84 Z972 84)⟩,⟨Z1235,(R u15 Z2400 15),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z117 65),(R u15 Z1569 15),(R Z2832 u53 53),(R u65 Z117 65)⟩,⟨Z690,(R u37 Z1911 37),(R u57 Z3118 57),Z690⟩,⟨(R u21 Z1077 21),(R u106 Z2168 106),Z3670,(R u21 Z1077 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z285,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2875,Z285⟩,⟨Z791,(R u37 Z1971 37),Z3252,Z791⟩,⟨(R u21 Z1133 21),(R u37 Z2278 37),(R (R Z3918 u12 12) u76 76),(R u21 Z1133 21)⟩,⟨(R Z1389 u92 92),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),(R u36 Z1728 36),(R u57 Z2928 57),(R u65 Z434 65)⟩,⟨(R u84 Z922 84),Z2020,Z3319,(R u84 Z922 84)⟩,⟨Z1202,(R u106 Z2373 106),Z4056,Z1202⟩,⟨Z1506,Z2644,Z1506,Z1506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1553,(R (R Z2803 u117 117) u126 126),(R u65 Z65 65)⟩,⟨(R u15 Z529 15),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 (R u106 Z2982 106) 121),(R u15 Z529 15)⟩,⟨(R (R u84 Z1036 84) u92 92),(R u57 Z2080 57),Z3545,(R (R u84 Z1036 84) u92 92)⟩,⟨(R u57 Z1251 57),Z2411,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z127 65),(R u15 Z1573 15),Z2840,(R u65 Z127 65)⟩,⟨Z722,(R u101 Z1934 101),(R u62 Z3178 62),Z722⟩,⟨(R u21 Z1083 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3746,(R u21 Z1083 21)⟩,⟨(R Z1338 u92 92),Z2482,(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩,⟨⟨Z332,Z1636,(R (R (R Z2885 u52 52) u64 64) u184 184),Z332⟩,⟨Z819,(R u101 Z1985 101),Z3260,Z819⟩,⟨(R u85 Z1156 85),Z2325,(R (R Z3930 u12 12) u76 76),(R u85 Z1156 85)⟩,⟨Z1393,Z2591,Z1393,Z1393⟩⟩,⟨⟨(R u65 Z449 65),(R u106 Z1758 106),(R u121 Z2932 121),(R u65 Z449 65)⟩,⟨Z927,Z2025,Z3327,Z927⟩,⟨(R u84 Z1215 84),Z2385,Z4071,(R u84 Z1215 84)⟩,⟨Z1512,(R u84 Z2677 84),Z1512,Z1512⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

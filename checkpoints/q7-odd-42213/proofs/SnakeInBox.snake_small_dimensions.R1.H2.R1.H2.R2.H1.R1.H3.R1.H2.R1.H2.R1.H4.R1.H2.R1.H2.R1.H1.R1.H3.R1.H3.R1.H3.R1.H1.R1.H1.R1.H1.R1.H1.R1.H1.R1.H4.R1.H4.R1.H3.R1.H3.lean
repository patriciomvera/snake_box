import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2722622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065759117336) (lf 57349) (lf 57349)) (lf 123705863938193) (lf 811075) (lf 69826438291535)) (node (node (lf 24740152582149) (lf 15436415078) (lf 24740152582149) (lf 24740152582149)) (lf 1433773) (lf 7449731087) (lf 208915397443676)) (node (node (lf 10268876933) (lf 15772418144) (lf 10268876933) (lf 10268876933)) (lf 7084346957107568115856) (lf 136903762043033) (lf 3391773)) (node (lf 119857237680274) (lf 4362575917) (lf 1585320401457348688) (lf 3178845))) (node (node (node (lf 1089541) (lf 100066027552796) (lf 1089541) (lf 1089541)) (lf 1859747) (lf 56630687883271) (lf 17248919729)) (node (node (lf 113809185431687) (lf 139650057355316) (lf 113809185431687) (lf 113809185431687)) (lf 7315365933) (lf 53331750395921) (lf 1153061709118554334)) (node (node (lf 47832447000599) (lf 139654620758136) (lf 47832447000599) (lf 47832447000599)) (lf 1387137825643986964) (lf 14698569883) (lf 3162411)) (node (lf 121506840682651) (lf 1564735) (lf 106993846205060452603936802) (lf 3244399))) (node (node (node (lf 1006706695) (lf 12214255651) (lf 1006706695) (lf 1006706695)) (lf 1368103) (lf 12175328519692063703106) (lf 2007219)) (node (node (lf 1812111379) (lf 125357211287616) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 14430134419) (lf 3162371)) (node (lf 963853893275631750) (lf 11437260579116744491030) (lf 15101304989) (lf 3408183)) (node (lf 6375858191) (lf 8523341871) (lf 13208364209366475784230) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 876579) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121824421) (lf 14027432133) (lf 140754200461528)) (node (node (lf 15944596496389) (lf 1597547) (lf 15944596496389) (lf 15944596496389)) (lf 1369129474381430828) (lf 12617996332616565440534) (lf 3211535)) (node (lf 119307817394313) (lf 12685107355) (lf 8523604059) (lf 3457353)) (node (lf 6509830161) (lf 11806208975238779502624) (lf 1007723) (lf 11275468816)))) (node (node (node (node (lf 548883) (lf 117657945423896) (lf 548883) (lf 548883)) (lf 123708011454617) (lf 1859779) (lf 16040911055)) (node (node (lf 112709673787525) (lf 17047027838) (lf 112709673787525) (lf 112709673787525)) (lf 1532079) (lf 14027448463) (lf 208914457788476)) (node (node (lf 12147990677) (lf 15301697636) (lf 12147990677) (lf 12147990677)) (lf 3557187603) (lf 136904298930329) (lf 3359007)) (node (lf 1286173) (lf 4094009373) (lf 1585320401457250336) (lf 3440993))) (node (node (node (lf 1409392645) (lf 117658213859356) (lf 1409392645) (lf 1409392645)) (lf 10773348923200854310916) (lf 1035945575865442498) (lf 1153052362329948336)) (node (node (lf 44533509398543) (lf 117659958689846) (lf 44533509398543) (lf 44533509398543)) (lf 15906250925) (lf 15101206733) (lf 1148555359906676926)) (node (lf 3691175943) (lf 134702322458773) (lf 6510321755) (lf 3309867)) (node (lf 121508719730829) (lf 35738356211759) (lf 7315693605) (lf 3482023))) (node (node (node (lf 1543626759) (lf 548899) (lf 1543626759) (lf 1543626759)) (lf 100617059377319) (lf 1695939) (lf 1859795)) (node (node (lf 12013707411) (lf 136352327729216) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 14564237461) (lf 3252619)) (node (lf 1253401) (lf 104465887019174) (lf 1826911) (lf 3391803)) (node (lf 10551960982613844508686) (lf 140200686117047) (lf 130857387704486) (lf 3506557))) (node (node (node (lf 1140924421) (lf 16643981347) (lf 1140924421) (lf 1140924421)) (lf 96768366002340) (lf 15906480325) (lf 17181909208)) (node (node (lf 10182728842672787832836) (lf 17046683715) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879702697) (lf 118211661586583) (lf 3178773)) (node (lf 972861642219094152) (lf 12550824091) (lf 8523604047) (lf 3244363)) (node (lf 53328528777241) (lf 141300197744829) (lf 2056427) (lf 13087408144)))) (node (node (node (node (lf 1335429) (lf 10201423896) (lf 1335429) (lf 1335429)) (lf 1335331) (lf 13758931077) (lf 140203773452495)) (node (node (lf 95118293049477) (lf 13087703092) (lf 95118293049477) (lf 95118293049477)) (lf 1053944579064430754) (lf 16040845519) (lf 1720444884831944766)) (node (node (lf 1677910035) (lf 15435915366) (lf 1677910035) (lf 1677910035)) (lf 12550840499) (lf 104576584825608357357961242) (lf 3178789)) (node (lf 51131384602653) (lf 103916399665309) (lf 9445746397716005191888) (lf 3228003))) (node (node (node (lf 11074084997) (lf 10469859356) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 663623) (lf 1007667)) (node (node (lf 6493974569610265067656) (lf 12214689846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906349229) (lf 1728595) (lf 17249067233)) (node (lf 100615582834835) (lf 1098977826827436180) (lf 53332555702301) (lf 3244337)) (node (lf 8117414157133615939724) (lf 69823350956079) (lf 1099008066820260036) (lf 3375481))) (node (node (node (lf 10134560903) (lf 14362001443) (lf 10134560903) (lf 10134560903)) (lf 127005875314855) (lf 1925339) (lf 16712114405)) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (lf 16040452263) (lf 1098997070428668052) (lf 3350935)) (node (lf 1261025489527685140) (lf 855784546461073558) (lf 53332690001999) (lf 3408193)) (node (lf 2214830105) (lf 864796144299327662) (lf 8121016421) (lf 3408255))) (node (node (node (lf 92918464454791) (lf 12080971828) (lf 92918464454791) (lf 92918464454791)) (lf 96768365985928) (lf 8707854109071898083468) (lf 1007675)) (node (node (lf 10268876947) (lf 126458199326806) (lf 10268876947) (lf 10268876947)) (lf 97318390276241) (lf 972895731106496662) (lf 3375385)) (node (lf 1946378259) (lf 35738222026805) (lf 140202833862871) (lf 3277139)) (node (lf 35736342700049) (lf 1153027620231151776) (lf 7315497005) (lf 126453501706256)))) (node (node (node (node (lf 1597575) (lf 10469269532) (lf 1597575) (lf 1597575)) (lf 811043) (lf 5839118407) (lf 16040960209)) (node (node (lf 1171471) (lf 126455917625396) (lf 1171471) (lf 1171471)) (lf 3288702989) (lf 6510223439) (lf 141304358985951)) (node (node (lf 3691192343) (lf 16643981419) (lf 3691192343) (lf 3691192343)) (lf 12550824083) (lf 14832853147) (lf 3326245)) (node (lf 85837127663781805736230924) (lf 103915996946589) (lf 9445746397715736690848) (lf 3178861))) (node (node (node (lf 11074183301) (lf 1376291) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 663561) (lf 1666398938913718322)) (node (node (lf 7674638256168252850312) (lf 12885450816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228259887) (lf 1761491) (lf 17249018049)) (node (lf 118209782161559) (lf 1396149973036711974) (lf 15101305051) (lf 3424565)) (node (lf 4228079639) (lf 8523341883) (lf 1099008066820014244) (lf 3506553))) (node (node (node (lf 13355835527) (lf 15301640227) (lf 13355835527) (lf 13355835527)) (lf 127005875298439) (lf 7315529805) (lf 16443547829)) (node (node (lf 1220629) (lf 15435874371) (lf 1220629) (lf 1220629)) (lf 8781505959783715618958) (lf 1540282755446358086) (lf 3514795)) (node (lf 88520954929289) (lf 4228341787) (lf 6510338127) (lf 3522881)) (node (lf 2214797329) (lf 1144019321196298414) (lf 1925227) (lf 83572547584016))) (node (node (node (lf 92919001325701) (lf 1597608) (lf 92919001325701) (lf 92919001325701)) (lf 876589) (lf 7449747535) (lf 17114816699)) (node (node (lf 86321931657349) (lf 139652339056726) (lf 86321931657349) (lf 86321931657349)) (lf 106114751733905) (lf 16711885015) (lf 3490073)) (node (lf 102814874558611) (lf 4094124061) (lf 1008928926708973774) (lf 3473751)) (node (lf 88521223381137) (lf 1597507) (lf 15906480301) (lf 10200834072))))) (node (node (node (node (node (lf 548869) (lf 105563317338136) (lf 548869) (lf 548869)) (lf 123708011454621) (lf 1614019) (lf 69826438291503)) (node (node (lf 9887797121271134789636) (lf 1376363) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1532077) (lf 14027448519) (lf 208915397443644)) (node (node (lf 12147957909) (lf 136354475212896) (lf 12147957909) (lf 12147957909)) (lf 1466419) (lf 16711950553) (lf 3440925)) (node (lf 119859250954395) (lf 4362575901) (lf 12986944728738600452128) (lf 3318163))) (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 127008023109831) (lf 140753462198480)) (node (node (lf 113261375774854) (lf 105565330604086) (lf 113261375774854) (lf 113261375774854)) (lf 7315234829) (lf 6510223377) (lf 1153061709118554302)) (node (lf 3691175955) (lf 11363464594523139899412) (lf 16846119067) (lf 3195179)) (node (lf 86322065875085) (lf 35738356244535) (lf 15504023779) (lf 3285391))) (node (node (node (lf 1543577607) (lf 12215148598) (lf 1543577607) (lf 1543577607)) (lf 56628540203047) (lf 1695949) (lf 2056419)) (node (node (lf 5570207763) (lf 126456722931776) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 14698569875) (lf 3187075)) (node (lf 963870386017198226) (lf 105015642841255) (lf 123709890863261) (lf 3424567)) (node (lf 10551816850932691550222) (lf 106115691405495) (lf 127008828350631) (lf 3391869))) (node (node (node (lf 1122313) (lf 1925155) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 14832771277) (lf 17181909236)) (node (node (lf 29139004497941) (lf 1925315) (lf 29139004497941) (lf 29139004497941)) (lf 1369121227842879504) (lf 122610110881991) (lf 3326223)) (node (lf 720660063086346376) (lf 16845873339) (lf 69825364418639) (lf 3490121)) (node (lf 6510092321) (lf 1441187619047604256) (lf 1941739) (lf 100065222246416)))) (node (node (node (node (lf 9518817198302440767492) (lf 123155503644696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454609) (lf 1613893) (lf 16040911023)) (node (node (lf 95118293082253) (lf 100067638165556) (lf 95118293082253) (lf 95118293082253)) (lf 1925295) (lf 14966972615) (lf 2089087)) (node (node (lf 12147925125) (lf 15772450916) (lf 12147925125) (lf 12147925125)) (lf 3959873587) (lf 1117015867454570648) (lf 3440927)) (node (lf 51129237069845) (lf 95507501207548606221221916) (lf 1585320401323032608) (lf 3490145))) (node (node (node (lf 2483200005) (lf 123155772080156) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 963883583311200390) (lf 140753461969072)) (node (node (lf 44533509398537) (lf 123157516910646) (lf 44533509398537) (lf 44533509398537)) (lf 12684992677) (lf 14027432081) (lf 17249067257)) (node (lf 5838659591) (lf 846776247694688404) (lf 53332555816989) (lf 3326251)) (node (lf 6936696433977169445004) (lf 4362592311) (lf 13134568224772871192612) (lf 3359091))) (node (node (node (lf 2617434119) (lf 1597475) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 1794255) (lf 1859763)) (node (node (lf 14161191059) (lf 139650862661696) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 1098999269854691524) (lf 3260675)) (node (lf 13745439023113) (lf 104465887019158) (lf 53332690034775) (lf 3244349)) (node (lf 10551960982613844475918) (lf 140200686117039) (lf 127008761233574) (lf 3539325))) (node (node (node (lf 1677795333) (lf 16644333688) (lf 1677795333) (lf 1677795333)) (lf 792726454291169416) (lf 13758931085) (lf 2056315)) (node (node (lf 10182836931262867980292) (lf 17047249022) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 106114751783057) (lf 122609976533143) (lf 3227925)) (node (lf 972865490711134344) (lf 16845856923) (lf 123710025195735) (lf 3293515)) (node (lf 35736342732817) (lf 106115557105825) (lf 1941613) (lf 117657408552976)))) (node (node (node (node (lf 1597573) (lf 15771828248) (lf 1597573) (lf 1597573)) (lf 303139) (lf 15369543813) (lf 140203773452463)) (node (node (lf 112711552966797) (lf 117659824472116) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 14966972559) (lf 14093884496544365527102)) (node (node (lf 30238247673875) (lf 15772467302) (lf 30238247673875) (lf 30238247673875)) (lf 12148170899) (lf 14967087323) (lf 3195173)) (node (lf 33537050976269) (lf 106115557138605) (lf 8302034753247350751392) (lf 3391845))) (node (node (node (lf 13221568645) (lf 15771861020) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 5436399625) (lf 811091)) (node (node (lf 7674566190327676371080) (lf 15772074038) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707709976289488437388) (lf 6107619411) (lf 17249067201)) (node (lf 118207768879251) (lf 9002857884217955877012) (lf 6510321693) (lf 3326257)) (node (lf 8117414155484147122316) (lf 8523358271) (lf 1099008066820260004) (lf 3408249))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (lf 127004935774343) (lf 1053962173398220994) (lf 2040053)) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (lf 12819226767) (lf 1098999269451923604) (lf 3416479)) (node (lf 1261021641035644936) (lf 1531963) (lf 69825498701911) (lf 3440961)) (node (lf 2214830097) (lf 1144019871287689398) (lf 843877) (lf 3441023))) (node (node (node (lf 92919001325703) (lf 12215189558) (lf 92919001325703) (lf 92919001325703)) (lf 385069) (lf 1695823) (lf 8523833435)) (node (node (lf 99516339626131) (lf 14362173526) (lf 99516339626131) (lf 99516339626131)) (lf 11879686313) (lf 999917878962077846) (lf 3408153)) (node (lf 3959660571) (lf 35738222026781) (lf 140202833862863) (lf 3359063)) (node (lf 53328528744465) (lf 9445602264933595480224) (lf 13429720636300764741676) (lf 136349106503696)))) (node (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (lf 1351843) (lf 6912925767) (lf 16040960177)) (node (node (lf 3154255887) (lf 12080472116) (lf 3154255887) (lf 3154255887)) (lf 7315267629) (lf 5436465169) (lf 140204578824415)) (node (node (lf 5838675991) (lf 16644923512) (lf 5838675991) (lf 5838675991)) (lf 1482805) (lf 14967070931) (lf 3211559)) (node (lf 88521223397525) (lf 864795044787683500) (lf 9445746396616225063072) (lf 3244397))) (node (node (node (lf 13221666949) (lf 1376419) (lf 13221666949) (lf 13221666949)) (lf 125906229436549) (lf 1477224662940811272) (lf 2056437)) (node (node (lf 7674638256168252833928) (lf 13087801408) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719375) (lf 1794259) (lf 141303956119745)) (node (lf 118209782145171) (lf 1396149973036711958) (lf 123709890977949) (lf 3506485)) (node (lf 6375563287) (lf 4228309039) (lf 1892455) (lf 3539321))) (node (node (node (lf 11208417415) (lf 15302156388) (lf 11208417415) (lf 11208417415)) (lf 6715398561535624495238) (lf 5436448781) (lf 2007221)) (node (node (lf 15944596496403) (lf 15436636262) (lf 15944596496403) (lf 15944596496403)) (lf 1450033) (lf 1540282755446358038) (lf 3547567)) (node (lf 119307817394327) (lf 94905178124558541550665754) (lf 8523620447) (lf 3547567)) (node (lf 4362346521) (lf 1581121) (lf 893035) (lf 85771570872336))) (node (node (node (lf 92919001391241) (lf 14362673238) (lf 92919001391241) (lf 92919001391241)) (lf 385059) (lf 6375989319) (lf 16846119099)) (node (node (lf 99516339658901) (lf 125359358771296) (lf 99516339658901) (lf 99516339658901)) (lf 12953460905) (lf 14564384921) (lf 3522841)) (node (lf 120407060603027) (lf 35738221977645) (lf 1144037465621479630) (lf 3490135)) (node (lf 106113677893785) (lf 565315) (lf 130307497500845) (lf 10939990040))))) (node (node (node (node (node (lf 155655) (lf 10201096216) (lf 155655) (lf 155655)) (lf 106113677861009) (lf 1630403) (lf 13503516619794991923246)) (node (node (lf 86321394720901) (lf 1925288) (lf 86321394720901) (lf 86321394720901)) (lf 1925293) (lf 14966989007) (lf 208915397312572)) (node (node (lf 99516339626117) (lf 139653010145376) (lf 99516339626117) (lf 99516339626117)) (lf 3691421747) (lf 15101272217) (lf 3490077)) (node (lf 981886983818403986) (lf 4094074925) (lf 1585320401457348640) (lf 3375457))) (node (node (node (lf 1409359877) (lf 10469531676) (lf 1409359877) (lf 1409359877)) (lf 55528894341157) (lf 118211393151111) (lf 140753462198448)) (node (node (lf 26939175854089) (lf 12214362166) (lf 26939175854089) (lf 26939175854089)) (lf 11879686309) (lf 15101206735) (lf 1153061709118423230)) (node (lf 5838659603) (lf 1387141674136010772) (lf 9224371956933029675162) (lf 3244331)) (node (lf 121506572230797) (lf 4362592315) (lf 8634112179769926238370) (lf 3309935))) (node (node (node (lf 2617319431) (lf 12885426211) (lf 2617319431) (lf 2617319431)) (lf 56628540137479) (lf 1679555) (lf 2056403)) (node (node (lf 10134659219) (lf 12885778496) (lf 10134659219) (lf 10134659219)) (lf 7449468943) (lf 14564352197) (lf 3195139)) (node (lf 963870386017198214) (lf 105015642841239) (lf 14832738461) (lf 3506487)) (node (lf 10551960966120767406094) (lf 140200686117051) (lf 131407143297191) (lf 3416479))) (node (node (node (lf 13745036271623) (lf 1335403) (lf 13745036271623) (lf 13745036271623)) (lf 97318121808009) (lf 15906513101) (lf 140754200461528)) (node (node (lf 29138736029701) (lf 16643981379) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783081) (lf 122610110881943) (lf 3457297)) (node (lf 7969714099905612644488) (lf 12819325083) (lf 6376054863) (lf 3162443)) (node (lf 18143888220177) (lf 1441187618913386528) (lf 1958123) (lf 105562780467216)))) (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (lf 1008894837687255184) (lf 11953940561512599404548) (lf 17114718415)) (node (node (lf 112710479126669) (lf 105565196386356) (lf 112710479126669) (lf 112710479126669)) (lf 1532067) (lf 16040714439) (lf 1720444884832075870)) (node (node (lf 6641530511650192507012) (lf 136354743648356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691405331) (lf 6376104027) (lf 3490079)) (node (lf 51131384569883) (lf 106115557187765) (lf 123709890896033) (lf 3514795))) (node (node (node (lf 78582687194285503361908741) (lf 125354795368476) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 95119098552453) (lf 1035941177349128326) (lf 140753327751344)) (node (node (lf 82209907356971112272592904) (lf 125356540198966) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 15906218149) (lf 15101206673) (lf 141304358969569)) (node (lf 5838921751) (lf 1098981675319574692) (lf 6241869853) (lf 3178801)) (node (lf 8117288054694580748428) (lf 69823350956087) (lf 130307497681093) (lf 3391859))) (node (node (node (lf 4765048839) (lf 1335363) (lf 4765048839) (lf 4765048839)) (lf 127005338443943) (lf 1925327) (lf 1728691)) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 990910679371776148) (lf 3293443)) (node (lf 10330320810210796666888) (lf 100617260679318) (lf 69825498701915) (lf 3350935)) (node (lf 10551960982613441822734) (lf 140200551866551) (lf 130857387475110) (lf 3359103))) (node (node (node (lf 1677860873) (lf 17046683683) (lf 1677860873) (lf 1677860873)) (lf 92919873962120) (lf 15906611405) (lf 1040507)) (node (node (lf 86321931657363) (lf 123159664394326) (lf 86321931657363) (lf 86321931657363)) (lf 12953460911) (lf 999917878962176198) (lf 3277077)) (node (lf 972865490711117960) (lf 9224227824150620029082) (lf 140202833862875) (lf 3342667)) (node (lf 53328528777233) (lf 869299194305052832) (lf 7315693645) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 319523) (lf 1026932878448541828) (lf 9372022478413690945710)) (node (node (lf 918828891648401540) (lf 123157382692916) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288703013) (lf 16040714383) (lf 1720444884026638398)) (node (node (lf 47830433718291) (lf 136354877866086) (lf 47830433718291) (lf 47830433718291)) (lf 12550856883) (lf 14832853203) (lf 3227941)) (node (lf 51131384569877) (lf 106115557138589) (lf 9445746397716005191840) (lf 3359079))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 581641) (lf 811059)) (node (node (lf 7674638247921714299016) (lf 136351656640566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433647) (lf 5839151123) (lf 141304358772929)) (node (lf 100615582834823) (lf 1098981675319459988) (lf 6241755165) (lf 3375413)) (node (lf 8117414157133615890572) (lf 4228341815) (lf 1062975421309026468) (lf 3424633))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (lf 127005875364007) (lf 1679437) (lf 16712114357)) (node (node (lf 14161240211) (lf 15301640259) (lf 14161240211) (lf 14161240211)) (lf 16040583343) (lf 1098999269854576788) (lf 3449251)) (node (lf 1261025489527685128) (lf 4228358203) (lf 6510338135) (lf 3473729)) (node (lf 4362346525) (lf 1144019871287689390) (lf 991335) (lf 3506559))) (node (node (node (lf 84122371432581) (lf 12886278208) (lf 84122371432581) (lf 84122371432581)) (lf 368675) (lf 5436465223) (lf 8523833403)) (node (node (lf 10537312403) (lf 15772336214) (lf 10537312403) (lf 10537312403)) (lf 106114751766673) (lf 999917328870719638) (lf 3424537)) (node (lf 6107144219) (lf 4362575931) (lf 140202699612375) (lf 3408215)) (node (lf 53330676293657) (lf 1153027620231053472) (lf 15906676941) (lf 139647641436176)))) (node (node (node (node (lf 1597587) (lf 11275567132) (lf 1597587) (lf 1597587)) (lf 1368227) (lf 5839052807) (lf 17248936113)) (node (node (lf 5301739535) (lf 15772057652) (lf 5301739535) (lf 5301739535)) (lf 4094009381) (lf 53331750412305) (lf 140204578824383)) (node (node (lf 30238247673863) (lf 17046683755) (lf 30238247673863) (lf 30238247673863)) (lf 1387141674136125476) (lf 16846151899) (lf 3227943)) (node (lf 88521223397517) (lf 864795044787617948) (lf 1859683) (lf 3309933))) (node (node (node (lf 13221798021) (lf 12080021539) (lf 13221798021) (lf 13221798021)) (lf 8412490009117514285188) (lf 647235) (lf 2007267)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 1728659) (lf 17248821441)) (node (lf 118209782145159) (lf 1396146124410372118) (lf 14832853149) (lf 3522869)) (node (lf 4228046863) (lf 69823216672815) (lf 61029808365607) (lf 3187075))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 8486285992611741450374) (lf 7315628109) (lf 2039929)) (node (node (lf 29138736029715) (lf 876611) (lf 29138736029715) (lf 29138736029715)) (lf 35737416622097) (lf 1540278906820018198) (lf 3383707)) (node (lf 119307280507017) (lf 12819341499) (lf 69825364451415) (lf 3342661)) (node (lf 6509830169) (lf 1441187619047702576) (lf 909419) (lf 9663963152))) (node (node (node (lf 684626317392527492) (lf 15033761888) (lf 684626317392527492) (lf 684626317392527492)) (lf 483375) (lf 7449731143) (lf 1144052309766652090)) (node (node (lf 10537345173) (lf 126458870415456) (lf 10537345173) (lf 10537345173)) (lf 11879653521) (lf 136904298930391) (lf 3244315)) (node (lf 120409073885339) (lf 35738221977629) (lf 1843297) (lf 3539287)) (node (lf 123705863938201) (lf 581699) (lf 1067481769849749676) (lf 11275534360))))) (node (node (node (node (node (lf 548871) (lf 13087473688) (lf 548871) (lf 548871)) (lf 123705863905425) (lf 1728707) (lf 17114718439)) (node (node (lf 95117487743109) (lf 16644374648) (lf 95117487743109) (lf 95117487743109)) (lf 1433763) (lf 16040730831) (lf 1711434935858593852)) (node (node (lf 10537312389) (lf 126459138850916) (lf 10537312389) (lf 10537312389)) (lf 3959857203) (lf 16711884953) (lf 3522845)) (node (lf 119859250946194) (lf 4094074909) (lf 12986944728738600452128) (lf 3408225))) (node (node (node (lf 2483101701) (lf 13087506460) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 127008023044231) (lf 130857723101360)) (node (node (lf 44531361898505) (lf 13087719478) (lf 44531361898505) (lf 44531361898505)) (lf 12685025453) (lf 14027448465) (lf 1153061708313116862)) (node (lf 47832446984211) (lf 103915996881045) (lf 1810525) (lf 3260715)) (node (lf 121508719763613) (lf 69823350956091) (lf 1876069) (lf 3342703))) (node (node (node (lf 4764803079) (lf 12886237248) (lf 4764803079) (lf 4764803079)) (lf 10847144907794593103878) (lf 1794253) (lf 2056371)) (node (node (lf 10403094675) (lf 15772155968) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 14832836805) (lf 3227907)) (node (lf 963870385950048390) (lf 105015642742935) (lf 1008927827197264028) (lf 3522871)) (node (lf 10551960982613844508694) (lf 106115691372719) (lf 130857387704518) (lf 3441021))) (node (node (node (lf 1677795335) (lf 1925283) (lf 1677795335) (lf 1677795335)) (lf 792726454291169416) (lf 14832738501) (lf 16712106200)) (node (node (lf 29139004465157) (lf 16644595832) (lf 29139004465157) (lf 29139004465157)) (lf 97318524493969) (lf 119311441649815) (lf 3522833)) (node (lf 972865490711134356) (lf 16845889723) (lf 8523604055) (lf 3195211)) (node (lf 35736342732825) (lf 106115691421873) (lf 1925347) (lf 9664225296)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 1008911880453062800) (lf 15369609413) (lf 17114718383)) (node (node (lf 112711552868493) (lf 12080144436) (lf 112711552868493) (lf 112711552868493)) (lf 1925307) (lf 13893165199) (lf 1720444884832075838)) (node (node (lf 1237015) (lf 139653278580836) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 6376087635) (lf 3522847)) (node (lf 51129505521685) (lf 106115557187741) (lf 141302345474209) (lf 3539297))) (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 1035945575395639430) (lf 1007699)) (node (node (lf 82209907429036952849072136) (lf 126456051843126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992653) (lf 1008921229322190992) (lf 141304358969537)) (node (lf 47832446984199) (lf 1098981675319574676) (lf 6510321741) (lf 3211569)) (node (lf 8117414157133615939732) (lf 4362592303) (lf 125909316706469) (lf 3252619))) (node (node (node (lf 9597689991) (lf 1597603) (lf 9597689991) (lf 9597689991)) (lf 100616656707719) (lf 1794243) (lf 1126034062429536434)) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (lf 11745419407) (lf 1098999269854691476) (lf 3326211)) (node (lf 10330320810210796666888) (lf 104465886920854) (lf 6510338139) (lf 3375425)) (node (lf 1318945) (lf 140200551833775) (lf 1071983720075411622) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 17046986878) (lf 84122371432583) (lf 84122371432583)) (lf 96768366002312) (lf 15906480269) (lf 1007707)) (node (node (lf 99516071190675) (lf 125358687682646) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766697) (lf 999917878962176150) (lf 3326229)) (node (lf 1269787) (lf 1548349) (lf 123710025162959) (lf 3227987)) (node (lf 53330676293661) (lf 1153027620231151792) (lf 7315693613) (lf 125353990062096)))) (node (node (node (node (lf 1335431) (lf 139648178307096) (lf 1335431) (lf 1335431)) (lf 417827) (lf 1630279) (lf 17248936173)) (node (node (lf 918828892453707908) (lf 125356405981236) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094042157) (lf 1712209) (lf 14093884496544365527102)) (node (node (lf 1677910023) (lf 139653412798566) (lf 1677910023) (lf 1677910023)) (lf 12282388627) (lf 16846135515) (lf 3309861)) (node (lf 85837127663781805736280084) (lf 106115557073053) (lf 9445746397716005126304) (lf 3408231))) (node (node (node (lf 13221601413) (lf 139648446742556) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 663621) (lf 679987)) (node (node (lf 7674638256168252850316) (lf 139650191573046) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719399) (lf 12470404365078690807826) (lf 17249018081)) (node (lf 118207768879239) (lf 1499191) (lf 12839366271999406604316) (lf 3391797)) (node (lf 6375612439) (lf 69823216705591) (lf 1099004218327990436) (lf 3449251))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (lf 127005338427527) (lf 6241787981) (lf 2007269)) (node (node (lf 7748434236364146507923) (lf 15302418532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452239) (lf 1761367) (lf 3457285)) (node (lf 1261025489527668744) (lf 8254890043) (lf 69825498701903) (lf 3506497)) (node (lf 6509830173) (lf 1144019871287656622) (lf 991333) (lf 3539327))) (node (node (node (lf 92918464454789) (lf 1376323) (lf 92918464454789) (lf 92918464454789)) (lf 483373) (lf 6376005711) (lf 17114816731)) (node (node (lf 12147925139) (lf 136353804124246) (lf 12147925139) (lf 12147925139)) (lf 12953460909) (lf 15101272279) (lf 3473689)) (node (lf 10404369013426366930962) (lf 4094124085) (lf 140202699579599) (lf 3424599)) (node (lf 53330676293649) (lf 1153027620096835744) (lf 15906676909) (lf 85772107743256)))) (node (node (node (node (lf 873787397950718084) (lf 98966515908636) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466531) (lf 56630687948871) (lf 17248919761)) (node (node (lf 9961593105863934074886) (lf 136351522422836) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315234853) (lf 6510223437) (lf 140204578693311)) (node (node (lf 47830433718279) (lf 17047576702) (lf 47830433718279) (lf 47830433718279)) (lf 1387141674136125460) (lf 14967070875) (lf 3309863)) (node (lf 103914654638235) (lf 851282596235411612) (lf 6913040483) (lf 3211631))) (node (node (node (lf 7231862348606289805445) (lf 12080930868) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113556504708) (lf 745551) (lf 2007251)) (node (node (lf 1543675923) (lf 123158187999296) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 14698602707) (lf 1157564758855778496)) (node (lf 819738705199775878) (lf 1396149973036613654) (lf 15101305037) (lf 3359031)) (node (lf 6375858199) (lf 8523341879) (lf 61029808136231) (lf 3219847))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 8486322024707295297670) (lf 7315496973) (lf 3080313)) (node (node (lf 29139004465171) (lf 1925187) (lf 29139004465171) (lf 29139004465171)) (lf 35737416605713) (lf 1540282755446259734) (lf 3244301)) (node (lf 88520954912905) (lf 12685107379) (lf 6376087639) (lf 3424585)) (node (lf 4362346513) (lf 1441187619047702560) (lf 876643) (lf 10939924496))) (node (node (node (lf 15944059559941) (lf 15302197348) (lf 15944059559941) (lf 15944059559941)) (lf 10994736881380318609442) (lf 7449862223) (lf 8255152189)) (node (node (lf 99516071190661) (lf 15033262176) (lf 99516071190661) (lf 99516071190661)) (lf 12953460881) (lf 123709622509721) (lf 3277083)) (node (lf 102265051635858) (lf 4362575925) (lf 53332690051105) (lf 3490139)) (node (lf 106113677893777) (lf 680003) (lf 1957999) (lf 98966247473176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x754491c3ab07bd 0x249e20d84d8924b 0x24a620f855109b1 0x24ae37a87b70f11) (w 0xcae19586410669 0xcaa496c30f0695 0x1a42497c1050462 0x24ce1df89318cda)) (q (w 0xf161e283cb0521 0x166a49ac62f0d21 0x1f143c949378d6a 0x1b743b984de8f27) (w 0x155449cc1550de2 0x24f62aa84de9277 0x1dca49fc57709d9 0x1f3c39f49418f9e))) (q (q (w 0xcec4a2c6f11287 0x24ca4a3c30502a2 0x1f143e149498ab6 0x1a044a6c7871297) (w 0x14bc4a8c585129f 0x119c0d949538bda 0x18f42dc495588d6 0x1c4411445b58b6a)) (q (w 0x16e600586c10d86 0x542388c64b0b91 0x191435049578242 0x6d41b0818692b3) (w 0x2504378495b835a 0x18c419d495d89b6 0x1f4c3a2895f8d22 0x1ddc3bd86d50db2)))) (q (q (q (w 0x258e31b84da92c3 0x133626a863f0999 0x4b426ac3050675 0x259e3e787cc92cb) (w 0x1a1434889698f82 0x13724b5c66d0ace 0x38c18f496d825a 0x24f608d893c92df)) (q (w 0x1ec2380c7c50e01 0x25c632f87cd0f9e 0x1c0a4b9c103099d 0x18e2381c7390f6e) (w 0x1d423d5c6dd0f56 0x1efc3b349758f8a 0x25e6282887c92ef 0x1f344bdc7cf0f09))) (q (q (w 0x19824bfc58912fb 0x1ad42ca49818ca6 0x1ce63db87389307 0x197a4c2c9430e69) (w 0x1e244c3c6d50f6a 0x25ee4bd87729313 0x1e343c5498b89b2 0x1cda4c7c757131b)) (q (w 0x26342c3499192ea 0x2656336868c9327 0x1a4e36e87cd0d25 0x1a424cbc62f0d19) (w 0x1f143c3499992fe 0x26763d9865e9337 0x19b4347499f8da6 0x25ce32d89729343))))) (q (q (q (q (w 0x8ac119890b0521 0xeb434849a38436 0xa424d3c66d134b 0x1f3c3a749a98496) (w 0x26b64c387529357 0x174447d49af87c6 0x26ce3a783e29363 0x1d3a4dac7cd0dba)) (q (w 0x8ac14849b79286 0x26ee081881e9373 0x1cda4dec2ef0521 0x26fe190899f933e) (w 0xbec1fb49c1860a 0x271618283209387 0x1c124e3c10310e1 0x26242c447058db2))) (q (q (w 0x1ca43c1876a9393 0xa424e5c27f0882 0xd324e6c5e50c1e 0xc4c19749cf849e) (w 0x7a4e9c0f713a3 0xbec1f749d581ee 0x9fc368872a93af 0x276607e81648e57)) (q (w 0x276e39b87c50f65 0xd2a4eec4b9099d 0x24d426c49df8792 0x278e127834e93c3) (w 0x27962c3897d1265 0xcba4ddc0fd1375 0xa9414849e7861e 0x27a63e28736854b)))) (q (q (q (w 0x239e43588e7003d 0x17324f5c78d0e75 0x9241a749ed84a2 0x27c61e6829093df) (w 0x22f24f9c9ab0f99 0x9c24fac8ed0412 0x1ed24fbc23305f6 0x5924fcc7530f6e)) (q (w 0x1f3c3ca49fb83fa 0x27f633986908f2b 0x9fa4ffc64d0699 0xb341ec47298e52) (w 0x94c1374a0186ba 0x281624686149407 0x281e261817b0a49 0x2826177822b04e1))) (q (q (w 0x136a505c2fb07e9 0x3ec0b64a0d926a 0x14cc0cc4a0f83f6 0x284e15686249423) (w 0x22dc09a8131003d 0x26dc1ef4a1591d6 0x1b7439f833c942f 0x1ce639c87c69433)) (q (w 0x14cc1c38685063e 0x1edc3e34a1b81c6 0x287e39c8684943b 0x1a124eac10b13a9) (w 0x104c2684a218a66 0x28964b486829447 0x1a1419c89430f81 0x205a513c66d075a)))))) (q (q (q (q (q (w 0xeb419c4a298d56 0x28b63a783de9457 0x28be16682c707d9 0x285e1d68a170671) (w 0xf7c4bac9750f85 0x3e607c816c9463 0x1362519c67b0c9d 0x25dc3cf4a358aaa)) (q (w 0x27824bbc6050882 0x1b5436c87d30ef6 0x154c19c87430e8a 0x1edc3bb49e1875a) (w 0x136451cc7d3146f 0x27843188637134a 0x194c33349e18aa6 0x1d7e3db875e9477))) (q (q (w 0x1d0e3e987b70e85 0x1b1a51ec6910672 0x28fe00587250f5e 0x290636e87cd1291) (w 0x290e12889e11001 0x24c434683b10c09 0x290c3fe4a458cda 0x198c12086b91006)) (q (w 0x105c51d84f91012 0x253c2c04a438ca6 0x1b4c3e18684929f 0x29264a68684948f) (w 0x26e41984a4b8b16 0x2936182831c9373 0x28a2527c30f0661 0x28a632986631486)))) (q (q (q (w 0x2e2521c55309b1 0xc441484a51839e 0x29561d683e294a7 0x1a4252bc3050671) (w 0x156c4cc4a5992fa 0x1b3a4ccc3b303c6 0xc4c06b46cf8da2 0x296e079801e8da3)) (q (w 0x297633d83150c9d 0x26342c04a5f897e 0x29864a4855b0faa 0x28d636e87731469) (w 0x1d14531c78d0ef5 0x274607989d094cb 0x1a02533c3150521 0xeb452b4a698cda))) (q (q (w 0xc141df833894d7 0x29be32a866294db 0x28f2538c66d0d09 0x29ce336855b077e) (w 0x162a4cdc99b0e6d 0xf0c1f84a75929a 0x29e6271866894ef 0x16124c7c98f07bd)) (q (w 0x1014215498b9316 0x29e453ec48b14f7 0xdbc1f94a7980be 0x2a06518868494ff) (w 0xc7c4c8c99107bd 0x120c2fc84529507 0x2a16202862b0c4a 0x29e4350863b0cc5))))) (q (q (q (q (w 0x29242c24a798b8a 0x18ac1548622950f 0x2a2e4bd85849513 0x2a3632984f90cc1) (w 0x17f2547ca6509bd 0xa42548c6231512 0x25d43414a938cf2 0x2996532833c92eb)) (q (w 0x2a56090830509be 0x46c49d4a978aa6 0x1d8e3c687629277 0x189237dc6db0df5) (w 0xc145394a998bd6 0x2a7632986629537 0x2a54fc6510cc5 0x2a6a363c6c90d8e))) (q (q (w 0x19442d846c98482 0xb3416383ee9537 0x2a8e24b8a609543 0x189431584650bf9) (w 0x2a9e25f8a32954b 0x189a554c72b0f4d 0x2ab624b8aab8bd6 0x87412a8a670695)) (q (w 0x2ac6187832c955f 0x7a3a3c6db0e8d 0xcbc4978ab38626 0x2ade1268290956b) (w 0x21d255cc6b91119 0x2af61288abb8d72 0x9fa36dc6db0e79 0x17ac340473d947e)))) (q (q (q (w 0x2afe3558888947f 0x2b0633c83190c9d 0x2282561c6ab1195 0x1c9413f4ac58d56) (w 0x1da63b484408e4b 0xa42563c38d0521 0x2ad4564c3990722 0xcbc1188ab2956b)) (q (w 0xd8c4dc4335866a 0x1fd24dcc5e90c8e 0x4640a84ab38946 0x1cdc3e286f29597) (w 0x2b3e01c832e959b 0x1d82568c2ab065d 0x22c15947618f52 0x2b5631889a495a7))) (q (q (w 0xcfa56bc06d0fc1 0x7a44114ad98232 0x18c43484adb83ea 0x2b7e4a2815495bb) (w 0x1b0636186c10015 0x296a361c3bf15b1 0x2b24558832f0072 0x3443274a5b861e)) (q (w 0x2b8e0f4858495c3 0xc14532ca6509b9 0x43c26f4ae58242 0x2ae44f08ac495cf) (w 0x17a454949e19116 0x2ae608c833c9527 0x296e10e825514b5 0x2ad610e8ab504b5))))))) (q (q (q (q (q (q (w 0x24ea562c25110e9 0x1edc37a493b83ba 0xcfa3dbc7530deb 0x2a2c5214ae98756) (w 0xe9c5544aeb8aa6 0x1a3434882c30c0a 0x2bb603581569553 0xf944d5c9ab0ee5)) (q (w 0x1b743b9893c95df 0x2bce27c887a95e3 0x133a57ac3050679 0x10ea57bc0d90a4e) (w 0x2bee2698af98816 0x228c4468a971179 0x2bf62aa88f8952f 0xc4c2698033003d))) (q (q (w 0xa9c19882710c9a 0x2bfe4ea83350456 0x193c11884bd003d 0x2bfc52989d50662) (w 0x112c2268ab50a8e 0x26e427c842b0886 0x94412683350cce 0x17c4ea86550b86)) (q (w 0x222219ac405043a 0x193c35484b115d6 0x14cc148836306ba 0xcbc40e82ab03d2) (w 0x96c1878a5b149e 0x17c10e8417080a 0x221432a85c30b8a 0x1f4c4d28aba94a7)))) (q (q (q (w 0x19b42a987770daa 0x1aa425888891486 0x296e32a84170c9e 0x1dec36c874515d1) (w 0x1abc43a893d0242 0x221420b8a5b0cfa 0x1f4c4a446d990e6 0x154c26f87770daa)) (q (w 0x1b6432386a91112 0x10ac245844b082e 0x21ec4398121080a 0x1b663c285848dab) (w 0xa2416682550da9 0x21ec215848b14a6 0x1714120866709f2 0x275432a8a290b86))) (q (q (w 0x2a74202821d00be 0xcf219ac57d066a 0x16da2e1c4dd0c6e 0x18dc26e46d58826) (w 0x1cfc3b985c28eef 0xf943db81548e7f 0x19b41d68a808ee7 0x7a429986d88ef7)) (q (w 0x294e32885b293ab 0x55a52dc6410695 0xb6c5564ab581ca 0x1f041f285890d06) (w 0x199a556c74f0f0a 0x2bae3298abb89f2 0x7d41bf8af11559 0x22a42a986b9152e))))) (q (q (q (q (w 0x105c575866d0d92 0xcd451485c50482 0x2a5e04580b68d93 0x1a12578c5550b11) (w 0x2c0618f8aff8c62 0x1b4e36987370f86 0x1aac45b47378f0e 0x2aec2154b038d92)) (q (w 0x194c02f842b880a 0x1a0c16d8aaa9577 0x1b743a787c107ca 0x2b94090862f0e7e) (w 0x120c21186ab11f2 0x171412084171576 0x28a40fa8b030d92 0x27ac18f46dd86fe))) (q (q (w 0x2b0a39fc1510df2 0x1b2635c86c90dba 0x1b7626f897b0b11 0x2af436449eb8aaa) (w 0x2af606c84d29577 0x2b0e43d85531111 0x108c3c385850d56 0x2afa581ca2903ea)) (q (w 0x1f143e186850cda 0x193a3e1c37f1606 0x291255fc4bd062e 0x1efc3e7879f0f9a) (w 0x11043368767155a 0x21dc44188891586 0x1f0c29785290d56 0x11cc2e285bb06fe)))) (q (q (q (w 0x21c451481f50846 0x2aec43847c3866a 0x224a3e1c3350f86 0x1f0c12886c913c2) (w 0x108c19a84170482 0x1b2656288a2866b 0xcd632983350cc5 0x17c19a86530855)) (q (w 0x1f2439d8b00866b 0x2ce03a80b28857 0x199a3e1c5071475 0xeac52b47cd8a02) (w 0x28a60e7816c93c3 0x29ca522c6b91195 0x1ec4444a738482 0x2aee4c8831c955b))) (q (q (w 0x2b161c381d7150d 0x193a580c4b909dd 0xcd21b4c36b06d2 0x127c2c043358f86) (w 0xb3e16780b09607 0xe6a059c0850165 0x1d5c1f2439b86c2 0x1e2e2c5878b0f1a)) (q (w 0x199a582c62f09b1 0x78c2c24a5b94b6 0x2c263288666960f 0x2b1a585c6550ccd) (w 0xaac1ce4ac78726 0x19b42998ac4961b 0x26164c2831e958b 0x2414587c5030cd1)))))) (q (q (q (q (q (w 0x241253cc33514f2 0x2c4653c83350d6e 0x2c4e2db84690b65 0xf9258ac4b909a1) (w 0x2c4258bc38303ce 0x1a4253cca790d56 0x1892588c5670766 0x2b6258cc62b08ca)) (q (w 0x137a56cc11915be 0xf1256fc41b0ace 0x2c6e1f883f705ea 0x5ce0b981751395) (w 0x2c76140828307a9 0x50258fc5a30b95 0x13b2590c00f001a 0x2b3c5584b238ade))) (q (q (w 0x13042784acf861e 0x4ec4734b258276 0xe3c1cb8290964f 0x2ca610183f6871f) (w 0x2cae02e805f0699 0x2cb630086031395 0xcc2597c05302d5 0x2cc607f816d0062)) (q (w 0xfd2599c5671265 0xf1c1c74b3585da 0x29da59bc3f507ee 0xbdc1768291071e) (w 0x12942cc4a77966e 0x12942b78598966f 0x15ac29d85949673 0x2cee04d81728a77)))) (q (q (q (w 0x2cf62ff84170b9d 0x2cfe0b5802f02cd 0x19a25a0c5270999 0xd745864b438d6e) (w 0xa42586c331065e 0xfdc1e183c705ee 0x9541a44b4587e2 0x1ed650e87b4968f)) (q (w 0x25043d84a1d8d0a 0x2d2e1e182909693 0x2c025a6c3c90691 0xb241524b4f89ee) (w 0x2d4602a85ca854b 0xfb25a9c10309a1 0x190c3514b5587b2 0x18f4325832c96af))) (q (q (w 0x18f4325833096b3 0x196c25c8b5296b7 0x1b3e367800a96bb 0xd325afc2ed158d) (w 0xf1c5634b6184b2 0xf525b1c3f707ea 0xecc4b54b6586ba 0x27c61e789f096cf)) (q (w 0xcc25b4c2890739 0xd225b5c6590476 0xb341a64b6d85a2 0x2d945b7c30f125a) (w 0x2b441984b65925a 0x3c006814695a3 0x1d663ad875896e3 0x24b21f0c7d707c2))))) (q (q (q (q (w 0x12b405d4b7393e2 0xc3c5b2832e96eb 0x2dde54986a296cb 0x50a5bcc0cb0c9d) (w 0xd220a1c145002a 0x173c48a414580b6 0xa04144839e96f7 0x2dfe32386a296fb)) (q (w 0x13425c0c5a30b8d 0xf845884b838066 0x1c3a5c2c3b30cda 0x2894498470f8eb6) (w 0x2e1e3368b10944b 0x2a4a5c4c3831041 0x2e2e35386a50c1e 0x19ac19d83a10d49))) (q (q (w 0xecc4da4b8d8c62 0x2d7c5a249b5970e 0xbdc1fb4b5f96c6 0x159c4984b638726) (w 0x19f62f4867c971f 0x10a230ac5e50c29 0x10142164429880a 0x169620485a4885b)) (q (w 0x96a20ac4030829 0x87412f425b843a 0x97610e825c84bf 0x17f2217c405085d) (w 0x86c11e45fd8bc6 0x8fe10d823e847b 0x293a502c5e51409 0x13ec5ae4a4f8caa)))) (q (q (q (w 0xa9610d82a496bb 0x91a2f9c5db0be5 0xffc25b4247842a 0x10361fd840c896f) (w 0x1682302c5dd0c09 0x84c11445a18bbe 0x28564378a148453 0x1b52059c1f90165)) (q (w 0x196c5a946d58cae 0x2b7e08d8ade96a7 0x2a125c8c12d15d1 0x18ec4dc4285850a) (w 0x2a162ee8b2c9373 0x2a2dcc2130b71 0x1b1400546cd8d9a 0x2e365800a8d8b))) (q (q (w 0x9fa016c6d70059 0x1c8c13f46cb8e42 0x9fe393827e8daf 0x11021adc74906b5) (w 0x1d9c22047218eca 0x1c9e3b584408e47 0x12da220c76d0881 0x1dc425b47498ede)) (q (w 0x14463bf8510896f 0x18e22d0c7910b41 0x1f3c38446398f5a 0xd6e3e2835a8e13) (w 0x1b9231cc7c50c71 0x1ea401646e58f52 0x1be63c686f8805b 0x1442386c78d0e19)))))))) (q (q (q (q (q (q (q (w 0x1d6c38345118f1a 0x1b9e3ad86e68e0f 0x1c82365c7bd0d95 0x1efc38947218f7a) (w 0x1b163df86c48e27 0x1c8a36bc7bf0dad 0x1ebc37547238f7e 0x1c563d787148dd7)) (q (w 0x1d2238ec7af0e39 0x1ebc2d047498f5e 0x2e3d1800a8b43 0x1b3213fc7a304fd) (w 0x1e0c39346cd8f06 0x1b8e3a686e28e4f 0x1bba38cc74d0e31 0x1d3439946ef8e9a))) (q (q (w 0x1d36471801e8e67 0x7a224c449003d 0x100c00f4407880e 0x1d6e425801e8807) (w 0x7a3b2c8e1003d 0x101400f43f987f2 0x1026204801e880b 0x7a222c445003d)) (q (w 0x21e400f444f889e 0x1dae46b801e8ecf 0x7a3b6c8bb003d 0x233c00f476f91d6) (w 0x1dfe453801e8ee3 0x7a3c1c8db003d 0x234c00f478d900e 0x1e8e448801e8f23)))) (q (q (q (w 0x7a3d4c7e9003d 0x74229401f904e 0x1eb64278452803b 0x114a009c01308a5) (w 0x219c3d640198032 0x1d36433874c88a7 0x1d6a2d2c2210b49 0x21943b2475b8422)) (q (w 0xfe642683f88ecb 0x2b3a204c2210811 0x8642d047ad8caa 0x1d9e41d87668b43) (w 0x1db23b5c85b0ed5 0x21bc3b7476d908e 0x1dc642987708edf 0x1e0a3bfc8430efd))) (q (q (w 0x1fec3c6478390be 0x1e4642b87908f1b 0x1ea23d1c83f0f45 0x206c00f47a98fbe) (w 0x1ebe557834e803f 0x1ef609a81310ed9 0x1cf618483070e79 0xcc456880310479)) (q (w 0x6400e88e68f7f 0x100a3e2c91b0026 0x239a3e7c1350262 0xcea3efc1350262) (w 0x172a3f4c3ab025a 0x1d1c19d480784a2 0xefc599881b8fae 0xe72413c12d060a))))) (q (q (q (q (w 0xcc42d983110bee 0x8cc32c8b5b0656 0x17d425486229097 0x2b441ce832e909f) (w 0xcc2432c6470cf2 0xd2a433c2330626 0x27e41ef487993e2 0x1d9a453c65f1123)) (q (w 0x226245dc0f10202 0x181c31248cf8836 0x12d420e86c691a7 0x1c9a46bc4db09be) (w 0x22da2b2c5650abe 0x1fa246dc3b30756 0x8c419848e1860a 0x23ae2eb890e91c7))) (q (q (w 0x21924fcc5d71159 0xe0c40f48658c76 0x12942c84aaf86fe 0x100a596c573159f) (w 0x13344b98b93897a 0x2e5e2eb8896972b 0x72a5ccc6070e21 0x72c04e81c71676)) (q (w 0xc144c289649677 0x4c43b349858756 0x26b44924b9b826a 0x4c43d14b9d8706) (w 0xdf44924b9f826a 0x17dc1268a929743 0x181c46986a30b92 0x9442e44ba38b46)))) (q (q (q (w 0x2e9e2d18607174b 0x2d2a5d4c3cb07e9 0xfdc1f882eb05ea 0x2eae2ff868e9697) (w 0xcb25d6c4970175 0xbac1484baf8072 0x44c36342eb85ea 0x27f62a689fc9763)) (q (w 0x257a5d9c54f0b09 0x16125dac3bf0232 0xc3419d4bb792fa 0x1612089c1131773) (w 0x15d43e24bbb8a9a 0x2efe31b833a977b 0x2eea005c00b0dd9 0x11ac04b46ed8a56))) (q (q (w 0x3dc08583f8812f 0x2f0608584ce9777 0x1db25e1c0db0d99 0x2f160098019003a) (w 0x247c00980190edd 0x2f261dc8690978f 0x2ec25e5c11702a9 0x46419d4bb1823a)) (q (w 0x1a444b386f0979b 0x2f4638781c6979f 0x1e143a3896712bd 0x1784341495f8f1e) (w 0xdc20a4bd38bb6 0x2f5e2f0868097ab 0x1a125ecc30b0c71 0xde61bc8bdb8ce2)))))) (q (q (q (q (q (w 0x1a3a593c13d164d 0x1a525eec2b9057a 0x1cb25efc2b9057a 0xe4c5c54be18d96) (w 0x2f8e35983c907de 0xcfa5f2c7330881 0x2f5a5f3c2b9056e 0xa5c3444bd78bb6)) (q (w 0x2f6e1ba8bda97d3 0x1eea005c00b01d5 0x1b1c3984beb8df6 0x2fb6303862a8e63) (w 0x2fbe2f085dd0d19 0x2fc615c82bb0395 0x134a5f9c6070d4d 0x11e43464bf58972))) (q (q (w 0xf7a5fbc5570b12 0xf42014bf9874e 0xdd41d283de97f7 0xae415d81c297fb) (w 0x2fa614d8be897ff 0x542600c6070d51 0x1d8c3dc4c038df2 0x301e30385cc980b)) (q (w 0x302625c810909a5 0x2fea605c3a10d21 0x231c5e24bfb8436 0x30363d08604978b) (w 0x1a3a607c3af07c5 0x119c2a34c118cea 0x1e742f94c1389a2 0x1e9c302479d8e4e)))) (q (q (q (w 0x305e2f5862c982b 0x2fe260cc92b02a9 0x9542e44bf986ea 0xbdc5c54c1b8c16) (w 0x2f8e35983c917c6 0x7400980190ee1 0x190c3544c1d91ea 0x30861c18834983f)) (q (w 0x13d2611cb2709dd 0x1d4c1ef4c258972 0x1edc0ab4c278dea 0x30ae370809e9853) (w 0x250c4b38ad50675 0x1acc1e28b8a95ab 0xbb41e28b76985b 0x279a5bbc6b305ee))) (q (q (w 0x196c1ca8c2f8212 0x30ce4b386909863 0x4640aa89450d85 0x30de1d083ee986b) (w 0x105261cc7431291 0x30ee26784d108ce 0x29c261ec00f01ee 0x2edc4984a319462)) (q (w 0x30fe30585cc976f 0x13bc276805d027d 0x310e3368a869883 0x645fd4c458ab6) (w 0x31260098414988f 0x312e26784d108ce 0x1a84626c6430b91 0x171a627c6ab0c0e))))) (q (q (q (q (w 0x181c19a86a10c86 0x2a02627c6ab189e 0xf7a540c5330706 0x251419f497592ea) (w 0x155c2a68768928b 0x247c00e8bc698a3 0x12e427c84ce978f 0x2a363558a8c98a7)) (q (w 0x1aa256cc3ab15b1 0x1bd40a64c55891a 0x1286250858a98af 0xa4262cc5330b09) (w 0xcb262dc2f705da 0x162262ec21f0436 0x7a62fc1571256 0xcaa630c1090216))) (q (q (w 0x250c19d4c63872a 0x1012633c74f18cb 0x3dc6304c6981ee 0x2b561d68ad498c3) (w 0x26ca2d2c5e70b49 0xcba4d9c3ad15aa 0x13042034baf975e 0x16144be868c98d7)) (q (w 0x2a463068a9092fb 0xcba636c08d0369 0xb8a637c1091592 0xb746074c7197ca) (w 0x31ce4c48584981f 0xcea4c4c9890b15 0x105263ac1190756 0x18c46324c7788d2)))) (q (q (q (w 0xeac4928a810e9e 0xeac0e54c658232 0x2f841714c798232 0xea4121833897c3) (w 0x2ec4122833c98f7 0x31f639487250d9a 0x31fe12483cf0691 0x1622640c2df07c9)) (q (w 0x9241a44c838ab2 0x321e2ba84ec990b 0x2ba2644c1bf0b09 0x29e42e44ae98232) (w 0x1a0a645c68b0b8e 0x4c2024c8d86fe 0x134429f8539018a 0x61a647c05d0996))) (q (q (w 0x14043324c91819a 0x325635c86689927 0x325e0f984a30b11 0xf5a64cc0fb065d) (w 0x19921e9c3d30512 0x15c05143d78d5a 0x194c26840578926 0x19962a484d88927)) (q (w 0xf1264dc13902cd 0x181c5bb4c9d8bee 0x2d460298b50993f 0x136a650c5f50c59) (w 0x161a651c7851282 0x14c0b4494d929a 0x328c2c24ca5869a 0x329e20d898a9947))))))) (q (q (q (q (q (q (w 0x13ba654c4a30db9 0x156c5624cab8272 0x19b452387d0958b 0x32b629983871262) (w 0x249a657c62f150d 0x27fc2784cb19282 0x1aac33449ff8272 0x32d62aa8ca29967)) (q (w 0x13bc65bc48b0859 0x32ee03a87669973 0x32f65b183c507e1 0x5b265fc5d51101) (w 0x328a660c16700a2 0x1a22661ca870c5e 0x2b4411e4a7594ea 0x196c197423d8662))) (q (q (w 0x331e3888348998b 0x33262fb82370b65 0x332e2e383350b91 0x16ca666c1e315e1) (w 0x1aac3314ccf8b46 0x334e2d18a9a99a3 0x13c25b6c2d516d9 0x3dc3b34cd58972)) (q (w 0x5144964cd78216 0x125c3144145861e 0x106c26f4cd98bd6 0x97602d825c99b7) (w 0x332a52cca590b09 0x47c3674cdd8b46 0x1da422088d7022a 0x338635786a499bf)))) (q (q (q (w 0x2772671c55b1111 0xf0c1524ce589ee 0x33a63ea893099cf 0x3352673cce71561) (w 0x12cc6514ceb827a 0x33be294854b19db 0xe045f4cbe907c9 0x33ce4b8868e99e3)) (q (w 0x85c19c4cf58cda 0x48426e4cf7842a 0x33ee03687e699f3 0xff424b84ad0876) (w 0x33ec0aa4cfd87f6 0x197a67dc1cf0402 0xff467c8cff9692 0xd941524d0187fe))) (q (q (w 0x23a2681c3f707e2 0x341e35a8d058cda 0x250c3d84d098b2a 0xcec686c65f1a17) (w 0x193a688c3051a1f 0x194c2674d138b46 0x345e182831e9a2b 0x1cea68cc3ad11d1)) (q (w 0x1aec2ca4c039806 0x132c01d84ce9a37 0x1dea68fc6531a3b 0x52409f4d2183ce) (w 0x148428f84ef019a 0x34961048d1a9a47 0x349e29085191a3d 0x1f5c38783bf038d))))) (q (q (q (q (w 0x3e2694c9490ab6 0x75c09f882500f2 0x34ae06681cf07f2 0x162a696c0cd027d) (w 0xbe43f34d2f83d2 0x34c6031806d04de 0x71c0aa86f50e15 0x4641df855b03ba)) (q (w 0x13d421683351a62 0x140446888051a5a 0x112c0b788a509fa 0x1c2e43b851f0a42) (w 0x2344695cd2b1a51 0x348c08788051a4a 0x5bc452870b09de 0x21dc28c851f0a42))) (q (q (w 0x13bc0878d2a8e17 0x147c290816f0a02 0x34a2692c8a510ee 0x349440281f50232) (w 0x229438588b902de 0x33469383f88e17 0x1c2c46884fd09de 0x32ca385c51f0a42)) (q (w 0x32ce38588e90a02 0x348e6598d231009 0x147c2258c4f0859 0x13f4468870b11d2) (w 0x34b427a470b9a46 0x147c2908cb30e16 0xcbc1898bfa8e17 0x219c20a4cb38656)))) (q (q (q (w 0x38c0a84d23801e 0x338447088b89a4b 0x18e41d0866d11d2 0x148c20083050676) (w 0x1d1c3ba81210a3e 0xff41ff8cf90efa 0x349e0fa815099c3 0xc0c532824104d9)) (q (w 0x21dc6918bfb0662 0x2eec329815500c6 0xffc67c877d0df6 0x2eec269812107fa) (w 0x194c670888f03ba 0x233428c8521088e 0x140c5dd84ce99c3 0x234428c85210caa))) (q (q (w 0x3642818d149a47 0x1ab468c88b89a2b 0x73c28185951a36 0xc1419d8d1502a2) (w 0x33844688d23111e 0x33e43be87470df6 0x147c29083ff07fa 0x338646681210a32)) (q (w 0xfe268ac3ab07c5 0xeb44b04d19818e 0x25044b64d1b8aa6 0x133c68f8d189a47) (w 0x146429085070ca6 0x1c2c4528ce1100a 0x33860808d188e17 0x1ecc31c86b31a09)))))) (q (q (q (q (q (w 0x346620083ff0cbe 0x175c46a4d2b860a 0x223c699c6591a5b 0x174446c4d2b9a56) (w 0x19b447486a10c0e 0xffc32f87b30c72 0x195c69ac8d50802 0x34ac699888f060a)) (q (w 0x233469187b09a57 0x338426784fb0cbe 0x146469583ff07fa 0x348e29185210a3e) (w 0x34ae2aa81d71945 0x1ec432f4d33825a 0x342469cc7ab1a6f 0x239269dc40107fe))) (q (q (w 0x348e452870b1a46 0x18c43b89f711a9 0xfec1fe843b0bae 0x34f6282897293ef) (w 0x13dc69fcd011199 0x2eec32d84cf1a83 0x34926a1c5190a42 0x80c37d88250232)) (q (w 0x197c69d87bb039e 0x350c4478d41060a 0x1c2c47285190a3e 0x34ee6918805114a) (w 0x1acc6a1c1191719 0x18e46a2c66d11d2 0x197c3dd87b30e8e 0x147c20083ff060a)))) (q (q (q (w 0x23946918805114a 0x350c4744d478e16 0x2b446164d438cda 0x237c426894911d2) (w 0x352e3d583031a93 0x259c28f840107fe 0x2eec32d87471a8a 0x147c32f87bb0f62)) (q (w 0x23444528d47111e 0x239469188051a76 0xff44b64d238e16 0x12b42cb496d87fe) (w 0x1b5c0528c2a9a77 0x2f9c0aa81c30702 0x1bec38783df17fa 0x26bc3dd87590e8e))) (q (q (w 0x2374424843d0cbe 0x4640ed83ab000e 0x70e2ea88d8814b 0x2014615c16f0149) (w 0x351e1d58d109a8b 0x25cc44784ef021e 0x146428f852109f6 0x1ec44a0896c9a9b)) (q (w 0x23346a8c65f1a9f 0x30ac4028d4d1aa7 0x1c2c4728d231172 0x33fc26e470b914a) (w 0xffc1fe810f1a47 0xc4418981849a9b 0x8cc1954d55865e 0x356630386a09aaf))))) (q (q (q (q (w 0x4b45e8cbd10ef9 0xeac0f1896d0aaa 0x356e45c88a502de 0x1b5c0ce83731049) (w 0x1ec37080b50172 0x125c05487e7013e 0x197c3dc898d0b12 0x1c46e8849087a)) (q (w 0x2641ef829705b6 0x5bc38781c90576 0x78c1d5875907c6 0x1eec32f400790ee) (w 0x31221b9c0070577 0x2d7430684110826 0xdac1b2888f0d52 0x334648837f07f2))) (q (q (w 0x237c25c84fb09de 0xeac3dd875907be 0x197c45c88d103c6 0xdcc2a4855b11d2) (w 0x2f621b5c8b911a2 0xd5e20083ff06ae 0x23446ad836b1199 0x34b21b5c70b114a)) (q (w 0x33841b9c4cf0cae 0x209221ec4ff0972 0x7f40c046e1973a 0x3016602865e97b3) (w 0x2f442704c498876 0x1372270c3ff07fa 0x21da5e8c3ff07fa 0x25b44664c9180f2)))) (q (q (q (w 0x22941b5843d12db 0x9842e4443d99fe 0x18342b986a69ab7 0x60c00e83651abb) (w 0x4c1fc4d5f8302 0x358e2528d61803a 0x1ac429f85411abd 0x7545184d5f91be)) (q (w 0x149c2a088250706 0x10f46af88e9075a 0x229445c870b06d6 0x10f6118887686d7) (w 0x6126afc65910cd 0x197a0c2c361072a 0x34cc4664d658f72 0xffc28284fb11a2))) (q (q (w 0x128c6244d338a4e 0x23443f383fb07fa 0x5a4104820500c6 0x3344128d3302ce) (w 0x59c27d8d5287f7 0xfee06683fb03f6 0x5b2624cd511149 0x7ec0c04c919922)) (q (w 0x233427d8c909a67 0xfec1fc8d331892 0x2294385836b19c2 0x250427d896c86d7) (w 0x12e41b943fb8f62 0xfec6708d4f119a 0x25b62b88d0886e7 0x197c1b583731149))))))))) (q (q (q (q (q (q (q (q (w 0xdce2548d6286d7 0x60a624cd030655 0x237c6248361072a 0xc4c11883f89893) (w 0x21da648c32f0656 0x10f41fc4d039aae 0x34261198876887b 0xcbc10183610305)) (q (w 0x350a624c6bd1892 0x252c34286311a32 0x1eec3d985490e8e 0x14cc0f4865f18e6) (w 0xe544128c4911a2 0x34c32d832f06de 0x1c2c1b58805087a 0x614681443d914a))) (q (q (w 0xcc20c2c70b1a5a 0x34b432c818501a6 0xcea069cbbb087a 0xfe20c2c1190742) (w 0x2e2063c0c7020e 0x21dc3f382fb03fe 0x2640538063092e 0x7740e281550b12)) (q (w 0x1acc6a185490232 0x1d1c053c66d11d2 0x26343dd870f0df6 0x15c46a1443d8f72) (w 0x23a421e88d10d6a 0x1ecc3a386390cda 0x10041ff865f0f76 0x10f668088cd02de)))) (q (q (q (w 0x38c1c3899f063d 0x223c182843d104a 0x22941b5880501a6 0x10f66a288b881a7) (w 0x31263dd874718e9 0x22941b580d30879 0xdae624865e81a7 0x61a21ecbbb065d)) (q (w 0x122c2784c4986ca 0x13e42774d0389de 0xc7c38181969a33 0x353e1828bcc8e07) (w 0xc141c380e30e05 0x358e23384d08e07 0x12e462984f91825 0x358c2674d678ca6))) (q (q (w 0xb6c1f288b89ac7 0x18c43b826f1a62 0x304c2674d3182aa 0x1d641208d309827) (w 0x33e43be81210df6 0x359c46683fd07fe 0x5bc381888f1776 0x209446881e90a66)) (q (w 0x34c457f8a649a63 0x33e43ba894b0242 0x359c46683fd07fe 0x7a4381888f1776) (w 0x5bc41288d10a66 0x29941b78d5494cb 0x5bc381888f1776 0x23440f485330ca6))))) (q (q (q (q (w 0x3540c04703904a 0x201467085071826 0x2392381c6530e06 0x2bfe0698a658f86) (w 0x9aa5ddc2db04e1 0xf94120822305b6 0xc141bf8ae5063a 0x34c51d88e484d7)) (q (w 0x3386211893e95cb 0x23a4357c6af1539 0x34c618286390cda 0x100443b8c91111e) (w 0xff41ff8cf90eea 0x34c2648c8cd100a 0xffc67c87750802 0x223c466880507fa))) (q (q (w 0x9aa648cc91072a 0x55403186db0eb2 0xffc67c877d0df6 0x2b22135c12107fa) (w 0x24bc1368271058e 0x24be46f884d0462 0x21dc497826b111d 0x22e40fa815500c6)) (q (w 0x33e43be86fb1922 0x2b9427c88cd0242 0xff41fc8aff100a 0x31c32988d107fe) (w 0x1c2c06988e50e06 0x1abc45c426b914a 0x138469483ab11d2 0x2014090855503ba)))) (q (q (q (w 0x234427c8507119a 0x24be2bb8d1889c3 0x23a44978cb51199 0xffc08c81dd1a52) (w 0x24bc0b38804925f 0x133c29380cd02de 0x68400e80d50ca6 0x35427084cf1ac6)) (q (w 0x194c38180c704d6 0x1c2c0b788a511be 0x31e46880d311ca 0xf7a06ac94911d1) (w 0x9ae1bf81a198ce 0x3342270c1dd0b09 0x237c1b947038ca2 0x1c2e2848b4286e7))) (q (q (w 0xfd2497c6bb0cd1 0xefc6a74ae58742 0x2c3a648c74715ff 0x1aec5874cb58d6e) (w 0x355629f84cc9a63 0x31c0698cb511c9 0x13b402e84ee818f 0x359e28f818681a7)) (q (w 0x13ca6b4c93311d1 0x78c1f14d6b884a 0x34a6b7c3ab1adb 0x199a6b8c4b909f2) (w 0x1c343a24d738c7e 0x31d41d581c71aeb 0x1adc3304d778232 0x16c278466189fa)))))) (q (q (q (q (q (w 0x35ee35b88d09af3 0x322a6bec9a71171 0x198c31e8c8b8c0e 0x1f5435c8d7c9aff) (w 0xff42a98a4314c6 0x1aac4744d7d87fe 0x2bac54e88cd1afa 0x35ee54e8d7b114a)) (q (w 0x5b26bec5490b21 0x1b40aa4d8183fa 0x36162a989a69b07 0x23926c3c07304dd) (w 0x35464528d7b1aa2 0x2f9c14b830b17c1 0xeac1f183df0676 0x1d1c37d815500da))) (q (q (w 0x229446e88490eb2 0x239415d880503ea 0x29043d84d899af6 0x1acc4748d8b8cbe) (w 0x18c46874d8d9172 0x22946c48d8c9a1f 0x201408c8d7b11ca 0xc1469c4d89914a)) (q (w 0xc7a69cc40107fe 0x3f40b44d8d870e 0x13bc02a851f0302 0x5425c84fb09e2) (w 0x15240034d8f826e 0x23346c78d88800f 0x6026a8c0c71aa2 0x15428f8d3313b2)))) (q (q (q (w 0x12e427d84f109de 0x13ba4ecc137002a 0x4dc32f87bb000e 0x276445c84fb0972) (w 0x22946bd88e5018e 0x27666a988e4800f 0x361a699c07310ed 0x14642674d8985f6)) (q (w 0x1c6a94d8f8a42 0x1e4528d7b11ca 0x354e49d84390db9 0x36460ee811907fa) (w 0x2fd40ff8393012d 0x149c1fa83ef016a 0xe8404c84970fce 0x27dc64b858500c6))) (q (q (w 0x26340aa81c7038a 0x1ee437d870f0ec6 0x3644466865f0f76 0x5bc08c81dd05f6) (w 0xd841b283ee812f 0xbec084809982fe 0x540068877012e 0x19fc24b8580812f)) (q (w 0x284528858486cb 0x358c00c8527094e 0x2ea050cd8f099e 0xc7c0d1819b06ca) (w 0x68e44780d9021a 0x640ff808d12b5 0x23a428f85770302 0x284263866d1a86))))) (q (q (q (q (w 0x3400a88df0346 0x12e44478305100a 0x2ec0d288248143 0x161424b81cf03d2) (w 0x13820d1c5270b02 0x2fd406c831f0cfe 0xbec03880a10346 0x263443b8c970fce)) (q (w 0x1eec3dc87470db6 0x34e4680865f119a 0x201404b888f060a 0x26340538180812f) (w 0x1ee43a386fb0e1e 0x34e432f851f0f76 0x195c44783051a6a 0x2860b7863b0cb6))) (q (q (w 0x197c3dd87471a85 0x1f9a053c5491a72 0x270c4fb81ff0946 0x2620d1c39510ee) (w 0x1d8c0d1887705f6 0x29c447865f0f72 0x540508097002a 0x29445c4097900a)) (q (w 0x1c40280c7012e 0x5bc6bd88e51aa2 0x19942ca4007914a 0xff43d883fb1282) (w 0x35d419d409787fe 0x13fc0694099838e 0x351428f852113b2 0x94c58f40a191ca)))) (q (q (q (w 0x175446c80a5884e 0x197c5a48bd0814f 0x68e0878137119a 0x3f44478aaf1a2d) (w 0x1b6c0b280d90206 0x68c699865f0f76 0x201400a8bd90347 0x30ac40285051856)) (q (w 0x31c6bd88e50142 0x28600388d1114a 0x43c09b8bd11199 0xd961828d8c834b) (w 0x40c07e888f104a 0x69406c877d0db6 0x34cc282816b02da 0x301467e41a58412))) (q (q (w 0x146428f859307f7 0x147e37c8d64894f 0x1996036852182aa 0x744253820b0fce) (w 0x35a20c0c8250302 0x15042c989370a92 0x1ee44b3876319fa 0x604101865f0f62)) (q (w 0x69440280150232 0x1c46880a11172 0x22946bd88e5018e 0x23946a088048303) (w 0x28445c81a50302 0x31c6bd800711a2 0x46467d4007914a 0x31e0ed83de8143))))))) (q (q (q (q (q (q (w 0x350445241818756 0x1eec3a387e8834b 0x141440244a78cbe 0x40c42541a5834a) (w 0x19fe43b820903fa 0x209432f8beb0141 0x14c03e40a1973a 0xbec105827104d2)) (q (w 0x8cc36a80a11172 0x229433f880510ee 0x19b44b889a48143 0x1ac445c88e90cff) (w 0x164c2cd85490d7a 0xdce00c83729097 0x25ca1fdc3fb1095 0x12a425283730a36))) (q (q (w 0x146e46f859b0b2a 0x8ec5fd80f71729 0x187c2d985b10346 0x1af445c884d1096) (w 0x19641fd88050a36 0x2860d288a50142 0x28605085a30385 0x3bc18984c101ad)) (q (w 0x15c42c841a38266 0x2860508d2c87f7 0x82428dcb9d1171 0x1b862a086e08c3f) (w 0xf9434482db182d 0x252c2a088250706 0x197c3dd87b30eb2 0x163c2c681cf0a4e)))) (q (q (q (w 0x1bec6c1458d8142 0x46432f81cf0f76 0x82410588050fce 0x1636452858d1172) (w 0x12442c7c0191ac1 0x237c316862b08da 0xb341fa446d8a26 0x2b1c49bc2e904d2)) (q (w 0x1af443b82331386 0x256e2c688df109a 0x7ac4b9c9ad07c9 0xcb41b78391104a) (w 0xbf414887e70622 0x213416d82f305d2 0x1f9e119865911be 0xdca236c46d0b31))) (q (q (w 0x118c1b9c4a511be 0x6943f3846c934b 0x22e429c89a50b1a 0x2092236c0a112b6) (w 0x252c34285410706 0x197c47487b30cda 0x21da3f3c5270d62 0x256c45c87e708da)) (q (w 0xb54552446d8142 0x270c5b183f5158e 0x21dc46f884d05f6 0x11b437088b90d7a) (w 0x28605088a50b1a 0x35aa236c8df0b1d 0x3424198458d826e 0x1b862d185b68b1f))))) (q (q (q (q (w 0x1f9e25485431095 0x18e24adc3ad07b9 0x31d408c87411a1e 0x80c40288b90756) (w 0x276620083ff03fa 0x15242b584d91199 0x19ac3d885251282 0xffc1fe8d390cbe)) (q (w 0x212c1b984bb000e 0xc144ec87e70a82 0x22940d280a1111e 0x121424386a686e7) (w 0x25c4b688cc8fcf 0xc7c07188050412 0x1eec36d8305070e 0x2e8445c40979a0a))) (q (q (w 0x1d6469c80971097 0x212a04bc65f0f76 0x20940d280971a0e 0x1eec3ac8d3906e6) (w 0x2294050888f0cbe 0x1664683851a812f 0x15cc402861f134a 0x19b418f88e901c6)) (q (w 0x14e429f846d070e 0x197c3dd86db012e 0x6941b988251a72 0x28444788a5060a) (w 0xc141d6833a812f 0x25c33488e48143 0x69604b88e50d6e 0x6921b9c4bf01a5)))) (q (q (q (w 0x25e04b88e50a06 0x1a520d2c37f0639 0x3f4629451b92fe 0x1324198461f8ca6) (w 0x25b604680ba9097 0x33642c449a58956 0x152433581dd0d06 0xf2c3078c2d0d46)) (q (w 0x237c426828105da 0xc144b749d991d2 0xe3c447882513ef 0x21341b789d9158e) (w 0x1eec36d88b911be 0x1ee44c687b31296 0x239404b88d10cbe 0x350a4ecc8a51af6))) (q (q (w 0x7a434285850a92 0x252c3dd87470a66 0x197c3dc898d0f66 0x35ec472809711a2) (w 0x19041b64a51914a 0x2fd45498291078a 0x3640d989550126 0x46423681510a8a)) (q (w 0x21342ba857703ba 0x2344452800711be 0x35224aac8e9012e 0x1eac44783030cb6) (w 0x5445c680d91a72 0x20944aa81dd0232 0x22e420083ff14a2 0x259c3dd86fb0e8e)))))) (q (q (q (q (q (w 0x2334474865f0f62 0x239404b88d11a02 0x29464ec88a51af6 0x3ac1c586eb0e95) (w 0x4640a88b8d1a72 0x2554616829303ba 0xc46f884d104a 0x1bec3a388b90012)) (q (w 0x340446688e90f76 0x1ecc528835713b2 0x239404b88d10cbe 0x352a001c8a51af6) (w 0x10041ff8119171a 0x1ec44b387bb0e8e 0x26342c285490cb6 0x25c468865f0f72))) (q (q (w 0x22e44528d7b11ca 0x14cc5288387111e 0x2344474800303d2 0x3645654009812e) (w 0x1bec00181e90012 0x25c468865f0f76 0xe4528d7b11ca 0x18a406c846f0365)) (q (w 0x14cc24b8151104a 0x162408c846d0a4e 0x15d42bb81cf0b0a 0x183c61683f30a92) (w 0xc14082ed0796 0x237c42688e913b2 0x340446688b9000e 0x1ee44c687bb0df6)))) (q (q (q (w 0x239404b88d10cbe 0x23446c588a51af6 0x22946bd88e5012e 0xc35980d48007) (w 0x22e432f87b112ce 0x239404b88d1114a 0x21245f040039af6 0xdbc448400791ba)) (q (w 0x31d4181843d0cbe 0x239445289430756 0x234400181f51af6 0x239469b865b012e) (w 0x34b447240099af6 0x35ec47280a71af6 0x229469f88770012 0xa004cd7b11ca))) (q (q (w 0x24447830506d6 0xe4528d7b11ca 0x288a004c1ef07bd 0x1e41fc40978202) (w 0x15542c240a780e6 0x3ae21684ec81ab 0x358c2a3844b0a26 0x9c443380a686af)) (q (w 0x23921b5c2330cb2 0xfe21c5cd7b0bae 0x1b54188826d1352 0x2d6c19882a7014e) (w 0x8cc6ab836b10ce 0x40c32d838b11aa 0xc40288df109a 0x96c2e4400390ee))))) (q (q (q (q (w 0x1acc4f088b886d7 0x90452b83a10d46 0x23a43a386070b92 0x19ac33687bb0b46) (w 0x34e432f88d911aa 0xc44785d50bae 0xe6bd88e5114a 0xe2e08184fb13b9)) (q (w 0xa9221ec4bf09dd 0x9bc1a6834f062a 0x236443b825104da 0x11be00188df0baa) (w 0xc58488e50272 0x1d2e05388768dd7 0x14c2db803107f1 0xd3c320864b062e))) (q (q (w 0xd32433c0030696 0x9440538891862e 0x29e2ea88d910ee 0xa452c0030272) (w 0x229437540a7814e 0x1ec2375cb0911ca 0xffc1fe865f146a 0x234437588cd114b)) (q (w 0x2376078874a91ab 0x40c447837d07bd 0x6fc32f87bb0eb2 0x34dc4a084dd09b2) (w 0x8240fe88b9104a 0x35340b58169039e 0x1bac46683ff07fa 0xdfc1ef495591aa)))) (q (q (q (w 0x219c1d081b71353 0x237646e816690cf 0x13743dd875910cd 0xff43d8894109b2) (w 0x25541ff86eb119a 0x1964081858e8dd7 0xc375888f061e 0x22e410488dc8b1f)) (q (w 0x197c4aa88d50b1e 0x163c098874a8b1f 0x9b22c7c00312aa 0x2c2447246eb84a2) (w 0x4d4652458f8b1e 0x23341ff8d228e97 0xc08783fd0272 0x235628388e490cf))) (q (q (w 0x1eba433c58f10ce 0xc46f884d13e2 0xd3432085b691bb 0x219c12888dd045e) (w 0x219e43b85a30006 0x234433186171995 0x163c328850919a6 0x29c23745098b46)) (q (w 0xff42b384d8814f 0x197c3d8894107fe 0x11bc27d88cc88df 0x239443388e90b1e) (w 0x163c46a81c30a12 0x14263558d7e88df 0x34b22c7c8a514c9 0xf241a7446f88de)))))))) (q (q (q (q (q (q (q (w 0x2296320866690cf 0xc46ac13914b5 0x1f3447248dd8a02 0x1f362c788cd08de) (w 0x122c59583350859 0x4e431f84ef09e2 0x237400183430a02 0x163c466846f11ca)) (q (w 0x22941a643438f9a 0x140400181390686 0x163c466846f11ca 0x163e4b38b868687) (w 0xd0e1a1870b11a1 0xd0e1a1846f11c9 0xd32237c64d0695 0x196c19847cd84a2))) (q (q (w 0xec0b448a58206 0x1544ff403b8066 0x111c2bd48dd80a6 0x27664b38b1092ab) (w 0x1ec24eec64b0699 0x29c47249d993b2 0x104c69640a78f86 0x213400180a70f9e)) (q (w 0xcc2053ca650686 0xcc21a1c30f0cb2 0x27fe32c823301de 0x288e261817b01ad) (w 0x137251ac2410b81 0x197c3d889410236 0x29c40283fd07fe 0x19ec55f4a51919a)))) (q (q (q (w 0x103c5fd829108da 0x21342d985b1045e 0x296e32b800311be 0x17d41488a5d08d9) (w 0x109c3058a5b0bee 0x195c58f85c90846 0x12e446f884d0b46 0x21dc696800304a2)) (q (w 0xd0a0e1ca510386 0x13242db446d8466 0x110c2528a90909b 0x258c19e4a518d62) (w 0xe741ae834894b7 0xcac1538ac9158e 0x109c6354a65861e 0x28f2548c4f309de))) (q (q (w 0x19b450b8a270afe 0xc44196457f875a 0xb944de4a278466 0x934174826e937b) (w 0x11742868440955f 0x2d262d188069623 0x194c18781090661 0x6400e878c971b)) (q (w 0x1b425d0c8130026 0xcea368c4bd01ee 0x25044a1812112c6 0x2f660e88d2497a3) (w 0x321a39ec73d063d 0xe1c5104be1897e 0x7842c44beb8cda 0xa7c3444c058946))))) (q (q (q (q (w 0x252c4f48385063a 0xcf402684dc982f 0x1eec3d887471282 0x154c5064c2b825e) (w 0x85c0d24c6b875a 0x19545b24c758426 0xdfc4c88c74990f 0x117c0414991907a)) (q (w 0x136c4b889348107 0x117e2b383b319fe 0x174441c846d10b1 0x3640878c86994b) (w 0x189a643c15702aa 0x2a1a669c41508c2 0xd2266cc5330706 0x3fc5b54cfb84a2))) (q (q (w 0x4d4098875b19fb 0xd9c5bc4cff861e 0x944148875b0b4a 0x218c108822b049e) (w 0x5425bcc655061e 0x3640878c27984e 0x42440c838303b6 0x1d6a680c1450742)) (q (w 0x34060628d010216 0x321a682c6b714dd 0x1d4c13786f500c6 0xd744f883df054a) (w 0x218c10883490742 0x321e1b783db061e 0x26e4570c5a515c1 0x16c12482510eb6)))) (q (q (q (w 0x20e42368231190e 0x341442a81f50422 0x293c32a8ad1065e 0x9ba643c30f1a02) (w 0x514028805b19ce 0x1eb419780c50eb6 0x340632a830f10c6 0x2b1c642c3c71909)) (q (w 0x321c42288391a02 0x321e18788630422 0x24b456480f71619 0x8445b78863158e) (w 0x34061878c870caa 0x34043ad802f04e1 0x2b24586834d049e 0xa9c32a8ac7061e))) (q (q (w 0x24b41ae82910556 0x218c6438b6f0422 0x8cc5bc4d019072 0x1eb4197832d1072) (w 0x24b45b7834d1a02 0x2de632a830f190e 0x1fe2643c6ab14dd 0x2de65bc8d018f86)) (q (w 0x238e32d810b11c5 0x1d6a4e7c13d139d 0xd3407f8d07849e 0xc3c67f846d13fe) (w 0x4d4098875a99ff 0x348e2e8885c9a13 0x342411880790dd6 0x2de44348cff10b2)))))) (q (q (q (q (q (w 0xd341288d229a4b 0x33fc42c830f1a4a 0x1d6a67fcb7910d2 0xd3412780f711c6) (w 0xbc1364d23861e 0x117c4364d258462 0x8ac67389f1108a 0x9b41378329064e)) (q (w 0x1d6c09e805110a2 0x218c10883471a4a 0x3140878b7910d2 0xca628f8150864f) (w 0xbec4224ce783ce 0xbc40c827119ce 0x16c3ad8231020a 0x43c06283270692))) (q (q (w 0x2de4434830f1a46 0xc9e06c8cff0ff2 0x50222fc11b08bd 0x16c128865b15c2) (w 0xf7c1d0834b0692 0x26e432f87bb0eb2 0x11b4187821106de 0x21a40ed84d7064e)) (q (w 0x11b667f87f916f2 0xdb412780cd0281 0x2dcc4f882910692 0xcbc195863b0456) (w 0xc3c431821108da 0x117c43684d7064e 0x33fc3fc8b7910d2 0xc3c22f886d18fe)))) (q (q (q (w 0x33fc3fc8b7910d2 0x1d6c118826888db 0x2dbc1a4813b0592 0x26e618789cf0492) (w 0x1d6c1188a6504d1 0x218c108834d0276 0x26e418789cf064e 0x944652885c9373)) (q (w 0x21a423688511372 0x341a236c32716f2 0xdb44968349019a 0x8c411582910786) (w 0x2b1c197832b0c76 0xc9c18788630422 0x2114642846d108a 0xf7a193c30f08da))) (q (q (w 0xc9c41c446d83aa 0x265e4cb84da864f 0xcc24dcc8dd02d5 0x743ad4a658c9a) (w 0xcf2570c0130032 0x197c4344b6f8242 0x1d1c1d58cf696e7 0xefc67b4b798f76)) (q (w 0xb2e165871098ff 0x324a5bccb790cbd 0x15243534c938caa 0x339e3a1868e994b) (w 0x198a67bc4f91615 0x341e32a8cff8d72 0x2dba691c20907e9 0x1a325b7c217042a))))) (q (q (q (q (w 0x1052696c66d0aa6 0x321c4364d338466 0x1d1c53187d718d6 0x1fe40908b6f0e8a) (w 0x215468388450f86 0x210467b88511a0a 0x14cc2c54c6b864e 0xc9c5bc8840990f)) (q (w 0x2162193cc6b10d2 0x289c1484b798bae 0x16cc12685f7158e 0x19642d1823304d2) (w 0x175c42c883905f6 0x31ac43488630422 0x30fa193c327108a 0x4b419e4c3f849a))) (q (q (w 0x85432f87bb0e8e 0x181c5524cf7842e 0xe345134d358d66 0x7940ab4a278cb2) (w 0x31ac2ea88689a73 0x2cd2193c32710ba 0x32f45b18ac7078a 0xc8c1c38818966b)) (q (w 0x84c10b80d901fa 0x29ea635c327107a 0x58a65ec5c9091a 0x1d6a69fc13500e6) (w 0x58c1a68079062e 0x32a26a0c2511a7e 0x2cc3ee81e10aaa 0x120c6a0810f1a12)))) (q (q (q (w 0x105c2178a7b091e 0x2de2059cd3f09ae 0x2cc2ea885d1692 0x1e40b6850510aa) (w 0x175442e8d411a12 0x141c64a40b39072 0x10bc67b8868885f 0x7ec0594b79908a)) (q (w 0x10bc43440b3908a 0x20645bc88410166 0x31d418e8845070e 0x20f44f4821318d6) (w 0x325a059c217064e 0x46c2aa806d1832 0x1f760e781ff0fba 0x20f25bcc65319fd))) (q (q (w 0x211260cc32718ea 0x31ae4f48c1916f2 0x218c2a2853d15c1 0x18245a88a7a95c3) (w 0x2d2417d85c904de 0x216441c85a304a2 0x31d62ea85d710ba 0x31d2654c63d0b91)) (q (w 0x21a460c884509ae 0x2172635c9e918d6 0x1f741fb4c758baa 0x21523eec6b905f6) (w 0x234a3eec7dd1a62 0x2dca64ecba3193a 0x20643d888390fba 0xcf4071836f1286))))))) (q (q (q (q (q (q (w 0x21040908321063a 0x1fe460c884518d6 0x84c10b82150166 0x2ce4f48327107a) (w 0x327206ac1dd01a9 0x21644228c9f0d66 0x175c60c885d1072 0x1f7643182110baa)) (q (w 0x2062635c0b31339 0x8240fd8855158a 0x331a64ec327107a 0xf7c2ff82510742) (w 0x33de0ee8588998f 0x7d46968cc71081 0x2114436837f16de 0xc9c41e86b90d56))) (q (q (w 0x2cc3e887410ea2 0x140c42a86631072 0x31ac43486530cce 0xf942978c7096df) (w 0x7d42c28c970966 0x18042a98a4306fe 0x1ae44368855108a 0x199c3318cd10a06)) (q (w 0x2184424827b04ea 0x106c3298327107a 0x2dbc42e841b0b82 0x1dd43a88219042a) (w 0x21a405987970f0e 0x31ac4348d0118d6 0x9d618a83488167 0x20f41098217137d)))) (q (q (q (w 0xdbc1f7427b864e 0x1e5e4cf831c8b83 0xf7a424c4850b35 0x18bc52148618766) (w 0x16224dfcbf708ea 0x2cf44cb4b6f892e 0xd24087864b09be 0x264259ec553069e)) (q (w 0x13f43344991864e 0x122c128842c98d7 0x2cc575885098e3 0x340603c816c998f) (w 0x1ecc5b9ccc716e5 0xcf44204d0993d2 0x85c10a810f0272 0x13ba698c0b310a2))) (q (q (w 0x3434698446f88de 0x34fe20585aa9a63 0x3506663827b10d1 0x331c434899f1831) (w 0x195c2548bd49833 0x133c2cd81b5099a 0x2144101854109ee 0xdbc60c88450166)) (q (w 0x84c18e83871032 0x2f56193883d042e 0x2112235c46b0829 0x24c26a1cc191386) (w 0x20e417d855b186e 0x1ec44b38c19108a 0x2154109831d06de 0x1ecc31c84b117aa))))) (q (q (q (q (w 0x19b410c8327107a 0x8663dd86db042e 0x8625eacd431071 0x21a45b9827b01b2) (w 0xdbc5ea4219998e 0x197c3dd86db063a 0x331c4348213042e 0x304a5eac327107a)) (q (w 0xe1c3cb4c378202 0x85c5ea81fb1032 0x20f466388690426 0x2f5660c8845064e) (w 0x21b4351860718e9 0x350e66388690432 0xf244208d0d1571 0x331c4348217042a))) (q (q (w 0x1b6c2e0831c9a1b 0x84c10b865f0f76 0xc9c41e8cc710d2 0x34346a1867918b6) (w 0x8644368bd50ff2 0x306442288630422 0x331c69888688423 0x86655c88408427)) (q (w 0x170666387dd10d1 0x9a418b80310eb5 0x109c273834d04de 0x2cc4288b4904a2) (w 0x170435f82fb0432 0x17542eb885d10b2 0x214427b8747042a 0x2dcc3dd86db0166)))) (q (q (q (w 0x331c43482111072 0x34242e04219842e 0x13ec3fc45c190da 0x86605988510432) (w 0x5ac46e80f10eb5 0x86464e8167167e 0x1f7605988510272 0x217666385d710d1)) (q (w 0x2d24267842315c1 0x86442e88590cae 0x31d405988510972 0x286c6a0881901b2) (w 0x84410b86bd10aa 0x331c43487dd0ff2 0x8463368327107a 0x844420894318fd))) (q (q (w 0x84666388691a6e 0xc9e6638d3710d1 0xc5c2778c710699 0x1e43ad84c1164a) (w 0x28ac420816911ba 0x85410983271286 0x8640598851042e 0x2642059c211108a)) (q (w 0x2cc3fc83b303b6 0x9ec108884501b2 0x20e42e08cc710d2 0x29e05388048167) (w 0x314a108c4010b41 0x12e468c42138ca6 0x85e32d838a842b 0x302210cc6b11659)))))) (q (q (q (q (q (w 0x196c5e0427b8cb6 0xe2e2ed8b10864f 0x31e22d0c65b1879 0x77c60745c183b6) (w 0x1f762268a508eb7 0x2a023fcc1031729 0x196c637480583de 0x20e63598b349033)) (q (w 0x27fa41ec1db1aed 0x12f42d048418626 0x2cc0708bc28b43 0x211600e8c4681c3) (w 0x34ea428c2270641 0x250452d48558d62 0x45426e48599286 0x1cc242ec41b096a))) (q (q (w 0x1e05982e3000e 0xc43df8073080d 0x54a398c21b0c9a 0x45426d47bf8242) (w 0x1cc127826c90c7 0x4dc099876e90d3 0x1cc125826e90db 0x8ac3b782911323)) (q (w 0xc4c437891f0462 0x1cc13849ff8622 0x27fc19580ff0ede 0x106c26e49ff8626) (w 0x286e0858c6889bb 0x294609980ef02cd 0x2a06282820902d9 0x99c563824d06ad)))) (q (q (q (w 0x304c1f5845116e2 0x196c0b68d1d02d2 0xc3c03c800d0022 0x40c118832b072a) (w 0x9c21abc8e30c9a 0xcac03c8ae187d6 0x99a588c1030462 0x179456389bd05a2)) (q (w 0x238c1878b7085a3 0xd5c27d8b1102c6 0x134a1abc10300f2 0x113c2018b118a8e) (w 0x16c1364b2d888a 0x19341898b2d166b 0xe5432d8331043e 0x2e5620a84d296e7))) (q (q (w 0x29d257ec55b15f9 0x9344834bc18a66 0x9bc2eb85d51346 0x31144904bc3871a) (w 0x20d441c81d70a66 0xdbc17d8bc31236 0x2dcc10d815b072a 0x40c1ab850702ba)) (q (w 0x2f0e2ea891296e7 0x99c2e789bd1236 0xb44596805b00ba 0xcc45ad821f0c9a) (w 0x5745b988410466 0x141c1ab81030cb6 0x58a168c395071a 0x2b86596807315c2))))) (q (q (q (q (w 0x8cc198821f0c9a 0xd5c081865b1082 0x2b825b9c2d1072a 0xcc410f864d0626) (w 0xe541ab81030cb6 0x242c2eb891a95c3 0x2982604c50717ab 0x26442034a618946)) (q (w 0x26464c88b2c981f 0x2b1c1ca865b181e 0xe341ab8c09137a 0xb445b98ae10436) (w 0x14645ca4ae18206 0x12f43688183088e 0x40c32d8ae1172b 0xb441ca838d06ae))) (q (q (w 0x196c5ca42d196e6 0x196c3988b2c95c3 0x2c42398c21b0206 0x14cc3ed4b11882a) (w 0x2e56299883496e7 0x40c1688d5717a9 0x1ec1374bd58a0e 0x1fcc53089209813)) (q (w 0x2a8c3134a61916a 0x149c53089ff13f2 0x355c20a85fd09a6 0xcac115832f0c9a) (w 0x141c32d810313ce 0x11124ffc2fb0d66 0xb5460489ff1b0e 0xc4c62e83ed145e)))) (q (q (q (w 0xbec32d8103065e 0x27fc0fd899093ff 0xa44189864d06ae 0xbec5ea832f0622) (w 0x3174081832b0456 0x2c424c8c2d10cb6 0x18421484430896 0x25ec26f4061965a)) (q (w 0xb4c55780608853 0x2a840fd815b02c2 0xa444c889c307de 0xc4411582fb17aa) (w 0x3174195864d0626 0x196c1688d57065e 0x18627d83570206 0x4b42b383bf1419))) (q (w 0xb462eb88fa82b7 0x18448181031aae 0xb44481497b8a0e 0x27fe12582669323) (w 0x1cc3c8884115c1 0x517c10302ba 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(3,143615855595693014157250052100),(4,11806353092076257116189),(5,163423802475829895813851561988),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(22,128450877253388956818538501),(29,972885831676248197),(43,122607224676495),(48,67707852654641468956418145),(65,9887945740058838016004),(75,9003042551046278946949),(76,28412044404934395033763862),(80,11437553318590417379350),(82,1040457422433755271),(83,548888),(89,35),(99,1441187619047702553),(105,999917878962176135),(106,1585320401323089945),(112,14942159953224739758086),(117,69521425955105635693084806),(124,7969714102104837128325),(137,1396149973036507155),(161,117659959230615),(162,104465887043719),(173,1720563082667417655),(185,2150128559605231334346751276720155),(192,1441187618913443865),(194,1396220891536703513),(208,19647332235249081641074710),(209,968373436022988947),(210,1387144422915194916),(225,991299),(264,218259904036963),(265,136903963369620),(266,136904097587350),(267,120960708944025),(268,1148541614803321039),(276,1315106069726666756),(286,73752887527039391577047172),(287,1026919682631049348),(291,1324114368627269638),(301,819750800968704134),(302,1035923583082487959),(303,1035927981531652230),(309,19647332212729983992594454),(314,104466155495590),(317,990910128676315293),(319,14794766160564486242338),(322,9445804942310728138925),(338,1053947328648847525),(349,3539065),(357,1040429932092973222),(359,53199193175658590463164552),(360,125359358943328),(373,8633945523490613641361),(403,990910679371653253),(404,544953148775776276),(405,103366241058964),(410,1121523314164293729),(417,1031424932129833108),(427,8265010639267106594949),(429,126035017979635242799349786),(434,1387138925356883988),(436,1099002567986733211),(437,71939609680746072730042502),(441,999919528296767623),(444,208913383776285),(453,15053034108739421585474),(455,8633945525139679756445),(461,864795044384964763),(482,9408893426020367302818),(489,139650863194294),(491,1148554810553540824),(496,14130498728526183006240),(508,80273342496835),(509,77380661308244735987212496),(513,887298196832829572),(514,896305396087570564),(515,950348591616016516),(516,124804368744580),(518,1459221259950268420),(522,125358017388676),(532,1589822351347335190),(533,1927591222076416020),(534,126457663250566),(535,16711688345),(542,999919528296767638),(544,15053020595190753755202),(546,923326993851793540),(548,932334193106534532),(551,986377388634980484),(553,119860593524899),(559,572023678968537113),(565,125357547167876),(566,1441187619047702557),(567,8191327264456805114006),(585,1121515068565520532),(592,12986944727638081798161),(595,544983388030165042),(603,1801489334743490578),(614,120960776175764),(618,1396149973036736534),(622,1540287703248683030),(624,1585320401457348633),(644,17114800359),(648,129661795582611912733114394),(653,38387453493361538668937248),(655,2302073),(656,544953148775776264),(669,77379554476576516559077533),(690,14942340133497879494722),(703,38386973733881740769247270),(710,8191327264457945718919),(711,227057674674241),(720,125358822563987),(722,15436906723),(730,129757741613220),(732,30225580658762184805892100),(736,10551960984264655446030),(737,103374594950228148538884118),(761,1639370194458083372),(766,130307430383788),(770,1648378493358686254),(778,1144045712428351662),(783,1121517267924000921),(796,1878068121400131634),(816,136905574064343),(818,544953148775776273),(830,139654822838458),(831,572023679438299191),(841,15237582629114357727294),(855,17114800321),(864,14351864145614343290884),(865,1396185707164516377),(866,14499438098204019703812),(867,14647012050793696116740),(868,1040437078246555702),(869,14352044302795457003554),(870,14942159955973048942596),(871,15089733908562725355524),(872,99516138307731),(873,1878051626175340564),(874,125909249327237),(875,14499618255385133416482),(876,1855536379099578400),(877,3547445),(878,29319919505397767626555414),(880,1099005318040944804),(881,3350799),(882,3481873),(883,3547409),(885,1040432130579267720),(886,12987079838376621506589),(887,3350805),(890,3449113),(892,3514649),(893,3547417),(896,3416349),(897,17114800357),(898,3514653),(899,3547421),(900,3383583),(901,16711950489),(902,3514655),(903,3547423),(904,130857387319462),(905,3219749),(906,3252517),(908,3350821),(910,3252519),(912,14352044320389790793794),(913,14499618272979467206722),(914,14610298719827390726178),(915,14942340130748496445506),(916,14905446625006743552034),(917,15089914065743839068194),(920,37887541587805488519373510383129116804),(921,3350833),(923,1589821250023628820),(924,3121461),(926,419245489656327939787882393938688118669316),(927,18135842874288826065534996),(929,3137847),(931,3547447),(932,1787978535861379090),(933,7969817696441138839687),(934,129202415255684),(940,3547457),(941,175926222905361),(943,3449161),(944,3481929),(945,3514697),(946,80273342496875),(947,92368775725188),(948,14610298737421724516418),(949,1026900988382969956),(950,864771401797632064),(951,1143994578694602878),(952,963850593599782998),(953,19647258394216945212899336),(955,1540278906014556182),(957,4685887361626099081248),(959,819735405523927094),(961,1035908187637710950),(965,29319845686888028388589600),(966,684627416702812184),(968,1008886589873487968),(969,3416421),(970,3383655),(971,544968543817842724),(974,269902968788186869195566759980),(977,810728206269186100),(980,657604719426961424),(981,1860053722890649650),(982,1121499673590669445),(983,8634116662475879710870),(986,3121529),(987,2629913),(990,7084373967159050666048),(991,10330568524683177787400),(993,2039961),(994,1117012568181407864),(998,1040432131183288470),(999,7268841412844082880644),(1006,140203035205839),(1007,9150409303414520447096),(1011,1153061706366836926),(1012,1396163717603188786),(1020,66498889887485050399801476),(1026,549492485215731741),(1027,1040455772025577641),(1036,8633891475896837357725),(1037,1724912745834758166),(1043,69824827285557),(1052,9408893426019696132256),(1054,3468280650073100206105),(1056,1031423831812808851),(1058,8634058124478226407589),(1060,77379554494593114159308960),(1061,9002988497403444084900),(1062,9003042556544306938005),(1063,1153052361860325581),(1064,11363649242107861958661),(1066,9408852909568585629841),(1068,15237433991081509568534),(1070,1540287703248216083),(1072,1441221704109490208),(1073,12617996332616565071891),(1074,9408969986663605567636),(1075,1148524020133838998),(1076,824251651548455047),(1078,9371914347487110922366),(1084,77077654900915705845399702),(1096,100616455241875),(1106,99517749035161),(1107,544971293200973856),(1117,92369245610118),(1127,1035926876180766772),(1129,1153061708178972848),(1130,9187451444437120901273),(1131,983027757818548724375484547076),(1133,139650191073343),(1134,7969961814377993674887),(1136,1396163717603188789),(1137,99517749076101),(1139,1116972980930379896),(1141,139653278580857),(1169,1441187618913443872),(1170,1441187618913443869),(1171,1540287703718486098),(1172,12618036870511105556559),(1173,2892057),(1174,104465887043734),(1175,136904298922177),(1176,210015244501054),(1177,210015244501047),(1178,1720444882952806462),(1179,9445602256685983105184),(1180,28412966809682178847457288),(1181,436896997308571656),(1182,1540284404713701401),(1183,9408812373322977894598),(1184,3383639),(1185,3383607),(1186,1265545583842869270),(1187,18740379584583234373206036),(1188,210015244525623),(1189,3416445),(1190,14056855885013754445856),(1191,4501491996077509541968),(1192,4501491996077509541920),(1193,4501460470880117825568),(1194,1144037465621381325),(1195,10330568524683647590420),(1196,1153061708313116883),(1197,11806488200064943972400),(1198,1265563178176757782),(1199,13023973324872827199510),(1200,12655038443398636167190),(1201,1540282755446104086),(1202,1396163717401862197),(1203,3383679),(1204,3137917),(1205,572007736049909820),(1206,62871706577752443885592712),(1207,11363464594523139842073),(1208,3137657),(1209,544971293066657824),(1210,4501491978483175751712),(1211,274854729019115366590001463342),(1212,119308287156320),(1213,67707852654645318052552857),(1214,38387896273767753061204000),(1215,1724931989905735712),(1216,17181909208),(1217,77077323035185857238147232),(1218,3210026235790281318420),(1219,3448953),(1220,544988887400448032),(1221,29319919527919614859722784),(1222,3514721),(1223,1589806406750928928),(1224,136354744500320),(1225,15827743316089871400992),(1226,210015244632158),(1227,115465033918161135642271766),(1228,572024229395562561),(1229,2892085),(1230,3407993),(1231,2531449),(1232,210015244632126),(1233,6863004042621361627236),(1234,7563957791726800871560),(1235,1720444882952658999),(1236,1441187619047645216),(1237,2810177),(1238,2629753),(1239,544971293200875552),(1240,1026943868463800416),(1241,38386863053414549262958614),(1242,572004985794330656),(1243,2629943),(1244,65289927183388373549236359),(1245,84122639171612),(1246,8633945523490613698722),(1247,7748752081750438496603893685411872),(1248,544965795038658580),(1249,1153027620096778400),(1250,1387138925356941332),(1251,92369245610036),(1252,544988887534665760),(1253,2150158270771006118241827568320546),(1254,1148549309102653602),(1255,968374537145360519),(1256,1098981675319402643),(1257,134153036538003),(1258,1855536379099062297),(1259,1153027620231151785),(1260,1697926886695034945),(1261,3088693),(1262,124806852034710),(1263,1148524020133937302),(1264,1396151622304178214),(1265,855784545856962695),(1266,38386973864503723826798624),(1267,1098981675453816980),(1268,3416373),(1269,3579060207452397240342),(1270,1071983718196240553),(1271,855784546259771542),(1272,9408893424920318804130),(1273,3137857),(1274,7895931627206777421888),(1275,11363464595622852796441),(1276,125356540370998),(1277,68010047053911997807755400),(1278,1720444883154198590),(1279,6494042136800291520647),(1280,1144019321397624999),(1281,1040428282288341127),(1282,1144045712428294318),(1283,9224371956933029240979),(1284,869294245496037512),(1285,1153027620230996128),(1286,115465033918152339079282710),(1287,7969862734086948462728),(1288,85837312131222542831747084),(1289,1153052358303129765),(1290,9371635123209427206198),(1291,38385793119740276106379296),(1292,1860016886029533206),(1293,896315842521899142),(1294,207266129870908),(1295,169882734526524),(1296,1711434935120134173),(1297,8080475631340185878675),(1298,4686022493256701952060),(1299,1031430430090764457),(1300,972861642084778017),(1301,11437553318590417354790),(1302,1855518784765788192),(1303,37222785625430041596989761051541143648),(1304,4685887361626233339936),(1305,9003029041896664555698),(1306,13208620918393862373446),(1307,3449175),(1308,3137879),(1309,2040024),(1310,38387896201690914952200230),(1311,208923115077724),(1312,227057674756151),(1313,12618144956902162448454),(1314,1157564758922084416),(1315,229256362426428),(1316,194071990337596),(1317,4501442453731889610784),(1318,1387141674270367780),(1319,1121496924677243028),(1320,7969961813278951940243),(1321,1121526064957112484),(1322,11806488200064608370720),(1323,1396149973036736550),(1324,38387896215219308503482400),(1325,103374594981762691779313686),(1326,9003029041896664555703),(1327,9003029041897000100023),(1329,3514711),(1330,1098994319703179412),(1331,8633900483645847994530),(1332,208915732987996),(1333,11437553318590417379366),(1334,1396185707164639270),(1335,17181909173),(1336,208915732856892),(1337,752170963269247026),(1338,3984933619668022165536),(1339,77379886400858107520745629),(1340,1121523314164293758),(1341,117661570228358),(1342,122609909424262),(1343,9445602264932790042685),(1344,1013416029299310728),(1345,19647332235247982129446932),(1346,2576140873485644109582156943425570),(1347,4501442454832206544928),(1348,140753461969069),(1349,1544788004811014176),(1350,17114800343),(1351,1400671166997774358),(1352,69823657410009289765077124),(1353,1148555905367113890),(1354,28412966809694825110355993),(1355,62870636653085369849487502),(1356,140753461706861),(1357,1121526064957112516),(1358,2097401),(1359,17181909221),(1360,1153027620096827559),(1362,9445804951108767318188),(1363,9003029041897000100018),(1364,63473212966838806576712375464853078050),(1365,130855843790957),(1366,1143998427723538558),(1367,127005338443912),(1368,1098981675453816996),(1369,1143993478645817425),(1370,10330415389651463372805),(1371,70730683680981960566825122),(1372,1396146124410372121),(1373,19647332235247982129479712),(1374,1098999269451923477),(1375,1126034062429315219),(1376,9408938480159858057363),(1377,1144031964371361887),(1378,69825498357789),(1379,8633945525140149616802),(1380,8633927506343123763357),(1381,1261038134381191188),(1382,2531609),(1383,9445746397716005191887),(1384,1098977826827509908),(1385,71333560125763489279221905),(1386,15237582613718174720022),(1387,92368640614409),(1388,2398324448454615703560),(1389,864776896871931929),(1390,1720444882952634419),(1391,1540300898461999129),(1393,12986944728738600034329),(1394,1153027619291398207),(1395,1540314091997552710),(1396,1396151622304055321),(1397,2040023),(1398,1261025489527668741),(1399,1544770410342907936),(1400,1585320400987488288),(1401,136903761657942),(1402,1396146124611698710),(1403,1098997070427824149),(1404,1477288985042141192),(1405,812162418363719182436662820872),(1406,139652338819167),(1407,1396185707164639257),(1408,122060287959190),(1409,1585320401457348685),(1410,1540298698834763846),(1411,1585320401457348673),(1412,16711983320),(1413,16711876789),(1414,73751559406503730701631636),(1415,17181909217),(1417,1099004218328064164),(1418,1098997070764212372),(1419,1441187618107924505),(1420,140753461944496),(1421,633902377769060657947357741201),(1422,139650863194285),(1423,127008962560166),(1424,117657945956485),(1425,8302007728900404797638),(1426,972895730301067411),(1427,9150553435095270719608),(1428,9445746381770938777757),(1429,109413689344135),(1430,4949462603903190411297113217482884),(1431,7969745628951496278151),(1432,73752444805181622010978437),(1433,210015244443703),(1434,761198507113644167),(1435,9445746397715736682656),(1436,9445746394417134690464),(1437,3189150858733424164177580376735061221264506897),(1438,7748727289404285971798725258649687),(1439,972865490711134341),(1440,118760410349661),(1441,16711950552),(1442,77379886400860857709117600),(1443,1040435979809603759),(1444,1040457421293019305),(1445,633896029395852146353091379345),(1446,1148524020133937318),(1447,123709958054038),(1448,127008760733831),(1449,972892981387763865),(1450,628931877564583126819287711904),(1451,1153061708313157822),(1452,124807187701924),(1453,124806717800596),(1454,118210654806169),(1455,77379886400858108795830432),(1456,1040432131183132807),(1457,1153027619627049120),(1458,76775792421428668772040852),(1459,572007736049934396),(1460,864795044049420444),(1461,1031423832416747653),(1462,131403921899695),(1463,1585381974309847072),(1464,117659959222405),(1465,702640713217318928),(1466,8301827554674377588872),(1467,9408911462958999412898),(1468,2040001),(1469,74962182484208473156288614),(1470,103915929854108),(1471,1153061708312854707),(1472,130857387729094),(1473,9002984000948427366533),(1474,4685864843627962171424),(1475,210015244443713),(1476,819740898450972726),(1477,9445881505702812680354),(1478,1121496924677243037),(1479,210015244443710),(1480,1396163717603188774),(1481,950367834143244420),(1482,1116978477548707933),(1483,125356406153268),(1484,140203236155558),(1485,824251101054427268),(1486,66524816007197),(1487,6752319063033396625460),(1488,981897982155882520),(1489,633902377658542324192136994978),(1490,1071983720075288745),(1491,1148544913941913769),(1492,9445881489758954578080),(1493,1720506457818873918),(1494,6493974569610130817105),(1495,1098981675319574661),(1496,119988322814686348131360772),(1497,1585320401323122720),(1498,14094708658023879335961),(1499,4685909895569302077472),(1500,1396149973036482579),(1501,92919739514929),(1502,77078171589914098054824056),(1503,1396161518378606614),(1504,3984933613069609992221),(1505,15772467321),(1506,981897982156210240),(1507,1144034165945630846),(1508,1720444884831944763),(1509,1261025489527570439),(1510,1396149973036711961),(1511,1265581322467524670),(1512,15237433991081979469849),(1513,25502244924),(1515,25502244956),(1516,1261037034668236822),(1517,208913383825467),(1518,1720444884831576111),(1519,1720444882952527919),(1520,1148538315999994054),(1521,9408839382824302059682),(1522,11252991316006586122306),(1523,1396146124343336982),(1524,114859759193963849583009824),(1525,1711437683899146269),(1526,1153061707843240112),(1527,210015244607582),(1528,10551960975468025610262),(1529,1153061707843354814),(1530,1098999269787467924),(1531,115465402853049207104331808),(1532,1441221704109482016),(1533,108312969494662),(1534,175926223003680),(1535,10551758312384275628054),(1536,1148555359436914878),(1537,1391629878721429524),(1538,193520556818449),(1539,140203236311206),(1541,1720480069539807326),(1542,1783486482179801134),(1544,1720444884026376251),(1545,73752740119740881652908180),(1546,1837529677708247086),(1547,1878051625705553965),(1549,127008761110703),(1550,981902380337037398),(1551,1148548762098712766),(1552,1116978477548445757),(1553,614085362838499057492575682680),(1554,122060220711062),(1555,19647332235236435579551764),(1556,1445673074249859080),(1557,13909236889828251287559),(1558,9408893441963420123298),(1559,1098981675453816989),(1560,106115154485405),(1561,1860056473280430142),(1562,4685720713594600103944),(1563,604182447060917302500623851653),(1564,170982581739575),(1565,9003038047446651535492),(1567,127006881996969),(1568,67103352950441142543122578),(1569,4685909895569302061088),(1570,572010485164507168),(1572,119859586490514),(1573,604185469744410231049165586580),(1574,138004683088038),(1575,1148554809681100897),(1576,119688342092277903713206338),(1578,9408965499558397796542),(1579,15532302638996890222600),(1580,1585320401456857117),(1581,1053948428160475298),(1582,134153036538019),(1583,29319919473846178935898120),(1584,99515802632220),(1585,869294244891959444),(1586,29318849472630556088049689),(1587,1445689568937787414),(1589,140754200305879),(1590,66498484090639526938181777),(1593,544988887534764064),(1595,130307430326404),(1597,11437445232199360462895),(1598,28317776302989068642130713059196548773031746617348),(1600,11806208974138261110801),(1601,1585320400517718048),(1602,869295345343258793),(1603,1585320400517333021),(1604,12986944727637142274071),(1605,140204444541154),(1606,1711434935858372661),(1607,40546200512425496035685994571203100823),(1608,1950128461331210265),(1609,1153058408234393753),(1610,16711876801),(1611,1585320401456799761),(1612,9002857884217955819673),(1613,7969961814378463568020),(1615,9408893446911222489250),(1616,1153047412648550576),(1617,29319919527919614859411478),(1618,1153061708312854623),(1619,31133418946815949248544800),(1620,134706148204710),(1621,8191327264458147291289),(1622,4685909895567288737821),(1623,3579091739247731245088),(1624,1860043277261791314),(1625,9002898420463094104198),(1626,2040033),(1627,126458804101254),(1628,69521204589670402033369222),(1629,6198795139783477764230),(1630,8523413693230698774662),(1631,15436415097),(1632,972865490711117959),(1633,29319919527919613383016470),(1634,103366241173652),(1636,1099004218327867565),(1637,1121527164602957921),(1638,1585320400987488321),(1639,1099008066954502308),(1640,17114800372),(1641,8781713153955353460868),(1642,118761685827734),(1643,99517077823622),(1644,4501442454830394376221),(1645,1540287703718486038),(1646,1121527164602982497),(1647,465523892125557326400555437714272176775172),(1648,9408879927867479834831),(1649,139649251811423),(1650,1099002018902237332),(1651,1400689311288770622),(1652,235304011939902),(1653,972895730301067399),(1654,29319919527921814218211350),(1655,436899197472735254),(1656,14020966698481915109408),(1657,572024231006421054),(1658,69827109437502),(1659,1585320401457250329),(1660,12617964804669589348377),(1661,1040435979809603753),(1662,1031423832416788613),(1663,16712106177),(1664,7969754636150751002757),(1665,972895731106570390),(1666,16711950517),(1667,16711688373),(1669,3088695),(1671,554009278781251606),(1672,544969643463712790),(1673,9224471042172816867506),(1674,1441187618577842208),(1675,1387141674270367764),(1677,103670074941846170930438166),(1678,1098999269854691461),(1679,1121517267991543941),(1680,38386789266441003673559065),(1681,9445746381771072995481),(1682,815244452427899013),(1683,10330613566177009647636),(1684,4685909874124798509078),(1685,3579082729299630071830),(1686,1720444884026662999),(1687,12986944727638283100185),(1689,7527158890717234110596),(1690,77077655117115977159278764),(1691,3375225),(1692,10330307299411780313096),(1694,1013430876531761305),(1695,13134969048988199436324),(1699,544971292731154454),(1703,1396149973036736537),(1705,29319919505392267518222358),(1706,1013428677173084308),(1707,1031427680908943508),(1708,1153061709118496990),(1709,8781690634856362746021),(1710,1153061707440578750),(1711,1031423831812767891),(1713,1098997070428741780),(1715,122608030015634),(1718,1441205211435089968),(1719,1441205211435032624),(1720,136904097587335),(1721,16711876819),(1722,2547999),(1724,7969961829224420794503),(1726,9445746396616225063007),(1728,8302007697010741903496),(1729,1261025489527685137),(1730,14093884482798926438455),(1731,792726454291079303),(1732,869287647956377735),(1733,69827109330999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722622,get4 s2722622 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722622 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x934530c5d511f9 0xe541ab8a2f04de 0x24041c689bd158e 0x184481897b10ae) (w 0x193461d40618a0e 0x9bc6c3873092f7 0x1cc6119839506ae 0xfae1f5826502d9)) (q (w 0xfac11985a10e61 0xa421f5c10300c2 0x114403989bd13fe 0x19341898c13165a) (w 0xe4c1c68395043e 0x40c32d832b0662 0x2cb2398c06106ae 0xd5c32d85a1080e))) (q (q (w 0x16c50782330436 0x40c398826302d2 0x358c69949ff80c2 0xcbc030864d09a2) (w 0x196c081873106ae 0x18639889ff07d6 0xd5e0eb81e10fb5 0x15fa1f5c6410f99)) (q (w 0x16522bfc30506fe 0x150c2cb47319092 0x143c25b48498952 0x143e50e865e896f) (w 0x32024ffc3810d09 0x319c1ee4a0f83e2 0x168250ec3ad060a 0x1a32517c0f71abe)))) (q (q (q (w 0x265a339c6730aba 0x136a551c11b0ace 0x1a3a2afc11b0abe 0x19242694ae19a1e) (w 0x76c0aa4b118c7a 0x16125eac11b165b 0x2aa222bc58908ae 0x2cc0b94aa98166)) (q (w 0x2a160598a8482e7 0x1b12360c0b30d81 0x2cc36746c58166 0x1b1e05986c68d9f) (w 0x1ca2366c0b30d99 0x2cc59d47298166 0x1cae059872a9677 0x1b2a392c0b30e49))) (q (q (w 0x2cc36b46cb8166 0x9fe059827e8daf 0x272a46bc0b311ad 0x2cc00549cb8166) (w 0x2ec60598bb08017 0x337a604c0b318f9 0x2cc39e4c0f8166 0x1cf624c89ca8167)) (q (w 0x23da063c3b3018d 0x202260cc81509f6 0x306660c84f90a0e 0x91a61ecb1d047d) (w 0x72238fc6cd0e3e 0x24c2024c1c70092 0x311e1d981c78ab6 0xd32629c6cd0e51))))) (q (q (q (q (w 0x168c5d24c678e22 0x31be03d826698d3 0xf7a638c24104cd 0x311c63ac7d70eb2) (w 0x1e42623c1e30766 0x240400e80130032 0x31f6367844098f3 0x2ca262cc1ef18b1)) (q (w 0x7fc1f94b29871e 0xf244b2880098ff 0x339c52b4c818742 0x32761218603077a) (w 0x331e260813b09dd 0x337e137803104d1 0x339e10484ff0b35 0x173455bc21d156d))) (q (q (w 0x343609c8b009a13 0x14de39087810a6d 0x13ce548842d09e5 0xc7418f802b0b71) (w 0xbac04380b08b73 0xaa41f942eb80ea 0x8e42da47218562 0x94c21385ca8473)) (q (w 0x15442a587688f03 0xd2c1248a669a33 0x27c43544a67869e 0x26de4db89249a63) (w 0xcea699c3ab0676 0x136a69dc3050242 0x350e2b38d418236 0x24c26a2c2fb1109)))) (q (q (q (w 0x15453d4d4995fa 0x353620b85cc9a97 0x35462f385e51ab5 0x356e2e4805f0b8d) (w 0x204a6b0c5e70bca 0x9444424d6581f6 0x35ae09c834c9ad3 0x35de0b580c502d9)) (q (w 0x1a3c49885611509 0x35fe0ec81549af7 0x361e6b884b901d5 0x9761a4825d0695) (w 0x1aa26c6c1011501 0x4040b645798af2 0x3646105859a9b1f 0x56a635c6bb18d5))) (q (q (w 0x197c3d8894112ce 0x179c6b485c882b7 0x17942e34d698bca 0x48426f4d938bce) (w 0x365e12086c29b2b 0x2b9e1a8841715cd 0x366619e863719f1 0x136a6cdc4b50c71)) (q (w 0x4d453d4d9d824e 0x368602d825a9b3f 0x5a2597c05b165d 0x5aa6d1c13301e2) (w 0x4844d94da58272 0x137a4d9c55303ea 0xdaa6d3c5531a36 0x15042cb436b884e)))))) (q (q (q (q (q (w 0x242c4d185b29b53 0x179c2f1828f0516 0x179c2f28ba49347 0x36ae0f189ae974b) (w 0x247c5d288b3075a 0x179c2f28ccb1236 0x3514463890105b6 0x2b7419c4dad910a)) (q (w 0x1eec3d8874712ce 0x20ca6d8c65f1b5f 0x7d444e832b1aca 0xf8c52b836f03de) (w 0x1eec3ac874707ba 0x17241d082410cbe 0x22cc6d686a91aa2 0x2404665891b174a))) (q (q (w 0xb6c2f385e50bd2 0x35464428d45118e 0x20cc08280f30e99 0xf741b783830656) (w 0x17942f486a90742 0x94c6a288c705b6 0xcfa079c88504c2 0xeb46d783e3036e)) (q (w 0xb6c12080f3123e 0x1d1c3ac8d45118e 0x2efc67c40f38f76 0x25043dd87470242) (w 0x3cc2e441058f62 0xf72079c5e70bca 0x231c16d81b786fe 0x247a3a6c7591a8a)))) (q (q (q (w 0x17a41d083ad0d52 0x1d3444e48338bca 0x20cc32f80f30f76 0x29ea079cd45118e) (w 0x35842e38b4309fa 0x11342f280f31236 0x22ca079cd510bce 0x2214079874d974a)) (q (w 0x179402f85c881e7 0xeac6d548338bce 0x3cc16d85711202 0x36c25dfcd45118e) (w 0x231c5df891f075a 0x90407985491a8a 0x2efe2f285e70b92 0x227433683051479))) (q (q (w 0x29e433383ad0caa 0x17241208bbf1236 0x351446385e70bca 0x1d3407984e30a92) (w 0x2214226883314f6 0xdfc46340f39b26 0x15c4354474d9a8a 0x247a419c5e50bd2)) (q (w 0x78c48088330766 0x1d341ee83e50742 0x197c3dd875905b6 0x231a3a6cd45118e) (w 0x1a8a419cd450766 0xe84419891f0d62 0xb6c0db85e50bd2 0x231c32f87bb0eb2))))) (q (q (q (q (w 0xb6c6b641b79a8a 0x231c32f87bb0eb2 0x28f60db89011a8a 0xe844198579123d) (w 0x17a43a681b7147a 0x6de228844d0bca 0x268a228c30f0691 0x26ba2bcc90b0cb2)) (q (w 0x17442bc474d83b6 0x3cc48981b7113a 0x20ce3558a9c836f 0x246a4d1c2c31395) (w 0x2c3a51ec1b71066 0x140c48d46ad8d5a 0x174c4894a79836e 0x2efe48580f3161f))) (q (q (w 0x227426f837f15dd 0xd241a7830f021e 0x2bbe6a288c705b6 0x25044b38935124d) (w 0xf8c6a8c74f124f 0x26cc4598aef0742 0x204c2a9841b03ea 0x240427c850711ea)) (q (w 0x351446382db14f2 0x6dc48d80f31226 0xd2253cca3d123e 0xa2c333864107aa) (w 0x1adc480428f851e 0x19a457588f51366 0x231c16d828f1166 0x246c51e891f14f2)))) (q (q (q (w 0x9b2147cd45036e 0x204a1eac0790462 0x6dc48d828f0f86 0xa3e3208348836f) (w 0x272a51ec6570b65 0x6dc4424a798702 0x2bbe0fa83e2836f 0x16ca6a2c05f1af1)) (q (w 0x6dc2f385e304c2 0x3ce0798bc2836f 0x10b2130c72b0f4d 0xdfc4b947a780be) (w 0x35b6111831c9acb 0x27826bcc5791109 0x2efa6d5c74f1286 0x3cc48d8653036e))) (q (q (w 0x178c52940f3910a 0x19b434141b78bce 0x1794079862494a7 0x36b635c8bbf8bc6) (w 0x346c4b1881b0d29 0x36be2a98121075a 0x311a6d8c6ab177d 0x250426e4db386fe)) (q (w 0x24046658b0e9b6b 0x2c3e2f385e50a06 0xc726bccd790cce 0xc0c24b85891336) (w 0x193c0fa86270aa6 0x2bac262890111ea 0x3cc2f285e90a06 0xdfc48f87c31026))))))) (q (q (q (q (q (q (w 0x179c54d8dad118e 0x242c0db82230bc6 0x199c6bc889d161e 0x2a120dbc6531b62) (w 0x154c2c045e98a52 0x124c07e8546961f 0xecc34a44938996 0x36b607e81669af3)) (q (w 0x1ede1f187b717a9 0x258440dc9631035 0x36c61d68121134e 0x2d02037c06f02d5) (w 0x10b25a0c0d90816 0x32942c44db780b2 0x36e63598bbe994b 0x6dc48d85d70af1))) (q (q (w 0x36562a98d948af3 0x179c2f186570b61 0xc7c14e87249b77 0x1ac0a58bb11382) (w 0x6dc48d88df0bb2 0x36ec48545d9860a 0x176421d85d70816 0x295c19e83bd076e)) (q (w 0x227418285c90482 0x125c2f385e50af2 0x1d8c3dd86db0e8e 0x6dc48d865f0f72) (w 0x365447a836b082e 0x179c1458d93082e 0x178c2f280f30c4e 0x197c3d88941066e)))) (q (q (q (w 0x6dc48d8db9123e 0x3ce0db891b1786 0x6dc48d8d691785 0x1af448080f31166) (w 0x37463e40f3918e 0xdae183831c8517 0x15e62ab86010d19 0x3ce40980f3177d)) (q (w 0x17660db85d51235 0x197c3dd874715d1 0x2e942e488b30482 0x6dc48d85e70bca) (w 0x3cc2ec8913110a 0xdfc06340f39026 0x1d8e36587988bb3 0x1ac03386c50e5d))) (q (q (w 0xe9c608481385c6 0x45408f86ce913b 0x19c41bb86829167 0x237e02e8a7a918f) (w 0x2b8a47ac1f51351 0xc1c1ad49018a66 0x11c0228d9886b7 0x46c0a8491f8242)) (q (w 0x91c36b871a9353 0xec41d3872895c7 0x2ec61d08b8e974b 0x1ec25dfc5ef1395) (w 0x90419f458f8b1e 0x3046687850e9787 0x18a201bc0370369 0x11e44e54d69895a))))) (q (q (q (q (w 0x171c6b08a7a9b27 0x36e64b187e89ac3 0x12826ddc555025a 0x25046dd44a18a5e) (w 0x1eec3d887471b77 0x11342f28d609b7b 0x4b442c444d8bce 0x36b60fd8dac9ac3)) (q (w 0x246c2ea844d1225 0x98c6d1444d836e 0x195c2d885b317f6 0x13ec2e485d71216) (w 0x244c442844d0f02 0x6dc48d80f30baa 0x3ce2f285e30bce 0x1a0a0dbc47d1329))) (q (q (w 0xeb4347444d8bde 0x179611d87668bc7 0x179e1bd82250649 0x172a226c3810899) (w 0x302c1a5488584b2 0x874148490b8cd6 0xd2c1a683c3078e 0x177c3d5491381e6)) (q (w 0x176c53445df8bc2 0x2f2633a8bc89237 0x302e33a83550d21 0xdaa6dfc6071701) (w 0xebc392436b86ee 0xc1c3d54dc1874a 0x370e18486ce8f57 0x168c6e2c6070b91)))) (q (q (q (w 0x37261e486a49b8f 0xf7a5dcc1271771 0x16c20c7c195031e 0x3cc1e241958b46) (w 0xa460798290878b 0x2a923d7c0f30f5d 0x3cc5644aa581e6 0x2b1e0798ac69593)) (q (w 0x2d7a1c7c0f3071d 0x3cc1524b5f81e6 0x27c607989f0854b 0x21e25a2c0f31689) (w 0x3cc009487981e6 0x2d2e0798b4a8027 0x6258dc0f31635 0x3cc00e401981e6))) (q (q (w 0x2dde0798b76803b 0x30b2625c0f31895 0x3cc40c4c2d81e6 0x316e0798c5a9033) (w 0x20e2647c0f3191d 0x3cc64f483981e6 0x29de0798a76993f 0x21124dec0f31379)) (q (w 0x3cc69a484581e6 0x299e0798a669a6b 0x34c2594c0f31651 0x3cc6844d3181e6) (w 0xbae07982ea9a13 0x217a079c0f3156d 0x87442d886f1b8e 0x2d7e35e8b5e956f)))))) (q (q (q (q (q (w 0x1fd26e5c0130f45 0xe4c1e24dcd80da 0xfc26e7c3f507ee 0xb941778ac7078a) (w 0x17ac4694dcf9b9e 0x7400c8dca9ba3 0xfdc17783c49b97 0x17dc2d94dd387e2)) (q (w 0x1cc12f4dd5845e 0x8cc49b8ac69baf 0x4c00e87669bb3 0xfe042803e9bb7) (w 0xc726eec37f0d11 0xa541ee4ddf8c62 0x20726f0c31d0b72 0x377c3424de38706))) (q (q (w 0x87c10d83309bcb 0xd2432585ca9bcf 0x196411986e09bd3 0x37ae06681ae8dc3) (w 0x278a032c06502a9 0xbcc14849e3826a 0x46c5ec4ded85d2 0x19641198ab09bdf)) (q (w 0x37ce5a489169be3 0x7a6fac48d0d41 0x37de009801d0032 0xc726fcc6b11ab1) (w 0x1f32112c37b044a 0x646ed4dfb862e 0x37f61e182909bb7 0x201a6ffc30f0f99)))) (q (q (q (w 0xc7a700c7cd0c96 0x91a701c30506fe 0xf1c6fe4e05857e 0x37f614f831c878f) (w 0x29da2cbc4a50b2d 0x2f741ee4a778d7a 0x87c3e6885e9c0f 0x1c7638e87689c13)) (q (w 0x2d9265eccbd0b95 0x382e1878ad11226 0xd22642cc85158d 0xc3c6424bb19762) (w 0x38361748cde990b 0xa441798d4b04dd 0x1c4440382d5091a 0xd3418a864b069e))) (q (q (w 0x384614989ca9c1f 0x328a709c60b0b91 0x14c4734e1583ba 0x386603687f29c2f) (w 0x1dba70dc1ff07d9 0x2b241954e1d80e6 0x17fc2e44e1f81f6 0xc4411582909c43)) (q (w 0x2b24711c32f0656 0x389e48f81549c4b 0x1a3a70ac5551c29 0x15cc3e24e298582) (w 0x3cc7094e2b8ada 0x9447074e2d8522 0x381e1d88e069c5f 0x1732718c1db02a1))))) (q (q (q (q (w 0x184453d4e338bfe 0x38de4b1831e9c6b 0x38e63ac86db1bc1 0x2c1a71dc2511979) (w 0x2cac2024b078aaa 0x1d8e3b185f29c7b 0x370271fcdb31241 0x12346a54e418d8e)) (q (w 0x29c44b48d849c87 0x3916254859a92d3 0x374a614cc2907bd 0x142445b4e47871e) (w 0xe3c1fb4e49915e 0x7ec7234e4b83f6 0xf2c17283f49c8f 0x8741344e479c8e))) (q (q (w 0x7ec7234e4d8436 0x108420f8c7c9c8f 0x38ce20b8e329c9f 0x394617882e70521) (w 0x73253fc3a114fd 0x1bc40a841cd82ee 0x38c608d8e309ca7 0x97272ac0c50699)) (q (w 0x1722550c3491542 0x16d44864e578c26 0x396e0e783f29cb3 0x220272ec2fb1c99) (w 0x2b341924e5f8ba2 0x398e37d8dee9cc3 0x395e14880f31cad 0x39963038609178d)))) (q (q (q (w 0x18fc31d817d0a49 0x2b764f98adc82fb 0x38ca733c1e71055 0xe9c5424e338482) (w 0x38c2542c6910d1a 0xc1c4e54e698df6 0x39b65e886f09cd7 0x238a56ecadd1505)) (q (w 0x13ec6864e6f861e 0x33f61878cfc9a1b 0x157a6d1c4fb1b45 0x13e46c3455f8966) (w 0x29de1018a769b0f 0x388a712cde71c49 0x441754c5d98ba 0x388e1fe8e4e85d7))) (q (q (w 0x2aa2485c6471215 0x74c59d4aa997de 0xbae10282ea83a7 0x222259dc11b1c29) (w 0x191c1a843d787ae 0x38bc24688de9c2b 0x205246fcc691692 0x174c4864e4f83b6)) (q (w 0x542739c9151ce3 0x28643784e7583ce 0x2b7656e83de9433 0x1fda638c2db18e1) (w 0x1d3a73bc1ef03ea 0x389a73ccaef17a2 0x1d4c4a189410dea 0x174c44b4e278e9e)))))))) (q (q (q (q (q (q (q (w 0x397e72f887e9cf7 0x2e4273ec5d710fd 0x192c1a54e7f8482 0x37b41428e569d03) (w 0x243c2e889169d07 0x26c64d888fc9d0b 0x17fc1a883a10d29 0x43c2e585cd0c96)) (q (w 0x259c52184db082e 0x3892743c5531282 0x17444074e8981f6 0x36f432f4e8b901a) (w 0x216c2e8885e9b7b 0x175c2ea89069d1b 0x8846e2886e9d1f 0x352c6844dc5843a))) (q (q (w 0x3426144860b155e 0xd2432583151cad 0x129a748c25113e2 0xdc42dc44a7860a) (w 0x39a43dd4e9384ee 0x25740a84e698cbe 0x454601832092bb 0x2fdc5544c038612)) (q (w 0x12d408a895c9d2b 0xc9411380b292bb 0xe426640b38bce 0x87c10e834c8bcf) (w 0x26fe4df85889d2f 0x6d24d1c47d1345 0x383a74cc085020e 0x382612885bb1c12)))) (q (q (q (w 0x383e71d805d100d 0x232274dc2c90521 0x17fc4cb4e9d9c62 0x1e142e6894112ce) (w 0x154c36e8589082e 0x3a861d98adc9d3f 0x3a8e2d182350da9 0x17fc2e6871115cd)) (q (w 0x18bc49a868d0742 0x259c4a085531d0e 0x1024202880695cf 0x3a9623084149d0f) (w 0x412753c307063d 0x2b8432f85ff1a9a 0x250c5e1812112ce 0x2f0e69b8ae18242))) (q (q (w 0x1c6c25a85df0dad 0xa741aa82470e3e 0x345c15f8027123e 0x250469d833d0f7e) (w 0x1ec43a386fb0db6 0xc144e0865f0f76 0xa7609083370006 0x365442c8e33132d)) (q (w 0xc9414a83e48bbf 0x259c2ef491f86f6 0x177e2a981211282 0x4bc19e804d09bd) (w 0x6400e84029a9b 0x38ce209840f08a6 0x1362754c25115cd 0x3032755c3fd07fe))))) (q (q (q (q (w 0x137c4cb88d708fa 0x19c20e8938981b 0x24d2757c11f1d5b 0x30344cb84db0586) (w 0x1b662a986d8981b 0xff61fe83ff1485 0x28468d87431419 0x3032758c553075a)) (q (w 0x360a606c94112ce 0x281c00e4eb383e2 0x3ade25984da9d6b 0x1ba40744eb98aba) (w 0x235a360c0a70d82 0x3672095c6c70256 0x4c46fd4d9d896a 0x30563958c149d77))) (q (q (w 0x345a75ec3c70f5d 0x2b8a75fc151159a 0x250471b4ec18776 0x54437986f113d2) (w 0x25040968cda9c6f 0x4b454789649d87 0x250c6dd4a8f877e 0x3b1616683d09b77)) (q (w 0x3b1e140828307b1 0x20f618680c11079 0x55a521c6371485 0x21647294e619cc2) (w 0x3b262b68d589ca7 0x360a765c1211d7d 0x159c5474ecd83ca 0x3b3e0368bd4951f)))) (q (q (q (w 0x23f2768c0c50219 0x114c2034ed38836 0xeac7368e309dab 0x1fa431b84dc9daf) (w 0x9ba76cc12d0fd3 0x14c42c54edb85fa 0x206c5064531893e 0x206e1df812d12c2)) (q (w 0x28366dd8785160d 0x255a76ec1d718e5 0x36743604edf83d2 0x3b8e08184d29dc3) (w 0x49646b81250255 0x4ae4b38941137d 0x18124dfcbef1239 0x24d4346c68d0586))) (q (q (w 0x37cc45b49358c5e 0xea41d18ae29be7 0x37ca772cd11067a 0x1b3a773c4170836) (w 0x137a774c0e501ba 0x2dba775c5890866 0x175c4604eed931a 0x2dbe5b7862a9ddf)) (q (w 0x230a778c5d71059 0x175448b4ef38baa 0x3bde2ea88989deb 0x206a77cc5d5101d) (w 0xdf4236481b8ace 0x3bee085878c88db 0x2cfc0b580f11c39 0x218e25a88629c3b)))))) (q (q (q (q (q (w 0x1fa2749c3071d25 0x5523f4c9410242 0x3bfe08d8efd83a2 0x3860708aed0d99) (w 0x1142576cc330f61 0x384394445184a2 0x216e2eb885a9e03 0x1e42781c0bf0d81)) (q (w 0x1b2c3964f0580e6 0x4846d34f0785c6 0x311e1be8c469e13 0xede33a83b70d21) (w 0x89c36b83710639 0x894123871f0e36 0x295c5dc833b025e 0x89618287470db6))) (q (q (w 0x387c17382cf04cd 0x7e400880850462 0xa1414842cf80f6 0x19dc33c8c1b0b8e) (w 0x181c64f86a30c86 0x220a173c3c90d66 0x252c6464675974e 0x142448e4f0b8f66)) (q (w 0x244433a89089e1b 0x231233ac8b1123a 0x175c48c4f0f991a 0x175433a89111e1a) (w 0x2dae0858b6a8ceb 0x19d4786caeb1231 0x13dc276467591e6 0x261c3e34f118972)))) (q (q (q (w 0x261e787889a8f8f 0x13bc27f855b11fd 0x4e41a5864d0a92 0x3c3c4b889be9e1f) (w 0xe846794f0f8d16 0x22c42ee85e11e1e 0x235628088d499e7 0x226c64686b91189)) (q (w 0x1a543e8894b1616 0x14042ee85e10bb6 0x13ba46ac8d50742 0x4e446a85491ae6) (w 0x19a628086690a02 0x22c43348cf31231 0x23565b686288cd3 0x31a5c0c6091701))) (q (q (w 0xdfc679c7cb0eb2 0x18fc2764d73991a 0x1eb41bf889a9e1f 0x13f45a147ad86de) (w 0x80c01b84cc9e27 0x226c1c38831020e 0xecc462836f064e 0x149c09e84e90eca)) (q (w 0x246c34783a108de 0x1ec44a589670d06 0x17842ed865f0f66 0x331c78989190bba) (w 0x23cc33a84f71e22 0x25c45f740379162 0x27444e7876488df 0x226c418830f0caa))))) (q (q (q (q (w 0x32341b783830f5a 0x220c3ac894b018e 0xecc34a87d70fa2 0x17842ed86bb118a) (w 0x13a640889810bba 0x13a448c89711329 0x11bc48c44e98bba 0xdc2a484e909fa)) (q (w 0x22c447986750cd2 0x1a2c2ad89be806f 0x19d432f87b112ce 0x23cc786803711fe) (w 0x14cc1c38a86806f 0x17ac646446f83d2 0x1da429686c089d3 0xd42334c0a70d8e))) (q (q (w 0x7dc2c446758272 0xeac0ed87b68d77 0x139c5958a7a8f5b 0x17242e5834d0c12) (w 0x171c02f825a8f6f 0x2a64343425b8b92 0xd840cf817e8d0f 0x34c216489b819a)) (q (w 0x87c110864e9237 0x232c49188b692e3 0x260602f83509247 0x26fe24180190859) (w 0x171a54cc9e91a2d 0x27da308c6110846 0x940a849f7870e 0x44c367802582aa)))) (q (q (q (w 0x1d3c3a989430dea 0x17046ba8b9097df 0x2c020c041008a 0x1bc441e802502aa) (w 0x4842aa8dbb1dae 0x35d610580b88b83 0x133426885150a8d 0x17c6e345158cb6)) (q (w 0x14fc2654f0d9b7e 0x19346b14f159c66 0x2d6c36a4f178c82 0xd841ce4f198476) (w 0x3c7629484409e37 0x339632d810919c9 0x130418b813b01ad 0x197c6858be68983))) (q (q (w 0x1146294d0b935e 0xcfc01281550616 0x44c37d8d0b0676 0x3c7e32f87bb0e8e) (w 0x3c86202840709d9 0x2d42619cc330e9d 0xb5463349dd93ba 0x1ebe14082550f5e)) (q (w 0x3c8e53187d5170d 0x316a792c55509be 0x13a42da4f27862a 0xc9418f82230c62) (w 0x1e474344e986fe 0x3aec128826d10d2 0x3aee03c8f0490d3 0x189a3cbc37f0f2d))))))) (q (q (q (q (q (q (w 0xd741528f058bfa 0x137c449832f0662 0x2bf42c287851282 0xd243558527163a) (w 0x43c20b8a9d19ba 0x134c19a80cf0906 0x3c2468cdd082a 0x31402e8a7b0886)) (q (w 0x78c1ed80d10ca6 0x228461a87fe801f 0x1f0c43543359116 0x6c3b34b1d8ff6) (w 0x1dfa61ac0170022 0x6c1d086750756 0x87400b8011043e 0x17fc67a8dc48ceb))) (q (q (w 0x19d410e82210b92 0x5c65e467590be 0x19d4794c221043a 0x5c008885f0eda) (w 0x86c51e46758036 0x175433a4a3d8442 0x13c233acb1d0ff6 0x12e409c8d0d196e)) (q (w 0x397433a4b1d89f6 0x10b427a4c35986a 0x1a9435386450c1a 0x3cae241842c996f) (w 0x1daa796c5590b01 0xbec1344f2f8ba6 0x88410d8b129e63 0x20fc63083328443)))) (q (q (q (w 0x25c4225867c9627 0x3cce25c828d1b0e 0x2d3a79ac5410999 0x15ac33e4f378ae2) (w 0x12e44b8828d1e66 0xdfc1c18b12851b 0x86c00b821f06de 0x15ac29c8594843f)) (q (w 0x2c4e2a08ce492e3 0x13b2648cc910f75 0xc1413544fd89fa 0xfc415283f684d7) (w 0x339627b84ca87e3 0x132a27ec57109f9 0x272a799c6530a82 0x3ce629785290aa2))) (q (q (w 0x149c2998c6109a5 0xc3c3274f3b8cb6 0x3cfe2e987829e7b 0x124e32985070925) (w 0x91a7a0c6310a1d 0x3cd2123c4190e3a 0x196c771471d8a0a 0x3cd62b580d29dc7)) (q (w 0x171a4c1c2091305 0x190c33b86791d06 0x3a0e3588d590c0e 0x36427a1c81b1241) (w 0x10226c8c6bd095a 0x13bc0698133012e 0x25e324863d09f6 0x3d1607780ff0ee1))))) (q (q (q (q (w 0x3d1e09881350ee1 0x1dc2662c1031989 0x1b127a4c07300f2 0x34ec00546c581ba) (w 0x2ee619b80031772 0x37964f4894b1bc9 0x243c667c657199d 0x88c2f58ef50b52)) (q (w 0x14cc1c38de50d12 0x3d2e32f87b31296 0x162415c83a31e71 0x3ce61f283df0b16) (w 0x2c327a6c5d3121d 0x53c5b680d91032 0x1e3c20b86fb0b9a 0xc3c2518c050dba))) (q (q (w 0x3c3b74f4f83ba 0x2db413785cd00a2 0x140c48282911ca2 0x94418784f91c5e) (w 0x228422883c71196 0x3b6a728c8b710de 0x317407b876f00e2 0x1fd4728828906ba)) (q (w 0x94432988f91e9e 0x11441e38e2f021e 0x13e457e886f1142 0x39462818905116e) (w 0x1b413782fd0fe9 0x22dc1288e5100c6 0x17bc69f8f3a9ca3 0x1d5c3c78f390b16)))) (q (q (q (w 0x1bcc37c86fb0f26 0x247435c88cb02aa 0x484482892111d2 0x10dc2d54d3f86de) (w 0x250c5f382e30bde 0x55437986f10f26 0x232c22087730e66 0x126424f86b919de)) (q (w 0x2484474891d1a7e 0x10de1b78121120a 0x32f22d5ca451241 0x18d42ce833d0482) (w 0x5543788943086e 0x48449086530cc6 0x1c4501443791f2 0xd840a186d08b3b))) (q (q (w 0x10dc031826f01e6 0xbf42ce876f097a 0x88c40b87f5066e 0x8cc487822b0462) (w 0x248451d84f90a06 0x1c41298eda8287 0x1fd40a189d30ede 0x50e49086530462)) (q (w 0xb2e19782cb18b9 0x20dc37d878f190d 0xd8606c8109029e 0xd82165c6530596) (w 0xd8603684a30242 0x9345a882cb04dd 0xcbc62e876f0c96 0x3ce2165c65313a6)))))) (q (q (q (q (q (w 0x1be437d87570f1e 0x16ac3b982df02aa 0x1b41b082cb06de 0x4840ee81430946) (w 0x3d3448b86631ca2 0x140c27c890511f2 0x8cc118822b1476 0x228432988e9123a)) (q (w 0x50e49087c3102e 0xb2e24f852f0b15 0x22221b0c4231701 0xf42f341438286) (w 0x2ec24480b0886f 0x1ae454f459d83fe 0x179e2fa85b08b57 0xc1431ac37f1575))) (q (q (w 0x2d523c9c8b711b6 0x280e14082830556 0x24824c9c9930e75 0x126436e4abb8f86) (w 0x28640aa4b518aa2 0x2d5603382451433 0x1c7a5c0ccb51209 0x26ac4b14c878776)) (q (w 0x354a4d5c63511ea 0x299c590823f1dce 0x26ac1d08dc10526 0x3ab406e80e50d8e) (w 0x23e457e811b1c6e 0x21bc3c9833715d6 0xc6c11188e9123a 0x232c1bf881703b6)))) (q (q (q (w 0x22244908b8116f2 0xa420a1c1431576 0x22223c9c913062a 0xc924d5c8eb046a) (w 0x1ecc1bf8de515ee 0x2222533c7bb0db6 0x2aee77a85a30f02 0x2aec44482350edd)) (q (w 0xa441b383509577 0x306c18b8abf04a2 0x8cc4444b818276 0x34fe32f8142997b) (w 0x270445b89cf1111 0x1dbc45080d90446 0x228419083030072 0x244a6a9c22301b2))) (q (q (w 0xdf44658889045e 0x354c06280f5106e 0x1b6c19083250606 0x34fc4e087bb116e) (w 0x50c1118cbd1142 0x122c7194cbd81b2 0x2a4654884f10a26 0x133c01e886d1dea)) (q (w 0x50c43784fb09a2 0x21b665e86570972 0x38ca548c4b91521 0x33c327851706c2) (w 0x21bc77a8abb1522 0x16bc01e86570972 0x195c25c84d1099e 0x2a9a01ec143197a))))) (q (q (q (q (w 0x171c0798e650632 0x191c06b4d53963e 0x108c4228a0702f6 0x38c41b8d5309c6) (w 0x22845c088b7138a 0x2aec4448233045e 0x34fc3dd86db1dea 0x21bc2d7840f098e)) (q (w 0x32f432b84b90446 0xf40a1886d102e 0x38c29e883682f7 0x22dc21189c1178e) (w 0x8cc5c08d531142 0x65444482ad0bea 0x21bc77a8abb0b46 0x2f2a156c6570446))) (q (q (w 0x552263c6c700ce 0x2fd22d7c0670096 0x5ec65e8657055a 0x5ee0a1886d102e) (w 0x34fa156c5d50285 0x90419e89430f62 0x37cc45085cb060a 0x5ec273810f0466)) (q (w 0xab448b85a3007a 0x14f4009403d9112 0x108c591417b8a8a 0x50c01e88ea855b) (w 0x211629f8e44807b 0x21b6150829b12e5 0x1dba503ce1d02cd 0x222255dc9d3049e)))) (q (q (q (w 0x2c8e77a85a31c76 0x16c02e8b1f1de9 0x6aa591c8eb1646 0xc925c0c0c5019a) (w 0x61a5e3c0e3070e 0xf459141878a32 0x3bac0aa4b238286 0x2f2e08d855503ba)) (q (w 0x23e44378a77120a 0x26343d889410df6 0x1b6c5e388370f72 0x88c450865f0f76) (w 0xd3c5638aba978f 0x8ac11883c713de 0x2c8c5e3865b1112 0x27be01e814310de))) (q (q (w 0x50c55dc23311d5 0x1c7c026893c9647 0x250469d833d057e 0x3743dd87b10e8e) (w 0x1af44e0865f120a 0x2f1e182812111d2 0x1c7c5e38e5b0b5d 0xdbc1c283771812)) (q (w 0xe8415f80dd01ca 0x34ec19e89c5149a 0x24743a386fb0db6 0xbec182812111d2) (w 0x2c8c45082230576 0x27bc45b803d11f2 0x1e5a15dc8890286 0x2aec45042bf860a))))))))) (q (q (q (q (q (q (q (q (w 0x50c15d88cb057e 0x16224e2c8890446 0x169c47549ef95fa 0x47c03282e29647) (w 0x1ca436b86cd0e5e 0x1961f283df0572 0x258a591cb230285 0x1ca4366811f0aca)) (q (w 0x21b41f283df0572 0x3794072845d03b6 0xdfc1848307064a 0x243c44482331142) (w 0x88c474891d1646 0x1eec36d87590f66 0x23e432f87b11282 0x50c15d88cb007a))) (q (q (w 0x20dc32d8c2e9647 0x32341b783831142 0x252c3188b230d06 0xaec465865f0f66) (w 0x27164e288b70286 0x1e5c4508abb1111 0xaec4658223138a 0x3c6c36842bb8286)) (q (w 0x159420f84d88da3 0x117429687291396 0x1a0c28789170536 0xc0c318863719f6) (w 0x1ecc4a588e9123a 0x107e32f87b11282 0x331450a86d10edd 0x2284187822b0462)))) (q (q (q (w 0x278c5fe841f0f2e 0xaec40b8223116e 0xae41d0818907b6 0x197c3dd875907be) (w 0xf447c838312e6 0xcdc491441f8286 0x1eec3ac838307b6 0x222420f81430cbe)) (q (w 0x22dc1d0828e883f 0xdfc15f8a6707be 0x1d6425e8a2f1142 0x27ba2b2c65f0f76) (w 0x159428289050946 0x1dbc32f87b9131a 0x1fd4444826300e6 0x15961118031155a))) (q (q (w 0x2634368cafd0b09 0x3f42828d809247 0x241457e8c04938b 0x197c3dc898d138a) (w 0xf415d88170aca 0x271620f88370286 0x58a4d5c9ab0285 0x36ec48249e3942a)) (q (w 0x197c3d8816d0a0a 0x7e44d589ef93c6 0x3f447c89c50fea 0x205c20f88370aca) (w 0x107e0a1803d0576 0x27ba2b2c1d5106d 0x26ae2b280fd039e 0x8b40d6839b0369))))) (q (q (q (q (w 0xf6c4d580350462 0xd62b280fd039e 0xd42a081e31209 0x77c3fa40358aca) (w 0x107c444803500f6 0x205c01e88f90286 0x3af477a40358576 0x21bc50a88eb045e)) (q (w 0x8d447541ad916e 0xe468041ad835a 0xe6e50a8a068073 0xe1c20fc99f1499) (w 0x195c2678541106e 0x28bc4508a03047e 0x33041328147097a 0xe6c19b82231502))) (q (q (w 0x59c28282090072 0x36221cdc2090a0a 0xe6c078876f165e 0xf428282090072) (w 0x205c01a88cb0286 0x30143fa40398576 0x5b41cdc07b15fa 0x3b022b2c1fb01fa)) (q (w 0x21646a6838506ee 0xc1452689650baa 0x1d1c48e89e315fa 0x1ec44a087bb0db6) (w 0x267e08788f90cbe 0x267c5b883370359 0x7ec07e822302ba 0x22847a588370aca)))) (q (q (q (w 0x197c3dc898d00c2 0x58a0d6c8cb120a 0x3f40fd81ad0736 0x1ee47a5898d106e) (w 0x2414030865f1142 0x205c0a1803d0072 0x222401a88cb0576 0xe62b5843c806b)) (q (w 0x1ecc36d894b09d1 0x1404585403d8f76 0x6b629e84ce8287 0x1c7201fc413007d) (w 0x3dc26742bb81fa 0x2a0a1cdc65b097a 0x159618281e701c6 0x19a44d3847f0d1d))) (q (q (w 0xac06f804b12ce 0x2a0c0d085350e9e 0x285c3bd83df0c6a 0xeb42b2866d060a) (w 0xcc5c945658706 0xaec660816d099e 0x2fb238ec1fd0a82 0x112c2a3499f8d62)) (q (w 0x154c62149ab8886 0x14cc4dd84ce938b 0x103c6aa49bb8a4e 0xb5e16b80a293c7) (w 0xf624f7c3b31461 0xe0c4f743d986ba 0x25d431881a09407 0x2f443c280d4940f)))))) (q (q (q (q (q (w 0x285e16a8290942b 0x372a517c00d0219 0x285a518c4a50952 0xd74316862b0562) (w 0x299e177823e942f 0x1602556c42719d5 0x2d5c6654a499492 0x2c8e79383ee9577)) (q (w 0x2cbe0fd8ba91c95 0x227a5abce7b1131 0x182c5524b9396f2 0x193c291867c978f) (w 0xf84498436986d2 0x148e18c80d687c3 0x30be32b8f151b95 0x14e401c80c5099d))) (q (q (w 0x1e0475187a3185e 0x168c156865710e2 0x12e427b8ef7172e 0x13bc28e864e985f) (w 0x193a064c0c50192 0x134428b8a91019e 0x195c25c80c9099e 0x17d40ca40c98b46)) (q (w 0x372c0cace33019f 0x3a8c3d180c906c2 0x3bdc2d188710f02 0x3265cb8657107e) (w 0xefc19a84390a35 0x22842ff855b03ba 0x36fc2e3888b0482 0x1ffc273813b163e)))) (q (q (q (w 0x343c5e743358b46 0x14761df811902aa 0x1e8c28e8dfb1115 0x1ffc2d187811d46) (w 0x10e44e4451d89f6 0x3a8c3d183350a3a 0x3bdc2d188710f02 0x77406484fb172e)) (q (w 0x32427d87ff0ab6 0xcd65608e568193 0x375419a80c91141 0x21c43c08ea30f46) (w 0x3bdc5cb85a30cae 0x2252064c4b9107e 0x10b2064c0c9185e 0xb5a19acbe106e6))) (q (q (w 0x19c36342d7892a 0x195c20a449580d6 0x147626684cf08c2 0x1e0625c84fb09d9) (w 0x27266df8f0d14f5 0x143a548cef7172e 0x7943324ac18cda 0x2f3e3598d588ccb)) (q (w 0x24fa4f2c55b13c9 0x121c241893f92b2 0x13e425c84ec97c3 0x310e49489ca985f) (w 0x46432f8d0f15d9 0x197c44f4aed877e 0x34062ad8d78997b 0x222a687c55b19ed))))) (q (q (q (q (w 0x156c5764d3f8756 0x2556221895495db 0x1a4263fc2ff18fd 0x12642c0468d8d1a) (w 0x299c1364d538aae 0x109c2784a6784de 0xc5c09d834c89e3 0xbfc35e8d689aab)) (q (w 0x2e0e0808b829ad3 0x2ea6bcc54f1395 0x27ea6c0c20505fe 0x31420249fb81fa) (w 0x8566178d71042a 0x2112270c55b09c1 0x545174c2f8d7a 0x2bac064889e802b))) (q (q (w 0x35c60f98d82945f 0x2fd26c1c38f07d9 0x2fca6e5c6570826 0xa5c78f4bf38d66) (w 0xf941d78a789be7 0x2bbe0fa8bfd15de 0x13e468f82150425 0x126464142158972)) (q (w 0x34c26fdc7691907 0x12543b449cd939a 0x133a722c0db1c3b 0x3943624e4b9832) (w 0x4ae2a9812a8d8b 0xa9e1ae82a71d35 0x8c41288d25149d 0x39401389c0949f)))) (q (q (q (w 0x9047104d25956a 0x202407188289c43 0xb0c1304e519126 0x19cc498868d1816) (w 0x3362130c66d0aba 0x120c782467383de 0xba461f8d090886 0x2bac665864b1032)) (q (w 0x29ec2458c5499b3 0x44408b8e4098ab 0x44408b86c69c83 0xebc1d286ca822f) (w 0x130e2618a329caf 0x24b2519c35d13cd 0x19640658a3301a2 0x279c062892c8197))) (q (q (w 0x32c327836306ce 0x32e32c830f0b46 0x8dc2d982b11561 0x19642d182550522) (w 0x3952068c0cb0036 0xcca519c0d1061e 0x196411b85b30562 0x39545b682909cab)) (q (w 0x32c06885c91466 0x32e18785a30036 0x1642068c3b319e9 0x332230cc6170c32) (w 0x179c00c4a338cb2 0xd9c32784bb1c66 0x171453d805d06a2 0x28cc1488659061e))))))) (q (q (q (q (q (q (w 0x182479485a31836 0x16dc36a840286cf 0x8ec5a487668b8b 0xd9c2e582590b8a) (w 0x3ca42d186590196 0x101411d85c486cf 0x168c2e485c704b2 0xd9c79480cb0cb2)) (q (w 0x171411985e48477 0x96632c85a30196 0x172430d82690ecd 0x4410d821d147a) (w 0x32e2d180cb04b2 0x32c12cc4271109 0x2d82065c5a30476 0x4f45b0423b826a))) (q (q (w 0x2b4443c8b6486cf 0x77c3f645c5861e 0x9d64f882748bcb 0x179e32b8e330b61) (w 0x3c5c26585450029 0xa2433e461b8c9a 0xffc20087aa8513 0x18143cf87230dae)) (q (w 0x143415e845d0536 0x29c46468bd308fe 0x1f2c348868f07ba 0x27a436d89670ea2) (w 0x10061bf866d0e6a 0xaf423f850d12ed 0x1d641ee86910d1e 0x2f4c3d889670f76)))) (q (q (q (w 0x29c43368c8d08ba 0x19f63d9894b06fe 0x1a3e29c853f1bb5 0x3bea152c3150549) (w 0x11644e5472381ee 0xf941ef86890572 0x170a3d5ccf117b6 0x1eec3a38047008a)) (q (w 0x34e2022c7b11282 0x3a0c43a45c381c6 0x3712442c847117e 0x175442f4b658d16) (w 0x2d961e2885f96ca 0x87c1bf865b107d 0x2ade2ea8ab6843f 0x80442a4bd38bae))) (q (q (w 0x940268bb89993 0x4840828957067e 0x2ee63dd86fb0e8e 0x267c6ac82c91525) (w 0x344e32b8d129a73 0x16142c485290e79 0xb2c4e5473d88ae 0xcec702833c9cab)) (q (w 0xf7414d86829c0b 0xb0c4ca4e5b8702 0x14fc3e24e659262 0x7544da4e7b8a72) (w 0x3a6e09c8f46936b 0x1c8a4e9c65b13a5 0xa0c17547238206 0x3ab60858f1885d7))))) (q (q (q (q (w 0x3cca76dc4bf1e69 0x15dc5f04ee78a06 0x27ee28289fa97c3 0x285a01fc107007d) (w 0x4d44dc4a17854e 0x24fe2bb893e9373 0x2d4260ac5dd1829 0x379c2e24b518832)) (q (w 0x235e75588d68b8b 0x300a684c2811a11 0x3aac0924c0381ba 0x379e0908e52824b) (w 0xa32685c3a91a15 0x155450a428d8ca6 0x47608e8b54942b 0x22ba3d5cbd70f55))) (q (q (w 0x3cc7984b558baa 0x168c5198233144e 0x261e2ed898681e7 0x2f5e35886771d91) (w 0x3c7a511c3171445 0x197a729c1db0702 0x2e1c43a458f8b1e 0x3b262f58a529d57)) (q (w 0x283a5c5c9f11715 0x17fc5514a0f8702 0x30fc31e8e249dd7 0xb1c2e44efb900e) (w 0x20ba163c6431526 0xa7c5264f058baa 0x1eec36d838514a6 0x2da278ac7b31296)))) (q (q (q (w 0x14343424b698502 0x27cc063450d8cde 0x17e42384f19970e 0x2d944eb44718126) (w 0x57e0af8a090d66 0x1e424b7c38712dd 0x6c2504c133026e 0x15c406941b18116)) (q (w 0x259c5d586269e37 0xf7c4ba874f0bd6 0x31d42f14bab8cda 0x218278fc1e7075a) (w 0x3c9e1d98c339866 0x26520dbc47b036d 0x197a23dc47908ee 0x37541484f159e2a))) (q (q (w 0xdfc0ef88a69e67 0x192c18a8f32914f 0x5446ce800a9e67 0x1bec4a08045004a) (w 0x197c29087bb0f62 0x3cd6299855503ba 0x2a0a48dc91b1e1d 0x26f41344f39860a)) (q (w 0x1eda7a3c233144e 0x17dc5b247b784a2 0xbec35988d31746 0x1aac3038aba9747) (w 0x173402c82d89577 0x1934598425784ae 0x10c0224b319706 0x1163598bec8087)))))) (q (q (q (q (q (w 0x2fb625d85391a79 0x2992164c2c90601 0x196c0818b830062 0x34f6187834c8603) (w 0x39927a5c3bf1799 0x15cc5484f4d8aa6 0x2254385889f0ae2 0x28c45448d389e9f)) (q (w 0x20fc3038bd70d4e 0x1c2c44f8ef70d62 0x3d462a98db09a73 0x3d4e1ba830b0341) (w 0xcea713c1211c4d 0x1dde4a189410eee 0x19827aac4110999 0x18fc48d46618ca2))) (q (q (w 0x78c2ad8a589237 0x4aa7abc66d0766 0x3d663a78757131a 0x7bc1c185330f15) (w 0x15542148b068f17 0x1e1c3178a468853 0x291e2aa8b071316 0x222c4388e0f1c5d)) (q (w 0x224c64588a11ea2 0x32d444a87ff107e 0x2bac32e8b93111a 0x28dc21884de960f) (w 0x154c74f89310fa6 0x33ec08788a10742 0x198c1288e2f0d56 0x224c65a8895107e)))) (q (q (q (w 0x22543ff81f510e2 0x19745c9888d196a 0xb6c3c28b6e99f7 0x15241d08e7917a2) (w 0x1aac62786071576 0x33ec4458f511142 0x22543ff81f51126 0x19745c9888d196a)) (q (w 0x2c1c31e864b145e 0x12cc4c54b078f86 0x2c1c5ab4b6f8a96 0x228408d8f2496af) (w 0x1f0c3ff88cf0e06 0x2e4c4468cb5112a 0x233e5ab8b070cba 0x233c583ca2f1125))) (q (q (w 0x1c425abccbd119f 0x259c4a082511dd6 0x259c5d88b570f62 0x21c41288b570f62) (w 0x2e5c44f4b579142 0x38025c9c5a7119e 0x337c3d1813d084e 0x1e8e12882fb1aaa)) (q (w 0x3425d8c6411e65 0x2e4c44b8c690bfe 0x2d5c44987a3111a 0x21c4467889f1142) (w 0x2e7c11a8b9681a3 0x1ffc43488cf113e 0x346438883f01a2 0x1f343d78f33172d))))) (q (q (q (q (w 0x20fc43880d107d6 0x21a2068c8cf113e 0x2e641a643eb845e 0x8e23d1c25101a2) (w 0xbc4154807d0066 0x8bc1f582690dd6 0x9445a4805d1d22 0x20fc06887a3172e)) (q (w 0x34ba068c8cf113e 0x17ec2f342398a66 0x3bdc068887085e3 0x1622068c8cf113e) (w 0x105c21443eb8932 0x233c2ea889e8853 0x1eac2c545fb9132 0x1ebe29983830f47))) (q (q (w 0x27e04f80c10389 0x388a0e2c11b09bd 0x1a023e6c4df004a 0x21a6297858108b2) (w 0x222a44bc3a90d95 0x34dc44a80d11482 0x19fa520c8cf113e 0x14a44bb467f8aa6)) (q (w 0x2d5e3598a0a9693 0x1ee44c680d50ffd 0x233c44f88950cbe 0x223c3ff81211e6a) (w 0x233c44f80d11116 0x1acc723488f912a 0x2e4c6de888c9727 0x21c4068888b107e)))) (q (q (q (w 0x207c4478a411142 0x233c44f88950a66 0x22646e889509733 0x34ac0eb85d50c5e) (w 0x2e4c40f812d0aaa 0x222c41f82fb0d66 0x2904450887101a2 0x223c44a88cf113e)) (q (w 0x2834446481f9732 0x2254068888b103e 0x7bc3d7481f9732 0x207c064889290e3) (w 0x112064c8cf113e 0x3d3c69c481f85f6 0x224a447c0c90afa 0x3444458a2f1036))) (q (q (w 0x34fa447c88f1142 0x464729489381a2 0x14c12f48958302 0x8bc13482711133) (w 0x2f0c5834a4185e6 0x344446888b075a 0x223c3ff88cf113e 0xb6c3a64b078bf6)) (q (w 0x181c51888930c56 0x2c1c45086b117ae 0x223444787ff0bf6 0x17ee06488cf113e) (w 0x12943068b770c55 0x3242fd86bd107e 0x233c548889e8193 0x3264508a2f0192)))))))) (q (q (q (q (q (q (q (w 0x18ec33d8dd51c59 0x388467a45fb8b46 0x1eec3a383bf0d86 0x3bdc5cb85a30cbe) (w 0x34444588cf113e 0x223c3ff40c98192 0x123c6db40c98192 0x23e457e8bb681a3)) (q (w 0x8ac0af832a8cf7 0xe84429867b078a 0xf6c4fa8533039e 0x23da0afc1fb1052) (w 0x275c4e1815f1a0e 0x19ee104806082bf 0xe4c17d8dd91549 0x2b1c33d83f505aa))) (q (q (w 0x57e17d885302be 0x57c35c85d711ed 0x19ee7a4827082bf 0x57c47788410466) (w 0x2cc43fc415f85f6 0x162414b8d928e9b 0x2f7c4fe8bc908ae 0x259c4c688611a02)) (q (w 0x1eec3d887b90eb2 0x1fe61d981e3135e 0x165a3ffc573166d 0x29f45f945978ae6) (w 0x96a41fcdbf1e1a 0x260a12dc6070b46 0x2b1c06448618ada 0x223651380c89117)))) (q (q (q (w 0x197c3dd87591129 0x3247288d16911f 0x5244298ac7071e 0x15cc60e489386de) (w 0x129460e48958ada 0x21142ca85990a72 0x22862d18a32913f 0xcaa467c4f712e1)) (q (w 0x213632d8b59109a 0xac09181290d81 0x18d631a8a830342 0xa42360c3ab060a) (w 0x7d44b9436386c6 0x154c4b181a092e3 0x20a4c1c1f51a36 0xa615081930052))) (q (q (w 0xd42041c5771779 0x29474383170276 0x64e2d18dd4814b 0x270e32b81951789) (w 0xa444e184bb14b9 0x195c0c985a3108e 0x29402e8e2e8327 0x31a4246819305aa)) (q (w 0x29471d88471d46 0x211c751819305aa 0x296634848d0b46 0x13c20c9c53f1ea9) (w 0x21940644a27826e 0x5740ac8b3090cb 0xc3c45241598cb6 0xe6c68e876c945f))))) (q (q (q (q (w 0xefc656439b8cb6 0x16fc6ca4a318ab6 0x28963368a248b7f 0x197a52ecc3915fd) (w 0x15042ca4a7d9922 0x1d0c4994a918406 0x15d421e474395fe 0x196c6598b14887b)) (q (w 0x66e0cd836c958f 0x25bc1c385331e81 0x366a1b6c65f13b6 0x2c8c55049db8612) (w 0x14c028834e9543 0x2c8e5f180c8960f 0x322598c2ff1ae9 0x195c5fa4b379862))) (q (q (w 0x294c14f832496ef 0x5047054b93870a 0xfba0a0c65b097a 0x14bc2f44b9785da) (w 0x2e6635b8a9e8bd3 0xc0c0d24b9f9156 0x8cc2fd8d130192 0x179c36d84c50446)) (q (w 0x185c3eb8a9b0b66 0x194445b8d2d0c12 0x2e7c66585ff1086 0x2c2427c88a90b46) (w 0x69628485ab1146 0x1b6c51b8a430639 0x131669687d70fa6 0x69643981a5153d)))) (q (q (q (w 0x18747268bb10f6d 0x17ee2d18c1b153e 0x185c2d98db30069 0x168c6658c8b0ca2) (w 0x72328c0cb0192 0x194454f44c38986 0x290e7078e088ca3 0x2c22328c6510349)) (q (w 0x332c43a85fb8bf6 0x6942d586510b46 0x19dc1788bc48ca3 0x18c464642f19526) (w 0x2e7e281887c9537 0x21f25d8c66d1ae5 0x31a2328c6511732 0x6960d286510bf6))) (q (q (w 0x192c40384e71485 0x199c1288349069e 0x194654584de8bf7 0x2a403ca9b063d) (w 0x940a8862f0ce6 0x218c3c786fb1946 0x7d42c287851282 0x12545a887689487)) (q (w 0x2bc2545c0dd0296 0x61c0d54a9b839e 0x1f0c78c880a830f 0x24141bf8aeb11da) (w 0x19043db4af18a12 0x22fc67f8c950c7a 0x2bc6455887d15e2 0x27b44f380c51c79)))))) (q (q (q (q (q (w 0x1144187861d054e 0x28dc26f461d9bfe 0x2e1c2b384170fa6 0x4ec58688ed1df6) (w 0x9bc0288409018a 0x37fc08787b70c3a 0x215c1288451149e 0x241432a8667061e)) (q (w 0x29bc35c88bf0a12 0x22ac57880c910fa 0x1ce639c8a7093cf 0x279a4f6c37f1e31) (w 0x76c75049e7996a 0x284e5098aa495e3 0x1cf25ccc7c31001 0xec41d380b31336))) (q (q (w 0x23d2059c37f15ba 0x1b342208ba51eb2 0x2cc07280dd0d9e 0x154c757866d12a6) (w 0xdfc0fa89c50a52 0x34b45fb89768167 0x1f043e48967131a 0x14a40598273089a)) (q (w 0x22a42a989c512a6 0x22c4001837f15d6 0x2d22059c66d03ea 0x3d34095858512a6) (w 0x259c33685531a5a 0x4ae3e4898d0f82 0xa04139c60b19b1 0x20841d3c1091c4a)))) (q (q (q (w 0x2bac45485530ce6 0x19b405980c90caa 0x22b442185bb1c92 0x279c5cc8873034a) (w 0x317a059cb791146 0x108c2e6499b80da 0x2c8411e4b498c12 0x2e6618781090b8a)) (q (w 0x337c61f88191879 0x137c17e841704d2 0x240451b87e51046 0x24c43c287d3192e) (w 0xd140878ea90aa6 0x17ec71788bd0742 0x1aac0d2865315d6 0x21d436489e7108e))) (q (q (w 0xd160598a9d0d72 0x1ae41a287c31005 0x10243db4345953a 0xc3c527866706ce) (w 0x2cc1288d550caa 0x1ede575887a8bf7 0x3dc0078efb1619 0x187413780511d0e)) (q (w 0x11446ff85fb10a6 0x32432a830f149e 0x94454e86b913ce 0xd144f38db30166) (w 0x36cc1a2400f8f6e 0x8ac139445193ce 0x6945cc8b8d1032 0x3ca454e86b913ce))))) (q (q (q (q (w 0x17ee32a80b3061e 0xc3c2e28b6118c1 0x137c21885888c3b 0x1f4c3ea8a37131a) (w 0x18740878b511552 0x20b4418812b089a 0x19b42a985bb104a 0x1f0c2fd86731cee)) (q (w 0x19b422880c90caa 0x69400784d70aa6 0x2a7435c80b313ce 0x27cc498400f868a) (w 0x144590807c8257 0x9a43758e2f05fa 0x28ec6e2803509f2 0x3c44482510f86))) (q (q (w 0x3e0598a9d0d56 0x1eba059c24d1c25 0xac42fe41a58a1a 0xc4c07b8332868b) (w 0xd661ac89ca88a3 0xb6c17e8dcd0ee5 0x18c1208a188bf7 0x17ec2fec27104d2)) (q (w 0x232c0fa830506fe 0x187640b8121120a 0x2f02375c54b1d6d 0xab46254773870e) (w 0x185e30b85b28f5f 0x1ede064810918c5 0xc0c1888ded0bf9 0x17ec12982688bfb)))) (q (q (q (w 0x238c1b780f70ede 0x21bc2fe832d0662 0xf6c0fa861d0192 0x140c48280350ca6) (w 0x28ec28388170242 0x22240078aeb11f2 0x3d522fdca9d148a 0x2fa20bdc01302f6)) (q (w 0x1bcc37c894b0eae 0xe8c7a945fd8702 0x4bc20e84de8c3b 0x14a43378a48825f) (w 0x238e119884c904b 0x19b433983a70fed 0x200c35585fb0aa6 0x198c3fd85a716f2))) (q (q (w 0x140c4058aeb1012 0x185a1d3c6530cce 0x20342d18cdd0466 0x140c4058663074e) (w 0x8921d3c6530cce 0x38e41ee8225856e 0x1f5c02581270eb2 0xeb46c2857f1d62)) (q (w 0x142435c85fb1006 0x202c1d380c9060a 0x198c33388090a06 0xcdc00185bb15d6) (w 0x49e3298811001e 0xe9e1bf81e30d81 0x15fe1bf87c3024d 0x384a30bc3ab0341))))))) (q (q (q (q (q (q (w 0x3894197824d0c96 0xdbc1c187f70212 0x32432a87c3024e 0x1ae440141278afe) (w 0x15fe32987c30cc6 0x322093c7fd024e 0x75c52c49e7958e 0x3a4f9c55b077e)) (q (w 0x12ec0d64a199036 0x28ee07e881c835b 0xeac0f1812d0341 0x49a522c30506fe) (w 0x4c76a41278f86 0x20ac1c18d209493 0x3c246e24a4f917e 0x10143b687910ee2))) (q (q (w 0x177c36c4a59882e 0x2aa62ff8f1e8db3 0xc9c085843714c9 0x10de6f18874864f) (w 0x299645e83831051 0x1bc2563cb0b0191 0x293c0074b618eee 0x4645964a4f824e)) (q (w 0x2e3668280c8965b 0x212a5cccb9f158d 0x1b841198e2d06be 0xd7e2d188a111c6) (w 0x11041ef8e2717dd 0x293c415853503ce 0xcdc001836f1592 0x48447f88570192)))) (q (q (q (w 0x36c42ae8563075a 0x23b40078127117e 0x1576563850309f2 0x20ac6ad83831551) (w 0x317408581090f22 0x22fc059855d13a6 0x17ec3368127001e 0x195456385030a12)) (q (w 0xe0c61345638192 0x364084882b03ce 0x120c1a286268dc3 0xba43058d090886) (w 0x1b84197855d187e 0xeb41af85630c96 0x19545cc85090bf6 0x48445f88570192))) (q (q (w 0x3c09384f911da 0x3246838ac70a06 0x157668380c8868b 0xcdc00185c110e9) (w 0x49c00781890aba 0x7d443a4563868a 0x157409383450ac6 0xa041af82728ac7)) (q (w 0x42432a8e251e52 0x324563834509ae 0x2bcc56342738ac6 0x13e445e435f84e6) (w 0x9ce139855d158e 0xf7c3a986f51659 0x15420489d106de 0x2cc5578e0d00c6))))) (q (q (q (q (w 0x32432a824d187e 0x9cc1d6812703ea 0xd7c55d85fb001e 0x4247124273868a) (w 0xd7c064865504e6 0xcdc35583d284e7 0x29bc139855d001e 0x6452442738192)) (q (w 0x152c2958cec86bf 0xeb4336880487a7 0x208a295c829117a 0x16242198da70a66) (w 0x1b64378878502aa 0x14ac09085df0aa6 0x3c28485fb09f2 0x15741398adb158e))) (q (q (w 0x2b8a139c345024e 0x2b34428434586e2 0x10ce072806b156a 0x2b2a261c3190985) (w 0x14ae4b7873b0df2 0x15760aa80dd0929 0x301a2b1ca5d0bf5 0xeac13546d98482)) (q (w 0x9cc28485628dc3 0x49c65a88ed001e 0x12540aa400f95d6 0x3e50c800e824f) (w 0x9ce1c28dfd0d05 0x3e284800f0bf5 0x18ec7878df51235 0x9ae1d6826a8a13)))) (q (q (q (w 0x158e18283ad1505 0x225a1ebc3d710f9 0x3c8c56f45fb8746 0x322425c00f1102) (w 0x174c43f4395872a 0x3c44085ab10a3 0x3c2e98880912f 0x38c1c38ebe91c7)) (q (w 0x2e0c3b3491b83a2 0x36b40b68cc10266 0x25be25c81fb01fa 0x274629985491db9) (w 0x196c66b8d630a29 0x10b431d8d588a2b 0xdb43fe88bb162a 0x6242be85150192))) (q (q (w 0x145625c84ed01a6 0x252c6f285a90d11 0xe841c384d50e82 0x195c35280c910fe) (w 0x30422d4c63b0cb6 0x133c28b86a50742 0xe1c3fe88bb1826 0x34c0c4857d06da)) (q (w 0x12e4277810f0b52 0xe4c6594a198a66 0x133c28b86a5078a 0x28640648cd71826) (w 0x15f441d85150b52 0x14cc44b88870312 0x12e4277810f01a6 0x225c44389d10d66)))))) (q (q (q (q (w 0x338465f45159112 0x221c44484b90a2a 0x17b43b44515912e 0x39c61586c70b72) (w 0x1a24317866f01be 0xe1c60b850f1a2e 0x252c3dd86db060a 0x3b7c3fe45178f66)) (q (w 0x31ca2d4c0d9138e 0x274629981d70aaa 0x145c28784751609 0x11d63d88941070e) (w 0x145450cc9d110f5 0x221a28ac897110e 0x221a524c8970cbe 0x148250cc8971432))) (q (q (w 0x4642a781511c8a 0x14cc480858b08ee 0x225c443888310ee 0x13ec3fe81e90a62) (w 0x1ee437d898d1432 0x145628a8a490f76 0x225c44385f71cbd 0x19dc5e7883b185a)) (q (w 0x225c2e888868a63 0xacc0ce88389433 0x20ec50c887f046e 0x30b406482f7072e) (w 0x220425f85251076 0x20742988677179e 0x353c59787fc833b 0x67432f87bb0e8e)))) (q (q (q (w 0x221c33b86a50742 0xbdc40e86b3112e 0x2b5a0cec83b185a 0x54406c81b503fe) (w 0x1ff408c81dd02aa 0x1acc3dd86fb165e 0x30b417b83970126 0x173c65f40939076)) (q (w 0x13d449f84e71b42 0x25643508643050a 0x197c0498ddb0c1a 0x225c4438337033a) (w 0xbdc40e82810d66 0x1ff2049c83b185a 0x376c0ee8be109f6 0x149c24b84630b16))) (q (w 0x18a43358a3e833b 0x181c65f42378d42 0x26340ce8237097f 0x197c3d987b91296) (w 0x1acc44b8527110e 0x14f441d8c2d05ee 0x49c81d0126 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(3,143615855595693014157250052100),(4,11806353092076257116189),(5,19949194611137382822494212),(7,2040039),(9,119860593524869),(10,810733705035423879),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(18,1261025489527685125),(20,1207024627612819469),(22,128450877253388956818538501),(26,17047003262),(27,7181353014),(28,1013430327178879126),(29,972885831676248197),(30,13909876463648171794452),(31,8449347462419258081413),(32,28412966787176825094217735),(33,1697904891965546503),(34,1148544912532709552),(36,10551960982613844508679),(43,122607224676495),(48,1008912431551160473),(50,29233154995240032919045565305617155740800626343940),(55,7969714099905612619911),(65,9408956492909435781240),(73,631416523351501790906425991196),(75,1031449124137525401),(76,28412044404934395033763862),(79,389327891109150978406024209843844049666054),(80,11437553318590417379350),(82,571997516495687557605160697920),(83,548888),(89,127008761045161),(99,1441221704109490201),(100,1474612),(101,127008962437301),(103,1099005318041018564),(104,15436669071),(105,999917878962176135),(106,1585320401323089945),(112,1002816059063645395572853194758),(117,69521425955105635693084806),(121,1040457420957458601),(124,7969714102104837128325),(130,13909236883231651323929),(137,1396149973036507155),(139,1787965337627713540),(142,3800277004653611393031),(146,1788117074863382532),(147,119996218070688392208891922),(149,176480139853886),(151,1540282755446136839),(160,628938225273672819662845542534),(161,136903627546777),(162,104465887043719),(172,815235655328145541),(173,69827109249079),(175,7896075757792915562582),(185,262466865186185465618499870747),(189,8043753306917111496837),(190,9039904516195933970589),(192,1441187618913443865),(194,1396220891536703513),(195,547226323740569426758552666252),(199,11806335077677747380245),(201,1013428677172691077),(202,9003051565392896573645),(205,619027450555939875047811031189),(208,19647332235249081641074710),(209,968373436022988947),(210,517287690242252263013759275439646008672285),(214,1098998720098443412),(216,66497856833787026402918545),(219,210015244378183),(225,991299),(226,1540282755446259737),(227,210015244525630),(230,47525620721578902731620965680362438670),(233,47522051017484428944849675546773340177),(264,218259904036963),(265,136903963369620),(266,1121518367771648162),(267,120960708944025),(268,1148541614803321039),(271,10939277373),(272,134155788198051),(274,4828255632155160073100154185134072239816581159),(276,1315106069726666756),(284,1585320400517308441),(285,1040432131183157383),(286,73752887527039391577047172),(287,1026919682631049348),(291,17614339972785211798528644899104153606),(299,8781690615065086386311),(300,1040455773166428295),(301,9408879935012090527912),(302,8486358058452854882472),(303,1035927981531652230),(304,7748194937405214353991784328568876),(309,4685765758938131988502),(313,14020912671778255814701),(314,9408681751339047633058),(317,990910128676315293),(319,1806001728584532012),(322,9445804942310728138925),(324,139654822838447),(325,17614096554156082120614521895129235460),(326,9372067512210605924515),(327,134702926586022),(328,102266259734690),(334,36573769570976976991363092),(338,860288146155643045),(339,105016045478050),(342,8523409190731657134287),(349,123708212748441),(351,544971292731154468),(355,77078282337941328869294242),(356,7084410009151618744464),(357,193520556679200),(359,6678482549341814923397),(360,125359358943328),(363,16040190086),(371,1148544911525994658),(373,7121222419309793493125),(376,5172635964050239248110473440411712),(384,972877035583119493),(403,1098999269854453893),(404,544953148775776276),(405,103366241058964),(410,77077507502626044578029774),(417,1031424932129833108),(418,2150187977402386592745276683116550),(427,85771571437601),(428,2150158270771006118244576347389979),(429,126035017979635242799374362),(431,981900731069595794),(432,127008962699471),(433,1130507421997170850),(434,1387138925356883988),(435,1040449723704950919),(436,9372044992012438880411),(437,169328750534692),(438,544988884782784537),(441,999919528296767623),(444,208913383776285),(453,15053034108739421585474),(455,869298643609600157),(458,106115556941876),(461,66498890018105934147010624),(467,3578961114515558858776),(475,1720444882952609847),(482,1148524020670759074),(483,869299743725289634),(489,3579078225696647258134),(490,815244452427931781),(491,9187577545774966227040),(492,1144019321397625006),(496,38386863053418398359093280),(501,1585320401457242144),(504,9445602263833949544608),(508,80273342496835),(509,77380661308244735987212496),(510,1540300898059345987),(512,11400659850784634552373),(513,887298196832829572),(514,896305396087570564),(515,950348591616016516),(516,124804368744580),(518,1459221259950268420),(522,125358017388676),(527,544968543952085028),(532,7342241041083630362646),(533,1927591222076416020),(534,126457663250566),(535,16711688345),(537,3726481021159518445573),(539,105564391833661),(542,1148538315999994006),(544,15053020595190753755202),(546,923326993851793540),(548,932334193106534532),(550,1711434935388610605),(551,986377388634980484),(552,1098981675319459987),(553,119860593524899),(555,1585320401457225760),(559,572023678968537113),(565,125357547167876),(566,1441187619047645213),(567,4501442454829589045273),(568,8117504253867792375965),(570,513165916040379628278313243952136747130909),(573,210015244394575),(585,75263897394255869184082073),(586,1787965337627672585),(592,1585320400316006417),(595,544983388030165045),(603,1801492083522560018),(607,140203772936313),(608,968374535534575763),(609,9003029034749436321939),(610,314470019017586194080850157604),(611,119996218070688392208859140),(614,120960776175764),(618,1396149973036736534),(622,1540287703248683030),(624,1585336894333091865),(628,114859317089171247850758164),(632,8523368657784918950023),(633,549710667369995814319500083332),(638,9408960997608574828742),(644,77380661398322226495422679),(646,208913585365052),(647,67078330220604),(648,129661795582611912733114394),(650,7121199886465027727389),(651,62642323735397299195149745966721441821),(653,38387453493361538668937248),(654,8117540285414462619780),(655,2302073),(656,544953148775776264),(657,7748474768760792842387),(661,16624685599770539865612308),(667,262472305979671133941301526556),(669,77379554476576516559077533),(686,983009018435173888415909462037),(687,188022595969049),(689,38385793119740276307656724),(690,38387305775272318627741725),(700,14093884496543895789647),(703,16710631448),(710,8191327264457945718919),(711,69827109249089),(715,9445881507354093674656),(718,62569032400989367489888392),(720,125358822563987),(722,15436906723),(724,693297202381803399330595766301),(725,16711983297),(727,1261029338288168967),(730,129757741613220),(732,6247229765882061438279230744051718),(735,6936898554770341732061924385153049),(736,1967609153070722035388248402133017),(737,10330415388002196004872),(738,9002875899716178198676),(748,1441221704109432857),(751,124830113842983000930181145),(753,14093884496544365289527),(754,1008885487811174433),(755,1062975421309206734),(756,314470321470447075263718572076),(761,1639370194458083372),(765,14352044306644888641580),(766,1265562077188431904),(770,1648378493358686254),(776,1148544913740849359),(778,1144045712428351662),(779,2398346975799809409046),(780,8818611144054810575064),(781,604180028729572638842147766407),(782,292766415063351318),(783,1121517267924000921),(794,1318510146938146639496474685308952),(796,1878068121400131634),(808,29319919527919614054105110),(816,136904567431383),(818,544951499508334609),(820,2150165698411241641351949769031684),(825,549492487161913373),(826,12886237208),(829,64684025364495113856893014),(830,113945944431076972180258869),(831,4686017983609290891319),(835,114857398668308987412971580),(838,115465919361883271307444302),(839,123709890871464),(841,15237582629114357727294),(854,17114800353),(855,17114800321),(861,12986944728737795022865),(864,19647258425753687946395672),(865,1396185707164516377),(866,14499438108649850052614),(867,1787965337157812228),(868,1040437078246555702),(869,1751958533056086060),(870,1823994134176776196),(871,1842008532686258180),(872,12987651859851130929184),(873,1878051626175340564),(874,125909249327237),(875,1769972931565568044),(876,140203236311079),(877,3547445),(878,29319919505397767626555414),(880,292764215905878038),(881,3350799),(882,3481873),(883,3547409),(885,1540284404982276118),(886,12987079838376621506589),(887,3350805),(890,3449113),(892,3514649),(893,3547417),(896,3416349),(897,17114800357),(898,3514653),(899,3547421),(900,3383583),(901,16711950489),(902,3514655),(903,3547423),(904,130857387319462),(905,3219749),(906,3252517),(908,3350821),(910,73752777004192139446526100),(911,30830043577577798159613956),(912,9445800424966601416864),(913,99515802632216),(914,1783483730447679532),(915,14942340130748496445506),(916,1819512527466643500),(917,1842030525603495980),(920,9445746396616225054880),(921,3350833),(923,1589821250023628820),(924,169883070070844),(926,7139670653093635900657790280368160),(927,18135842874288826065534996),(929,572008833413980185),(931,3547447),(932,1787978535861379090),(933,7969817696441138839687),(934,4949452702196965860979854053286022),(940,3547457),(941,175926222905361),(943,3449161),(944,3481929),(945,32947139744644019507281964),(946,80273342496875),(947,92368775725188),(948,14610298737421724516418),(949,1026900988382969956),(950,864771401797632064),(951,1143994578694602878),(952,963850593599782998),(953,3984933613069140230173),(955,15237402456538739040278),(957,4685887361626099081248),(959,819735405523927094),(960,122060220711065),(961,1035908187637710950),(965,436893148682518557),(966,684627416702812184),(968,1008886589873487968),(969,7121267466852751392918),(970,3383655),(971,544971292596912164),(974,269902968788186869195566759980),(977,517287690242252262107507686630188776914976),(979,126457663250599),(980,657604719426961424),(981,63144820398664843545641655221726183456),(982,3210026233041032257544),(983,4949479940506231163900645418352788),(986,3121529),(987,106113879220276),(990,7084373967159050666048),(991,10330568524683177787400),(993,2039961),(994,1117012568181407864),(995,3121273),(998,3813808562814048273380929668880884341988835346),(999,7268841412844082880644),(1006,140203035205839),(1007,9150409303414520447096),(1011,1153061706366836926),(1012,124833028320454756947910681),(1020,933445177480538992481072070721),(1023,9445881507353825239200),(1026,549492485215731741),(1027,114859316544163674591764500),(1033,163422896224259102404061036553),(1036,815249400767201437),(1037,8523538487),(1039,1148544912532709545),(1042,436900847009005628),(1043,69824827285557),(1049,2089209),(1054,3468280650071422443539),(1055,9408879935014238167230),(1056,1031423831812808851),(1058,1153045214162165920),(1060,9445746397714998100125),(1061,9187235223269582315545),(1062,1031443624297406628),(1063,1153052361860325581),(1064,15302197351),(1066,9408852909568585629841),(1068,15237433991081509568534),(1069,15302156409),(1070,1540287703248216083),(1071,17114095737),(1072,77077323026178108227592345),(1073,1540282755445891091),(1074,9408969986661927780404),(1075,1148524020133838998),(1076,14021110830164813267021),(1078,544995482657988640),(1080,7708187255892936311700969948192797),(1084,9408663734191759048854),(1090,9408879931164470280256),(1093,869298643609600052),(1094,1031430430090666036),(1095,36573917050359472655360025),(1096,100616455241875),(1097,762635748852438120443450679321),(1098,9408852910117939150934),(1099,16711688360),(1100,1035927981531652233),(1101,103914654621847),(1102,1720444884026400827),(1103,77379554490087315374080086),(1104,127008962420909),(1106,99517749035161),(1107,544971293200916497),(1113,15089828501747556081668),(1117,92369245610118),(1123,208914457518133),(1127,1153045214363574432),(1129,1153061708178972848),(1130,77379960255388397843382447),(1131,14648255077280829849604),(1133,139650191073343),(1134,7969961814377993674887),(1135,8523427204028507168930),(1136,1396163717603188789),(1137,16711483493),(1139,1116972980930379896),(1141,139653278580857),(1146,11806353092076257058841),(1152,1585320401456832537),(1157,14094442976435948740702),(1161,869295345343234198),(1165,247727118509875222),(1167,96725429056282854917668884),(1169,15828450447202401878048),(1170,1441187618913443869),(1171,15237582618667923464254),(1172,12618036870511105556559),(1173,2892057),(1174,104465887043734),(1175,136904298922177),(1176,210015244501054),(1177,210015244501047),(1178,115465919361872275654205518),(1179,9445602256685983105184),(1180,28412966809682178847457288),(1181,436896997308571656),(1182,1540284404713701401),(1184,3383639),(1185,3383607),(1186,1265545583842869270),(1187,18740379584583234373206036),(1188,210015244525623),(1189,3416445),(1190,14056855885013754445856),(1191,4501491996077509541968),(1192,4501491996077509541920),(1193,4501460470880117825568),(1194,139653010940109),(1195,10330568524683647590420),(1197,11806488200064943972400),(1198,3468379716618840866835),(1199,13023973324872827199510),(1200,12655038443398636167190),(1201,1540282755446104086),(1202,1396163717401862197),(1203,3383679),(1204,38386973855493774786396215),(1205,572007736049909820),(1206,62871706577752443885592712),(1207,73752444958312256215687321),(1208,4464548950739721256985),(1209,544971293066657824),(1210,4501491978483175751712),(1211,274854729019115366590001463342),(1212,119308287156320),(1213,9003038047444571160708),(1214,38387896273767753061204000),(1215,1724931989905735712),(1216,7342659925882862485639),(1217,2576106206327918440218564071989270),(1218,3210026235790281318420),(1219,1711473423597650027),(1220,544988887400448032),(1221,29319919527919614859722784),(1222,3514721),(1223,1589806406750928928),(1224,136354744500320),(1225,11400524738399579013152),(1226,210015244632158),(1227,115465033918161135642271766),(1228,572024229395562561),(1229,29319919473846178935898129),(1230,3407993),(1231,1148544913673683120),(1232,210015244632126),(1233,2251609936497299083896645445173292),(1234,7563957791726800871560),(1235,1720444882952658999),(1236,1261055726567235604),(1237,123160135065756),(1238,2629753),(1239,544971293200875552),(1240,1035953273654157408),(1241,38386973832963681350451225),(1242,572004985794330653),(1243,1400655222267109405),(1244,7969961814378463568007),(1245,73752444935772263081025588),(1246,869296994543542434),(1247,1035947775090065607),(1248,544965795038658580),(1249,8523427206229074116672),(1250,4685909894469454888992),(1251,92369245610036),(1252,1148544913942167758),(1253,262470492037476332793191841836),(1254,77078245372370848803291298),(1255,968374537145360519),(1256,66526963752989),(1257,12617949331),(1258,1855536379099062297),(1259,1153027620231151785),(1260,1697926886695034945),(1261,15385134050510213914643),(1262,8523220012055154204807),(1263,1148524020133937302),(1264,1396151622304178214),(1265,1031448024223162516),(1266,4685909894468985085984),(1267,7969961817126437175348),(1268,3416373),(1269,3579060207452397240342),(1270,572004985794371609),(1271,572007734573498400),(1272,1148522920622260386),(1273,4686022487209253724189),(1274,7895931627206777421888),(1275,1387138925356883993),(1276,125356540370998),(1277,1013396238090027144),(1278,1720444883154198590),(1279,1711434934784630829),(1280,1144019321397624999),(1281,572007734573269021),(1282,1144045712428294318),(1283,32643395485580735895830550),(1284,8265109703064537825376),(1285,1153027620230996128),(1286,436899747228819511),(1287,1441187617906565137),(1288,85837312131222542831747084),(1289,1153052361792815269),(1290,3579082729298288107545),(1291,1153035866635477154),(1293,896315842521899142),(1294,38385793119740276307787798),(1295,169882734526524),(1296,1711434935120134173),(1297,8080498149338322731155),(1298,572016532612694076),(1299,8523368657784918974599),(1300,972861642084778017),(1301,11437553318590417354790),(1302,1855518784765788192),(1303,100617461989529),(1304,572010482681421853),(1305,125909249466541),(1306,13208620918393862373446),(1307,3449175),(1308,3137879),(1309,92369245610012),(1310,15839568035),(1312,8486533698288298074281),(1313,16118796223202112016328080707928899590),(1314,436896996973273141),(1315,29319845718415974894895136),(1317,4501442453731889610784),(1318,1387141674270367780),(1320,7969961813278951940243),(1321,208915732987964),(1322,11806488200064608370720),(1323,1396149973036736550),(1324,38386002167939151762148302034351611929),(1325,103374594981762691779313686),(1326,572010482681421849),(1327,9003029041897000100023),(1328,126458870571104),(1329,3514711),(1330,963875883843239997),(1331,68915892971987167645597828),(1332,208915732987996),(1333,11437553318590417379366),(1334,1396185707164639270),(1336,208915732856892),(1337,752170963269247026),(1338,3984933619668022165536),(1339,1013416031312691357),(1340,2150158270771006118245676865765422),(1341,117661570228358),(1342,572023676820955161),(1343,9445602257235134111805),(1344,1013416029299310728),(1345,19647332235247982129446932),(1346,63473212966837899587181743815665393708),(1347,4501442454832206544928),(1348,140753461969069),(1349,144295842289559089480941568138818778996745),(1350,17114800343),(1351,572004986129932341),(1352,9445746397715736567965),(1353,1148555905367113890),(1354,28412966809694825110355993),(1355,62870636653085369849487502),(1356,1878034033653751828),(1357,1585355586030723152),(1358,2097401),(1359,17181909221),(1360,633894820470041541673359835298),(1361,14094852773213029195801),(1362,1153052361792815276),(1363,9003029041897000100018),(1365,130855843790957),(1366,1040450275608289415),(1367,127005338443912),(1368,1098981675453816996),(1369,1143993478645817425),(1370,10330415389651463372805),(1371,89618654371940),(1372,1396146124410372121),(1374,1098999269451923477),(1375,1126034062429315219),(1376,69827109290044),(1377,1144031964371361887),(1378,69825498357789),(1380,851279847053607069),(1383,9445746397716005191887),(1384,1098977826827509908),(1385,71333560125763489279221905),(1386,15237582613718174720022),(1387,92368640614409),(1388,2398324448454615703560),(1390,314465182133603519358027694100),(1391,1540300898461999129),(1392,1022608292601824830011570839577),(1393,32040297616812779986280454),(1394,1153027619291398207),(1395,124830114095222515898785879),(1396,1396151622304055321),(1397,2040023),(1398,572023679639543833),(1399,53171270007002193323556708665327484953),(1400,38386863053417298377515028),(1402,1396146124611698710),(1403,1098997070427824149),(1404,1477288985042141192),(1405,812162418363719182436662820872),(1406,139652338819167),(1407,1396185707164639257),(1408,122060287959190),(1409,1585320401457348685),(1411,104465886683271),(1412,16711983320),(1413,16711876789),(1414,73751559406503730701631636),(1415,12987079838376689066064),(1416,124809335308436),(1417,123709488013469),(1418,1098997070764212372),(1419,1441187618107924505),(1420,140753461944496),(1421,77380661164111952100982929),(1422,1035946124077375622),(1423,127008962560166),(1424,117657945956485),(1425,9408839382824301903924),(1426,972895730301067411),(1427,9150553435095270719608),(1428,77379554359460933263442077),(1429,109413689344135),(1430,1261043633482833928),(1431,77380661164105355031191705),(1432,8301971688004395319432),(1433,210015244443703),(1434,761198507113644167),(1435,106115154288692),(1436,9445746394417134690464),(1437,436899747228958745),(1438,7748727289404285971798725258649687),(1439,972865490711134341),(1440,118753497489429),(1441,16711950552),(1442,9445602263833748193440),(1443,1040435979809603759),(1444,127008023109798),(1445,77378373745326065200660625),(1446,1148524020133937318),(1447,123709958054038),(1448,436896997912608790),(1449,972892981387763865),(1450,126456051998774),(1451,1148524020603625632),(1452,124807187701924),(1453,124806717800596),(1454,118210654806169),(1455,8301904128514842706080),(1456,10367462021079417413654),(1457,1153027619627049120),(1458,1148524020670759033),(1459,572007736049934396),(1460,105565801275548),(1461,125906229543045),(1462,131403921899695),(1463,3579082731498989207584),(1464,117659959222405),(1465,702640713217318928),(1466,8301827554674377588872),(1467,1031445275376910484),(1468,2040001),(1469,74962182484208473156288614),(1470,103915929854108),(1471,1153061708312854707),(1472,6936696433976968110220),(1474,4685864843627962171424),(1475,210015244443713),(1476,819740898450972726),(1477,9445881505702342918306),(1478,16711950388),(1479,210015244443710),(1480,1396163717603188774),(1481,14020912674527034843156),(1482,1116978477548707933),(1483,1153027620231151791),(1485,824251101054427268),(1486,66524816007197),(1488,981897982155882520),(1489,77077544427625092583014521),(1491,1148544913941913769),(1492,9445881489758954578080),(1493,62870636445867553812086816),(1494,6493974569610130817105),(1495,1098981675319574661),(1496,572016530666463257),(1497,1585320401323122720),(1498,14094708658023879335961),(1499,4685909895569302077472),(1500,113944468511401040792485913),(1501,92919739514929),(1503,2211045120615058287353740191547438),(1506,981897982156210240),(1507,9445773422609351172268),(1508,210015244501051),(1509,12988048212902223208473),(1510,1396149973036711961),(1511,1148555359436914881),(1512,15237433991081979469849),(1513,10939777145),(1514,1261055728781828104),(1515,140203236532443),(1516,1261037034668236822),(1517,208913383825467),(1518,1720444884831576111),(1520,9445881502405955821775),(1522,11252991316006586122306),(1523,1396146124343336982),(1525,1711437683899146269),(1526,123709756448921),(1528,10551960975468025610262),(1531,115465402853049207104331808),(1532,1441221704109482016),(1533,108312969494662),(1534,175926223003680),(1535,10551758312384275628054),(1536,1148555359436914878),(1537,3209972179399069605907),(1538,193520556818449),(1539,140203236311206),(1540,3456759802610970293228846808983953707041439748),(1541,1720444882952626235),(1542,1022576859608056048777880059908),(1543,56826646987983072070380302455355416580),(1545,73752740119740881652908180),(1546,4095636594410358423596),(1547,1878051625705553965),(1548,119305065381912),(1551,1148548762098712766),(1552,1116978477548445757),(1553,614085362838499057492575682680),(1554,122060220711062),(1555,19647332235236435579551764),(1556,19647332235236435579535368),(1558,1148539963723579554),(1559,1013428677173059744),(1561,38387896201692564689485856),(1562,1335320),(1563,604182447060917302500623851653),(1565,9003038047446651535492),(1567,127006881996969),(1568,67103352950441142543122578),(1569,3813571725788089097428966604677465285943738412),(1570,572010485164507168),(1571,572010483352510493),(1572,119859586490514),(1574,138004683088038),(1576,119688342092277903713206338),(1577,262463237744553761983627837444),(1578,9408965495159814340742),(1579,15532302638996890222600),(1580,1585320401457127453),(1581,106115355779234),(1586,29318849472630556088049689),(1587,1071983717189468310),(1588,1071983720276615337),(1589,136904298913985),(1590,66498484090639526938181777),(1591,6494015113553259995281),(1592,761198506106298407),(1593,544988887534764064),(1594,1724914395572043808),(1595,130307430326404),(1596,1008926177124515936),(1597,11437445232199360462895),(1598,262470492037476332790507159556),(1599,9445602264933595324561),(1600,767599900499239686596781842456),(1601,193520556695584),(1602,7121294493398921978018),(1603,252559717614778690169397624836),(1604,12986944727637142274071),(1606,1711434935858372661),(1607,4949465081598428824118705165451415),(1609,1153058408234393753),(1611,1585320401456799761),(1612,9002857884217955819673),(1613,7969961814378463568020),(1614,4686022490505305563183),(1615,1148544911525945506),(1616,1153047412648550576),(1617,29319919527919614859411478),(1618,871587168318274488559465005088),(1619,31133418946815949248544800),(1620,134706148204710),(1621,8191327264458147291289),(1623,3579091739247731245088),(1624,1860043277261791314),(1626,2040033),(1627,633902377621617324592161013894),(1628,69521204589670402033369222),(1629,6198795139783477764230),(1631,15436415097),(1632,972865490711117959),(1633,29319919527919613383016470),(1634,103366241173657),(1635,999917878961954963),(1636,9408852909568585605265),(1638,1585320400987488321),(1639,129757876101284),(1640,17114800372),(1641,8781713153955353460868),(1642,118761685827734),(1643,99517077823622),(1645,1540287703718486038),(1648,9408879927867479834831),(1649,139649251811423),(1650,9003024538847128731844),(1651,77379554481079565961142425),(1652,235304011939902),(1653,972895730301067399),(1655,436899197472735254),(1656,14020966698481915109408),(1657,1715941281379090457),(1658,69827109437502),(1659,1585320401457250329),(1660,12617964804669589348377),(1662,1031424932129742981),(1663,16712106177),(1665,972895731106570390),(1669,4464404830053214715926),(1670,122060220588185),(1671,1585336894332993561),(1672,544969643463712790),(1673,1126026915805282482),(1674,1441187618577842208),(1675,1387141674270367764),(1676,119687567288493311217205314),(1678,1098999269854691461),(1679,1121517267991543941),(1681,9445746381771072995481),(1682,84629271732816998652125189),(1683,10330613566177009647636),(1684,4685909874124798509078),(1686,1720444884026662999),(1688,77078245444448234050519202),(1689,2398346975799809384470),(1690,9408879934463072927916),(1693,11437373172956055117849),(1694,100617462005910),(1696,1540282755446358041),(1697,1540300897388216345),(1698,972895731106242695),(1699,544971292731154454),(1700,14094456504275717333054),(1701,117661570228361),(1702,103374594981762691779411975),(1703,1396149973036736537),(1704,11843381709105365966910),(1705,1585336894333091919),(1706,118209782268051),(1707,1031427680908943508),(1708,1153061709118496990),(1710,1153061707440578750),(1711,1031423831812767891),(1712,1860038328989442086),(1713,1098997070428741780),(1714,544971292596895776),(1715,122608030015634),(1716,1071986468787331217),(1717,968374537145335961),(1718,1387199398966370354),(1719,1441205211435032624),(1720,1261061223655587857),(1723,972865490711109768),(1724,2150175607069564678944540112306220),(1725,7748194942240954458372908090081324),(1726,9445746396616225063007),(1727,1261021641035620360),(1728,7674714813513627435144),(1729,58337681351883070110957725),(1731,1121522765952377038),(1732,869287647956377735),(1733,69827109330999),(1734,1013416029299212421),(1735,972865490711019653),(1736,1013430876934512785),(1738,103367843486942513972305945),(1739,1396207702229049369),(1740,846844681832268992830538719254),(1742,1540282755446136851),(1743,7896134314484615553175),(1745,118207768846472),(1746,7969961814378463568008),(1748,9445746397715199426717),(1749,1445691218205253670),(1750,972883632921452694),(1751,38387453493357689371549721),(1753,69825498456117),(1754,1860043276791988246),(1756,103374594981762692450541590),(1757,1860039978256965687),(1758,544988887064780855),(1759,140203236565190),(1760,1783483730917580844),(1761,15089733919010300411908),(1762,15503483006),(1763,140203236565158),(1764,9445881521098123124919),(1765,1031445275376517253),(1767,77380661164108104280064160),(1769,77380661164111952570761376),(1770,1099004218327802025),(1771,69519950026403262925840521),(1773,119860593524904),(1774,1711427238203236405),(1775,1387176309222187044),(1776,435612606965043340591911241923478046261254),(1778,1878051626175340580),(1779,28412966742131483441569812),(1780,1040440378325917862),(1781,66497856775238581576958099),(1783,1261055727976554521),(1784,1031427681043259561),(1785,164714279199478351238307587385444461125654),(1787,981897982155915292),(1788,1148555359436939486),(1789,980554900497293907360884473888),(1793,1387144423049437204),(1794,93702598165046504173256710),(1795,115464222261428487545389103),(1797,9372044968370992496788),(1800,428359293447726618612752400430),(1801,127008761045158),(1802,1130507972356915350),(1803,9150337241971252297848),(1804,1116971880478351369),(1805,7121298999746992775313),(1806,262470492037476332790977019913),(1807,6678505071188846551193),(1809,262474421489161483201370275844),(1812,14093884496541143916583),(1813,9408956494009484279928),(1816,1261055728781828116),(1817,125908712800453),(1818,9408915964910768808070),(1819,232759023736076107084845989908),(1820,71946493676246669305866396131615981574),(1823,9372062948129247862837),(1824,262463238002884740209696759812),(1825,131406002446473),(1829,73752592509722105521815576),(1831,1116976278525190177),(1834,58488181990141856815126896510853546016),(1835,1751958533525987372),(1836,9150648017835143397476),(1837,14020966714974589665325),(1838,12953395363),(1839,126459139391609),(1840,18135842811238431282331656),(1841,1950106470964240409),(1842,210015244501039),(1843,8264843959344669401113),(1844,544983388029919252),(1845,2150158270771006118239079124811820),(1846,10367493555622657843225),(1847,100617462030469),(1848,136354743648359),(1849,136354878750840),(1850,10330469431197724491796),(1851,702645111263600673),(1853,1117016417478754424),(1854,15302197369),(1855,1396207699544776759),(1856,124807321936022),(1857,9408879932815751585954),(1858,1144040764491153529),(1860,9002826355171669549209),(1861,1035953268822319128),(1862,126459139350649),(1863,15436906617),(1865,762601289780547599211818008582),(1866,63477776521383864298703544457057632288),(1867,12282257558),(1868,8117414157133615865989),(1869,824242854582845526),(1870,84633957822841707158511636),(1874,125358352932996),(1875,1387141674538803220),(1876,124830114095224165166227543),(1877,1720480622047125591),(1878,15369412741),(1879,423386195876323335),(1881,1261043631469543441),(1882,75566055071188231870718099),(1884,1540300897656692758),(1885,8264902537481343279200),(1886,8523265057398753345686),(1887,18135916674775919785852948),(1888,262474118261451783627883208710),(1889,1860043277261791287),(1890,864796144299327655),(1891,139650796011693),(1892,208923115118652),(1893,26296350433634148407255060),(1894,1261023840260243473),(1895,1261055728781828113),(1896,6641530511650326749316),(1897,1035951066040688711),(1899,3468379734762796032020),(1900,12618969118932505993271),(1901,1013430327178879111),(1904,6936816843472422781061918690951172),(1905,990907379897245849),(1906,421970241705587918949327415115770514030598),(1907,1121520016367845533),(1908,15089733919008555704326),(1910,1932159145617375264),(1911,125357211459648),(1912,125354795540508),(1913,126456723087424),(1914,139653412798585),(1916,126454038732824),(1918,1261023840260243464),(1919,1261055726365909000),(1920,381133864561177878004133271037390616674310),(1921,1033125767164584837124),(1922,126454307168284),(1923,3910970979345934680080),(1925,1697924136976261173),(1926,140203236565127),(1928,123709958054086),(1929,16711950551),(1930,572023676820955181),(1931,118761014583444),(1932,572004985794428953),(1933,9408852906269715611783),(1934,123314344747336098625716290),(1935,314473646274561299195126587417),(1936,67103352950414751847989380),(1939,4686022485558174384160),(1941,126457864577158),(1942,1585320401323032655),(1943,1026900988382969959),(1944,106114214838436),(1947,140202833797270),(1948,19647332235249081842401300),(1949,7748515315999771992157),(1950,9224471039422762508469),(1951,1035908187637710949),(1953,1144050652847726647),(1954,7896021699202881994838),(1955,8449478080004202217634),(1956,7895967656007152246870),(1957,1396185707164614681),(1958,1720444883154165807),(1960,4685909891719199383577),(1963,69825498677313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722622 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f42668e331cf9 0x225c443854509f6 0xbfc4b6419d9bb6 0x125c56b823783fe) (w 0x1ee4031898d0b12 0x77408c865f0a42 0x15d46ed819d0ffa 0x207404985490aee)) (q (w 0x322049c897110e 0x1454049419d9e76 0x3b0c12340939112 0xeec434888310ee) (w 0x137c52d833b0c5e 0x258c6a684db0dd6 0x1eec3a38555025a 0x1ec44a087b31296))) (q (q (w 0x221c32f87b9131a 0x24e049887b112e 0x21cc123c2e7197d 0xcee44b88871076) (w 0x322273c31713bd 0x19142684515975e 0x24c19d44d18c76 0x3940a940939112)) (q (w 0x15cc347433b80d6 0x20fa298c5990b36 0x91c6e3825b059a 0x13dc123ccbf1cfa) (w 0x21f444b88871076 0x16522ccc8890126 0x12943478ddb0ada 0x32fa298c8450a62)))) (q (q (q (w 0x21f444485cf97ae 0x191644b88870126 0x221c444883b048d 0x181c1424247912e) (w 0x13b461682f7197e 0x191412385710972 0x225c443883b0b32 0x2224049887d0d6a)) (q (w 0x91e57688728127 0x3d344348c0b1395 0x220c43b887b1586 0x26343d889670d16) (w 0x1a0428782a10f72 0x221c32f87b31296 0x13b6049866d112e 0x166665f83611cf9))) (q (q (w 0x2a5c05880551e55 0x1fe2058c0d10116 0x2fc404f40d18ab6 0x19c24a811702a2) (w 0x14343d5409f80d6 0x1bae0ea85648c8b 0x13ec09b84f1197d 0x22ec413887b0972)) (q (w 0x13c644b8887138e 0x3240848437184d 0xefc06c811904d6 0xdfc2b147ab87b6) (w 0x3643d587fd138e 0x75451d87fc8ac7 0x3222b1c56303b6 0x207426a87ab9626))))) (q (q (q (q (w 0x1eec43d81d10e8e 0x147c32f881b02a2 0x1ff4576811910fa 0x21d444b84f1110e) (w 0x13c61df80d90ac6 0x3cda28fc3ab111d 0xdfc4c2887b026e 0x222406c89c71176)) (q (w 0x158e278809310ea 0x1ff428f86ad110d 0x222444188770ac6 0x158e278809310ea) (w 0xdfc3fcc1090191 0x309a41cc875086e 0x78c1d580d90232 0x20e443a856310fa))) (q (q (w 0x271a41fc4f10126 0xf7c3fe87511532 0x21f40f18839107e 0x24c43a83ab0ac6) (w 0x376a278c0d909e2 0x32ea2b1c43d1a06 0x59c0b68cc10266 0x1c0c43f483f840a)) (q (w 0x36cc43a488f91c6 0x238e4478889112e 0x31c21b85450429 0x156c49887d70eb2) (w 0x15f441d857b0766 0x223c44484470886 0x238c06481430ffa 0x21d210ac89710ea)))) (q (q (q (w 0x38c2447c8971eae 0x225c43a87530dea 0x154448048e390f6 0x1bec2fe89cb0f1e) (w 0x4841d185a907a6 0xe8415c814510e6 0x14cc47183df07ca 0x335c3fe881d1cee)) (q (w 0x36441c89c70212 0x225c43a888310ee 0x17020a2c0c910f6 0x225c43a81f510ee) (w 0x31c38188888b53 0xcbc590836f047a 0x16a4439830f0b8a 0x51406486531202))) (q (q (w 0x225c43a814908aa 0x1714439423d90f6 0x16a644b810f0242 0x1bec4a088630f99) (w 0x220c11e878f0f0a 0x11540a285a919de 0x3c44086530192 0x21ec44b887503ea)) (q (w 0x8f610a887b0aaa 0x1f363fe85071615 0x32211ec0c9047a 0x217470e48e38f9a) (w 0x16a4677815516a2 0x250437a88e303ea 0x51411e874f0ea6 0x21d444188770192)))))) (q (q (q (q (q (w 0x85443d8455112e 0x8f6329800f1102 0x134c428c40f10a1 0x24fe26e88e38962) (w 0x27a443f840f09d1 0x2ad473086f3044e 0x1da4459849501ca 0x115444188770882)) (q (w 0x238c49444e986fe 0x7d4329893f09d2 0x21742a2889710ea 0x2dba43fc00f1102) (w 0x125455a48e38a52 0x11043b488b31253 0xfae2a883ea9167 0xfac3b488b3024d))) (q (q (w 0x1f2c3e486fb131a 0x220c43b885d10fe 0x7d420d88e308aa 0x3c440889710ea) (w 0x544545815490bb 0x21fc08a84e890ff 0x1bec4a5878507d6 0x21743be87751282)) (q (w 0x220c43b841b11c6 0x7d4007888108aa 0x1b1a274c89710ea 0x47c08a8d190046) (w 0x5440ab89011422 0x10ac37987870e0a 0x8e29980e30da6 0x18dc18382b91885)))) (q (q (q (w 0x247c29488f507ca 0x1b4c4a08757063e 0x1bcc37886f913d2 0x26a442ec1f506fe) (w 0x8c40e84e901b2 0x2204441887703ea 0x21d41bf8455001e 0xa641ac44e9912e)) (q (w 0x65c15c854b0aa2 0xf7c1f28c591422 0x10ac3a887870e0a 0xa661bf85330da6) (w 0xd662a288510999 0x21dc14c881d01fa 0x3c44084551106 0x1ff4283889710ea))) (q (q (w 0xdfc523485189d2 0x19ca43fc89710ea 0x21fc711866f0a96 0x220c29980df01ce) (w 0x225c43a800f1102 0x152c1ac881c8a97 0x3c440845501b2 0x214427487fd0a0e)) (q (w 0x21d411e81e310f6 0x32210ac215112e 0x116c0cc40fb81f6 0x10ac3c387050b16) (w 0x7bc14c823d8da6 0x20e407e881d0a66 0x21d44418877138e 0x222214cc0d9112e))))) (q (q (q (q (w 0x340c6ed85751b66 0x12e445d80d3026e 0xa6443d8501138e 0xa6610a889710ea) (w 0x31c1d9855b0255 0x4ae44b883910ea 0x151c4d585751b0d 0x4f43b381071a3e)) (q (w 0x12e42be800f018a 0x4ac44484f110e6 0x158c14c82150ffa 0x85425c812b1112) (w 0x322095c2990ffa 0x38dc1d08359925a 0x13c42aa8c2710e6 0x21ec43a81f50236))) (q (q (w 0x10ae44b80d91072 0x7d4299823d0045 0x162c22d81448047 0x21dc29980230332) (w 0x21ec43a81f51106 0x1c0444b80d91072 0x8e37d878f0de6 0x1bcc42e852f0da5)) (q (w 0x424011881c828b 0x220c43b81450192 0x21ec43a800f1102 0x8e44b80d91072) (w 0x8c0a8810f0855 0x225c43a81f501b2 0x8c27c812a8047 0x2e2a011c2990ffa)))) (q (q (q (w 0x1aac32a830f15a2 0x112c2ba83348213 0x84c293888e8257 0x84e54688890046) (w 0x262a11ec3130191 0xdfc0f18299995e 0x16a43e643138a92 0x220420d86530ca2)) (q (w 0x78c19ac0c9001e 0x21d4293841b0626 0x84c43d8023112e 0xc4e2a4800f1102) (w 0x141c660874d02d9 0x20ec0e781f50ffa 0x324329889710ea 0x1c3c04f8aee8857))) (q (q (w 0x1df437187590df6 0x137c22087690946 0x2d4429786dd1272 0x16a467783350836) (w 0x32421587c30ffa 0x225c43a888310ee 0x194c2a4800f1102 0x46c5458e36813f)) (q (w 0x2a2c49c43359276 0x21740ab442b9c6e 0x103421d44e983ea 0x10363c485d30ebe) (w 0x238c14c852f0669 0x141c3fe841b03ea 0x3c440888310ee 0x225c43a837f0a92))))))) (q (q (q (q (q (q (w 0x14bc711842a866b 0x328c06e80e50857 0x7d408d8cef1c6e 0x3c440888310ee) (w 0x225c43a837f0a92 0x19c42cf89da89e3 0xc7414a89cb0452 0x1bbc38c80e90612)) (q (w 0x1d2c43943098882 0x840158767149a 0x220444188770612 0x225c43a837f001e) (w 0x39ac18f43098ffa 0xae418484f9923e 0x1d6436d83df07ca 0x14cc297877d0eea))) (q (q (w 0x21dc6778ca309b6 0x225c43a837f1106 0xf9415c84f88613 0x32c439a44f987be) (w 0x2204441887709f2 0x21ec44b8875001e 0x194c26784b10a92 0x2204658874e89f3)) (q (w 0x194c26784b1001e 0x19bc2948a868a03 0x21ec28084f88ac7 0x225c43a837f0ac6) (w 0x1cdc22b44f98a92 0xdfc2a484f90a5e 0x329a27cc89710ea 0x140600788810a5e)))) (q (q (q (w 0x1d9c3a5812d10e5 0x152c37780e90042 0x13e405f85010882 0x220c43b83090ac6) (w 0x225c43a837f0a92 0x13c43fe84730c9a 0x194c26784b1097a 0x12ec6ed81e310f6)) (q (w 0xc4c04f8335099e 0x85444b88750ca6 0x86109887b0046 0x78c32884211485) (w 0x424444409f8aaa 0xc3c197836f1e32 0x27c29985c110e6 0x19543e187fd0b52))) (q (q (w 0x220441d88770192 0x225c43a81e3001e 0x220c43b842a813f 0x3742b1800f1102) (w 0x21d41bf8e3701ca 0x32bc59d4109912e 0xdfc0f1811b0212 0x42644b88750aaa)) (q (w 0x42410ac7c30ff9 0x84c43d8021013e 0x195c0ca40218046 0x141408081928047) (w 0x323414a8dde813f 0x4261bd886d07ca 0x64e6fb83831789 0x3220cac3990191))))) (q (q (q (q (w 0xcb406442138456 0xc2619880c88457 0x322189c32f0191 0xe4c064432d871a) (w 0x40e08180c8865f 0x322198c3330191 0xc6c086432b8656 0x3be07780c8821b)) (q (w 0x32207bc0f70191 0x42c06440ff81fe 0xcce32a80c88217 0x32219ac65b0191) (w 0x8c4064438d8cb2 0xc3e18780c88463 0x3221c9c31b073d 0xe4406443118622))) (q (q (w 0x8ce11980c88723 0x32211fc31b047d 0x2b2406443999562 0x10865b180c8873f) (w 0x322215cb530191 0x2b4406444b196ba 0x13e658680c889e3 0x322280cb590191)) (q (w 0xc6c5be454b96b6 0x16a66af80c88b3f 0x32213dc27b0191 0x206406445a18b42) (w 0x19366ab80c88b83 0x3220d1c1a30191 0x229406446559926 0xd0e1a180c88cb3)))) (q (q (q (w 0x32210bc2170191 0x3264064465b9082 0x18603080c88dc7 0x322377ca510191) (w 0x39bc06447019436 0xf561ea80c88e0b 0x32238cccfd0191 0x3214064474b9c16)) (q (w 0x1f366f880c88e9b 0x32240ccdcf0191 0x387c064483996be 0x214666280c89083) (w 0x322167c2cf0191 0xc6c768485d9d5a 0x50e0a180c890db 0x32243fcf3d0191))) (q (q (w 0x274c064488f9dc6 0x22ce18d8986914b 0x186a079c0f30191 0x1714064461b8636) (w 0x22ee18d8a668b8b 0x32248fca330191 0xc6c00a47238e46 0xc6e5b580c8802b)) (q (w 0x322065c0cb0191 0x34f4064492d97da 0x25667a380c8927f 0x322180c3010191) (w 0xe6c064496d945e 0x26167a280c88737 0x3220afc15f0191 0x213406449879d12)))))) (q (q (q (q (q (w 0x114622880c8909b 0x3220acc1590191 0x228406441418282 0x32619380c89143) (w 0x1b8201ec03d0cbd 0x17544784327825a 0x26a62eb88ee8dc3 0x23ba2e1c06d0b85)) (q (w 0x175c478887b11be 0x199246fc8530baa 0x80c3f588290232 0x199646f88a90416) (w 0xc2c22e8bbf11dd 0x1a144ac85690ac2 0x2bfc5298933179a 0xf2c16688f90cda))) (q (q (w 0x252c4b38893056a 0x1ecc3d887470db6 0xe841b7865f0f76 0x23cc33283f507ee) (w 0x22a435e88cd10a6 0x23e2166c2fb11be 0x152444a89671262 0x30bc44f83a10f62)) (q (w 0x8242828a0b0cbe 0xb34404430b8d7a 0x197a166c87b0616 0x1602185c5330a2e) (w 0x2634185855108ea 0x197c28787b90bc2 0xe1c19b80030a66 0x19e4188864e8617)))) (q (q (q (w 0xc441c8833088eb 0x146628c81828a2f 0x1f122c0c5050e39 0x2faa231c51308c6) (w 0x19ca332c533129a 0x252c403471d8c5e 0x2bc440a47eb93d2 0x1b4c3d948079242)) (q (w 0x227e3368d7a9127 0x265c0db82731829 0x1b6c33684df12c6 0x25043d9894b0f76) (w 0x24ce32f87b112ce 0x253633b85750d41 0x22124acc67d0cbd 0x29f446449638afa))) (q (q (w 0x258c46588a3001e 0x9440528eee92c7 0x3c4648f1112c6 0x175c4e188c0814b) (w 0x15ac4b1c00f1192 0x26ae25c84f7055a 0x270e29f85391789 0x270c1cd80a510e9)) (q (w 0x13dc15689ab01a6 0x1adc32a40a58972 0x19562e989148737 0xa0c1cb81870369) (w 0xf2435983f4830f 0x9c46eb8268836b 0x38e41bd8ae29357 0x6824e1c6db1d26))))) (q (q (q (q (w 0x17ca4e3c30506fa 0xdfc3428c8d08ba 0x274e5fb89ca8be7 0xc224efc6b3172d) (w 0x174c4784a0b8606 0x36ac4924a11801e 0x286e3e188f69433 0x374a508ca1111ed)) (q (w 0x28be429887b0d66 0xaac43d88d31355 0x28bc1f483e70562 0x286c19b8b650796) (w 0xf9e43d88f916ae 0x26ba517c64d10f5 0xc0c1d5833918e2 0x1f34039822b1152))) (q (q (w 0x1eec3a3838d0466 0x7544c28a1b0cbe 0x21ec51780fb1052 0x34432f422b86de) (w 0x28be07d816c8673 0x7540b180fb1051 0x25cc50d4a33839e 0x196c7a48a330456)) (q (w 0x196c7a482331776 0x26141a181468457 0x196c7a4822b166a 0x19ea115c87b0466) (w 0x2234119865b137a 0x8ac45e885310f6 0xd0e4eb8aa08457 0xf9a32dc8df1435)))) (q (q (q (w 0x1dca33dc8a90d16 0x234c3b9c4970bd6 0x57c17d86b3103e 0x26162e888ee911b) (w 0x1acc31287730c55 0x7ec41489f5039e 0x1dce45e815f05f6 0x88c4eb836f083d)) (q (w 0x1acc52089ab16ca 0x22a450d815f05f6 0x73c0fd8829111a 0x1dcc30789850cf6) (w 0x20a443d888d11e2 0x19ec0e789f503f6 0x57e45e8a1b0cb6 0x329220fc6070dc1))) (q (q (w 0x23b43dc8b65131a 0xb3432f85f7092e 0x73c17d86250c56 0x26a442986b31032) (w 0x18ac24b8cf68cb7 0x26340c286a70a92 0x197c3dd87b90e8e 0xb34476865b060a)) (q (w 0x22f435982fb083e 0x21ec0af88091152 0x20cc47b415f91be 0x15440d2415f82be) (w 0x21f421b881d0b0a 0x14cc369418590f6 0x199c47b41a5870e 0x1f1c534441f8cae)))))))) (q (q (q (q (q (q (q (w 0x12f425d835e8cb7 0x12ee02e898086bf 0xe844f88d490069 0x1dce07b83088cf7) (w 0x259c4a08553132d 0x252c4c681849033 0x1eec3d987b90eb2 0x21dc01088870cbe)) (q (w 0x21f443a881d03de 0x6162be81890a66 0xa6c341862f1a81 0x214c5fe872890a7) (w 0xf7c75782b901c2 0x220c0f38b170706 0x1eec37d875910ee 0x250443187b31296))) (q (q (w 0x3bfa070c65f0f62 0x82c1fa472995ae 0x24c41d0872905fe 0x38443a80930d7a) (w 0x1eec37d890110fa 0x1ee44c687b112ce 0x16ec49940e18cbe 0xc54489825d021e)) (q (w 0xfd42cf82f718b6 0x2f244398839168a 0x20ec10486bd1666 0x399440e80e10ffa) (w 0x21d404989310742 0x97632f87b112ce 0x13b41c485d504c1 0x21f42998d530a1e)))) (q (q (q (w 0x21d4049866d04ba 0x259c26b881d1106 0x197c3dc898d0f62 0x27424d80ac84bb) (w 0xbde2e78dda84c3 0x14b4288449b88aa 0x272c0b984b30cde 0x1a403f82610936)) (q (w 0x2ff43928d5d024a 0x1f8415c82df0742 0x73c103897307be 0x163c44486b10a62) (w 0xe0c62c887d12f2 0x263407087fd04ba 0x1ee43ac86e71282 0x220c32f87bb0f62))) (q (q (w 0x376a034c81d10ee 0x32fc73e85990046 0x15842b4853680ff 0x133c0628f2081c3) (w 0xe476d856b1a3a 0x166403f86570d1e 0x13dc25c883b1cfa 0x5ce08d8ecc818b)) (q (w 0x222212ec6b11ab9 0x1ec44b38eab0432 0x1504062887b0cbe 0x80c35e873084c3) (w 0x1a2130c54104c2 0x31443d86bd1afa 0xecc16d8baa8937 0x21d421b81d5136a))))) (q (q (q (q (w 0x129410c88890936 0x98440e80c510f6 0x19ac6fc88888937 0x252c21b850f14e2) (w 0x24a259c65f0f66 0x1a42a484b30ace 0x98424d8527197e 0x21ca130c0c510f6)) (q (w 0x159c40d806914ee 0x31443d883b0126 0x21d44ec865e8937 0x31443d866d0936) (w 0x98425482f68967 0x1f8217bc4b31112 0x7f410087fd1d9e 0xbdc2c8854900d2))) (q (q (w 0x21ec32f87bb0df6 0x21d4130868f018a 0x222435885310936 0x12fc35342618966) (w 0x152422f88890d62 0x79c1ef83a100d2 0x14143fe881d086e 0x98432f87bb0eb2)) (q (w 0x1a643a80c510f6 0x21d4062858f10f5 0x267c54482c885ef 0x122c241825d1992) (w 0x1ac46df89c90c0e 0x32fc73e82f71112 0x1a60348541018a 0xb261c481d11e01)))) (q (q (q (w 0x2cdc1c2833b18a5 0x71420e82c9103a 0x21cc1e083b9096a 0x2e3c08d8d430ace) (w 0x1ff443b88831666 0x25043dd86fb0a0a 0x98432f87b112ce 0x1a404980c510f6)) (q (w 0x71420c89768593 0x2b7c55185670782 0x1a1422e8b8f0abe 0x24c1648a530cda) (w 0x252c3d8894112ce 0x14143fe865f0f66 0x984034888310ee 0x25da034c0c510f6))) (q (q (w 0x21dc441841b0abe 0x21a47a68d2d1282 0x154c33687b31296 0x259c0db87b9131a) (w 0x1a443e865f0f62 0x197c3d88941127a 0xfaa062c06910fa 0x7d432f87b9131a)) (q (w 0x21f4062809310ea 0x11c367426180d2 0x46c26f802502aa 0x161422b85290882) (w 0x1bec43b888310c6 0x26343d889410f76 0x21d40fa865f0f72 0x1a443e80c50126)))))) (q (q (q (q (q (w 0x1a443e855504c2 0x21e40688888808f 0xcd427888771106 0x1a443e865f0206) (w 0x11c3fe830f1076 0x1c6472f40c590e6 0x17045a380c51736 0x19ec1ed8185103a)) (q (w 0x40c19a830f09e2 0x11c3fe887312da 0x21f432f87b112ce 0x31641d84d700d2) (w 0x2cdc3368a211039 0xdbc06288750126 0x252c439830f10a2 0x1a443e865f0f66))) (q (q (w 0x24a062c0470ffa 0x1ec44b388751292 0x314034887d0cbe 0x98625186ba81a3) (w 0x1ec40628dbb01a1 0x316034887d0cbe 0x3464e5849d05c5 0x2ff472b82b90e5a)) (q (w 0x35941ef84570ac6 0xdfc0f18ccd0212 0x9546c142c98aaa 0x17544408b3d05fe) (w 0x301443983a10fc2 0x24c0fd8949171e 0x20742aa82c910ea 0x1d6443b883b1106)))) (q (q (q (w 0x1ecc4a587bb0db6 0x26343d889671282 0x1a443e865f0f72 0x11e06280470ffa) (w 0x11c0c28beb0125 0x197c3d9894b018a 0x11e034887d09ae 0x15242f680d10b0d)) (q (w 0x1c543968d0d0452 0xebc6e08e5710e6 0x263400483e5124a 0x220c3dd87b90eb2) (w 0x14cc023887b10ee 0x197c034887d03de 0x6946f28c1701ce 0xdb43fe853306fe))) (q (q (w 0x19bc4ce806910fa 0x37741bc86850c62 0xdfc034887d0a66 0x39f2062c09310ea) (w 0x376c6b180d18cae 0x21cc65585770aea 0x3f40f183df0756 0x12e4034887d09f6)) (q (w 0xe2a0c2c04710f6 0xdfc646850f1906 0xae439581f50e7a 0x22042e88228834b) (w 0x1e5c18f8c0101ca 0x1c540d286310cd6 0x220c39e87250a92 0xae41d0888910ee))))) (q (q (q (q (w 0x42447a837f07ca 0x24c43a887d03ea 0x6945fe8874834b 0x26340c287fd03ea) (w 0x197c3dd87b90eb2 0x31440e899d13d2 0x2224049887506fe 0x274a062c06910fa)) (q (w 0x14bc294829b17f2 0x32340fa8e0712e6 0x1d64336837f14e2 0x26343d889670f76) (w 0x71a0c2c65f0f72 0x110439581a58782 0x26343368bf70a5e 0x197c3d889670f72))) (q (q (w 0x956441852910ee 0x2e4c07280dd098d 0x14bc294876904aa 0x1eec36d86fb0a1e) (w 0x19b45fb888310ee 0x1ee44c6806910fa 0x31432f87b112ce 0x1ec44b381a484ab)) (q (w 0x21dc44189cb0cbe 0x1a443e866d17ee 0x1ec44b387b9131a 0x16120d2c3850cbe) (w 0x2622164c54d0a52 0xb240d2852f093e 0x197c3dc898d04aa 0x774034887d018a)))) (q (q (q (w 0x2f220d2c06910fa 0x1ec44b382558ab6 0x694034887d018a 0x34426741a58cbe) (w 0x207407e84b90a4e 0x11c43d87fd09f6 0x1a443e80c517d6 0x252443940d1834a)) (q (w 0xdfc43a81fb1936 0x13ec07e80d10d0a 0x1ec44b381a50ffa 0x19b4023887b0cbe) (w 0x21f40628beb103a 0x104c73e40c580d2 0x12c409b81330ece 0x376c681804710f6))) (q (q (w 0x40c27d8d63035a 0xcd4023887b0972 0x43c69940d1818a 0x18c468684ef10e6) (w 0x10dc60986850a26 0x85c43a80d1103a 0xcd427d89bb0206 0x12e4034887d018a)) (q (w 0x2622068c04710f6 0x20fc3f083570946 0x40c4dd80d112de 0x12e4034887d09f6) (w 0x31419a804710f6 0x1a2c671890081a3 0x24c32f87b9131a 0xb262a28c6c834b))))))) (q (q (q (q (q (q (w 0x69440e8b37048d 0x314034887d0126 0x21ea049c0d10ffa 0x32fa03fc04700fe) (w 0x69600684150196 0x16940ca89f11801 0x113c5fd8dcb0656 0x15d475a887f034a)) (q (w 0x20ec22584470cee 0x9ec3fc83350972 0x31403f804710f6 0xce4444851f10e6) (w 0x3443fe809310ea 0x220c43b806910fa 0x11c29e807e808f 0x21c423b8c58808f))) (q (q (w 0x1eec3dc8759131a 0x1a14337865f1312 0x11c40e84370a66 0x1ff4049887503ea) (w 0x1a443e887701a2 0x2bac44340478f8e 0x212c1eb4069808e 0x21ec44b88750ca6)) (q (w 0x221c281857d00d2 0x4b44e34069808e 0x1a410a407f8756 0x31d2034c047110e) (w 0x21f2049cb870766 0x11c44380690042 0x11e14a8a4c8043 0x2272034c3bf19e9)))) (q (q (q (w 0x3163ce876308fe 0x12e52b804b09a9 0x1912068c3ad0011 0xfba0cac47706fe) (w 0xb9401041a59d8e 0x91e66d88f6842b 0x23da172c56b0f89 0x8c419542f7859a)) (q (w 0xee60258ae286f3 0xc1400280bf1dc9 0xc1828de0800b 0x75403f40bf866e) (w 0xed61da896480ff 0x250c4b38e2914ad 0x175c40643bd877a 0xf5e77c80cb0783))) (q (q (w 0x2c52117c22f0041 0xf0440a402f805e 0x10de2e9880e883b 0x112e406841d001e) (w 0x168c32b8dd50041 0x126e77c881488ff 0x203c2d585d51029 0x1fec1e3844b08fe)) (q (w 0x16ec4ac80ca8897 0x175c4068ef9014e 0x127622588030742 0x82259caf70d09) (w 0x2e9c01044b58f9a 0x127440b8ef90782 0x1cf46418d78893b 0x9461288020897f))))) (q (q (q (q (w 0x131e2b88e830041 0x172a276c3ad0cf9 0x29d2288c5c91c6a 0x1ec01041ed83da) (w 0x14de63480208a63 0x2762b4809d0391 0x252c3dd87590f45 0x15363dc898d0f66)) (q (w 0x240a030c0610041 0x8c401045618bae 0x9c613880208463 0x1daa1bcc3790041) (w 0x175c3c1802101e6 0x16a447d40f38baa 0x161e07785d70042 0x82109c2130041))) (q (q (w 0x94c010407380e6 0x1666119802084a7 0x16a631e864b0625 0xbb635e82ed07ed) (w 0x3bc2d5c23d0611 0x19162eb876a8b9f 0x19ae099813711cd 0x82133c2670041)) (q (w 0x814037466f849a 0xde607f837880df 0xc4a136c26d0041 0x27ca33dc63b0c8e) (w 0x19b445a88350a66 0xfc418888508d1f 0xcac03082090d7a 0xfd416a8aa487e3)))) (q (q (q (w 0x86c11982651116 0x24dc4454233865e 0x8240b682331cba 0x14141f880210d7a) (w 0x1d34010406180c2 0x9961d08bb68467 0x8ea16ac5d51205 0x40c030423b861e)) (q (w 0x2ec24480a280c3 0x81414082f505d6 0x12a467342eb80ea 0x12cc68b42f58a86) (w 0x16021f8c9e91296 0x14cc344448981fa 0x22ec01044b3870e 0x18432b8d450a87))) (q (q (w 0x150e2a180608b03 0x8435982fb1941 0x150c71984cb08c6 0x1994490843d0106) (w 0x20d42c081cf00c2 0x82448184a31b5a 0x1bc21787f302d6 0x17c2458549026e)) (q (w 0x2482037c13719aa 0x1bc27744639462 0x362465f406f826e 0x1be6a2806f144e) (w 0x272464f84830c55 0x150e3598dbf0c0e 0x15dc3088643179d 0x207c2328c790b03)))))) (q (q (q (q (q (w 0x253442b8c9f11a6 0x119601086070d66 0x96a2b0c00f0ac1 0xf242b088fb1746) (w 0x3c48188570796 0x1143f38c7884b7 0x19dc42b8c9f1632 0x1acc303825b0d46)) (q (w 0x1d1c4a08db884b7 0x4b432f87bb0f62 0x67c0d1456191da 0x13ac22285a902ce) (w 0xf542e4842709c6 0xcfc07d8241180e 0x1bba0cfc60709aa 0xf7c75d84e3039e))) (q (q (w 0x261c1b78aaf187e 0x68e07d863d0b52 0x138c420826302d1 0x68c2e380b30b92) (w 0x1c7a059c85701f6 0x2fc1ee8227056e 0x2cc1bf82bf14ae 0x67c08781230252)) (q (w 0x1eec3ac87470db6 0x2e7432f880b1056 0x234442b88ff0a3e 0x31e41d586070b76) (w 0x15242b085750aee 0x3c481825b117e 0xdbc32682d08167 0x31ba05fc00f1206)))) (q (q (q (w 0x88c3f6824105b6 0x1e5c4538a5707ba 0x1d1c3ac830506fe 0x202c1d5865f0f76) (w 0x67e47f88d10a3e 0x58a05fc0fb017d 0x1fb403d82cf1412 0x2fc1ef81cf03be)) (q (w 0x202c415819f01f6 0x23fc1d5851f173a 0x197c3dd875911a2 0x96c45f800f1206) (w 0x9046cc407b9156 0x4842e385c9082e 0xcfc20b86d8817f 0x2fc60f83a1020a))) (q (q (w 0x1eec3a386070242 0x20aa05fc7b11282 0xdbc1bf83830dc6 0x295a082c64b0c7a) (w 0x1dda0cfc747044a 0xe846038417025a 0x261c08184f88347 0xf740cf81a3049a)) (q (w 0x168c1d088fb020a 0x23fc31e864b183e 0x1ec430385bb11a2 0x2fc40587bb0eb2) (w 0x96c45f80b30cbe 0x1722059c00f1206 0x1eec3a380b31cfe 0x181c03d88ed0cbe))))) (q (q (q (q (w 0x240c12d88bf1156 0x2e9c168407b801e 0x84007890300f6 0x1acc1e283f280f7) (w 0x2fe0158f028167 0x23c2082cd110096 0x1f3c15d419f801e 0x68e0988135003e)) (q (w 0x8960f181db1015 0x89e73b8e671015 0x77c00f80750fb5 0x33040b6813103aa) (w 0x141408181cf02ce 0x3ec282816680eb 0x68a126c1cf00ea 0x52433a824d02b2))) (q (q (w 0x56603a818907b6 0x73c0ac850502d9 0x1e4203ac07501f6 0x78c2f2415983c6) (w 0x78c382887c8347 0x1d409a813102b2 0x9364e7802082b3 0x20ac07d853102c5)) (q (w 0x5640ea81e30346 0xf5c03ac1cf00ea 0xc3c126415983b6 0x1f640fa87ec849b) (w 0x7c40fb880a859f 0xf5603a822483e3 0x56403a8b8d1c9d 0x93c010407587aa)))) (q (q (q (w 0x20d40f3881482b3 0x14144308ec6849f 0x15bc22943d58a72 0x10b427e43d78ad6) (w 0x105414684b90886 0x1e0a146c00f0cc2 0x198447383dd8baa 0x239c42f840287e7)) (q (w 0x149c30c44538cc2 0x1dbc1f9865b0b92 0x17ac33088e7043a 0xf5c5fd84090b66) (w 0x195c201822109ee 0x1ac41fd422188a6 0xfce2eb88e687af 0x8843b58403051a))) (q (q (w 0x1adc30a86228443 0xfcc2018287001e 0x1dac23484610886 0x3cfa143c68b081e) (w 0x110c53d821d180e 0x21bc207876b0442 0x3cc2110c403050e 0x100c10e802117f6)) (q (w 0x8861108414850f 0x1ecc51e894b1d91 0x100c423865f043e 0xa3465a886a851b) (w 0x8861108403050e 0x21bc3568bd311cd 0x100a110c4030442 0x2bac435428790b6))))))))) (q (q (q (q (q (q (q (q (w 0xa1e2018771050e 0x303a146cc350805 0x46c2aa855f004a 0x371479f43fb83ba) (w 0x3c79f44538ed6 0x3aa442144fd8ed6 0x8432f87b10bbe 0x114c27e88e71d1a)) (q (w 0x1e442018287051a 0x3cc43b642218442 0x1ecc4a58a53043e 0x2fec10e80210cbe) (w 0x8842018a3d0bd6 0x2a7c3108268843f 0x28f410f886b0042 0x2fec1108403043a))) (q (q (w 0x8842d38ab6843b 0x21ba10fc403043a 0x87c435821d0e06 0x30d210ec2210806) (w 0xcd4228421f8292 0xa1e2b888948443 0x361a0f8c1f1059d 0x1784459428d801e)) (q (w 0x100e3588596859f 0x2cc20bdc10702f5 0x110c0114451895a 0x32619a80c88047) (w 0x277a11bc4ab046d 0x182c12b43cb8796 0x114e74b879284af 0x345227ec5db0ec5)))) (q (q (q (w 0x34175453983b6 0x1586320861a85d7 0x1e722cbc5dd12ed 0xeb44c145db8bb6) (w 0x17961bf87ea8bbf 0x502178c84705e1 0xd8c33d41418972 0xd8e323863b09e2)) (q (w 0x82177c2ef0041 0x8b401042f385e6 0xbe617c8020845b 0x8217dc2fb0041) (w 0xba401042fd85fa 0x1e603c802085d3 0x8203bc0770041 0x924010407180e2))) (q (q (w 0x92e12580208493 0x8211ac2350041 0x9a4010426384c6 0x86137802084d3) (w 0xf7a0a2c37f0289 0x2eca137c9af1be6 0x16642db46118a52 0x2af44e04615871a)) (q (w 0xbec01046198a4e 0xa36224828c8c37 0x9442ff80690efd 0x36fc2e585c70ede) (w 0x1a620283dd0812 0x198414687030af5 0xa364738449089e 0xa322bdc2510b95))))) (q (q (q (q (w 0x195c2db406980d2 0xc442e08546851b 0x172e28282bf111e 0x8742e582bf0855) (w 0x113c22284070446 0x196a215c21b0522 0x36fc2f5876f0c32 0x18411f86570bce)) (q (w 0x102410e842b0eda 0x113c20284070446 0x1912215c21b0892 0x19bc21545cb845e) (w 0x3c2a215c3dd0b96 0x172e3cb865f0c62 0x10ac3bf825107b9 0x186638584928857))) (q (q (w 0x101c10e842b11ce 0x10ae10d844f088a 0x17040ce81931389 0x1114203821d061e) (w 0x64e10d8449089e 0x1da406c849509d1 0x149c297860109a6 0xdfc60189c5098a)) (q (w 0x13160fa841b11c6 0xc3c0c982890c9d 0x3d440fa877f098a 0x2e843b6876f0ee2) (w 0x1ae43558aeb0f06 0xfe400786530926 0x88c204821d0eca 0x11242278445080e)))) (q (q (q (w 0x37920c9c7910436 0x197c26587b30a4e 0x191403486570a16 0xdfc2038223043a) (w 0x1daa144c21b11ce 0x2dfc1a444938c2a 0x188e1ae8392898b 0x82435e83f707ea)) (q (w 0x14cc0f6464d8576 0x1f1c34441ed870e 0xfb462481aa8c9f 0x134c293864f06de) (w 0x7b400f80fd03f6 0x25432687910946 0xbec01085310f52 0x101c22785cb0eda))) (q (q (w 0x10ac11785eb0bea 0xa342d8821b0446 0x256204821d0cae 0x19120d5c527161d) (w 0x175c2494095812a 0x2540f6c409043a 0x101c10e8618812b 0x239c61a844f088a)) (q (w 0x25a204ac149012a 0x10142e3442b8706 0x1dbc20486071b8a 0x11161bf877a880b) (w 0xfca227c4951bf5 0x86c03443f395d6 0x8741f9876b051a 0x1ed40c240698812)))))) (q (q (q (q (q (w 0x195c32241858cbe 0xd7c77384cb11ce 0x15041018c2f0e62 0x38da1f9c6bd043a) (w 0x1a43b8811b03a2 0x2543c680e30a92 0xfce1f9801f070e 0x2b043b78bcf07b9)) (q (w 0x24bc1c3852711ce 0x43400f84cd09a2 0x87435e83f31522 0x224c32f43dd812a) (w 0x2d0c47343f386fe 0x1334071852707e6 0x1e3410e810d003e 0x4361ee876d012a))) (q (q (w 0x3645a18e6911cd 0x1db40868541099a 0x2543c6821d07ba 0x1e32086c0690ee2) (w 0x1a43b880951cd2 0xfce17d83f487bb 0x12b422882d70c55 0x76403187a905f6)) (q (w 0x1eec37d815102a6 0x1db435e811b0cbe 0x239c034877107ba 0x2543c6810d0a06) (w 0x140c32288e687bb 0x86c2db4493821a 0x124c32b84d3080e 0xf7406c8409043a)))) (q (q (q (w 0x197c73187ba8437 0x239c10d8541003e 0x2543c6810d0a06 0x1e32086c0690ee2) (w 0x1ee44c6809501aa 0x1e4403487710cbe 0x774641421b821a 0x25043dd86fb07f6)) (q (w 0x197c3dc898d0f62 0xfe410d83dd8a5e 0x1dc404a878d0eca 0x86e086879100d2) (w 0x106c04a893d0f19 0xfd21fdc00f0f06 0x1ea41d082ff03fe 0x1e143ea8c971262))) (q (q (w 0x7c1fd894114c6 0x1e34336855308de 0x1a43b886b9012a 0x7c357876e803f) (w 0x1e443b6821b11ce 0xa34797401f821a 0x102410e86630326 0x3c3c18653021a)) (q (w 0x1744202878280d3 0x614144828d0ed6 0xfe400f806911ce 0x1e44204821d0eca) (w 0x7e04a878d021a 0x102410e86151e5d 0x239c0078783003e 0x1a400f81ec80d3))))) (q (q (q (q (w 0x6165ee8f06821b 0x1ecc4a5850d0a99 0x1ee44c6858b08ee 0xbf41008b748327) (w 0xcec38f41ed810a 0xc82026c04d0836 0x9e0728153004e 0xc410dcd550219)) (q (w 0x86e03c821a843b 0x432144c3350661 0x3a041a78abf02b2 0xba4148428d8ca6) (w 0x94401042ff85e6 0x23dc20d81c48643 0xcc61bf8806838b 0x134a172c56f05c9))) (q (q (w 0xfe625c8411020e 0x16d21fdc2511699 0x107a203c5f5081e 0x3392204c8f70a06) (w 0x272447844118972 0x104422184090baa 0x102629f840f0cae 0x107e17d86bd0c59)) (q (w 0x2c4406c803d1186 0x8c2fa85990bce 0x111c22184a9080e 0xf62ea853f081e) (w 0xc9439d86f91d39 0x36440a88c906fe 0x16642f38b11083e 0x12a420385f50446)))) (q (q (q (w 0x111c221803d11ee 0x14fc20786570822 0x107a01ec5030a0a 0x24e2192c4a90bea) (w 0x2da20fc5490236 0x5b2027c0bb009e 0x3c40b340bb80f2 0x111e03c8d8c8887)) (q (w 0x35dc0b581350219 0x110e098844288df 0x11bc23bc0730219 0x8a2221c443088e) (w 0xdac249c31f0056 0x1c4c36b8377060e 0x26e4076810c860f 0x19f21b5cc9b167e))) (q (q (w 0x1cc03744d18766 0x56409e834e89a7 0x1436298816a827b 0x230a29fc0f10219) (w 0x6ec348454d814a 0xc7c0cb86310372 0x6ee12d88be8373 0x16c609a81310219)) (q (w 0x3b120bcc1790a45 0x96c09c8c0102fa 0x10f42ba8677035a 0x148e07e812b0a7a) (w 0x31e430ccce114c1 0x1862291c4b90a46 0x32a230cc8ed0972 0x31e409581ad0c0e))))))) (q (q (q (q (q (q (w 0x23b407e85230c32 0xbfc31345239016 0x181c513840502f2 0x195c16841798d16) (w 0x3f425c85231ac6 0x3ce2202c80b11da 0x174c47e45238756 0x8c44b64619801e)) (q (w 0x193625580b48c8b 0x219a327c2fd04e1 0x3352330c13502b2 0x8d436a46639972) (w 0x21b233ac5a30ccb 0x104c58a467b9a3a 0x3446e806e8cfb 0x12e4269406f8972))) (q (q (w 0x94430d400d801a 0xc5417f44d39362 0x12c2348cd6b0042 0x166418444138826) (w 0x11be6c7846e8d5b 0x99a245c48b0f4d 0xbf44d246af8446 0x198e25c86628d77)) (q (w 0xba36ac05519a9 0x14436a402f8066 0x1b56128821a8067 0xcd42d0823d0d59) (w 0x2c242e988fa8d5b 0x141e283800f11fa 0xd3c1a682a50041 0xd3c1248290854b)))) (q (q (q (w 0x1b5e43c89f1062a 0xb5236cc2f304e1 0x8d408642d58a0e 0x134c11a826c8dc7) (w 0x240c09a81310f22 0xb5447e82510a0e 0x1c0e268865e89a7 0x19143c8470591a2)) (q (w 0xc3c11d834d0262 0x1c4e16a88fd04a2 0x134c75e82ef0041 0x22fc47e825110ae) (w 0x240c16a87130e0a 0x4c444842ef8a0e 0x134e0398079021a 0xb5447e825105de))) (q (q (w 0xbbc40d88aa85df 0x96c16a88fc85df 0xbaa12dc2ef120a 0xddc7534087810e) (w 0xbae09884e685ab 0x82273c25114c1 0x141c48184e709a6 0x43415f858689a7)) (q (w 0x9a403980790446 0x22fc28389030042 0x39fc26988ab04b6 0x22ac32f87bb0e8e) (w 0x240c12d88bf09a6 0x1d1c5c844d38a0e 0x96c45f865f0f76 0x139e12085071206))))) (q (q (q (q (w 0x68c6b287191361 0x9440ac8131021a 0x215c27388ab0dae 0xbbc48285071206) (w 0x139e16d825b117e 0x1eec3ac81a31a29 0x241413a88ab0cbe 0x240c12d88bf05de)) (q (w 0xbf427382db0a0e 0x134c179885705fe 0x96e1288b1e8347 0x193a13ac2a504d9) (w 0x180c4d042a580ee 0x119447e42ef8762 0xf1a1d8c905117e 0xbec1f744658426))) (q (q (w 0x10b461244d38792 0x139e1e4813c885b 0x14c148821304e1 0xaac11f45078496) (w 0x18345f0862a847f 0x1c1610982688b0f 0x131630782490989 0x331a1e5c59f0795)) (q (w 0x86c0868b250916 0x586039807902c2 0x2b3a10dc66f1c25 0xbcc316448b8ade) (w 0x16642da47138bee 0x15c478d80ea8e33 0x38cc2fa871881d7 0x267c54482c68e33)))) (q (q (q (w 0x8241fb42c78c0e 0x1cae12982688e53 0x4c00e8019003d 0x1d3610188488e63) (w 0xe4c1ea87ff0e61 0x1ca4691884506ba 0x184104821f165e 0x35fa10fc2fb0a0a)) (q (w 0xf5640787f100da 0x9a2398c24b00f9 0x4c08645078a0e 0x1294009c01d0032) (w 0xbec0228b190033 0x4a00ec60717ae 0x8242214763908a 0x233c3b144438a0a))) (q (q (w 0xe623b2c4f71672 0xbec11983ef08ca 0x14ec17a801288cb 0x348a17ac2091672) (w 0x1ca422182691402 0x168c552453b85f6 0xfdc445860b0436 0x7a210c2fb0842)) (q (w 0xc5c00fc07300f2 0x4c407785c48ecf 0x1dae118830881df 0x9ba3b6c1a311d9) (w 0xcdc00183ab0232 0x8a438a879a84df 0xae45fe84be8edf 0x1dfe165877187be)))))) (q (q (q (q (q (w 0x141c13880790219 0x3ec420851705d2 0x1e0e2cc838d0b9e 0x20aa3c6c4991e59) (w 0x76c1374791973a 0x1dbe3b785f284df 0x197c3dd87590301 0x4400b810c8f27)) (q (w 0x244413740118036 0x2145d640178baa 0x134c262838e8037 0x7ec07c40858792) (w 0xb5427e85e48f37 0x1c5411485ca8bcb 0x4245fe8dc109fa 0x1d643d9894b0db6))) (q (q (w 0x1794072865f0f76 0xc1c39782e30942 0x26344b883df0572 0x1b6c0fa81090f72) (w 0x1eec3ac87b31296 0x1b6215cc37f0cbe 0x7f451744a18426 0xd1c15382668b97)) (q (w 0xbe617c8e1a8bcb 0xf7c02582970689 0x78c1d58d6f056e 0x1db4405434593c2) (w 0x4e436a82748db3 0x1e762d1825904a2 0x1c4460f84eb06a1 0xc823d1cc070b92)))) (q (q (q (w 0x4c41e6801f05fe 0x9443888c670692 0x7ec1f647a98c0e 0xfec325857a8f6b) (w 0x15ec02e85108af7 0x192c12883c9069e 0x1604009405d87f6 0xfee30386b3129a)) (q (w 0x1446174866f0041 0xfea2bdc26f1155 0xbec35986071632 0x4142fd86e887f7) (w 0x197c3dd874701d2 0x1c7a074c0050056 0x35841dd812f1b3a 0x4be4a089650aaa))) (q (q (w 0xf344f882ff0e09 0xf3618782510692 0x200a23ac4750521 0xc44553458183ba) (w 0x228c03088008bf7 0x143c15086808dd3 0x1a9433b80128543 0x143e2b886b104ba)) (q (w 0x1a0646080611019 0x4a382c3a5097d 0x181c3588bd7109e 0x41608282be8f8f) (w 0x380a036c06d1025 0x3641944105820a 0x3594084877e8f9b 0x1b6c3ac80030eff))))) (q (q (q (q (w 0x26343d9894b0f76 0x1f6e1bf865f0f72 0x1ecc4a582cf03c6 0xbc0b647e18cbe) (w 0x151c4f3810d034e 0x4ac06986ad08ce 0x13ec25882170206 0x64a017c3350972)) (q (w 0x26341c18c590a66 0xbc77c41938f72 0x119e7798a610fc2 0x1ecc4a582cf0fb5) (w 0xb3c2bd81f50cbe 0x1eec3d987591296 0x13d2233c4670cbe 0x99a2a3c7a700b6))) (q (q (w 0x16c02887e18b32 0x2d5202dc42509ea 0x197c3dd8759002e 0xfe11a803e802f) (w 0x15ea212c23504e1 0x7bc0c9457b91fe 0x16cc15482688327 0x344c18c8291045e)) (q (w 0x109c309869d021a 0x43c12084f50b92 0x1eec3a384d514ae 0x168c32b86750972) (w 0x15ea154c0110742 0x3a470143198eb2 0x1d1c40182bf0326 0x5b2074c7bb0db6)))) (q (q (q (w 0x6b403c82a5041e 0x1ab4009809517f6 0x12c40818ce11ac6 0xcd425c84fb144e) (w 0x119c77941ad87f6 0x3c141c78ad288cf 0x25c2578ef906da 0x18942d984070c1a)) (q (w 0x195c2fb822f0e26 0x1acc17d8a611d1e 0x25e0088c2d0502 0x140448f446788ce) (w 0x5c7798c2d065e 0xbc7478ef90b32 0x27e200bc01108ce 0x4cc04a86751a8e))) (q (q (w 0x13ec51384ef021e 0xa54074402f8972 0x204432f82bf1aca 0xae2074c0031002) (w 0x135c01b82bf8bae 0xbc11280e90f26 0x5c1bf83fb0b76 0x19bc1788c00805f)) (q (w 0x371c2d183610552 0x228c2eb865f1182 0xbe00b83fb005e 0x20ac40584fb0809) (w 0x22ac1d88b9d0a3e 0x1a2c26b802f11fe 0xbe00b85bb0006 0x168c450866f08e9)))))))) (q (q (q (q (q (q (w 0x1b2154c0111b8e 0x342c6b7811304f2 0x46429083ab0a3e 0x1eec3a3875903ba) (w 0xf0428f88ff0cbe 0xcd41548eef035a 0x27e40d6c3fb0972 0x5c01783350552)) (q (w 0x372a00bc4b90006 0x176c463402f820e 0x1e9c1a8427784ee 0x34c44e6860d062a) (w 0x92454942798022 0x9e600882791c2a 0x3bca178c94b0edd 0x175c04b8ef90572))) (q (q (w 0xcdc01b8d0d14c2 0x23d204bc4d7002e 0x307c1d0807b135a 0x371c2e48eef0782) (w 0x25c30383fb04a2 0x13d203dc0171a1a 0xcd425c85c50e02 0x42c3b540978022)) (q (w 0x93404b813b021a 0x1ec5918335061e 0x161a00bc011002e 0x1834350867905fe) (w 0x1ac427b84b901d6 0x44263407b8022 0x3ae03b80b4812f 0x5c03dc09700f5)))) (q (q (q (w 0xae632b867c802f 0x25218ac1191df9 0x368c0b680958202 0xec67198b768203) (w 0x1d1c36d83ab0209 0x41632f87bb0326 0x64e4fc802316a9 0x1e42082c0030209)) (q (w 0x4c0c98105080a 0x5c2b885750aee 0x2692082c4fb09ae 0x14cc639440583f2) (w 0x14c4202882303ae 0x263460287e505fa 0x41445f865f0f72 0x15d42bb80130a92))) (q (q (w 0x3a2082c0170ae2 0x200c40582250baa 0x3a600b8571020a 0x52411287db0631) (w 0xca42d7828a820b 0x2ae469286111906 0x41445f85810232 0x1bec4a5898d059e)) (q (w 0x1eec3d987b90e8e 0xc1407481490cbe 0x4c22a85710326 0xc00b85770aea) (w 0xd5c298810081d3 0x2d52080c4fb039e 0x28a082c0e907f6 0x7fc02780b71752))))) (q (q (q (q (w 0x30143ec84ab011a 0x4435982fb165e 0xf2c02b80b8811b 0x3429882050cc6) (w 0x14cc5b987f709f6 0x15242c48585092e 0x40205cc3fb05f6 0x75c3fb84fb001a)) (q (w 0x4c0468c050172 0x26342a485770aea 0x3a400b865f0f72 0x5c2b88a60811b) (w 0x148421c85888173 0x1ee44c6811903ba 0x2e404681018cbe 0x152407483fb020a))) (q (q (w 0x1ea458e408d802e 0x8c1e040e98022 0x64e07481059df2 0x4c08280730d21) (w 0x56400b85770aea 0x4c0c9808d0022 0x23400b85770aea 0xafc4b18ef2820b)) (q (w 0x5c2bb8575020a 0x135c0468337006e 0x175c01188fa820b 0x4c2b8810514c2) (w 0x8e00b85770aea 0xe3c77c836d1e09 0x3a41f780b9098a 0xf2417d83fb0d66)))) (q (q (q (w 0x44046802309ce 0x13ec0818d628047 0x3a3a046c3350972 0x1c642b889f9035a) (w 0x5c2bb85750026 0x43205cc0230006 0x131409d83630216 0x21fc34f869906b2)) (q (w 0x2e412683cd0b4a 0x15d400984b90e32 0x8c19a80170aee 0x13ac2e340178022) (w 0x18f4230846902f2 0x5ec07e8d63099a 0x15d400984b90a8a 0x4430384fb0aee))) (q (q (w 0x2e61288c068047 0x9443488d55003d 0x17742f1803681d3 0xdc19c41058bc2) (w 0x3a600880e882f3 0x1b020c9c9451a4d 0x2cac67541ad86fe 0x20540d688b5163a)) (q (w 0x5ea0d6c4d71832 0x13bc1e8866b02fa 0x300467087a90436 0x18f431d8c190046) (w 0x12e440a80fd1c96 0x78c0d6801109ae 0x205407e8e4b0c82 0x12e441a83db09ae)))))) (q (q (q (q (q (w 0xc1408c86168047 0x8c0fa837f116a 0x1d5a0bec5270a66 0x27c447a84711dda) (w 0x89600881f50742 0x39c2145c6571ce1 0x15dc2ba89150762 0x26342278156857f)) (q (w 0x1cfc39d81110df2 0x5641a88303063e 0x132407a822500d2 0xa2c1fc82bf01b2) (w 0x24642a4808309ca 0x24540fa837f11ca 0x8962ae8c2682af 0x8940888929022d))) (q (q (w 0x1bd44c68c830ed2 0xdfc47a87530eae 0x11cc708411183ea 0x896612842d04f2) (w 0x24540838dcb1ce1 0x99c36d8d6c820f 0xbcc18187050f1e 0x9e402a84bb0526)) (q (w 0x2c9c612822500be 0xe841d783a5020e 0x239448c81570222 0x20d4294852f06fe) (w 0x149c299802303ea 0x103c738405f82fa 0x335433184bb0ac2 0x20c2bb817b164e)))) (q (q (q (w 0x41e09589150292 0x5ec31d860d0d51 0xe840838c231a3a 0x5f402f81110256) (w 0x14a429788e51232 0x248401184b9106a 0x1e8a02fc5270a66 0xe841d588b504a2)) (q (w 0x181c47289190222 0x149c490802300be 0x36cc29985290a5e 0x3f4407402395d6) (w 0x1174070405f905e 0x393c1d98bb11866 0xdfc40a88e51232 0x2bac01181890cda))) (q (q (w 0x41e2b8807a81c3 0x240c07081579242 0x30ca070caeb0046 0x14c40bec7f303be) (w 0x15ac0bd866b13f6 0x19b427f85490ade 0x77c135417b8766 0x12b445a810f0fe6)) (q (w 0x5ec2c98d0d169e 0x1d94358837f1242 0x1aea0bdc1fd09fe 0x19b41d9817d0a62) (w 0x15242b882e51242 0x3820bec37f03fa 0x149c011890302f6 0x4e41b540e195d6))))) (q (q (w 0x15c4578892082f7 0x2054071837d0a92 0x43c62b4225906a 0xdf406384ef0ea6) (w 0x89440a80e3049e 0x20d425c80231206 0x1102063caeb01c2 0xecc2b48a831b86)) (q (w 0x31c03580670662 0x14b429a807b1242 0x93c1be88e51232 0x89441a881501c6) (w 0x2bac011890301c2 0x2bac011890309ee 0x18f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,51510039270701650262369069227596488723),(3,143615855595693014157250052100),(4,11806353092076257116189),(5,19949194611137382822494212),(6,972895729965277319),(7,2040039),(8,163),(9,14631420108),(10,702645114753835061),(11,17114521721),(12,123709689569484),(13,53198639728292135961665617),(14,1153061707843379393),(15,84122438541365),(16,11812520072),(17,7932640436982947258421),(18,1261025489527685125),(19,93097618525725993520513029),(20,1207024627612819469),(22,128450877253388956818538501),(23,1031445275376590981),(25,118761685328007),(26,17047003262),(27,7181353014),(28,1013430327178879126),(29,972885831676248197),(30,125909182652621),(31,1031410636062523525),(32,28412966787176825094217735),(33,1697904891965546503),(34,1148544912532709552),(35,11363464595622852960301),(36,10551960982613844508679),(37,1396149973036736519),(38,46524744597915008057069829775958392850),(39,7674638256168252833927),(43,122607224676495),(45,567043641308738599251115827252),(46,1148544912935362743),(47,1035909834756816920),(48,12953264180),(50,29233154995240032919045565305617155740800626343940),(52,80273342496888),(54,19949084011750378711433225),(55,7969961819877565210759),(56,9731907719),(57,10268778631),(58,100609676443681),(59,9731907717),(60,10268778629),(61,140202833854679),(63,391848905400557597),(65,9408956492909435781240),(66,9445881489759424233629),(67,869289846107152517),(70,118211258556468),(73,572004985794428960),(74,84122639941766),(75,140203236532439),(76,28412044404934395033763862),(78,86442881931259165788028945),(79,123708816695429),(80,11437553318590417379350),(82,8523409190180356620313),(83,548888),(88,69520577224711166858862737),(89,77076142290418560287391904),(92,140203236311223),(93,972865490711117957),(95,1365185175439756402694),(98,4259615214474626482376950595803867541219426348),(99,7932784564815406833717),(100,120960775659572),(101,127008962437172),(103,1099005318041018564),(104,96718751479049958212427805),(105,999917878962176135),(106,1585320401323089945),(112,7932807082813543686197),(116,1040449723704746037),(117,7674638247921714299013),(119,9002875899714299125812),(121,7121100811673621438516),(123,10000425012),(124,7969714102104837128325),(125,86321931657268),(127,84122639835188),(128,544988887534460953),(129,10268876852),(130,1720444883825246273),(131,17114603735),(132,940931155286197499954991570976),(133,10000310324),(134,9798992004),(136,2150175605558333572413413044690969),(137,1396149973036507155),(139,1787965337627713540),(142,3800277004653611393031),(146,1788117074863382532),(147,119996218070688392208891922),(149,1148544363515281623),(151,8377402719963684281233451002535940),(158,118210252169351),(160,76774574895770362650345524),(161,136903627317300),(162,46691283542408124866755894926242947092),(171,1117016417075445880),(172,12282290311),(173,69827109249079),(175,140202094542912),(176,8486470648442398122121),(185,1261055726365909009),(188,38387859321726761293062198),(189,7969961814378463600793),(190,5030594722128839936879156712185909),(192,1441187618913443865),(194,945824577910286261933985595408),(195,58337054090517623159799948),(199,11806335077677747380245),(201,240180014953576495066407682068),(202,7708107959728160186060754448195616),(205,619027450555939875047811031189),(206,7748515290158765678644),(207,136903559790678),(208,19647332235249081641074710),(209,123155570753623),(210,77380624270623806024188077),(213,12987503193234671853648),(214,41210733355909250463413236746661625880),(216,66497856833787026402918545),(218,1148524020133920928),(219,210015244378183),(220,520002637693550483447703782852096910614548),(221,1148544913605656640),(225,991299),(226,103372308125947652242915353),(227,210015244525630),(230,47525620721578902731620965680362438670),(233,47522051017484428944849675546773340177),(246,1013396237553041541),(248,1008889889078911009),(264,218259904036963),(265,11611185204),(266,12953460911),(267,120960708714548),(268,1148541614803321039),(269,15503999151),(270,7932924201697455186054),(271,9445881507352281530521),(272,103365100068916),(275,1008892088639037473),(276,1315106069726666756),(277,1031441972680376372),(278,11611185285),(279,15369347237),(280,11074052148),(281,869298644213579828),(282,15369281669),(283,923344037020311688),(284,1585320400517308441),(285,1040432129505288244),(286,12013690932),(287,1026924629963341877),(291,103372308125947652242915350),(292,12282355879),(293,11745419399),(294,118209782014004),(295,9150287705672744706081),(296,15503646887),(297,15503515783),(298,210015244525627),(299,1040435979339817095),(300,1040455773166428295),(301,127008962560183),(302,140202833731774),(303,1035927981531652230),(304,1585320401457127441),(305,11208532105),(306,7047228246642347704352),(307,96768164659336),(308,11812520100),(310,11141415048),(311,11806461201007503663129),(312,11812503688),(313,14020912671778255814701),(314,100616455241864),(315,940864656323144630477227778101),(317,990910128676118580),(319,1806001728584532012),(322,9445804942310728138925),(323,1148541615004549206),(324,846774597487591476),(326,9224493537627877851268),(327,134702926586022),(328,102266259734690),(332,29319919527919614054334496),(334,36573769570976976991363092),(336,1711434936731009069),(338,11007041669),(339,105016045478050),(340,9408938482909912383540),(342,8523409190731657134287),(348,1031443076353261701),(349,123708212748441),(355,77380661425344374216720546),(356,7564011834922329342097),(357,193520556679200),(358,1013427576855535702),(359,208920095055925),(360,125359358943328),(362,169328750534676),(363,16040190086),(370,9150598493086072537208),(371,1148544911525994658),(372,1450159),(373,1148524020133732499),(374,1013416031648342176),(375,1720444883556638767),(376,1032478868691146973313398775812),(377,1450157),(378,77379554463065166444732569),(379,1117016417008885846),(380,869299194304897169),(381,1581233),(382,1450129),(383,12483698850),(384,972861641346555956),(387,118788325448923261138485292),(388,1098976176620339252),(389,4464548962834013659165),(391,12282388532),(392,12550823988),(393,1098981675118002228),(394,1261038134179864584),(396,130874484934350289118961689),(397,125906027847732),(400,127005875372168),(402,125909182554305),(403,391848905400557600),(405,103365100077108),(406,106115557187636),(407,106115557072948),(409,16712114228),(410,2007092),(412,4686017988557764313153),(413,1261037034399776773),(417,77379738826909367880048802),(418,792375320804832673815572439093),(429,126035017979635242799374362),(431,14161658060),(432,127008962699471),(434,1387138925356883988),(435,1040449723704950919),(436,9372044992012438880411),(441,999919528296767623),(444,103364361756724),(453,15053034108739421585474),(454,16443547700),(455,869298643609600157),(456,103916399468596),(457,851282595698409525),(458,106115556941876),(460,1098981675453677620),(461,1121520016703037492),(463,851275997957562420),(467,3578961114515558858776),(472,8449599697538193670292),(474,1396163717200535605),(475,1720444882952609847),(476,51509735024641985656579104496087826471),(478,15237582629110666403887),(480,125354527105048),(482,1148524020670759074),(483,869299743725289634),(485,1148524019596886069),(486,1148544910854733876),(489,3579078225696647258134),(490,10331212592764192342038),(491,9408852908468806017232),(492,1144019321397625006),(494,36573917189986455944445977),(496,38386863053418398359093280),(499,64684652513255174208929847),(501,1585320400987480096),(504,1032515745208942904484037058613),(505,140750441922720),(509,140203236450497),(510,1540300898059345987),(512,11400659850784634552373),(513,1148541614803247264),(515,15369609380),(516,1148543814162030678),(518,874083594527256867982429716484),(520,1099002018902237380),(521,1031442522436575284),(522,125358017388676),(526,136354743910424),(527,8227639708527095914504),(528,9445773403366958039092),(530,125905893654661),(532,7342241041083630362646),(533,38386973855493774786355229),(535,16711688345),(537,3726481021159518445573),(539,126454038568984),(542,1148538315999994006),(544,15053020595190753755202),(545,123708011634841),(546,4685887361625763520544),(547,123708011389061),(548,932334193106534532),(549,869299743725125656),(550,1711434935388610605),(552,1013416028762390664),(553,869295345074798742),(555,1585320401457225760),(559,572023678968537113),(561,76775939671074797821272093),(562,9445831950163523158068),(565,125357547167876),(566,1441187619047645213),(567,972878135564640392),(571,84122438541444),(573,210015244394575),(575,15504023725),(580,1099002015009448089),(581,9445746396616225120463),(585,762659319474245177127580565541),(586,1787965337627672585),(589,136354878128152),(590,860288144343244824),(592,11610947636),(595,544983388030165045),(600,118210654576692),(601,1711427238538682397),(602,125906699345972),(603,1801492083522560018),(605,896320791733747847),(607,7139670653092971817871136736509984),(608,968374535534575763),(609,9003029034749436321939),(614,120960776175764),(616,13909417044809200705589),(617,1153061705292939447),(622,1540287703248683030),(624,1585336894333091865),(627,1148536115432972423),(628,144296839352532795393407993016485148786696),(630,113945944431076972180201525),(632,1098976177224319028),(633,549710667369995814319500083332),(636,73751559406502079957729332),(638,4021840609816753848364),(643,6862981519125196628020),(644,77380661398322226495422679),(646,972865490711134353),(647,1148541614467678398),(648,15503581320),(650,1098981675117879348),(651,9002853371271070253108),(652,121508518396059),(653,38387453493361538668937248),(654,8117540285414462619780),(655,4464589483686459007001),(656,544953148775776264),(657,2398346975800010735636),(661,16624685599770539865612308),(664,10268844169),(667,130857387729079),(668,1441187618577842201),(669,9445877003752654012569),(671,84122639843460),(673,9408879935014238167202),(675,69521425950599287017889927),(677,124805576818740),(678,8302003212649144778777),(687,188022595969049),(689,436900847008841760),(690,38387305775272318627741725),(700,14093884496543895789647),(703,16710631448),(710,8191327264457945718919),(711,69827109249089),(715,33551455035463848864268334),(716,15369281588),(718,62569032400989367489888392),(719,103915594154037),(720,125358822285364),(722,15436906723),(724,124807187431476),(725,1098968478965194804),(727,1261029338288168967),(728,100615582834820),(730,129757741613220),(732,6247229765882061438279230744051718),(735,6936898554770341732061924385153049),(736,801736402056486964),(737,1261037034668236817),(738,9002875899714097807412),(741,8302007697010741805108),(743,1098968479300739124),(748,1441221704109432857),(749,32946918338680239438708780),(751,314466089639638480372145266710),(754,57733181580107307937882248),(755,1062975421309206734),(756,314470321470447075263718572076),(761,114861382642569566633762860),(765,9003029041897000099892),(766,1265562077188431904),(770,1648378493358686254),(776,193520556793888),(778,125909249589300),(780,136904230871136),(781,12953370760),(782,292766415063351318),(783,1121517267924000921),(785,860291444220592181),(794,1318510146938146639496474685308952),(796,1878068121400131634),(802,100615582687284),(806,7563957783479456989320),(807,11007041672),(808,29319919527919614054105110),(810,136354877866085),(812,97867541979188),(813,69827109421148),(816,1148524020133732487),(817,1035946675980648582),(818,15369781381),(820,2150165698411241641351949769031684),(821,9150553418602596302968),(823,15503581351),(825,549492487161913373),(826,15504023685),(829,4949452702198035745110133262426165),(831,4686017983609290891319),(832,1026875694917255192),(835,114857398668308987412971580),(838,115465919361883271307444302),(839,9150404801462549807201),(841,15237582629114357727294),(854,118757189115956),(855,96768164429861),(865,1396185707164516377),(866,14499438108649850052614),(867,1787965337157812228),(868,1040437078246555702),(869,1751958533056086060),(870,1823994134176776196),(871,1842008532686258180),(872,12987651859851130929184),(873,1878051626175340564),(874,8523364136589280223366),(875,1148518521837469846),(876,123159664394264),(877,3547445),(878,29319919505397767626555414),(880,126458199482454),(881,125905155539078),(882,3481873),(883,3547409),(884,819690320177823768),(885,4685950412020546707485),(886,12987079838376621506589),(887,7969961801733610037300),(890,3449113),(892,3514649),(893,3547417),(897,4686017986356660674613),(899,3547421),(900,3383583),(901,16711950489),(902,3514655),(903,3547423),(904,130857387319462),(905,140752857989293),(906,3252517),(910,436900846472011805),(911,30830043577577798159613956),(912,9445800424966601416864),(913,81922609283096),(914,1783483730447679532),(915,14942340130748496445506),(916,9445746381770938777753),(917,127005405511815),(920,6457112610508662448260),(921,3350833),(923,1589821250023628820),(924,169883070070844),(926,7139670653093635900657790280368160),(927,18135842874288826065534996),(929,572008833413980185),(931,3547447),(932,1787978535861379090),(933,9372044968368912105524),(934,9445746397714998370461),(940,3547457),(941,175926222905361),(943,3449161),(944,3481929),(945,9445746395516713418912),(946,140752589611168),(947,824257148368265269),(948,14610298737421724516418),(950,123159664861280),(952,479170743894688354518071863920728318771232),(953,1098976176620331060),(955,15237402456538739040278),(957,4685887361626099081248),(959,4237620758468810191416432154140748592319995936),(960,122060220711065),(961,1031413385647038516),(965,436893148682518557),(966,193520556802127),(970,3383655),(971,544971292596912164),(973,7969862720892540354693),(974,1040457422433869977),(980,9408879909721980739637),(981,123709487816756),(982,3210026233041032257544),(983,4949479940506231163900645418352788),(986,7121298999746992775321),(987,106113879220276),(990,7084373967159050666048),(991,10330568524683177787400),(993,2039961),(994,1117012568181407864),(995,1148544913942257870),(998,671102867079372822),(999,7268841412844082880644),(1006,140203035205839),(1007,9150409303414520447096),(1008,1031421082832273460),(1012,124833028320454756947910681),(1020,10537312308),(1026,549492485215731741),(1036,15237582622516415488022),(1037,8523538487),(1042,436900847009005628),(1043,69824827285557),(1049,2089209),(1052,8301904128513567621172),(1054,3468280650071422443539),(1062,1031443624297267252),(1064,103366039642164),(1066,9408852909568585629841),(1068,15237433991081509568534),(1070,15369019444),(1073,1540282755445891091),(1074,9408969986661927780404),(1076,14021110830164813267021),(1090,9408879931164470280256),(1093,869298643609600052),(1096,100616455241875),(1100,1035927981531652233),(1101,103914654621847),(1103,945824577209174883543120560172),(1104,127008962355252),(1106,12617670708),(1107,544971293200916497),(1130,77379960255388397843382447),(1131,14648255077280829849604),(1133,139650191073343),(1136,1396163717603188789),(1137,436899197473046560),(1139,1116972980930379896),(1141,139653278580857),(1146,11806353092076257058841),(1152,1585320401456832537),(1157,14094442976435948740702),(1165,247727118509875222),(1167,125909249400884),(1169,15828450447202401878048),(1170,1441187618913443869),(1171,15237582618667923464254),(1173,2892057),(1174,123709756219444),(1176,210015244501054),(1178,115465919361872275654205518),(1180,28412966809682178847457288),(1181,436896997308571656),(1182,1540284404713701401),(1183,100616455241780),(1184,3383639),(1185,3383607),(1187,18740379584583234373206036),(1188,210015244525623),(1189,3416445),(1191,4501491996077509541968),(1192,4501491996077509541920),(1193,4501460470880117825568),(1194,139653010940109),(1195,10330568524683647590420),(1197,11806488200064943972400),(1198,3468379716618840866835),(1199,13023973324872827199510),(1200,12655038443398636167190),(1202,1396163717401862197),(1203,3383679),(1205,572007736049909820),(1210,4501491978483175751712),(1213,9003038047444571160708),(1214,38387896273767753061204000),(1215,1724931989905735712),(1221,29319919527919614859722784),(1222,3514721),(1223,1589806406750928928),(1224,136354744500320),(1225,11400524738399579013152),(1226,210015244632158),(1228,572024229395562561),(1229,29319919473846178935898129),(1233,2251609936497299083896645445173292),(1234,7563957791726800871560),(1235,1720444882952658999),(1236,125358687854678),(1239,544971293200875552),(1241,38386973832963681350451225),(1243,1400655222267109405),(1247,1035947775090065607),(1248,544965795038658580),(1249,39553070138614904739403911506344128523107070787590),(1250,4685909894469454888992),(1252,1148544913942167758),(1253,262470492037476332793191841836),(1256,66526963752989),(1258,1855536379099062297),(1261,15385134050510213914643),(1262,8523220012055154204807),(1265,1031448024223162516),(1266,4685909894468985085984),(1268,3416373),(1269,3579060207452397240342),(1270,572004985794371609),(1271,572007734573498400),(1272,1148522920622260386),(1273,4686022487209253724189),(1275,1387138925356883993),(1276,125356540370998),(1277,1013396238090027144),(1278,1720444883154198590),(1279,1711434934784630829),(1281,572007734573269021),(1282,1144045712428294318),(1283,32643395485580735895830550),(1284,8265109703064537825376),(1285,1098968478964416563),(1286,436899747228819511),(1287,1441187617906565137),(1288,117655798063190),(1289,1153052361792815269),(1290,3579082729298288107545),(1291,1153035866635477154),(1292,2398346975800010784797),(1293,117658012811350),(1294,38385793119740276307787798),(1295,169882734526524),(1297,8080498149338322731155),(1298,572016532612694076),(1299,8523368657784918974599),(1300,972861642084778017),(1301,11437553318590417354790),(1302,1855518784765788192),(1304,572010482681421853),(1306,13208620918393862373446),(1307,3449175),(1308,3137879),(1314,436896996973273141),(1317,4501442453731889610784),(1318,1387141674270367780),(1321,208915732987964),(1322,11806488200064608370720),(1324,38386002167939151762148302034351611929),(1326,572010482681421849),(1327,9003029041897000100023),(1329,3514711),(1330,963875883843239997),(1332,208915732987996),(1333,11437553318590417379366),(1334,1396185707164639270),(1336,208915732856892),(1337,752170963269247026),(1338,3984933619668022165536),(1339,1013416031312691357),(1340,2150158270771006118245676865765422),(1342,572023676820955161),(1343,9445602257235134111805),(1344,1013416029299310728),(1346,63473212966837899587181743815665393708),(1347,4501442454832206544928),(1351,572004986129932341),(1354,28412966809694825110355993),(1357,1585355586030723152),(1358,2097401),(1359,17181909221),(1362,1153052361792815276),(1365,130855843790957),(1366,1040450275608289415),(1369,1143993478645817425),(1372,1396146124410372121),(1375,1126034062429315219),(1378,69825498357789),(1386,15237582613718174720022),(1388,2398324448454615703560),(1390,314465182133603519358027694100),(1391,1540300898461999129),(1392,1022608292601824830011570839577),(1393,32040297616812779986280454),(1394,1153027619291398207),(1395,124830114095222515898785879),(1396,1396151622304055321),(1397,2040023),(1398,572023679639543833),(1402,1396146124611698710),(1404,1477288985042141192),(1405,812162418363719182436662820872),(1406,139652338819167),(1407,1396185707164639257),(1408,122060287959190),(1409,1585320401457348685),(1411,104465886683271),(1412,16711983320),(1416,124809335308436),(1420,140753461944496),(1421,77380661164111952100982929),(1422,1035946124077375622),(1427,9150553435095270719608),(1428,77379554359460933263442077),(1430,1261043633482833928),(1431,77380661164105355031191705),(1435,106115154288692),(1439,972865490711134341),(1440,118753497489429),(1444,127008023109798),(1445,77378373745326065200660625),(1446,1148524020133937318),(1447,123709958054038),(1448,436896997912608790),(1450,126456051998774),(1456,10367462021079417413654),(1459,572007736049934396),(1460,105565801275548),(1462,131403921899695),(1464,117659959222405),(1467,1031445275376910484),(1468,2040001),(1469,74962182484208473156288614),(1472,6936696433976968110220),(1474,4685864843627962171424),(1475,210015244443713),(1476,819740898450972726),(1477,9445881505702342918306),(1479,210015244443710),(1482,1116978477548707933),(1486,66524816007197),(1498,14094708658023879335961),(1499,4685909895569302077472),(1500,113944468511401040792485913),(1507,9445773422609351172268),(1509,12988048212902223208473),(1512,15237433991081979469849),(1514,1261055728781828104),(1515,140203236532443),(1516,1261037034668236822),(1517,208913383825467),(1522,11252991316006586122306),(1523,1396146124343336982),(1525,1711437683899146269),(1531,115465402853049207104331808),(1532,1441221704109482016),(1533,108312969494662),(1534,175926223003680),(1535,10551758312384275628054),(1538,193520556818449),(1539,140203236311206),(1540,3456759802610970293228846808983953707041439748),(1542,1022576859608056048777880059908),(1543,56826646987983072070380302455355416580),(1545,73752740119740881652908180),(1546,4095636594410358423596),(1547,1878051625705553965),(1548,119305065381912),(1552,1116978477548445757),(1553,614085362838499057492575682680),(1554,122060220711062),(1556,19647332235236435579535368),(1558,1148539963723579554),(1561,38387896201692564689485856),(1563,604182447060917302500623851653),(1565,9003038047446651535492),(1568,67103352950441142543122578),(1570,572010485164507168),(1571,572010483352510493),(1574,138004683088038),(1576,119688342092277903713206338),(1577,262463237744553761983627837444),(1578,9408965495159814340742),(1586,29318849472630556088049689),(1589,136904298913985),(1595,130307430326404),(1597,11437445232199360462895),(1598,262470492037476332790507159556),(1599,9445602264933595324561),(1600,767599900499239686596781842456),(1601,193520556695584),(1603,252559717614778690169397624836),(1604,12986944727637142274071),(1607,4949465081598428824118705165451415),(1611,1585320401456799761),(1614,4686022490505305563183),(1626,2040033),(1627,633902377621617324592161013894),(1633,29319919527919613383016470),(1635,999917878961954963),(1636,9408852909568585605265),(1639,129757876101284),(1640,17114800372),(1641,8781713153955353460868),(1642,118761685827734),(1652,235304011939902),(1655,436899197472735254),(1656,14020966698481915109408),(1657,1715941281379090457),(1660,12617964804669589348377),(1663,16712106177),(1665,972895731106570390),(1669,4464404830053214715926),(1670,122060220588185),(1671,1585336894332993561),(1672,544969643463712790),(1675,1387141674270367764),(1676,119687567288493311217205314),(1678,1098999269854691461),(1681,9445746381771072995481),(1683,10330613566177009647636),(1684,4685909874124798509078),(1686,1720444884026662999),(1689,2398346975799809384470),(1690,9408879934463072927916),(1693,11437373172956055117849),(1697,1540300897388216345),(1701,117661570228361),(1702,103374594981762691779411975),(1703,1396149973036736537),(1704,11843381709105365966910),(1706,118209782268051),(1708,1153061709118496990),(1714,544971292596895776),(1715,122608030015634),(1716,1071986468787331217),(1720,1261061223655587857),(1728,7674714813513627435144),(1733,69827109330999),(1736,1013430876934512785),(1738,103367843486942513972305945),(1739,1396207702229049369),(1743,7896134314484615553175),(1746,7969961814378463568008),(1748,9445746397715199426717),(1750,972883632921452694),(1751,38387453493357689371549721),(1753,69825498456117),(1754,1860043276791988246),(1757,1860039978256965687),(1758,544988887064780855),(1759,140203236565190),(1760,1783483730917580844),(1764,9445881521098123124919),(1776,435612606965043340591911241923478046261254),(1778,1878051626175340580),(1779,28412966742131483441569812),(1780,1040440378325917862),(1781,66497856775238581576958099),(1783,1261055727976554521),(1793,1387144423049437204),(1794,93702598165046504173256710),(1801,127008761045158),(1803,9150337241971252297848),(1804,1116971880478351369),(1813,9408956494009484279928),(1816,1261055728781828116),(1817,125908712800453),(1819,232759023736076107084845989908),(1823,9372062948129247862837),(1824,262463238002884740209696759812),(1825,131406002446473),(1831,1116976278525190177),(1834,58488181990141856815126896510853546016),(1835,1751958533525987372),(1836,9150648017835143397476),(1837,14020966714974589665325),(1842,210015244501039),(1846,10367493555622657843225),(1848,136354743648359),(1849,136354878750840),(1850,10330469431197724491796),(1851,702645111263600673),(1853,1117016417478754424),(1856,124807321936022),(1858,1144040764491153529),(1861,1035953268822319128),(1863,15436906617),(1866,63477776521383864298703544457057632288),(1868,8117414157133615865989),(1869,824242854582845526),(1870,84633957822841707158511636),(1874,125358352932996),(1879,423386195876323335),(1881,1261043631469543441),(1884,1540300897656692758),(1887,18135916674775919785852948),(1888,262474118261451783627883208710),(1891,139650796011693),(1893,26296350433634148407255060),(1897,1035951066040688711),(1899,3468379734762796032020),(1900,12618969118932505993271),(1904,6936816843472422781061918690951172),(1908,15089733919008555704326),(1911,125357211459648),(1912,125354795540508),(1913,126456723087424),(1914,139653412798585),(1916,126454038732824),(1922,126454307168284),(1923,3910970979345934680080),(1926,140203236565127),(1928,123709958054086),(1929,16711950551),(1930,572023676820955181),(1931,118761014583444),(1932,572004985794428953),(1933,9408852906269715611783),(1934,123314344747336098625716290),(1935,314473646274561299195126587417),(1939,4686022485558174384160),(1941,126457864577158),(1947,140202833797270),(1953,1144050652847726647),(1957,1396185707164614681),(1958,1720444883154165807),(1960,4685909891719199383577),(1963,69825498677313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722622 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1432112c67b099d 0x1204334426b840e 0x259c0e480490d2a 0x39c0c5874f0e12) (w 0xecc56e846d01be 0xdf448c854903aa 0x20d429a80c70292 0x1fca024caeb01c2)) (q (w 0x73c0f58593095a 0x12468688b50aca 0x31c27f89190a4e 0x38441a80231206) (w 0x2f5c095404995d6 0xf5c10c84a90026 0x13fc024892101bf 0x8c5758903018e))) (q (q (w 0x7cc4cd40238a4e 0x186447d40498946 0x27a40c6831e818f 0x4641df87410132) (w 0x266071830515fe 0x38624c897f0af1 0x1560ac80550c35 0x103c50289bf0c4d)) (q (w 0x9242d68a2304a2 0x35542608b7706d2 0x15403480f5062e 0xbc32b82fb0972) (w 0x9a411783c68317 0x6360088159027a 0x16b424884850c4d 0x288c5bb83690f8a)))) (q (q (q (w 0x1a407a83170982 0x62c27a8955031a 0x12e432b802f164e 0x92430d402f85f6) (w 0x7fc74c8077071e 0xc413440f58022 0x174c48a82510642 0x15427a418b85f6)) (q (w 0x12e40c58b27021a 0x6c202aca5d116a 0x2dea0c6c39703fe 0x128c28d85ff0ba6) (w 0x132c271818d0fe6 0xf0c320864b1ace 0x4f41a683a1078e 0x2c9c086841502b2))) (q (q (w 0x22d40ee84b90316 0x44486805514ba 0x240c345805512aa 0x94432a4055921a) (w 0xbc48680551aaa 0x240c3458a5d116a 0x8c46485270ab6 0x20544818533106a)) (q (w 0x22c257402f95d6 0x18941598407090e 0xe5c2fb822f0e26 0x66c059405585f6) (w 0x1a6c325838f0522 0x2c641d885e70c1e 0x20c2ba85770bea 0x1acc02a8c2d078a))))) (q (q (q (q (w 0x272a02ac01105f6 0x3afc4a383770776 0x2ce08c84411dd2 0x2cc77483851d7d) (w 0x3862059c1190882 0x39c20c5c063046e 0x240c299883500aa 0x24841fd89150a4e)) (q (w 0x2bac01188c9005e 0x1562b489ca805f 0x133c112801509e5 0x5600884b91a3a) (w 0x226c09f83c307dd 0x34c29280cd02fe 0x1f1400a863b169e 0x1d942c8848b0952))) (q (q (w 0x1af429384b909ee 0x8c46482fb005e 0x34e0088a76802b 0x5409fc2030ec9) (w 0x8c464802f0d7a 0xb941928e72802b 0x8c464802f002a 0x9441e3828e82ff)) (q (w 0x26445a418d8022 0x17e42348411031a 0x20d40e8817f0c5a 0xbec35e88150a4e) (w 0x152449080231192 0xbc00a82e50952 0x34c3a188b48133 0x248400a85490132)))) (q (q (q (w 0xbc01188c9102a 0xbc789802f020e 0xbe03c866a802b 0x5b40b38133003d) (w 0x3f40fd8099802a 0x240c29988351832 0x232400a814909ae 0x111c29f41078046)) (q (w 0x13fc04c84ff001a 0x232400a81070412 0x1af43b240998046 0x13fc35e82f4820f) (w 0x10bc29988be82ff 0x63601180150132 0x149c0c6861f1045 0x5404c842f0046))) (q (q (w 0x5600a80990e16 0x20d407181e90a55 0x28c0754023860a 0x20c2bb80690956) (w 0x1b5c65b8317055e 0x2d2034c0110696 0x20c02b84ab0112 0xb5c32687c480af)) (q (w 0x1a9c33b82af0c1a 0x1dc02b8dc9185a 0xf2c1068069164e 0x6d426984e70792) (w 0xbec56289210d66 0x20d44818023116a 0xd9a011c011102a 0x88c10e83230606)))))) (q (q (q (q (q (w 0x22d4128832104d2 0x2fac3e586db1a2e 0x8c1fd8921070e 0x240c40a883501c6) (w 0x287c68b402385f6 0x151429e801280d3 0xddc1c2872480ef 0x2bc0e085828113)) (q (w 0x1fcc0ee8e190946 0x1b2c39682e10133 0xeec372878f18fe 0xe1437b86fb0742) (w 0x5444a3836f06ee 0xf6c48c80151d7e 0x2484359811903ba 0x22452640a394ba))) (q (q (w 0x2641dd82e1052a 0x250c372878f1a9e 0x1bc437b86fb13d2 0x24643f98d710de6) (w 0x1acc1f940998232 0x2e0461240af83fe 0x2c416481870106 0x2bc1e283970116)) (q (w 0x1b1c397809903fe 0x39406e811d0d8a 0x239400a80a301b2 0x77418282fb07b6) (w 0x297449083fb122a 0x8c48188150022 0x24411682b28117 0x92418b8453021a)))) (q (q (q (w 0x99409e834f0696 0x1e3c37d814f021e 0x253c2c4836f0bd6 0xbec2ad866d188a) (w 0x1acc042409183ba 0x128c04840858022 0x21449087f31c32 0x156c13282f88123)) (q (w 0x24404cc0851242 0x2144908c4506de 0x2b2048c01503ba 0x1b7c04480290136) (w 0x38642518d71022e 0x1fcc0ee88e51232 0x1b9c04c809101ca 0x25441b7878f0df6))) (q (q (w 0x77400a8c4509c2 0x214490866d0ab6 0x2054011808b116a 0x6542c540239206) (w 0x252c3ab878f0b0a 0xa637986f90df6 0x1d443c38c8911e9 0xa41bf86d302a2)) (q (w 0x21600a88e503ea 0x4443b481bf024d 0x1614165878d0c22 0x552045c1f50052) (w 0x33c41d7806d1c82 0x1d644a588f507ca 0x374045878f0f0e 0xdfc014808501ca))))) (q (q (q (q (w 0x7d44728919002a 0x205401189031192 0xa60dc8bd88047 0xa42036c0110789) (w 0x441cf40858022 0x246008888a8117 0x27c204cc011071d 0x445a5409b8022)) (q (w 0x2be0088b1a8147 0x1122058c0110f9d 0x4461640b58022 0x44600885c081d7) (w 0x2ca208bc011191d 0x44279411d8022 0x4f600883c6824f 0xb9a0c3c0111071))) (q (q (w 0x4450b418d8022 0x66e00882a6832b 0x12220d8c0111715 0x441a141b98022) (w 0x7060088542837f 0x1ea20e4c0110f05 0x44597420d8022 0x89600884208433)) (q (w 0xbfa11bc0110bc9 0x4428342658022 0xa2e00882c684f3 0x8ca147c01108c9) (w 0x4436b42338022 0x4600883cc8523 0xe1c034866d02ad 0x8c00a883501c6)))) (q (q (q (w 0x8c35e813f102a 0x74401440699192 0x1b6c37d881501c6 0x1f044b387cb0e0e) (w 0xe1c00a866d0d0a 0x22d40698029906a 0x1a601188c900d2 0x13c05b82d71ad1)) (q (w 0xfd409e82af0562 0x1af4256820b0146 0x8c0348156809f 0x8c014815680d3) (w 0x24846798a708053 0x5427b854101be 0x1a41bf88150046 0x3c400f40238052))) (q (q (w 0x4ac61b866a8053 0x52460c84b90cc6 0x56413a406989ae 0x240c51888348147) (w 0x264c52640b7916a 0x99c3f982230946 0x19ac2a4801f00ae 0x198c12f85090266)) (q (w 0xbec00683cb00d2 0x232435988b5002a 0xe1c26b81491832 0x2dc490802303ae) (w 0x97a02bc8351206 0x1a6134827100e6 0x232441a83fb08c5 0x15e45a80571206))))))) (q (q (q (q (q (q (w 0x135c60c806f1639 0x15c07480230292 0x188a02bc8c90046 0xbec1fa87291d8e) (w 0x41a037c6bd0412 0x232402b80b78412 0x305c62940578046 0x90c3a880e70ce2)) (q (w 0x148c40281290246 0xeac6998a19124a 0xdf44728919002a 0x15c41a81ef060a) (w 0x2464375815681bf 0x37c4818057106a 0x311c41a40df922a 0x23c32640e780ae))) (q (q (w 0x3694148820f05e6 0x39c49080830272 0x343466a803300b2 0x52426b8c19163a) (w 0x22d409c805707b6 0xce481802301be 0x5479b89ef1241 0x16da02cc0230272)) (q (w 0x18fc324803b046a 0x16346818cc7021a 0xee27f81390ade 0x9ac3f981eb00b1) (w 0x4e441a805706fa 0xcc27f80df116a 0x18f460940598046 0x43c120843d0b92)))) (q (q (q (w 0x148c06c81a11432 0x8c27d84b90756 0x2484303830506fa 0x240c0f789190aca) (w 0x23e0198057106a 0x8c04780e91169 0x246437540338066 0x3a445a8057106a)) (q (w 0x16404b89210046 0x3b400f40338066 0x1e6a02bc16b02ce 0x15c099866b003e) (w 0x3c5c0418d0c80b3 0x3f41d381ad116a 0xcc0c480230292 0x13ec011408f83c6))) (q (q (w 0xcc0fd805881bf 0x1acc10c40598046 0x232406f805881cf 0x23a083ce3f01db) (w 0x240c076810701be 0x16602c88c8811f 0x3641bf87391c05 0x7f427f801502ca)) (q (w 0x7b433580230066 0x11140ef87f30a62 0x1640bd88b5002a 0xcc01184ff03fa) (w 0x5403d8920802b 0x23c27f805902fa 0x248202cc0230066 0xeac31a4015802a))))) (q (q (q (q (w 0x6240a4837f03c6 0x240c07683050066 0x16401180e9116a 0x16404b80148047) (w 0x4dc68140158046 0xdf40684023816a 0x5657580148067 0x166134889904e1)) (q (w 0x1fcc70c81e5029d 0x23e1c38e3680f7 0x2d442208ee91c6d 0x5140a840b59d5e) (w 0x125477484e881a3 0x238c2a88d190882 0x379206fc41b03ea 0x18dc6da40ed8452))) (q (q (w 0xf6c74e873f0de2 0x5447b811b06fe 0x16f44ed8c08820f 0xcf41db8273004e) (w 0x26544a5866d060a 0x1ddc53f8d16804f 0x54c37986f113d2 0x35c44958c968247)) (q (w 0x4ae1288de88253 0x5c422d849918f9 0x65c0cc858302ea 0x19c03583870a66) (w 0x246447280e3029e 0x155440a81dd0236 0x29320a2c01511ee 0x37460483850d5e)))) (q (q (q (w 0xcec120824300c6 0xed454a893b02a2 0x46c48c88e5060a 0x106c2aa881503ba) (w 0x232417d801511ee 0x160c5a0843a82a7 0x1fcc70c84a3029e 0xe14555868282af)) (q (w 0x17fc2f4849702e3 0x265436e866d04aa 0x7fc0da89210da2 0x51441a8153116a) (w 0x46c46488e505f6 0x106c2aa881503ba 0x1f540ab801511ee 0x1c1c4a587610f0a))) (q (q (w 0x298c3a386fb0db6 0x1df43ba87791282 0x46c48a841b038a 0x23dc2aa881503ba) (w 0x51600a857d0a16 0x251c6f3895d190d 0x54e2aa81dd0236 0x160c20c852f0165)) (q (w 0x298c4c6893d0abe 0x1b1438d8e050e8a 0x243424b843302a6 0x3abc49081c1008a) (w 0x239445a830514ba 0x20540ee811b1232 0x5447b85bb0aaa 0x54e0a288c905f6)))))) (q (q (q (q (q (w 0x1e9446b8a390d19 0x53c393876901ca 0x1f04378878510d2 0x19b45738b5119de) (w 0x174190892100c6 0x239417d815304a2 0x77408d88c91232 0x5142dd8555102a)) (q (w 0x2bea02ec01511ee 0x1bdc06c86570ec2 0x174c0aa8123121a 0x33241af84971c32) (w 0x100c35e874d1b52 0x106c54789210a82 0x46c48d88350406 0x232440a801511ee))) (q (q (w 0x107a091c05d1206 0x24840918e2b0316 0x246c41a841b151e 0x240c00a88f70236) (w 0x48e40a88c900ba 0x3644715803d1ce1 0x248435e85411b52 0x20d4101841b151e)) (q (w 0x5447b811b1236 0x7643f984ad1192 0x17448188150246 0x17fc51a8b4c807b) (w 0xf246e486a70c8e 0x91c49086330a92 0x25043ca8adf09ba 0x20d4071807b0de2)))) (q (q (q (w 0xf445a80d3009e 0x23dc08d89150836 0x240c35e8815002a 0xf646482fb00ba) (w 0x181413e82c50399 0x1a5c09286fd0f42 0x1f5c19d855f10c6 0x1d1c378870d14c6)) (q (w 0x2bfc20c8bd10e8a 0x46c547891b077e 0x277203dc5670cda 0x9a4018807d00a2) (w 0x22d41288321009e 0x16ec00e892100f6 0x5447b82fb007a 0x17448186bd102a))) (q (q (w 0x74404740319192 0x9a201ec11b01c6 0x7d4068405d84a2 0x33bc22b80b480f7) (w 0x24f44a0878506fe 0x245420d811b0aaa 0x5447b891911ca 0x2054018890303ea)) (q (w 0x23e29780b480fb 0x239445a81211986 0x7d42b188f71232 0x205400a803106fe) (w 0x12ec3218c5481a3 0x48e60385c90e22 0x9442978429180d 0x158c0688921016a))))) (q (q (q (q (w 0xdfc08d85550126 0x23dc48c88e500fa 0xc448181f5002a 0x944626407d902a) (w 0x245430386b11ab2 0x22d404981071242 0x20d412780e31d96 0x1f440a801511ee)) (q (w 0x2d62a4803106fe 0x8bc2da849715f1 0x174c48687130bee 0xa1460340d18836) (w 0x2454128860717ae 0x22d40d882f301a2 0x1bdc4a1876111c2 0x24843588bd50de2))) (q (q (w 0xc41bf88150126 0x34603e801511ee 0x386425682011b51 0x24c49086b101a2) (w 0x5447b80b51c9e 0xc41bf807d102a 0x19dc3e240b58a92 0x238405c88b481a3)) (q (w 0x105c20d8943122a 0x2f5449c89210de2 0x23dc727811b0126 0xc41bf8815002a) (w 0x3c6447b40b9816a 0x2054018837f002a 0x23dc01e88348063 0xf640a80b5002a)))) (q (q (q (w 0x8044d28e2b1b51 0xc449086b1007a 0x18c70c84ad05fa 0xc640a807d0172) (w 0x1a3a01ec7df02c5 0x2c0c2cb407d83f6 0x137c75c8e6508fa 0x259c40c898d048e)) (q (w 0x2fac3e087c91282 0x24842a988e50a66 0x9c205ac01511ee 0xbec30381c11426) (w 0xabc03640b98d66 0x8140578d8107ea 0x160c24b84a30fe6 0x245412389410f0a))) (q (q (w 0x1b635982fb0172 0x245431786070d0d 0x252c4a0824709b6 0x128c2c187870f0a) (w 0x1acc03685310fe6 0xc429981d7016a 0x5447b855505f6 0x22d407a87de80db)) (q (w 0x1f5460289490fe6 0x2be4a08a630f0a 0x2641298deb11cd 0xc84288802116e2) (w 0xbec0578247122a 0x7ec07e81630aaa 0x6a42ce40af91ee 0x7841d087f30f6a)))))))) (q (q (q (q (q (q (q (w 0x149c03b89c512d6 0x2be47b82fb015e 0x165a05ac2fb01cd 0x106c4b388191cca) (w 0x2d4436e87850a5e 0x78460288251496 0x2e633685550946 0x2e43f98531015d)) (q (w 0x1b441a80b51242 0xc400a88f711ca 0x204056406d9192 0x49473281bd1396) (w 0x25044b3892704ee 0x1da42e986e71296 0x1e3c3c387850a5e 0x301441289c501c2))) (q (q (w 0x14c43f984a303c2 0x7ec07e816300c6 0x23943368ac5106a 0xc42aa810f1232) (w 0x20600a88f7122a 0x6fc00f82ab04e1 0x1acc1e482eb0522 0x43c01880811242)) (q (w 0x5447b812d116a 0x224400f408185f6 0xbec040832104a2 0x5447b812d116a) (w 0xc4036810f1192 0x904298802080db 0x4b460283410fe6 0x1f5c3ea8747131a)))) (q (q (q (w 0x1f41f683a11262 0xc419b830505f6 0x154c036836f1192 0x1f600a88f71242) (w 0x1fcc29880870079 0x1f544c68c0501fa 0x1ed41d0813d1262 0xbec1c3883503f6)) (q (w 0x2324018807d116a 0x24842a9806d06de 0x20d201ec01511ee 0xc401e8387016a) (w 0x98201ec06d1192 0x22036c1f7131e 0x9d203ec5531aa2 0x206128834d0ece))) (q (q (w 0xf2043c0f10129 0x262a04ac9211b66 0x2b60f785330e3a 0x83448a80af8836) (w 0x22d42aa80950062 0x5447b803d00fe 0x5419388f68173 0xf40f188b5007a)) (q (w 0x39e1178e7081c7 0x10ec20585d31cb1 0x17ac073827100c6 0x1364179862f0d06) (w 0x252c4a0875f0522 0x1e1c3c28789021e 0xdfc2518c050dba 0x83448a841b007a))))) (q (q (q (q (w 0xc40718555012a 0x1b72073c01511ee 0x58c08787df0036 0x1fcc0fc853105fa) (w 0x245420d855501ce 0x5447b8095041a 0x2e441a80fd01c6 0x6e01e81e30062)) (q (w 0x18fc28e86bd0b35 0x150422380fd0372 0x240c46482090a0a 0x240c0378030807b) (w 0x1a2037c8c90036 0xe4c155806f003a 0x1ca4691835d0b3e 0x240c01886bd05f6))) (q (q (w 0xc401e88c90036 0x1184715403d8036 0x23da034c5950b36 0x22d401e801500fe) (w 0x2484358806880df 0x23843a387d7170e 0x20d40fe85410576 0x5447b850500de)) (q (w 0x22d400d89030062 0x4c400f403d807a 0x240c221803080d3 0x21a037c03d0036) (w 0xf428281690146 0x1fe018801b1206 0x14d416f870f03a5 0x159c5b38b850fae)))) (q (q (q (w 0x1a9204ac3b3170e 0x99c1a3825d01a2 0x38ac0d882f3045a 0x27c04a89210d62) (w 0xdf403f810f0fbe 0x81c0fe87f3106a 0x2464472846f039e 0x1bc464801511ee)) (q (w 0x6c481803d0a0a 0xd6c4e5407f8062 0xb7416f870f013a 0x1f5c3e8852d0a6a) (w 0x2e1c5b3866d170a 0x2561bf81df0766 0x14642b6851d0b21 0x1ac414882830306))) (q (q (w 0x7f441a80951242 0x1fcc06b816702de 0x3c425e8131062e 0x1fc00f80790a62) (w 0x23dc48c88e50a0a 0xf400d8903002a 0x6e03788c90062 0x2022018c1d50125)) (q (w 0x14c4237403d9436 0x33fc45e406f840e 0x1fe00d8653002a 0x1fa04ac55701c1) (w 0x32d4476407f9b66 0x1fe00a801b00fe 0x194c03f8cd111f1 0x16203fc01b002a)))))) (q (q (q (q (q (w 0x16fc42c409d8502 0x27e2a989411032 0x9a05cca9d0035 0x1bc439a87470faa) (w 0x27c3be877514c6 0x154c64e81211b2a 0x3a0433240278cda 0x242c46083a1051a)) (q (w 0x43c2e98967124e 0x128c64b86dd0f0a 0x230c20d855303e6 0x5c425f40d1801e) (w 0x34b47a682550bfe 0x127c4a587850faa 0x1dd44a08a63092e 0x46c0ee8adf0dba))) (q (q (w 0x228c06887e505fa 0x231445c841b004e 0x19b400d800f1186 0x22fc03f88cb0aa6) (w 0x6c05c86ab0d72 0x27b4013c01b196a 0x1cdc16540d180fe 0x45408f80df0a5e)) (q (w 0x1ee1bf81f500f6 0x110424c840d07d5 0x394774814b0eba 0x241400a8afc81af) (w 0x2e435586b701a2 0x23c32840e18036 0xdfc48e88e901c2 0x24140fa841b11c6)))) (q (q (q (w 0x34448b80270d6e 0x6c05c86ab001e 0x17c4076408f80fe 0x29d43c387170bda) (w 0x14bc24f82cb0d9a 0xdfc03d80df01ca 0x193c3fa407b83ea 0x23a4274804900c6)) (q (w 0xa642978035123a 0x35c1bf841b03ea 0x47c03d82990a5e 0x106c471808f022a) (w 0x245c48e837f03ea 0x1adc06888e9120a 0x3c01380b90d56 0x15fc013c07f0036))) (q (q (w 0x1f0c40b40498036 0x9c024801b1b66 0x1b62024c01b1066 0x6c00a8027196a) (w 0x6e53e80158092 0x5414e80e5025d 0x1261248348804f 0x1ee41085c30fc5)) (q (w 0x1fe41785c30fe1 0x23e4578ccf1159 0x23e205cc3391145 0x5c45b40d182be) (w 0x192c1b340d79152 0x186c134821d04b2 0x23c206fc25105f6 0x3032070c917002e))))) (q (q (q (q (w 0x10fc49a40e38676 0x165a072c749096e 0x24c4294847b0586 0x13846878869132a) (w 0x1ecc4a5866d0ab6 0x1ee44c687b112ce 0x22ac073c0150cbe 0x22e2076c0030036)) (q (w 0x236446680df1b66 0x134445f40e781ce 0x234447e88ed01be 0x5432f80ed01ce) (w 0x5416688bc81cf 0x80c105807a81db 0x1eec37d86bd0eca 0x228a03dc0150cbe))) (q (q (w 0x6c454807b09a2 0x39c00a865f0006 0x37c027807e8037 0x3b42a682fb01a6) (w 0x5432f87bb0df6 0x1d642ec801b01ce 0x6e00a865f0f76 0x1ec408d856701c5)) (q (w 0x5432f87bb0df6 0x22fc3648ae6809f 0x13a03dc3371186 0x1ec44a08d4307fe) (w 0x6e00d80150cbe 0x22f2027c3fd11a1 0x23e203fc8cb002e 0x2ca071c18d01be)))) (q (q (q (w 0x153c2ac82cb0b5e 0x247455c810103ba 0xc1400180d1002e 0x1ee44c686fb0e8e) (w 0x38c06b865f0f76 0x4fa059c01500fe 0x20dc05989050d7a 0x197c3dd86db13ee)) (q (w 0x5c03f80e301ae 0x6c070801501a2 0x5c48240b3802a 0x14dc47740e791da) (w 0x147c30380d70bae 0x5447988cd11f2 0x21452f8e3281db 0xd423f86570b6e))) (q (q (w 0x35c2d1821b06c2 0x23a448e851f11d6 0x5407080ed002e 0x172059c01b0166) (w 0x1ec401388b7006a 0x5432f87bb0e8e 0x34ea013c8e9122e 0x34c10188b715ca)) (q (w 0xbec01389050d7a 0x1eec3a388cb106e 0x352013c0150cbe 0x244446c88fd07ba) (w 0xeec026405d8376 0x34ec55c886309be 0x21544578549060a 0xf5406982030a82))))))) (q (q (q (q (q (q (w 0x1d1c46c88c3105e 0x25045e5805d0236 0x1bec6f780270f62 0x1ee44c6801b0f76) (w 0x13600a80b30cbe 0x4c20c8455181d 0x22142a4857309be 0x2f5c00e88c51172)) (q (w 0x2f2c02e86b1009a 0x157c08d833b004e 0x1eec37d801b1bde 0x1ee44c687b11282) (w 0x6e00a80b30cbe 0x42406e83af000d 0x19c5fe83df07ca 0x76c718833b1d66))) (q (q (w 0x6c1bf811b17aa 0x1eec36d86fb0eb2 0x2cc32f87b31296 0x12a400c4007802a) (w 0x23cc00b891c8033 0x542ea80068037 0x45718a6c800f 0xef404487150452)) (q (w 0x1b6c68b82d50cda 0x27043dd87b10e8e 0x5c40b88110cbe 0x1c40080151012) (w 0x200c06f80150bae 0x9e003880f1012 0x20040138f150029 0x205c407880301be)))) (q (q (q (w 0x540038809002e 0x205c05384d0804f 0x9c32f8015002e 0x9e0038809002a) (w 0x84431c80c301c9 0x2141a9872504fe 0xc1c3cf804d88fe 0x1ec436d8967077a)) (q (w 0x204432f87bb0f66 0x37c4008305004e 0x203c33685a30436 0x544048017102e) (w 0x541e085d7000e 0x200478a80071006 0x205c407880301be 0x1c00a8809002e))) (q (q (w 0xdec023895a804f 0x205c3818026808f 0x29c00a8809002e 0x1764138027800e) (w 0xd240958e430e21 0x2004128844b0642 0x135c02e880305f6 0x1760138007101e)) (q (w 0x125c3908a9b0375 0x32043128d35003a 0x181c0e086b3008a 0x1eec3a3880305f6) (w 0x135c32f87b9131a 0x540138007101e 0x11402e8816808b 0x9c2c78045800e))))) (q (q (q (q (w 0x129c022405d802a 0x48a022c015004e 0x2263038251093a 0x205c04480451001) (w 0x203c01384d700ba 0x542ea8007002a 0xeb41dc8a6a800f 0x243c00b88ee804f)) (q (w 0x20dc00b8828808b 0x2266c5801480bb 0x22f2059c52f1e39 0xce2061c8ed05ee) (w 0x3a44d440d3814e 0x547478007002a 0x12346cf808081ab 0x1c29b825b0f3a))) (q (q (w 0x3bcc1d988a681bb 0xe43f88013064a 0x4e427f803b04d6 0x37447e80e111e2) (w 0xe6003801501aa 0xdfc778817f1181 0xee00a8007070e 0x252c02582730b71)) (q (w 0x1f5c3e887470db6 0x4cc09385491262 0x29c00f8079017a 0x19b418280070292) (w 0x73c2b28ef081ab 0x1c00a816513f6 0x1d0414a82f081bb 0x37408780a1143a)))) (q (q (q (w 0x1004701831d0056 0x286484866d060a 0x3540508a811181 0x21c1df85d70076) (w 0x27e425c8a27055a 0x13fc00b88eb0072 0xb4400a89a9000e 0xee00a8e8f002a)) (q (w 0x29ac02580051385 0x1d643a383bd008e 0x17ac52987cb0f82 0xc7418f8223199e) (w 0x541d6837f0802 0x169c0038149014e 0x1ca2050c66d060a 0x1af40dc8d230c46))) (q (q (w 0x356206ac00705f6 0xa1c25280dd8516 0x23e44e486b10812 0x11fc06a88bd0142) (w 0x1db445488f30cae 0x28601c803b000e 0x21c08689e30985 0x11fc25c8085144e)) (q (w 0xd8427f86570cea 0x39600385a30436 0x28241b28dad1055 0x86c33a84fb009a) (w 0x259c3d983050b46 0x52405384ed117e 0xef4183879f000e 0x1eec36d866d0f62)))))) (q (q (q (q (q (w 0x39c78a85a70cbe 0x394455801511fe 0x13601c80a10076 0x11c02580051bc1) (w 0xfc418f87510e82 0x29c1d6837f0802 0x5418280070292 0x2dc46140058cda)) (q (w 0x169c32b84b9000a 0x22bc00384ff1222 0x13447e80e111e2 0x1601c80150076) (w 0x4dc00f879b0219 0x14ea01cc0570266 0x1af42238729047e 0x1e407c403b85f6))) (q (q (w 0x13600380571d36 0x15e252857301b9 0x20201cc039000d 0x24a050c0070162) (w 0x4c4043801f1452 0xdfc4fc8081026a 0x68c0038505002a 0x3bba049c005000e)) (q (w 0x1c0d180150886 0x2c401d88a28163 0x24c003868b0346 0xee0028827000a) (w 0x1c00a820d11d5 0x9b2049c01513f2 0x20401a8131003e 0xd60038251041a)))) (q (q (q (w 0x1ac43ee81cf0ec5 0x1414475832717ae 0xec0498015000e 0x2c600280070346) (w 0x24a05bc6b5043d 0x2dc47540938076 0xcdc00380151dde 0x68c01d80b10126)) (q (w 0x45a01dc005000e 0x28430480cf06be 0x195c29b825b0102 0x24e00385050cea) (w 0x1c0a480a70e05 0x209c45140a1802a 0x195c23f809301aa 0x1c00281a30076))) (q (q (w 0x15c3e340938142 0x129c45b40578d62 0x24c00a803500ae 0x1400381a30076) (w 0x15c06a88ca8143 0x5aa058c65708fe 0xa600381670052 0x68c04980a10161)) (q (w 0xee01d8005000e 0x1e5a049c0151d1e 0x1e642f986310926 0x4246e08e570e2a) (w 0x1bc3f881df114e 0x169c1bf85051222 0x252c3dd86db0eb2 0x68c049865f0f66))))) (q (q (q (q (w 0x54002803b000e 0x1bc47088ae80df 0xec32f87bb0e8e 0x245a037c005002a) (w 0x110c4578827016e 0x68c01d806f1186 0x34a01dc007000a 0x5401b80070292)) (q (w 0x4e436a816880df 0x13ec55680870127 0x1bc01a80d68143 0x1be2dd803b002a) (w 0xdfc6b281090ee1 0x540038149014e 0x78c2aa845703c6 0x26343dd86db0eb2))) (q (q (w 0x1ecc4a582cf0f72 0x1bc2dd803b0cbe 0xea037c01507b6 0x36f401d40b1948a) (w 0x33e03780150b76 0x1d643a383450075 0x33c00d865f0f76 0x33e00a806f0b76)) (q (w 0x52418e80bf063d 0x13ec58040bf800e 0xb0434a854915fa 0x41405f8371004e) (w 0xcc0238a2b0096 0x1d643a386db12ce 0x34443dd87b1021e 0x16ec01d80070cbe)))) (q (q (q (w 0xeb43458015060a 0x33c33f80cf00de 0x1bc00a85bb0076 0x333c2eb8044804f) (w 0x12cc6f285eb0446 0x1ecc4a58533070e 0x542dd803b0cbe 0xf9c27d80388067)) (q (w 0x172023c00703f6 0x9c03f80470066 0x4bc3d84033802a 0x1d1c0038149014e) (w 0x5401d865f0f76 0x5246a68ee0808f 0x1ec44a08747000e 0xc1418f831d0056))) (q (q (w 0x5432f87bb0db6 0xec00a830b0aaa 0x16ec02380328057 0x25947608af4808f) (w 0x197c3dd8747025a 0x11c000804b802a 0xac1bb8385118a 0x62dd80270066)) (q (w 0xc142aa8d4d0095 0x1ec44a087bb0e8e 0xe1400a803b0cbe 0x16ec019802b06ee) (w 0x247405a88308057 0x1c18580010056 0x542dd803b0066 0x232c10688a28003))))))))) (q (q (q (q (q (q (q (q (w 0xae00380270002 0xd445b81c113f1 0x4015801509ae 0x35c071807e8057) (w 0x9c00a80010056 0x202015c81b0003 0x5477786750f7a 0xac01388a3000e)) (q (w 0x10c40d581ae8067 0x43c0a384df019a 0x14c4010816304a6 0x28dc4c68c050fc6) (w 0xe8449887d30faa 0x42a984d707da 0xac17d85bb0076 0xcc00381fb01fa))) (q (q (w 0xb641f4862a806b 0x17346a5848f0906 0x264288860b0cde 0xac26b8821006a) (w 0xc82015c03305f6 0xbec015808100d2 0x45628033000e 0xea015c5bb0076)) (q (w 0x400a85bb1b16 0xd60fd80388067 0xe645e80a11145 0x1c040815d0c35) (w 0x20a40fd804d04a2 0x16ec01d88a9158a 0xac01980390002 0x2082023c007004e)))) (q (q (q (w 0x21c0498ac5006a 0xec02384fb001a 0xcc01c80010b76 0x600380270056) (w 0x175400080b11185 0x2d4417400d802a 0x1c00a89170616 0x3400a85d50002)) (q (w 0x5405b8ef4804f 0x9c3b68001000e 0x3619b8007001a 0x400685d501c1) (w 0x1a4014400d802a 0x3bca013c00708de 0x1dfa015c0150002 0x1b6c4a5898d03c6))) (q (q (w 0x1eec3d987b90eb2 0x29c488803b0cbe 0x5400080070292 0x5401585d506fe) (w 0x340008b548057 0x1094086400d802a 0xbec33082eb003e 0x540068e8f1dea)) (q (w 0x36003802b0002 0x34000882716a9 0x92404c401f802a 0x2e3c1d087b5069e) (w 0x1fc4602878512ce 0x1c000853102ba 0x4d437140338aa6 0xcc0b182710262))))) (q (q (q (q (w 0x3c1402f81fb004e 0x52474782fb158a 0x175400a80070002 0xac221876d002a) (w 0x36003801f001a 0x3400a80010dc1 0x542ea8004801b 0x3bd2002c00d09ae)) (q (w 0x3400b80010112 0x45aa8005002a 0x5840514005802a 0x427d8029163a) (w 0x3400380050272 0x40c35680228003 0x420984b909f6 0x21400085fa800b))) (q (q (w 0xd8410d86151c66 0x41c685a31142 0xaa425e8a58800f 0x3c346df838d0cea) (w 0x16ac086400d8002 0x7e082826e802b 0x1f8200dc01b04dd 0x4174824b00e2)) (q (w 0x9e08582b88047 0xa640883391029 0x4c086851306e5 0x13ec10b84130b9e) (w 0x8ac4044005800a 0xe3400240138002 0x126c002c0010b32 0x4c2cc8007080e)))) (q (q (q (w 0x23400240138002 0x82c39840058002 0x2174134805904e2 0x1c17d86bd0eca) (w 0x1600080050b32 0x40e4891f0739 0x205433f88028057 0x4e40d80128067)) (q (w 0x9c402987230029 0xe3417d885d04d2 0xaa00ac0010b32 0x19642a5832b0622) (w 0x403081030b32 0x20246de880a8057 0x20540098817002e 0x5440140358056))) (q (q (w 0xd60158035002b 0x1d1c02b8ed9101d 0x197c3d889410f76 0x5440b80171012) (w 0xac40a8013006a 0x1dca01acaed0027 0xc6445f4039847a 0x4c32f87bb066e)) (q (w 0xbec6cb82688077 0x1d1c2cc80350076 0x4009865f0f76 0x23e40e0800c806b) (w 0xd42ea80e1000e 0x43db40358026 0xcf406c8a0a8077 0x9a403182410f7e)))))) (q (q (q (q (q (w 0x16641c682fb04e2 0x2f2a023c0010242 0x1ec44a087bb0df6 0x12e32f87b9131a) (w 0x23f2026c013006a 0x11c45f800d0fd2 0x1ec440d804d120a 0x197c3dd86fb0e8e)) (q (w 0xd601a84d70026 0x1eec3ac801f0035 0x6e32f87b112ce 0x6c06180a51de5) (w 0x7e00980350afa 0xbda013c001004d 0xd419b801f000a 0x76c1d58bb8803f))) (q (q (w 0x17632f8b9d009b 0x17e13282570109 0x1fe44ab81911045 0x17c188828901b2) (w 0x294c1b78221021a 0x2b842f583a114d2 0x230c667867508fe 0x17e00085990baa)) (q (w 0x17c46580571de5 0x1d1c3d8804700ba 0x1ecc4a587bb0df6 0xd4009801f0cbe) (w 0xd6026865e803f 0x29ca023c1190025 0x19c00587e1061a 0x5540a8802500c6)))) (q (q (q (w 0x7d419b8003008e 0x1fe428b82650026 0x166400f8835071a 0x396c72a404d8002) (w 0x1e3c17789fd17f2 0x1bec4a589670eae 0x13437986f10df2 0xeb448c83370006)) (q (w 0x245433681f5012a 0x201400f8013000e 0x7c481866d075a 0x232401d868e809b) (w 0x7c4818337009a 0x151a026c0010b32 0x1f8405e88e700b6 0x19c70c800b007e))) (q (q (w 0x5540a8802500c6 0x12e400983370006 0x1fe428b8265000e 0x166400f8835071a) (w 0x90c53c403f8002 0x2ba40c086111906 0x7d416583370006 0x1bec4a187570f1e)) (q (w 0x187401f86f10df2 0x1c48a8919008e 0x7c2cc84070106 0xfe000801303ea) (w 0x90402dc9b715d1 0x1f8202ec3830026 0x40318e1905fa 0x7d4023815480bf))))) (q (q (q (q (w 0x7c01f805d00be 0xea427e40478026 0x1a2400482cb0746 0x17f44a587570f1e) (w 0x11c37986f90df6 0x7d401f85330706 0x3aa004c0130b4e 0x2446482fb013a)) (q (w 0x1c02689210106 0x240c2cc8337080e 0xb2004c001003e 0x102c06c829f0546) (w 0x133c06286cf00be 0xe2c12082450822 0xcfc293852d0a6a 0x44c08c877b140e))) (q (q (w 0x1d3c3aa894312ce 0xf7c61986010c06 0x169c33683ad1e3e 0x12e448c8003071a) (w 0x4c0a4824f09ee 0xcdc00288c90706 0x245400487ab106a 0x400f88f7000e)) (q (w 0x3cac0ca8220800b 0x143c78d8f1111ce 0xb9400289210d62 0x12e42cc8407000e) (w 0x23dc00484f7004e 0x2a002c001003e 0x3b5c41e8eaf00d6 0xcdc00185551276)))) (q (q (q (w 0x1e481800103ea 0x252c032829b0d11 0x1e2c3c787870eb2 0x349c21c80db0472) (w 0xcdc0018155004a 0x14cc09081f50c3a 0xb2c2ed40098706 0x17f44a5878f0d12)) (q (w 0xe0c00486f30df6 0x245420d80070a66 0xcdc00185a7001a 0x24841ed84d71232) (w 0x7d45a88cef1ea2 0x240c00980050242 0x401c4007803e 0x9c470b82688013))) (q (q (w 0x166400482fb10ba 0x364648001071a 0x3aca003c01f000e 0x33243f983ab16c2) (w 0x150440d89211c56 0x1ddc51640278242 0x4840138c21005b 0x1420d81491c9e)) (q (w 0x166420383ab0026 0x4e000801f000e 0x4c48a80571e85 0x34003801f000a) (w 0x11642ed4005803e 0x8e43768a690542 0x1e3368bf70a66 0xefc2b38e6d0629))))))) (q (q (q (q (q (q (w 0x14a42ea8596801b 0x21a42c283eb1e9a 0x1ecc4a585531a5a 0x1ee44c687b112ce) (w 0x32c77c40138cda 0x14000802b1002 0xc01d80b8803f 0x35c2cc88ab1162)) (q (w 0x1a013c001000a 0x2634013882103d2 0x1ec43dc894b12ce 0x169c06b865f0f66) (w 0x14455801f0006 0x14455801f0096 0xdbc3888288800f 0x214529866f0c16))) (q (q (w 0x22bc047847f0bd6 0x1fe41c685170b4e 0x43200fc0010b32 0x9c4134885d00a6) (w 0x3cc17d872a804f 0xdbc5c482211146 0x17ac45b8a53003e 0x2d54047867500ae)) (q (w 0x197c3d9894b0baa 0x1c00285a70b32 0x66c58340078002 0x7e0ac826904da) (w 0x12d4004831b021a 0x4187838d0b32 0x9a003c0070057 0xe342cc800905f6)))) (q (q (q (w 0x7c47340278002 0x166425a80090636 0x1445a830f071a 0x3c9a002c001000e) (w 0x2bac01e40078ab6 0x1200fc0050cba 0x2c24002403995d6 0xc443108278807f)) (q (w 0x152c1848a9f0b66 0x314424a8c2901b2 0x250c4c681130596 0x30cc1ef874f0eae) (w 0x334447c866d075a 0x217408681f511e6 0xe342cc80050012 0x1664426836f0002))) (q (q (w 0x140c47688a90006 0x7c01c8005007e 0x85413c401f8002 0x213401cc32d0122) (w 0x22f442e810d0cce 0xe342cc8aeb0012 0x7e00f8001000a 0x1f64011c0230115)) (q (w 0x154c03e806d0fee 0xe34004810d075a 0x1664426836f10ba 0x1b643e1800f101e) (w 0x4002850309ae 0x11c6688816808f 0x1f0c00f838d1002 0x11e0008005007e))))) (q (q (q (q (w 0x1f0c113802303e1 0xe342cc8009021a 0x8e000800510ba 0xeb42ef8ed30059) (w 0xba413c402d8242 0x12e000808b0722 0xb6c17e8ab30f15 0x12c41b8b6900b2)) (q (w 0x21340078cd1120a 0x4341ed803f0a06 0x21741c685990012 0xb4026c001000a) (w 0x11c1b7801f001e 0x166442685030046 0x8e0008005007e 0x154c056804b1041))) (q (q (w 0x22bc455804d0836 0x2174281810d0046 0x166401f8009109a 0x14007801f071a) (w 0x1f0c00a40238002 0x208a00ac023000a 0x154c025809f13aa 0xfc465810d109a)) (q (w 0x3344004885d1186 0x3c1c68599004e 0x7c00a81210046 0x22fa00ac001000a) (w 0x2174281810d0072 0x166401f8009109a 0x540008005071a 0x9c45140058046)))) (q (q (q (w 0x160158023000a 0x440480611179 0x7e0008308802b 0xcba011c0010625) (w 0x419540278002 0xb600087f88057 0x3fa01cc00101ed 0x4085403f8002)) (q (w 0x12e0008332808f 0xc3a026c0010669 0x418840538002 0x166000839880af) (w 0x13c202ec0010961 0x427c405f8002 0x1a6000886480cb 0x1682036c00104f5))) (q (q (w 0x4005406f8002 0x1c600081108017 0x85a03ec0010a29 0x4377407f8002) (w 0x20e000874a8103 0x1eaa043c001030d 0x40a140898002 0x23600088508117)) (q (w 0x2292047c0010339 0x42e240918002 0x26600087228127 0xc0204ec001127d) (w 0x40a0409f8002 0x28e0008b368143 0x3ea052c0011259 0x408140a78002)))))) (q (q (q (q (q (w 0x2c600080c8815b 0xe6a05ac0010729 0x403040b78002 0x2e600085a880c3) (w 0x8c205fc0010475 0x403a40c38002 0x316000821280eb 0x172a064c00106f1)) (q (w 0x407740cb8002 0x33e00084a0819b 0x9e2069c0010449 0x435640d58002) (w 0x376000828e81af 0x8ca070c0010499 0x432240e38002 0x3a6000868081cb))) (q (q (w 0x42075c0010dd1 0x393c56c40018002 0x2d401140118292 0x197c18c87ba81db) (w 0x3c602b808481df 0x3ce40a8c6b1005 0x3d64618c6b1229 0x240a07bc19f11ed)) (q (w 0xbc0b340e781ce 0x13fc05381fd0196 0x202c0d180e6805f 0xa60148802814f) (w 0x27c06481a702d9 0x2b425c804d1876 0x27e002807f09f6 0x32e03f85271ead)))) (q (q (q (w 0x3e634588db038d 0x32c07589f31045 0x1fc293866d013e 0xce2014c0030052) (w 0xa445e803d11e6 0x108c3c040298006 0x20ac44f807711fa 0x2f6c4ff85490bda)) (q (w 0x19b4498865b173a 0x252c03f8527075a 0x197c3d889670f66 0x22fc405800511f6) (w 0xa4455890311da 0x259c07c40298006 0x2792065c65f0f62 0xb8c0bb80a90a52))) (q (q (w 0x1b2c13f872d0dfe 0x29540898be70396 0xe043a787470e1e 0x34a430e8ad50fae) (w 0x156c4a48007100a 0x22d448c83ad0232 0x1e0fa866d0196 0x1c4518aed1191)) (q (w 0x3bc45f40078052 0x1e01480071206 0x134048807d0219 0x70c19b81788053) (w 0xe4023810c80fb 0x11c061801e8153 0xe4049401f809a 0x38400f8b27021a))))) (q (q (q (q (w 0x1c029807d009a 0x233419c88f680fb 0x1c19b803700fa 0xe409d8092806f) (w 0x14c070801f021a 0xdc4768039809a 0xe445e4037800e 0xb42003c007006e)) (q (w 0x2ac0aa4037800a 0x1d3c378858907c6 0x7d41d68ad512be 0x2ae0028eee80fb) (w 0x2141258e131d15 0x8c05c810d00ae 0x2d406280c30122 0x134030802d0076))) (q (q (w 0x30c0154057800a 0x38407180288057 0x27cc075402980a6 0x1fdc33685330052) (w 0x15e03083db00ae 0xae08680470055 0x140148aed13f1 0x3b2023c00700ae)) (q (w 0x186a02bc04d005a 0x15c415831500c6 0x3d2c36183030482 0x197c3dd86fb0e8e) (w 0xaa042c0611016 0x214455402b8122 0x26a400380470052 0x30c2354047800a)))) (q (q (q (w 0xb401d806d0366 0x34a45db816f0a4e 0x7742ad8119077e 0x1405a8061102a) (w 0xcdc481868f1206 0x1b401488b480db 0x1e003804711ee 0x22ba023c5d31185)) (q (w 0x2bac003406d8ba6 0xc0c63d873c810b 0xe043a3898d0046 0x1f5c3ea836f06ea) (w 0x233402589a71866 0x3dc33681f511e6 0x197450d8809075a 0x246003802d0ab6))) (q (q (w 0x128c399829b05c5 0x266405983e1144a 0xd2457e8a870742 0xad4124809506de) (w 0x1a2c01680710046 0x7d447988cd0096 0x3dc3368a1b1012 0x24445480530cba)) (q (w 0x2460038085117a 0x1400784371019 0x11e02388c0812b 0x14cc53889230f91) (w 0x286c4148e7714ca 0x1a2c0488085117a 0x1a042c0070cba 0x2de40428005018e)))))))) (q (q (q (q (w 0x19fc4604007800e 0x10aa042c005121a 0x212048c8350a66 0x1c2042c0070ba6) (w 0x2ce28880cf01e2 0x1fca055c67f0155 0x244059853104c2 0x24544d387d5131a)) (q (w 0x1c2a980ab1192 0xce04280070066 0x115c75c847917c9 0x257c4b0858905c6) (w 0x177c03e8297057a 0x26cc6d783ad03ea 0xc2a989191192 0xcc0ad8121066e))) (q (q (w 0x3340864033800e 0x241c45680bf01ca 0x27e203ec005009a 0x175c03e4085800a) (w 0x14c24e834880fb 0x1f4407880104a2 0x14738407d8baa 0x30c03c826c8123)) (q (w 0x2454128834d0fbe 0x205445a80530122 0x3a5203ec03300fa 0x252c4b3898d089a) (w 0x197c3d987b10f72 0x228c45681f50ba2 0x2ae002866d0aa6 0x1ec44a0804f0025)))) (q (q (q (w 0x4e00381f50cbe 0x1c402f82e9178d 0x1e144808823005a 0x1342ea88c300f6) (w 0x1402980070aa6 0x1f401980ab0026 0x4e34586bf000e 0x133463b8ea511a9)) (q (w 0xdbc4e285270a16 0xb4038802305d2 0x1c26b804d003e 0x19cc41a800500a6) (w 0x4c46488b503ea 0x1f40a4866d0d7e 0x1c2a9868b0066 0xce40d80068027))) (q (q (w 0x33a2027c7c30129 0x137c1a48a630742 0x106c038810f0492 0x241c45680530106) (w 0x17e002802d0d16 0x28404785eb19a5 0x841d08051144a 0x20c1248b6d0692)) (w 0xba41b789c500da 0x1a2c00f80710046 0x154c02f802d0292 0x21800a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114652855),(1,1491011),(2,229),(3,15033426006),(4,16375906451),(5,2435096330065307287556),(6,4685864838128323469320),(7,2040039),(8,74957828327448914023358472),(9,1117015865776136289),(10,117653516058648),(11,17114521721),(12,15101280465),(13,544982838274351129),(14,1153061707843379393),(15,1458309),(16,40546119266402883017688766984002732057),(17,134153036513428),(18,1261025489527685125),(19,12953559213),(20,14429986999),(21,1540230),(22,1286293),(23,9150598488684133294200),(24,572004985794428957),(25,15033425975),(26,4464503914743111843865),(27,15033376864),(28,14429978807),(29,12953354397),(30,117655797940248),(31,10268876933),(32,28412966787176825094217735),(33,1697904891965546503),(34,1026889992394014806),(35,126459139588160),(36,104465887019183),(37,2040053),(38,245),(39,2039832),(41,1499315),(42,2576128491667399616550149602787372),(43,12953469085),(44,134153036554404),(45,2398346975799004078105),(46,14430011545),(47,604184258198743066607683821622),(48,1581209),(50,9002875904114023432340),(52,1148555906574942356),(54,126456051834934),(55,15302590611),(56,11946803357),(57,10268778631),(58,12281454625),(59,14832746653),(60,10268778629),(63,14765711513),(64,972895727750684819),(66,12214804534),(67,123708011634848),(68,15101255837),(69,16711868569),(70,12617924761),(72,16643981415),(73,1098983874476818580),(75,140203236532439),(76,10000318488),(77,140200551833772),(78,12282282134),(79,14429692057),(81,12953510045),(82,15101288601),(83,1117015861346697240),(84,1220742),(86,1253525),(87,3800466180030908080157),(88,14765719685),(89,15503433864),(90,12953559197),(91,136904298913945),(93,972865490711117957),(97,1351813),(98,1417381),(99,136904500314208),(100,12617719941),(104,117656200593472),(105,140752992084128),(106,102266393886855),(107,14496727187),(110,140753864499383),(111,127008022995127),(115,1117015861346697302),(116,125351036977176),(121,8302003190660120182808),(122,8486515702028105990208),(134,9798992004),(142,9445746381770133455005),(148,436900842579345425),(172,12282290311),(185,1261055726365909009),(194,945824577910286261933985595408),(199,11806335077677747380245),(201,240180014953576495066407682068),(202,140751448563901),(210,77380624270623806024188077),(219,210015244378183),(220,134155519369369),(283,7047507517102942773384),(292,12282355879),(296,15503646887),(305,11208532105),(307,96768164659336),(338,11007041669),(374,1013416031648342176),(381,1581233),(382,1450129),(400,127005875372168),(480,125354527105048),(489,3579078225696647258134),(492,1144019321397625006),(520,1099002018902237380),(526,136354743910424),(552,1013416028762390664),(559,572023678968537113),(571,84122438541444),(590,860288144343244824),(655,4464589483686459007001),(656,544953148775776264),(664,10268844169),(668,1441187618577842201),(722,15436906723),(727,1261029338288168967),(728,100615582834820),(782,292766415063351318),(808,29319919527919614054105110),(810,136354877866085),(821,9150553418602596302968),(825,549492487161913373),(841,15237582629114357727294),(890,3449113),(892,3514649),(893,3547417),(902,3514655),(911,30830043577577798159613956),(931,3547447),(940,3547457),(941,175926222905361),(957,4685887361626099081248),(982,3210026233041032257544),(983,4949479940506231163900645418352788),(998,671102867079372822),(1037,8523538487),(1049,2089209),(1054,3468280650071422443539),(1141,139653278580857),(1152,1585320401456832537),(1182,1540284404713701401),(1184,3383639),(1185,3383607),(1189,3416445),(1193,4501460470880117825568),(1203,3383679),(1210,4501491978483175751712),(1213,9003038047444571160708),(1214,38387896273767753061204000),(1224,136354744500320),(1233,2251609936497299083896645445173292),(1236,125358687854678),(1239,544971293200875552),(1250,4685909894469454888992),(1256,66526963752989),(1269,3579060207452397240342),(1276,125356540370998),(1281,572007734573269021),(1286,436899747228819511),(1287,1441187617906565137),(1288,117655798063190),(1290,3579082729298288107545),(1299,8523368657784918974599),(1346,63473212966837899587181743815665393708),(1362,1153052361792815276),(1366,1040450275608289415),(1375,1126034062429315219),(1416,124809335308436),(1430,1261043633482833928),(1439,972865490711134341),(1444,127008023109798),(1468,2040001),(1482,1116978477548707933),(1486,66524816007197),(1498,14094708658023879335961),(1499,4685909895569302077472),(1515,140203236532443),(1523,1396146124343336982),(1532,1441221704109482016),(1533,108312969494662),(1535,10551758312384275628054),(1539,140203236311206),(1546,4095636594410358423596),(1548,119305065381912),(1553,614085362838499057492575682680),(1561,38387896201692564689485856),(1565,9003038047446651535492),(1568,67103352950441142543122578),(1586,29318849472630556088049689),(1595,130307430326404),(1626,2040033),(1633,29319919527919613383016470),(1640,17114800372),(1660,12617964804669589348377),(1669,4464404830053214715926),(1678,1098999269854691461),(1683,10330613566177009647636),(1690,9408879934463072927916),(1757,1860039978256965687),(1758,544988887064780855),(1804,1116971880478351369),(1834,58488181990141856815126896510853546016),(1837,14020966714974589665325),(1848,136354743648359),(1850,10330469431197724491796),(1853,1117016417478754424),(1858,1144040764491153529),(1863,15436906617),(1874,125358352932996),(1881,1261043631469543441),(1899,3468379734762796032020),(1911,125357211459648),(1912,125354795540508),(1923,3910970979345934680080),(1929,16711950551),(1932,572004985794428953),(1935,314473646274561299195126587417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722622 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x17c010805300d9 0x154c0fa804b001e 0x241c057882c8043 0x174c417405f800a) (w 0x154c010805f0ce6 0x11c027866d001e 0x4c002800f000e 0x18420e40138066)) (q (w 0xe244d14021800a 0x2edc4be865106aa 0x14cc1e98cc312a6 0xce336855303d2) (w 0xb402b80c312f5 0xee002804d0076 0x24f2023c0051de1 0x25044b38c15036e))) (q (q (w 0x1e1416183550712 0x24045db89c512fa 0x19b42a980470a66 0x11e0ee80070baa) (w 0x243441a811b0065 0xec02388e51232 0x18426b80210a16 0x2de400280070026)) (q (w 0x4e06380078026 0x4c00280071321 0x16ec7474007800a 0x23bc40680b7121a) (w 0x1eba009c005000e 0x13425c80ad014a 0x241c003800509fe 0x14477880d0026)))) (q (q (q (w 0x31042a48bb48027 0xcdc25c84f700de 0x259c00280070292 0x197c3dd87b10e8e) (w 0x86002801311de 0x84019cf131219 0x8600288ef000e 0x3acc4d78e5b0309)) (q (w 0x2741a4810f0742 0x14c336890904a2 0x252c37d85d5120e 0x2fe43d889670f66) (w 0x4c32f87bb0eb2 0x1401088ad00ea 0x4c06f88c08027 0x241c4778021115a))) (q (q (w 0x23bc01980050baa 0xc2009c005000e 0x6e441680218706 0x203400380e9009a) (w 0x117c018c013000a 0x206c00940338026 0x20b40b987ee808f 0x22b404380a30416)) (q (w 0x1bec01988c1008e 0xc4003865f0f76 0x1a009c0050026 0x14009890d196a) (w 0x11da018c5d70027 0x1fa019c16b167e 0xe0c0ea877b0a4e 0x22c003802f106a))))) (q (q (q (q (w 0xf6c01c88b4805f 0xbe003802f1e26 0xf40178f131029 0x692017c0070062) (w 0x2dc4644039804e 0x5401880f300c2 0x47200ac007005e 0x1af410180b505da)) (q (w 0xb6c190402f85f6 0x1d429089af00c6 0xd241d0834d021e 0x15201ec05304a2) (w 0x14d429685ef0582 0x25d402d8f1f1866 0x17fc2a48692808f 0x53431485910de2))) (q (q (w 0x2c406c8c771d4a 0x12e40268411099e 0x13e002800709ee 0x2ab42a48a851229) (w 0x133c68e80a91846 0x259c02684b909ee 0x14d429685ef0e9e 0x280c4ba83df0a4e)) (q (w 0x19b400383b30706 0x224003405591ca 0x280c30e804680af 0x4640e8866d0706) (w 0x39ec0274047877e 0x34c304820b1c32 0xe455285d301ea 0x744336868b05f6)))) (q (q (q (w 0x232435e83bf0232 0x239441a88b5008e 0xe600280071232 0xe402a80291191) (w 0x5402b883503a2 0x1c78980130062 0x4e01880131422 0x20d200ac04d0371)) (q (w 0x232400380150042 0x4c018881500c2 0xa640d80128043 0xe0c011802d1069) (w 0x14c78c804d06de 0x840188029116a 0xb4c1ec40238026 0x82c22883f507ee))) (q (q (w 0xcdc00680631c32 0x20d417d86bd0d16 0x22d2006c007005e 0x1af4026800d01ba) (w 0x8401880231192 0x1c65a8013000e 0x19ac01f80ba800f 0x8da006c0810066)) (q (w 0x2e7441640138186 0x1346de88fb0372 0x24340038005008a 0x86002880d000a) (w 0x8400289090a3d 0x14001890d115a 0x234064897a8043 0x1d3c0c74023800a)))))) (q (q (q (q (q (w 0x155450a8dbb1dae 0x9400540298756 0x36ec76b86f1107a 0x7d409085550052) (w 0x862e980208053 0xbe1ba83a307bd 0x20d41c181f518c9 0xce5ca8a0c8063)) (q (w 0xe60868069157d 0x9240ac80710132 0x13424e88170692 0xfe0038053003e) (w 0xfc05685b10125 0xfe029804d003e 0x842dd85a507b6 0xf3c0244045800a))) (q (q (w 0x2a401c404780a6 0x140038e848073 0xe602680388093 0xd2408787cd00c9) (w 0x1c401c8159069a 0x13400f8049008e 0x14c2dd85a507b6 0x14022802100ea)) (q (w 0x31411b80588043 0xd341a480510136 0x7c038803902b2 0x7e0238053009a) (w 0x8600280211ce1 0xe6002800711d5 0x1401c80171351 0x5477840459b7a)))) (q (q (q (w 0x1c0028045014e 0x2e7404280050782 0x6c022c00513f2 0x6e01c80171152) (w 0x33e201ac045006a 0x1c7c19e8637086a 0x342c01280db0086 0xd40f38e7502aa)) (q (w 0x1d1c00180210242 0x1ec44a087bb0df6 0x27e4022801b0cbe 0x27c40a401b800a) (w 0xa94107403591ee 0x30ec513800d17f6 0x306402e80ad01ae 0x248404b804d0972))) (q (q (w 0x1c002881511ee 0x8448a83db006a 0x283c72a400d8036 0x1d5c3c7875b005e) (w 0x153c2ac86f90df6 0x4640fa81291d66 0x2ffc060800a806b 0x64c386806b00ce)) (q (w 0x2f9c15b87450022 0xbc29c83811e0e 0xeac08c81f507be 0x6c48c88b5006a) (w 0x2f45fd40118006 0x2c03b8b11084e 0x2d242e48c0704ce 0x9412085af00c6))))) (q (q (q (q (w 0x1bd419f8d27165a 0x443a787531286 0xeac01a87f305fa 0x22d448c80030232) (w 0xb40c4860703ea 0x248447b809701ce 0x34010801b122a 0x3445a8031000e)) (q (w 0x248447b809701ce 0x1c010801b122a 0x105c09689ea8017 0x7dc2518263180e) (w 0x14c408687f30012 0x2484059807900e6 0x245440a804d116a 0x1c005801b0042))) (q (q (w 0x6c00588b50066 0x1bc40208b2c8013 0x242aa80291b76 0x6c00188b50016) (w 0x1a8c0ca80228007 0x13430386b10032 0x1a40528505015a 0xf6c40a8015015a)) (q (w 0x240c01089151242 0x26003801b0006 0xb6c17e8e190f59 0x1ac45eb80190c56) (w 0x8448a88b50c0e 0xc481800b1242 0xe00380090036 0x2600285a5007d)))) (q (q (q (w 0x16c403c80130191 0x9441a68349093a 0x245a004c0530012 0x1400385a5003e) (w 0xf6c0108009007a 0x449040098006 0x840048003122a 0x174c48b4001800e)) (q (w 0x1c4878001001e 0x60008833000a 0x1400388eb1241 0x140008eee8007) (w 0x3444e8882c8013 0x175c0038005002e 0x24030850b0076 0x15f40018001002e))) (q (q (w 0x31406a802a8017 0x245469a8283004e 0x2c46482fb0122 0x2e00280030002) (w 0x1acc01b801d1d1d 0x2c00480050006 0x1acc00e86548013 0x2448688c91206)) (q (w 0x1400580030002 0x12c66888ca8007 0x600380010006 0x8b790005) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h52 h58 h59 h62 h64 h79 h92 h106 h120 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3924,(R u1 Z3 1),(R u1 Z3 1)⟩,Z818,(R u37 (R u1 Z1678 1) 37),Z2823⟩,⟨⟨Z259,(R Z4027 u20 20),Z259,Z259⟩,(R u85 Z1060 85),(R u37 Z1974 37),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨(R u106 Z500 106),Z4136,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1229,Z2259,Z3452⟩,⟨(R (R Z666 u69 69) u79 79),(R u62 Z1515 62),(R (R Z2456 u44 44) u64 64),Z3742⟩⟩,⟨⟨⟨Z35,Z3945,Z35,Z35⟩,(R u85 (R u65 Z875 65) 85),Z1785,(R u120 Z2900 120)⟩,⟨⟨Z333,Z4049,Z333,Z333⟩,(R u21 Z1085 21),Z2026,(R Z3258 u123 123)⟩,⟨⟨Z522,Z4166,Z522,Z522⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2320 101),Z3517⟩,⟨Z701,Z1553,Z2511,Z3821⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3985,(R u1 Z89 1),(R u1 Z89 1)⟩,Z936,(R u37 (R Z1888 u5 5) 37),(R u121 Z2934 121)⟩,⟨⟨(R u1 Z411 1),Z4071,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1142 21),(R u121 Z2106 121),Z3317⟩,⟨(R Z560 u79 79),(R Z1367 u59 59),(R u106 Z2368 106),Z3574⟩,⟨(R u15 Z744 15),(R u15 Z1573 15),(R Z2620 u59 59),Z3873⟩⟩,⟨⟨⟨Z139,Z4005,Z139,Z139⟩,Z1016,(R u101 Z1932 101),(R (R Z3099 u116 116) u123 123)⟩,⟨⟨Z470,Z4093,Z470,Z470⟩,(R (R Z1204 u20 20) u56 56),(R Z2196 u59 59),Z3384⟩,⟨Z609,(R u85 Z1481 85),(R u15 Z2398 15),Z3656⟩,⟨(R u15 Z786 15),(R Z1630 u64 64),(R u37 (R u21 Z2720 21) 37),(R Z3900 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3930,(R u1 Z16 1),(R u1 Z16 1)⟩,Z822,(R u101 (R u65 Z1704 65) 101),(R u120 Z2838 120)⟩,⟨⟨Z286,(R Z4033 u20 20),Z286,Z286⟩,(R u85 Z1066 85),(R u101 Z1988 101),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R u106 Z504 106),Z4142,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u57 Z1245 57),Z2268,Z3460⟩,⟨Z671,(R u62 Z1520 62),(R (R Z2460 u44 44) u64 64),Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3951,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z906 u20 20),(R Z1812 u100 100),(R u120 Z2909 120)⟩,⟨⟨Z363,Z4055,Z363,Z363⟩,(R u85 Z1106 85),(R u120 Z2051 120),(R Z3263 u123 123)⟩,⟨(R u15 Z529 15),Z1334,(R u62 Z2332 62),Z3524⟩,⟨Z717,Z1558,(R u52 Z2554 52),Z3830⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3989,(R u1 Z99 1),(R u1 Z99 1)⟩,Z967,(R u101 Z1894 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z440 65),Z4076,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1157 85),(R u106 Z2158 106),Z3322⟩,⟨Z565,(R (R Z1389 u92 92) u123 123),Z2382,Z3591⟩,⟨(R u15 Z748 15),Z1586,(R (R Z2642 u116 116) u123 123),Z3878⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4011,(R u36 Z154 36),(R u36 Z154 36)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1937 101),(R (R (R Z3103 u92 92) u116 116) u123 123)⟩,⟨⟨(R Z481 u42 42),Z4101,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u120 Z1215 120),Z2211,Z3412⟩,⟨(R Z615 u92 92),(R u85 Z1490 85),(R u15 Z2402 15),Z3665⟩,⟨Z790,Z1636,(R u101 (R u85 Z2746 85) 101),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3934,(R u65 Z22 65),(R u65 Z22 65)⟩,Z830,(R u106 Z1756 106),Z2849⟩,⟨⟨Z290,Z4037,Z290,Z290⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u15 Z513 15),Z4148,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u121 Z1268 121),Z2299,Z3488⟩,⟨Z687,Z1532,Z2482,Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3955,(R u65 Z64 65),(R u65 Z64 65)⟩,Z923,(R u52 (R u36 Z1824 36) 52),(R u57 Z2925 57)⟩,⟨⟨Z400,Z4059,Z400,Z400⟩,(R u85 Z1111 85),Z2064,(R u120 Z3298 120)⟩,⟨Z541,(R Z1338 u92 92),Z2344,Z3547⟩,⟨Z721,Z1562,(R Z2588 u116 116),Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3997,(R u65 Z116 65),(R u65 Z116 65)⟩,Z971,(R u101 Z1901 101),(R u121 Z2974 121)⟩,⟨⟨(R u65 Z447 65),Z4085,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1168 85),(R u106 Z2167 106),Z3328⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1393 u123 123),Z2387,Z3615⟩,⟨(R u15 Z778 15),(R Z1600 u79 79),(R u52 Z2649 52),Z3882⟩⟩,⟨⟨⟨Z173,(R Z4017 u20 20),Z173,Z173⟩,(R (R Z1041 u92 92) u116 116),Z1957,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u106 Z489 106),Z4126,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1220,(R Z2220 u123 123),Z3432⟩,⟨(R u15 Z619 15),Z1501,Z2414,Z3703⟩,⟨Z794,(R Z1655 u92 92),(R u62 Z2773 62),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3941,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z849 1) 21),(R u36 Z1770 36),(R u120 Z2888 120)⟩,⟨⟨Z300,Z4043,Z300,Z300⟩,(R u21 Z1079 21),(R u36 Z2016 36),Z3240⟩,⟨⟨(R u15 Z518 15),Z4156,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u121 Z1280 121),(R u101 Z2311 101),Z3496⟩,⟨Z697,Z1543,Z2486,Z3810⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3981 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z928,(R u52 (R u36 Z1837 36) 52),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z404,Z4065,Z404,Z404⟩,(R u21 Z1131 21),(R u121 (R u106 Z2093 106) 121),(R u120 Z3308 120)⟩,⟨Z548,(R (R Z1363 u28 28) u59 59),(R u106 Z2356 106),Z3566⟩,⟨(R u15 Z736 15),(R u15 Z1569 15),(R Z2593 u116 116),Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4001,(R u65 Z127 65),(R u65 Z127 65)⟩,Z982,(R u37 Z1908 37),(R u121 Z2981 121)⟩,⟨⟨Z459,Z4089,Z459,Z459⟩,Z1180,(R (R Z2191 u44 44) u59 59),Z3337⟩,⟨Z596,(R u21 Z1461 21),(R u15 Z2391 15),Z3619⟩,⟨(R u15 Z782 15),(R Z1605 u79 79),Z2700,Z3895⟩⟩,⟨⟨⟨Z181,(R Z4021 u20 20),Z181,Z181⟩,(R u21 Z1048 21),(R u37 Z1961 37),(R u121 Z3144 121)⟩,⟨⟨Z496,Z4132,Z496,Z496⟩,Z1225,(R u106 Z2252 106),Z3437⟩,⟨Z650,(R u62 Z1510 62),(R Z2430 u79 79),Z3721⟩,⟨Z814,Z1659,(R u120 Z2795 120),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3925,(R u1 Z7 1),(R u1 Z7 1)⟩,Z819,(R u101 (R u65 Z1692 65) 101),Z2824⟩,⟨⟨(R Z272 u5 5),(R Z4028 u20 20),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨(R u106 Z501 106),Z4138,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1235,(R u106 Z2261 106),Z3454⟩,⟨(R (R Z668 u69 69) u79 79),(R u62 Z1516 62),(R Z2457 u44 44),Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3946,(R u1 Z36 1),(R u1 Z36 1)⟩,Z883,Z1808,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4050,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1086 21),(R u36 Z2029 36),(R Z3259 u123 123)⟩,⟨(R u15 Z524 15),(R Z1313 u58 58),(R u101 Z2322 101),Z3519⟩,⟨Z702,Z1554,(R u121 Z2516 121),Z3823⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3986,(R u1 Z90 1),(R u1 Z90 1)⟩,Z954,(R u101 Z1889 101),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z415 1),Z4072,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1144 21),(R u121 Z2109 121),Z3318⟩,⟨(R Z561 u79 79),Z1378,Z2370,Z3575⟩,⟨(R u15 Z745 15),Z1580,Z2636,Z3874⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,Z1018,(R u101 Z1933 101),(R (R (R Z3100 u92 92) u116 116) u123 123)⟩,⟨⟨Z471,Z4094,Z471,Z471⟩,(R (R Z1205 u20 20) u56 56),Z2201,Z3390⟩,⟨(R Z612 u92 92),(R u85 Z1482 85),Z2399,Z3658⟩,⟨(R u15 Z787 15),(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3931,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z823,Z1712,(R u120 Z2839 120)⟩,⟨⟨Z287,Z4034,Z287,Z287⟩,(R u85 Z1068 85),(R u101 Z1995 101),Z3211⟩,⟨⟨(R u106 Z505 106),Z4143,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u57 Z1248 57),(R Z2274 u100 100),Z3463⟩,⟨Z678,Z1521,(R (R Z2461 u44 44) u64 64),Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3952,(R u1 Z43 1),(R u1 Z43 1)⟩,Z920,(R Z1813 u100 100),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z372,Z4056,Z372,Z372⟩,(R u85 Z1107 85),(R u120 Z2053 120),(R u120 Z3295 120)⟩,⟨(R u15 Z530 15),(R Z1335 u92 92),Z2333,Z3525⟩,⟨Z718,(R u15 Z1559 15),(R Z2566 u58 58),Z3833⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3990,(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,(R u101 Z1895 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z441 65),Z4078,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1159 85),(R u106 Z2164 106),Z3323⟩,⟨Z567,(R (R Z1390 u92 92) u123 123),Z2383,Z3601⟩,⟨(R u15 Z749 15),Z1588,(R (R Z2644 u116 116) u123 123),Z3879⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4012,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1038 u116 116),(R u101 Z1938 101),Z3105⟩,⟨⟨(R Z484 u42 42),Z4102,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1216,Z2214,Z3415⟩,⟨(R Z616 u92 92),(R u85 Z1493 85),Z2409,Z3668⟩,⟨Z791,Z1646,Z2753,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z836 1) 21),(R u106 Z1758 106),Z2850⟩,⟨⟨Z293,Z4040,Z293,Z293⟩,Z1076,(R u101 Z1999 101),(R Z3235 u64 64)⟩,⟨⟨Z515,Z4149,Z515,Z515⟩,(R u121 Z1271 121),(R u101 Z2304 101),Z3489⟩,⟨Z688,Z1537,Z2483,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3956,(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,(R u36 Z1825 36),(R u57 Z2926 57)⟩,⟨⟨Z401,Z4060,Z401,Z401⟩,Z1128,(R u57 Z2076 57),(R u120 Z3299 120)⟩,⟨Z542,Z1339,(R u62 Z2345 62),Z3551⟩,⟨Z722,(R u15 Z1563 15),(R Z2589 u116 116),Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,Z972,(R u101 (R Z1904 u69 69) 101),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u65 Z449 65),Z4086,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1169 85),(R u106 Z2168 106),Z3331⟩,⟨(R (R Z589 u28 28) u44 44),Z1447,Z2388,Z3616⟩,⟨(R u15 Z779 15),(R Z1602 u79 79),(R u52 (R u36 Z2650 36) 52),Z3883⟩⟩,⟨⟨⟨Z175,(R Z4018 u20 20),Z175,Z175⟩,(R u21 Z1044 21),Z1958,(R u57 Z3117 57)⟩,⟨⟨Z491,Z4127,Z491,Z491⟩,(R u120 Z1221 120),(R Z2221 u123 123),Z3433⟩,⟨(R u15 Z621 15),Z1503,Z2416,Z3716⟩,⟨Z795,Z1656,(R Z2776 u56 56),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z862 65) 85),(R u36 Z1773 36),(R u120 Z2889 120)⟩,⟨⟨(R u15 Z308 15),Z4044,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u21 Z1080 21),(R u36 Z2018 36),Z3251⟩,⟨⟨(R u15 Z519 15),Z4157,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1288,(R u101 Z2313 101),Z3500⟩,⟨Z698,(R Z1548 u126 126),Z2487,Z3813⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3982 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,Z929,(R (R u36 Z1840 36) u44 44),(R u121 Z2931 121)⟩,⟨⟨Z405,Z4066,Z405,Z405⟩,(R u21 Z1132 21),(R u121 (R u106 Z2096 106) 121),Z3309⟩,⟨Z554,(R (R Z1364 u28 28) u59 59),Z2359,Z3569⟩,⟨(R u15 Z737 15),(R u15 Z1570 15),Z2594,Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,Z983,(R u37 Z1909 37),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z460,Z4090,Z460,Z460⟩,Z1182,(R (R Z2193 u44 44) u59 59),Z3339⟩,⟨Z598,Z1470,(R u15 Z2392 15),Z3620⟩,⟨(R u15 Z783 15),Z1606,(R u37 (R u21 Z2710 21) 37),Z3896⟩⟩,⟨⟨⟨Z184,(R Z4024 u20 20),Z184,Z184⟩,(R u21 Z1049 21),(R u37 Z1969 37),(R u121 Z3150 121)⟩,⟨⟨Z497,Z4133,Z497,Z497⟩,(R u120 Z1226 120),(R u106 Z2253 106),Z3439⟩,⟨Z651,Z1511,(R Z2432 u79 79),Z3722⟩,⟨Z815,(R u37 (R u1 Z1666 1) 37),Z2798,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3926,(R u1 Z9 1),(R u1 Z9 1)⟩,Z820,(R u101 (R u65 Z1698 65) 101),(R Z2829 u56 56)⟩,⟨⟨Z284,(R Z4029 u20 20),Z284,Z284⟩,(R u85 Z1064 85),(R u101 Z1986 101),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨Z502,Z4140,Z502,Z502⟩,(R u57 Z1239 57),(R u106 Z2262 106),Z3456⟩,⟨(R Z669 u69 69),(R u62 Z1518 62),(R (R Z2458 u44 44) u64 64),Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3947,(R u1 Z37 1),(R u1 Z37 1)⟩,Z901,Z1809,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z359,Z4051,Z359,Z359⟩,(R u85 Z1103 85),(R u120 Z2045 120),(R Z3260 u123 123)⟩,⟨(R u15 Z525 15),(R (R Z1314 u28 28) u58 58),Z2325,Z3521⟩,⟨Z706,(R u15 Z1556 15),Z2537,Z3824⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3987,(R u1 Z91 1),(R u1 Z91 1)⟩,Z956,(R u101 Z1890 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z434 65),Z4073,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1145 21),(R u106 Z2145 106),Z3319⟩,⟨(R Z563 u79 79),Z1379,(R u106 Z2373 106),Z3578⟩,⟨(R u15 Z746 15),Z1583,Z2639,Z3875⟩⟩,⟨⟨⟨Z146,Z4007,Z146,Z146⟩,Z1027,(R u101 Z1934 101),(R (R Z3101 u92 92) u123 123)⟩,⟨⟨Z473,Z4097,Z473,Z473⟩,Z1213,Z2203,Z3395⟩,⟨Z613,(R u85 Z1487 85),(R u15 Z2400 15),Z3661⟩,⟨Z788,(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z825 u79 79),(R Z1737 u42 42),(R u120 Z2840 120)⟩,⟨⟨Z288,Z4035,Z288,Z288⟩,(R u85 Z1069 85),(R u101 Z1996 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z506,Z4145,Z506,Z506⟩,(R u57 Z1251 57),(R u37 Z2278 37),Z3465⟩,⟨Z681,Z1527,Z2476,Z3763⟩⟩,⟨⟨⟨Z61,Z3953,Z61,Z61⟩,Z921,(R Z1814 u100 100),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z375,Z4057,Z375,Z375⟩,(R u85 Z1109 85),(R u120 Z2057 120),Z3296⟩,⟨(R u15 Z531 15),(R Z1336 u92 92),(R u62 Z2339 62),Z3545⟩,⟨Z719,Z1560,Z2573,Z3835⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3991,(R u1 Z104 1),(R u1 Z104 1)⟩,Z969,(R u101 Z1896 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z443 65),Z4083,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1166 85),(R u106 Z2165 106),Z3325⟩,⟨(R Z586 u28 28),(R (R Z1391 u92 92) u123 123),Z2385,Z3613⟩,⟨(R u15 Z750 15),Z1592,(R (R Z2645 u116 116) u123 123),Z3880⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4015,(R u36 Z159 36),(R u36 Z159 36)⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1939 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z486,Z4124,Z486,Z486⟩,(R u120 Z1217 120),(R Z2217 u123 123),Z3417⟩,⟨(R Z617 u92 92),Z1496,Z2411,Z3670⟩,⟨Z792,(R Z1653 u92 92),(R u62 Z2770 62),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z842 1) 21),(R Z1761 u100 100),Z2858⟩,⟨⟨(R Z296 u69 69),Z4041,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1077 21),(R u101 Z2000 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z516,Z4151,Z516,Z516⟩,(R u121 Z1274 121),(R u101 Z2307 101),Z3491⟩,⟨Z690,Z1538,Z2484,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3958,(R u65 Z67 65),(R u65 Z67 65)⟩,Z925,(R u52 (R u36 Z1828 36) 52),(R u57 Z2927 57)⟩,⟨⟨Z402,Z4062,Z402,Z402⟩,Z1129,(R u57 Z2080 57),Z3300⟩,⟨Z546,(R Z1340 u92 92),(R u62 Z2349 62),Z3563⟩,⟨Z723,(R u15 Z1565 15),(R Z2590 u116 116),Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3999,(R u65 Z118 65),(R u65 Z118 65)⟩,Z980,Z1905,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z450 65),Z4087,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1170 85),(R u106 Z2169 106),Z3333⟩,⟨(R (R Z590 u28 28) u44 44),(R u21 Z1449 21),(R u15 Z2389 15),Z3617⟩,⟨(R u15 Z780 15),(R Z1603 u79 79),(R u52 (R u36 Z2655 36) 52),Z3885⟩⟩,⟨⟨⟨Z178,(R Z4019 u20 20),Z178,Z178⟩,(R u21 Z1045 21),(R u37 Z1959 37),(R u57 Z3118 57)⟩,⟨⟨(R u106 Z492 106),Z4128,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1222,(R Z2222 u123 123),Z3434⟩,⟨(R u15 Z622 15),(R u62 Z1504 62),Z2420,Z3718⟩,⟨Z796,(R Z1657 u92 92),(R u120 Z2791 120),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3943 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z868 65) 85),(R u36 Z1774 36),(R u120 Z2894 120)⟩,⟨⟨(R u15 Z309 15),Z4045,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u21 Z1081 21),Z2020,Z3252⟩,⟨⟨Z520,Z4160,Z520,Z520⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2316 101),Z3501⟩,⟨Z699,(R Z1550 u126 126),Z2488,Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,(R u37 Z1878 37),(R u121 Z2932 121)⟩,⟨⟨Z406,Z4069,Z406,Z406⟩,(R u21 Z1133 21),(R u121 (R u106 Z2100 106) 121),(R u120 Z3310 120)⟩,⟨Z558,(R (R Z1365 u28 28) u59 59),(R u106 Z2362 106),Z3570⟩,⟨(R u15 Z741 15),Z1571,Z2607,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,Z985,(R u37 Z1913 37),Z3052⟩,⟨⟨Z462,Z4091,Z462,Z462⟩,Z1190,(R (R Z2194 u44 44) u59 59),Z3341⟩,⟨Z600,(R u85 Z1475 85),Z2394,Z3641⟩,⟨(R u15 Z784 15),(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3898⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4025 u20 20),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1050 21),(R u37 Z1970 37),(R Z3155 u126 126)⟩,⟨⟨(R u106 Z498 106),Z4134,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u120 Z1227 120),Z2255,Z3445⟩,⟨Z654,Z1512,Z2435,Z3724⟩,⟨Z816,(R u37 (R u1 Z1672 1) 37),(R Z2804 u126 126),(R Z3922 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3927,(R u1 Z11 1),(R u1 Z11 1)⟩,Z821,(R u101 (R u65 Z1703 65) 101),(R u120 Z2837 120)⟩,⟨⟨Z285,(R Z4031 u20 20),Z285,Z285⟩,(R u85 Z1065 85),(R u101 Z1987 101),(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨(R u106 Z503 106),Z4141,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u57 Z1242 57),(R u106 Z2265 106),Z3458⟩,⟨(R (R Z670 u69 69) u79 79),(R u62 Z1519 62),(R Z2459 u64 64),Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3948,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,Z1811,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z360,Z4052,Z360,Z360⟩,(R u85 Z1104 85),(R u120 Z2047 120),(R Z3262 u123 123)⟩,⟨Z528,Z1331,Z2329,Z3522⟩,⟨Z713,Z1557,Z2541,Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3988,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z959 u20 20),(R u101 Z1891 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z437 65),Z4074,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1156 85),(R u106 Z2154 106),Z3321⟩,⟨(R Z564 u79 79),Z1384,(R Z2379 u126 126),Z3579⟩,⟨(R u15 Z747 15),Z1584,(R (R Z2641 u116 116) u123 123),Z3876⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4008,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1036 u92 92),(R u101 Z1936 101),(R (R (R Z3102 u92 92) u116 116) u123 123)⟩,⟨⟨Z476,Z4098,Z476,Z476⟩,Z1214,Z2205,Z3399⟩,⟨(R Z614 u92 92),(R u85 Z1488 85),(R u15 Z2401 15),Z3663⟩,⟨Z789,Z1634,(R u101 (R u85 Z2745 85) 101),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z827 u79 79),(R u106 Z1755 106),(R u120 Z2841 120)⟩,⟨⟨Z289,Z4036,Z289,Z289⟩,(R u85 Z1073 85),(R u101 Z1997 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,(R u121 Z1265 121),(R u37 Z2287 37),Z3467⟩,⟨Z684,Z1529,Z2477,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3954,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,(R Z1815 u100 100),(R u57 Z2924 57)⟩,⟨⟨Z378,Z4058,Z378,Z378⟩,(R u85 Z1110 85),(R Z2059 u100 100),Z3297⟩,⟨Z532,(R Z1337 u92 92),(R u62 Z2343 62),Z3546⟩,⟨Z720,(R u15 Z1561 15),Z2577,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,Z970,(R u101 Z1898 101),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u65 Z446 65),Z4084,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1167 85),(R u106 Z2166 106),Z3327⟩,⟨(R Z587 u44 44),(R (R Z1392 u92 92) u123 123),(R u15 Z2386 15),Z3614⟩,⟨Z777,Z1597,(R Z2646 u123 123),Z3881⟩⟩,⟨⟨⟨Z172,Z4016,Z172,Z172⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1941 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z488,Z4125,Z488,Z488⟩,Z1219,(R Z2219 u123 123),Z3420⟩,⟨Z618,Z1500,Z2413,Z3701⟩,⟨Z793,(R Z1654 u92 92),(R u62 Z2771 62),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z847 1) 21),Z1765,(R u120 Z2887 120)⟩,⟨⟨(R Z298 u69 69),Z4042,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1078 21),Z2011,(R Z3237 u59 59)⟩,⟨⟨(R u15 Z517 15),Z4153,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u121 Z1277 121),(R u101 Z2310 101),Z3495⟩,⟨Z694,Z1540,Z2485,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3960,(R u65 Z68 65),(R u65 Z68 65)⟩,Z927,(R u52 (R u36 Z1830 36) 52),(R u57 Z2928 57)⟩,⟨⟨Z403,Z4064,Z403,Z403⟩,(R u21 Z1130 21),(R Z2086 u42 42),(R u120 Z3307 120)⟩,⟨Z547,Z1341,(R Z2351 u42 42),Z3564⟩,⟨(R u15 Z731 15),Z1566,(R Z2591 u116 116),Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4000,(R u65 Z125 65),(R u65 Z125 65)⟩,Z981,(R u37 Z1907 37),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z455,Z4088,Z455,Z455⟩,(R u85 Z1171 85),Z2170,Z3334⟩,⟨(R (R Z591 u28 28) u44 44),(R u21 Z1456 21),Z2390,Z3618⟩,⟨(R u15 Z781 15),(R Z1604 u79 79),(R u52 (R u36 Z2661 36) 52),Z3886⟩⟩,⟨⟨⟨Z179,(R Z4020 u20 20),Z179,Z179⟩,(R u21 Z1046 21),(R u37 Z1960 37),(R u121 Z3143 121)⟩,⟨⟨(R u106 Z495 106),Z4130,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u120 Z1223 120),(R u106 Z2250 106),Z3436⟩,⟨(R Z643 u5 5),(R u62 Z1507 62),Z2425,Z3719⟩,⟨Z797,(R Z1658 u92 92),(R u120 Z2792 120),Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z873 65) 85),Z1782,(R u120 Z2899 120)⟩,⟨⟨(R Z323 u5 5),Z4047,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1083 21),(R u36 Z2022 36),Z3253⟩,⟨⟨Z521,Z4161,Z521,Z521⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2317 101),Z3505⟩,⟨Z700,(R Z1551 u126 126),(R u57 Z2490 57),Z3820⟩⟩,⟨⟨⟨Z87,Z3984,Z87,Z87⟩,Z934,(R u37 Z1879 37),(R u121 Z2933 121)⟩,⟨⟨(R u1 Z408 1),Z4070,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1140 21),(R u121 Z2102 121),(R Z3313 u126 126)⟩,⟨(R Z559 u79 79),(R (R Z1366 u28 28) u59 59),(R u106 Z2366 106),Z3572⟩,⟨(R u15 Z743 15),(R u15 Z1572 15),Z2613,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,Z988,(R u37 Z1915 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z465,Z4092,Z465,Z465⟩,Z1196,(R (R Z2195 u44 44) u59 59),Z3375⟩,⟨Z602,(R u85 Z1478 85),(R u15 Z2395 15),Z3654⟩,⟨(R u15 Z785 15),(R (R Z1629 u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3899⟩⟩,⟨⟨⟨Z258,(R Z4026 u20 20),Z258,Z258⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R u62 Z3168 62)⟩,⟨⟨Z499,Z4135,Z499,Z499⟩,(R u120 Z1228 120),Z2256,Z3446⟩,⟨(R (R Z665 u69 69) u79 79),(R u62 Z1513 62),Z2439,Z3739⟩,⟨Z817,(R u37 (R u1 Z1677 1) 37),Z2806,Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

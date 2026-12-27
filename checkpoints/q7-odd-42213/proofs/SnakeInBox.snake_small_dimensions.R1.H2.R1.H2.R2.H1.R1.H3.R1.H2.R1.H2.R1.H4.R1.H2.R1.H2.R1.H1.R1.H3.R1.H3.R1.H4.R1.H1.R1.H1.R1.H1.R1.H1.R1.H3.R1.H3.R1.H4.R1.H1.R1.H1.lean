import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2728273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087719478) (lf 57349) (lf 57349)) (lf 26940786647049) (lf 127008023044231) (lf 811091)) (node (node (lf 24740957921293) (lf 15772467302) (lf 24740957921293) (lf 24740957921293)) (lf 35737416605737) (lf 15101206673) (lf 141304359002305)) (node (lf 10268893331) (lf 101717107974297) (lf 1826911) (lf 3162443)) (node (lf 53330676293661) (lf 11732417495893935570990) (lf 1108016365720846534) (lf 10201423896))) (node (node (node (lf 106662426886276) (lf 126456722931776) (lf 106662426886276) (lf 106662426886276)) (lf 876589) (lf 1794253) (lf 17114783927)) (node (lf 97317584773263) (lf 12953460905) (lf 120960373522580) (lf 3326211)) (node (lf 7896026202252887867526) (lf 8254890043) (lf 140202833862863) (lf 3318163)) (node (lf 123708011454609) (lf 140200551833775) (lf 1007723) (lf 876572))) (node (node (node (lf 2617319431) (lf 1925187) (lf 2617319431) (lf 2617319431)) (lf 4094009381) (lf 14832738501) (lf 16846119099)) (node (lf 14161240211) (lf 32988906012708) (lf 6241869907) (lf 3277079)) (node (lf 828750302635262088) (lf 68723570860061) (lf 53332622835744) (lf 3219847)) (node (lf 125905692598437) (lf 106115557105825) (lf 139104127590605) (lf 1925155))) (node (node (node (lf 40133852209159) (lf 14362173526) (lf 40133852209159) (lf 40133852209159)) (lf 7449485359) (lf 16040714439) (lf 1139548160517701820)) (node (lf 99516071190661) (lf 34088551858214) (lf 53332555816989) (lf 3309867)) (node (lf 3394471143134332141580) (lf 139100906021045) (lf 7315693605) (lf 15771762704)) (node (lf 88859811084653856798556166) (lf 1728707) (lf 9372022478413690945710) (lf 139649252048936)))) (node (node (node (node (lf 155655) (lf 125356540198966) (lf 155655) (lf 155655)) (lf 92919941079177) (lf 44535120453641) (lf 2023651)) (node (node (lf 112161729912964) (lf 16913358972) (lf 112161729912964) (lf 112161729912964)) (lf 106114751783081) (lf 5839151123) (lf 17249050849)) (node (lf 12282175639) (lf 106115288703145) (lf 69825498701911) (lf 3293515)) (node (lf 53330676293649) (lf 12953575611) (lf 1108016365720617126) (lf 286748))) (node (node (node (lf 2483200005) (lf 139650862661696) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 1925327) (lf 2056315)) (node (lf 7674638256168252850312) (lf 3691421747) (lf 47834326425623) (lf 3326217)) (node (lf 17593863946260) (lf 16845873339) (lf 14967070935) (lf 3178861)) (node (lf 417827) (lf 1581121) (lf 2056427) (lf 11274616867))) (node (node (node (lf 4765048839) (lf 17047249022) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 1695823) (lf 68727664902236)) (node (lf 29138736029715) (lf 103915996995749) (lf 4501428942933745877018) (lf 3178789)) (node (lf 12550627475) (lf 35738221912093) (lf 141302345474209) (lf 9663963152)) (node (lf 125906229502117) (lf 9445602264933595545776) (lf 69826438291535) (lf 100066832859176))) (node (node (node (lf 40133852209157) (lf 125359358771296) (lf 40133852209157) (lf 40133852209157)) (lf 11879702695) (lf 53331750412361) (lf 69827176546398)) (node (lf 810731505810817156) (lf 105015777091735) (lf 68725987057693) (lf 3178813)) (node (lf 14966513807) (lf 139100905971885) (lf 129757741859012) (lf 10200834072)) (node (lf 100616656707719) (lf 15369543813) (lf 17248936145) (lf 13087703092)))) (node (node (node (node (lf 548883) (lf 138550679928886) (lf 548883) (lf 548883)) (lf 6789194545579406164104) (lf 647245) (lf 2056403)) (node (lf 11745222791) (lf 12953460911) (lf 1728659) (lf 1157564759124213952)) (node (lf 118209782161559) (lf 864792845495992488) (lf 12913288357932669026382) (lf 3162451)) (node (lf 12953329817) (lf 140200686117047) (lf 843817) (lf 12885426204))) (node (node (node (lf 10000343173) (lf 14362894422) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 6241787981) (lf 8523833435)) (node (lf 5570207763) (lf 3691405331) (lf 51682885550102) (lf 3178773)) (node (lf 88520954929289) (lf 16845856923) (lf 17114587351) (lf 3211631)) (node (lf 29139809902597) (lf 35738289045536) (lf 13429720636300764741676) (lf 548899))) (node (node (node (lf 13355786375) (lf 15435874376) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 6375989319) (lf 141304224768221)) (node (lf 29138736029701) (lf 846777897163571364) (lf 14967070931) (lf 3326245)) (node (lf 33537319477275) (lf 68723570810925) (lf 1153045214564941984) (lf 105562780467216)) (node (lf 1026919682362613892) (lf 9445602263833815416992) (lf 16040911055) (lf 11274879016))) (node (node (node (lf 40134926082057) (lf 138553498501216) (lf 40134926082057) (lf 40134926082057)) (lf 11745419407) (lf 53331750363153) (lf 9445881521099734106334)) (node (lf 30238247673863) (lf 7010591510958326464662) (lf 15101305051) (lf 3244351)) (node (lf 999903581619536014) (lf 1564735) (lf 129757741613220) (lf 105563317338136)) (node (lf 127005338427527) (lf 56630687899719) (lf 140753462198480) (lf 125356405981236)))) (node (node (node (node (lf 1597573) (lf 12885491776) (lf 1597573) (lf 1597573)) (lf 828759099802173576) (lf 745539) (lf 1728691)) (node (lf 44531361882121) (lf 106114751766673) (lf 14832672917) (lf 3227907)) (node (lf 12282159239) (lf 864792845361676440) (lf 15101321435) (lf 3277149)) (node (lf 15101075617) (lf 12819325111) (lf 1925227) (lf 14362001436))) (node (node (node (lf 11074183301) (lf 15302418532) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 7315628109) (lf 16980599003)) (node (lf 12013707411) (lf 12550856883) (lf 1108003719927611542) (lf 3326229)) (node (lf 720660063086346376) (lf 35738222026781) (lf 53332689952801) (lf 3342703)) (node (lf 55528894275589) (lf 106115691421857) (lf 15906676909) (lf 15033172003))) (node (node (node (lf 13356032135) (lf 17046683720) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 14966989007) (lf 139104127525053)) (node (lf 10182836931262867980292) (lf 846777897163456660) (lf 16846119067) (lf 3162411)) (node (lf 51131384602653) (lf 95509714830349899919622172) (lf 106993846205060452603936802) (lf 117657408552976)) (node (lf 30239321546759) (lf 680003) (lf 16040714415) (lf 126455112319016))) (node (node (node (lf 84122371432581) (lf 15772450916) (lf 84122371432581) (lf 84122371432581)) (lf 16040452239) (lf 14027448465) (lf 9445881518900173848766)) (node (lf 47832446984199) (lf 9076653869361651826838) (lf 16980386013) (lf 3211591)) (node (lf 35736342732825) (lf 69823350956087) (lf 56631493189671) (lf 117657945423896)) (node (lf 1384489) (lf 98531217785703672605851654) (lf 140753461969072) (lf 138550545711156))))) (node (node (node (node (node (lf 155653) (lf 12214403126) (lf 155653) (lf 155653)) (lf 3288670217) (lf 963883583311200390) (lf 679987)) (node (node (lf 9887797121270329483268) (lf 138553901154406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416605713) (lf 1008921229322190992) (lf 17249067233)) (node (lf 100615582834835) (lf 106115288719529) (lf 53332690034775) (lf 3195211)) (node (lf 35736342700049) (lf 11732696719620923932718) (lf 1108016365720846502) (lf 15771828248))) (node (node (node (lf 1089541) (lf 12885778496) (lf 1089541) (lf 1089541)) (lf 483375) (lf 1925325) (lf 16577781975)) (node (lf 6493974569610265067656) (lf 11879653521) (lf 14765555860) (lf 3350935)) (node (lf 1253401) (lf 4501284810151336230938) (lf 15101321423) (lf 3162467)) (node (lf 1008911880453030032) (lf 17114325175) (lf 1941739) (lf 1925148))) (node (node (node (lf 4764803079) (lf 16912449603) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 15906480325) (lf 9372081034554964132026)) (node (lf 7748434236364146507923) (lf 32988906012692) (lf 8255152219) (lf 3195163)) (node (lf 1269787) (lf 35738221977645) (lf 53332488618016) (lf 3277179)) (node (lf 99517145063557) (lf 141300197728433) (lf 139104127590573) (lf 16912449571))) (node (node (node (lf 13745036271621) (lf 15772336214) (lf 13745036271621) (lf 13745036271621)) (lf 4228243495) (lf 16040845519) (lf 1153060608667254972)) (node (lf 10268876933) (lf 34088551858198) (lf 68725718605853) (lf 3326251)) (node (lf 10805797015) (lf 106115557138605) (lf 486444291670442020) (lf 138548129792016)) (node (lf 100617059377319) (lf 1859779) (lf 17248936173) (lf 100067638165556)))) (node (node (node (node (lf 286727) (lf 126456051843126) (lf 286727) (lf 286727)) (lf 101716705222823) (lf 4899528713) (lf 2023635)) (node (node (lf 9731956871) (lf 17046683755) (lf 9731956871) (lf 9731956871)) (lf 97318524493969) (lf 12470404365078690807826) (lf 17249050817)) (node (lf 14429659287) (lf 106115288703129) (lf 69825498701903) (lf 3342667)) (node (lf 10625612834976674545680) (lf 140200686117051) (lf 9076870067985174806694) (lf 11274616860))) (node (node (node (lf 4630683653) (lf 589891) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 1794243) (lf 8523849851)) (node (lf 7674638256168252833928) (lf 3959857203) (lf 51682885648454) (lf 3178765)) (node (lf 13745371906056) (lf 12819325083) (lf 17114587355) (lf 3244397)) (node (lf 811043) (lf 35738356260897) (lf 1941613) (lf 12080021539))) (node (node (node (lf 9597689991) (lf 14362001480) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 5436465223) (lf 68727664902204)) (node (lf 29139004465171) (lf 103916265447589) (lf 14967087323) (lf 3195173)) (node (lf 14698373275) (lf 68723839311917) (lf 141302345375905) (lf 92368640737296)) (node (lf 125906229436549) (lf 9445602264933595545760) (lf 13503516619794991923246) (lf 105564391079976))) (node (node (node (lf 22541666230281) (lf 126458870415456) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 53331750395977) (lf 69827176546366)) (node (lf 1237015) (lf 101717107859607) (lf 68725718491165) (lf 3244349)) (node (lf 855771900466610318) (lf 864795044787683500) (lf 129757741858980) (lf 92369177608216)) (node (lf 127005875314855) (lf 1026932878448541828) (lf 16040730801) (lf 12080185396)))) (node (node (node (node (lf 9518817198302440767492) (lf 139650191573046) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099802173604) (lf 630851) (lf 2056371)) (node (lf 13892706439) (lf 11879702673) (lf 14698602707) (lf 3162371)) (node (lf 12282159251) (lf 864792845495992472) (lf 12913288357382577635406) (lf 3227987)) (node (lf 15100813465) (lf 12953575599) (lf 827465) (lf 548892))) (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (lf 1925307) (lf 7315529805) (lf 8523833403)) (node (lf 3025491222364862709779) (lf 12282405043) (lf 1108007568553951430) (lf 3227925)) (node (lf 88520954912905) (lf 9224227824150620029082) (lf 17114587343) (lf 3244399)) (node (lf 55528894308389) (lf 35738154827808) (lf 13429788191944845393964) (lf 1597475))) (node (node (node (lf 13355835527) (lf 876616) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 7449731143) (lf 141304224653533)) (node (lf 29139004465157) (lf 846777897163571348) (lf 16846151899) (lf 3211559)) (node (lf 51129237069845) (lf 68723570810909) (lf 9445746397716005126304) (lf 9664225296)) (node (lf 1026919682631049348) (lf 1597507) (lf 16040911023) (lf 117659019165736))) (node (node (node (lf 79791760605864921497911300) (lf 139653010145376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452263) (lf 12396576851988690042896) (lf 9445881521099734106302)) (node (lf 47830433718279) (lf 9076653869361651925158) (lf 139103322218715) (lf 3277119)) (node (lf 999903581216882830) (lf 35738356244535) (lf 1892455) (lf 10201096216)) (node (lf 127005875298439) (lf 47833655336967) (lf 140753462198448) (lf 126455917625396)))) (node (node (node (node (lf 1204359) (lf 117660629778496) (lf 1204359) (lf 1204359)) (lf 828759099802157192) (lf 12175328519692063703106) (lf 1126035161941164210)) (node (lf 44533509398541) (lf 12953460909) (lf 14765670596) (lf 3252619)) (node (lf 14429642887) (lf 1531963) (lf 123710025162959) (lf 3293533)) (node (lf 106113677861009) (lf 140200551866551) (lf 893035) (lf 15033171996))) (node (node (node (lf 13221666949) (lf 15435874371) (lf 13221666949) (lf 13221666949)) (lf 4094042157) (lf 14027432133) (lf 16980598971)) (node (lf 10403111059) (lf 12282388627) (lf 1108007568553853078) (lf 3162391)) (node (lf 828750302635278484) (lf 68723839311931) (lf 53332555735073) (lf 3252619)) (node (lf 88255274378863047984037892) (lf 106115691323553) (lf 16980484301) (lf 15301640227))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 16040730831) (lf 1153060609606910172)) (node (lf 99516071190675) (lf 1499191) (lf 9224371956933029675162) (lf 3195179)) (node (lf 51131384569877) (lf 95509714816837451367415836) (lf 15504023779) (lf 123154966773776)) (node (lf 56628540153895) (lf 811075) (lf 140203773452495) (lf 11275165736))) (node (node (node (lf 92919001325701) (lf 138553766936676) (lf 92919001325701) (lf 92919001325701)) (lf 8781505959783715618958) (lf 15101206733) (lf 9408965512754617893054)) (node (lf 10256632912558071889926) (lf 9076653868811560468630) (lf 139103322218701) (lf 3227975)) (node (lf 53328528777241) (lf 69823350956079) (lf 61029808136231) (lf 123155503644696)) (node (lf 26940786663461) (lf 127008023109831) (lf 140753327751344) (lf 139650057355316))))) (node (node (node (node (node (lf 286725) (lf 117659958689846) (lf 286725) (lf 286725)) (lf 97318121824421) (lf 1035941177349128326) (lf 67076786634802)) (node (node (lf 112709673787525) (lf 139653412798566) (lf 112709673787525) (lf 112709673787525)) (lf 35737416572945) (lf 1728595) (lf 17249067201)) (node (lf 118207768879251) (lf 106115288719513) (lf 69825498701915) (lf 3244363)) (node (lf 53328528744465) (lf 11732696719070832541742) (lf 1071983720075411622) (lf 138548666662936))) (node (node (node (lf 1409359877) (lf 15772155968) (lf 1409359877) (lf 1409359877)) (lf 483363) (lf 1695939) (lf 16577781943)) (node (lf 7674566190327676371080) (lf 12953460881) (lf 1761367) (lf 3178761)) (node (lf 18143619768341) (lf 12819341499) (lf 17114603743) (lf 3228003)) (node (lf 303139) (lf 17114325167) (lf 1958123) (lf 16912449564))) (node (node (node (lf 2617434119) (lf 16913031292) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 13758931085) (lf 2072701)) (node (lf 1220629) (lf 29140413874196) (lf 6376087635) (lf 3244315)) (node (lf 1270064574820999186) (lf 35738221977629) (lf 141302345490641) (lf 83572547584016)) (node (lf 125906229469349) (lf 141300197728417) (lf 9298226494919463764140) (lf 17046683683))) (node (node (node (lf 40133315338245) (lf 138552827412566) (lf 40133315338245) (lf 40133315338245)) (lf 7449468967) (lf 8781650092566125265038) (lf 2089087)) (node (lf 12147957909) (lf 30239925518358) (lf 68725987057741) (lf 3178801)) (node (lf 12819112091) (lf 139101174472885) (lf 125909316706469) (lf 139647641436176)) (node (lf 96218610196615) (lf 1613893) (lf 16040960209) (lf 105565196386356)))) (node (node (node (node (lf 548871) (lf 12214689846) (lf 548871) (lf 548871)) (lf 97318121808009) (lf 5436416009) (lf 2023603)) (node (node (lf 11745239183) (lf 17047576702) (lf 11745239183) (lf 11745239183)) (lf 11879702697) (lf 1761491) (lf 141304224555201)) (node (lf 100615582834823) (lf 101716973658265) (lf 69825364451415) (lf 3178833)) (node (lf 10625756967207516209168) (lf 106115691372719) (lf 843877) (lf 12080021532))) (node (node (node (lf 4630814725) (lf 1597512) (lf 4630814725) (lf 4630814725)) (lf 1925293) (lf 1925339) (lf 8389615707)) (node (lf 1204243) (lf 3557187603) (lf 51682885648406) (lf 3244301)) (node (lf 17593863946248) (lf 16845889723) (lf 140202699579599) (lf 3309933)) (node (lf 1351717) (lf 35738289143856) (lf 68726792429645) (lf 12214255651))) (node (node (node (lf 10134560903) (lf 15033172040) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 6376005711) (lf 68727664771132)) (node (lf 15944596496389) (lf 101716973625493) (lf 16846135515) (lf 3227941)) (node (lf 119859250946194) (lf 68723839311901) (lf 1153045214564942032) (lf 98965710602256)) (node (lf 810742502202318980) (lf 9445602264933595480224) (lf 13503584176538449985582) (lf 11274838056))) (node (node (node (lf 40133852274697) (lf 15033262176) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 44535388905489) (lf 69827176415294)) (node (lf 30238247673875) (lf 105015642742935) (lf 12839366271999406604316) (lf 3277117)) (node (lf 999887088542466190) (lf 1135012671898730668) (lf 125909249589412) (lf 98966247473176)) (node (lf 127004935774343) (lf 1630279) (lf 17248919761) (lf 117659824472116)))) (node (node (node (node (lf 1106053) (lf 12885450816) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 647235) (lf 1859795)) (node (lf 13892968591) (lf 106114751766697) (lf 14430134419) (lf 3187075)) (node (lf 14429642899) (lf 833265998702641304) (lf 123710025195735) (lf 3277139)) (node (lf 12953329809) (lf 140200686117039) (lf 827433) (lf 1597468))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (lf 128655344124076) (lf 6241755205) (lf 114248139091603012690067514)) (node (lf 10134659219) (lf 12550840499) (lf 999917328870719638) (lf 3277077)) (node (lf 101715631349909) (lf 1548349) (lf 1843297) (lf 3285391)) (node (lf 29140078338053) (lf 106115691421881) (lf 16980484325) (lf 589859))) (node (node (node (lf 11208417415) (lf 1925192) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 7449862223) (lf 141304224653501)) (node (lf 10182728842672787832836) (lf 828761849185206420) (lf 14967070875) (lf 3227943)) (node (lf 33537319477269) (lf 68723570745373) (lf 1153045214564843680) (lf 13087408144)) (node (lf 1368103) (lf 565315) (lf 17114718415) (lf 123156577386536))) (node (node (node (lf 92918464454791) (lf 126459138850916) (lf 92918464454791) (lf 92918464454791)) (lf 12819226767) (lf 15101206735) (lf 9445881521099733975230)) (node (lf 47832447000599) (lf 9076653869361651925142) (lf 16980353243) (lf 3326271)) (node (lf 1318945) (lf 69823350956091) (lf 7449927751) (lf 13087473688)) (node (lf 819750800968704134) (lf 56630687948871) (lf 130857723101360) (lf 12080472116)))) (node (node (node (node (lf 1597575) (lf 123158187999296) (lf 1597575) (lf 1597575)) (lf 368675) (lf 1695949) (lf 17114783975)) (node (lf 88520417992845) (lf 11879686289) (lf 14765670548) (lf 3260675)) (node (lf 14429905047) (lf 4228358203) (lf 140202833862871) (lf 3342685)) (node (lf 123705863905425) (lf 17114325179) (lf 909419) (lf 15301640220))) (node (node (node (lf 13221798021) (lf 15436636262) (lf 13221798021) (lf 13221798021)) (lf 3288702989) (lf 14832771277) (lf 17114816731)) (node (lf 12013723795) (lf 12550824083) (lf 9076798001593970114710) (lf 3211543)) (node (lf 828746454143238280) (lf 33539064504349) (lf 53332622934096) (lf 3162491)) (node (lf 99517413531813) (lf 106115557171377) (lf 16980484269) (lf 15435874339))) (node (node (node (lf 13745036271623) (lf 125358687682646) (lf 13745036271623) (lf 13745036271623)) (lf 3288719399) (lf 14027448463) (lf 1153060609606910140)) (node (lf 10268876947) (lf 34638307680279) (lf 1810525) (lf 3244331)) (node (lf 2213753419977885646860) (lf 106115557187765) (lf 1053968771944571074) (lf 125353990062096)) (node (lf 56628540203047) (lf 1614019) (lf 140203773452463) (lf 15771959336))) (node (node (node (lf 92919001391241) (lf 139653278580836) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 123709085556881) (lf 17249067261)) (node (lf 10256777027746147745798) (lf 106115288719541) (lf 16980353229) (lf 3293511)) (node (lf 35736342732817) (lf 69823216705591) (lf 495452590436827174) (lf 125354526933016)) (node (lf 22542605918217) (lf 118211393151111) (lf 1007699) (lf 105565330604086))))) (node (node (node (node (node (lf 548869) (lf 123157516910646) (lf 548869) (lf 548869)) (lf 101716168335525) (lf 5436416071) (lf 2056439)) (node (node (lf 112711552868493) (lf 16912449643) (lf 112711552868493) (lf 112711552868493)) (lf 11215841098488869093392) (lf 6107619411) (lf 141304358772929)) (node (lf 10268893319) (lf 101717107875993) (lf 53332690001999) (lf 3260747)) (node (lf 53330676293657) (lf 106115691405495) (lf 1108012517094375590) (lf 139648178307096))) (node (node (node (lf 2483101701) (lf 138551351017536) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609442) (lf 1794255) (lf 16577650871)) (node (lf 7674638256168252850316) (lf 1466419) (lf 52232641470487) (lf 3211529)) (node (lf 13745439023113) (lf 12685107355) (lf 140202699612375) (lf 3342691)) (node (lf 319523) (lf 9371810785588751548590) (lf 1925347) (lf 17046683676))) (node (node (node (lf 4764917767) (lf 17046683715) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 15906611405) (lf 68726792364093)) (node (lf 15944596496403) (lf 32988905898004) (lf 6376087579) (lf 3293473)) (node (lf 1270064576834273307) (lf 68723839311925) (lf 123709890896033) (lf 9663905808)) (node (lf 125905424130181) (lf 7121298999747529801888) (lf 1957999) (lf 98967321215016))) (node (node (node (lf 22541666164741) (lf 139652339056726) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 1712209) (lf 69827243532351)) (node (lf 12147925125) (lf 34088551759894) (lf 53332555702301) (lf 3211569)) (node (lf 14966595735) (lf 139101174472877) (lf 130307497435301) (lf 10200776728)) (node (lf 127005338443943) (lf 15369609413) (lf 16040960177) (lf 12080144436)))) (node (node (node (node (lf 286739) (lf 15772074038) (lf 286739) (lf 286739)) (lf 101716168319113) (lf 360328107062231048) (lf 2056419)) (node (node (lf 13892722831) (lf 139654889193596) (lf 13892722831) (lf 13892722831)) (lf 106114751783057) (lf 1794259) (lf 17248821441)) (node (lf 118207768879239) (lf 106115288604825) (lf 69825364418639) (lf 3293521)) (node (lf 10805780625) (lf 12953575607) (lf 843849) (lf 12214255644))) (node (node (node (lf 9463472261) (lf 14362001475) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 1053962173398220994) (lf 8389615675)) (node (lf 1543675923) (lf 3959873587) (lf 47834259308566) (lf 3293453)) (node (lf 17593863929864) (lf 12550824091) (lf 14967038159) (lf 3342701)) (node (lf 29140078370853) (lf 35738289143840) (lf 68726792429613) (lf 12885426211))) (node (node (node (lf 11208302727) (lf 15301640264) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 7449747535) (lf 68726725247036)) (node (lf 29139004497941) (lf 103915996881045) (lf 14832853147) (lf 3309861)) (node (lf 18143888236565) (lf 33538661785629) (lf 1013431976714698912) (lf 100065222246416)) (node (lf 1026915284316102788) (lf 9445602264933327044768) (lf 17114718439) (lf 13087604776))) (node (node (node (lf 40134926016521) (lf 15772418144) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 53331750395921) (lf 69826371108926)) (node (lf 47830433718291) (lf 135801968320663) (lf 12839492372788972978204) (lf 3211583)) (node (lf 999903581619568790) (lf 1135011022429913260) (lf 1062975421309026468) (lf 100065759117336)) (node (lf 127005875364007) (lf 47834058006599) (lf 15906513073) (lf 123157382692916)))) (node (node (node (node (lf 1204357) (lf 13087801408) (lf 1204357) (lf 1204357)) (lf 828755251310133384) (lf 745551) (lf 1859763)) (node (lf 927837190414786694) (lf 11879686313) (lf 14698569875) (lf 3195139)) (node (lf 118209782145171) (lf 864792845495894168) (lf 140202833862875) (lf 3178845)) (node (lf 15100813457) (lf 17114341567) (lf 598057) (lf 589852))) (node (node (node (lf 13221601413) (lf 15301640259) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 7315497029) (lf 17114833147)) (node (lf 10403094675) (lf 12148170899) (lf 1108007568553951382) (lf 3293461)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 53332690051105) (lf 3309935)) (node (lf 55528894341157) (lf 106115691421873) (lf 15906676941) (lf 14362001443))) (node (node (node (lf 13355901063) (lf 16912449608) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 14027448519) (lf 141304224522429)) (node (lf 10182836929063844724740) (lf 846776247694688404) (lf 14698569883) (lf 3309863)) (node (lf 51129505521685) (lf 95507501207548606221221916) (lf 1153045214430625952) (lf 9664266256)) (node (lf 30239724216359) (lf 581699) (lf 17114718383) (lf 125355600674856))) (node (node (node (lf 92919001325703) (lf 15301697636) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 123709085573265) (lf 9445881521099197104318)) (node (lf 47832446984211) (lf 9076626847213796245654) (lf 15101305037) (lf 3350935)) (node (lf 18143888220177) (lf 35738356211759) (lf 7449927719) (lf 10201137176)) (node (lf 1035927981531652230) (lf 56630687883271) (lf 1153052362329948336) (lf 15772057652)))) (node (node (node (node (lf 1597587) (lf 125357211287616) (lf 1597587) (lf 1597587)) (lf 483373) (lf 1679555) (lf 17114783959)) (node (lf 114908697059465) (lf 106114751733905) (lf 14094467220) (lf 3293443)) (node (lf 118209782145159) (lf 4094124083) (lf 15101321431) (lf 3211615)) (node (lf 123708011454617) (lf 12819292335) (lf 876643) (lf 15435874332))) (node (node (node (lf 1543577607) (lf 876611) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 15906513101) (lf 17114816699)) (node (lf 12013756563) (lf 1482805) (lf 6376104027) (lf 3227927)) (node (lf 828750302635278472) (lf 68723570860085) (lf 53332622934048) (lf 3187075)) (node (lf 95119098552453) (lf 106115557171361) (lf 15906480301) (lf 876579))) (node (node (node (lf 22541666164743) (lf 126458199326806) (lf 22541666164743) (lf 22541666164743)) (lf 4228259887) (lf 14966972615) (lf 1153060609606779068)) (node (lf 12147925139) (lf 34638307581975) (lf 68725987057755) (lf 3260715)) (node (lf 3394345040695296950284) (lf 139101174472891) (lf 1876069) (lf 126453501706256)) (node (lf 56628540137479) (lf 1630403) (lf 131407143362735) (lf 138549740404776))) (node (node (node (lf 684626317392527492) (lf 15435915366) (lf 684626317392527492) (lf 684626317392527492)) (lf 35737416622121) (lf 14027432081) (lf 141304359002337)) (node (lf 10256777044238822162438) (lf 101717107974313) (lf 1135030266232520908) (lf 3342663)) (node (lf 53328528777233) (lf 69823216672815) (lf 131407143297191) (lf 126454038577176)) (node (lf 2751782949) (lf 127007486173319) (lf 1007667) (lf 12214362166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12aa31ac5a10c69 0x141c255489187e2 0x183417c489387ea 0xacc17a42f185e2) (w 0x2256315866c85f3 0xe2e1c583950469 0x12ca44bc5fd0cd9 0xb8244cc61f0a5a)) (q (w 0x6ec113837f03ae 0x1a5434d86c90dba 0x226e00986930d32 0x227630686170b05) (w 0x227e30586110ce1 0x12742da803b07d5 0x123c31c865b0936 0x148c28c842e9143))) (q (q (w 0x229630184ac9147 0x196a453c2a905c5 0x187c25b48a98c6e 0x12ea456c10b1157) (w 0xb0a25ac4b50c16 0x22be1a284bb819e 0x22c615d82b90299 0x1f2a459c193027d)) (q (w 0x8d245ac30d0616 0x4fa1c4c3890726 0x1a0432f48b78322 0x39424e48b98c6e) (w 0x207c2da88a89177 0x1c0a45ec8271052 0x18dc32f48bf8e82 0x230e1b288b89183)))) (q (q (q (w 0x1b6a462c3a50469 0x14c445548c78e82 0xe5c33a48c9891a 0x23361cb81729197) (w 0x233e31083a305e9 0x1ff2468c5b50ad1 0x1f22469c7cb060e 0x234e4698305061e)) (q (w 0x1dbc3b583030ee1 0x233c3fe48d391a6 0x147c25b48d59052 0x23662fe866891af) (w 0x22d43b583090ee1 0x236e31b865c916b 0x6f40e288790469 0x237e1bc866c91bb))) (q (q (w 0x2302470c1e50469 0x163443448e38cfe 0x1b0e3a086c291cb 0x1e3235ec6bd01f5) (w 0x183416948e781ca 0x23ae14a823491d3 0xb12476c2a107a1 0x19a41c248ef8552)) (q (w 0x1faa478c5ff0556 0x16d433148f381ca 0x23de309865c91eb 0x1c2247cc0e50ff5) (w 0x89c20d86e10e42 0x16942eb823491f7 0xb4a47ec35f06ce 0x8247fc0df056e))))) (q (q (q (q (w 0x175c2f9490181be 0x24161b882f49207 0xf3a483c3650cbd 0x197a484c191072e) (w 0x57c0ae84dd066a 0x89c35186e29217 0x2436246849c8dc7 0x12aa487c62105e9)) (q (w 0x7a41784911912e 0x8d248ac38f1227 0x14c445649178c76 0x1afe39d86be915b) (w 0x24663e383070fc5 0x246418683010f91 0x246e12382349233 0x8d248ec1e305e1))) (q (q (w 0x67c3f2491f8736 0x67c40d49218fde 0xa8410d492390b6 0x147c25a4925838a) (w 0x24a6318866c924f 0x24ae305861905ed 0xbda496c4fb0a99 0x1b84113492f8c42)) (q (w 0x64c29285548dc3 0x24ce15085f89263 0x17ea49ac2a1079d 0x12b249bc5bd052e) (w 0x189c17b4939912e 0x43408180209277 0x24fe1508218927b 0x24f6424893d1025)))) (q (q (q (w 0x250627483530c99 0x127a480c0e71201 0x123425b494387d2 0x251e315864c928b) (w 0x1b624a4c37905c1 0x89c358894b8e7e 0x252c355494d81aa 0x186a355c083044e)) (q (w 0x180c16146418c82 0x106c45f87309297 0x253e1bd88bf8b96 0x1d124a8c6370ce1) (w 0x1cec34c406f80de 0x8d24a9c0130dba 0x5ca4aac36106d2 0xb020b9c2f51162))) (q (q (w 0xacc16a49578552 0x256e28484aa92b3 0x15aa4aec3790761 0xaa4170495f8b82) (w 0x5b419583a692c3 0x1a8c35043a782e2 0x1a8e15b80c28d43 0xb4c1cc824f0469)) (q (w 0x258e15982f905aa 0x8d24b2c2b90c35 0xde44b049678572 0x25ae0d682c492d3) (w 0x10ba4b6c3350799 0x17e42f984570b7e 0x9342f8496f87be 0x18fc11a49718bf2)))))) (q (q (q (q (q (w 0x1a6c34c801292e7 0x1a6e23385f08d33 0x17cc2fc843f0b89 0x25d619a864c8b8b) (w 0x1ce24bbc4930c81 0x3ac09449798dc6 0x10de21b864892f7 0x25f60f7896705e9)) (q (w 0x186a4bfc2b305a1 0x8d44be82b9065a 0x79c11a498183de 0x26161b8866a9307) (w 0x19224a9c953044d 0x11c42a149878b56 0x262e15e861a9313 0x106a36ec6dd044d))) (q (q (w 0xd7411a47058e0a 0x263e12782d2931b 0x15aa4c8c5ff11bd 0x5ec3c849938b86) (w 0x17fc3364995830e 0x1a543498012932f 0x1a560bd853e8d27 0x25ca4ccc0eb0961)) (q (w 0x14ac33d49738b52 0x6541e3499b8c7a 0x267e31b8672933b 0x99c2e5837512f1) (w 0x4ba4bcc6690cda 0xaa417249a180d2 0x31426e849c9347 0x12bc30182e4934b)))) (q (q (q (w 0x26a61f4856c934f 0x4ba4d5c603095d 0x231c38f49ad81a2 0x140425b48c7844e) (w 0x26c62ff864c935f 0xa9c17a49b38586 0x26de1f484a2936b 0x1f824dcc0c50941)) (q (w 0x186a4ddc7d30a12 0x19ea4dec4910576 0x7ac3e549bf873a 0x1f405449c18ffa) (w 0xcc4197861a9387 0x26fe31f89be8663 0x12aa4e2c3530f21 0xd8c4c649c78bfa))) (q (q (w 0x2726127836c931b 0x1d6a4e1c2a31385 0x123424f49cb80d6 0xd340bc83b2939b) (w 0x17e421f85f2939f 0xf2c147898c93a3 0x23405449d3879e 0x275e28d84b293ab)) (q (w 0x189c08b84950971 0x276e24684b893b3 0x2776038806b0ead 0x8ac15a81cf05a1) (w 0x24061ef89008457 0x5324efc55b0b05 0xa441e749e1899e 0x279607282d493c7))))) (q (q (q (q (w 0x228e3f487f71145 0xf2c1e8829b0711 0x27a623a855493cf 0x15524f5c51f0aa9) (w 0x162a4f6c4750a36 0xc409d49ef87da 0xd424f49f1827e 0x27224f9c0e30282)) (q (w 0x272616a82d3064a 0x26341c48269079d 0xa641c449f586c6 0x9ea4fbc3cb07a2) (w 0xe2414789f9811a 0x27dc1b1898d13ea 0xe3414d823493eb 0x27ee1e583d1070e))) (q (q (w 0x17ca4fec1ef05e5 0x13e433149ff8d1e 0x18841c882f29403 0xc401982d89407) (w 0x281e2e38580940b 0x165c504c59110a1 0x28360cf813a9417 0x246a507c5b50cb9)) (q (w 0x1442c3491b84d6 0x284e072849e9423 0xb4250ac0350ad9 0x185c16a4a178c2e) (w 0x286e2468a129433 0x17da350c6a10025 0x287614883cf04ee 0x287e2ad86230b0d)))) (q (q (q (w 0xbda510c2911319 0xe344c64a2383e6 0x2a2512c3d1079e 0xe8448f4a278116) (w 0x247e0e582d48743 0xacc17c826f05ed 0x28ae2d585f69453 0xb52516c62505f1)) (q (w 0x1474455498f931e 0x258e5148962945f 0x28c61c8862105f1 0xf3a519c9730ce5) (w 0x127251ac1990712 0xd7c11a4a3789f2 0x8bc1b74a3986ce 0x9b44cf4a3b8452))) (q (q (w 0x184c339426d9472 0x28fe2ad8580947b 0xbc24f9c60b13e5 0x18ac3354a41871e) (w 0x20441a6878e9487 0x19d42eb8972948b 0xd343cb4a478cf2 0x4244674a4990ae)) (q (w 0x23145234a4b8566 0x231630e85cf137e 0x28865128a2113f5 0x28961b1829b07a1) (w 0x293632d860f0add 0x25cc11a839d0ce9 0x19dc3038678949f 0x190e2d486428cef))))))) (q (q (q (q (q (q (w 0x10122f0c5a50bc1 0xf8c2ae440587be 0x100e1ef84028abb 0x28c21f5c3dd07d5) (w 0xc04525467985fa 0x16ce2cd85b29463 0x7822d8c59b0b61 0xf6424541e1834e)) (q (w 0xfe61eb83f88917 0x172a2e6c59d0b99 0x167c2ac45cb8b3a 0x6ee0d281ba8ab3) (w 0x25f248ac1191229 0x8b44b7497d8c4a 0x25be0ca89f6845b 0x9b2450c42b1141))) (q (q (w 0x6544fa426d8786 0x260631289808787 0x226a478c2a911e1 0x1a7c009489b834a) (w 0x1a5e34b80128d3f 0x89a009c69d0025 0x1b6c113469d8db2 0x89e36f82268db3)) (q (w 0x106a36dc7010835 0x1c1c20d46df8e06 0x1c0e384841a8e03 0x122a20dc70b0835) (w 0x1c5424547078e26 0x122e388848a8e13 0x1562385c7250ab1 0x1c8c2ac47118e4e)))) (q (q (q (w 0x1c4e3a186348ab3 0x1aea31ac73d0c69 0x1cfc34e46bb8e7e 0x1b6e39f86da8d3b) (w 0x1562245c73f0915 0x1cfc31a45598e7e 0x1b2e3a086ca8c6b 0x1b6234bc7410d2d)) (q (w 0x1d0436f46d98e82 0x1ace39d86b28dbf 0x1b52366c73b0d99 0x1cec37d46d58e76) (w 0x1c1e39d87068df7 0x4a385c73b0e15 0x1cd411340138e6a 0x1c0639a8700844f))) (q (q (w 0x1ada357c7210d5d 0x1c8436346b78e42 0x1bf639086fc8d8f 0x1c6a387c7210e1d) (w 0x1c8434f47158e42 0x1c0e39087028d3f 0x1b4237ac6f70de9 0x1bdc35446d18dee)) (q (w 0x1ae637b86b88d53 0x82212c4250041 0xf7401043e187c2 0x1bde3d9802087bb) (w 0x821e9c3d30041 0xf8c01043df87be 0x107e20f802087c7 0x82215c42b0041))))) (q (q (q (q (w 0x20e4010471b8f9e 0x1c8e41680208e43 0x82392c8170041 0x21240104727908a) (w 0x1cee41880208e6b 0x8239ec8010041 0x1dd4010473f907a 0x1d0e41a80208e83)) (q (w 0x823bac7e90041 0x1e5401047558eaa 0x7e00f842e8043 0x10ba00cc019085d) (w 0xc0c48a401d803a 0x1c460d58710885f 0x1c2a2acc1ab0ab1 0x25f4178470b8356))) (q (q (w 0x1ece21088a08f2b 0x1c92136c3b704d9 0x15ba1dbc10d0206 0x137430a864f0b56) (w 0x1e923e7c4a3093e 0x213a3f4c345068e 0x205e2cb88018b2a 0x20b615682ab12a5)) (q (w 0x20c616382c30362 0xb544c78033039d 0x43408183dc906b 0x20f631285869073) (w 0xa5c1b5484583d6 0x198c32d85fb0c76 0x16e41b648498b6a 0xb6416a856b056a)))) (q (q (q (w 0x17c2450c1c51432 0x197a48ac5b708f6 0xdb4169495384ae 0x25f6309863f131e) (w 0x27d60e282b705a9 0x1c6a4fbc3a1121d 0x17ca525c0dd01c6 0xfcc34c4a518b9e)) (q (w 0x294e25684b10912 0x21f252ac1c305a9 0x200a52bc8590b26 0x1e3252cc8090b26) (w 0x153252dc347069a 0x297e2908a5d88ea 0x128c45d849107b9 0x1fac2c987f094c3))) (q (q (w 0x21ec2c9885694c7 0x299e0f5858294cb 0x29a6310855b0b9e 0x28e41368395079d) (w 0x29ae1c683ce84db 0x19aa136c26d0795 0xe41684a6d8b8e 0x8ae11582b514df)) (q (w 0x198c32f824d122d 0x29c631b8674922f 0xb4c01c8253039d 0x198c32f861305a2) (w 0xad411582d2839f 0xa6414782348457 0x29ce07686988533 0x24a253ac371078d)))))) (q (q (q (q (q (w 0x33409749298a0a 0x29e608a80c294ef 0x3b453dc2b105c5 0x4741c782f494fb) (w 0x29fe31382b305fa 0x29c2540c5050a7d 0x29c2541c61f0a62 0xe5c4094a858c3e)) (q (w 0x180c1714a87871e 0x2a2e31d865e9513 0xd6e1ad82270dd9 0x2a02009c0130d69) (w 0x11140444a8189c2 0x37c07383d2888b 0x2a3e073849c951b 0x1c92548c0c70d3d))) (q (q (w 0x2a4e00c801d003e 0xb9254ac5ff05c1 0x7439a4a9783b2 0x29c254cc88d0032) (w 0x3c45394a9b8d02 0x1684325888694e7 0x1ba41ab4a9d8b36 0xe0c11386f286af)) (q (w 0x31424e4a9f863a 0x2a8e2d086489543 0x1932552c2af0c09 0xd061a08aa78c5e) (w 0x2aa612f82610cd5 0x2aae12f82610cdd 0x4ba556c68111b5 0x2a545544aaf818a)))) (q (q (q (w 0x1b9254ac25f04ba 0x1b6c3864ab18d3a 0x8fc2d9470d88e6 0x2ace1cf89f88b67) (w 0x29c255ac67d12a1 0x4744a24ab78746 0x19f45424ab98c4e 0xf241b18a469577)) (q (w 0x2af634282fd0722 0x2afe12f825d05cd 0x193a551c59b1545 0xcec5534ac18476) (w 0x4e00980d89587 0x1c1206cc5cf0bf1 0xd944bf4ac588d2 0xe441e44ac785fa))) (q (q (w 0x204434587fc9593 0x1c6406384ee9597 0x2b3638287010d32 0x210c567c68b1029) (w 0xb5c309865e95a3 0x16cc371872e95a7 0x167433445b38b36 0x18cc3364ad58b42)) (q (w 0x20a256cc37515af 0x223a56dc67d0d16 0x2b7656d88270d0a 0x19a256fc5cf0ced) (w 0x2b862858541089e 0xf72571c375075d 0x743904ae5807a 0x2b02573c019003e))))) (q (q (q (q (w 0x173c33d4ac1847e 0x2bae0fe82e495d3 0x19b2513c195144d 0x47417d4aed86e2) (w 0x2a4e4128a9295df 0x17da578c7330b95 0x142c3364af3853a 0x2bde319866a95eb)) (q (w 0x2be624f844109fd 0x2bee1b485bd11b5 0x127a579c5c715e5 0x171c4c24afd87ba) (w 0x17441fd8464930b 0x1196297808f08f2 0x16c2460c67d1181 0x172a57fc7030e5a))) (q (q (w 0x16ac2fd4b018e72 0x2c1621988fa9607 0x2b8a583c5cf0b05 0xa043704ae38676) (w 0xdec1d84b0984fe 0x174c0f785829617 0x2af414d8a46961b 0x2af634286210722)) (q (w 0x7c00c801d0e75 0x165442e4b0f90c6 0xe1637983849623 0x1a6a379c60f0cf5) (w 0x19242a185c70b56 0x2c4e56c88fa8d37 0x291a4c8c99105c5 0x28ca523c6850716)))) (q (q (q (w 0x1a1414d82910716 0x2c56308849a9467 0x2c5e15281950799 0x127424f844107d5) (w 0x2c6e00b80df1633 0x14fa58ec63b0cb9 0x9dc5274b1f889a 0x2a1657d8a8512a2)) (q (w 0x8d44aa85bd0cb9 0x2c8600e8ae495f7 0x1104591c01907d5 0x1602592c49d093e) (w 0x1c0a593c6710c1e 0x1c12594c50b0a0a 0x2a62595c50b0a0a 0x211a54cc88d003e))) (q (q (w 0x137429f4b2d8a62 0x2cc6230867a965f 0xf0c4e982771319 0x150a1e1c19512de) (w 0x13a429f49d388de 0xa6c14882349667 0x2cde30982d4966b 0x1d7259cc0e70041)) (q (w 0x2ce23aec8790786 0xde44c84b3981be 0x15762d3855c9323 0xf82537ca6f05a5) (w 0x18ac3344b3b892a 0x16ec27e88a8967b 0x175c1d28672967f 0x27f61cf89fc9683)))))))) (q (q (q (q (q (q (q (w 0xb5a5a1c08b0145 0x164c3e84b458932 0xa5c1468234968f 0x19ea5a4c5f5137e) (w 0x110c1f54b4b8a62 0x2d3e1f6840e969b 0x2d225a8c5930f2d 0x2c7c2a14b498b9e)) (q (w 0x2ac65588286963f 0xb825a9c05b0429 0xb925aac37703ba 0x1b7434f8a7303be) (w 0x2d1c3eb4b578dc2 0x16343ec4b47902e 0x2d6e2e785f496b3 0xbca5aec2830765))) (q (q (w 0x16ac3274b5f83c6 0x215452488511692 0x119c28085930b1a 0x2d2630f85430a7e) (w 0x2b0412f862d1609 0x2b0c326864f0a86 0xd3458f83b3075e 0x21dc3dd88370f3a)) (q (w 0x164c3ce4b059692 0x2c142748b1f8f2e 0x2c1629a8691168e 0x2d2640f85931031) (w 0x192a582c995160a 0x11842024b61868e 0x2d400c83de96c7 0x126c24f84f709e2)))) (q (q (q (w 0x1ca42d84b6580ae 0x2da6238854096cf 0x159c2504b6b830a 0x2a4017808896db) (w 0x9d404b402f814e 0x267a13ac16f02da 0x1a2432d4b6f8c42 0x2dce28084aa96e3)) (q (w 0x196a5bac4f90945 0x18841364b778b6a 0x2cd4535426d8722 0x2de64fd835f1472) (w 0x284a511c6251445 0x173c5194a138c32 0xc9c0a64b7b8c3a 0x235e08588d696fb))) (q (q (w 0x17ea508c04f1421 0xcc4d44b7f8b6e 0xf242f38aac9703 0x179e4cf85d71472) (w 0x2de2556c681133d 0x24ac25c4b838d16 0xe2c1e5492b8222 0x163c3ec4b85944a)) (q (w 0x1340a04b878fa2 0x28642b64b898276 0x16e40e4856a9717 0x2e3e2ad856a971b) (w 0x1c6a5c8c55b0ad1 0x1c6a5c9c1130232 0x1a825cac0e701be 0x106c52980ef01e6))))) (q (q (q (q (w 0x123424d4b978e0a 0x2e6e08f89da9733 0x2e7626f85030a7d 0x2e7e1a58ac10765) (w 0x2e860d381a905c1 0x1d4a5d1c0f5095d 0x119c240840f00da 0x2e8a5d2c3d507ae)) (q (w 0x23b25d3c3d907ae 0xcac48d48ed8612 0x210a5d4c3d10796 0x1a1c34688470c56) (w 0x186a5d6c5511757 0xde44234baf8ab6 0x126c01d849c9763 0x2ed60bd85429767))) (q (q (w 0xb6416982b715c9 0x5ec0678128976f 0x2eee0c381289773 0x12745dec0b707a5) (w 0x2efe26784d71766 0x2ef25e0c5d70ced 0x256c4234bbd81c6 0x2f165de849c9787)) (q (w 0x1814342862b108d 0x20ea5e3c3db07b2 0x211c33885cf0b1a 0xf6c1ec86050c56) (w 0x164c4154bc9906e 0x1f3449288369797 0x103c2cb859300b6 0x20ba492c3d507ae)))) (q (q (q (w 0x33c3c94bcd974e 0x2b4432f83350586 0x232a5e7c3a91086 0x232e31588470c3e) (w 0xaa416183450f25 0x2f460628a8d0fce 0xdcc11c82270e25 0xb041d9837706f2)) (q (w 0x1ec41a28181075e 0x2f4e1548419107e 0xcd433e8bb1075d 0x20da5d8c6610cb6) (w 0x2f5e2da8bd58b26 0x20ea5e8cbd10939 0xde42c68847118a 0x16d441b8841075e))) (q (q (w 0x196c19a8bd984ae 0x135426c86890cbe 0x12042a94bdb899e 0x1aaa5efc68917bb) (w 0x5845cf83b30136 0x13a40c0834d0a86 0x104c003883f0f62 0x1aae30e8ae88137)) (q (w 0xf5c2e6857d1076 0x1ce442383db082a 0x1e409c45cd8dc6 0x50c04d879295d3) (w 0x12ba5f0c37306ee 0x2f8e1ec83d701d6 0x35c040834902b9 0x18d438986b1044e)))))) (q (q (q (q (q (w 0x12bc16e860517a6 0x20fc3d883d907ae 0x10641ed8011000e 0xde41bb81430103) (w 0xddc040415d86e6 0x1732040c37306f2 0x173641f87b10506 0x2f843c9812302b9)) (q (w 0x7c27e8bd082bb 0xf4a31ac8410182 0x5c4047863515d2 0xdc40ae8753031e) (w 0x2ef45f0884317c6 0x1e4a0aec7930302 0x2dcc0ae46358302 0x57a0aec3d907ae))) (q (q (w 0x1abc35b808301ae 0x20fc3d88b09050a 0x1c4e2098011000e 0xb4c15a82b70299) (w 0x1f9c38987cd061a 0x13743c983450672 0xec419a823b1182 0x2ef40918143075e)) (q (w 0xc340e282d895d3 0x18742e7867097a3 0xf641eb895a97c3 0x2f94574884697cb) (w 0x2efc40a863502ba 0x9744a64ae98ffe 0x18bc0c085371582 0x18141d783ad0586)))) (q (q (q (w 0xf64154834712c2 0x44003883f0f62 0x165c415494d87b6 0xd343c94ac18f9a) (w 0x210c31a83af17cf 0x1ffc5df815d15d2 0x1afc36e415d902a 0x1ec4453833701fa)) (q (w 0x2ba6008800d107e 0x13745e2c48d1789 0x1f3418682d297d3 0xa9c5f48713177a) (w 0xd6c36080fd05c6 0x3441f87b1044e 0xcd441781430022 0x8ec54a8ae90fce))) (q (q (w 0x3609183af0762 0xf6c1ec83211549 0xc845f3800c8643 0x1234456400d875e) (w 0x34360c84706b7 0xde4360400d905e 0x20544198635001a 0xaa4302400d905e)) (q (w 0x32389c3db07b2 0x363ff883302ba 0x5761ec83d7095d 0x2ef425180350271) (w 0x2a962cb87cc915b 0x3ac4564ae980f6 0x2f14417819302ba 0x30424e48ad801a))))) (q (q (q (q (w 0x22b645683d3016e 0x17545e2c5210ced 0x7c00c83d297d3 0x10f45f6c47517d7) (w 0x1a0c4984bef9082 0x1e4c1a689469263 0x137427c884317e3 0x22b45f78931108e)) (q (w 0x3640a8bbf001a 0x2a92456c45d02e1 0x1d4c0cd813700fa 0x24c6185892508e2) (w 0x4ea5f7c5950f99 0x2fd605d8bf38322 0x6440a08ae91055 0x345de8bf507a6))) (q (q (w 0x2ef631184b895d3 0x34574830f1581 0x2ba61508908801b 0x2eb25fac30f17e5) (w 0x11645f54bad8a3a 0x155c2a884a30876 0x2fb25fbc841033e 0x2ea416c4bed88f6)) (q (w 0x26341448a349753 0x2ea64208ba906c6 0x2fe60e2830905b1 0xb645fdc3091581) (w 0x70c5f74bfd86ca 0xc245f74bff87a6 0x20dc5ff80bf05a6 0x2fe45604c0186ca)))) (q (q (q (w 0xd945fe8c0117f3 0x30060e28ac097fb 0x1a3c18481991751 0x18a45e388ca9753) (w 0x20bc280864d0bfe 0x13a40bd8ba70a7e 0xcd43c98ba91066 0x16543e6830905a6)) (q (w 0x20dc5ff8837017e 0x1ffc00687731802 0x20aa5d4cbfd1086 0x2df45fc4bc797aa) (w 0xb525fccbbf178e 0x2ea45fc80bf17f6 0x2fe629286769753 0x19da5d4ca8d1751))) (q (q (w 0x19725fec5d50a66 0x2ffe2e1863706ce 0x300619384fd0cbd 0x1a045ff838b1505) (w 0x2dc24e4a839082 0x123432f8327029a 0x18125ffcba7105e 0x300e1ed83d90c52)) (q (w 0x1ab40fe86cd0375 0x264333808312c2 0x242c29f8543069e 0x23bc302812f0586) (w 0x137427c883302f6 0xf6c00383d917fe 0x211c2af81430826 0x33c5d3882f1506))))))) (q (q (q (q (q (q (w 0x2b441548c030f26 0x232a04cc6450752 0x18a434286ad965a 0xf64302862b108e) (w 0x210c5d3882f07b6 0x1f9c1548bc70132 0x343b98bbf1752 0xaa425d40998ffe)) (q (w 0x1e4c1a687731217 0x2ec1f483d29507 0x12344198a2f093e 0xde41b988470136) (w 0x1f9c54683af06ee 0x1e4c0bc834d1506 0x1dcc5d3882f0286 0x3404c8bc7102a))) (q (q (w 0x20aa04dc8430ffe 0x8ec2d94a2f974a 0xec41d785630642 0x104c1ed83d50f62) (w 0x71411a883704b6 0xb5c18b81ad037a 0x21041d7833505a6 0x22aa1eac8150ffe)) (q (w 0xf541bc8847165a 0x19143ff8ba7105e 0xf563b9881502f2 0x26400687930292) (w 0x2ec06080b70136 0x2f4c3c9409b817e 0xaa44578792816f 0x343b9809b0fce)))) (q (q (q (w 0x26e04c88150ffe 0xb4c16b81c3062d 0xaa445740bb951a 0xc9c05d87e7017f) (w 0x20545df814d065e 0x26404d83d30ee6 0x363c987ff001a 0xf2a04cc6371681)) (q (w 0x117c25c409b8322 0x1f409b40c1896e 0x110424f4317831e 0x2be424e432f893a) (w 0x20ac4c487528ac7 0x1d4a455c0790b67 0x1e603c88ab0312 0x2fb2055c2a30155))) (q (q (w 0x18ac46f48ab9082 0x20ba541c847115f 0x13dc2514af98a3e 0x2ea624684b2974b) (w 0x2efe2598057096d 0x46c5f6c3fd0969 0x301627d8bff803a 0x301e28088af1659)) (q (w 0x12f2604c4590039 0x16d42b54c0b8236 0x303e280854c981b 0x22ba608c06d0259) (w 0xaa41614c138a12 0x6b406287ce982b 0x277a3e7c2c10586 0x20dc30e85cf03da))))) (q (q (q (q (w 0x163c2c987cd1076 0x86260bc82b0b2e 0x2f0a60cc077061e 0x2f0e1ec83d7182e) (w 0xecc1d8834d0101 0x2f0c0064081974e 0x144c11e88c69787 0xd341d9853f02c2)) (q (w 0x1e4c33e884309d2 0xdcc1bc8377108e 0x106441f87b1082a 0xabc5584161830e) (w 0xebc1718abf0476 0x165c03681610762 0x20fc3d8812d1056 0x61c3ff8bc30286))) (q (q (w 0x1d451341618ee6 0x249423384710ea6 0x181415487e70612 0xa8434288470c56) (w 0x20ac2cb87cd15a2 0x8f640a83db07b2 0x8f220ac5ff05c5 0x5863ff800d02c2)) (q (w 0x53220cc61f1289 0x72289c63b09b2 0x231e26784fd17da 0x3ac42085b51762) (w 0x199434881870a26 0x58411e83a90a6a 0x1ffc5e1882f0ee6 0x289e5e3800d0036)))) (q (q (q (w 0x211a5f6c58f1075 0x5840758a270832 0x2ec20b0cbc3105e 0x16ec00d84fd0a26) (w 0x14bc298801d0d22 0xea40c3816109aa 0x344208773047a 0x2f0c41785350ffe)) (q (w 0x57c238808282c3 0x22ec26e882b0a86 0x1abc1a287e701ae 0x8ec11386e10d6a) (w 0xec41d78a950642 0x44003883f0f62 0xde409181430826 0x18d44178793091a))) (q (q (w 0x2fca008c847000f 0x1f9c041c30b01ca 0x2b3c421862b0e26 0x20bc0878011102a) (w 0x2fb44154011908e 0x12e40afc40101af 0x4430f810f091a 0x345e1882f02c2)) (q (w 0xc9c4f040118ffe 0x20ac5eb865d0cb6 0x1c4c314862b1086 0x43c00d80830fce) (w 0x1a041c35b108e 0x20c40a86c1094a 0x20e308865e800f 0x443ff80070019)))))) (q (q (q (q (q (w 0x58603b8ac0800f 0x133c27e80930039 0x20541cb865f02e2 0xcd41a983451086) (w 0xaa438982c30c52 0x31407287e70f26 0xc8608388410272 0xebc0e283450fcd)) (q (w 0x75416f8837042a 0x173c41d857d0b1a 0x20413e82850f9a 0x19dc3c987530b8e) (w 0x6440b2818f102a 0x50c1ed832102ea 0x256c423816102ba 0xf641eb84ab0a02))) (q (q (w 0x50e600801c8103 0x58626b84cf0939 0x340038081105d 0x2492003c0110ffe) (w 0xc241e1875308e2 0x20ac2cb87cd1082 0x5960bd87928103 0x1ab2190c4dd0a7e)) (q (w 0x20bc1908bcf0c56 0xaa43898ba70c52 0x2063b980810fce 0x2f5c2678b7d0cb9) (w 0x232c421882b179e 0x6c15487130c52 0x231c48343218a02 0x46c00d88410a26)))) (q (q (q (w 0xc241e144138a02 0x165c4c487cd0ea6 0x20ac3c9817b1082 0x104c421879309d2) (w 0x2045e683210fce 0x251441740818ee6 0x188c06b4321974e 0x1dcc5d3882f0787)) (q (w 0x301c19087ff000e 0x210c5d3882f0236 0x1dcc0068081102a 0xc863ff8011000e) (w 0x50a209c01b0a25 0x210426a814d0a5e 0x111c5ff41438036 0x210432f865d099e))) (q (q (w 0x133c5ec865a8833 0x106419a8327029a 0x104c0a181870036 0x1dcc04088150642) (w 0x343ff8011000e 0x1ffc0038773179a 0x22ec5d38772800f 0x95c0a6836b09ae)) (q (w 0x144c32f865b064e 0x6c34483a909f2 0x1c41987ff001a 0x6645f181708023) (w 0x5341c9809109aa 0x1a3432f83271472 0x210427c8011102a 0x6c28980071066))))) (q (q (q (q (w 0x2dcc2a84011801a 0x3022040c3d907ae 0x196c2ab85510886 0x1a340cc85508287) (w 0x133c60243218a3e 0x210428f83210827 0x104e28f84128643 0x53419386890cbd)) (q (w 0x2104209801b0a26 0x1e4c0bc8bda8827 0x1dcc19088150826 0x181c3088bbe8643) (w 0x44190882e8827 0x1ffc00680071066 0x1a340cf85508643 0x147c0af84b48833))) (q (q (w 0x444178321021e 0x460038833001a 0xd340afc179075d 0x12341e18bbe8643) (w 0x7b450f43c38a3e 0x111e2c7883b0802 0xf0e5d383c3105d 0x43c267c15d105d)) (q (w 0x296c60a44d581d6 0x4e406280e50fce 0x144e03b8aa489af 0x64c26bc4d509ae) (w 0x210c41583c30ee6 0x20cc3ff800d0022 0x135409f4011800e 0x144c2cb87cd061e)))) (q (q (q (w 0x1dca26ac82b033e 0x4440a84d50786 0x1ffc00680071066 0x3615085fa800f) (w 0x15ac2da80e51141 0x2b040cf830d038a 0x1234557849c8023 0x1d4c0368ba7105e)) (q (w 0x1dcc4158175032e 0x210a008c7ff0022 0x1a2434188151506 0x153c2ab85010d1e) (w 0x135600e88aa8787 0x1352289ca2f0785 0x155c31c847b08ea 0x210434485b50cb6))) (q (q (w 0x135426888ba8c6b 0x155c2a8847b08ea 0x37c53044d19082 0x15a426b81cb15ca) (w 0xf0c2f6882b0ad6 0x210c268868f102a 0x4428987730c6a 0x156c06b40118ffe)) (q (w 0x125406140118022 0x35e08280db056e 0xf5c5d181930ee5 0x445e343c387b2) (w 0x2c0a268c4f90023 0xd341d9864f04fa 0x137426888430f26 0x442a4854702ea))))))))) (q (q (q (q (q (q (q (q (w 0x144e31d8b3489a3 0x134626881991029 0xf3a2a4c01d17d5 0x17b6146821304de) (w 0x71418488ed131a 0x1a3c41585970f9a 0x2c7231ac4d11082 0x210426a46ad8b6a)) (q (w 0x211a26ac43d08ea 0x1a24341884317e2 0x301c42146af89ba 0xf5c25584f9105e) (w 0x1abc2aa850107b2 0x2054357c4f109aa 0x134400887ff0c6a 0x263413b85c48c6b))) (q (q (w 0x23b451283cf06ca 0x2fbc42082a10612 0x20dc35788150d1e 0x443ff84d10c6a) (w 0x134642085488023 0x241a2a4c5230a9d 0x3ac26746358d1a 0xde41d644cf8216)) (q (w 0x1ad6255882e8d5f 0x1b0628b863d09b5 0x22ae22c845b0ced 0x314268848f146d) (w 0xcd41c582c31156 0x22a44718257087e 0x2eb441748c79082 0x33c3b9819f0102)))) (q (q (q (w 0x231c42183530586 0x50c5fb40818552 0x28dc3b9848f033e 0xb0c06280cf0946) (w 0x18ac421865f066a 0xaa44208081108e 0x146426840818c52 0x10ec0c985510a46)) (q (w 0x31406784a30ee6 0x20440a83450586 0x2be2040c7130552 0x2042ab854d0786) (w 0x140428f86b48103 0x9d20a1c3d907ae 0x4e4025845d013e 0x50c2a784cf02da))) (q (q (w 0x31406787730326 0x2eac40a83450586 0x1e4c15480070102 0x1ffc00887e70e26) (w 0x135434185548103 0x33c29087730326 0xd4c31582c3108e 0x13c427b884309a2)) (q (w 0x1e4c389808109f2 0x443f387ff0552 0x126c308865a8023 0x1552040c43b087e) (w 0xde4171409f833e 0x3d413ac2a90287 0x10fe2498bbe8787 0xb02040c43d0101))))) (q (q (q (q (w 0x11942d9445d868e 0x1ab459a85fa88cb 0x20ec2c688370b6a 0x5ec2a1846708ca) (w 0x13f427a84d10f26 0x2e9c417884109ba 0x11963ff80111066 0x11943318bd71055)) (q (w 0x133e22d85f288cb 0xd943f3890b0f25 0x210c5688465066a 0x232a232c8150ffe) (w 0x193429f86290a02 0x2e9c41784e902f6 0x13563ff80111066 0x1ad623288150f26))) (q (q (w 0x158a375c6b30dd5 0xe5c33a88c78c7a 0x140424686451197 0x1e4c0bd84e90a7e) (w 0x2e9c41788470c3e 0x1ffc23280111066 0x14c4664907902a 0x2a3409480eb097a)) (q (w 0x1f9c2808907018a 0x13a41a9817b0a7e 0x205400386b50f26 0x20bc423861f091a) (w 0x11940088833174e 0x59441946b58ffe 0x2fec16941658022 0x20543c984d5066a)))) (q (q (q (w 0xf6c1ec8605054e 0x1ad431587130fce 0x290a26ac7ff08ca 0x1e4c16e84e90d36) (w 0x59426a80c50252 0xf6435a862b0c0a 0x1194008883307b6 0x8f43ff41658ffe)) (q (w 0x295211ec0111066 0x20ac2cb87cd0612 0x8f45468a7907a6 0x1c4c30287e7054e) (w 0x59434288470c56 0x11945d3882f091a 0x1c1ed83d9102a 0x8fc55841658ffe))) (q (q (w 0x1b455d88430c96 0xde40968847165a 0xecc1b8837705ba 0xabc05d8335075e) (w 0x20fc3d882a70bfe 0x165c0c383a90246 0x1ffc008883302ca 0x178c1f48570847b)) (q (w 0xdc433a867b160a 0x18ac42383af0c3e 0x191460386050c52 0x61c1d483db07b2) (w 0x20ac2cb87cd0386 0x1ffc008883302ca 0x187c33e809885bb 0xb8c07583d48133)))))) (q (q (q (q (q (w 0x1e4c04c884706f2 0xb74421836112aa 0x48c42080bb066a 0x594546848d0752) (w 0x266415823d0ffe 0x2ee41f87b11561 0x8ec3c98339152a 0x1ffc1bc83af0762)) (q (w 0x444198165030e 0x211c33e8a8487ab 0x14fc4c4850107aa 0x21045eb8bb109ba) (w 0x20cc0b28597030e 0x184c30687ff0022 0x210c5f382dc87ab 0x20ac11e809907aa))) (q (q (w 0xadc53c409982ca 0x1c546809907a6 0x111c5e34099891a 0x2f3456080991056) (w 0x191405b40998ffe 0x2de00888330ffe 0x84c05d81d50b99 0xddc13e81ad0472)) (q (w 0xebc1d982c106e2 0xd1c315862f180e 0xc4c0c380b71086 0x1c4c31481230752) (w 0x444198ba7105e 0x2643f382a902ca 0x26656081f90ffe 0xa4405bc5d90be5)))) (q (q (q (w 0x20545688a0f1472 0xaa43898c0317a6 0x191400888331082 0x7143f387ff0b6a) (w 0x1f3441d855b0ad6 0x20dc2da85970b1e 0xeba0b2c82b0b26 0xe5c40a823d8302)) (q (w 0x5943c942dd86e2 0x59627e84f509a2 0xf56087810507a5 0xdc4223c94d1029) (w 0x14045e4867b0d0a 0xaa404c80111066 0x173c30e855f0c52 0x18ac423858d1076))) (q (q (w 0x20ba232c7ff0e26 0x1194268c4ab06b6 0x2643b983d907ae 0x1ffc389862b108e) (w 0x1342232c1651086 0x2643b983d907ae 0x1356071894289a3 0x123430f84b707aa)) (q (w 0xdc41cb84468bc7 0x2643ff80111066 0x253416f857c888f 0x171c2e788151076) (w 0xf5c33a867b0d0a 0x1ffc008883307b6 0x20aa2bec5010132 0x16ca34dc75308e2))))) (q (q (q (q (w 0x111c0b78175031e 0x178c417815d01d6 0x20cc00384d10a02 0x137404c87730022) (w 0x1ffc389862b108e 0x119441b81651086 0x24c426b8814888f 0xfa441583d507a6)) (q (w 0x39400888330ffe 0x1dcc50d800701ae 0x42c09c40d78132 0xfaa1eac0990ee6) (w 0xcbc06b83d5006a 0x5d406bc48d1436 0xf5c255853f105e 0x394008883307b2))) (q (q (w 0x35a1eac0990ee6 0x35e04c877301ca 0x119604c818f0ee5 0x35c0ba85430d36) (w 0x173206bc0111066 0xecc314837705be 0xd3432682dd075e 0x1d4c3c988150682)) (q (w 0x1dcc0ba84650322 0x256c423815d0132 0xf641eb80111066 0x124435142dd8ffe) (w 0x12c40a807907a6 0x5bc0b68139072e 0x57442380eb05ba 0xf5c06b882f12b6)))) (q (q (q (w 0x44419800707b2 0x140404c877301ca 0x137422387e707aa 0xf4a003c1651086) (w 0x12ca025c07700f6 0x7b410b4079880a 0x86c4fa804a81af 0xf4a0aec30d038a)) (q (w 0x26a415a821711c2 0x286416a82490096 0x7145e8815d13ea 0xc340728bcb106e) (w 0x2b0404c87731082 0x5760fa85828133 0x19ec2558b2d105d 0x258417283710afa))) (q (q (w 0x18742e7858303aa 0x18a4315855b108e 0x164c389883b106e 0xaa41ec83d70b1e) (w 0x210c3ff80990fce 0x19f445441659056 0x2ea16ec165000e 0x39448640bb8472)) (q (w 0x9740fd80ba87ab 0xde44b48189075a 0xcd456882c11762 0x211c330865b0c66) (w 0xaa416e87131806 0x4441980990fce 0x16d432280070ffe 0x12da003c165178e))))))) (q (q (q (q (q (q (w 0x4444a240118926 0xae448d40998c4e 0x85c10c82f705e2 0x20ec3e681eb060e) (w 0x1c420858f0b2e 0x1c31381110177 0xcc1e941659056 0x185c15d804f0ada)) (q (w 0xb7600382f505e2 0xf4e00383071549 0x12c223c2bb05ed 0x165c41d87cd03d6) (w 0x189c1e984658b1e 0x1a1e9c0070222 0xf4c0b2446588ca 0xc1c56041659056))) (q (q (w 0x20ea268c00707a7 0x6b42b6855b0b22 0x25aa26bc345058e 0x185c09e856d018a) (w 0xe8c46782dd054e 0x256c07588470c42 0x1c1ec83d7095e 0xb760b2882f09a2)) (q (w 0x1c2848a31108d 0xf5c16e87e70956 0xb760b2882f07b2 0x20ca2bec04b1581) (w 0xd141d742dd85ba 0x13445f188b28b67 0x59616e8165105e 0x12c3c984d70f99)))) (q (q (q (w 0x64c09d80c501ba 0x12e0b284d105ba 0xecc3e682850ea5 0xcd40e28175033a) (w 0x39416982d50276 0x1c02587e70566 0x15f2025c2dd09a2 0x20540cf813b01ba)) (q (w 0x59416e84d10096 0xb76312883a8097 0x59402581030af9 0x7ac10b404b800e) (w 0x2ee23280ba82cb 0x196a232c68911e9 0x134631b85b50cfa 0xbc2025c04b178d))) (q (q (w 0x13e424d44d78722 0x13e433f88a88afb 0x178e0f582f68b9b 0xee01a803b0279) (w 0x189c02780511255 0x1ad615382c28d37 0x1c2c782dd0175 0x2ee00383d31056)) (q (w 0x20e441583e917a9 0x12e02580070176 0x2ee0e280db05a9 0xb4a16ec51d0ce1) (w 0x7144ac43d385fe 0xd1c1d7475385fe 0x20de45282e48fff 0x12d425b84011675))))) (q (q (q (q (w 0xad416844b58c46 0xa244754843838a 0x79c1468218919b 0x23ae31282f291c3) (w 0x100a483c61d0b01 0x24362c185850c46 0x249621c84bf0835 0x1622495c62512c9)) (q (w 0x23ea498c5cf0c3a 0x7324a1c37d06fe 0x15a4127894d807a 0x21124b2c56b12b3) (w 0x7c3a0496b8ab6 0x26263c18019003a 0x278624880df0d45 0x2dba0a6c32b0299))) (q (q (w 0x2294171432b8742 0xc9411a4a1f81ea 0x289e32f865b04ae 0x192c01486a11249) (w 0x28be160864d0586 0xb0a518c10905e1 0x5340b6482d905a 0x29e6315894094c3)) (q (w 0x6ea541c0e1131d 0x1a7c36680f9152e 0x193a542c6e10dba 0x2a361a882c10486) (w 0x3e41728049095d 0x2abe22583f8954b 0x2ac61bc85091271 0x2aee0d281a908b9)))) (q (q (q (w 0x16343d487530f75 0x13410c4ac18b22 0x2b4606f86f6959f 0x12e257cc38d16bd) (w 0x39c52a4b038222 0x43408186f694ab 0x1ef40728ac0960b 0x29545824ac18c4a)) (q (w 0x258a582c2ff0566 0xbfc5608b050f82 0x36c07086f6963b 0xbdc0f48b1d165b) (w 0xbfc1598ac1160a 0x2c1652a86f69583 0xacc17b81e901be 0xc410b4b1d85fe))) (q (q (w 0x46437b4b3b8386 0xbfc1768b3b16bf 0x1545824b6f816a 0x2c7405a8b6f05e6) (w 0x1eea58ec2ff0566 0x2dce0e28b6f8b1a 0x2cec37b804d042e 0x1ef417f80b505de)) (q (w 0x1ef2177cb1d0c4a 0x2cee58e862516e6 0xb444c6838d1239 0xbfc15987c11676) (w 0x16c10d42ef85de 0x5e41d9812f04fa 0x2b043b480c50f12 0xb4419a82ef0f5e)))))) (q (q (q (q (q (w 0x1ef45b982ff0566 0x1272177cb1d0c4a 0x251c30284dd090a 0x6a44aa87c30c56) (w 0x121619a81ab0f82 0xe7c178811316bd 0xb540e1848503c6 0xbbc17f82b305a6)) (q (w 0x44c08c8b0485df 0xacc17787c5119e 0xacc52a42ef85fe 0x7bc4ef448585fe) (w 0x2b062c887a893bf 0x1ed2582c6fb0e65 0x2cee3d48b1d8b2e 0x67405442ef85de))) (q (q (w 0x23642564b5f8902 0x2dce035812e91b3 0x7145bec5b5171d 0x163c3dd87bd1757) (w 0x3ac4594bad8b26 0x64c596813a9167 0x22ce07588b300ee 0x2eb4596c5970f51)) (q (w 0x2ec607a82e4975b 0x267a5d6cbad0f69 0x25225e1c5cf0c3a 0x19825e3c1a9034e) (w 0x67c1e74bc9866a 0x6a40d38bb09797 0x18ac28486689763 0x11c42748542979b)))) (q (q (q (w 0x62418b87490f12 0x3ac18683170e92 0x1eb45d687c305ca 0x2cb40d481a705de) (w 0x1eb45d8876901ca 0x19d218bc7b505de 0x22cc17247498c3a 0x1eb40d481a7061a)) (q (w 0x22ce18b87b905de 0x14943418adf0f79 0x2e843e283710b22 0x1eb445987a9178e) (w 0xc5e18b87b905de 0x1eb418b8bb10ed1 0x23243db431785de 0x69c17280eb062e))) (q (q (w 0x1eb45e387c50352 0x210c11a42ef85de 0x15ac0f385b9131a 0x156c18481c50426) (w 0x165c3dd87a90542 0xbbc3d787c10b26 0x173c2e243178f6a 0xd7442148b38d0a)) (q (w 0x5dc09748c98612 0x286450a86f6965b 0x84c10d804f13ea 0xc243e088c9119a) (w 0x28560e282ef0f5e 0x13c50a803115a1 0x2324466821b0426 0x1ebc3e08309038a))))) (q (q (q (q (w 0xc5c3de8ac105de 0x26341c589e28063 0x2dba177cb85144a 0xc618b87bd0062) (w 0x24d218bc3530f11 0x118420149358722 0xc5c1604a158b06 0xc5e01887ab034a)) (q (w 0x2aec3d54ad18352 0x4942584abb8062 0x285650a884496df 0x2e163de858f0f69) (w 0x8d403d81bf0435 0x7a40f188cd0dee 0x243c17882bb0572 0xb12487c3910f82))) (q (q (w 0xc43d581a50352 0x165450787ba975b 0x2ec61a287888f77 0x26a5e3c6110941) (w 0x2ec43d5409b861e 0x6941608bb18062 0x2f3e0d480310f56 0x1eea5e8c5d71471)) (q (w 0x26c1e687a90a26 0x6943e082c1066a 0x2e841b880310f56 0x6a45e787af0322) (w 0x30a289cad10f86 0x1a2c3e147bb8292 0xa2c4ea4ba195a2 0x25a433e87c48517)))) (q (q (q (w 0x69c2898ba10f5e 0xc43d58ad10f86 0x20c51b45138ed2 0x1bac06a408389f2) (w 0x874007800506b2 0x644136421d844a 0x55429f85090f8a 0x1ebc182821d02b6)) (q (w 0x1f0c3b487c11762 0x6a416082c515a2 0x1eb401887ab034a 0x11642ab42258a26) (w 0x740cf841904db 0x15f41a284430f5e 0x184431c86f70f12 0x280432f80e301ba))) (q (q (w 0x1eac3e083350106 0x1ee416084f90062 0x1f0c0d281a9044a 0x1da401887ab15a2) (w 0x89606e86f68107 0x20c56886890f85 0x1bae284853e8833 0x1a040ad81550f8a)) (q (w 0x2b443e187af043a 0x121c3188604843b 0x24e25d0c1ab0352 0x150407dc3ab01f6) (w 0x24e6284800f0016 0x14fa5d8c43109dd 0x2e8449c8bb101f6 0x1c7433e87c50a12)))))))) (q (q (q (q (q (q (q (w 0x35435886b90d76 0x2eb4160821d068a 0x144c04184190f72 0x3c00580050352) (w 0x1eac56887c3034a 0x61c29f40058062 0x189451f400b8a12 0x3ee06787888107)) (q (w 0xc43d5821d975a 0x17f44ad4005800a 0x277a20ccae10896 0x2f3c3d745138c4a) (w 0x1e2623385408d73 0x1ec09884470ded 0x18940f582191832 0x7ac20241318542))) (q (q (w 0xb943d6493988be 0x6a40d380eb0222 0x17824efc0050f6e 0x16f42f985fb08b6) (w 0x1f041c68387046a 0xbc40f18a3895a3 0xa844878ad10792 0x1ef456083050f82)) (q (w 0x1ef40988b3a8f7b 0x4c63e0830516f2 0x12d425c845f003d 0x127419784f50dee) (w 0x4f403b807b091a 0x1ea418788ef018a 0x6943e08623163a 0x143db80310f56)))) (q (q (q (w 0x1ae45c281310f5a 0x11ec2fd413193be 0x8743b447a98b76 0xc43d58131043b) (w 0x1ef62468a368263 0x6a418b81310f85 0x14143838b2a8263 0x143df87b1001e)) (q (w 0x4fc34d8224801f 0x4440c8813b13e2 0x87418180050f6e 0x4c210ec0310f56) (w 0x69447742258d1e 0xc43d5821d0f5a 0x150c235800e834b 0x1ed424e84dd0a7e))) (q (q (w 0x12343e1862b0c0a 0x2fd43b481250d16 0x6a40d382e501d6 0x4c400287b70356) (w 0x8943dc821d0f5a 0xbda007c1a5018a 0x276415d84b71272 0x1a6c03d86f7092a)) (q (w 0x1eb43138307027a 0x6a40d389df1292 0x3c3d780050f6e 0x1407d8768800b) (w 0x2eb401887ab018a 0x2aec34287ae800b 0x1a0435c400f8f86 0x3c00287c50262))))) (q (q (q (q (w 0x2cec00287c50262 0x3e0258772800b 0x1c42018c3db0e15 0xf6c2ac404b87b6) (w 0x4c633e8bc281f7 0x27f20d2c68314bd 0x2e9c00741a78c4a 0x6ae3138b9a8353)) (q (w 0x2ea10ec59b1249 0x13d43d940bb861a 0xc5e31b897c844b 0x28822accadd1179) (w 0x1a14177469b85fa 0x179e34085e685df 0x16162c286090b11 0x2c6a05dc2b70175))) (q (q (w 0x165443a45898922 0x6cc47746b98b22 0x1c2e0de8ac68def 0x1c4600280cd1521) (w 0x198c569861116d9 0x7c59047698cbe 0x1eae5058b868ee7 0x1be4ee806f0eed)) (q (w 0xb123d6c04b0c09 0x19fc4a847af8372 0x1ece3418bdc8f63 0x1ed62de829d0bf5) (w 0x12ba221c4430cc5 0x2ada3dbc48901de 0xc7c17047b98c42 0x1dc1f047bf863a)))) (q (q (q (w 0x1f0630c8033106a 0x1d223e1c0f50255 0x2b9a3a4c6370d02 0xda433147c590f2) (w 0x3bc25648358b7a 0x243e2ca87e0917b 0x144636f871f0a21 0xb9236fc8471116)) (q (w 0x50238fc0f70562 0x6440a04925833e 0xc2c072807b1273 0xf7427f84a092fb) (w 0x193a4efc41f0856 0x163c44049f189d2 0x28862c7888293fb 0x1f0607287c113bd))) (q (q (w 0x21a252fc5dd0cf5 0x2ade4268a918b26 0x1d0a55dc1e50421 0x1f02560c1070202) (w 0x25f418582191832 0x5023e0c1c506ca 0x1f02106c3c1041a 0xc2c10681c50b12)) (q (w 0x2aec11a420d81ca 0x277c2168077119a 0xd7430c82b70ac6 0xb6416a836306ca) (w 0xf064be830b01ca 0xc2c07282091271 0x1dc49f442d8782 0x186415b849f07ba)))))) (q (q (q (q (q (w 0x25f418580e505a6 0xf04216820d085a 0x9b61368550841b 0xf0626084c50a79) (w 0xf4a216c4c50e11 0x60c5ae43d38566 0x147c08a84b4898b 0x14343344619802e)) (q (w 0x105433547098c62 0x1bfe37f83f88f83 0x14286850f11f5 0x25f633f87b89273) (w 0x14fa4efc6150941 0x25e2218c5410862 0x144184979800a 0x1a4e00286929063))) (q (q (w 0x1a8234bc0050d2d 0x1434c46a1800a 0x1a7e002869e8d33 0x1b8a370c0050dc1) (w 0x1436e46e3800a 0x1a76002869c8dbb 0x89a36cc0050db1 0x145294227800a)) (q (w 0x2aee0028b1294a7 0x2c2247dc00511f5 0x145664ad1800a 0x4e0028012959b) (w 0x29ca54fc005153d 0x145ab4a73800a 0x2b9e0028b9695a7 0x20b24a1c0051285)))) (q (q (q (w 0x14517482d800a 0x160028a84945f 0x2a1613e84670bf5 0x782584c46911f5) (w 0x202a589c69f0dae 0x1c6258dc8090b1a 0x1c665d887018e02 0x1cca58ec69f0dc1)) (q (w 0x114c1f985cb0d32 0x23ea590c89112b6 0x1504218870d0506 0x2d5e44e82f69677) (w 0x17d25aec55b14cd 0x1a925b6c253048e 0x1b3a352c0730d26 0x1d0a5bcc1bb0d3e))) (q (q (w 0x21bc00f8019003a 0x2e1e350841a970b 0x25825cbc1811665 0x12da5cdc1dd06fe) (w 0x2e8624a8627022e 0x2ab2220c4410885 0xcc109444397a2 0x184c32d4ba78432)) (q (w 0x2ec64c18584975b 0x1b6e36d871709d9 0xb04161802916f1 0x95c12683cc8e2f) (w 0x18ac16187fa849b 0x12aa5bcc64d0bfe 0x1af21f7c50f07de 0x8bc1b546bd8d2e))))) (q (q (q (q (w 0xbfc4bf4bc38452 0x7b42008586979f 0x140c3824bd18c46 0x78c4b34bd38a0e) (w 0x178a4b3c2f113ee 0x3d417145e38c4a 0x7ac2c54bd58552 0x165c15087dc97af)) (q (w 0x2d763128b5c97b3 0x299a5edc0510805 0xfb42c24a678c4a 0xb4c5db8a1297bb) (w 0x1602509c0e51712 0x16945c4c58300b2 0x1bec1fc4bb78b4e 0x10046054be38e0a))) (q (q (w 0x2fae08882f697cf 0x2fb609f80b50281 0x25825f7c58f10a9 0x38c4924bf183b6) (w 0x1234313861a924b 0x19ca5fac5a70b52 0x3d441b4bf78c3a 0x188c431850917f7)) (q (w 0x16942c2858103aa 0x3d42584bff8b4e 0x1bfe35086fe9803 0x2662601c62b0c91) (w 0x21524ccc2fb07da 0x180c5d14bd997b2 0x25342b44c0585ca 0x1224302494d8ad6)))) (q (q (q (w 0x302607b84ac980f 0x4f2556c61d1559 0x2152605c10501ba 0x14c1d34c178b2e) (w 0x305c3ee4c1b80ae 0x142407a8990983b 0x576200815c983f 0x3086159830113c9)) (q (w 0x15aa611cbb70805 0x8cc118887911ba 0x299a119c5a70b46 0x1e8a46ec5a70b4a) (w 0xde4533c3b10302 0x9f444688dd101e 0x30745ec882510de 0x309e4cb82e0984b))) (q (q (w 0x187433d837114cd 0x16942d4886f184a 0x299e5ec882504fa 0xeb4612c34d0f45) (w 0x1ec433d888906e2 0x9f42d285a90c3a 0x299e5338bd9104a 0x252419a82a705a1)) (q (w 0x814533888d0d5e 0x307413e81d50416 0x2e8a105cbd9104a 0x2432533c0f51512) (w 0xde41d881751836 0x160c2c2861d111a 0x10a411885a50416 0x209416d827d0b4e))))))) (q (q (q (q (q (q (w 0xd143d1420b97b2 0x209413e83ad0f47 0x187433d4a8997b2 0x16a41b88379111a) (w 0x2a243fb4c1b8b4a 0x2f644128c1b0416 0x2a26246857c8417 0x306e27c848d1765)) (q (w 0x82c614c8dd101d 0xde4488420b983a 0x160c407861d111a 0x164200886311ba) (w 0x2f6441285a70b4a 0xfb41058501183a 0x1b4c12086d89857 0x30be298820a985b))) (q (q (w 0x30c64468379184d 0x14045ec8825185e 0x169c2c181d50416 0x100c61486230b4a) (w 0x30a660e84291856 0x169c2d2862517ad 0x30ae2d2858497af 0x30ac0ea89071861)) (q (w 0x169c2d28bd7101e 0x140460e8bd9104a 0x2a105cc290416 0x2d2c4464bd789ba) (w 0x2f6615982f29697 0x16a41b883791695 0x187c4464b4b8b4a 0xb725a5cb4b06f2)))) (q (q (q (w 0xb762d285a90c3e 0x28ba2d4c26711f5 0x3ac17d4a2f8a1e 0x61c1d84c2986e2) (w 0x30be36686dc9857 0x1ce2618c60d05a1 0x2fbc4404c338dc6 0x1012105c20b186b)) (q (w 0x82c2f94c3780b2 0x192a61cc5a50b46 0x7544b44c3b8c56 0x169446e8583101e) (w 0x14243364c3d8b4e 0x31060d682c6987f 0x14f2621c3eb0935 0xdc45184c458a12))) (q (q (w 0x311e0d982c09463 0x168c2d286850be5 0x29cc36e4c498416 0x8cc2c988549897) (w 0x30062848c00989b 0x313e2d385a30ad1 0x23bc16182410db9 0x1664034812714e6)) (q (w 0x21e2093c2a91082 0x103c2c983e5189e 0xb941bf837d024e 0x2f4448681d512c2) (w 0x169462687f70552 0xfb423385a70852 0x218c311815d10aa 0x8c45ff83ed1802))))) (q (q (q (q (w 0x169410585f50b4e 0x312444682db0b46 0x8cc3ee4127986a 0xf962cb87dc82bb) (w 0x203c42a89fd11ba 0x2094347886f024e 0x27f615582c0824f 0x172628585c90cd1)) (q (w 0x49e3c181271871 0x100c5a58c25075d 0x23744838bb7101e 0x61c2d384290b4a) (w 0x163c44083e50c3a 0x19141d485350d22 0xe9a348c783024e 0x3d44318bd1012e))) (q (q (w 0x163c44088dd101e 0x1b40c1812d01d6 0x15142a584810ec2 0x10a411885a50bea) (w 0xea410585a70b46 0x1ca204bc86f0d06 0x25c1f242318d3a 0x215409387830d22)) (q (w 0x82c2d185a50be6 0xa9c5fa880e812f 0xebc160886306f2 0x6b42a087a30a12) (w 0x8cc2b584670fee 0x168c2d288790bea 0x1b9a119c20b0b4e 0xa1c03480610d2e)))) (q (q (q (w 0x21542c98232874f 0x1a24446886f030e 0x30742f988890cfa 0x168c2d28127012e) (w 0x1a6204bc7830416 0x1a82093c6dd03b2 0x192a0ecc0ef01e6 0x100a119c62f067e)) (q (w 0x61c3ff43e580ae 0x152e27486948a8b 0x3012348c303079d 0x1a5607a80430082) (w 0xeba3b0c6d90da5 0x1d840f0478386e2 0xdec1ba86e08ec3 0x1a461c786908f47))) (q (q (w 0x19323ffc1d505cd 0x164c0ae4415882a 0x2d2e42a815d8b2e 0x225402280f7145d) (w 0x18ac1a3896905c6 0xde42f986891112 0x21042d185990b4a 0x203c154886f0416)) (q (w 0x1f745f7888111ba 0x22265a587f7182e 0x82c2d185a513fd 0x188c61e49ff90de) (w 0x2fbc440888910c6 0x2d2c3fb8c170fba 0x100a444c9ff104a 0x241c5db8429094a)))))) (q (q (q (q (q (w 0x169c444888d0c3a 0x27fe2d28bef1102 0x27fc431868305b9 0xb764378889111a) (w 0x1a5c1a181b50581 0x15ec0f086d30db2 0x225c337895b04ca 0x25a41bc80f701f2)) (q (w 0x21042cc82a91322 0x6d616e850915b2 0x274a2cccc230b01 0x3e434c484189ca) (w 0x22261b986dc90df 0x264634986b101a9 0x10a42d2861d0b31 0x7ec16045998b4e))) (q (q (w 0x22324e9c3ad12c2 0x5743fb8599036a 0x1f7446e880f10aa 0x218c5f78881182e) (w 0x4dc075883682bb 0x142410c80c503aa 0x6b40cd807d11de 0x16642b58483111a)) (q (w 0x21542c988790bea 0x2094187820d0fee 0x108c2d2886302ba 0x82c2d385a30852) (w 0x203c16e8535012e 0x220460b87dd11ba 0x824605415d97de 0x15a42b58ae5040e)))) (q (q (q (w 0x243442a859310f2 0x305c3ee815d17a2 0x169c04b8bef1102 0x25e2d284290b46) (w 0x57602f80f30255 0xeb20cdc52512f9 0x1a820dac3b102aa 0x130c302420781f2)) (q (w 0xb762298b3c8417 0x19da211c5250f65 0x4c2214c3a30d06 0x16bc32544838746) (w 0x1ff40cd88288987 0x1bbc1c14599903a 0xd9434681ce8b47 0x169e1cb87488b4b))) (q (q (w 0x1fea3a4c57b05cd 0x188444247b3919e 0x1bb23eec2f70c4a 0xb1a376c359044e) (w 0x130a3fbc343036e 0xc0449744c38696 0x135e18284d6901f 0x20961b2868d07a1)) (q (w 0x2156182839105e9 0xbd2431c1f30b0d 0x21e6303862915da 0xbd41c3838d0469) (w 0xacc4074881812e 0x16842cf8604901f 0xc2c0cf88248b3f 0x6bc1a182c6904b))))) (q (q (q (q (w 0x2376318841a911b 0x226e15481af1135 0x226a486c2a50799 0xc74336489b8366) (w 0x156c483492f8c66 0x188442a497d8b9e 0x27fe182813a90ab 0x15ba4fec33f13f9)) (q (w 0x1a2c40e4a2f8cb2 0xe4454d4aed8d12 0x2f241614b4b8c42 0x6bc1a782c6976f) (w 0x2ce07b80b29793 0xb8c0ed86670f59 0x156c583466785ca 0xe4433a47ad8c3a))) (q (q (w 0x1a243f74b078c42 0x2fd6307856897df 0x2ffe30e85dd0f61 0x73253dc0f714f5) (w 0x76c1fc4c0b8b86 0x56c0ab83ae83b7 0xe2e04b838a82b7 0xe2211ac0970469)) (q (w 0x25c3ca4389812e 0x260604b89808f2b 0x17124b1c09712c5 0x25c4c645c5812e) (w 0x279e04b89e6931b 0x1a6a462c0971189 0x25c48d469b812e 0xe8604b83a09237)))) (q (q (q (w 0x25ba4fdc09713f5 0x25c51a496f812e 0x28e604b8a38946b 0x293a4aac09712a9) (w 0x25c4fb4a4f812e 0x6604b801893ef 0xa6248bc097122d 0x25c00e4299812e)) (q (w 0x7e04b801e803b 0x2bea519c0971465 0x25c5924afb812e 0x291e04b8a46964b) (w 0x179a591c0971645 0x25c59a45e7812e 0x2d9604b8b64966b 0x2dea177c09705dd))) (q (q (w 0x25c5c14b7b812e 0x289e04b8a269707 0x2332195c0970655 0x25c3b948cd812e) (w 0x22ce04b88b28ee7 0x260a5d8c0971761 0x25c2214983812e 0x25e04b89668887)) (q (w 0x1f943fd85a70fe5 0x3c05786bc8b4f 0x259e08087268d7b 0x305e0c881990ef5) (w 0xbc260ec0190ee9 0xddc3704c238232 0xd5e34e8356984b 0x1cf2288c9430a21)))))))))) (q (q (w 0x2aca61ac019003e 0x2f7c3a74ab38ba6 0x7c00e873e9873 0xa843484c3d8032) (w 0x2e2e0e28b8a8d23 0x3072624c1990f35 0x15aa60ec01f003a 0x313e0e08c4d8b72)) (q (w 0x2632628c07703ed 0x25a2f6c1c50bda 0x1c6a629c1090746 0xf3a62ac019003e) (w 0xd944764c57919a 0xf2c1c388cc98b3 0x23345354c5b87a2 0x29ae62d835f1472))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,4685909894469454929945),(6,1153051260939149481),(7,548888),(8,1108007568822427798),(9,19949194611137382822494212),(12,119860593524869),(14,119860593524871),(15,119860593524883),(16,80273342496796),(23,62871669684270893737582734),(24,218259904036963),(29,887310291930628229),(37,224307217989731),(55,83572547723273),(60,74357424408490929508958342),(64,140754468610253),(65,1071983720276738231),(75,77076031591943567811354774),(76,122060220588185),(77,9445602264933595422873),(79,9445746397715199697049),(85,7674606730970861240456),(89,26297162090371741957390355),(91,1153051260871901359),(93,1031423831812808851),(95,292764215905853465),(96,1108003719927685270),(107,8523224517304988532871),(108,1153061707843240112),(125,213861857525859),(147,17613609726801645310645872814238875652),(152,140204712976574),(161,571992890495352854),(166,119859586490514),(173,418870503634346005),(174,391835709247488007),(175,292768064666312729),(176,14698111124),(178,8523224525001905701000),(185,609133602755031908403482116238),(205,140204712927415),(210,140202833838287),(211,1040432681274720431),(212,5839020087),(213,118210789040263),(218,292768063861006357),(221,10773348923201055662084),(231,633901773084911518939671339176),(236,15089828501747556081668),(237,807160482324201356930176049158),(240,10847144907794660253702),(259,123615875086332472095555588),(261,441403896880578610),(262,1008912431551160473),(270,15053034108739421585474),(274,17181941979),(275,1806001728584532012),(277,8412562077158187901096),(278,9445804942310728138925),(280,1643872141999194156),(281,68726724976693),(282,12483674284),(286,436884902144081949),(294,9445800424966601416864),(310,1153045214430617760),(314,571992890495377430),(325,7674633757517434462344),(332,106115355779217),(366,572025878461669447),(375,1148524020201070752),(376,855785096552431766),(380,9076653869361651949718),(395,9408969986663807099028),(400,562985691710201881),(405,9445881522748464226476),(407,14094540948),(408,1108009767241474203),(416,68725651234845),(427,262462633392378466706752110620),(429,17114521753),(450,14757962747159199006766),(452,12953575596),(453,140200686117036),(464,140200551833772),(467,12130544221903226470881691335905116169),(475,7084373967159050666048),(480,53332421533776),(481,4685864843627626668057),(489,846777347407683732),(490,120960708944025),(494,108311694327940),(495,109411205955716),(496,116008275722372),(497,124804368744580),(498,117661570228375),(501,125358017388676),(503,572004986935435337),(508,12027736546106405347334),(513,117661570228358),(514,126457663250566),(521,138003609215111),(522,4612100383681993433110),(524,4685909891720273322016),(525,15053020595190753755202),(527,112709740839044),(529,1148541614802862225),(530,113809252466820),(532,1148548761964495031),(533,120406322233476),(534,1801492083522560018),(535,106115154387079),(536,53332622811168),(539,563017029805252677),(543,1108007568822427783),(544,1153060606586691772),(545,9408979023550479843517),(546,108313439215748),(547,9076626847212990808211),(558,562985691106394148),(562,1139536614907412668),(577,140204712976567),(578,100617462030469),(581,1751949738842415122),(602,1040453574142902404),(605,270245118056046617),(609,563017030409134125),(610,292766964148019217),(615,1153051261006373040),(616,140204712960220),(618,125908175495301),(619,9408708772936409096342),(648,17614218290707897049534109230584750124),(649,1071983720276615343),(674,4612122903329531928601),(676,1013430876397756576),(677,563003286043729945),(684,8117432152838212714560),(686,15436906723),(689,1135030266031128724),(702,139103322128580),(706,130857387475110),(708,15302303891),(716,9334917261701163778102),(719,7181320242),(721,14462814842529937571886),(722,626466576952146184164456439976),(723,76472749255711231345950772),(724,2251609936497372893390938420232236),(728,1639370194458083372),(729,292768064196575261),(738,9445868003702573760684),(740,572024229798355023),(741,1648378493358686254),(742,140204713017569),(752,1144045712428351662),(753,8523224525002509721750),(755,9408979023550479843512),(758,633894518238582132217281323168),(780,127008694263955),(794,9335178524913699397813),(800,9076816018191502762162),(801,1144052860663316666),(819,8275537585286510760625446454632470),(827,1153061708313116862),(828,1148524020133961878),(840,1153027619761234080),(841,1751936540138848260),(842,391843405828792327),(843,1769950938648330244),(844,1787965337157812228),(845,1153027619761332384),(846,1751958533056086060),(847,1823994134176776196),(848,1842008532686258180),(849,7748447747163028619411),(850,178283314408939000453610389508),(852,3350793),(853,1148555359436914878),(854,1153060608197230779),(855,571992890830938160),(857,3252501),(858,98410317651988),(859,3318037),(860,15436906537),(861,3186967),(862,1992356458997481521156),(863,3252503),(864,9408852908469007302810),(865,3219739),(867,3318049),(869,3219749),(870,3252517),(872,3350821),(874,3252519),(876,1769972931565568044),(877,262472305979671133941301526556),(878,1783483730447679532),(879,76771438557433324471173196),(880,1819512527466643500),(881,1842030525603495980),(885,572010485164728352),(886,307041168638452088749129302044),(889,9408947493957323702462),(890,3350847),(891,454893802491289620),(893,3252551),(894,3318087),(895,252563344724350999821138575364),(896,12876304794493026664514),(897,14942340130748496445506),(898,14610298737421724516418),(899,1787978535861379090),(900,69826371084375),(901,9334921796642577686697),(902,262470492148165809933201719312),(903,3318097),(904,14942159953224739758086),(905,67074706038837),(906,3318109),(907,2028404386586195586886435954900998),(908,2515281262251981717995589676318748),(909,756685010740740136),(911,47832447107091),(912,1026900988382969956),(913,80273342496840),(914,864771401797632064),(915,1134987379439861884),(922,1143994578694602878),(925,963850593599782998),(926,819735405523927094),(927,1035908187637710950),(928,684627416702812184),(929,1008886589873487968),(932,4095641094161963606038),(937,1031424932129874068),(938,657604719426961424),(942,77379665039929774036516880),(944,262474118076930293647676858374),(948,77380587539282837779161236),(953,981897982156251301),(954,810728206269186100),(961,105007723020320),(964,114905475432480),(970,8523251547150365327510),(977,14905541226988472623148),(980,1153060607928934576),(981,1884328),(982,140203236565158),(983,454892702778163205),(984,9408979023553500029150),(985,55617340021349719261298740),(986,1153060606787821713),(987,47833453633555),(988,1153061709319749815),(989,7748474781954932375699),(990,139103322169492),(991,33539064520742),(992,572017629976780822),(993,391843405828882440),(994,1026940575633997924),(999,8449491560009442959410),(1006,55617340012335922936791142),(1012,138542827675701),(1019,454899300049461268),(1023,91813382119446),(1024,15301410857),(1031,9408663735840623763606),(1035,1867817),(1042,9335065917328211706009),(1046,2150098844208105591415719610859524),(1048,2150098844208105591415721020260358),(1050,1153060607593193645),(1051,423386197419933718),(1052,887309742174822532),(1054,1040455772025577638),(1056,563003284902903825),(1057,8449455565305607004329),(1058,1040455772025577641),(1060,633901773121805018082743582889),(1066,9408708772937214402710),(1073,9076838540037124972679),(1079,119989097627488584571437060),(1084,75866884406893704238850142),(1088,74356059178275094828253334),(1092,119687567144360528807575596),(1094,292763115857453076),(1096,463922444504809545),(1097,463924093772251215),(1098,69827377741886),(1099,69825297276990),(1100,1148536116574019782),(1101,172881056005563541084963187352185109266436),(1102,130857387319462),(1103,1153061708313116883),(1104,76170776109299692654108820),(1105,1013432525396541492),(1106,51682885394454),(1107,34088551882774),(1108,1153061709319864540),(1109,1153061706366836926),(1110,8191295734861366821014),(1111,572025878461554743),(1112,119859049816219),(1113,77078319199902630703136940),(1114,833265441161150488),(1115,869295893421146248),(1116,1148557007965921468),(1117,120960373399705),(1118,423386199231766547),(1119,274854729019115366590001463342),(1120,140204712886460),(1121,1148557007965921461),(1122,1153061707843354796),(1123,9408974522701712081044),(1124,1031430430090764457),(1125,5192928284126266615204974404575380),(1126,106115355779241),(1127,1148519072331612310),(1128,139103590695108),(1129,833201119059836952),(1130,58035228545044531001163830),(1131,1108009217821393049),(1132,572017632124526614),(1133,1153061709319864508),(1134,123315119627687931564097602),(1135,572024229194113079),(1136,1040432680737775752),(1137,1148557008301686972),(1138,125359358795872),(1139,84122639171612),(1140,1112492474403037332),(1141,8523251547150365376678),(1142,9445602263833614033056),(1143,30240126828564),(1144,96113661366432238636785710),(1145,84122639335476),(1146,1153060608197492924),(1147,1153060608666992819),(1148,1143998427991883828),(1149,262470492037476332793191841836),(1150,1148557009240989885),(1151,103366442524819),(1152,109413554888838),(1153,1153061708178522287),(1154,9076626847213796114495),(1155,1148548762367180998),(1156,9445881489759491457177),(1157,270246217769000985),(1158,9445602264933595349137),(1159,139649252048997),(1160,572008835561603134),(1161,7010591510957722353799),(1162,1153052361860325581),(1163,9445872497403912134830),(1164,833250047327371304),(1165,105015844151461),(1166,7010591510958125162646),(1167,8449437547608159715461),(1168,6641553030194527731764),(1169,7895931627206777421888),(1170,8301904129062719258757),(1171,123709488152726),(1172,69825498669118),(1173,9224412492627606724791),(1174,9445872500154973159629),(1175,69825297096763),(1176,140203236311206),(1177,1153052360450777257),(1178,77380661164109754487087264),(1179,1153060606787821737),(1180,2576128491667288936085707345477676),(1181,7932928714643804045462),(1182,9371635123209427206198),(1183,869295894495019144),(1184,563017030140600349),(1185,2576128490155799620174094440783916),(1186,135254830145686),(1187,69827377725500),(1188,571992890495352870),(1189,45633759518740),(1190,8707894651362471149736),(1191,21103746043025664075431042373938323519),(1192,9445881522749001547998),(1193,9445872513899875238061),(1194,139100905971886),(1195,32989040255012),(1196,71335072983966311997833381),(1197,572010484829143110),(1198,571992890495336480),(1199,1139536614974398628),(1200,34088551882790),(1201,9076626847213997441172),(1202,8707894651363075195048),(1203,9297848146914723266684),(1204,571992890495377446),(1205,1040457421293019305),(1206,9445602264932790042685),(1207,1153027620096901265),(1208,140753461969069),(1209,140204578291884),(1210,103912238432348),(1211,9076816018191838306482),(1212,314473646127153998484904353836),(1213,83015275585556),(1214,140203236565190),(1215,846777897297813668),(1216,571996610207115187458072174742),(1217,1040433780048076967),(1218,131404458352762),(1219,130300517498972),(1220,981897982155882520),(1221,9224480046622017282195),(1222,106115557138606),(1223,828761849185280148),(1224,19948309149407446254534660),(1225,1139536614974136484),(1226,105559626096665),(1227,69825297104947),(1228,609126650398519927660924878935),(1229,1148553160883396798),(1230,7121298999747529801873),(1231,9445881522749001547966),(1232,328780366661976069),(1233,30240126844950),(1234,14093623317),(1235,391851654179504150),(1236,125909249327237),(1237,47833453846550),(1238,238708374114467845),(1239,1108003719927218271),(1240,68725651243059),(1241,563000534983155732),(1242,9076653869361651695667),(1243,125908846542981),(1244,120960373522453),(1245,9371909852130196578344),(1246,1126035161940942995),(1247,1148553160883421371),(1248,8523260544995784310824),(1249,7674606730971398152334),(1250,864759852227338293),(1251,67626274054214),(1252,76169411045734638519992468),(1253,8264789916147530276873),(1254,14430011540),(1255,562985690770677785),(1256,140753461944496),(1257,19647332235249081842548777),(1258,7674638264415596716168),(1259,9076811512392852299974),(1260,118210789040275),(1261,135254360244374),(1262,79167588868105),(1263,124809335308436),(1264,99516138307731),(1265,9445602264933327036576),(1266,828761849185206425),(1267,1153027620096901280),(1268,1153045214564835488),(1269,1153045214095081632),(1270,1153045214095073440),(1271,9076870067985174544455),(1272,563009333559263261),(1273,1112490273768939653),(1274,8449437547607555735699),(1275,9408668240540568223894),(1276,8781505959783715618961),(1277,9445602263833815474336),(1278,68723436593188),(1279,7121267459154894831764),(1280,1153060608667295932),(1281,9408708773487305965734),(1282,846777897163235461),(1283,1108012517094375535),(1284,15435628585),(1285,1884201),(1286,8301904129062719373460),(1287,1153060609606852796),(1288,1108012517093875847),(1289,846777897163423897),(1290,609136323133382032338839715974),(1291,1022420481855627428),(1292,1022418282630906004),(1293,118210654806169),(1294,77379960255393895804166304),(1295,423386197889835033),(1296,138553901154377),(1297,8523224525002509566087),(1298,9445602261634590810272),(1299,9445872513898734149806),(1300,9076626847213997645974),(1301,1153052360450637933),(1302,8523251547150365401238),(1303,76473007717346079250292900),(1304,828762947891437631),(1305,1148553160883183793),(1306,9445746381770670342316),(1307,139103322128532),(1308,139101174472878),(1309,138551150149807),(1310,9445881518900173586611),(1311,1108016365720871110),(1312,869295895434543254),(1313,69827377872958),(1314,1135007166018068534),(1315,1148553159809441964),(1316,138543297470525),(1317,756688860038086696),(1318,77380587570812985120686244),(1319,9445881518899099713708),(1320,1153061708178972848),(1321,119989355976491107170304004),(1322,828761849185247365),(1323,17047519358),(1324,15302311990),(1325,98964435640381),(1326,1153045214564942031),(1327,77078245480481981489201327),(1328,67103426629303556386209934),(1329,15302295604),(1330,16913301628),(1331,391851654649405465),(1332,1148544913941913769),(1333,77380587377133459648880800),(1334,131400163344446),(1335,846777897163571333),(1336,9445881522749001416894),(1337,14647012062339038109700),(1338,7121289990348714803263),(1339,144131132672245765),(1340,572025878662783005),(1341,47832917008403),(1342,34088551653395),(1343,118210453495989),(1344,572010485097168925),(1345,6789217068525815013509),(1346,140753326710833),(1347,106115690905654),(1348,139103322169540),(1349,1153060607593251003),(1350,563000534513369133),(1351,120960373399685),(1352,125359358738505),(1353,981897982156210240),(1354,69822679752751),(1355,247725470047715335),(1356,1144034165945630846),(1357,9408979023552426025150),(1358,16912310332),(1359,38085074315869460290191404),(1360,14765670421),(1361,8389484636),(1362,391858251249369095),(1363,68725651243067),(1364,69827176046639),(1365,69825296998447),(1366,9408979019154983493822),(1367,12027736547755672788998),(1368,4685909891719199383574),(1369,8523220017554390302865),(1370,1148557009711120606),(1371,15302656096),(1372,14899929271),(1373,21103644601263457654040081686669410348),(1374,1148539963723669685),(1375,30239858483222),(1376,1008890439305035872),(1377,68725651284027),(1378,980480551227314684194674253890),(1379,1139516820879220900),(1380,77380661164111953577566384),(1381,1157525168114368566),(1382,168797668150216573936684183442075429158916),(1383,6789194545579406057607),(1384,14905446628855839596585),(1385,144296838723706290810476723457673614475268),(1386,8523702366),(1387,69825297104955),(1388,69825297129531),(1389,141304223744064),(1390,141295700901952),(1391,1153061707843354814),(1392,572024229395554336),(1393,572025876515348512),(1394,108312969494662),(1395,17614177713508382658974751463701684228),(1396,9445881489759491399833),(1397,2029367050631890780169),(1398,141304223498304),(1399,9076766462650871070886),(1400,1783486482179801134),(1401,9445795929612170174575),(1402,572024229395554366),(1403,69826370846779),(1404,74356059178275094828277929),(1405,9445872513896452366510),(1406,945837295407251588),(1407,269902968788186869195566759980),(1408,1837529677708247086),(1409,9076766473646994022553),(1410,3006791),(1411,9445881521098123124919),(1412,17614238560735380151456110419145769004),(1413,571992890025566240),(1414,1108012517094252719),(1415,981902380337037398),(1416,125358687567913),(1417,252559716987521837668862312452),(1418,16846127300),(1419,1153027620231151761),(1420,125358419640452),(1421,126459139506230),(1422,262463237744553761983627837444),(1423,1867804),(1424,172881887401904745725890694958196736540676),(1425,1026940575633998021),(1426,1026940575902449812),(1427,77380661402830224773333190),(1428,122408425186410819356295234),(1429,119688342092277903713206338),(1430,130618134431408136),(1431,121502545199136),(1432,77078245480477032680317118),(1433,563003286043754525),(1434,12953534641),(1435,1130504673687797908),(1436,99515802632220),(1437,1182071540700742911102716243291304700766699552),(1438,69827377872990),(1439,140754603188429),(1440,1153061709118619823),(1441,6493974569610130817159),(1442,8154348193072454975652),(1443,1867944),(1444,15302393920),(1445,1148557008100139191),(1446,130307430326404),(1447,896260311211343880),(1448,827420),(1449,792726454291169289),(1450,463906499438460975),(1451,74357719596911461265621142),(1452,126455112310824),(1453,1148547662855405744),(1454,1071983720276615337),(1455,8301827550826086908040),(1456,563017030878896181),(1457,131407076188294),(1458,8301980702354099962007),(1459,1747456585514975276),(1460,436900845800652817),(1461,436900845800595473),(1462,130855843766437),(1463,3468379737510098706453),(1464,1139548160517742812),(1465,184665178586120209),(1466,139103322013844),(1467,1153060609606852828),(1468,9371756706103030153236),(1469,140203236270257),(1470,139103724937380),(1471,1153047412648550576),(1472,125909249106053),(1473,1139516820946346144),(1474,1008926177124515936),(1475,262470492037476332790507159556),(1476,1108016365720846471),(1477,8449491592453157101716),(1478,125909249466541),(1479,129757876101284),(1480,129757876101316),(1481,824251100920053800),(1482,815243901531111464),(1483,563003286044024861),(1484,14765711556),(1485,572013781216305199),(1486,563003285842878496),(1487,563000535318634528),(1488,122060220588179),(1489,391858252256043033),(1490,123708817047700),(1491,828759099802173573),(1492,135254830145734),(1493,1139537714687156393),(1494,1153060608667254963),(1495,9224480049372071608498),(1496,8781690619463803961513),(1497,14765670533),(1498,436899746758762521),(1499,76473782525632611971645460),(1500,436878302859436054),(1501,436884899660742676),(1502,1040449725517054102),(1503,1108007568553951367),(1504,1153061707239112879),(1505,105565801316527),(1506,9445881514501254799550),(1507,138003474841748),(1508,238715522013962260),(1509,77379554359468630516039833),(1510,572025879535558743),(1511,846777347407683748),(1512,1040455773166313607),(1513,119687567288493311217205314),(1514,391847256133115929),(1515,8154032891064450818073),(1516,9076653869361651949734),(1517,117661570228361),(1518,130857387212871),(1519,9335065933273747423377),(1520,1153061709118496990),(1521,2150187984958800258232302042628102),(1522,69825498636355),(1523,9076838537839242788999),(1524,1153061707440578750),(1525,74356870835014338048475289),(1526,828750302635253896),(1527,1157564204535513140),(1528,463904850171043881),(1529,869295893421146260),(1530,138004548853956),(1531,9445881521099197178046),(1532,1153061708313141438),(1533,423386197419933721),(1534,140754602811582),(1535,9408979015306290380975),(1536,4685909891719534927897),(1537,69827377856604),(1538,3210048751038498021398),(1539,549493036447842323),(1540,423386199232012307),(1541,76473302878739515617616004),(1542,139103590695076),(1543,1153045214430625887),(1544,328780366661992465),(1545,4686035998007800373303),(1546,32989040254996),(1547,106113677393944),(1548,7121235938906178003079),(1549,139103322169477),(1550,981897982156111924),(1551,4685909891719199383577),(1552,100617461989529),(1553,855785096552431751),(1554,122105418783589787358388268),(1555,572008833883758630),(1556,9076622340864583655447),(1557,436884902143983641),(1558,10884056418588134064165),(1559,1319612968828518444),(1560,1112492474403037348),(1561,1652879341253935148),(1562,8043708269823003770934),(1563,126457663250599),(1564,626465670147101002701392494608),(1565,69827377856572),(1566,1035947774888738918),(1567,572024229395619902),(1568,90713736257556),(1569,1026941675414061188),(1570,572010485164728400),(1571,454896551270432809),(1572,106113677393948),(1573,2150098843603716468584700197396484),(1574,125909249400996),(1575,125909249401001),(1576,69519950026403262925840521),(1577,9408668240540165546137),(1578,8043708269822064246824),(1579,77378373754334915199312032),(1580,9445872482560035332256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728273,get4 s2728273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255462dc3a51781 0x317e1d2823498bb 0x41c0498a6102e1 0xae40b183328127) (w 0x193a04bc097046a 0x17fc1604163868e 0x1c5c11c83ac94c3 0xd0c3704c618582)) (q (w 0xd343c54c63866e 0x319e530864c98cb 0x176c51384fb1311 0x18743d88a710bba) (w 0x1d1a3d8c67f0c6e 0xfcc2574c698306 0x67424080aa98d7 0x18741d28a5e8157))) (q (q (w 0x31ae07c8c6a94bf 0x2302636c34311f5 0x4b2460c67d18ba 0x4344894c5d80ba) (w 0xa3414b82349227 0x31c636481ba98df 0x8d25e7c1c5179d 0x25a639c39f0732)) (q (w 0xe441e48289052a 0x14ac2998a92812f 0x7c00e802098eb 0x1a0c5f04c778032) (w 0x14ac2998b8498f3 0x31f60db82c098f7 0xaec2f14c7f8686 0x173c14b85f29903)))) (q (q (q (w 0x315600e8c549907 0x8d261ac01d1869 0xacc2f14387870e 0x178c30b8844990b) (w 0x322613181e0990f 0x23aa645c71f14f6 0x185c1794c8d83d6 0x32460cc8806991f)) (q (w 0x308a62cc68d18b1 0x6645354c9383d2 0x260c2c14c958d1a 0xf4414a8388992f) (w 0xe341c34c998136 0x44c08c8742870f 0x326e2f28584871b 0x154a64ec2430581))) (q (q (w 0xeb264fc68908ea 0x16d45fa4ca19552 0x74c1094bf596ee 0x2cd41e64ca3974e) (w 0x4240c9813a994b 0xd5e1228356994f 0x32a61598af91319 0x264a655cbdb0431)) (q (w 0x174c2c14cad8382 0x32c607a8128995f 0x17da659c523193d 0x19641468cb58bb2) (w 0x1a245bb465992aa 0x285c4c98234996f 0x86c13489551086 0x40439e4843842e))))) (q (q (q (q (w 0x32e603b87349327 0xf42421c1c51085 0x32ee0cc8a35049e 0x19aa65ec01503a5) (w 0x1dc1f14cbf84ca 0x2ec4218c0d00f6 0x13ec60e4843838a 0x31bc65544fb89e6)) (q (w 0x321c15c889d08c2 0x3282643c1eb0bc6 0x1840954ca186f6 0x259e08389669957) (w 0x264a660c5c70b09 0x40439a4993820e 0x98c54f4cc3820e 0x2f54662c2e5153f))) (q (q (w 0x8c611885b0998f 0xbea664c46117b5 0x11ec2ab439f873e 0x40c08687229997) (w 0x2a7e1a88a9e999b 0x2e1e1fb83f5170d 0x6ea660c3ed1981 0x100c2c54c2f985e)) (q (w 0x30961b98c24999f 0x18742ee83a5133d 0xd7c1c48c56933f 0x315e0c88c9906ce) (w 0x326665b860f1819 0x3032144c289122d 0x314c46781c10c2e 0x32bc11a48cf8212)))) (q (q (q (w 0x31cc17d86170572 0x11ec3b94c538c4a 0x21245fa863908ea 0xb1a424ccb71932) (w 0x9043764cd1804e 0x29ac31b80968ddb 0x41c39240978606 0x14cc61a4cd38202)) (q (w 0x13cc5134cd58a56 0x18dc53887b117fe 0x30b661681e08f63 0x245a44dc1b11135) (w 0x118c5384cd784d6 0x2dca66cc6370ce6 0x2f244184b73830a 0x33762de838a99b7))) (q (q (w 0xe22128c251014d 0x337e32e83c90b7a 0x302e2b48c0b0ad9 0x173c0988cdd0be5) (w 0x16544344cdd96f6 0x233410c4ce18faa 0x3396487887c99c7 0x160a556c5dd1559)) (q (w 0x2cd448145dd8bba 0x16d4507835f1472 0x1df2481c6370d72 0x16543e34ce78b2a) (w 0x2162675c7f119d3 0x240c3ec4ced99ba 0x30642014903910a 0x2ec42da84570efa)))))) (q (q (q (q (q (w 0x28e42e985f90be6 0xd7c1b389830542 0x5ac28c88b09833 0xe2c5564cef82e2) (w 0x3252556ca3906ce 0x1c2c1c34c958606 0x32961c48ca48e17 0x7c00c801d0e45)) (q (w 0xa2614483cc99e3 0xf22648c0f51921 0x78c6514cf38606 0x96c66d4ca38606) (w 0x33d63568b3499b7 0x17cc31c85d11525 0x93c1238441141e 0x156c2b5894d0ad2))) (q (q (w 0x164440f88210b6a 0x320a220c1f90b2a 0x260c2ee4c838b7a 0x17ea2eec61d046a) (w 0x165c40c4cf78b76 0x173c2e88a9899f3 0x33f62de823499f7 0x183c31d8b0d0cc6)) (q (w 0x9242f94cff8cbe 0x18945ab4d018b7a 0x340e13485f296af 0x16ec54c4d05995e) (w 0x9ce1398d029a0f 0x1e6a681c379075d 0x91c2b54d0982f2 0x7546604d0b929a)))) (q (q (q (w 0x317e1ce8c5e9a1b 0x183c31d8b0d0469 0x344663987949a1f 0x2532689c109027d) (w 0xb0268ac65b0c1e 0x226c16048f191e2 0x346602f812c9a2f 0x23ea68dc52b1879)) (q (w 0xc941b54d1d8556 0xe7e0f7839e9a3f 0xe7a690c1af0581 0x9e4667439f8c4a) (w 0x1112048c0950122 0xc1c4894037806e 0x111617f8c8484f3 0x1ea2489c1091325))) (q (q (w 0x65c21147a98d12 0x2ae03e80aa8847 0x1bfa4c9c6251619 0xac405946ff87ae) (w 0x2c361848ca88167 0x315a49ac6851269 0xc0c5354c57861e 0x210e186884294d7)) (q (w 0x2f8a642c68519b9 0x6c0494be387ae 0x2e1e1eb8b868127 0x21e2048c2710121) (w 0xc242f642718c26 0x21e61878ae88bdb 0x25a574c0091915 0xc1c46740978d02))))) (q (q (q (q (w 0x1ec630e87b0919f 0x2ca4bccad512f1 0xc0c49a40b38912 0x24e2138092926b) (w 0x289a3d8c67f0f61 0x1f0a538ca7117fe 0x14ac4c44bff80e2 0xe7457d4c8b8a66)) (q (w 0x333e22b85809953 0x197c331863b19f9 0x34962ec85f89a47 0x4ba693c1c51819) (w 0x34ae0c18d2980da 0xbea5f8c37117e1 0xf92696c6070c26 0x2d744b58c8708c2))) (q (q (w 0x2c1658285ca87cb 0x4c25aec5251181 0x19f431b899f1952 0x34be0bc8128933f) (w 0x2e0a698c1b10589 0x61c3b34d33860a 0x2d643eb4d358302 0x339c3b546b98d72)) (q (w 0x1f842c888848faf 0x309c686866e96b3 0x1542613c50912b6 0x309a673c4f30a32) (w 0x181c6574d3786f2 0x182430b82f49a73 0x156c4ac8b8e9a77 0x4c464183a092b3)))) (q (q (q (w 0x8b42ee4c838cfa 0x241c2958d3d98de 0x4c42e78be1073a 0x136a69fc6370cfa) (w 0x16344424d418296 0x23944354d4390fa 0xbec1b8866e91cb 0x161c2c286170b8e)) (q (w 0x256c25683ed01d6 0x321a6a2c5090c4a 0x8145284d47860e 0x16d45c7867d0f5a) (w 0x352618383e4840b 0x1cd22bac5750955 0x16343ce4d4b8232 0x255454582349a9b))) (q (q (w 0x164c2c688509a9f 0x213c2c788749aa3 0x2f6c5d84d539aa2 0x238611785d311c2) (w 0x1bfa6aac60f0cbd 0xae42ee4d578a1e 0x7ac1d088eb0c2e 0x87c19b87169ab3)) (q (w 0x19a4570894e843f 0x2b844bc494f912e 0x357607781289ab7 0x20b26afc0f30251) (w 0x35863fb82c70372 0x1c0c55784c10955 0x3cc2564aaf8dfa 0x35963d183ae9ac7))))))) (q (q (q (q (q (q (w 0x359e2da895908c9 0x35a627a84fd18a9 0x169e28085090b4d 0x35ae2808b4b1375) (w 0x14042848b4b0f0d 0x35be55688b89adb 0x245a6b8c5d30bf1 0x3442147c3cd051e)) (q (w 0x13d427e8cfb12e2 0x1374005854308ce 0xecc10082c69ae7 0x9c628482708403) (w 0xcd432f863710b2 0x1c40758d730402 0x165c3f5812f0252 0x8041a2878e9ae7))) (q (q (w 0x35ce6b987e3025e 0x14fc3f085010f71 0x254c4544d758016 0x95c32d48a98c6e) (w 0x1f8432dc2710cbe 0x34446ba84dd1152 0x35cc3e4812901d6 0x21624a9c3a90632)) (q (w 0x14fc28085091696 0x21625a5c4410b2e 0x28e26b9ca870262 0xa940ca828f13aa) (w 0x15042338757071e 0x4bc02d8d730a12 0x1374220859716e6 0x256a4eac9531696)))) (q (q (q (w 0x11a42048ae7090e 0x1f843e88b4b80d2 0x10c42a084dd1ade 0x1f2c6b5812f0a7e) (w 0x12944ea87cd0fb6 0x336c51c49d592a6 0x25bc6b5c3350f1e 0xc545b9815d0e9e)) (q (w 0x1ff43e487e3101a 0x254e4a989d5000e 0x2aca4eac1870881 0xa941e68a3903de) (w 0x5d44ea838f0e8e 0x5ec3c5817b030a 0x254e4a9817b0f1e 0x14041d185db0cf5))) (q (q (w 0x31dc005853f0f4e 0x5ba4eac6250f22 0x3ac28082f51162 0x7420b7c1290a7e) (w 0x96400c87731816 0x5cc04e80a1011e 0x14d40b78d3b0346 0x140409480eb0c4a)) (q (w 0x16cc3fd409d8a7e 0x2861b883a31052 0x2754050809d0f29 0x14fc27e84f50a12) (w 0x137432b86510ca6 0x27609480eb0632 0x30ac34f833715a1 0x1ecc4458847075e))))) (q (q (q (q (w 0xdc4309827111aa 0x1a7c6b240a18746 0x1fd43f387e50ff6 0xcd40b7c67d0586) (w 0xa9c30985bd0cc2 0x5ce11b862505ea 0x5bc56e85ff187d 0x16f43308335075e)) (q (w 0x8dc0b983710142 0x254c322809d1a22 0x3bc097806702ba 0x27618c812901d6) (w 0xebc16183711369 0x4a4075878b068a 0xc6404e87c70f96 0x10642a0409d8c4a))) (q (q (w 0x254c345809c8143 0x5be2cb8802813b 0x27604e81738f92 0x1bfa0d1c2a705f5) (w 0x1a2c4ca41d188a6 0x1f2a04ec09d12a6 0x6cc3be42598d16 0xcd412782c7171e)) (q (w 0x2aea2d9c5bd0cc2 0x24a4337827f089e 0x16cc3ca83710762 0x14fc2a0843109ba) (w 0x3c3c3850904e2 0x9c63b8888d0f02 0xe842808b2f1151 0x19f431b813117c2)))) (q (q (q (w 0x9c63b582710b67 0x9c4328c1810ecd 0x114c2d442718ee2 0x12c446c8487112e) (w 0x142456c8431095a 0x195c2d987868caf 0x3ac3288781001e 0x1dc418c888d04e2)) (q (w 0x1f5a138c76b0eda 0x7bc0d145b391ea 0xd9c51c82c3070e 0x16ca0d1c625066a) (w 0x35b429f84dd0d16 0x19463b682710346 0x1d1432bc38f1219 0x1dce0ba876702fe))) (q (q (w 0x13f44c447b38346 0x1a2c3d948b189ea 0x9c43b680eb0ca2 0x16a2328c09d0ede) (w 0x1e1c46c8897125e 0x150426e844b1ade 0x1e04007853f0862 0x23622d4c4ad090e)) (q (w 0x1dcc3408787140e 0xcd43be855b0b52 0xb1416181af0366 0x194425888a507da) (w 0x1dbc31282711ada 0x27604e876d0ed6 0x20743cd83450401 0x80c1d8427189f2)))))) (q (q (q (q (q (w 0x197c30982f506e2 0x110410083350c4a 0x4bc075831904e2 0x9c62de8a008407) (w 0x95c1d78bad1209 0x344427c8271066a 0x3ac10187cb0faa 0x21ca101c6250632)) (q (w 0xec2138c6890cfa 0x1a7c19b87a315a2 0x21b4419888d0402 0x19c138868915da) (w 0x80c09780f301de 0x3bc34487d481df 0x1faa077c09d0406 0x80e3e382018b2e))) (q (q (w 0x3be094817301de 0x1e9a138c59710b1 0x26022d4c79b0336 0x184430982f70b7a) (w 0x18945008d550cbe 0x1e4c416465189f2 0x19ac1d6859d04fe 0x17fc0d882f506e2)) (q (w 0xcd416182c7054e 0x5e42d4879b0ca2 0xc642208625111a 0x16a6344879a85eb) (w 0xbd4576865182f2 0x3ac077815d013a 0x1f940bc878c85eb 0x33f217ac0ef05ea)))) (q (q (q (w 0x197c309863b034e 0x12ba3b9c4f91402 0x180c15688a51aae 0x21643b983350586) (w 0x27442685730336 0x19c038815d0632 0x1bfa0cdc2f50256 0xab445284af08a2)) (q (w 0x194440c47738c06 0x1c4077809d0336 0x1c43f582f50256 0x1e2a0cdc2f50256) (w 0x3bc0cd87cb02f2 0x1a2c32b40ef82e6 0x4bc03581738eb6 0x1fbc07581a30faa))) (q (q (w 0x1fbc0d1817280d7 0x245c0f78d2c82e7 0x1e6a0cdc3cd0cbe 0x3ac035817302ee) (w 0x2132035c09d01de 0x4ba0b9c12b00e2 0x1ac0ba81951396 0x27407787d502e6)) (q (w 0x5ce0d1819a80d7 0x13e417ac0eb071e 0x13e414746518d1a 0x170c1c346578d1a) (w 0x28040378657109e 0xb1416181b3066a 0x4ac03880670ee6 0x57434685730ca2))))) (q (q (q (q (w 0x185c0488cee8ca3 0xe3c0cd8a39073e 0x13e431284a501d6 0x1c43f540918d1a) (w 0x24632880910256 0x13e432f86111765 0x102c37f419b8d1a 0x229425784510086)) (q (w 0xcd41618603055a 0x5cc5c980230336 0x1a3417a8573071e 0x1f1c17a812b09f2) (w 0x66434684f90122 0x35aa011c0ef00d6 0xf42035c80d000e 0x4a2048c3cb19ae))) (q (q (w 0x1ac04881751922 0x201c0ae84f90d1a 0x8c3e487e3062a 0x1df2011c09d01de) (w 0x1ae16381b31ace 0x1aa077c4f90b65 0x1db404e877b09f2 0x3ba035c0230ed6)) (q (w 0x1dec03583350d12 0xe12011c023013a 0x9ac11a406b844e 0x3be2e388d8813b) (w 0x28520b9ca270261 0x84a0cdc1eb0c4a 0xeec1c3865d04a6 0xc0c2f182f10c26)))) (q (q (q (w 0x28e217aca6b03d6 0xa841f283671946 0x13e4312830319fe 0xdec63643858d1a) (w 0x121c44b82c315c2 0x2b6421886030bfa 0x31da1ddc5091a8a 0x1e9a2d9c4f509fa)) (q (w 0x33fc26e879b0016 0x320c31283450ca3 0x1fec5eb8cfe8caf 0xeba32ec6250fde) (w 0x1dce0bc8d2f1852 0x195c16182a70ca2 0x320c0f586250cba 0x13744ca853e8ca3))) (q (q (w 0x20744148cff0a12 0x194664186250ca2 0xecc097827d16a5 0x195c0c3879a8caf) (w 0xb1c15381ad0ee6 0x19760f586250586 0x119c49b897b18a5 0x1fec0c385090a82)) (q (w 0x320c0f5865d0fde 0x20a44a58d448cbb 0xcd432e87e5103a 0x19460f58c830ca2) (w 0x2b546a283d90775 0xd143d343bb8a12 0x7ac0c383bb0cbb 0x195e62086568777)))))))) (q (q (q (q (q (q (q (w 0x1e6c0f581870776 0xd1435a87728777 0x1ad433e83ba8d6b 0x253a1ddc62503d6) (w 0x10c46a285fd090e 0x1fbc3fd81870a12 0x19f41dd87f50fce 0x26a21ddc1eb0ae6)) (q (w 0x19423b9c55b038e 0x26621ddc0230776 0xdc42e38585113a 0x35142fe88970cd2) (w 0x2b6c3d9c6250a12 0x19441dd881d03d6 0x13e467f43bb8046 0xcd434486518c4a))) (q (q (w 0x289a32bc1eb0cae 0x3324422488d8c1e 0x9f410a888d0b06 0xbec1cf8371075a) (w 0x16121cfc1eb0c4a 0xfb410a85530bd6 0x2294257805b0a02 0xe7a2f5c6030256)) (q (w 0xa9c0d685eb01d6 0x194419a82c3058e 0xe7e0f584f9094a 0x19461f183df1089) (w 0xba463981bf02c9 0x59608c81130ca2 0x195c0ba8689073d 0x34ac240874c837f)))) (q (q (q (w 0x7ac62987eb126e 0x34bc3c642e98d12 0x6fe0df82e901d6 0x314c17d89851a01) (w 0x5d42f542e98c4a 0x6b417480eb0252 0xb0c16382a70bfe 0x18943448cff066a)) (q (w 0x13e429a859903d6 0xeec01181bf0fca 0xce41a486e0837f 0x121c31884c8873f) (w 0xd3c37043bb8a1a 0x10ec1f5434f867a 0x3ac0d182f48993 0x1a2c53581750252))) (q (q (w 0x25e55680968347 0x68c3f787b30ff5 0x6fc04b8c9503d6 0x13f466a40978046) (w 0x18746b78a9b0347 0x29c20dfc813150e 0x18dc30e867f0a4a 0x2964344884885eb)) (q (w 0x2d2c401459989f2 0x1c28485410862 0x17ae0c3812f101a 0x2d045f081a31119) (w 0x187433e8d3f0262 0x201c2f588130c6e 0x8c04b87fd0b32 0x140407785f88347))))) (q (q (q (q (w 0x1d3c1508bdf0902 0x4ac0ba880300da 0x35bc409868d0252 0x5dc69440ef89f2) (w 0x30d428c8c390f1e 0x200c1508cb30f52 0x14d427c80ef1922 0x201c0bd878e81df)) (q (w 0x28e4545459981de 0x17e449b85d3046a 0x119c26e8acb0542 0x14242cc85410a7e) (w 0xea40778807037e 0x8c32280970346 0x131c3618146812f 0x2f7c0be874481df))) (q (q (w 0xb0c45285010ece 0x5d43448cff066a 0x51e27c876f0c4a 0x32641f98d610ef9) (w 0xdec30181ad095e 0x3c1d782c3058e 0xcd43bb84f90f02 0x1dbc312868919fe)) (q (w 0x25c3b6814709f2 0x68e6418786828f 0x1dc43b78023028e 0x17fc1744147812e) (w 0x33fc19a82c3054e 0x1dbc0f586250d12 0x25c27c876d0046 0xae417d41bf81d6)))) (q (q (q (w 0x238c454836b0742 0x3ac0df87870cfe 0x7ac31284f9028e 0x51e04b80230ede) (w 0xb0a0dfc1eb0f65 0x6fc0d142e98556 0x8c0a3877b0ede 0x185c4754147812e)) (q (w 0xfb42e383710b16 0x12b425888d9112e 0xf943be41a38c4a 0x1ddc25283030b26) (w 0x171c4f784aa898f 0x51a2ccc66f112e 0x8c04b876f098e 0x208c34a8c2c8047))) (q (q (w 0x1f0c60a837f06fa 0x23bc17182e504ea 0x299a04bc0f50552 0x3d43e085c717ba) (w 0xbd20a3c0f50ffe 0x3d45dd87ef09f2 0x51a17ac7e50ff6 0x17ae3f284c786f2)) (q (w 0x25e0fc8573012e 0x1f0c0ea805b042d 0xaa447781ad05ca 0xc4c04b82f501ea) (w 0x3ba04bc02305b6 0x2cc36984ad02a2 0xc7458981e10912 0x3054131806100d2)))))) (q (q (q (q (q (w 0x2f5417287c30252 0x3d416d80070552 0x5c00a81208167 0x11f4451808902e2) (w 0x28e4046828b0146 0x1a3414f828f06ce 0x122458940a389f2 0x169c41b84ad01df)) (q (w 0xdc41bf80a30fde 0x1b40ba874d028e 0x4a402d806100d2 0xb6c00384a50f86) (w 0x2cc04b83a901ea 0x28e2b9802303f2 0x1e3427c817b0fdd 0x28c3fd81291ade))) (q (q (w 0x8c07a85730166 0x1b6204bc09703f2 0x2c4c36984890b3e 0x1a54120831d03c2) (w 0x1f0c60a8263004e 0xaa44778bd505ca 0x28e07a82db000e 0x20dc059cd0d11b1)) (q (w 0x28c3f541219802 0x25c2b9802303f2 0x23bc57580a2812f 0x1faa0a8c0f50552) (w 0x1f0c0a887c717fe 0x25e0118573012e 0x20dc256837f01dd 0x3d416d8007143e)))) (q (q (q (w 0xb1c11c83b281df 0x3d409041518686 0xd7c59a41218a12 0xa3e1a2876682e3) (w 0xde428488971a6d 0x3054147877085eb 0x195e04b876d0046 0x9943be87af1625)) (q (w 0x29ec33585c3008a 0xdc41c4896105c6 0xc5431481f90512 0xcd4048865f0cc6) (w 0xb6c0038c15182e 0x35bc3c3876d0552 0x15cc29a868d09f2 0x1b0e32b80970046))) (q (q (w 0x2d342e38cad192d 0x18ec5d9849b0cd2 0x355430386110c52 0x24ca3ffc65f0cc6) (w 0x14f44c484670ba2 0x1ffc26e84f509fa 0x2423ffc77b0a12 0x150429e817509ba)) (q (w 0x25bc3a2877708e2 0xb6c28487ff062a 0x1dec60a83350cae 0x8c04b876d0d86) (w 0x35bc66c88b08047 0x1e1c30e86c3872e 0x8e04b86570046 0x25e2848897184d))))) (q (q (q (q (w 0xb943a2c0490961 0x1a2c011484581f2 0x2044c440238cae 0x305c673826d0aae) (w 0x161232bc4f90a6a 0x17bc2f2821517b6 0x100a2f2c553193e 0x326c64f85e5197a)) (q (w 0x33c5a845e58aa6 0x33c424879c911b 0x8c44684f90046 0x223601180cf0f36) (w 0x1e5a458c611146d 0x24163c588d58b2e 0xf72486c023019e 0xfa41f3801d003e))) (q (q (w 0x7c1f084a0922f 0x24de00e80191646 0x1e3a446c88d1219 0x8c067890d837e) (w 0x8c0678905111a 0x252e0898650911b 0xf5e1eb83d90955 0x2364529845315e1)) (q (w 0x184096494f8962 0x25ee2cb884c92a7 0x33c2d449818faa 0x2c822d4c88d0046) (w 0x121c384892906f6 0x1504218846915ce 0x2b543c889950f2e 0x344067850907ae)))) (q (q (q (w 0x16a601185a90192 0x22363c78c4914d5 0x1e6c27c8d67102d 0x33c2d4888d0f16) (w 0x2434482488d8046 0x1a2c01180cf111a 0xf410a45a98b52 0x66c3ba805b13be)) (q (w 0x3ac08c8113025a 0x95c1d98c5304fa 0x22c467f8b71066a 0x5e427c862503d6) (w 0x742446c7e50f1a 0x12c446c807100be 0x359c675405f825a 0x314252888d03a3))) (q (q (w 0x16a427c87e30046 0x137432d8d10911b 0x1f1c02f800b01d6 0x31c06681bf0632) (w 0x1f8c01185730f1a 0x22343f781870a12 0x346232dc5a90fca 0x3cc4a9488d81e6)) (q (w 0x1c4411b87a29163 0x3ac079815b1a22 0xc643e3805f0016 0x15cc06380cd037e) (w 0x1f8c3f387f50046 0x196c5f781870a12 0x16a43c685a90fca 0xe140df87ee82b7))))))) (q (q (q (q (q (q (w 0x99c44b4319894a 0xe164a788d9095a 0x74618c84f903a1 0x3cc56684690fd5) (w 0x10c42a08a8100be 0x31c066817b0a7e 0x1f1c3f387f50c8a 0x15cc1d485a70632)) (q (w 0x56c0e887ef0f1a 0x56e01185a90fc6 0x33c07a82750f21 0x7460ad80230bd6) (w 0x1e6c34684f90aa1 0x300425881750a02 0x2c4c0208049025a 0xb9416d800703f2))) (q (q (w 0x2f541bf82a901ea 0x6cc0d780048633 0xcd416087a10f16 0x16a615482db000e) (w 0x16a41e581211891 0x2f541b8837f06fa 0xb6c2b98319062a 0x32406880cf02b6)) (q (w 0x16a60e8868b0046 0x3d441b874501dd 0x2dc465b85e481df 0xd9c1af86391306) (w 0x6646598289183a 0x3bc0a3850106e2 0x1a2c0fc8573094a 0xa2615087a909f2)))) (q (q (q (w 0x1fbc14480cd0f19 0x5ec02f42898242 0x12b4244878d019a 0x17e1d480f50b4e) (w 0xd9c1af8b351469 0x1a3427c81990122 0xc543e3805f0fde 0xb6c0e885a90512)) (q (w 0x17e011857302b6 0x2b42048c1831821 0x56e1d983af06ea 0x33c02f84830f4d) (w 0x17c3d341838046 0x1e3a0e8c023019e 0x744098837117aa 0x60e0c18023019e))) (q (q (w 0x14cc0e8c4fd1839 0x2f845a08a270a56 0x187431b867d0262 0x17e0c1805f0ff6) (w 0xdaa0c1c4f503a1 0x121c25641d1864e 0x1b72241c50d0513 0x21243b545a798fa)) (q (w 0x13e42c985970efa 0x16a61d4868900be 0xb0454a81fb03c1 0x1b4c06a8345036a) (w 0x3c34986970d62 0x6d64b483790552 0x1dc20fdc5970ed5 0x1a2402f85a90cae))))) (q (q (q (q (w 0x16a602f877b0eee 0x30222f2c00f1321 0x2a0456245eb8912 0x1dda32bc4310a82) (w 0x6fc3b5865b8b2e 0xdf42d347a980be 0x25c19a8c1906fe 0x14d43c084a50ffe)) (q (w 0x1dc40fd868b0552 0x1d9c06981b50d32 0x21142f5800f0ae6 0x1dbc3bb82a90a12) (w 0x1e1c01185a90f52 0x12b2011c05f0eda 0x7ee2f286bd0912 0x19bc0ea8cc112b5))) (q (q (w 0xde42848949112e 0xdfc0eb89608b4f 0x145c2dd89888b53 0x17c2e687b10a42) (w 0x1a0436146bd8046 0x8f43b346c38c3a 0x1dc4098828f06e2 0x1db435e877b0d86)) (q (w 0x3202011c02300be 0x207a147c3070206 0x38c3a146bd8b2a 0x18a45db46c381ba) (w 0x1e6a3d4c66d132e 0x98c37147b1868a 0x1c7c53d85eb0cce 0x1bdc44d848901ee)))) (q (q (q (w 0x23bc60a82410552 0x1ffe07c8a968ccf 0x15f2333c2a90cce 0x6400f83e107ba) (w 0x9b4112847b003a 0x212634484f90aae 0x2a82482c0230326 0x6b433082c70c22)) (q (w 0x33842da8b8f12b2 0x333c2fa490d8f62 0x33842ad85b51a16 0x13d427e8b850ba2) (w 0x18942528d47121a 0x2c02486c0230212 0xe1c3ca494f8dc6 0x20740c88d3292a7))) (q (q (w 0x6d2486c023121a 0xaa460a82c10052 0x9d453d80f90f62 0x8c091857306f2) (w 0x32920dac90d100e 0x197c331863b0b7a 0x32c069869e930b 0xcf41a786671323)) (q (w 0xaa43ff886d0f36 0x2df443446678b52 0xb0462381ad1333 0x207462b87d50cce) (w 0x201c15481b515da 0x8c091800f121a 0x1fba0dac90510e6 0x15f20dac1b5120a)))))) (q (q (q (q (q (w 0x26441a743eb87d6 0xc141c885e68ccf 0x33c65845e78c42 0x16cc2ea85f2920b) (w 0x24366a684d10b6a 0x24324c8c0f51771 0x1e7c2c8878b0542 0x13d445c490d9322)) (q (w 0x175c2ea8a391312 0x262464586769313 0x243659f8397121a 0x84a4c4c5910f15) (w 0x23f433b49918542 0x35a447ec52b1172 0xe5c5fe8b3f18aa 0x283c27a87c4936b))) (q (q (w 0x272e59f86371172 0x164461e84f511f9 0x2ff459f8c57136a 0x305247ec90d072e) (w 0x52c1b5490d818a 0x13d426d88a90cbe 0x2ff433a8a930c16 0x52e31b8b3f18ea)) (q (w 0x16f42ea8d0111b5 0xe7427a82351526 0x31d462d814b144e 0x2cfc31b82bf11fa) (w 0x316c3108cd489b7 0x23f61cb8a390886 0x179c1f080e915f9 0x30d400e8019003e)))) (q (q (q (w 0x2cfc47e88b909ea 0x136c15f839717fa 0x1ff41d1814a8bcf 0x52e15f84db0bce) (w 0x31d226dc45f0805 0x18dc5f08cdd167e 0x16d44ac45e78296 0x27562e885f291fb)) (q (w 0x1cd24f7c58f10b1 0x78c48e8113174e 0x24144098303085e 0x28e43d3838902f6) (w 0x2a1c679442f86ce 0x1e9c0bd89051026 0x315c1508787085e 0x1d7c2388850885f))) (q (q (w 0x281e2c9881e920b 0x285615083090791 0x307411a852b18b5 0x2ff41b2836706be) (w 0x163461e4a71872e 0x29c445c89cb09ea 0xe5c59f8cdd17fa 0xc240de82d09173)) (q (w 0x15be5a2856e9397 0x337c1c486131395 0xd941508309142a 0x13d427e8cfa9397) (w 0x16d447a8cf50be6 0x27bc442890f10fa 0x22e43fd89cb06ca 0x29c61ce8bfc921f))))) (q (q (q (q (w 0x110a545cafb1526 0x17da221c3670716 0x2a5e22c85bd0492 0xe9631b83a5144d) (w 0x245a54dc17b1961 0x2ab65bb8bf50c72 0x2122559c01f01d1 0x645594ac5833e)) (q (w 0x9b4112847b126e 0x2b1427c83bf0aae 0x28e459a8cb4877f 0x2a5c4a8493786be) (w 0xcae2ea86210656 0x287a54bc51717c1 0x316a559c3710a02 0x28e46914acb8a66))) (q (q (w 0x13d427e8b8495a3 0x2dc11a4adb955a 0x183c31d8cad18de 0x2dc51c4aeb8b6a) (w 0x5dc60840b78542 0x8a41508ca295e3 0x238c6838a0095fb 0x18dc0b94b0189f2)) (q (w 0x2c045e18a571aa6 0x1dda0b9c4f9044a 0x2d72580c77d0b26 0x19da590ca5709f2) (w 0x175445485211a3e 0x22a652b84f911c6 0x11d46a7828d1a49 0x22a627c88a9106a)))) (q (q (q (w 0xfae27c8bb307d5 0x15f2575caeb1559 0x22ec0e8457d87c2 0x13e4471848f0d82) (w 0x9b60cf826c83a3 0x22ac44f88bb1a3d 0x1b06290854d08b6 0x177c0f883ff0b15)) (q (w 0x16ec30883ea87ff 0x13e41df8a010cbe 0xfae1818ac8877f 0x16ee23a85230aa9) (w 0x353a2efc19f1a65 0xdf43704ac9906a 0xea40a587d49647 0x14ac3e24b2f99ba))) (q (q (w 0x2d162998d1a9683 0x13d457d8a711879 0x1fcc5a288c118b6 0x2302538cb3f0c6e) (w 0x11a420d4b458a56 0x55c1dd853d08d6 0x1a8434c8657029e 0x6a460a82c10052)) (q (w 0x53e15488450bd6 0xeee1148293005d 0x2d463cf817b0efd 0x11ac273c4e70a85) (w 0x9fe13f83b096a7 0x121c318889112f1 0x1c3403186a09123 0x4bc6ae8d5f0836))))))))) (q (q (q (q (q (q (q (q (w 0x15042188a81019e 0x31d44604b5d8a12 0x2a2a461cb3f1186 0x230c27a8c7518b6) (w 0xafc45c8b3f0c6e 0x1e9c3dc878e9187 0x1ee62d987a70a66 0x18dc5fe8acb1951)) (q (w 0x31546b48b449517 0x1f843e38b3f1516 0x114c58283f89597 0xb844ad857b04ca) (w 0x3e444b866f132e 0x256e2848ab106f2 0x1c3447d83490989 0x2302582c4190693))) (q (q (w 0x1f12460ca8b1682 0x1f1646084f51516 0x15042188a811609 0x9fa460c50915b2) (w 0x2cbc45c427f86f6 0x3452545c7cb0fc2 0x16d447a836706ca 0xa9423c85fa960b)) (q (w 0x35a429f817f0e96 0x2a2c2848b0509ba 0x2d1c2da87cb0f16 0x230c48788289517) (w 0x33b44814b2f857e 0x2cbc22085910b2e 0x17ac1be8d168883 0x226a481c2a90ffe)))) (q (q (q (w 0x240c16087ff15ae 0x1ffe56a82a90bd6 0x7c182817b0e81 0x16cc61a801d0032) (w 0x13d451c8937143a 0xcd43ff817509fa 0x17da44dcbe50a12 0x18a433485c719ea)) (q (w 0x14242da889b141e 0x29c12a802e8bef 0x5ae193816a805f 0xbc14e836b1a3e) (w 0xcd43ff87fd0212 0x2bcc334489b857e 0x283c3568629046a 0x23c1dd889b1207))) (q (q (w 0x26540bf87710ea2 0x16d42fb87911526 0x13f427a8be50a12 0x14fc29e846702ea) (w 0x1fca2fbc4dd0a12 0x1d462da836512b2 0x33d43d589d519e1 0x13d427e85f70ea2)) (q (w 0x16442cb8cf9160a 0x2d1c2da8a8b0882 0xafc47e87aa8883 0xb3c25045f791ea) (w 0x34143d542cf949a 0x2b2416789170bb2 0x181c2da87c7059f 0x2ddc31c86110c1e))))) (q (q (q (q (w 0x1fca3a8c5f711ea 0x24de47e889b8b22 0xb3c3a885f711ea 0x181c30786110c72) (w 0xb3e2da8b7711ea 0x1e2c0c0878317f9 0x2ff22fbc7e11ad2 0x16cc3cf87b917e2)) (q (w 0x2a142a147518f4e 0x1d440c087838766 0x16d419a88fd0bee 0x17de16784dd057e) (w 0x1e9c0c083450f05 0x13742da85f711b6 0x4240b545f7859e 0xa743c7836b1a3e))) (q (q (w 0xafc19a802f0ffe 0x1d1c04783bb1206 0x6243c585b30ece 0x14fc23381750302) (w 0x14240058be50a7a 0x13741d485b50bee 0x15a20b5c2cf09fa 0x7400c801f07c6)) (q (w 0xdae2da829d922e 0x2d622ecc5d912a9 0x9a422b88ab0b0a 0x17cc2f8895504d6) (w 0x16d449b836b0bb2 0x5ac56584fd09ea 0x9c43f0436b859e 0x16d41b588db0bb3)))) (q (q (q (w 0x11e4149802e86d7 0x16cc3a38955012a 0x5d40c081890f1a 0xbe27e84dd0dd6) (w 0x23c0e483bb0469 0x16cc3a3856f08f2 0x5d40c081890f1a 0x1ab430786130dd6)) (q (w 0x5ac1b5802f141e 0x110416784dd09fa 0xbe4c08b470b6a 0x28ba04ac5eb0bc9) (w 0x6448b801f07c6 0x5ae27e84f5003a 0x2902149c5330b65 0x2c5432f42cf8212))) (q (q (w 0x1c0c448847286d7 0x10c43d184190e1e 0xa0414283af0a82 0x1282220c5090766) (w 0x4244b1447381ca 0xba250c0e50602 0x2b9a12cc53504b2 0x30aa2b7cb4b14ee)) (q (w 0x15bc460837b1556 0x2a0421885410832 0x129433e87e11376 0x10660c087db0f9a) (w 0x284a277c70109dd 0x17ac103456f8616 0x2294422420787ae 0x17ac1eb86a1040e)))))) (q (q (q (q (q (w 0x19e03389ac840f 0xeea2f8cad51115 0xd1422045f7811a 0xdec1a444418302) (w 0x1c3414283b106ea 0x61c2848a810a82 0xd2628480a0850b 0x1ab628481810861)) (q (w 0x1bae33482670b95 0x2f8a380c5fd112e 0x11e25584ad008e 0x9642cb868b1031) (w 0x1c0212cc535005e 0x14fa387c7030e6e 0x35023a8c50309c2 0x340c3e447b9891e))) (q (q (w 0xb2c1648955034e 0x16d45c7833512b2 0xeec5b68234834f 0x245c04784790ba2) (w 0x69c330863b0c72 0x15a41f38b8f031e 0x11c43a585b50ab6 0x1eac29f854109ba)) (q (w 0xbc33e87e1168e 0x9643c581810a6a 0xc044b141a78fa2 0x200c1f488390c4a) (w 0x256c2b488f30fd6 0x214c42c855b0882 0x165c091800f0f56 0xbc33e82590f2e)))) (q (q (q (w 0x165c5a385b50a6a 0x121c25541a7834e 0x15042188719080e 0x1e2a1ddc3490a7e) (w 0x69c12c876b0832 0xa1220cc535005e 0x214c42c86ad0692 0x165c41587770f2e)) (q (w 0x69c12c84191a6a 0x69e29a802f0cfa 0x142433e82711375 0x14d401784a5034e) (w 0x1a2c1d4814a805f 0x69e345890e8297 0x1e9c3cf83a50261 0xa162f3882884b3))) (q (q (w 0x13bc31888df0f21 0xe96091800f0c8a 0x3220cc4870e1d 0xdfc1a7400d8d16) (w 0x1f940a780d30f52 0x106c103800d0ab2 0x210c26885f10e06 0x48c00786450b6a)) (q (w 0x11a423384310abe 0x14fc27084dd0a82 0xa2c04785e0829f 0x17d40c7807d1386) (w 0x81e3458c56831f 0xa2e2da800d1031 0xa2c268895b10b1 0x83440f428b805e))))) (q (q (q (q (w 0x1fac1068818869f 0x23cc3a988028883 0x3dc43745598fd6 0x191456e828481ef) (w 0xdcc36c45e18a12 0x20840c0879e8c63 0x1ab631b867d17c2 0x179a2c5c60f0b15)) (q (w 0x179e332864515ba 0x1c3e06880c90d41 0x2f4c2a084090961 0x1384566440996a6) (w 0x14fc21884b10896 0x11bc27344e18a82 0x102403984e117a6 0x31c34c86970d4e))) (q (q (w 0x1a2c4e54409804a 0x20a456e842e88df 0x13860178645085f 0x15ec37f80d10145) (w 0x10ba273c04908a6 0x7e432284e711b2 0x3d425885eb005e 0xfe437e86d6885f)) (q (w 0x1024244801289cf 0x12b425880250086 0x17ae1eb812d0252 0x24a4384837b0b95) (w 0x1c2c3458a148d4f 0x44c6a546d786ca 0x52e0a588b88dfb 0xba37fc58f1005)))) (q (q (q (w 0x1ddc385c68b18ae 0x1d4e2c788190b1e 0x52e3408cdd0295 0x81c3d4c0230efd) (w 0x21be3a9802f0fff 0xa16332867d0509 0x164c40f814f0749 0x14fc0508823005e)) (q (w 0x20a440c85090862 0x21bc3f287fd050a 0x1fea0a7c7530f52 0x10bc41b428589c2) (w 0x1faa1d2c0f50b1e 0x171c384442f8b1e 0x2d7423384ef0bf2 0x17c42a0853f0862))) (q (q (w 0xa1421785090142 0xbc32282a10d16 0x52c0a780070b1e 0x33c06483188143) (w 0x1fcc051888501a2 0x7e40a580a11016 0x53c091805f005e 0x17842f383a48143)) (q (w 0x2843f288210ffa 0x2860a7812300be 0x283c26e83350f05 0x19f431b85b509a2) (w 0x53e0508d530297 0xec413e87890bf1 0x4c45f083710a02 0x28433e814f0b9e))))))) (q (q (q (q (q (q (w 0x256c58d414f8c6e 0xa162c785731a86 0x119c26e828b1005 0x2162145c5410a7e) (w 0x284142828b0a12 0x295a142c14f0b1e 0x354c52c82a90b4e 0x2442145c0a1029e)) (q (w 0x256c1bc8541080e 0xc6640588850a12 0xaa42d3865d0581 0x101c20c84aa874b) (w 0x14241a485410862 0xe9440688131006 0x16d418c8b8f035a 0x53c05080070516))) (q (q (w 0xbd43f9428b850a 0x28414587e30ff6 0x2162050c285029e 0x19f4461414f983e) (w 0xa2e1a7877c850b 0x349c3b88365142d 0x22d41458843038a 0x210c3bb428b83f2)) (q (w 0x163c2b9802f1aa6 0xbc2378818869f 0x2cfc3e244078b1e 0x11644a844198cfa) (w 0x5ac30486590baa 0x71469384d1141e 0xbc20c867d0c6e 0x163c0a7416b8b1a)))) (q (q (q (w 0x2840b5834f080e 0x1dda0a7c58f1006 0x5ae14585930882 0x28415f802f0a6a) (w 0xd3e23788208517 0xd3c09081a71051 0x1ff20d3c2bf005e 0xa2c0d3841988de)) (q (w 0x53c050802f050a 0xa2e33e8a70834f 0x295a220c2bf133e 0x110418c8bab05ea) (w 0x69c0a780a1005e 0x1dbc4218a588633 0xc66050802f0632 0x2212145c2bf0515))) (q (q (w 0xa2e07a828b1562 0x19f40988ab317c1 0x139c5d144418c6e 0x1024009848915d2) (w 0x17ac01286950a0e 0x3d42c98129025a 0x10245d5887c8813 0xa2c22081211116)) (q (w 0xafc01781f90c8a 0xa2c4cf880a8517 0x1c05081a70632 0x1a9c0234409829e) (w 0x3cc55787370e02 0x2c2f585410862 0x11e1a485090b26 0x204c0238bab1011))))) (q (q (q (q (w 0xa2c406880b0812 0x19140a781a70632 0xafc003802f03f2 0x1ffc41040478142) (w 0x1e5a050c753005e 0x5ec5a8814f8b1e 0xd3a050c0a10246 0x11c01780a1080e)) (q (w 0x69e37f880a8143 0x284011870b1691 0x14d415f816a8517 0xc3c60c83d082d7) (w 0x1e4218cc2a10d16 0xaa447782c102aa 0x2e3c0d683190fca 0x1294145855f0b6a))) (q (q (w 0x11c0b5802302ea 0x1ff2145c0a1005e 0x5ac011828b040e 0x10620b5c0a1005e) (w 0x5ec14287a70242 0x2840b5812300be 0x1e7a02fc047005e 0x11c0c080a1829e)) (q (w 0xa4c12c412180be 0x169c52b867d0d5a 0x6041d48a630552 0xbd43fd416b8ae6) (w 0x16d45c781ad074a 0x1e3c017816b040a 0x484023805f0302 0x5ac5d58b1e82d7)))) (q (q (q (w 0xbc02f81810242 0x163c40c4047808e 0xa72090c82100bf 0x17cc112808108b6) (w 0x16d4150868b001a 0x15d438440818242 0x2046a9416b890e 0xa845a44081805e)) (q (w 0x321c0868651174e 0x816183828f03d6 0x81e564828d1ae1 0x96624880df0939) (w 0x121422281191295 0x20425282050046 0x8a102c02f008e 0x814142cbab1a92))) (q (q (w 0x11c01784a50102 0x81606786b48103 0x2412145c9ef1109 0x9f42a08467031e) (w 0x14243f983450766 0x5ac59d418f8302 0xd141d98aab15b2 0x63c2c7855910a6)) (q (w 0x48c00781810692 0xeea0c7c28b0a12 0x63c050428f8a12 0x354c46785b505b6) (w 0x63e01780470102 0x31da149c42f0fe5 0x2cfc112832b0302 0x16d433e88db0296)))))) (q (q (q (q (q (w 0x8e42e388f08297 0x2aac3d186f50bea 0x106c381846704fa 0x150421883b3075e) (w 0x6041a287510692 0xa762848ad517ca 0xa3c38c816b10a1 0xd2429f85410862)) (q (w 0x5ae2848ad517ca 0x1dfc147c58f0eed 0xa740b5818705eb 0xa4c0c7814b0516) (w 0x16d404080470c8a 0x78c10940819aa6 0x2f3c1b0895518de 0x354c04082ff038a))) (q (q (w 0x295a040c047005e 0x11c0408c83037e 0x12940408285005e 0x1a72017c047005e) (w 0x6ec3648693107e 0x97c15582ad01e6 0xb0c0948151058e 0xd1406783b3075e)) (q (w 0x206668812e808f 0x11e1a280cf008e 0x154a0a5c1990f95 0x1c441cf416b832e) (w 0x6fe47c8786831f 0x5ca142c11905f5 0x5ce59086891152 0x32e214ec0e70e81)))) (q (q (q (w 0xfdc258431981ba 0x122445e432b81e6 0x11e0bc8046869f 0xd8627c8aeb196d) (w 0x1b040e8891716e9 0x170c27c88e30cfe 0x245c2be439f8b9a 0x74406e80e3003a)) (q (w 0x238c33f839f0d82 0x17342e185c109f2 0x4fc071893c83a3 0xc1c03e819d0282) (w 0x1a241b0419d9026 0xbc2c7884d073f 0x2b6a1d2cd530f56 0x2bb4150800d099e))) (q (q (w 0x21321ddc81d0b6a 0xaac10f43f78b1e 0x21ac1cf8d52843f 0xe9601787ab074a) (w 0x16042c180590805 0x10260178ab6880f 0x6d4204866502e5 0x1c444d0869e82e7)) (q (w 0xa160f982848833 0x852217c22f1591 0x16144708bdb0596 0x81c63785d308ea) (w 0x10bc4c1865f1592 0x81e34484f9106a 0x181c3078caf1a9d 0x20d42178983040e))))) (q (q (q (q (w 0x2f62103c68909f2 0xb2e0f582ff0c4a 0xbc0118ac502e5 0x81c5a38409074a) (w 0x2d1c20483a5094a 0x81e32a896482e7 0x1f52204c0af0bc9 0xbc426802f0b2e)) (q (w 0xbc1dd8172885f 0x176c3dc8b848777 0x31ec527867b0ca6 0x18dc2ad895f0ad6) (w 0x8be1ce822f0c3a 0x8bc0d687b10581 0xbc0b983a50552 0x201c1838d58845f))) (q (q (w 0x1fbc0da85dd045e 0x156c656802f0046 0xeec5d583a502e6 0x8be1d28173085e) (w 0x13e40b98d670749 0xeee2cb87ca873b 0x13e41dd836508c9 0xeee0b9822f073a)) (q (w 0x1c8c67883ff1a9d 0x37c07385c10b86 0x1da433186070c72 0x206434683650c6a) (w 0x5cc2ad839d0776 0xe7611784f9074a 0xbc01181d10369 0x34e2017c173074a)))) (q (q (q (w 0x156c65b85b504e6 0x5cc1d289550d12 0xe741d4802f09f2 0x8bc27c8465045e) (w 0x5cc117839f02e6 0xa1c34e86e4805f 0x1f841bc87c882e7 0x7463038d0e836b)) (q (w 0x8be319837d0cd9 0x6e436c83370581 0x31fc0f08b130da6 0x258453d82e301f2) (w 0x8b411a41b98552 0x18f431f89930b02 0x173c5bd8bf70c1e 0x214a139c3910d0a))) (q (q (w 0xe7653487db0b2e 0x21da1d2c0e7123d 0x2034445887f073a 0xe742c98852873b) (w 0xe742c78852873b 0x1fd45b08822873b 0xffe2e88a3e8777 0x10be4068ab910c1)) (q (w 0xe74217850115a9 0x49e0eb8126873b 0x75e28c84f10a9d 0x10be29188ad0a9d) (w 0x1a42220c029185d 0x14bc20244598d1e 0x29cc17244658972 0xaa406480d1024e)))))))) (q (q (q (q (q (q (q (w 0x160402c81f4824f 0xd7459a446f8b06 0xd7651289e7146a 0x217a267c02f1035) (w 0x16417d44d18b1e 0x1f4c2c8885e89c3 0x13be28b8b0689cf 0x1a3436b8afd15a1)) (q (w 0x159c1b5452f89f2 0x1a3456383651402 0x13e42d2436b89f2 0x28021b5c2fd06d6) (w 0x22041b38a89169a 0x5c3468627022e 0x2c443e945598576 0x156601785590acf))) (q (q (w 0x123460d80e9146d 0xdac01785590ace 0x156434683be8ab3 0x13e4582436b86d6) (w 0xd821b5c36b0d1a 0xdaa1b0c36b0d1a 0x28e21b0c3610a5e 0xdae18183b9123a)) (q (w 0xee65d3807f0431 0xd821dfc6271605 0x7420243618bbe 0xfec483440588ae) (w 0x45c1ee452f8bb6 0xd4c4854559823e 0x4b401281288aeb 0x16960d080a88afb)))) (q (q (q (w 0x1eb22d3c3670711 0x126a2e0c97d00b2 0x1736678891709ee 0x282a2eec3511a41) (w 0x2540fd45df8b0a 0x72c50c89a8812b 0x27840a4836c83f7 0x137c20d41498202)) (q (w 0x179655f83b08bc3 0x4b415780411639 0x179417182e70afa 0xf8425945e794fa) (w 0x9dc5ab45eb87be 0x8a611481ef0f2a 0x1fb222cc19908b1 0x10e436d45f1805e))) (q (q (w 0x18d61bc87c08c0f 0x189c08884650131 0x19f45074465891a 0x5fc5b446538c6e) (w 0x19661be8af68cab 0x154232ec3710a89 0x13c42a8465f887a 0x358a33fc5150cc7)) (q (w 0x13b434f84870a1a 0x1c5406880cf0192 0x1a4628f8ab88d1b 0x24a353c10b124d) (w 0x2efa049c5230326 0x14545df46ad8a36 0x18fc69e89068d6b 0x2f842e7860f0c7a))))) (q (q (q (q (w 0x17f425746c18d06 0x41426a83e28dff 0x185430484b7177e 0x19e402a8a0289ab) (w 0x1cea385c2b305fa 0xb4a388c103021a 0x1ec39d471581ca 0x32434b471980ee)) (q (w 0x15845c7887c8ea3 0x193c0d685ab0516 0x1586274835318ce 0x1d4e23584e50a85) (w 0x15a21ffc3fb07fd 0x14a400847698b6e 0x1e0e24688d68a53 0x330c09f83190275))) (q (q (w 0x38c01981408633 0x8d218cc1930632 0x1f823c4c8810572 0xa2c2cb855b17a2) (w 0x71c39a479590b2 0x21642cb87950fc2 0x2e823dcc0df0f2b 0x2a6407489d908be)) (q (w 0x1e9a3e2c4fd09ea 0x1fec3e2888f06a6 0x186c2698a988f8b 0x6ac2b283e707fa) (w 0x189c246849b177e 0x23bc40987c50e6a 0xb1c16282a70072 0xe60d680c50ff6)))) (q (q (q (w 0x1f840e083031101 0x1e9c1a288290b2e 0xb1c1538039016a 0x23bc4098627058a) (w 0x21640d687b90ff6 0x3743ca4039818a 0x117c48b40398072 0x123425a84b90996)) (q (w 0xffc48b41ab8c46 0x6ac05e861b099a 0x123414587950c46 0x12ca1fec565007a) (w 0x1596311858108c6 0x123424f83fd0939 0x11409640398072 0xfec4eb43fd80c2))) (q (q (w 0xe452b47958c46 0x7b456784b88073 0x332a3dcc6230802 0x8fc1d947c589ee) (w 0x7a439a47ff848a 0x66c3f0483591fe 0x216414585970ab6 0x210e2ad883c907f)) (q (w 0x210c5ac8303127d 0x20fc02a804d00ae 0xa845d386fc80ab 0x33946a1830303d6) (w 0xae4646405580aa 0x20fe18181eb19c6 0x21be0678353058d 0x1e9a02ac03900a9)))))) (q (q (q (q (q (w 0x223c0d687fb10de 0x2d62440c867005e 0xbf416d8a87145a 0x263441a48919102) (w 0x70c1c3891d05e2 0x220417e8891037a 0x295a02ac03900aa 0x2a7c4ab4835838a)) (q (w 0xea44458bd505ca 0xbc44782a901ea 0x219c41a87fb035a 0x176402a88130072) (w 0x876371821c80ab 0x1fea440c2a908b9 0x20a4448c881106a 0x219c017888f00aa))) (q (q (w 0x9c43f081ad0072 0x350c37e85e2912f 0xa9c3fd82ff0386 0x317414346fd8abe) (w 0x1b6434f86e701e6 0xecc1d7825f0dc2 0x114425f86de9153 0x61c09288a5095e)) (q (w 0x319c06888a90dbf 0xd1c15682ab058e 0x211c44587e10dfa 0x219c017888f035a) (w 0x16b42ca86031052 0x219c017888f0b5e 0x225c40980550072 0x1b7e30186de8dfb)))) (q (q (q (w 0xecc1d7825f00d5 0x319c21c86df0ffe 0x1fec1a382ab058e 0x21f413887e1038a) (w 0x223c0d6888b0dfa 0x20a401c8867005e 0x1e9a138c89700aa 0x17fc138864b069a)) (q (w 0xe4433802f111e 0x1f82138c0551052 0x9c422e87fb106a 0x20a4017888f035a) (w 0x165c01c886700aa 0x52439a405590b2 0x6fc0de81c307a6 0xe4433802f0ff6))) (q (q (w 0x192a0a4c0550f0e 0xaac2ff806b0ffe 0x6b4445814908ba 0x9e41d9825f0752) (w 0x223c1d783711026 0x1e1c01c8867005e 0xbc447834d00aa 0x22420a4c03910ce)) (q (w 0x219c017888f035a 0x1fea0a4c1490072 0x5242ec41bf9102 0x6fe18681be8293) (w 0xc620a4c1490f4d 0x1d94439819d037e 0x6b43d3817d0302 0x5242ec802f111e))))) (q (q (q (q (w 0x1543c3803910ce 0x20a418783188293 0x67602a87870292 0x1e9a0dfccc505c5) (w 0x223c10687fb0ac2 0x20a44398867005e 0x1543c38039033a 0xeca01cc5d90292)) (q (w 0x4202ac34d02fa 0xc244c840118a2a 0x6761a68d028293 0x12e2138c68301b1) (w 0x239c24e4279820a 0x2e9218cc4dd09d2 0x13dc60e43d387ce 0x11fe23f8cf68973))) (q (q (w 0x12d408d81150bd5 0x13ec6658c1c822b 0x307208dc22513da 0x225225ac47508f6) (w 0x136432144fb8a12 0x33d226cc3310c36 0x186a2b0c2911472 0x2d405c84b709a6)) (q (w 0x6ac05e861a8173 0x2e424e849f099a 0x2e62ad8623091a 0x2e4205ec62307fd) (w 0xffe48b81ab8b6e 0x1dd405c80bd183a 0x156c3e38bd10ee6 0x134e3f582930b2e)))) (q (q (q (w 0x298a2ecc185025d 0x5c05c44d389a6 0x1a40308698802f 0x298c3118a3e8173) (w 0x17c422d84570526 0x170420141838306 0xa4c531864392fa 0x1bf627884b48dbf)) (q (w 0x1bf40c1843d09fd 0x1b7c62287fa8307 0x13742338183084e 0x134c3f686fd0fde) (w 0x109e3428be08307 0x116c22b889f1131 0x1bf61bc866a89ff 0x1dd22b0c68b0ac1))) (q (q (w 0x187c55a477581ba 0x22462ea852d106b 0x2cfa375c6eb0cd9 0x11a429e48978cfa) (w 0x134c3f648998a16 0x15540c18550913f 0x22a630f8a46914b 0xbda456c4011779)) (q (w 0x22d631382bb022e 0x1f1245cc68b15a1 0xdac1e448bd8d1e 0x23060c28c1086d7) (w 0x2b7a32bcb2b0cad 0x9dc4a848c38d0a 0x19f431b8675144e 0x12e627884b8919f))))))) (q (q (q (q (w 0x2723a8c0d10ea1 0x23ba04ec3250492 0x235e4d680d1004e 0x1fb43bc80cf0f31) (w 0x24bc1338c3291b7 0x143438488950dd6 0x117c59848df8c56 0x125c32048e18806)) (q (w 0xb4c17586a2892f 0x9dc17d42eb8566 0x144e31281ef0a26 0x1184320c1170805) (w 0x6c41e858305f6 0xacc248861b065a 0xbaa351c6250ab6 0xcc419486a301be))) (q (q (w 0x156c31284910c36 0x37c16b42eb8566 0x7242b582570653 0xacc2ad81ef046a) (w 0xb3462641ef85d6 0x2d428982f7046a 0x156c0f782eb0566 0x95c16b42cd8c4a)) (q (w 0x144a12bc1c90ad6 0xb3412b82350c82 0x7bc41e858308c2 0x156c312801b05d6) (w 0x1da400e41ef8566 0xcb430d848f122e 0x15fc201805705f6 0x264c5c682350566)))) (q (q (w 0x95e2e886250ab6 0x72c39185970e35 0xf72175c1f3059b 0xbaa196c56d1352) (w 0x161c0f9832d12d6 0x18942ad81ef04ae 0xf7c0e5832c84af 0x156c2c1858103e6)) (q (w 0x72e12b862503de 0x7bc19681c50599 0x100443141ef8ab6 0x72c0f782578c4a) (w 0x1cb8ab6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,4685909894469454929945),(6,1139540462057037993),(7,548888),(8,1108009218089869462),(9,19949194611137382822494212),(11,1040457422702567571),(12,119860593524869),(14,119860593524871),(15,119860593524883),(16,80273342496796),(17,1139537711398584407),(23,2072663),(24,218259904036963),(27,13221855373),(28,17047003262),(29,887310291930628229),(35,30226355516597670351446041),(37,224307217989731),(42,562985690770677777),(47,12885745728),(51,238713322386694149),(53,38085074311363111413989420),(55,83572547723273),(60,74357424408490929508958342),(64,2213847997219260760069),(65,1071983720276738231),(72,328798508603850769),(73,123708950913159),(74,28412966620526596182818820),(75,8522967772538641825847),(76,122060220588185),(77,9445602264933595422873),(78,12819341489),(79,9445746397715199697049),(80,1884188),(81,30830818381368988665061396),(85,1013402835159752844),(89,69820151979125755559075862),(91,77380587570800888680784041),(92,14647043593583743614985),(93,1031423831812808851),(94,127008962699471),(95,292764215905853465),(96,1108003719927685270),(107,8523224517304988532871),(108,1153061707843240112),(119,314467601055266492132563820548),(123,14647106643980540108804),(125,213861857525859),(138,1108012516826079364),(141,77380587521265689953566772),(144,15436611648),(147,65965089389670053909351535265074847765),(152,140204712976574),(161,571992890495352854),(163,8522967767039405907993),(164,869294245227577508),(165,1013402285940146216),(166,119859586490514),(167,843804),(168,292763115857379348),(173,122106193731489567527477280),(174,391835709247488007),(175,292768064666312729),(176,14698111124),(177,563009333223759925),(178,8523256050199297187976),(181,9445746397716005126289),(183,12214255657),(184,139101174472881),(185,32038674262801896899411984),(193,121510062096436),(199,2150098845719558013830939430526982),(205,8523413693229625057414),(206,4686035980413466574877),(209,571983915489803958286568579094),(210,140202833838287),(211,15436529718),(212,5839020087),(213,127008962617540),(218,9371765736939972976680),(220,144296673280162957671179105701973771796520),(221,10773348923201055662084),(223,311992928795593608199726792726),(229,127008962437301),(231,633901773084911518939671339176),(232,1139548709937668268),(235,123709756670112),(236,15089828501747556081668),(237,807160482324201356930176049158),(240,10847144907794660253702),(253,1031425481885515909),(256,12080021545),(257,12080971828),(258,74355690162263947768733721),(259,77682818994189793674821800),(261,441403896880578610),(262,1008912431551160473),(270,2211045118801780238390740591689772),(271,247607957531442167461206704134),(274,17181941979),(275,1806001728584532012),(276,1040432681274695830),(277,8412562077158187901096),(278,9445804942310728138925),(279,69825297080375),(280,32947139744644019507281964),(281,68726724976693),(282,12483674284),(286,436884902144081949),(294,9445800424966601416864),(296,62870636653088118829883534),(299,1040455773166428295),(300,14765432979),(310,9445746396615620960409),(312,1148544913673683120),(313,1148553160413421751),(314,571992890495377430),(316,9076766473646993776787),(319,571992889958408224),(322,9076838520244908998791),(324,51683154124822),(325,17047535742),(327,10201391128),(329,15436513332),(332,106115355779217),(334,6678405983749633261592),(357,1040435979809628329),(359,869295895434543257),(366,572025878461669447),(372,32989308690452),(375,1148524020201070752),(376,855785096552431766),(378,15436283928),(380,9076653869361651949718),(395,9408969986663807099028),(396,7748321630426986422324),(400,562985691710201881),(404,846776247694688403),(405,463922444504342535),(407,14094540948),(416,68725651234845),(420,572010484829118496),(423,51682885181459),(427,269902967459890680502558244892),(429,17114521753),(430,9445746381770670383264),(432,139103321989303),(437,42540427792649317735353640205696639126),(450,314467601055266502029913276420),(451,106115691372716),(452,12953575596),(453,140200686117036),(454,1008906931979452512),(462,7181353014),(463,139103590686889),(464,140200551833772),(466,1031425481885761669),(467,12130544221903226470881691335905116169),(475,7084373967159050666048),(476,55617081717386494491099270),(477,7084360440965059412075),(479,968389381894627481),(480,53332421533776),(481,4685864843627626668057),(489,125909182554260),(490,120960708944025),(491,6308945987),(494,108311694327940),(495,109411205955716),(496,116008275722372),(497,124804368744580),(498,8523427204028574392489),(501,77380661164111953510400169),(503,572004986935435337),(507,15033229408),(508,12027736546106405347334),(510,328784215422476295),(511,1040457422635385037),(513,117661570228358),(514,1035947775090065607),(515,9076870067985174937806),(516,1033125767164584837124),(521,138003609215111),(522,4612100383681993433110),(524,1002753497152480338513062150150),(525,15053020595190753755202),(527,112709740839044),(529,140202833838225),(530,113809252466820),(531,1148555359436914881),(532,1148548761964495031),(533,120406322233476),(534,1801492083522560018),(535,8302025738899525206166),(536,53332622811168),(539,563017029805252677),(543,1108007568822427783),(544,262473513614020486333089488917),(545,1148557009710751933),(546,1040432131384615062),(547,9076626847212990808211),(556,123708011634857),(558,562985691106394148),(562,1035946124077375622),(567,74357719596934550942761128),(569,990907379897245849),(575,1153060606586519697),(577,69825095983126),(578,100617462030469),(581,1751949738842415122),(587,9076816018189959184531),(592,135252212621465),(602,1013429776953016372),(604,1013431426019131444),(605,270245118056046617),(609,563017030409134125),(610,292766964148019217),(611,8522967767039607234585),(612,125358352932996),(615,139102583783488),(616,126458199195721),(617,14429880372),(618,1031449124137525401),(619,9408708772936409096342),(620,76776087812551869449257115),(621,122609909424262),(624,74356280566225577106915463),(627,126458199867478),(631,77380661420837475651690679),(637,572025878663061566),(639,9445881505704490705103),(648,17614218290707897049534109230584750124),(660,135254628819094),(663,1148544913740849359),(674,4612122903329531928601),(676,1013430876397756576),(677,563003286043729945),(684,968382234062151812),(686,15436906723),(688,139103590424753),(689,1135030266031128724),(690,8523413693781193121990),(691,125358688239702),(695,869298094323531929),(698,562980193548083225),(702,17593863946245),(706,130857387475110),(708,15302303891),(709,9261373541367915528358),(716,609136323133165828765366542398),(719,7181320242),(721,14462814842529937571886),(722,68009752068149049088393352),(723,139101174489277),(724,571987392802971689),(728,1639370194458083372),(729,139103053660188),(733,140752589545632),(736,140203236565127),(738,9445868003702573760684),(740,572024229798355023),(741,1648378493358686254),(742,8449622215535994978376),(748,436862909092601864),(750,562979093835259945),(751,130855172620329),(752,1010196854899879905402200621122),(753,8523224525002509721750),(754,2398355982998862823446),(755,2150098845719594947859730302967830),(757,9076798001589674623108),(758,77379701933420670235254944),(760,139102583685172),(763,936860884424458385),(771,269902968640626434001976442908),(780,127008694263955),(792,118780872779649556926545964),(794,572017630178107414),(801,1148544913942167758),(808,8523220013704153186436),(809,140204712960188),(810,436900845800628241),(811,8032148671856153204924616953561117),(812,69826370822199),(813,10200883224),(814,7047219239441146486809),(815,9445746397715266904224),(817,1153045214564933792),(819,262463237855265752723526688774),(827,1153061708313116862),(828,1148524020133961878),(831,1153045214363574432),(838,67294743390343628106073905321132367893),(840,15101255863),(841,1751936540138848260),(842,391843405828792327),(843,1769950938648330244),(844,1787965337157812228),(845,1153027619761332384),(846,1751958533056086060),(847,1823994134176776196),(848,1842008532686258180),(850,178283314408939000453610389508),(851,123709488152729),(852,3350793),(853,1148555359436914878),(854,9076811512392852299911),(855,571992890830938160),(857,3252501),(858,9076811514592211124359),(859,3318037),(860,15436906664),(861,3186967),(862,125357210992681),(863,3252503),(864,1148544913673797801),(865,1008890439170834528),(867,3318049),(869,3219749),(870,3252517),(872,3350821),(874,3252519),(875,1139516820879220905),(876,1769972931565568044),(877,262472305979671133941301526556),(878,1783483730447679532),(879,1148535566549549108),(880,1819512527466643500),(881,1842030525603495980),(885,13503588686185123004494),(886,307041168638452088749129244700),(889,9408947493957323702462),(890,3350847),(891,454893802491289620),(893,3252551),(894,572024230267854903),(895,67625804152854),(896,13503588675189469765710),(897,14942340130748496445506),(898,14610298737421724516418),(899,1787978535861379090),(900,69826371084375),(901,1148524020133961863),(902,262470492148165809933201719312),(903,15089733919008555704326),(904,7896030706402270937174),(905,67074706038837),(906,846777897163571353),(907,2028404386586195586886435954900998),(908,7895967656007152246870),(911,47832447107091),(912,1026900988382969956),(913,80273342496840),(914,864771401797632064),(915,1134987379439861884),(922,1143994578694602878),(925,963850593599782998),(926,819735405523927094),(927,1035908187637710950),(928,684627416702812184),(929,1008886589873487968),(930,423386196346060807),(932,4095641094161963606038),(936,14499438108649850052614),(937,563003284903239712),(938,657604719426961424),(942,77379665039929774036516880),(944,262474118076930293647676858374),(948,125909249663172),(953,127008962322565),(954,6641516999201036206132),(961,135255031472281),(964,74356059178275094559817878),(970,1040455223410835663),(977,14905541226988472623148),(980,9334863232799689334808),(981,1884328),(982,140203236565158),(983,454892702778163205),(984,1008859097451700277),(985,8523220012053610373207),(986,1153060606787821713),(987,47833453633555),(988,69823399128553618576580743),(989,7748474781954932375699),(990,139103322169492),(991,33539064520742),(992,572017629976780822),(993,391843405828882440),(994,140752589529248),(999,8449491560009442959410),(1003,125355601100824),(1006,55617340012335922936791142),(1012,138542827675701),(1019,454899300049461268),(1023,59927746158624),(1024,15301410857),(1031,9408663735840623763606),(1035,1867817),(1042,9335065917328211706009),(1046,2150098844208105591415719610859524),(1048,2150098844208105591415721020260358),(1050,1148557009174118615),(1051,423386197419933718),(1052,887309742174822532),(1055,8523265061247782297736),(1056,563003284902903825),(1057,1040457421293019302),(1058,423386197420032007),(1060,16980385952),(1066,9408708772937214402710),(1079,562979092895604761),(1084,1153061705292783769),(1088,562985691240636452),(1092,119687567144360528807575596),(1094,391835709717291015),(1096,140204712845519),(1097,463924093772251215),(1098,69827377741886),(1099,17114833101),(1100,572010485164662857),(1101,126455917215785),(1102,130857387319462),(1103,12080300084),(1104,76170776109299692654108820),(1105,1013432525396541492),(1106,9445746397713320378420),(1107,34088551882774),(1108,1148539965200146604),(1109,1153061706366836926),(1110,1040449725516660871),(1111,572025878461554743),(1112,391853301903335431),(1113,77078319199902630703136940),(1114,968375087236694163),(1115,869295893421146248),(1116,139102986444974),(1117,120960373399705),(1118,123708817023136),(1119,274854729019115366590001463342),(1120,436889297707253777),(1121,1148544913472233662),(1122,1153061707843354796),(1123,9408974522701712081044),(1124,1031430430090764457),(1125,5192928284126266615204974404575380),(1126,106115355779241),(1127,1148557009710989532),(1128,139103590695108),(1129,833201119059836952),(1130,335900),(1131,247727118711201797),(1132,572017632124526614),(1133,963869286505037845),(1134,123315119627687931564097602),(1135,2576175536713881254364135654137900),(1136,77078245480472634096861318),(1138,126459139850336),(1140,1112492474403037332),(1141,8523251547150365376678),(1142,9445602263833614033056),(1143,30240126828564),(1146,1153060608197492924),(1147,1153060608666992819),(1149,262470492037476332793191841836),(1150,9335092958717722132648),(1151,103366442524819),(1152,109413554888838),(1156,9445881489759491457177),(1158,81917643251765),(1161,84122774044726),(1162,1153052361860325581),(1163,125908712800453),(1164,833250047327371304),(1165,105015844151461),(1168,6641553030194527731764),(1169,7895931627206777421888),(1170,8301904129062719258757),(1172,69825498669118),(1173,9224412492627606724791),(1174,9445872500154973159629),(1175,69825297096763),(1176,140203236311206),(1177,1153052360450777257),(1178,1148524020133863584),(1180,2576128491667288936085707345477676),(1181,7932928714643804045462),(1183,869295894495019144),(1184,563017030140600349),(1185,2576128490155799620174094440783916),(1186,135254830145686),(1187,69827377725500),(1188,571992890495352870),(1190,8707894651362471149736),(1191,33551602663459632861003820),(1193,8523265057949247438998),(1194,139100905971886),(1195,32989040255012),(1198,571992890495336480),(1200,34088551882790),(1201,9076626847213997441172),(1203,1134991228871409788),(1204,571992890495377446),(1206,9445602264932790042685),(1207,1153027620096901265),(1208,140753461969069),(1209,140204578291884),(1210,103912238432348),(1211,9076816018191838306482),(1212,38387896237737305700835372),(1213,15033172009),(1214,140203236565190),(1215,846777897297813668),(1216,15033761888),(1217,1040433780048076967),(1218,9445872497404247769248),(1219,130300517498972),(1220,11275132956),(1221,9224480046622017282195),(1222,106115557138606),(1223,828761849185280148),(1225,127008761110703),(1227,69825297104947),(1228,9335092955967264686176),(1229,1148553160883396798),(1230,7121298999747529801873),(1233,30240126844950),(1234,14093623317),(1235,391851654179504150),(1236,125909249327237),(1237,47833453846550),(1239,1108003719927218271),(1240,68725651243059),(1241,563000534983155732),(1242,9445881522745444204584),(1243,125908846542981),(1244,120960373522453),(1245,9371909852130196578344),(1246,1126035161940942995),(1247,1148553160883421371),(1248,8523260544995784310824),(1249,7674606730971398152334),(1250,864759852227338293),(1251,67626274054214),(1252,76169411045734638519992468),(1254,14430011540),(1255,562985690770677785),(1256,140753461944496),(1257,19647332235249081842548777),(1260,118210789040275),(1261,135254360244374),(1262,79167588868105),(1263,124809335308436),(1264,99516138307731),(1265,9445602264933327036576),(1266,828761849185206425),(1267,1153027620096901280),(1268,1153045214564835488),(1269,1153045214095081632),(1270,1153045214095073440),(1272,563009333559263261),(1273,1112490273768939653),(1274,8449437547607555735699),(1275,9408668240540568223894),(1276,8781505959783715618961),(1277,9445602263833815474336),(1278,68723436593188),(1279,7121267459154894831764),(1280,1153060608667295932),(1282,846777897163235461),(1283,125357211066432),(1284,15435628585),(1285,1884201),(1286,8301904129062719373460),(1287,1153060609606852796),(1288,1108012517093875847),(1291,1022420481855627428),(1292,1022418282630906004),(1293,118210654806169),(1295,423386197889835033),(1296,138553901154377),(1297,8523224525002509566087),(1300,9076626847213997645974),(1301,1153052360450637933),(1304,828762947891437631),(1305,1148553160883183793),(1308,139101174472878),(1309,138551150149807),(1310,9445881518900173586611),(1313,69827377872958),(1314,1135007166018068534),(1315,1148553159809441964),(1316,138543297470525),(1317,756688860038086696),(1320,1153061708178972848),(1321,119989355976491107170304004),(1322,828761849185247365),(1323,17047519358),(1324,15302311990),(1325,98964435640381),(1326,1153045214564942031),(1327,1148555359436914863),(1328,67623992074276),(1329,15302295604),(1330,16913301628),(1331,391851654649405465),(1332,1148544913941913769),(1333,9445872482560169549984),(1334,131400163344446),(1335,846777897163571333),(1337,14647012062339038109700),(1338,7121289990348714803263),(1340,572025878662783005),(1341,47832917008403),(1342,34088551653395),(1343,118210453495989),(1344,572010485097168925),(1345,6789217068525815013509),(1348,139103322169540),(1350,563000534513369133),(1351,120960373399685),(1352,125359358738505),(1353,981897982156210240),(1354,69822679752751),(1355,9445881521098727366875),(1357,3579060193705750372372),(1358,16912310332),(1360,14765670421),(1361,8389484636),(1362,391858251249369095),(1363,68725651243067),(1364,69827176046639),(1366,1153060608197492942),(1371,15302656096),(1373,21103644601263457654040081686669410348),(1374,1148539963723669685),(1376,1008890439305035872),(1377,68725651284027),(1385,144296838723706290810476723457673614475268),(1386,8523702366),(1388,69825297129531),(1390,141295700901952),(1392,572024229395554336),(1393,572025876515348512),(1394,108312969494662),(1396,10847144930335655264275),(1399,9076766462650871070886),(1400,328778717394550801),(1402,572024229395554366),(1404,74356059178275094828277929),(1405,9445872513896452366510),(1407,269902968788186869195566759980),(1408,15302066200),(1411,9445881521098123124919),(1412,17614238560735380151456110419145769004),(1413,571992890025566240),(1414,9076667382909313130665),(1415,981902380337037398),(1417,252559716987521837668862312452),(1419,1153027620231151761),(1420,125358419640452),(1423,1867804),(1425,122106193731488467680346156),(1426,1026940575902449812),(1427,77380661402830224773333190),(1428,122408425186410819356295234),(1429,119688342092277903713206338),(1430,130618134431408136),(1433,563003286043754525),(1434,12953534641),(1435,1130504673687797908),(1436,99515802632220),(1438,69827377872990),(1441,6493974569610130817159),(1443,1867944),(1444,15302393920),(1446,130307430326404),(1447,896260311211343880),(1448,1035911484024823841),(1449,436891499951816733),(1450,463906499438460975),(1451,8781690611767021191318),(1453,1148547662855405744),(1455,8301827550826086908040),(1456,563017030878896181),(1457,131407076188294),(1458,8301980702354099962007),(1459,1747456585514975276),(1461,436900845800595473),(1463,3468379737510098706453),(1464,1139548160517742812),(1468,9371756706103030153236),(1469,140203236270257),(1470,139103724937380),(1471,1153047412648550576),(1472,125909249106053),(1473,1139516820946346144),(1474,1008926177124515936),(1475,262474421489161483201370275844),(1476,1108016365720846471),(1477,8449491592453157101716),(1478,125909249466541),(1479,129757876101284),(1480,129757876101316),(1482,815243901531111464),(1483,563003286044024861),(1484,14765711556),(1485,572013781216305199),(1486,563003285842878496),(1487,563000535318634528),(1488,122060220588179),(1489,391858252256043033),(1492,135254830145734),(1495,9224480049372071608498),(1496,8781690619463803961513),(1497,14765670533),(1498,436899746758762521),(1501,436884899660742676),(1503,1108007568553951367),(1504,1153061707239112879),(1506,9445881514501254799550),(1507,138003474841748),(1508,238715522013962260),(1509,77379554359468630516039833),(1510,572025879535558743),(1511,1031427681043259561),(1513,119687567288493311217205314),(1514,391847256133115929),(1517,117661570228361),(1520,1153061709118496990),(1522,69825498636355),(1523,9076838537839242788999),(1524,1153061707440578750),(1525,74356870835014338048475289),(1526,828750302635253896),(1529,869295893421146260),(1531,9445881521099197178046),(1532,1153061708313141438),(1533,423386197419933721),(1536,4685909891719534927897),(1537,69827377856604),(1538,3210048751038498021398),(1539,549493036447842323),(1542,139103590695076),(1543,1153045214430625887),(1545,4686035998007800373303),(1546,32989040254996),(1547,106113677393944),(1549,139103322169477),(1550,981897982156111924),(1551,4685909891719199383577),(1552,100617461989529),(1553,855785096552431751),(1554,14905446628856175190060),(1557,436884902143983641),(1560,1112492474403037348),(1562,981897982156128310),(1563,126457663250599),(1565,69827377856572),(1566,1035947774888738918),(1569,1026941675414061188),(1570,572010485164728400),(1572,106113677393948),(1573,2150098843603716468584700197396484),(1575,125909249401001),(1576,69519950026403262925840521),(1577,1040432130780610710),(1578,981897982156013608),(1580,9335065917328211648672),(1583,17114325164),(1584,16616688747296235092697038377055305734),(1585,14905446628856040955950),(1586,756673461237555240),(1587,563000534983155748),(1588,648554082684076057),(1589,391858252457369607),(1591,12483698857),(1592,14315123785353289572356),(1593,12819292332),(1595,119860593524764),(1596,1148555359436939486),(1597,1148541065248735328),(1599,454899300049502253),(1602,140204712976577),(1604,10847144917140509089798),(1607,9076820505846466666662),(1609,855785096552456327),(1614,490925348289396781),(1616,572024227247915055),(1619,1013411083510292628),(1621,328776518169952263),(1623,1108012517094187174),(1624,391843406298685460),(1627,1139548160047980764),(1629,9445746381770670342309),(1631,572024227046481959),(1633,1143998428126150782),(1635,171519926963825246001728762837231802195990),(1636,131406002446473),(1638,824242854582845512),(1641,864775251229179968),(1645,3549684143876860696452596303560710),(1648,125359359328352),(1650,139653278924926),(1652,98967321616436),(1656,119860593524808),(1660,12885426217),(1665,571992890830938144),(1668,1008859097451470873),(1673,828762947488784520),(1678,2150158270771006118239079124811820),(1685,328798508603834385),(1687,292749920375586836),(1688,238718270792957957),(1690,83569393803297),(1693,1022421581367271574),(1704,1884261),(1705,1884388),(1709,314473645979557527896218501152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x288a0f7c6250509 0x245c2b44285821a 0x115425f88be859b 0xeb4336866b04c2) (w 0x2d8421c8645153a 0x9861a389470c56 0xbae27884f718a9 0xa72196c2b91235)) (q (w 0x16543ce429d81be 0x97c21988fa8663 0x2b0c1d983af0c9e 0xc741ab4401973e) (w 0x98c2fe86490c9a 0x3d450f8bfb095a 0x10c02089a686af 0x144e0678b2c8087))) (q (q (w 0x9c45f0826b12e5 0x150426f8b0884d7 0xb92218c4310a7e 0x2be22bfc2e31912) (w 0x8fc32546418606 0x2cf2336c34b075a 0x1a8e44a826784ce 0x1c4238dc52518f5)) (q (w 0x39414e47118222 0x7ee07381fa853b 0x1ad2277c63d09dd 0x125413c44938926) (w 0x13fe29684fe84f3 0x9ca35ac62715dd 0xfec2b242738c42 0x45631181148acb)))) (q (q (q (w 0xd7241ec59d129d 0xf5c529435d8d1e 0x2de34580b687af 0x10022f2c3770bc9) (w 0x288442b44019546 0x23244c1814890c7 0x5262ad8b8d038a 0x2a5a1ddc59b0775)) (q (w 0x220a471c6830c7a 0x16ac61d48e78b22 0x13161a584c491e3 0x183c4b982690b05) (w 0x163c67842698c3a 0x33e43e548f3987a 0x215c2cb87de91f3 0x200c0e587ea9207))) (q (q (w 0x1f240e587c6920b 0x1baa482c9050b2e 0x237439c841b0a1a 0x30ec121895691bb) (w 0xefc39e490786a2 0x19321dfc3df07c2 0xbca25fc62d097e 0x12ea1c3c2fd070e)) (q (w 0xc7417144bb86a6 0x11f4678431d863e 0x14745df431f88ee 0x13dc67844778c3e) (w 0x1a24500447d89e2 0x243e53685f49217 0x197e28f865f13d5 0x2972488c6271015))))) (q (q (q (q (w 0x114416e491d8a36 0x113c2268b3c85bb 0xae46278234889f 0x13d4479491f8c2e) (w 0x17cc22d8aad09fa 0x354c2da800d0d16 0x1f7a006c7ab0542 0x1464331445b805e)) (q (w 0x232446682128cc7 0x2362479c309038a 0xc3c1e749278af6 0x31bc10d49378542) (w 0x1ec0e18a55056a 0x299249ec30d12ce 0x832450c30d1142 0xc3449e88a1141a))) (q (q (w 0x1614029827a9143 0xfc021405383e2 0x255c33388ee8087 0x36634280d883e3) (w 0x9ee24784f11175 0x199e07288a11205 0x24ea450c59710ad 0x142435148bb8566)) (q (w 0x147429086de9277 0x25c4135493d8fde 0x173c4718677096a 0x12d6149826b8d06) (w 0xb8a4a5c33b075d 0xde411e494f9356 0x25663ff8c3a92a3 0x1cdc284862b0dd5)))) (q (q (q (w 0x1f9c3fa8ae10e06 0x139426f862b0ae6 0x14fc09180230ff2 0x5ec3c647378a12) (w 0x1cde3fd873712b7 0x80c0f5889d05f5 0xdc42e384b101d6 0x189444a8b3d05ba)) (q (w 0x143c09180230ff2 0x16b452d8c3a85f7 0x11643f287a30e06 0x1c2433582370fe2) (w 0x32bc2e38235123e 0x1fd430b82b9113a 0xbec31586250fce 0x48c01187f903d6))) (q (q (w 0xdc40f7819a85f7 0x18942c185c70cd6 0x298c2ad81eb094a 0x48c01187f90c56) (w 0x165c3e3419b85f6 0x1cdc3f587ef0336 0x24120cdc89f0ff6 0x4243b641ef85b6)) (q (w 0x247c53142fb8336 0x246417d85e30452 0x66c3b682010f8e 0x1eb4531419b85b6) (w 0x33a40cdc19b03d6 0x8a62748bb48403 0x66c10081ef0fe1 0x7be23485408337)))))) (q (q (q (q (q (w 0x150a0cdc19b0525 0x13a41a682018802 0x14f4219864885f7 0xddc34e440189ca) (w 0x17d426f89868bc7 0xdfc5e685c7117e 0x11ac23480970c56 0xa843f387f508ce)) (q (w 0x1fe42c78c130fca 0x1f8c26987ed0be2 0x80c3f587ef0336 0x13a43c644698526) (w 0x1fe42348c450cd7 0x1fbc26987ed0be2 0x1c26342893688d3 0x11a43fd868510f1))) (q (q (w 0x2e5c3c647378406 0x17c43fc87370fca 0x1fc63f78507094a 0xfb41fa89310fe5) (w 0x3d45fd84b103aa 0x1f8c28387f10eda 0x1fbc23487fb0336 0x1cc20587b687eb)) (q (w 0x10c2be86a90d42 0x1faa039c0f5025a 0x1fd4039841b08d6 0xfd410181f90fce) (w 0x1f8c3f7876d173a 0x12942f887f90336 0x1cc23887ea80e7 0x5ec1ab40738fde)))) (q (q (q (w 0x1fd40398539030e 0x66c3f187ef0eda 0x1ce25285f10ff2 0x1db4039895b0a85) (w 0x17c43fc866b0fde 0xbea039c7ef094a 0x1e340c08b970a06 0x12942f887f90fce)) (q (w 0x1ca1abc3f50fde 0xd5c3f240738e6e 0x60417d407380e6 0x1ce039889e86af) (w 0x1cc29a893d0969 0x11a60c9807287eb 0x1fec0cd8d030fc5 0x4e21faca5b07ea))) (q (q (w 0x30740b480850eea 0x1cc25c81d70a9e 0x1f44e1808f0116 0x5f43a684810156) (w 0x2163c6807307ea 0x1cc2f886890235 0x2ac04287f88157 0x21610187e508d2)) (q (w 0xfb417381d50bbd 0x1fe45218a670b8e 0x134c3f685f101ea 0x1f8c1bc80850eda) (w 0x2ae3e387e50336 0x140428e8a1f0fd9 0x9ac039819b0fc6 0x1fec042876d00e6))))) (q (q (q (q (w 0xdc45fc411b8156 0x1a0c2e7811b00e6 0x226c03980ab0ff6 0x13c0fb40ab8f8e) (w 0x704109821b0237 0x51c44f4169852e 0x66c3f287e306f2 0x21614980850eda)) (q (w 0x2143fd85250d81 0x21603980ab0526 0x11d42ea8a330bf1 0x1b7c03980850d1e) (w 0xa4a055c7fb09a6 0x2ae3fd80ab0c3a 0x228c101c47b16fd 0x298c2cb87c70542))) (q (q (w 0x1cc042868f0fd6 0x1d34578878c84d7 0x3d40cc85530902 0x9ac0cd87e30fda) (w 0x1cc042868f0fd6 0x3c4655426b89a6 0xc5415185fa8527 0x300c4f3874d0b56)) (q (w 0x193419a819915e2 0x1fe43c680f50c56 0x1fac26984f90fda 0x2ac13584dd0306) (w 0x1a3c0cd87e30246 0x228a055c073010a 0x248434788a5117a 0x1cc29a80850752)))) (q (q (q (w 0x2cd2039c0ab0eda 0x209462c85610456 0x2160cf830b06ca 0x1c543098a0f0acd) (w 0x2ae185868b06ca 0x2aa0c1c8f5039d 0x832042c085041a 0x66e47680ab833e)) (q (w 0xd8c15085ed0b89 0x263405583cf04ee 0xa84042830b0336 0x214347820c810b) (w 0x2ae29089e8810b 0x1cc0cdc30b05dd 0x8ae1a98c14839f 0x25f42e084db1185))) (q (q (w 0x173c2ad846e84d7 0x263403942778c3a 0x13cc31c8cb6862b 0x16d410180b7161e) (w 0x212a05bc35f166a 0x2dc101c85d0b26 0x1f4c47e8a0a816f 0x2de15f80b70ace)) (q (w 0x159c05b85b51215 0x2dc1cf8202816f 0x11a62c7884a87eb 0x1ca235c8c900e5) (w 0x10d421b446f86ca 0x1cc46d8c14886f 0x12d619a8123131a 0x12e628b8521161d))))))) (q (q (q (q (q (q (w 0x15542788475161d 0x27d2269c7c50aa2 0x86c027872701be 0x232446681fb11e6) (w 0x2994184802f038a 0x3b456944db805e 0x124c356801c89e7 0x154e2ad8b8c8a73)) (q (w 0xc8a2b0c5d313f1 0x171631982af06fa 0x24b2214c5cf0851 0x1f418845df8d12) (w 0x2222188c1390276 0x1adc06a8a7b06ee 0xa40dd86cf0d9a 0x25642280948bdb))) (q (q (w 0x212a2f8c1870765 0xffc549466b805e 0x1aa608788ac8d43 0x300218bc31700e5) (w 0x98c37646ad8af6 0xc7617282e3063a 0xcca2c5c58b0cf5 0xcce11a838b12e6)) (q (w 0x26c2242c48500e5 0x19ee25d835309d2 0x6cc349843916cd 0x5745bc8bc91876) (w 0x1cc067835310de 0x1ade1568c068367 0x1cc25d82ad0365 0x1ca0d9c86f0362)))) (q (q (q (w 0x13417846c18d36 0xa942d246cf809e 0x1a3c0cc87c48b4b 0x6ce0d987968dbf) (w 0x1a3c2778be919e1 0x11640d987d089df 0x1ddc1c784ef10b2 0x212c1b088571056)) (q (w 0x1b7c0cc869b00e6 0x253462141b38d1e 0x333222cc60913e6 0x123c22c87891766) (w 0x9b42ab8cf10bde 0x1a6c1b089fb1476 0xc141e7829b126e 0x20c40b426d8d1e))) (q (q (w 0x1554231845f0f56 0x1f44136847d08ea 0x6640d9838f126e 0x33c2041c68f0dbe) (w 0x6ce4f687c50cfe 0x14545d08bb30e45 0x189c29c847d19e2 0x24cc3d5426d891a)) (q (w 0x146c3ca8ba908c2 0x1234313826d08ea 0x7ac1dc426d8d1e 0xc0c1508d530f72) (w 0x107421085cd168e 0x6cc0cf81a104da 0x20e3478083091a 0x1e5a0d9c62b12e9))))) (q (q (q (q (w 0x20c426826d94f2 0xc145c1885710b2 0xd84250807286c3 0x3744ff43618c4a) (w 0x1a141b043b98206 0x9cc4a3885886c3 0x27ec3cb833509d2 0x21345c1885706c2)) (q (w 0x1eac0c883050106 0x1934274879686c3 0x18ac15083c7066a 0x2e0c42b893510b2) (w 0x6441b0838f060a 0x1ca1b0c083109a 0x5ec3cb445995f6 0x1bc47e8b1688c7))) (q (q (w 0x3441f87d1168e 0x33c097805b0d16 0x29fc03987770f2e 0x118c29f85091096) (w 0x1be4268777071e 0x2144507858d109d 0x188409884430c6e 0x1a2c1c7806f10b2)) (q (w 0x1f4447a880080df 0x28e466d87968263 0x20ac3e88131066a 0x29aa098c68b10a6) (w 0x4c418182a106d6 0x4a409780eb007e 0x4c61c784630d16 0xbf436b83650305)))) (q (q (q (w 0x33c3cb41838d16 0x60c039813106cb 0x21343bb806f09ba 0x4c6377838080df) (w 0x30ec0c1c243058d 0x9cc3d5424386a2 0x110e33d879686d7 0xd8403788570eee)) (q (w 0x19e2231c083109a 0xbf41778abd02ce 0x152c284884a82cf 0x1e5c0b3885914fe) (w 0x1bc42b846300e6 0x20c42683610eee 0x59e2c6885c80df 0x26243cf42fd90be))) (q (q (w 0x118e2c8879e86c3 0x128643284db1205 0x217a26dc6670f09 0xbc42d44ef805e) (w 0x1736017885c8a73 0x56a098c6d90261 0x7a0adc27f18c6 0x17fc5b04497892e)) (q (w 0x92412782128bdf 0x19e61a586e2849f 0x308a33fc5ef0585 0x13a43b3469b871e) (w 0x2cca36bc1750a86 0x8c425417f82fe 0xfec2c2402390ae 0x79c65745858ba2)))))) (q (q (q (q (q (w 0xbee25f82fa8dbf 0xa22194c2b70651 0xd4c4f842898a06 0x1c5607a8d2e8ddb) (w 0x252a39bc3471829 0xfcc258474d86e6 0x2ba406a476d81f2 0x6e612e81b88eeb)) (q (w 0xa434f4789875a 0xb0c63f8c2501f2 0x2584172871f0582 0x1e3615482db000e) (w 0x274a3dcc5db1789 0x1f8e1a387c78552 0x278403947e586f2 0x39607280728fcf))) (q (q (w 0x123c5d782c90cc1 0xf82164c63909ea 0x31943ef47eb8032 0x2223f7c7cb0fdb) (w 0x22605480a50496 0x180c1588c6b0025 0x1faa052c2db000e 0x18e45d740a9803a)) (q (w 0xaf424b424b891e 0xaf627487988563 0x4b224bca73114d 0x327432547eb8172) (w 0x49c36e47f186a2 0xb6c00385dd182a 0x5e463445dd8552 0x178e1b985e28fe7)))) (q (q (q (w 0x198c45e85bb18a9 0x126a2ddc3a90296 0x1a044da47f5922e 0x1fe629887e08d03) (w 0x133433a83710829 0x1dac5258563093a 0x2efc29a867b06a6 0x187c24684b701d6)) (q (w 0x232a20ac7df09d2 0x14d420a8073172a 0x123430f8bbf0d02 0x10563f087f90d0a) (w 0x1a6438b85ad0e09 0x18b406580d3154a 0x193460a864f0bfa 0x32e1548353151a))) (q (q (w 0x32c32685fd1125 0x1ae2266c4e906a6 0x263416b83330392 0x158c0b084cd00e6) (w 0x19d43ec860b0c1a 0x1f343428be11782 0x1a043ef85350fb6 0x18444634161818a)) (q (w 0xe5c29a80c502c2 0x6440cd41618d02 0x8ac54d80730ed6 0x58634087df02c2) (w 0x32c326844b138d 0x5d40e7819b86a6 0x152c29f853d0ed6 0x10543e981610a02))))) (q (q (q (q (w 0x1f3434087df09d2 0x2fca0b0c7e10fb6 0x5843c541c98216 0xcce1b587c882c3) (w 0x127a20aca6f00e5 0x584199444b8c22 0x34409541618fc2 0x1484175433380d2)) (q (w 0x9aa266c5550aae 0xdac3d6827704de 0x1542135c7ab168e 0x11d41758c550a2e) (w 0x1eaa1b5c7c5099a 0x1f543f084cd91c6 0x9ac3f0451782c2 0x1eac2e7822c84d7))) (q (q (w 0x123425988a90536 0x145c135851d0c3e 0x1f840b087d50d0e 0x9ae34785ba82c3) (w 0x5c61e781710795 0x24ec200892f11f5 0x1f6c3e687d31376 0x192432682450cca)) (q (w 0x29ca14dc1610c56 0x2f45a343cb819a 0x25643d145178f56 0x158e37f864a8aaf) (w 0x5f457187ff1271 0x16ee21c850f0db6 0x7ba2efc47b0bbd 0xadc03945fd8a0e)))) (q (q (q (w 0x54468e82c2856f 0x1a061d783b304be 0x221a35cc4df0a7d 0xc2c03946db805e) (w 0x5e406781508617 0x2d8411c8a6082a3 0x1f661a187ff0766 0x1ca2b7c56f00e5)) (q (w 0xb4403941bd837a 0xb5616a807285a3 0x1ca17cc2f900e5 0xd8c03942d385a6) (w 0xb5e16b807286c7 0x3a216cc2d900e5 0x36c03940e9857e 0x37e06f807281b7))) (q (q (w 0x1ca070c0e100e5 0xc2403940e781ce 0xc3618680728613 0x1ca0e1c1c300e5) (w 0xc0403942ff85fe 0xace15980728603 0x1ca1b7c2bf06dd 0x71403942b5856a)) (q (w 0xc4e15f8312838b 0x74a0e6c2bf0399 0xda403941d3857e 0x1fe64bf807286d3) (w 0x1ca3fdc96300e5 0x286c0394801940a 0x20fe4c78072904b 0x1ca43cc9c900e5)))))))) (q (q (q (q (q (q (q (w 0x28a4039488992aa 0x226e50b80729127 0x1ca44fca1900e5 0x2ce403945898b12) (w 0x1d763ae80729147 0x1ca177c2ef00e5 0x295403948a5951e 0x230e4f280729153)) (q (w 0x1ca463ca8300e5 0x2ec03943d587aa 0x83610680728177 0x1ca464c90100e5) (w 0x203c03948cb9862 0x23365868072901f 0x1ca222c44500e5 0x2f3c03948db9716))) (q (q (w 0x23a6474807291db 0x1ea2165c2cb00e5 0xafc10347a9857e 0x7ee0fd8072840f) (w 0x1ca1aec35d00e5 0x11cc039425984b2 0x23ce47f807288e7 0x1ca385c70b00e5)) (q (w 0xafc1dd41cb8396 0x5260a480728777 0x1ca47acb8d00e5 0xe94039429d853a) (w 0x9ee13d8072874b 0x1ca1c3c38700e5 0x199c03948bb9176 0x23f659b80728ccf)))) (q (q (q (w 0x1ca47fcc2100e5 0x21403944db89b6 0x12862508072810b 0x1ca188c2bf0621) (w 0xafc01143298652 0xafe2a980728047 0x217a039c2c900e5 0x29cc095427784ee)) (q (w 0x464089873a8593 0xef45158c3a8aa7 0x1b428943bd866a 0x217418183e49203) (w 0x165c2c9885f0fa6 0x240e04183e58b1e 0xf3c1e883930969 0x240c402868f0332))) (q (q (w 0x225443343938542 0x21941b885010972 0x212449b88bd09a6 0x1e62269c68f033e) (w 0xfd4424c8650976 0xe4c18482a90d1e 0x240c40284d30ef2 0x2dc42443938fa6)) (q (w 0x240c402868f0552 0x212a05bc39303f2 0x16a462543f58b2e 0x34c2269c2a905ca) (w 0xdf426948bd81a2 0x6be0d881af12c2 0x14f2065c4e90195 0x168406585070336))))) (q (q (q (q (w 0xb6c00384e90c9a 0xad430d40cb86a6 0x12343fa419b8c7e 0xcee19d86788363) (w 0x12c2269c0e3136d 0x2002059c8370166 0x31cc0b28651049e 0x111416581130232)) (q (w 0x290a0b2c1eb05fe 0x149c338424f9286 0x205a165c61f0c7a 0x1dcc50344458396) (w 0x207a293c819022a 0x145429ec5930d42 0x186e40c848d0f2a 0x149e30d852711f1))) (q (q (w 0x84a306c60d05a9 0xfaa30dc21b18a2 0x1f4a1f5c2a10d0a 0xd0c3b046518b2e) (w 0x16c210fc21f18c2 0xd1c3268b610872 0x1a8659484308cf3 0x212a3b9cae111f5)) (q (w 0x169c4f346518ca2 0xb520b8c68b02e2 0x178c63845a7854e 0x164413b85668f2b) (w 0xe5c38442778fa6 0xa4413b456790ce 0xe5c16d8685079e 0x236a148c56710ce)))) (q (q (q (w 0x35c268456787d2 0x1c6442585670e76 0x194407281c50176 0x35e1f2884a8177) (w 0x22ac58743e59036 0x2fdc31e80d913a2 0x164442f8b7b0b9e 0x9da268c7d30d0a)) (q (w 0xc3c13bc4d1072a 0xa4640286650522 0x21921cac2771035 0x16ac64284d18dda) (w 0x214150868514a2 0x248c3cc82fd0acf 0x16d426842fd9036 0x1a1417e85f30b56))) (q (q (w 0x21415087991246 0xcd44ab42fd9036 0x186c1c581ad0136 0xa84187868502d2) (w 0x1e642b38805010a 0x217c17e85d702ce 0x248c3cc83950ace 0x21640d83e50522)) (q (w 0x26e2e7858d10bd 0x21220b3c4b50ef1 0xaa43bc81670ca6 0x5a411a4167900a) (w 0x21740b3830908d6 0x2142e785d70136 0x14ac587409b9036 0x19dc2fc89d11156)))))) (q (q (q (q (q (w 0x1a14150809b072e 0x26e40d82771036 0x28e4432867b0f31 0x206c13984e682cf) (w 0x28f432041698136 0xfac46681670bae 0xe44310885b02d2 0x206c342809b1206)) (q (w 0xd72042c0850ef2 0x141c17d409b8332 0x1f543f7878b0a7e 0x17fc32541678fa6) (w 0x124424780a882d3 0x9de02b84e08153 0x2fec600892701dd 0x3be068850901ea))) (q (q (w 0x2362148c6090de5 0x59c3ef42fb8a12 0x1f2c3c581810f9a 0x14d43ef84e90faa) (w 0x149421487aa82cf 0x30ec3ff821c85fb 0x1e2c3f681790c9a 0x18ac32287cd0fb6)) (q (w 0x1fb40af837506f6 0x116c322850f0f16 0xd762ab83ae843b 0xe2e26284230e95) (w 0xe2c61282fd0f91 0x1f843418be905d6 0x22c41b8841906ba 0x1f6c0bc834d075e)))) (q (q (q (w 0x152c3ea834f0f9a 0x1b043e442fd88b6 0x240457880f50296 0x52e3e5868f0e96) (w 0x12041e783bd0799 0xdc40a582a50342 0x1a3c59e88950b8e 0x1f5417e87cb02c2)) (q (w 0x1f2a0a5c45b0a96 0x163c46f42a584d6 0x2264326829b06aa 0x18ac15287d509d2) (w 0x1e2c3ed87cb02c2 0xa6e3e8845b094a 0x2d1c312855b080d 0x4240c9842f0f56))) (q (q (w 0x6d42e3837109ba 0x199459e8895128e 0x6d63ea845b094a 0x1f84341819306d5) (w 0xd345cb87d5036a 0x116c0a5876b0536 0x31520a5c78b0fa2 0x1eac5a3851707fe)) (q (w 0x127405a85ea836b 0x4424985151766 0x145c0da862305d6 0x2fa205ac48d0f56) (w 0x303c0a542a58d06 0xbf605a87d30d1e 0xd7427584e30e05 0x1f343ed81750c9a))))) (q (q (q (q (w 0x1fbc2a4845b0c56 0x6943f082fd0f96 0x2d43e9802f08ea 0x1f820d2c78b0892) (w 0x19344a3862918f2 0x52c280826b0fde 0x116c0d284dd0f56 0x69605a87d3005e)) (q (w 0x328424085bb0e95 0x1dac0c9854f1876 0x1404286821d0c9a 0x1f6c31587ef0296) (w 0x116c01785350f9a 0x69417580b50fa6 0x315205ac26b0f96 0x1f840d2847b099a))) (q (q (w 0x14942a6414b816a 0x1a0c0d282eb0296 0xe0205ac0b50fc2 0x121c37a84ad01ea) (w 0x1e2a0a5c8bf11ba 0x129414d83a902ce 0x59e05a87d5005e 0x6960b3835b0fa5)) (q (w 0x235c1438a730121 0x1b9436e818700d6 0x1f343ed825f0d3a 0x1f642a283470766) (w 0x5843e587d5030e 0x14c408e84b68123 0x1f2c30f83730f92 0x87404887d0843b)))) (q (q (q (w 0x1f2c0d2876b0a8a 0x2d43ea87e102c2 0x2460b387d3091a 0x137c11f8ae30ee5) (w 0x61c65083b309ca 0x18ac1a3894716c2 0x87628286b8834b 0x1a7459482671251)) (q (w 0x2264394872d15fe 0x1f4a11fc6470b62 0x1e2a0dac167036a 0x2d43ea809114f2) (w 0x251c1ad87e08123 0x24418c86450fde 0x1f4c24680b50faa 0xc2c0e4426782ce))) (q (q (w 0x59c3e980e504ce 0x164c11f40918122 0x2d4c601864d048a 0x1f6c274817b0682) (w 0x1e2c0b0862b0f9a 0x1f54048876b0fa2 0x11345cb4161816a 0x1934316854306ae)) (q (w 0x1e2c3f7823f89d2 0x1dac0b087cb030e 0x2d43ea87cd0122 0x81c03940918c8a) (w 0x13d431c82250cc2 0x16d43118b7d0ab6 0x1f7c5a387ab036a 0x2460b387d30122))))))) (q (q (q (q (q (q (w 0x255a05ac48102d5 0x11445341618472 0x1e8c11e404592c2 0x5ae187809082cf) (w 0x1d8205bc0b70ef1 0xddc31841b5808a 0x2bc2bf88a70da6 0x2582004c2a90012)) (q (w 0x56a057c37f197e 0x1f5a033c0670d3e 0x56e17a81cb02ca 0xdc4007828f04c2) (w 0x19320b2c38f0ee2 0x23b40484207934a 0x26cc2208c66847b 0x1e1a133c3471586))) (q (q (w 0x120b2c1650746 0x255c06981530b8a 0x251c48380af182a 0x34e1a982a90c56) (w 0x1a4a0a9c37904c1 0x2c8a135c0ed01e2 0x99a147c37f120e 0xaa4546896106ee)) (q (w 0x1a4539865684cf 0x1a6097812916a6 0xa6614c8195079d 0x217214dc39f0ca1) (w 0x212c175c29b0b26 0xcec5548b0a85fb 0x874381841b06ba 0x62631581891082)))) (q (q (q (w 0x1c8210dc21b0121 0x164c39f80910292 0xb4a0a4c58f0b2e 0x71404842d38c2e) (w 0x36c15b82d4838b 0x5260a48722861f 0x26a18cc1910add 0xe244f1433b8616)) (q (w 0xd8c1858191062a 0xcec10643578632 0xdae342835686bb 0x2440d984e911a9) (w 0xc64237866706ba 0x16ac2b58ce48367 0xdac01c889f0c9e 0x199c19a830b09d2))) (q (q (w 0x6cc1ae831908de 0xc2c0e787a68617 0xc640d98357078a 0x73e15388c28367) (w 0xcec0d9820d1301 0x1de03b80908367 0x6ca106c2b30509 0x81c60a41b381ca)) (q (w 0x85e10b8090840f 0x17e2142c93f0121 0x173c3218b7b08ae 0x109a185c68512fa) (w 0xc66296852f0c1e 0x274406c88ab1709 0xe5c339863d16f6 0xcee34285cf0c3a))))) (q (q (q (q (w 0x1e343b082df0e89 0xb7e1bb82a918fe 0x1d6c02ac0550f35 0xcec40e827d0546) (w 0x1e221abc53910e2 0xb7e1a3878d05be 0xd760ea83ed1261 0x3d41b5cbfb0962)) (q (w 0x8640e9830c8703 0x100c02c8015042a 0x4043f3405997b6 0x22a4169841f064e) (w 0x7b416f86c3061a 0x1645d889310636 0x7e42b9883310da 0x1dec30e84070c2e))) (q (q (w 0x21a42e783570702 0x207429c88710c86 0x243202cc85b0676 0x10ec23989df068e) (w 0x1642df8b5b087a 0xe043bd84070c2a 0x216c29c887106ae 0x173c298871b0a66)) (q (w 0x140419d881d0c3a 0xddc1b98c4a80b3 0x260c4b082e5046e 0x6b4109802903aa) (w 0xd1c22e8313182a 0xafc4c141d38552 0x1644df8ab70f5a 0x1dec0e985cf0c3a)))) (q (q (q (w 0x21c44df8c6f06b6 0x173c419886d106a 0x16419d881d0c3a 0x75460241d3900e) (w 0x3d42c0858307da 0x299c1ae82e685a7 0x3d4169829106e2 0x1e6a16fc61d0b9e)) (q (w 0x6e44b04313869a 0xc3407288788373 0x21a418983ad0372 0x185c148855b06e2) (w 0x173c2b9883310da 0x21c416f877b03f2 0xc4e19d881d00b2 0xb8418681bd039d))) (q (q (w 0x36c1ef41cf92c2 0xc340de88fd118e 0xd1c3c640db8c26 0x1aac627886901b6) (w 0x26fc11a81cf06e2 0x1b7c2c18b8903aa 0xb7c3bd83130b02 0x74c42d853910e2)) (q (w 0x18742e7886d00b2 0x16619d881d100e 0x16602c8a69156d 0x16602c855b19c1) (w 0x1bf406dc4551079 0x74e2ff8997039f 0xebc0a8825f1059 0x4bc09483b3007e)))))) (q (q (q (q (q (w 0x102201fc0cf068a 0x229c02281518052 0x34d4684877a8627 0x3940ba813a864f) (w 0x1fe21abc3010212 0x31dc04380a71236 0x6c0a6816d0a46 0x22c1cc8c730232)) (q (w 0x232c12382508037 0x1084044804f05ee 0x46400a82b30036 0x29a00ac08b18e6) (w 0x120400a824904aa 0x5d40bc87f30116 0x56c1ab8c73064e 0x5e4231401586ae))) (q (q (w 0x54649809102b6 0xd5c15981191446 0x44c2428020802b 0x843dd836c8037) (w 0x228c242883f11d2 0xacc00d82f90c16 0xea432283610037 0x21e0e58330809f)) (q (w 0x191400d8091009e 0x6e0bc80150752 0xbe2027c02f0f31 0x1e940278627023a) (w 0x21e200dc1790036 0x6c348804f1146 0xc9c1d482b302f2 0xd5c0ad801506ae)))) (q (q (q (w 0x244043879e802b 0x164400a817905fe 0x56c00a82ff0122 0xbc402401586ae) (w 0x21e0cf86628037 0x1c84044c5930e45 0x2b8410e8aba814f 0xf8c46880a6829b)) (q (w 0x12e20adc72707ba 0x4742a9416d8a3a 0x836180820c843b 0x1692123c5a10775) (w 0x10741ff42498902 0x956159838684a3 0x8c2029c5d300a5 0x167445f42318b36))) (q (q (w 0xc062cd8afe85f3 0x3282198c3470cfd 0xa5404843578c56 0xa5e14b8090852b) (w 0x2420dec1bd0121 0xa84048429f853e 0xc0e18180908543 0x242184c3090121)) (q (w 0xa3404842a38546 0x1f603e8090851b 0x24203dc07b0121 0x70c048407580ea) (w 0xc1e18380908387 0x24217fc2ff0121 0x79404841e383c6 0x79e0f3809083cb))))) (q (q (q (q (w 0x2420f6c1ed0121 0x70404841eb83d6 0x71e0e380908383 0x242104c2090121) (w 0x7a4048420f841e 0xc36186809083d3 0x242109c2130121 0x86404842118422)) (q (w 0x24610a80908433 0x7320fac1f903e9 0x7142b641cd83f2 0x13744dc88ee83f3) (w 0x1cd40f58c030e7a 0x1cfc4be86230b0e 0x1c8c2d581ad0b1e 0xf841ef82cd0ada))) (q (q (w 0x7e40ad84250856 0x1c8a10ac3e307ba 0x85610a835d8b2e 0x15a42b682530399) (w 0x94e0f58586839b 0x86a1b0c6210071 0x1172099c133026a 0xc941b741358bde)) (q (w 0x1a3c1e883cf064b 0x1bb4010436f833e 0x5ac150836f0e86 0x7042d581350e4a) (w 0xf742b68569035a 0x29c0ad864507c6 0x7d613781f4826b 0x127a09ac35d0269)))) (q (q (q (w 0x4d41ee80e507c2 0x94e3128252826b 0xe3c0f5830305e1 0x22410a872084df) (w 0x251c29287348113 0x128c26e815b06a6 0x4d41ee80e90042 0x155418f8754842b)) (q (w 0x32c40ba81770b1e 0x109c583873f0e7a 0x137427889470e6a 0x128c22580cf06a6) (w 0x1a3c10a80e90042 0x4d43a083dd02b6 0x26ca0bbc0890e76 0x128c06784dd068e))) (q (q (w 0xf740ad80e90042 0x5dc39281350e82 0x1d0433d802081d3 0x3a43a1815b026a) (w 0x3a612181308043 0x5ca033c88d00cd 0x9940e9415b9552 0x5ce17182e7055e)) (q (w 0x100411784530295 0x13ec49d8bcd1802 0x52e31585091826 0xde437e84c302e5) (w 0xd740fc41738c56 0xf741f18021014e 0xfc41998b12814f 0x9c16240498092))))))))) (q (q (q (q (q (q (q (q (w 0x2420bbc0d10256 0x85615181d383d6 0xb16532884310c5 0x7ce0f481f311cd) (w 0x314c14b81c10121 0x165c02b805105c7 0x215c5328863058a 0x47417141f383e6)) (q (w 0x22645a808885c7 0x222019c033041e 0x2e3a044c30700f6 0xcc629820f8b72) (w 0x118420182e3023a 0x165c312855b0b06 0x215c5328863058a 0xa1618182848067))) (q (q (w 0xb16313830717d5 0x33c1a28081007d 0xce0f98032807f 0x5e401f408183d6) (w 0xb8e311894483e7 0x8d218fc3090791 0x862146c297051a 0xf9c2b8435d83d6)) (q (w 0x18543b4436f8b6e 0xe0627b83e70936 0x3d45d185791345 0x1ec49243878c02) (w 0x4fc08680a68717 0x13744a3439197da 0xdc430b8598872b 0x68c07582f105ee)))) (q (q (q (w 0x29a0d1c62503d6 0x6ea1c8c39100ee 0xaac4fe82c30052 0xe6636586d9067e) (w 0x20721cfc5271041 0x40c05343bb8676 0x40405343bd821a 0x70c47f4101820e)) (q (w 0x4340f484d6878b 0x156c0e389a88793 0xf8e1f489cc87c3 0x165447281eb0509) (w 0xae4146428590d2 0xb1618382c50432 0x1d821f2c3e91049 0x117c61b43eb84ca))) (q (q (w 0x3840e182d887db 0x13402889da81c3 0xfc60f5808880a3 0x162415b81c505a9) (w 0xcb410c43ff861a 0x8d2196c2f105ee 0xe8415c82f103c6 0x2b0409e42b993ee)) (q (w 0xa140e38216880f 0xc1c08681030e86 0xa161fb886b03d6 0xc1c4198a3104c1) (w 0x1d0a204c86b03d6 0x83417b8103078a 0x7ac18386250566 0x862106c3f710d6))))) (q (q (q (q (w 0xc1c1428953052a 0x102440e886b03d6 0x14e443883f7041a 0x40c223420d894a) (w 0xa1603b807b014e 0x189418381eb041a 0x8364bd83f710d6 0x30e24884d90185)) (q (w 0x1b4c57480d30f35 0x241c05785970732 0x201c315886d1066 0x129429c8871041a) (w 0x34e42683f70abe 0xc3c3068b8907b9 0xf8418681c503f2 0x171c2cb80e50ab6))) (q (q (w 0x34c0d9881d0dfa 0xfdc435862b109a 0x14e4438820d100e 0x4da069cab7094a) (w 0x6e4630413780fa 0x1141d68a7b16aa 0x6e61bb82a90f8e 0xcec106c3f710d5)) (q (w 0x215214ac0d310e6 0xac477433b8576 0x1b642d1402b805a 0xba619f82e8805b) (w 0xeb625784510959 0x83219dc1030675 0xa1410c43c583d6 0x21cc3108307078a)))) (q (q (q (w 0x1eb4434421981a6 0x21342c7859310d6 0x29a142c0d310e6 0x1dc03d8209061e) (w 0x3940e184068413 0x21c410d81ad1102 0xa5440e84a50a72 0x1c5c1418054878b)) (q (w 0xaa44d1878d01f2 0x1f4104875b068e 0x1c7c4368833078a 0x129429c887103aa) (w 0x542104c295103a 0x1c5c13387d902ae 0x1cdc4d1878d01f2 0xc341a382a91102))) (q (q (w 0xa140ea871f0412 0x21b44198219100e 0x21c414a881d0246 0x2072104c4a50a72) (w 0x14e4438829500aa 0xa8c13e875b094a 0x8c202ac97b0412 0x7ac42142098872)) (q (w 0x1d603a8b428433 0xcaa133c32d042d 0x1cc16642838a12 0x16d45be855b017a) (w 0x78c12a40738c46 0x17e212ac363062a 0x2e82142c5d509fe 0x22405389d907da)))))) (q (q (q (q (q (w 0x842044c07700f6 0x29c22c81e500a2 0xb440738613056a 0xc2419488cb05b2) (w 0x32ba028c2a108de 0xa5c2fd429583ce 0x7142b843158b72 0x147423b80788657)) (q (w 0x25c413440798c3e 0xf42134c5cf04e2 0x84a138c16b033e 0x5ac5e5432d83da) (w 0x7c00e802086c7 0x15d43cf43c58032 0xf121e8c8830efe 0x67c3e280870156))) (q (q (w 0x79403f40878366 0x7400c80a6878b 0x274423a8019803e 0x173c47182a101b2) (w 0x11d42788018803b 0x67c04f87c50aa2 0x198c4f68018803f 0x6660cc809f8cbe)) (q (w 0xee4182838b0721 0x148c00c4305833e 0x67c00f87c50cc6 0x83e0e0820e803f) (w 0x84c01a81ed00fd 0x156c0e281f90436 0x7b60e0856a806b 0x1ec01043918b86)))) (q (q (q (w 0xee615d807780ee 0xb521eec1bd0ff1 0x47c45d43ed8386 0xf7208fc2ff03d2) (w 0x216a1b4c2ff06d2 0x2d8c25943dd80aa 0x19d433b86110826 0x1b3439544078c3e)) (q (w 0x91c44344098376 0x82e260820a8827 0x19e205dc30d0175 0x14c420344098812) (w 0x8c41984407872e 0x10244fe441985d2 0x1064068806b0c5e 0xe6437382871082))) (q (q (w 0x1f642f883af04be 0x2a32035c347030e 0x58a204c7d90a6e 0x102404a41638b5a) (w 0x220401482a90bda 0x27410844098e6e 0xf743bd421185da 0xc1c1f8826685db)) (q (w 0x156c12b81eb0222 0x1dc146835c883b 0x2d5c47581030736 0x173c0f5889d060e) (w 0x14bc23d80188737 0x14745f0860f04d2 0x6220fc8e30d06 0x173c34282cb0632))))) (q (q (q (q (w 0xc6630e8b268597 0x187414a860f14bd 0x173c4e882ca8843 0x1ac2165c2a10d0a) (w 0xa406a83130bc6 0x3560db80098012 0x109e36a8ae90d31 0x231418c828d0459)) (q (w 0x173c30e8525137e 0x23ba116c68311c6 0x66c11a431983fa 0x10a615a89768337) (w 0x7d63d685c103e9 0x91632682450c91 0x2a9a215c1b30ef9 0x10ac40f4441867e))) (q (q (w 0xb2616486dc8857 0xa06140834b0765 0xddc1b983470bb9 0x238c48a80188697) (w 0x22021bbc5cf0d06 0x1b41d343138626 0xc4e1898736874f 0x233c1d9c4f50031)) (q (w 0x111e30f88971122 0x8fa224c35b05e9 0x111c431423f869a 0x1c11f814e8897) (w 0x112c11f879f030e 0x8342248007030e 0x201c33d878e829f 0x112e0e3821a8893)))) (q (q (q (w 0x1c3c7803f0ff9 0x8fe0c0823e807f 0x268c1b881d50b15 0xfec25e80eb114e) (w 0x1136246861f0bb6 0xfe3c78179007d 0x1cda224c4490edd 0x1dc4440823f0012)) (q (w 0x266c32e87908013 0xdc45e386aa88a3 0x29cc4d14453818a 0xa4414a897288ab) (w 0x28222bc5cf0d56 0x15ac26a82f50cf6 0x218c6a985b90382 0x187c523820d088e))) (q (q (w 0x53e0a7812088b3 0x53e0a78685080d 0x1e52203c59300d5 0x114c2a2445b8b26) (w 0x14f440c44538e6e 0x17d421e843b08a6 0x19ec22880190b7e 0x1c22684130012)) (q (w 0xa341ad82cb0ae6 0x29642238a65046e 0x187c4df8235041e 0x2adc0a784210b9e) (w 0x10844df8235041e 0xd6e0a785cf0c3e 0x156c15f81e70335 0x8fc55b419b8f5a))))))) (q (q (q (q (q (q (w 0x66c5328b49163e 0x1c0a782cb06b6 0x53e223848d0c3e 0x4820f6c5b903d9) (w 0x354422c82f500d6 0x111c3328863041a 0x53c16d839d0132 0x151402c406b894a)) (q (w 0x2d24580829106e2 0x7ac3d685830066 0x187c03585cf0596 0x1660a78099088e) (w 0x12343fd88c90979 0x29c07383ec80d7 0xbfc08f806b022e 0x187c0a780590566))) (q (q (w 0x18fc146828480b3 0x107c03c85d50ce2 0x123430f80590d06 0x1ae1a587e280b3) (w 0x1e622388a100b1 0x205a0a7c59700b1 0x41401080e307c6 0x53c3bb84b7177e)) (q (w 0x8602c848d0c3e 0x8433d814f0f2d 0x53c426402180f2 0x1e5a010c021020b) (w 0xa4640c8285847e 0x1e60a78079000e 0x1e452382bf1415 0x8402c861f102e)))) (q (q (q (w 0x1642228a0a80f3 0x86082802100f2 0x8402c841f1415 0x16607181348043) (w 0xbd2010c5310041 0x394197407984ae 0xd1c4e24105891a 0x53e0f58930826b)) (q (w 0x7ac16288b500ed 0x2b8c0c4815a858b 0x5ac0c881708597 0xd2e23c801882e3) (w 0x16842ce86fd0739 0x2460e3809086b7 0x177c112891d0031 0xf8405343ed8d12))) (q (q (w 0x12343118be7083f 0x2e4539812c8843 0x145428d81b08173 0x10ee347809e8363) (w 0x10f619f83510db9 0x1a3c0d0838f079d 0x6663478198879f 0x111627c81b107d9)) (q (w 0xfb627c851f07d9 0x724223c0dd00ed 0xf8a0e4c10b116e 0x67c21d43e381c6) (w 0xb1618382c48877 0xb2226c6230f05 0x13dc00c44518882 0x3020d8c51b0362))))) (q (q (q (q (w 0x1012212c425021e 0x64c35389eb0cbe 0x2660d88098880b 0x86a0d8c34512a1) (w 0x4c208dc2130236 0x114e28688950d46 0x116629b87eb17a5 0x117607a82a9198d)) (q (w 0x118e2ad81eb0b05 0x94a235c6b715a5 0x189418181eb191e 0xc0c0f5821284a7) (w 0x9dc30788e088e7 0x24c413bc583113a 0x192a23bc1eb0746 0x11e631589470c0e))) (q (q (w 0x68a23dc1eb18a5 0xee41334481860e 0xc1c31281eb05ee 0x16606e80588773) (w 0x1f45af83110116 0x344a045c1930546 0xc1c0c98ca7088e 0x1216081807681bb)) (q (w 0x290a247c0a90939 0x9a45f044938b8e 0x126e290826988ea 0x12ea0cec17d0339) (w 0x7a434d449f854e 0xa245c344a3814e 0xaa407a8c0102ee 0x20da256c509069e)))) (q (q (q (w 0xbee28482fb0d5a 0xe82257c3571061 0x12c615285d512e2 0x28a034c17b00d1) (w 0x1c03440ef81de 0x7843df44b385b6 0x1a5c1ac86d30446 0xc7413580ed0dd2)) (q (w 0x3b612082db000e 0x1c36e876108a9 0x29cc36241e185b6 0xc8c28288a7028a) (w 0x1c319822f06fa 0x33c4ab802905b6 0x51615482c30192 0xb6c00380cf00d1))) (q (q (w 0x18141e0848a80d3 0x3ee0dd86c901f6 0x9ba111c62508c5 0xe2414c426b823a) (w 0x9be4b7835f06ce 0x114214cc1450bb9 0x1bfc29b81870fe2 0x2c4c024876d07fa)) (q (w 0xb9406880c904c6 0xaa405180f517aa 0xc8e2778882863b 0x125a027c04f0f49) (w 0x110454686dd005a 0x188c488402d8552 0xa4c1a881e086b3 0xba4164435f982a)))))) (q (q (q (q (q (w 0xd9e017888e8593 0xf063c789010e9d 0x11463cf89010ebd 0x11564058b8f1011) (w 0x1ff20b4c1690585 0x11b4207403f807e 0x1b1c0c6c437031a 0x1ebc4cc8870886f)) (q (w 0x240409780ed030a 0xa4c60a82a900da 0x1d1a076c8ef035a 0x1ed2149c75b00d2) (w 0x26141c484f50696 0xd2e3458195162e 0xcd4150868b08fe 0x122e03487a488db))) (q (q (w 0x3b4149846d10e2 0x1582076c3a9182a 0x9bc51c83b503ce 0xa84345847f0696) (w 0x9be03685d883cf 0x9bc3a781e7007d 0x21604288668697 0xed640280211025)) (q (w 0x4bc3b2805b0429 0x8442f421584de 0x97410f426f910a 0x25a44ae8a7d008a) (w 0x1e7a10fc2a906f2 0x34410825d83e6 0x201a236c8631076 0x3b6076834b8696)))) (q (q (q (w 0x2cac25e8435169d 0x150c0758a730a02 0x61423888c116d6 0x79c149879b00da) (w 0x33c3c7848d0c46 0x1c23680ed01a2 0x2074034879081db 0x87a076c0ed0ffa)) (q (w 0x616003834b064e 0x1e3c13a8125043d 0x164c07681f3030a 0x62076c00708da) (w 0x122c408418584a2 0x2e42076c0ed10e2 0x2df415d825715ca 0x2d24125855b0b6a))) (q (q (w 0x150210fc6230a7a 0x4a420680eb135e 0x12343118187025e 0x8142d9879b1542) (w 0x9ac0198585043e 0x188c24680ed03d6 0x1a43cc403388da 0x8d4054892a80d3)) (q (w 0x118c4c981d10ba2 0xf9c03488050c4a 0x156c2da820f1722 0xcc42d886510ba) (w 0xa32019c46d0b26 0x13245b885fb0c76 0x13e460d8445169a 0x1a617586891512))))) (q (q (q (q (w 0x3b628f86190841 0x2992040c0811021 0xcc034886501da 0xe45be403388da) (w 0x117c4be40ed94ae 0x21745f081298c86 0x3b401086370cfa 0x223c010886481db)) (q (w 0x9bc2c980ed043f 0x2e4401e811481db 0x19a42da8b7d0a02 0x21fc430888710ee) (w 0x3b401985a10b3a 0x7ac3d940338b26 0x28c067804e807b 0x15c23d40ed894a))) (q (q (w 0x118c10c85d10806 0x83c07688110c4a 0xbc53284a50646 0xe12019c5970066) (w 0x141412740578666 0x1d4c57086eb0b96 0x14ec07d40ed8c56 0x255c4a380d10192)) (q (w 0x241c154862b182a 0x10b420b870081f7 0x3241af41158e0e 0xc430281150006) (w 0x3ec19f843d044e 0xaa41cc873101da 0x3b631580af120e 0x3b207dc44f0dd5)))) (q (q (q (w 0x1c2c985750f42 0x3b42ba879a81db 0x16bc61d40ed8066 0x2cac375424b86a2) (w 0x3b4224424f8e66 0x9ac3c840ed8066 0xe740d2879f0f32 0x1ad2128ca7905b6)) (q (w 0xa9c40a854506e2 0x20bc30281eb04d6 0x9441ec83db1076 0x164c11842518c56) (w 0x47423d823704af 0xdd45b089470872 0x20741a3826106f6 0x20cc435885b04d6))) (q (q (w 0xcc31580ed04a2 0x312404f40ed8b2e 0x94629a839f0d1e 0x94405bc0b71035) (w 0x3b4019857502a6 0xbae0cc87fc8527 0x201417583a9007d 0x3b40038293073a)) (q (w 0x9ac1e784508527 0x2dc1cf82a10606 0x95a05bc29301da 0x2d8421c83570486) (w 0xbae1a389470c56 0x83c1f0821d08f5 0x105c25f89788667 0x130c371871d09da)))))))) (q (q (q (q (q (q (q (w 0x7cc1ba833310ba 0x1a44417885f04c2 0x2d844a383570872 0xb6c1ce80b7068e) (w 0x14d4019862b0526 0x63205bc59701da 0x143c28886c700c2 0xa3c34f83fd0092)) (q (w 0x32424189a300ae 0x2f54057886d01a2 0x15d4051890701ea 0xcc224862b01de) (w 0x1442076c007016e 0x241c315828f086e 0x1a3c150896c81df 0x5d40778247153a))) (q (q (w 0x124287806107fa 0x268c02b83711626 0x2bc06880c90906 0x15d405180f517aa) (w 0x12629a862b0c8a 0x4c452180db1129 0x1e3a02bc24305d2 0x137405a40db819e)) (q (w 0x1e3c1a983c1128e 0x36c02b86a30a02 0x12440687fd0d1e 0x2dc019800701da) (w 0x1e7c28481a28093 0x1eca06dc3030f36 0xb6c410881d1382 0x7ac24f88ea81db)))) (q (q (q (w 0xc0c49d886b0f36 0x2f3443640ef871e 0x33c06d41318b3a 0x3b416d80ef00ae) (w 0x12405b80330262 0x7ac65d821281b7 0xa8418183cf08a2 0x164c18040ef8d1e)) (q (w 0xd4c4a38c3b09d6 0x91c1748453102a 0x143c3c8824305b6 0x91c16d80570d46) (w 0x181c220405781de 0x33c3c841758466 0x12406d80ef00ae 0x1262cb80b70066))) (q (q (w 0x91c00381a5100d 0xba417540578752 0x21a41f0838c81b7 0x7ac11b84c318a6) (w 0x694346886b0f46 0x10e41d4824704c2 0x18ac5b08347128e 0x20ca02bc3c300ae)) (q (w 0x36c02b818d97ca 0x120c1f7847880af 0x1f643f881250c06 0xdd4175868d0f46) (w 0xea4123826103e6 0x2d841a389470872 0x8143c940db8c56 0x1c41d862503d6))))) (q (q (q (q (w 0x165c02b853501b6 0x12601980b70092 0x15e41480211035 0x2de139826b10cd) (w 0x15d404280210f4d 0x165c02b80b7076a 0x36e024826f0066 0x151446b824708b5)) (q (w 0xea444085f10472 0x295a092c187068e 0xe8c13b42058042 0x81443385cf029e) (w 0xed431281eb0666 0x21ca102c26f024a 0x814119c85b0042 0x211c0f987a6840b))) (q (q (w 0x814116888b0473 0xcc06d859704de 0xe423940db8092 0x211c442831d1026) (w 0x15d43d342059116 0x81443980ef1026 0x1e7a102c8290542 0x2c92139c86b0cf6)) (q (w 0x14cc29586150ab6 0x28c16f82d3018a 0x53a147c5cf0c3a 0x11dc224414f84ee) (w 0x9cc30e85cf051e 0x9ce06d84a50066 0x208407783d11015 0x19141028273045a)))) (q (q (q (w 0x3be06d80490066 0x3240ec845907ad 0x106c100870501a2 0x17f43a986810193) (w 0x20ec4358187173a 0x7661d48247068e 0x1d4c40980c90429 0x4945ce80390bfa)) (q (w 0xd1c4238873030e 0x3260ec83a9048e 0xea41238125080d 0xa3c23b8806824b) (w 0x32430e85cf024a 0x1294024803303b2 0x972064c0ef01b6 0x91c11c40db9076))) (q (q (w 0x12407780330752 0x91c06480db045a 0x165c01980ef0752 0x12619f81448067) (w 0x3261548b5509e5 0x209a00dc01b1021 0x60c0b440db899e 0x163c01940ef86a2)) (q (w 0x2ca40f787028067 0x62092cb531502 0x13f427a81d50b0a 0x96c1bf88b905c2) (w 0x407e857e828b 0x1b3436a81bb0006 0x18ac057843d0d7e 0x6b45be8c150f0a)))))) (q (q (q (q (q (w 0x1e1c3bf878111de 0x1dbc15487790042 0x2c042c980fd8066 0x1dfc3bc877104d6) (w 0x2df43c241698066 0x23bc4838183835a 0x1dbc0b48b010066 0x1e1c3bf877104d6)) (q (w 0x5a601987790042 0x1ad20c0c1810249 0xd1c0b282c3054e 0x29c24a892a83b3) (w 0xe440e381d1046a 0x1e40ec878516fa 0xa542c980fd03d6 0x188c0b48b010ab6))) (q (q (w 0x1e6019877f0ef2 0xb1c12181830ef9 0x1e41a180330fee 0x843c3877f02d2) (w 0x22e203cc0330ef2 0x16d414a82cd09ea 0x3f631180bd0ab6 0xc430280b10229)) (q (w 0x8d418d86dd044e 0xe6439880b1841e 0xaa403c8781015e 0x156c14a826b0ede) (w 0x3f43c2862b0c46 0x1de401087870efe 0x1dc458085930066 0x241c3c241698066)))) (q (q (q (w 0x1dbc0b48b0101fa 0x1e1c3bf877104d6 0x5a601987790042 0x1d9c1a2818102cd) (w 0x1e0400787bd0ef6 0xcc3bc80210f0e 0x1e60b48079018a 0x5861a181610d5d)) (q (w 0x2d820b3c11d08f5 0x9841bd83750412 0x1e143158347128e 0x5a42c9800f00f2) (w 0xcc3bc80210f0e 0x5840b3876e80f3 0x1e1c0b48079046e 0xcc3bf87790042))) (q (q (w 0x94c664889c80f3 0x7ac1c7835d11d6 0x1dc4150876f11a6 0x129c07d840e82cf) (w 0x9c302857f0952 0x1401880010056 0xaa447782e90dba 0xe643698ae90e62)) (q (w 0x103a018c62b015e 0xb74227802b004a 0x2cc37586dd01ee 0x9631580af045e) (w 0x1d9c19a84eb128d 0xdc434782a1079a 0x305c32c8a431272 0x143c28485cb0ef6))))) (q (q (q (q (w 0xe643988031004a 0x3c3158593015e 0x1dc43d487850f02 0xcc3bf84a502ce) (w 0x1b5c1dd402580f2 0x22cc00e8467049a 0x1a1406c83970be6 0x1ea43c285cf0616)) (q (w 0x1dfc25287710542 0x92059c0790066 0x59c0598787120e 0x1ea43c284a50efe) (w 0x107a012c03300f2 0x11ec3be81190226 0x10e412b82370496 0x30ec1ab876f06ea))) (q (q (w 0x3c0a98261128e 0x1ea43c283470efe 0x2ce03c80250066 0x3c004822d0ef5) (w 0x1ea43c2877f0f02 0x1e1c03c80250752 0x53a004c0330166 0x173c30e81eb02ca)) (q (w 0x317c094845681b3 0x240db82370efa 0x187406c876f1102 0x1e1401280b30f0e) (w 0x1dfc03c84a50f52 0xeca004c58f0066 0x12c40fa402589fa 0x1a0c32184750f72)))) (q (q (q (w 0x262cb80088067 0x401380ff0255 0xb1c16181bb055a 0xcf41614001819e) (w 0x6d44b440278556 0x8442e407986f2 0x9ac40140b390fa 0x2442840d99032)) (q (w 0x33c01381e081ef 0x2c7c289806300ba 0xaa40a281e70eae 0x206442b80d901fa) (w 0x1e5a013c0f70012 0x20ac013805d83e6 0x9e00488530012 0x2407bc02110b1))) (q (q (w 0x244254027804e 0x8c1914027804e 0x2401384a50047 0x23bc1208c14804f) (w 0x3fe067879e81f7 0x3ee004836501f5 0x3ec110805d01b1 0x2401388511056)) (q (w 0x3ee0048856804f 0x9e00480270045 0x3fc47781ff035d 0x1c252887f04de) (w 0x6b45be40ff85b6 0x1bdc477884f0227 0x2401380ff06ca 0x9c0378802804f))))))) (q (q (q (q (q (w 0xe7402e406f8012 0x2064004882b094a 0x215c013800900de 0x8e00480230012) (w 0x3d44d183190f85 0x61c1a78066804f 0x3440c40678a12 0x3600480230ae6)) (q (w 0x322037c6db0739 0x9d40b083af066e 0xb6c003835b06f2 0x61c05f88d70f4e) (w 0x17205fc021094a 0x2fc037882b0012 0x360048023001a 0x3600680090cd5))) (q (q (w 0x342b983ed0419 0xbc14d405d8046 0x163402e85390b9a 0x3607d8023001a) (w 0xb2453980411345 0x305421e82e903c2 0x24221800c8047 0x17617480e88083)) (q (w 0x142416e8b6f0691 0x2fe07b884a80df 0x3263d380210f31 0x106c21e84df128d) (w 0x174068870f0d32 0xd3c44a8401095a 0x4c449d8509034a 0x18ac1418be50b92)))) (q (q (q (w 0x13942f040d18a6a 0x18ac057802281d3 0x1b44000402381de 0x16c4394872f0d76) (w 0x212c06c88508003 0x216c1c9881a81b3 0x12c08a860481ef 0x1b7411380030e72)) (q (w 0x2bc01187af0dc6 0x3bc315882b0552 0x3406c80bf05d2 0x94442540038012) (w 0x33c0048041109a 0x163400040038006 0x8ac4a38c3b09d6 0x63cb80ef06a6))) (q (q (w 0x2fa011c1991031 0x2400183650002 0x20c4014001801a 0x12e42680039032) (w 0x10400483650146 0x5dc23540838002 0xe1c5cd890706fa 0xaa40d48bd501ea)) (q (w 0xc1fb40a38c56 0x117460a40a38146 0x10440ba40d981de 0x1bbc38e838309da) (w 0x82c06c87510e1e 0x268c0ef81dd005a 0x3d41c3857502ee 0x12c15481a917aa))))) (q (q (w 0x2400080830146 0x244298041001a 0x2084293881a8003 0x12ac07983f8805b) (w 0x105c28684870906 0x4bc02d81d28097 0xfc13e883b035a 0x273c0f9886f02f2)) (w 0x91c1e18797019e 0x3f8752 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,684582331289501721),(1,123699890487350),(2,1182075622925584638699248678375628351238979588),(3,1491011),(4,10201145397),(5,4685909894469454929945),(6,83571205644313),(7,548888),(8,1108009218089869462),(9,19949194611137382822494212),(10,100609676443681),(11,1040457422702567571),(12,14631420108),(13,117659959001142),(14,9445881510652963987496),(15,140752589430937),(16,2089175),(17,123709487120448),(18,16980353230),(19,3209981195944777162772),(21,37936842579973),(22,1013415476120436800),(23,2072663),(24,11602063187185623337068644525262018556590576435220),(25,9408879935014976536617),(26,571997515942213160755727335464),(27,13221855373),(28,17047003262),(29,887310291930628229),(30,8523219990611120283688),(31,2576175535504401946846805967044633),(32,83569393704985),(33,47832446869511),(34,34088551882759),(35,30226355516597670351446041),(36,38388006895664506824204313),(37,98532140231004195574579225),(39,14362312732),(40,77380587476217597977329704),(41,1040435979339817095),(42,123155570753623),(43,105561572687936),(44,10268876934),(46,2576175536712479175695600542138388),(47,12885745728),(51,2576128492271751800856475567726617),(52,1139534406554820648),(53,37782842865465004040462361),(55,38388006895679901597376533),(57,1139537714687434804),(58,6493974569610130808872),(59,689131016530862120),(60,21103644621062941758269228964055973928),(61,84121834528808),(62,84122371432488),(64,1135034108012314664),(66,117656200593472),(67,1153061707440464025),(68,8486470648441861120040),(69,557131052833066601951359574056),(72,8449401510561984847912),(73,123708950913159),(74,232759023551595153349777989636),(75,8522967772538641825847),(76,8449622215536330334361),(77,123708011642932),(78,12819341489),(79,140752589611168),(80,1884188),(82,215423631761240198142985674756),(83,9798992004),(84,14161658060),(85,1153061707440578720),(87,572024226576769071),(88,2243746347468994211201097287924587828650577646783155208213),(89,125352782102614),(90,1153045214564941969),(91,8523265057395665715240),(92,982946456524017838555373125636),(93,8449572640197643239464),(94,127008962699471),(95,8456421448),(96,1108003719927685270),(97,628949711360424896934249136275),(100,8456421404),(101,37782510923150869070675997),(104,38388006922706997456838681),(105,1008890437694128215),(106,144296673280108484984461724082789865947157),(107,117660697682006),(109,117660630089792),(110,1013410531740393512),(111,10000425012),(112,6936804518167793008680),(114,10268876852),(115,10000310324),(116,123315045764145496264917058),(118,554655172791272209566497505320),(119,68723033874452),(123,963823102587306024),(126,9335092958719467069480),(128,10268893316),(130,118211258556468),(137,139103724937253),(141,69520023849412203543560232),(143,968374534258720808),(144,15436611648),(146,1002769819127077420071471284253),(147,65965089389670053909351535265074847765),(152,1008876143908839511),(153,6493992592805605842984),(154,105561505374261),(155,55616491349509745386070056),(161,571992890495352854),(163,8522967767039405907993),(164,869275001425002548),(165,2576175536713881281385732613005337),(166,1416267481563032150045984118791972550156320800),(168,1365185175439756402694),(169,38388006918186353922859061),(173,314473646126955815360006520848),(174,391835709247488007),(175,292768064666312729),(176,571992890495377453),(177,4612140932572455116853),(178,860288144343277592),(181,106115288473640),(182,1148541615004549206),(183,12214255657),(184,139101174177832),(185,38388006918205595376345110),(191,563003286043729937),(194,127008962724046),(196,314474552821496182661750202385),(198,123153825849411),(199,2150098845719558013830939430526982),(204,15101255873),(205,77078097838974297084166184),(206,4686035980413466550289),(209,69822255308792517060386856),(211,15436529718),(213,127008962617540),(215,2576128482901396048662391750434841),(216,4685909879623900373021),(217,12953264180),(220,262469584900340221157644345391),(222,95118829191208),(223,311992928795593608199726792726),(224,125905692565544),(225,90718635196456),(226,125905154768936),(228,7932969247588527546408),(229,127008962437172),(230,8449626707035758698537),(231,2576168107864461350941290377101356),(235,123709756670112),(237,807160482324201356930176049158),(241,100617059360808),(242,96218475716648),(244,100616522227752),(245,127005875298344),(246,125909249400872),(248,262463237633904823839481896966),(252,1031448572635545640),(253,125906430500916),(257,15302574166),(259,7748195527985669267509),(262,15436873824),(263,127008962355240),(264,472950223541218124266982146088),(265,828759099600830504),(267,828753601908244520),(268,1040457421293019176),(269,828759099466383400),(270,100615448461398),(271,138546921832534),(273,1071983720276615208),(274,17181941979),(276,563003285104205849),(277,562980193548083220),(278,140203236532264),(279,69825297080375),(280,4021840609816753848364),(281,123153758814294),(282,12483674284),(286,1031427681042202664),(287,563003284164976669),(290,68727664771117),(292,1013416028762390664),(295,8032148676692188641883245681147970),(298,9076667382909312073768),(299,4021732521776429514796),(300,14765154356),(304,38388006918186353922916405),(307,74355727132368820700774440),(308,9445881510652964225231),(310,572025878662938677),(311,126452293746774),(312,77379554359467530467352616),(316,1108003719121936531),(317,123709756219444),(319,571992889958408224),(320,562985690569449504),(322,563003284567638081),(324,53332421566486),(325,17047535742),(326,12483698728),(328,864759854442020930),(330,1108012517094187048),(331,11879686184),(332,21104029996758602934634219489259233305),(333,1139536614907363414),(334,81922609283096),(335,106114751537192),(336,12953460776),(337,11879456808),(338,140202833731774),(344,9076816011044274528403),(345,12282388532),(346,12550823988),(347,12013690932),(348,9408668240540165390376),(350,963839046244343894),(351,127008962355252),(354,8523364136589279535144),(356,170158797070188605132299327490936994332676),(357,1416267481563032150041148046574120163411820576),(359,869295895434543257),(360,846777896962129972),(362,828760198978109492),(363,846774597487591476),(364,846777896022474804),(366,69827377619015),(367,9408879931157423513625),(369,127008492937366),(374,123159664394264),(375,1148524020200898612),(376,855785096552431766),(378,15436283928),(380,33551455035463848864268334),(381,38387195238940656766492694),(382,139103322161238),(383,101717106917416),(384,32946918338680239438708780),(386,1013416031312617512),(387,101717107744808),(388,106115287646248),(389,1148544913942167745),(390,101715093651496),(391,828752501658509364),(392,475423987114025727992062418997),(393,37781330218940160975011864),(394,1153047412648288296),(395,9408969986663806828596),(399,77378373754336014173110312),(400,562985691710201881),(401,126458199507046),(402,1135012122142801973),(403,123155503390753),(404,103365100068916),(405,1062975419294580776),(406,8523224521153279221800),(407,14094540948),(408,563009331411722260),(413,1148524020133732499),(416,68725651234845),(427,572025876515356719),(428,135804115271734),(429,69826169716801),(430,8523224525002375233576),(432,135801968304254),(433,77379554359468629978980392),(434,39585975574549),(435,139646433460311),(436,1139511322648936488),(437,77077543819580861120192534),(439,15369609380),(443,1148544913942257870),(448,15369773261),(452,12953575596),(453,8301904129062719234088),(457,1013427576855248936),(458,121504558719036),(460,973058653721331985961728704552),(461,9408879909721375940648),(462,7181353014),(464,140200551833772),(466,1031425481684066356),(467,1480779323962796200058800211902473),(470,47834259382294),(474,100064014549046),(475,7084373967159050666048),(476,8523220004908327936040),(478,100615582834820),(479,7932789082711437377590),(482,52896666505286962776145960),(484,9408708772935536533544),(485,119988322814683599352291349),(489,125909182554260),(490,120960708714548),(494,123159664861280),(495,109411205955716),(496,127008962027560),(497,125908511039621),(498,1031442522436575284),(501,274854729018971232707811794950),(502,16980386007),(504,69823399006939383589814312),(506,14362001449),(508,12027736546106405347334),(511,689132116713570344),(512,563017030140936269),(513,117661570228358),(514,9445768917363275260057),(516,170158797759894528896326586402374418661400),(521,138551350878261),(522,846777896961876020),(524,309515235771033296773925142548),(526,74357461333504272507281448),(529,140202833838225),(530,74356870952121120821756036),(531,982955222011022847953982242820),(532,9076816018191838306356),(533,1026875694917255192),(535,8302025738899525206166),(536,20771337609746077662833545067477958688),(541,123709488111769),(542,14610384314609596538926),(543,1108007568822427783),(544,68725651234869),(545,563003284567531545),(546,139103590686935),(547,689132665798303784),(549,8449437544856561950760),(550,127008694263961),(554,8707682948089889194038),(555,77078097838970447452274728),(562,1035946124077375622),(564,14362140758),(567,139101174472756),(574,123709890871368),(576,69822218280196380820168744),(578,6752197464743005823016),(583,120960105152660),(585,131400163369022),(589,1153061707843379407),(592,1135024766794563636),(593,7121271975398436012072),(599,172884213733369724469429574436891945762822),(601,314468810091703520808474451988),(609,563017030409134125),(610,562985690569318417),(611,8522967767039607234585),(617,125908846583941),(621,138546787024920),(659,1040455223410688064),(660,135254628819094),(670,8523377660035162775616),(684,968382234062151812),(686,15436906723),(689,4612172455020597837846),(690,1040455773166649551),(702,17593863946245),(708,15302025268),(719,7181320242),(723,828752501322186803),(724,571987392802971689),(736,140203236565127),(740,572024229798355023),(742,139103523487844),(753,14352044306644888641580),(754,292764215503224854),(755,2150098845719594947859730302967830),(763,936860884424458385),(766,436896997912944672),(774,1112490274037334068),(794,572017630178107414),(801,1148544913942167758),(810,436900845800628241),(811,8032148671856153204924616953561117),(813,10200883224),(817,140752589643936),(819,138548733771828),(821,16980295752),(822,563017027993190445),(840,15101255863),(842,391843405828792327),(843,1769950938648330244),(844,1787965337157812228),(846,1751958533056086060),(847,1823994134176776196),(848,4516073786916184632641059841157147779404234784),(850,178283314408939000453610389508),(852,1040449725516685447),(857,3252501),(862,125357210992681),(867,3318049),(871,855785096552194183),(874,3252519),(878,1783483730447679532),(880,1819512527466643500),(881,1842030525603495980),(886,563009333559205917),(893,3252551),(894,572024230267854903),(897,14942340130748496445506),(898,14610298737421724516418),(901,1148524020133584948),(902,262470492148165809933201719312),(904,824242854582845526),(905,67074706038837),(906,3210026233039757189140),(911,47832447107091),(923,562985691240636436),(932,4095641094161963606038),(934,562985691509088288),(937,563003284903239712),(942,77379665039929768600305680),(954,48854727042712330370368120658547875844),(977,14905541226988472623148),(984,1008859097451700277),(987,47833453633555),(992,572017629976780822),(993,391843405828882440),(999,8449491560009442959410),(1006,55617340012335922936791142),(1010,4686035980413466746921),(1012,138542827675701),(1020,846777897297674292),(1021,9076626847211917049908),(1023,59927746158624),(1031,9408663727593414115380),(1035,1867817),(1042,118210654576692),(1052,887309742174822532),(1054,4095636594410358423596),(1058,423386197420032007),(1073,16913318012),(1084,76169411045734638318420020),(1088,562985691240636452),(1092,139100905914420),(1094,391835709717291015),(1097,9076626847213594787892),(1098,69827377741886),(1101,1022420481855488052),(1103,1022418281489924148),(1104,16912449577),(1106,120960373006388),(1107,34088551882774),(1110,1040449725516660871),(1111,572025878461554743),(1118,238718270792998917),(1129,833201119059836952),(1141,8523251547150365376678),(1143,30240126828564),(1144,130300651741244),(1145,103366442246196),(1146,125909249400884),(1147,1153060608666992819),(1151,100616321048628),(1155,572025875844210733),(1156,9445881489759491457177),(1159,8707800048278948495422),(1161,84122774044726),(1163,125908712800453),(1164,833250047327371304),(1181,572025878663061551),(1184,563017030140600349),(1185,2576128490155799620174094440783916),(1187,69827377725500),(1188,571992890495352870),(1191,391851654649405462),(1195,32989040255012),(1198,571992890495336480),(1204,571992890495377446),(1209,140204578291884),(1214,140203236565190),(1221,9224480046622017282195),(1230,7121298999747529801873),(1233,30240126844950),(1246,1126035161940942995),(1255,562985690770677785),(1262,79167588868105),(1283,125357211066432),(1284,15435628585),(1285,1884201),(1288,1108012517093875847),(1313,69827377872958),(1314,1135007166018068534),(1316,138543297470525),(1323,17047519358),(1324,15302311990),(1330,16913301628),(1331,391851654649405465),(1337,14647012062339038109700),(1338,7121289990348714803263),(1340,572025878662783005),(1341,47832917008403),(1344,572010485097168925),(1352,125359358738505),(1354,69822679752751),(1358,16912310332),(1371,15302656096),(1386,8523702366),(1388,69825297129531),(1390,141295700901952),(1392,572024229395554336),(1393,572025876515348512),(1400,328778717394550801),(1402,572024229395554366),(1408,15302066200),(1417,252559716987521837668862312452),(1420,125358419640452),(1423,1867804),(1444,15302393920),(1448,1035911484024823841),(1449,436891499951816733),(1450,463906499438460975),(1455,8301827550826086908040),(1456,563017030878896181),(1458,8301980702354099962007),(1469,140203236270257),(1470,139103724937380),(1472,125909249106053),(1476,1108016365720846471),(1479,129757876101284),(1480,129757876101316),(1483,563003286044024861),(1484,14765711556),(1487,563000535318634528),(1489,391858252256043033),(1501,436884899660742676),(1510,572025879535558743),(1513,119687567288493311217205314),(1537,69827377856604),(1542,139103590695076),(1545,4686035998007800373303),(1546,32989040254996),(1551,4685909891719199383577),(1554,14905446628856175190060),(1557,436884902143983641),(1562,981897982156128310),(1565,69827377856572),(1570,572010485164728400),(1583,17114325164),(1584,16616688747296235092697038377055305734),(1587,563000534983155748),(1593,12819292332),(1599,454899300049502253),(1624,391843406298685460),(1633,1143998428126150782),(1638,824242854582845512),(1641,864775251229179968),(1660,12885426217),(1673,828762947488784520),(1685,328798508603834385),(1687,292749920375586836),(1693,1022421581367271574),(1705,1884388),(1709,314473645979557527896218501152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20e3d3822d0f3d 0x2134428822d10b1 0x340208001007e 0x1634023403f8012) (w 0x4004803f0f2e 0x11e0048364807f 0x212c3488c151005 0x11c004803f068e)) (q (w 0x24426800d0002 0x1a4440140018082 0xfe425885300d6 0x401f80231095) (w 0x10f201fc009001a 0x7f40d74041824e 0x12402040478592 0x11c47740418532))) (q (q (w 0x241c2d4862b0e26 0x2132023c2a9117a 0x10402340498886 0x122020c5a9120e) (w 0xfe0068009007e 0x1062023c347095d 0x3bc023406b81de 0x214c013800302ba)) (q (w 0x401f83651056 0x12a001c009001a 0x100412782f90df6 0x2f3428480d100de) (w 0x225402e862b1276 0x24ec28480670082 0xc098818d109a 0x40068009007e)))) (q (q (q (w 0x9e2ca80008007 0x9c42780331411 0x1294000800910b2 0x122000c003007e) (w 0x1ddc000800d0012 0xb1410140018012 0x100a001cd530002 0x107423083b9021a)) (q (w 0x431282230432 0x189c00880988013 0x24435885f0222 0x2192001c0010006) (w 0x2d7a004c3dd05fa 0x1134000400d8546 0x466a98ab70406 0xb040d688f1171d))) (q (q (w 0x9c2013c2a9068e 0xa843478363064a 0x5b4134403f8002 0x219c32186830702) (w 0x83c01f881b004e 0xf7414d88050012 0x2600180110002 0x16405383d30561)) (q (w 0x83c24682350d52 0x156c14a80bd07c2 0x1e6a013c0010c46 0x156c14a80b10456) (w 0xe6439882a90c46 0x241c2af862b015e 0x9c403886d0466 0x10600180090022))))) (q (q (q (q (w 0x20740d687b112ad 0x201c43880fd16fa 0xc0048041004e 0xd1c10340098022) (w 0x10ec41040278c56 0x9e000848d004e 0x202c01384451105 0x24435826f10be)) (q (w 0x7a001c0030022 0x20e41dc40098d1e 0x37452c40118002 0xc00080550002) (w 0x48c0078152803f 0xc0178a650002 0x40048b48804f 0x7c0008055004e))) (q (q (w 0x1dc10b401f8006 0xe6c1dc80390206 0x9e000830703d6 0x15400f822d14ad) (w 0x21a00fc0030002 0x2a45b240418d0e 0xee400885d10356 0x41f082230432)) (q (w 0xf9c062848e8023 0x244c5c8806b085e 0x2d842d584390326 0x98426e837106f6) (w 0x6c3158347128e 0x157c2528123001e 0x1fa463040478002 0xaa41bc804514f6)))) (q (q (q (w 0x48c0078011008e 0xc017855f00aa 0x11e00f83e10002 0x1dc2488135040d) (w 0x334c01880c50272 0x206431589070326 0xfc3fe8823104e 0x48c007820f0022)) (q (w 0x7c1f0802f0abe 0x11c000800300aa 0x1a0c24d83768023 0x4e424880768063) (w 0x13740c98cc3093a 0x16ac198864f018a 0xd9c01c8347171e 0x7c00083e10062))) (q (q (w 0x44000800300aa 0xc401f88288073 0x111c09f403f841e 0xfa023c0010276) (w 0x15401780110072 0x4600f80030002 0x400180dd00a9 0xe60088d52803f)) (q (w 0x18bc0be8b9f0009 0x1274103879f09ba 0x1dc3af80ad0922 0x64c08081390622) (w 0x1f3c01480c507d2 0xaa444081b90e6e 0xe42af801f1016 0x48c00783a9068e)))))) (q (q (q (q (q (w 0x1294008832310fe 0x16000800300aa 0x7e1c58101008d 0x14410819f02d6) (w 0x400180550022 0x201408483b8800b 0xfc409e40118002 0x16452c83070222)) (q (w 0x4008848d0d52 0x5c1978c348073 0x1aa420e83bf00b2 0x4424683590aca) (w 0x401c83e10ab6 0x12444c540118ae6 0x83c1ef823512e6 0x18744be85c1052a))) (q (q (w 0x156c1f080271026 0x6c53c878e8073 0x142528039007a 0x296401cc0110ae6) (w 0x120452c403d804e 0x401c803d0a12 0x460088573000a 0x409180cb0811)) (q (w 0x117c62f84568073 0x18744be8643041e 0x157c01c888f007b 0x142098011094a) (w 0xfe1d4802f0ae6 0x32c39b80d50071 0x1400081231102 0x104c01f8a650073)))) (q (q (q (w 0x441d48573005e 0x12601e8866807f 0x48c007823f0191 0x15cc002803f0002) (w 0xaa408982c08097 0x1741a280c880bb 0xfc025821f0022 0x1762c980b28097)) (q (w 0xfe01f80bf0096 0x48c16081510585 0xb8c027404b8002 0x1e4132866f0a02) (w 0x1141ad804b066e 0x3ac0d881611292 0xaa42b98005114e 0x98401f801106f2))) (q (q (w 0x15cc0008123001e 0x25c008803f06f2 0x15cc002803f06f2 0x5c402b40118022) (w 0x17201fc0010022 0x319c2d581ad171e 0x1427483530dda 0x2fc01f821f0ae6)) (q (w 0xa7c10d403f8192 0x2422022c16b00fa 0x5ac4478add16f6 0xbc0088001104e) (w 0x1b543ba404f807e 0x3e4025405d8d66 0x48c04a404b8552 0xb0c16080290002))))) (q (q (q (q (w 0x139422040678552 0x98c0338bd30706 0x1bc402588a71346 0xb0c54e802900ba) (w 0x4091800f0582 0xa600280cb0552 0x20a4252803d1691 0x11a025c011007e)) (q (w 0xaa40c881bf01d6 0xfc017802906a2 0x5ac02785730022 0x32c3d080010096) (w 0x15cc002803f009e 0x204c1858a588053 0xa402584a5004e 0xed405b8056804f))) (q (q (w 0x9e0088029004e 0x311420782dd01d1 0x10c40c5847100ca 0x1b8c0008123001e) (w 0x2b5449d86e10d8e 0xac284822f120e 0x19c21e84271032 0x3c41380cb1276)) (q (w 0x211401780010246 0x142848ad50552 0xcd415083c68053 0x2254033819106e2) (w 0x40b585090196 0xa8453a80968057 0x5ac2848067066a 0xa400080050322)))) (q (q (q (w 0xfe2b98011004e 0x25c0d6837f03e1 0x4091800f008a 0x142456a82a9108a) (w 0x19543b18573000a 0x215c2b980050a12 0x44014802b007e 0xbc2b98005004e)) (q (w 0xf841db83b88053 0x443fe80011692 0xa43c7403f8052 0xee4242835c808b) (w 0xa446982a1008a 0xfc00081230022 0x15cc002802714f2 0xa601780290102))) (q (q (w 0x42c06085290a79 0x206c24686231032 0x4601480110002 0x5ac01481c90f31) (w 0x144a080010022 0x9e013862b0ae6 0xfe000817110c9 0xfc000816b0391)) (q (w 0x4601480270022 0x9e00880391041 0x1b8c38180e902c5 0xdcc61285070a06) (w 0x31fc1a3831300ce 0x48c0078b550812 0x48406582a90002 0xbc20980270022))))))) (q (q (q (q (q (q (w 0x9e017801110c6 0x1a0c055847d0aa1 0x163c42c81930a4a 0x9c1ee8001000a) (w 0x32c3cf40278002 0xbc2c780111106 0x4443180cb0f2e 0x1041454029805e)) (q (w 0xa41ee80110002 0x2fa013c001004e 0x9c014c26f0b1e 0x121402340278022) (w 0x48201cc0011a26 0x8fc3cf403f8022 0x4091800f000a 0x8fc05040418022))) (q (q (w 0x440008123001e 0x34ec0f64045807e 0x11f42698ccd0572 0x123a023c307054a) (w 0xdbc099854708ea 0xe840e08297062a 0x1a0c1838039008e 0x354c0d3858f0516)) (q (w 0xfc020804507ba 0x218c01380110002 0x69a01cc02f0022 0x9e01380458022) (w 0xcec03b844b014d 0x354c14582a10792 0xe40b58011004e 0x9e00880290002)))) (q (q (q (w 0x440908c13034d 0x7dc0484029804e 0xa8c0808107011a 0x1d5c03e808b001a) (w 0x354c2c78797033a 0x1402f80110002 0x401483dd034e 0x4443180270022)) (q (w 0xac0d34005805e 0x67c00f400d8022 0x5ac013800d07ba 0x444318001000a) (w 0x1044104005805e 0x163c148400d8022 0x7e0008123001e 0x3400f80dd07b9))) (q (q (w 0x1d7a006c001000a 0x7a40bf8059026e 0x42416781910f3e 0x142400083070022) (w 0x16409b8756803f 0x6443cb81e902fe 0x41838109059e 0xf7400f858f0a12)) (q (w 0x14013800d060a 0x4401788630002 0x44234885e800b 0x54c4104005800a) (w 0x4091800f1016 0x7e1128404801b 0x9e0d880110141 0x215c4268689003d))))) (q (q (q (q (w 0x401380030b1e 0x11400284a50022 0x15dc5214003807e 0x444b4800d06f2) (w 0x48400881a70006 0x84008828b0022 0x7240024003800a 0xe001800102d6)) (q (w 0x119404481e904cd 0x44431383070022 0xe00280010006 0xc24688ad1415) (w 0x245a002c001021e 0xf8c05381cd002e 0x2f42ad8001000a 0x160018a0b102e))) (q (q (w 0x3600185970cd6 0x165c006826d10ad 0xc2c14840118006 0x3c505801110b2) (w 0x165c0068857000a 0x205c00081230006 0x2440c40118006 0x282c01988590fca)) (q (w 0xc2cb800d10ae 0x4002801107ba 0x30a004c003102e 0x28445c080a70576) (w 0x156c019800d0272 0x200c0848a0b0c4a 0xc2cb81930012 0x4002801107ba)))) (q (q (q (w 0x75c2f48662801b 0x7340498b89122e 0x64c00680e300b2 0xf74505855b0c4a) (w 0x244018011000a 0x205c00185970002 0x183421240018006 0x3940e2830d07fe)) (q (w 0xe00083e5091a 0x1aa41fd8279014d 0x282c00140058c46 0x199c1ea8025000a) (w 0x26000848d07ca 0xbc33585970175 0x2600080090cce 0x245c11a80010851))) (q (q (w 0xafc05e829503f2 0x3600086230ab6 0x215c2cb886510c6 0x6c0e588628023) (w 0x243c28c1f003f 0x960008011094a 0xf840cd849107bd 0x42e0897d0c3a)) (q (w 0x163c1918597004f 0x944478011094a 0x51c191402590ae 0xde425288570b1e) (w 0xa600487850022 0x94438803110c5 0x129400f8029111e 0x128200fc0010022)))))) (q (q (q (q (q (w 0x4400f8827094a 0x1a2c02840118002 0x198424c82d6803f 0xc9c1d740258002) (w 0x34222812106f2 0x185c012846f066a 0x16d41958c0d0c1e 0x341458001038a)) (q (w 0x2600880090042 0x417f85591125 0xfa40128889034e 0xcac304860f0c2e) (w 0x7142da800d181a 0x2600880090002 0xc8a012c0110cd6 0x240e28b7d0b1e))) (q (q (w 0x2600080250022 0x44505800100e5 0x165c00440258012 0x2601280110cd6) (w 0x10fa008c001003d 0xc3c00c80a70996 0xc1ea83e50c1a 0xbd4001c0e5061a)) (q (w 0x7e0e2800d06de 0x9600080bb0ef1 0xe00081c50005 0x7e000801f0049) (w 0xe00081050005 0x46c10d81a10789 0x1a3c04f81fb0426 0xc0e2800d0542)))) (q (q (q (w 0xdb2001c0010612 0xb5415a800111ea 0xc34012c89f05b2 0x714004864501ca) (w 0x1d9a015c0010053 0x2e3c2d58c3b069a 0x7143bb858f0efe 0xac3b880010012)) (q (w 0x16ac44d856a8057 0x13a44a38c03066a 0x404d40398002 0x1d9c01c82ed007f) (w 0x129401581b30612 0x400481c5003e 0x5c0028916803f 0x209424686a9014e))) (q (q (w 0xfd4505800107ca 0x304c0044005803e 0xe542a7401799f2 0x165c52481930a46) (w 0x9ec00c864508ea 0x400480e507a6 0x1467c801701a6 0x1600f865b003e)) (q (w 0x5e00081b30cb5 0x6629185190309 0x1600f80170009 0x5e00081b30051) (w 0xa1200fc597017d 0x2064014c2db000e 0x165c00080090366 0xcc505402b802e))))) (q (q (q (q (w 0x165c00f84a510b2 0x1400f802b00aa 0xf417a4017802e 0x5c00287870042) (w 0x165c00b8776800b 0x6542fb4005800a 0x794114807f08ce 0x84c08d821b0f2e)) (q (w 0x2418482a103f6 0x40e2836f0246 0x61c33682ca802f 0x5c40c83791856) (w 0x3431588510b92 0x212c05f8853109a 0xae00482db000e 0xce15b80df05a9))) (q (q (w 0x300a01cc00d10d5 0xf65c785ab057a 0x19b457a82cb1855 0xb6c0038379030e) (w 0x91437040418c56 0x96c27481250682 0xa8408d80a116a2 0x21fc02081210612)) (q (w 0x48c16d8007001a 0x163c004862b038a 0xe62c780390002 0xe442d803d10bd) (w 0xac00481c50b1e 0x12201cc001000a 0xe42c7826f001a 0x52a015c0050056)))) (q (q (q (w 0x3d416d800705f6 0xcd44ce80348073 0xe2461d83090542 0x131c10785ab103a) (w 0x21342c7886b171e 0x71409181310072 0x2201ac0010012 0x5a014c8190052)) (q (w 0xb6c01488590616 0x140158035094a 0x12242cf8704802f 0x1840528013084e) (w 0x1d4c2fe812d0afa 0x163c0c3823f1776 0x3d414482db000e 0x9c09040138002))) (q (q (w 0x2401a80131052 0xb9406285a68027 0x84c02d81d50f86 0x3d40e282a10436) (w 0x4c014c0010612 0x4e002802b002e 0x4c43980270419 0x4e0158005006a)) (q (w 0x5e3cb8a4902bd 0x2432280bf06f2 0x212c0018818804f 0x282013c2db004e) (w 0x29a006c799001a 0x229401b819700ea 0x845cc876504b2 0x1d62015c001091a)))))))) (q (q (q (q (q (q (q (w 0x137401588670846 0xae11b84c5173e 0xa1c57883cb1a55 0xac2f186dd0dca) (w 0x9f412f837906e6 0x5e44e78a9d02be 0x1c322800d069a 0x36004802705b6)) (q (w 0x3407b85270241 0x3600280130a6a 0xb6c00680030725 0x131435240038026) (w 0x31c34a869f0dc2 0x4b42be874d0bca 0x20643cb81791a5e 0xb6c003802910a6))) (q (q (w 0xfaa006c00901ea 0xb9c2ce82af07e6 0x1bf40a1894f0cda 0x3d4315858f06f2) (w 0x102c3ff8562804f 0x31c09685e5074e 0x1c541a68179139e 0x3d416d80070106)) (q (w 0x2400680270b1e 0xa340298234804f 0x32c40ac87908057 0xac15a82d7018a) (w 0x30ec19a8329014e 0x51c2d583711806 0x20845c783e1041e 0x40e280090b1e)))) (q (q (q (w 0x20a401881208057 0x3401480270056 0xe00980050006 0x22ba006c0010065) (w 0x18ac13f8ae3039e 0x282c2b98281003e 0x5e43cb40138012 0xc0098597003f)) (q (w 0xeb40ed4013800a 0x1a64244871f0f6e 0x3d416d80070df6 0x9c42986dc804f) (w 0x15f4446828100e2 0x3d409685e50e9a 0x4c2cb801f0012 0xc02009c003000a))) (q (q (w 0x2a0460182450866 0x18ac57084e90452 0x8e011884c803f 0x1c2af8797003e) (w 0x2442580bf05b6 0x1e5c0bd8022804f 0x142cb884b004e 0x11f2011c0130006)) (q (w 0x277412480b5011e 0x251a013c68f00b6 0x1f0c096815702aa 0x213400c8797004e) (w 0x214c40c88510296 0x2407a82db000e 0x4c401c40198b22 0x165c00c40278a6a))))) (q (q (q (q (w 0x1401180130006 0x20641858a0a800b 0xc2cb84a510b2 0xe00280230026) (w 0x24ec26f858f05f1 0x2f34200853f0bfa 0x92002c62b0a12 0x191407281b31232)) (q (w 0x4e00081c50012 0x4c3b781cb05e9 0xc0b780138002 0x40e58a0a8033) (w 0x4e00180190026 0xed43c7817b003d 0x4c00380090abe 0xbba00cc003100e))) (q (q (w 0xc243a78813032a 0x5ec3fe8471000a 0x200c3c7823f0452 0x4c00380090032) (w 0x5bc0008003100e 0x1ffc11840138006 0xa84196401989d6 0xca43fe81490612)) (q (w 0x204c61d8335148a 0x11541f080310b56 0x714401858f034e 0x2400186450abe) (w 0xc0b780010026 0x85c04e86ce8007 0x40f482ff0426 0x8f400683a5014e)))) (q (q (q (w 0x415981c505fe 0x400181cb1416 0x1de40d9881a8007 0x416840098002) (w 0x4e00082d4801b 0x37a00fc00105b1 0x407340238002 0xa600082b2804b)) (q (w 0x1fe2015c00108dd 0x43fd40318002 0xd600088248067 0x222201bc00110f1) (w 0x418b40398002 0x1060008588807b 0x1052022c0010eb9 0x440740478002))) (q (q (w 0x12e00088f28093 0xa72027c0010e15 0x447f40518002 0x15e00084da80a7) (w 0x39202cc0010941 0x40d9405d8002 0x196000830c80c3 0x70a033c0010611)) (q (w 0x400a406b8002 0x1be00082fe802b 0x382038c0010379 0x418f40738002) (w 0x1de000836880eb 0x95203cc001023d 0x4215407d8002 0x1fe033803e8003)))))) (q (q (q (q (q (w 0x1563bd80550465 0x2c04001881700c9 0xec58c40818006 0x123402e80350216) (w 0x20458080358006 0xc101403b8006 0x18c097403b8076 0x29cc372818f050e)) (q (w 0x179c36e869d01e2 0x2a541ad823b0672 0x2c7c1bc895d075e 0x18e0018187102e) (w 0xec41bd86a10f45 0x130c570818902b6 0x206315875315c6 0xc003806314b1))) (q (q (w 0x33405c865680c7 0xea041c4b316a6 0x31c041403b80c6 0xc5a440638966) (w 0xc55b403b8076 0x29a01dc03b0107 0x29a023c04b008e 0xcc043c023004a)) (q (w 0x189c40b806f00f2 0x22e0018089823a 0x4e012806b0025 0x11a046c08b0075) (w 0xbc40f181e90072 0x1bc014807718e6 0x2194040884a80ef 0x1bc009821d00ee)))) (q (q (q (w 0x234417885d102e 0x5416d839d0052 0xca03bc0030076 0x4c0538023022e) (w 0x189c014806f00f2 0xc03b8ab68047 0x1dc044881a80ef 0x1d201dc0030076)) (q (w 0x1d601582a10d16 0x4403a80710711 0x7e035801e8023 0x1de00180611601) (w 0x189c03c807d008d 0x2c7a023c0670052 0x221c03140798006 0x7a031c17b10ae))) (q (q (w 0x18a00fc0a7004a 0x11c00380790022 0x11c52c803b00ee 0x243a008c0030076) (w 0x119c21989430542 0xd542cd85ab0452 0x251c60185050a16 0x11c003862b0a7e)) (q (w 0x1e452c84e902f6 0x1dc0088003008e 0xc54840118076 0x7e025801e804b) (w 0x460018011156d 0x44023c003102d 0x16f447b800c8023 0x1a2c03a838900e2))))) (q (q (q (q (w 0x124a006c02b00ce 0x16ac2d685f51286 0x119c32482450542 0x8a42748ae11502) (w 0x2194315879902f6 0x216c40b8861105e 0xea4008800910ba 0x205c00680030076)) (q (w 0x2012004c0030076 0xec008800901ae 0x2401780568013 0xc6098b488023) (w 0x36a015c0110012 0xac01384a5183e 0x163c427402b8012 0x296201dc58d0006))) (q (q (w 0xdc475404b8006 0x1e3c3cf802903d6 0x14245cb864500ba 0x594179403780ca) (w 0x7ac312802900de 0xec01b877f0ede 0x2400880031692 0xbc43140118056)) (q (w 0x68c19140378ae6 0x129400d806f006e 0xe400f40378a12 0xe603781e303d2) (w 0xde004802b006d 0x61c2c684c31ab5 0x18ac28487fd1012 0x137c38640638006)))) (q (q (q (w 0x2c2a080050312 0x10040c6813115c2 0x18ac0048509030e 0x2402f80ec800b) (w 0x440158063000a 0x2282002c0370012 0x2e0028009005e 0x100449d82810299)) (q (w 0x200a008c5090c56 0x202461d84c304ae 0x100400880150756 0x4c449d889515b2) (w 0x18ac00485091826 0x1435e8003001e 0x42007c0030016 0x61c004818d0262))) (q (q (w 0x2c002800f0d7a 0x3402c40058006 0x240028047094a 0x2401380768017) (w 0x128a004c0050016 0x19c02580290026 0xc0048041000a 0x21ea002c003102e)) (q (w 0x5ca004c0030b9a 0xde431a894f0e92 0x14041400b81ea 0x213c2cb8068800b) (w 0xc43d8003000a 0x342528008801b 0xec22688748013 0xc42e80050efa))))))) (q (q (q (q (q (w 0xde4190879c801b 0x360018009001a 0x3440f81990009 0x2022006c00310ba) (w 0xc42e800d0116 0x50403d8100801b 0x1940c9800f8276 0xc3be805d000a)) (q (w 0x20f2008c003102e 0x143c132857b055e 0x1bf433682e70286 0xde407a88af14ce) (w 0x2400680110c56 0x251c00c8c3a801b 0x202400a8ae3069a 0xd5c0018009001a))) (q (q (w 0xc3ce8009069a 0xfc40b80668013 0xc0028009103e 0x19401a82028013) (w 0xc580400d8006 0x242ca800d0023 0x164c1f68856801b 0x5a00cc009000a)) (q (w 0xde400c86450b26 0x2962006c00d0012 0x2400685950046 0x1fc016400d8006) (w 0x242c68595000a 0x360018203001a 0xec402d827d06b9 0xbdc0758015025a)))) (q (q (q (w 0x18940f582f306e2 0x2c0200ac02900de 0x3a00bc00300ca 0x14007c19300ba) (w 0xc8a008c0170022 0xb9c533857b098e 0x6c07a83790f82 0x2c0064017894a)) (q (w 0x3400b8a590012 0x19c5a4800b8006 0x36001801100de 0xc00580151aa5) (w 0x1401f8b488017 0x4400680030016 0x842002c0090b2a 0x1f400f400980d6))) (q (q (w 0x1de401087868017 0x1c44024400d800a 0x8c01c801310ce 0x34002806f0052) (w 0x3602b802f00ae 0x46053803d1379 0x188417981e900a2 0x1bc00981650f0e)) (q (w 0xca00bc0050052 0x17402983bd06c2 0x1bc0148013002e 0x21c0084017800a) (w 0x84401840118c42 0xbcc02683a100e2 0x4c00881e905ee 0x46310806f0052))))) (q (q (q (q (w 0x4e001800514ad 0xc00980210405 0x2c04032800e8033 0x1e4003823f00aa) (w 0xc00c802f00ae 0x14041b5400f800a 0x1e7c00dc0f505be 0x3c00c80130076)) (q (w 0xeb420583f8803f 0x1be417286031746 0x31c02186971626 0x34bc09685e50afa) (w 0xec07a801f02f2 0x29640078019000e 0x157400b40078006 0x24039400f8006))) (q (q (w 0x23ac0b283bd00f6 0x3400781eb0fba 0x26002806f0052 0x142ae80111109) (w 0xec00480150006 0x23aa003c0070752 0x2062004c1eb0746 0x1843bb400d800e)) (q (w 0x200c00d8d52801f 0x84042800d001e 0x1400180070026 0xc0038a06801b) (w 0x4b40368044801f 0x1e7407a817b0d0a 0x8404280011012 0x19c2c980050006)))) (q (q (w 0x340098007001e 0x9400e8d528003 0x3c00180130d0a 0x22000c001001a) (w 0x2a002c06f0052 0x142ae8011009e 0x4c000806f0c42 0x188170006)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h64 h78 h79 h81 h100 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4052,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1001,Z1811,(R u57 Z2926 57)⟩,⟨⟨Z261,Z4149,Z261,Z261⟩,Z1193,(R u120 Z2057 120),Z3294⟩,⟨(R u79 Z539 79),Z1423,Z2382,Z3661⟩,⟨Z793,(R Z1574 u15 15),(R Z2641 u116 116),Z3934⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4072,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1048 21),(R u101 Z1891 101),(R u121 Z3038 121)⟩,⟨Z387,(R u120 Z1226 120),(R (R u106 Z2168 106) u122 122),Z3327⟩,⟨Z562,(R u21 Z1456 21),Z2416,Z3756⟩,⟨Z823,Z1597,(R u37 (R u21 Z2720 21) 37),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4092,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R u121 Z3150 121)⟩,⟨(R u65 Z450 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3427⟩,⟨(R Z617 u108 108),Z1510,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3868⟩,⟨Z922,Z1646,Z2796,Z4006⟩⟩,⟨⟨⟨Z150,Z4127,Z150,Z150⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R Z3209 u122 122)⟩,⟨Z499,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2333,Z3524⟩,⟨(R Z695 u142 142),Z1533,(R u52 Z2554 52),Z3913⟩,⟨Z959,(R u101 (R u65 Z1703 65) 101),Z2858,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4057,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1018,Z1825,(R u121 Z2936 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4159,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1213,(R u57 Z2080 57),(R u120 Z3304 120)⟩,⟨(R u79 Z544 79),Z1431,Z2388,Z3668⟩,⟨Z797,(R u79 Z1582 79),(R Z2645 u116 116),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4078,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u101 Z1896 101),Z3105⟩,⟨Z404,(R u57 Z1239 57),Z2185,Z3359⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1482 85),(R u79 Z2421 79),Z3810⟩,⟨(R u21 (R u1 Z847 1) 21),Z1606,(R u101 (R u85 Z2746 85) 101),Z3981⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),Z1958,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z462,Z1319,(R Z2299 u173 173),Z3488⟩,⟨(R u79 Z656 79),Z1514,Z2477,Z3898⟩,⟨Z927,Z1654,Z2823,Z4018⟩⟩,⟨⟨⟨Z156,Z4133,Z156,Z156⟩,(R u85 Z1156 85),Z2016,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z506 u78 78),Z1373,Z2345,Z3598⟩,⟨(R u79 Z768 79),Z1544,(R (R Z2588 u116 116) u122 122),Z3920⟩,⟨Z970,(R u106 Z1758 106),(R u120 Z2893 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4063,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1036,(R u37 Z1873 37),(R u121 Z2940 121)⟩,⟨(R u79 Z343 79),(R u120 Z1217 120),(R u121 (R u106 Z2100 106) 121),(R Z3313 u124 124)⟩,⟨Z548,(R Z1442 u124 124),(R Z2406 u15 15),Z3697⟩,⟨(R u79 Z809 79),Z1586,(R u60 (R u52 Z2656 52) 60),(R Z3946 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4084,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),(R u37 Z1907 37),(R u57 Z3117 57)⟩,⟨(R u1 Z415 1),(R u57 Z1251 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3412⟩,⟨Z596,(R u85 Z1493 85),(R u79 Z2427 79),Z3820⟩,⟨Z897,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2776 u56 56),Z3989⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4107 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R u37 Z1969 37),Z3187⟩,⟨Z473,(R Z1336 u122 122),(R u101 Z2313 101),Z3496⟩,⟨Z674,Z1518,(R Z2484 u108 108),Z3903⟩,⟨(R Z933 u81 81),Z1658,(R u120 Z2838 120),(R Z4022 u100 100)⟩⟩,⟨⟨⟨Z161,Z4139,Z161,Z161⟩,(R u85 Z1167 85),Z2029,Z3258⟩,⟨Z520,Z1388,(R u106 Z2356 106),Z3609⟩,⟨(R u79 Z775 79),Z1553,(R (R Z2593 u116 116) u122 122),Z3925⟩,⟨Z981,Z1773,(R u120 (R Z2906 u116 116) 120),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4067 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1040 u116 116),(R u37 Z1882 37),(R u121 Z2944 121)⟩,⟨Z366,Z1222,(R u106 Z2161 106),Z3321⟩,⟨(R u79 Z555 79),(R Z1446 u124 124),(R u79 Z2412 79),Z3746⟩,⟨(R u79 Z813 79),(R u79 Z1591 79),Z2700,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u37 Z1913 37),(R u121 Z3137 121)⟩,⟨(R u65 Z440 65),(R u121 Z1274 121),(R Z2220 u108 108),Z3420⟩,⟨(R Z613 u108 108),Z1503,Z2444,Z3825⟩,⟨Z903,Z1635,(R u120 Z2792 120),Z3999⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4113 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,(R u101 Z1986 101),Z3204⟩,⟨(R Z484 u42 42),(R Z1340 u122 122),(R u101 Z2322 101),Z3517⟩,⟨Z687,Z1524,Z2511,Z3908⟩,⟨Z944,(R u37 (R u1 Z1677 1) 37),(R u120 Z2842 120),Z4027⟩⟩,⟨⟨⟨Z178,Z4143,Z178,Z178⟩,(R u85 Z1171 85),(R u120 Z2047 120),Z3262⟩,⟨Z532,Z1392,(R u106 Z2367 106),Z3644⟩,⟨Z789,Z1560,Z2610,Z3930⟩,⟨Z989,Z1788,(R u120 (R Z2910 u116 116) 120),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4053 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u52 Z1008 52),(R Z1813 u100 100),(R u57 Z2928 57)⟩,⟨⟨(R Z270 u5 5),Z4152,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1196,(R Z2059 u100 100),(R u120 Z3298 120)⟩,⟨Z541,Z1425,Z2383,Z3663⟩,⟨Z794,(R Z1577 u15 15),(R Z2642 u116 116),Z3935⟩⟩,⟨⟨⟨Z35,Z4073,Z35,Z35⟩,(R u21 Z1050 21),(R u101 Z1892 101),(R u121 Z3039 121)⟩,⟨Z400,(R u120 Z1227 120),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3328⟩,⟨Z565,(R Z1470 u157 157),(R u79 Z2417 79),Z3765⟩,⟨(R Z829 u78 78),(R u79 Z1598 79),(R u101 (R u85 Z2736 85) 101),(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4099,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R u101 Z1937 101),Z3155⟩,⟨Z455,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3443⟩,⟨Z618,Z1511,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3870⟩,⟨Z923,Z1647,Z2797,Z4013⟩⟩,⟨⟨⟨Z152,Z4128,Z152,Z152⟩,(R u21 Z1140 21),(R u101 Z1998 101),(R Z3210 u122 122)⟩,⟨(R u106 Z500 106),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2339,Z3525⟩,⟨(R u79 Z751 79),Z1537,(R (R Z2566 u58 58) u178 178),Z3916⟩,⟨Z967,(R u101 (R u65 Z1704 65) 101),(R u120 Z2887 120),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4058,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1020,(R u52 Z1828 52),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z331 79),Z4160,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1214,(R Z2086 u42 42),(R u120 Z3305 120)⟩,⟨(R u79 Z545 79),Z1432,Z2390,Z3670⟩,⟨(R Z798 u15 15),Z1583,Z2646,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4079 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),(R u101 Z1898 101),(R u57 Z3106 57)⟩,⟨Z405,(R u57 Z1242 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3372⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1487 85),(R u79 Z2424 79),Z3813⟩,⟨(R u21 (R u1 Z849 1) 21),Z1609,Z2753,Z3983⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4104 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z465,Z1325,(R u101 Z2304 101),Z3489⟩,⟨(R u79 Z660 79),Z1515,Z2481,Z3900⟩,⟨Z929,Z1655,(R Z2829 u56 56),Z4019⟩⟩,⟨⟨⟨Z158,Z4134,Z158,Z158⟩,(R u85 Z1157 85),Z2022,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1375,Z2349,Z3601⟩,⟨(R u79 Z771 79),(R Z1547 u78 78),(R (R Z2589 u116 116) u122 122),Z3922⟩,⟨Z971,(R Z1761 u100 100),(R u120 Z2895 120),(R Z4038 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4064,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1037 u116 116),(R u37 Z1874 37),(R u121 Z2941 121)⟩,⟨(R u79 Z344 79),(R u120 Z1218 120),(R u121 Z2102 121),Z3317⟩,⟨(R u79 Z550 79),(R Z1443 u124 124),(R Z2408 u15 15),Z3701⟩,⟨(R u79 Z810 79),(R u79 Z1587 79),(R u60 (R u52 Z2661 52) 60),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4085,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1073 85),(R u37 Z1908 37),(R u57 Z3118 57)⟩,⟨(R Z429 u137 137),(R u121 Z1265 121),(R Z2217 u108 108),Z3415⟩,⟨Z602,Z1496,(R u79 Z2428 79),Z3821⟩,⟨Z898,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2777 u56 56),Z3990⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4108 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u37 Z1970 37),Z3198⟩,⟨Z476,(R Z1337 u122 122),(R u101 Z2316 101),Z3500⟩,⟨Z678,Z1519,Z2485,Z3904⟩,⟨(R Z934 u81 81),Z1659,(R u120 Z2839 120),Z4024⟩⟩,⟨⟨⟨Z164,Z4140,Z164,Z164⟩,(R u85 Z1168 85),(R Z2034 u56 56),Z3259⟩,⟨Z521,Z1389,Z2358,Z3610⟩,⟨(R u79 Z776 79),Z1554,Z2594,Z3926⟩,⟨Z982,Z1774,(R u120 (R Z2907 u116 116) 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1041 u116 116),(R u37 (R Z1888 u5 5) 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z369,(R u120 Z1223 120),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3322⟩,⟨(R u79 Z556 79),Z1447,Z2413,Z3747⟩,⟨Z820,Z1592,(R u37 (R u21 Z2710 21) 37),(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4089,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R u121 Z3138 121)⟩,⟨(R u65 Z443 65),(R u121 Z1277 121),(R Z2221 u108 108),Z3422⟩,⟨(R Z614 u108 108),Z1504,Z2450,Z3854⟩,⟨Z906,Z1640,(R u120 Z2793 120),Z4001⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,Z1129,(R u101 Z1987 101),(R Z3205 u122 122)⟩,⟨Z488,Z1341,Z2325,Z3519⟩,⟨Z690,Z1525,(R u121 Z2516 121),Z3909⟩,⟨Z945,(R u37 (R u1 Z1678 1) 37),Z2849,Z4028⟩⟩,⟨⟨⟨Z181,Z4146,Z181,Z181⟩,Z1180,(R u120 Z2051 120),Z3263⟩,⟨(R Z533 u15 15),Z1393,Z2369,Z3645⟩,⟨Z790,Z1562,Z2613,Z3931⟩,⟨Z990,Z1808,(R u120 (R Z2911 u116 116) 120),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4055,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1016,(R Z1814 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z286,Z4153,Z286,Z286⟩,Z1199,Z2064,(R u120 Z3299 120)⟩,⟨Z542,Z1426,Z2385,Z3665⟩,⟨Z795,(R Z1579 u15 15),(R Z2643 u116 116),Z3938⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4074,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1053 21),(R u101 Z1894 101),(R u121 Z3040 121)⟩,⟨Z401,(R u120 Z1228 120),Z2170,Z3351⟩,⟨Z566,(R u85 Z1475 85),(R u79 Z2418 79),Z3769⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1599 79),(R u101 (R u85 Z2742 85) 101),(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4100,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u101 Z1938 101),Z3158⟩,⟨Z459,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3445⟩,⟨(R (R Z640 u5 5) u15 15),Z1512,Z2469,Z3895⟩,⟨Z924,Z1648,Z2804,Z4015⟩⟩,⟨⟨⟨Z154,Z4131,Z154,Z154⟩,(R u21 Z1142 21),Z2009,Z3211⟩,⟨(R u106 Z501 106),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2343,Z3545⟩,⟨(R u79 Z753 79),Z1539,Z2577,Z3917⟩,⟨Z968,Z1712,(R u120 Z2888 120),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4059,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1027,(R u52 Z1837 52),(R u121 Z2938 121)⟩,⟨⟨(R u79 Z334 79),Z4161,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u120 Z1215 120),(R u121 (R u106 Z2093 106) 121),Z3306⟩,⟨Z546,Z1434,Z2394,Z3689⟩,⟨(R Z801 u15 15),Z1584,(R u60 (R u52 Z2649 52) 60),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4080 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1064 85),(R u101 Z1901 101),(R u57 Z3111 57)⟩,⟨Z406,(R u57 Z1245 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3375⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1488 85),Z2425,Z3816⟩,⟨Z883,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2770,Z3985⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4105 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z470,Z1328,(R u101 Z2310 101),Z3491⟩,⟨(R (R Z669 u69 69) u78 78),Z1516,(R Z2482 u108 108),Z3901⟩,⟨(R Z930 u81 81),Z1656,(R Z2830 u56 56),Z4020⟩⟩,⟨⟨⟨Z159,Z4135,Z159,Z159⟩,(R u85 Z1159 85),Z2024,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z515,Z1384,(R Z2351 u42 42),Z3602⟩,⟨(R u79 Z772 79),(R Z1550 u78 78),(R (R Z2591 u116 116) u122 122),Z3923⟩,⟨Z972,Z1765,(R u120 Z2899 120),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4065,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1038 u116 116),(R u37 Z1878 37),(R u121 Z2942 121)⟩,⟨(R u79 Z346 79),Z1219,(R u121 Z2106 121),Z3318⟩,⟨(R u79 Z551 79),(R Z1444 u124 124),Z2409,Z3703⟩,⟨(R u79 Z811 79),Z1588,(R u60 (R u52 Z2662 52) 60),(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1910 37),Z3129⟩,⟨(R u65 Z434 65),(R u121 Z1268 121),(R Z2218 u108 108),Z3417⟩,⟨Z603,Z1500,Z2435,Z3823⟩,⟨Z900,Z1633,(R u120 Z2790 120),(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4109 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u37 Z1972 37),Z3199⟩,⟨(R Z481 u42 42),(R Z1338 u122 122),(R u101 Z2317 101),Z3501⟩,⟨Z683,Z1520,(R Z2486 u108 108),Z3905⟩,⟨Z936,(R u37 (R u1 Z1666 1) 37),(R u120 Z2840 120),Z4025⟩⟩,⟨⟨⟨Z173,Z4141,Z173,Z173⟩,(R u85 Z1169 85),(R u120 Z2045 120),Z3260⟩,⟨Z522,Z1390,(R u106 Z2361 106),Z3612⟩,⟨Z777,Z1557,(R u52 Z2600 52),Z3927⟩,⟨(R Z983 u81 81),Z1782,(R u120 (R Z2908 u116 116) 120),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4070,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1045 21),(R u101 Z1889 101),(R u121 Z3036 121)⟩,⟨Z381,(R u120 Z1224 120),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3323⟩,⟨(R u79 Z557 79),(R u21 Z1449 21),Z2414,Z3749⟩,⟨Z821,(R u79 Z1595 79),(R u37 (R u21 Z2716 21) 37),(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1079 21),(R u101 Z1933 101),(R u121 Z3143 121)⟩,⟨(R u65 Z446 65),(R u121 Z1280 121),Z2222,Z3424⟩,⟨(R Z615 u108 108),Z1506,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3865⟩,⟨Z920,Z1643,(R u120 Z2794 120),Z4003⟩⟩,⟨⟨⟨Z146,Z4125,Z146,Z146⟩,(R u21 Z1130 21),(R u101 Z1988 101),(R Z3206 u122 122)⟩,⟨(R u106 Z489 106),Z1353,Z2329,Z3521⟩,⟨(R Z692 u142 142),Z1527,(R Z2537 u81 81),Z3910⟩,⟨Z954,(R u101 (R u65 Z1692 65) 101),Z2850,Z4029⟩⟩,⟨⟨⟨Z184,Z4147,Z184,Z184⟩,Z1182,Z2052,(R u120 Z3292 120)⟩,⟨(R Z534 u15 15),Z1421,(R u106 Z2372 106),Z3649⟩,⟨Z791,Z1566,(R (R Z2620 u59 59) u179 179),Z3932⟩,⟨Z992,Z1809,(R u57 Z2924 57),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4056,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1017,(R u52 Z1824 52),(R u121 Z2935 121)⟩,⟨⟨Z289,Z4158,Z289,Z289⟩,(R Z1205 u56 56),(R u57 Z2076 57),Z3300⟩,⟨(R u79 Z543 79),Z1428,Z2387,Z3666⟩,⟨Z796,Z1580,(R Z2644 u116 116),Z3939⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4077,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),(R u121 Z3041 121)⟩,⟨Z403,Z1235,Z2183,Z3352⟩,⟨Z567,(R u85 Z1481 85),Z2420,Z3774⟩,⟨(R u21 (R u1 Z842 1) 21),Z1601,(R u101 (R u85 Z2745 85) 101),(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4101,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u101 Z1939 101),Z3178⟩,⟨Z460,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3473⟩,⟨(R (R Z642 u5 5) u15 15),Z1513,Z2476,(R Z3896 u78 78)⟩,⟨Z925,Z1653,Z2806,Z4017⟩⟩,⟨⟨⟨Z155,Z4132,Z155,Z155⟩,(R u21 Z1144 21),Z2011,Z3227⟩,⟨(R u106 Z505 106),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2344,Z3546⟩,⟨(R u79 Z757 79),Z1541,Z2586,(R Z3918 u78 78)⟩,⟨Z969,(R u106 Z1755 106),(R u120 Z2889 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4060,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1029,(R (R Z1840 u44 44) u164 164),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z335 79),Z4167,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1216,(R u121 (R u106 Z2096 106) 121),(R u120 Z3310 120)⟩,⟨Z547,Z1437,Z2399,Z3694⟩,⟨(R u79 Z808 79),(R u79 Z1585 79),(R u60 (R u52 Z2655 52) 60),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4083,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z3112 57)⟩,⟨(R u1 Z408 1),(R u57 Z1248 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3378⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1490 85),(R u79 Z2426 79),Z3817⟩,⟨Z894,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2771,Z3987⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4106 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z471,Z1331,(R u101 Z2311 101),Z3495⟩,⟨Z672,Z1517,(R Z2483 u108 108),Z3902⟩,⟨(R Z932 u81 81),Z1657,(R u120 Z2837 120),Z4021⟩⟩,⟨⟨⟨Z160,Z4136,Z160,Z160⟩,(R u85 Z1166 85),Z2026,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z516,Z1387,(R Z2354 u42 42),Z3608⟩,⟨(R u79 Z773 79),(R Z1551 u78 78),(R Z2592 u122 122),Z3924⟩,⟨Z980,Z1770,(R u120 Z2901 120),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4066,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1039 u116 116),(R u37 Z1879 37),(R u121 Z2943 121)⟩,⟨(R Z349 u69 69),(R u120 Z1221 120),(R u121 Z2109 121),Z3319⟩,⟨Z554,(R Z1445 u124 124),Z2411,Z3742⟩,⟨(R u79 Z812 79),(R u79 Z1589 79),(R u60 (R u52 Z2667 52) 60),(R (R Z3949 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4087,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u37 Z1911 37),(R u121 Z3132 121)⟩,⟨(R u65 Z437 65),(R u121 Z1271 121),(R Z2219 u108 108),Z3418⟩,⟨Z612,Z1501,Z2439,Z3824⟩,⟨Z901,Z1634,(R u120 Z2791 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4112 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),(R u101 Z1985 101),Z3200⟩,⟨(R Z483 u42 42),(R Z1339 u122 122),(R u101 Z2320 101),Z3505⟩,⟨Z684,Z1521,(R Z2487 u108 108),(R Z3906 u100 100)⟩,⟨Z941,(R u37 (R u1 Z1672 1) 37),(R u120 Z2841 120),Z4026⟩⟩,⟨⟨⟨Z175,Z4142,Z175,Z175⟩,(R u85 Z1170 85),Z2046,Z3261⟩,⟨Z528,Z1391,(R u106 Z2366 106),Z3613⟩,⟨Z788,Z1558,(R u52 Z2601 52),(R Z3928 u100 100)⟩,⟨(R Z988 u81 81),Z1785,(R u120 Z2909 120),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1046 21),(R u101 Z1890 101),(R u121 Z3037 121)⟩,⟨Z386,Z1225,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3325⟩,⟨Z558,(R u21 Z1452 21),(R u79 Z2415 79),Z3752⟩,⟨Z822,(R u79 Z1596 79),(R u37 (R u21 Z2719 21) 37),(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4091,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R u121 Z3144 121)⟩,⟨(R u65 Z449 65),Z1288,(R u37 Z2278 37),Z3425⟩,⟨(R Z616 u108 108),Z1507,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3866⟩,⟨Z921,Z1644,(R u120 Z2795 120),Z4005⟩⟩,⟨⟨⟨Z149,Z4126,Z149,Z149⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R Z3207 u122 122)⟩,⟨(R u106 Z495 106),Z1358,Z2332,Z3522⟩,⟨(R Z693 u142 142),Z1530,Z2541,Z3911⟩,⟨Z956,(R u101 (R u65 Z1698 65) 101),Z2851,Z4032⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4148,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1187,(R u120 Z2053 120),Z3293⟩,⟨(R Z538 u15 15),Z1422,(R Z2379 u78 78),Z3651⟩,⟨Z792,Z1571,Z2639,Z3933⟩,⟨(R u52 Z993 52),Z1810,(R u57 Z2925 57),Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

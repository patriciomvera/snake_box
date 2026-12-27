import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2724649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358553464916) (lf 57349) (lf 57349)) (lf 97318121808009) (lf 1513254010252525584) (lf 1153060609606910172)) (node (lf 10268778629) (lf 3959857203) (lf 14832853147) (lf 3326259)) (node (lf 99516339626117) (lf 4094124061) (lf 105785658228184424664121374) (lf 100065759117336)) (node (lf 103914654638235) (lf 14295801989) (lf 15906676941) (lf 876579))) (node (node (node (lf 1597575) (lf 15772418144) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 5704933395) (lf 9445881521099197104318)) (node (lf 44533509398537) (lf 101716973625493) (lf 68725987057741) (lf 3260747)) (node (lf 47832447000599) (lf 103915996946589) (lf 6510313552) (lf 98966515908636)) (node (lf 123156108116112) (lf 114362498449544) (lf 16040960209) (lf 11275124776))) (node (node (node (lf 13221666949) (lf 139654889193596) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 50583239688212) (lf 3326211)) (node (lf 15944596496403) (lf 105015642841239) (lf 139103322218709) (lf 3244397)) (node (lf 819738705199775878) (lf 69823216705591) (lf 486444291670442020) (lf 12214255646)) (node (lf 99517413531813) (lf 1794243) (lf 2023635) (lf 139650057355316))) (node (node (lf 13356032135) (lf 12819226791) (lf 118211661586583) (lf 3178789)) (node (lf 83417800140907063963435012) (lf 101717040758936) (lf 69825498701915) (lf 9663963152)) (node (lf 828750302635262088) (lf 565315) (lf 197918938923048) (lf 12214255651)) (node (lf 100617059377319) (lf 1695823) (lf 8523833435) (lf 15033172035)))) (node (node (node (node (lf 155655) (lf 138552693194836) (lf 155655) (lf 155655)) (lf 792726454291169416) (lf 14027448465) (lf 1153060608667254972)) (node (lf 11342585993) (lf 92484965266054652776169490) (lf 14698569883) (lf 3326271)) (node (lf 6641530511650192507012) (lf 4094074925) (lf 123710025162959) (lf 117657945423896)) (node (lf 8117288054694580748428) (lf 8412670172895966150788) (lf 15906480301) (lf 16912449571))) (node (node (node (lf 1089541) (lf 15301697636) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 14698586323) (lf 141304359002337)) (node (lf 1543675923) (lf 828761849185206420) (lf 51132995575837) (lf 3293521)) (node (lf 47832447049751) (lf 851282596235411612) (lf 1153045214564942032) (lf 116558702215196)) (node (lf 417827) (lf 13960249480) (lf 140753462198448) (lf 139649252048936))) (node (node (lf 1543577607) (lf 4228259887) (lf 120960574963908) (lf 3293453)) (node (lf 46731190509587) (lf 7010591510958326464662) (lf 139103322218653) (lf 3244399)) (node (lf 1677901844) (lf 69823216607263) (lf 125909249589412) (lf 14362001438)) (node (lf 125905424130181) (lf 6241787981) (lf 2056371) (lf 117659958689846))) (node (node (lf 22541666164743) (lf 1450033) (lf 999917328870719638) (lf 3211559)) (node (lf 86321931657363) (lf 4094124083) (lf 53332690001951) (lf 13087408144)) (node (lf 102814874558611) (lf 1614019) (lf 876643) (lf 1335363)) (node (lf 783718705347707014) (lf 6375989319) (lf 16980599003) (lf 835651)))) (node (node (node (node (lf 548883) (lf 14362132566) (lf 548883) (lf 548883)) (lf 483373) (lf 15101206733) (lf 69827176546366)) (node (lf 918828891648401540) (lf 12550856883) (lf 53332555817045) (lf 3293509)) (node (lf 17044108140563) (lf 8389107757) (lf 140202699579599) (lf 10201423896)) (node (lf 279240221072211982) (lf 12027736546106338197510) (lf 1957999) (lf 98967321215016))) (node (node (node (lf 2483200005) (lf 876646) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 14698569875) (lf 3162371)) (node (lf 10403094675) (lf 34638307680279) (lf 105181121517887267174711324) (lf 3211615)) (node (lf 84023517546408279781031942) (lf 4228341791) (lf 1153045214564843680) (lf 10469818396)) (node (lf 1466531) (lf 745539) (lf 140753327751344) (lf 116560312827956))) (node (node (lf 4764917767) (lf 3154436111) (lf 120960574849172) (lf 3293461)) (node (lf 46731190542357) (lf 9076653869361651826838) (lf 139103053652125) (lf 3252619)) (node (lf 88520954929301) (lf 105015844192430) (lf 7449927751) (lf 876574)) (node (lf 8412490009117514285188) (lf 7315628109) (lf 1126035161941164210) (lf 12214689846))) (node (node (lf 9740061023700435124228) (lf 3288702993) (lf 9076798001593970114710) (lf 3244331)) (node (lf 117108525670547) (lf 12685107379) (lf 69825364451415) (lf 15771762704)) (node (lf 119857237680274) (lf 1613893) (lf 1925347) (lf 14362001443)) (node (lf 26940786663433) (lf 14966989007) (lf 16846119099) (lf 1597547)))) (node (node (node (node (lf 1335429) (lf 139652339056726) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 15101206673) (lf 141304358756543)) (node (lf 113809185431687) (lf 32988906012708) (lf 68725718605853) (lf 3342663)) (node (lf 30238650343447) (lf 95509714816837451367415836) (lf 53332622934096) (lf 10469228572)) (node (lf 123705863938201) (lf 118211393151111) (lf 17114718415) (lf 116559507521576))) (node (node (node (lf 11074084997) (lf 16912449643) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 50583239802948) (lf 3252619)) (node (lf 12013756563) (lf 34088551759894) (lf 139103053766869) (lf 3228003)) (node (lf 118207768879239) (lf 8523341879) (lf 1876069) (lf 286750)) (node (lf 29139809902597) (lf 1794253) (lf 679987) (lf 12080431156))) (node (node (lf 13355786375) (lf 4058562945784431820814) (lf 51682885648406) (lf 3293463)) (node (lf 29139004465157) (lf 101717107875993) (lf 9298154428528259072156) (lf 3309947)) (node (lf 720660063086346376) (lf 507964) (lf 843877) (lf 11274616867)) (node (lf 56628540153895) (lf 14832738501) (lf 2056315) (lf 14227767363))) (node (node (lf 11342520455) (lf 11879686313) (lf 6376087635) (lf 3178801)) (node (lf 117108525703317) (lf 16845856923) (lf 52232641437727) (lf 10200834072)) (node (lf 1286173) (lf 14295867589) (lf 68726792429613) (lf 15301640227)) (node (lf 97318121824421) (lf 14966972559) (lf 68727664771132) (lf 17046683715))))) (node (node (node (node (node (lf 155653) (lf 14227914836) (lf 155653) (lf 155653)) (lf 101716168319113) (lf 15101206735) (lf 1153060609606910140)) (node (lf 11342520453) (lf 3557187603) (lf 14967070931) (lf 3277117)) (node (lf 117108525670533) (lf 8389107771) (lf 105785658223678075989245982) (lf 10201096216)) (node (lf 103914386186381) (lf 15369543813) (lf 15906676909) (lf 1925155))) (node (node (node (lf 1335443) (lf 138553498501216) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 6107619411) (lf 9445881518900173848766)) (node (lf 114910844690577) (lf 103915996881045) (lf 53332555702301) (lf 3293515)) (node (lf 30238650327059) (lf 139100905971885) (lf 123710025212065) (lf 100066027552796)) (node (lf 1335331) (lf 114362498449544) (lf 17248919761) (lf 11275165736))) (node (node (lf 13221798021) (lf 15906349229) (lf 121510330785941) (lf 3350935)) (node (lf 29138736029715) (lf 100617327796375) (lf 123709890928797) (lf 3309933)) (node (lf 963853893275631750) (lf 69823216705567) (lf 130307497681093) (lf 548894)) (node (lf 125905692598437) (lf 1053962173398220994) (lf 2023603) (lf 12214362166))) (node (node (lf 7305658333200028598407) (lf 11745419407) (lf 122609976533143) (lf 3195173)) (node (lf 83418980732527781374738436) (lf 101716906541208) (lf 53332690034719) (lf 10939924496)) (node (lf 1269787) (lf 581699) (lf 1925227) (lf 12215148598)) (node (lf 96218610196615) (lf 5436465223) (lf 8523833403) (lf 15033983072)))) (node (node (node (node (lf 286727) (lf 139652204838996) (lf 286727) (lf 286727)) (lf 828755251310133384) (lf 15101206733) (lf 2089087)) (node (lf 11342651529) (lf 12282405043) (lf 16846119067) (lf 3350935)) (node (lf 7822122132367603810436) (lf 4094074909) (lf 140202833862871) (lf 123155503644696)) (node (lf 8117414155484147122316) (lf 1630279) (lf 139104127590605) (lf 16912769148))) (node (node (node (lf 1409359877) (lf 15772450916) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 14295916691) (lf 17249067233)) (node (lf 3422724115) (lf 846776247694688404) (lf 68725718556701) (lf 3277149)) (node (lf 47832446984199) (lf 1135011022429847708) (lf 1013431976714698912) (lf 117658213859356)) (node (lf 811043) (lf 630851) (lf 130857723101360) (lf 100067638165556))) (node (node (lf 2617319431) (lf 3288719375) (lf 120960574963860) (lf 3211535)) (node (lf 46732801122323) (lf 9076653869361651925158) (lf 139103053717709) (lf 3285391)) (node (lf 13745371906056) (lf 96114251522628260181950494) (lf 1062975421309026468) (lf 15033171998)) (node (lf 125906229502117) (lf 7315529805) (lf 1859795) (lf 123157516910646))) (node (node (lf 13745036271621) (lf 3288719401) (lf 1108007568553951382) (lf 3309863)) (node (lf 99516071190675) (lf 8254890043) (lf 69825498701903) (lf 123154966773776)) (node (lf 120407060603027) (lf 1630403) (lf 1007723) (lf 1597603)) (node (lf 819750800901554310) (lf 7449731143) (lf 16980598971) (lf 1597542)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362173526) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876591) (lf 1843409) (lf 69827176415294)) (node (lf 918828892453707908) (lf 12282388627) (lf 68725987057755) (lf 3211591)) (node (lf 30238247673875) (lf 8389107741) (lf 1008928926708973774) (lf 15771828248)) (node (lf 423372451913875478) (lf 14430101703) (lf 69826438291535) (lf 100066832859176))) (node (node (node (lf 4630683653) (lf 1925222) (lf 4630683653) (lf 4630683653)) (lf 4094009381) (lf 8043744303020015894674) (lf 3187075)) (node (lf 12013707411) (lf 34088551858214) (lf 123709890978005) (lf 3293535)) (node (lf 100615582834835) (lf 8523341883) (lf 1153045214430625952) (lf 15771861020)) (node (lf 1859747) (lf 12175328519692063703106) (lf 1007699) (lf 117659824472116))) (node (node (lf 4765048839) (lf 7449468967) (lf 1761367) (lf 3326229)) (node (lf 29138736029701) (lf 9076653868811560468630) (lf 8265136760400524181660) (lf 3187075)) (node (lf 101715631349911) (lf 139650796044462) (lf 6912794663) (lf 1925150)) (node (lf 8412526040113556504708) (lf 14027432133) (lf 17114783959) (lf 15772074038))) (node (node (lf 9731907719) (lf 3288670225) (lf 1794139) (lf 3260715)) (node (lf 117110136283283) (lf 12685107355) (lf 52232909938719) (lf 139647641436176)) (node (lf 119859250954395) (lf 55531042086981) (lf 2056427) (lf 14362632278)) (node (lf 3288670247) (lf 14966972615) (lf 2072701) (lf 1925315)))) (node (node (node (node (lf 1597573) (lf 125359358771296) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 1728595) (lf 9445881521099734106334)) (node (lf 113261375774854) (lf 32988906012692) (lf 53332555767885) (lf 3162443)) (node (lf 47830836387863) (lf 103916399665309) (lf 6510329948) (lf 10469269532)) (node (lf 123705863938193) (lf 963883583311200390) (lf 17114718383) (lf 117659019165736))) (node (node (node (lf 13221568645) (lf 16913358972) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 50583239802900) (lf 3260675)) (node (lf 14161240211) (lf 101717107957927) (lf 121510733455517) (lf 3228009)) (node (lf 118209782161559) (lf 4228243487) (lf 7315693637) (lf 1335326)) (node (lf 55528894308389) (lf 1695939) (lf 67076786634802) (lf 12080472116))) (node (node (lf 11208351879) (lf 11879702695) (lf 47834259308566) (lf 3326231)) (node (lf 46731190509573) (lf 101716973658265) (lf 9298167940976408625308) (lf 3342715)) (node (lf 828750302635278484) (lf 507952) (lf 6913040425) (lf 11275624488)) (node (lf 56628540203047) (lf 15906480325) (lf 8523849851) (lf 14228676692))) (node (node (lf 92918464454789) (lf 11879653521) (lf 4501428942933745877018) (lf 3211569)) (node (lf 99516071190661) (lf 9224227824150620029082) (lf 69825364418591) (lf 10939990040)) (node (lf 51131384569877) (lf 15369609413) (lf 13429720636300764741676) (lf 15302156388)) (node (lf 101716705222823) (lf 1712209) (lf 68726725247036) (lf 17047249022))))) (node (node (node (node (node (lf 286725) (lf 14227955796) (lf 286725) (lf 286725)) (lf 6789194545579406164104) (lf 1712335) (lf 1153060609606779068)) (node (lf 92919001391241) (lf 3959873587) (lf 16846151899) (lf 3211583)) (node (lf 117110136348821) (lf 68723570860085) (lf 123710025195735) (lf 13087473688)) (node (lf 103914654638229) (lf 125908377247941) (lf 16980484301) (lf 1335403))) (node (node (node (lf 1597587) (lf 139653010145376) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 5839151123) (lf 9408965512754617893054)) (node (lf 7674638247921714299016) (lf 846777897163571364) (lf 68725987057693) (lf 3342667)) (node (lf 47832446984211) (lf 139100905971869) (lf 141302345490593) (lf 10469531676)) (node (lf 303139) (lf 13289160840) (lf 15906513073) (lf 15771959336))) (node (node (lf 7231862348606289805445) (lf 1433647) (lf 117112149942421) (lf 3178761)) (node (lf 46730922074131) (lf 105015642742935) (lf 139103322218701) (lf 3342701)) (node (lf 963870385950048390) (lf 69823216672815) (lf 129757741859012) (lf 1597470)) (node (lf 99517145063557) (lf 1679437) (lf 2056419) (lf 13087719478))) (node (node (lf 1122313) (lf 16040452263) (lf 135804653068439) (lf 3227941)) (node (lf 83418980840614172431630340) (lf 1531963) (lf 53332690001999) (lf 100065222246416)) (node (lf 10404224882845128286226) (lf 680003) (lf 893035) (lf 548899)) (node (lf 100616656707719) (lf 6376005711) (lf 114248139091603012690067514) (lf 15301640259)))) (node (node (node (node (lf 548871) (lf 123159664394326) (lf 548871) (lf 548871)) (lf 828759099802173576) (lf 1712333) (lf 69826438225983)) (node (lf 9887797121270329483268) (lf 12550840499) (lf 9224371956933029675162) (lf 3178821)) (node (lf 7822230220957683957892) (lf 8389107765) (lf 140202833862863) (lf 125354526933016)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 139104127590573) (lf 17046683683))) (node (node (node (lf 2483101701) (lf 138553766936676) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 14698602707) (lf 17249050849)) (node (lf 5570224147) (lf 846777897163456660) (lf 105180088500219139439820828) (lf 3293533)) (node (lf 84022336846697872777953286) (lf 1564735) (lf 1153045214564941984) (lf 123155772080156)) (node (lf 1351843) (lf 745549) (lf 1153052362329948336) (lf 12080144436))) (node (node (lf 4764803079) (lf 7449485359) (lf 117112082825364) (lf 3178773)) (node (lf 15944596496389) (lf 9076653869361651925142) (lf 121510330736797) (lf 3309935)) (node (lf 1677901832) (lf 140200551866551) (lf 129757741613220) (lf 15301640222)) (node (lf 125906229436549) (lf 6241755205) (lf 1859763) (lf 125356540198966))) (node (node (lf 22541666164741) (lf 3288719377) (lf 1108003719927611542) (lf 3162411)) (node (lf 117108257235091) (lf 4228341811) (lf 53332689936415) (lf 125353990062096)) (node (lf 120409073885339) (lf 1728707) (lf 1941739) (lf 14227767331)) (node (lf 1384489) (lf 7449862223) (lf 17114816731) (lf 876611)))) (node (node (node (node (lf 1106053) (lf 15772336214) (lf 1106053) (lf 1106053)) (lf 483363) (lf 15101206673) (lf 69826371108926)) (node (lf 1171471) (lf 12550824083) (lf 53332555816989) (lf 3227975)) (node (lf 47830433718291) (lf 68723570810925) (lf 1144036915530088654) (lf 138548666662936)) (node (lf 423372451913875470) (lf 13893165191) (lf 69826438291503) (lf 11274838056))) (node (node (node (lf 4630814725) (lf 16912449638) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 1744981) (lf 3195139)) (node (lf 14161191059) (lf 34088551858198) (lf 139103322218715) (lf 3318163)) (node (lf 118207768879251) (lf 4228309039) (lf 106993846205060452603936802) (lf 138548935098396)) (node (lf 1351717) (lf 1695949) (lf 1007667) (lf 123157382692916))) (node (node (lf 10134560903) (lf 4228243471) (lf 52232641372183) (lf 3211543)) (node (lf 46730922074117) (lf 101717107974313) (lf 9298167940976811344028) (lf 3195259)) (node (lf 101715631349909) (lf 4228358193) (lf 61029808136231) (lf 16912449566)) (node (lf 1368103) (lf 14832771277) (lf 17114783927) (lf 138550679928886))) (node (node (lf 92919001325703) (lf 11215841098488869093392) (lf 6376104027) (lf 3309867)) (node (lf 86321931657349) (lf 16845889723) (lf 69825364451359) (lf 85772107743256)) (node (lf 981886983818403986) (lf 55531042021381) (lf 1941613) (lf 15033172003)) (node (lf 2751782921) (lf 16040714439) (lf 68727664902236) (lf 16912449603)))) (node (node (node (node (lf 1204359) (lf 15033221216) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 5839167571) (lf 9445881521099734106302)) (node (lf 26939175854089) (lf 29140413874196) (lf 68725987057749) (lf 3195211)) (node (lf 30238247673863) (lf 139100906021045) (lf 53332622934096) (lf 10940022812)) (node (lf 123705863905425) (lf 13356277897) (lf 16040714415) (lf 123156577386536))) (node (node (node (lf 13221601413) (lf 17046683755) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 46734747664404) (lf 3293443)) (node (lf 7748434236364146507923) (lf 105015777091751) (lf 139103053766813) (lf 3342697)) (node (lf 118209782145171) (lf 8523341871) (lf 6778560549) (lf 11274616862)) (node (lf 55528894341157) (lf 1794255) (lf 2056439) (lf 15772057652))) (node (node (lf 11208417415) (lf 12819243183) (lf 51682885550102) (lf 3277083)) (node (lf 46732801187861) (lf 101717040857256) (lf 1826911) (lf 83572547584016)) (node (lf 828746454143238280) (lf 491568) (lf 843817) (lf 12080021539)) (node (lf 56628540137479) (lf 13758931085) (lf 8389615707) (lf 14362001475))) (node (node (lf 9731907717) (lf 1466419) (lf 14967087323) (lf 3309873)) (node (lf 117108257235077) (lf 1548349) (lf 69825364353055) (lf 92369177608216)) (node (lf 414347110381682700) (lf 13758931077) (lf 13429788191944845393964) (lf 835619)) (node (lf 101716168335497) (lf 53331750412305) (lf 141304224522429) (lf 117661971955796))))) (node (node (node (node (node (lf 548869) (lf 15772319828) (lf 548869) (lf 548869)) (lf 828759099802173604) (lf 15101206735) (lf 1139548160517701820)) (node (lf 10268844169) (lf 3691405331) (lf 14967070875) (lf 3277119)) (node (lf 117110136283269) (lf 68723570860061) (lf 140202833862875) (lf 116558433779736)) (node (lf 121508719763613) (lf 125908377182341) (lf 16980484269) (lf 1925283))) (node (node (node (lf 873787397950718084) (lf 15301656676) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925307) (lf 14430150867) (lf 17249067261)) (node (lf 7674638256168252850312) (lf 846777897163571348) (lf 68725718556749) (lf 3178833)) (node (lf 47830836371463) (lf 139100905906333) (lf 141302345474209) (lf 13087506460)) (node (lf 319523) (lf 13960265864) (lf 140753462198480) (lf 138549740404776))) (node (node (lf 1105927) (lf 3288719399) (lf 121510330671253) (lf 3211529)) (node (lf 29139004465171) (lf 135801968320663) (lf 123709890863261) (lf 3211631)) (node (lf 1253401) (lf 69823216672799) (lf 129757741858980) (lf 14227767326)) (node (lf 125906229469349) (lf 5436448837) (lf 2056403) (lf 116560447045686))) (node (node (lf 13745036271623) (lf 16040583343) (lf 1108007568553951430) (lf 3309861)) (node (lf 83418980840616371454885892) (lf 4228358203) (lf 69825498701911) (lf 9664225296)) (node (lf 10404369013426366930962) (lf 811075) (lf 909419) (lf 1597475)) (node (lf 819750800968704162) (lf 7449747535) (lf 17114833147) (lf 15302418532)))) (node (node (node (node (lf 286739) (lf 125358687682646) (lf 286739) (lf 286739)) (lf 828759099802157192) (lf 14027432081) (lf 69827176546398)) (node (lf 112710479093893) (lf 12148170899) (lf 1810525) (lf 3227973)) (node (lf 1237015) (lf 4094009373) (lf 140202699612375) (lf 10201382936)) (node (lf 52231030431767) (lf 56630687883271) (lf 9298226494919463764140) (lf 17046986878))) (node (node (node (lf 4630585349) (lf 139653278580836) (lf 4630585349) (lf 4630585349)) (lf 4094042157) (lf 14430134419) (lf 141304291885280)) (node (lf 10134659219) (lf 1499191) (lf 105181121531399715726917660) (lf 3342685)) (node (lf 84023517438318590189256710) (lf 4228341815) (lf 9445746397716005126304) (lf 125354795368476)) (node (lf 1368227) (lf 647235) (lf 140753461969072) (lf 13087703092))) (node (node (lf 2617434119) (lf 4228243495) (lf 990909030104334484) (lf 3277077)) (node (lf 29139004497941) (lf 9076626847213796245654) (lf 139103053717661) (lf 3342703)) (node (lf 1677885448) (lf 140200551833775) (lf 7449927779) (lf 835614)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 1728691) (lf 12214648886))) (node (node (lf 22541666230281) (lf 3288703017) (lf 1108007568553853078) (lf 3195179)) (node (lf 99516339626131) (lf 12819341499) (lf 69825498701855) (lf 9664512016)) (node (lf 102265051635858) (lf 1859779) (lf 1958123) (lf 14228414548)) (node (lf 26940786663461) (lf 14027448519) (lf 17114816699) (lf 1925187)))) (node (node (node (node (lf 1204357) (lf 138552827412566) (lf 1204357) (lf 1204357)) (lf 876603) (lf 1712273) (lf 141304358887615)) (node (lf 9961593105863934074886) (lf 1482805) (lf 68725718605909) (lf 3293511)) (node (lf 17044108140551) (lf 68723570810909) (lf 1843297) (lf 139648178307096)) (node (lf 88521223381137) (lf 14430036103) (lf 13503516619794991923246) (lf 13087604776))) (node (node (node (lf 10000343173) (lf 17046683750) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 51132995510293) (lf 3227907)) (node (lf 10403111059) (lf 30239925518358) (lf 123709890977949) (lf 3342687)) (node (lf 100615582834823) (lf 4228309023) (lf 1053967672365564066) (lf 139648446742556)) (node (lf 29140078370853) (lf 1679555) (lf 811059) (lf 125356405981236))) (node (node (lf 11208302727) (lf 7449600047) (lf 51682885648454) (lf 3277079)) (node (lf 46732801155093) (lf 101717107974297) (lf 9298167940976811278492) (lf 3219847)) (node (lf 6789122479188201341064) (lf 4161241136) (lf 495452590436827174) (lf 17046683678)) (node (lf 30239724216359) (lf 15906513101) (lf 16577650871) (lf 139650191573046))) (node (node (lf 10268778631) (lf 11879702697) (lf 6241869907) (lf 3326251)) (node (lf 99516339658901) (lf 12550824091) (lf 69825364418639) (lf 10200793112)) (node (lf 119859250946194) (lf 11953940561512599404548) (lf 68726792429645) (lf 15033720928)) (node (lf 216195324652584968) (lf 16040845519) (lf 68727664902204) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 15033262176) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 6107603027) (lf 9445881521099733975230)) (node (lf 44533509398543) (lf 32988905898004) (lf 53332555767837) (lf 3244363)) (node (lf 47830433718279) (lf 139100906021021) (lf 6510329936) (lf 92369446043676)) (node (lf 88521156264080) (lf 13960265924) (lf 1144045712696787118) (lf 125355600674856))) (node (node (node (lf 11074183301) (lf 17047576702) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 414377900465750036) (lf 3318163)) (node (lf 1220629) (lf 105015777091735) (lf 123709890928845) (lf 3178861)) (node (lf 118209782145159) (lf 8523341855) (lf 59930162274341) (lf 12080021534)) (node (lf 88255274378863047984037892) (lf 1925327) (lf 2023651) (lf 138550545711156))) (node (node (lf 13355901063) (lf 16040468655) (lf 423386199232135190) (lf 3293467)) (node (lf 46732801122309) (lf 101717040857240) (lf 53332690034775) (lf 9663922192)) (node (lf 828750302635278472) (lf 1597507) (lf 827433) (lf 12080930868)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 8389615675) (lf 14362894422))) (node (node (lf 92919001325701) (lf 3691421747) (lf 16846135515) (lf 3309875)) (node (lf 117110136316053) (lf 4094124085) (lf 105784551419033653416149022) (lf 98966247473176)) (node (lf 88521223397517) (lf 15369674949) (lf 16980484325) (lf 1335398)) (node (lf 101716705222821) (lf 53331750395921) (lf 139104127525053) (lf 123159530176596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd622f2c56b0bc9 0x139422b4843866e 0x170c1684845871a 0xa2c16642c98592) (w 0x211e2ed861285a3 0x107422c4849868e 0x17d42d984389097 0x213e2d98612909b)) (q (w 0x1172048c3dd0121 0x35c14d485189d2 0x119a42ac27f10a7 0x52242bc5d30a22) (w 0x4840a4485981ae 0x24c04c80a490b7 0x171c30d40998786 0xbcc0bb485d8b82))) (q (q (w 0xad20c4c189031a 0x2186309885f8b6a 0x112a431c5b908b1 0x219e30088658b8e) (w 0x1802434c27f0569 0x107421d486b8bce 0x21be2e9846a90db 0xa9a438c5db0bf1)) (q (w 0x116a101c2ab0406 0x13ec22c48738252 0x11ba43ac41d0252 0xe4c234c4690b82) (w 0xe04226446f8a12 0xa6a43cc10710ef 0x21f6185887b819e 0x1eda428c11b10a1)))) (q (q (q (w 0x200243fc7bf0afe 0x112a440c8090afe 0x1b5c34e488381fe 0x221e2f38604910b) (w 0x18a444c41d08ad 0x15fc2a24063872e 0x22361bc84489117 0x8a2447c5e70c05)) (q (w 0x6b40e081c71056 0x224e1cb84689123 0x221a44ac3390c25 0x156440d48978c52) (w 0x195632a812c9133 0x226e39080ff0e51 0x95612a82510565 0x14ca44ec37908a1))) (q (q (w 0x9fc14e489f8826 0xa04307834a9143 0x15fc30448a38b6a 0x18fe31f8658914b) (w 0x19663e080ff1015 0xecc33a86b50d45 0x166c11448a78432 0xb3a455c56f1153)) (q (w 0xa3c15348ad83ca 0x9a458c0f3115f 0xbf430248b3872e 0x8643218676916b) (w 0x22de213844a8cef 0x82a45cc5d50599 0x79416448bb80c2 0x22fe1928604917b))))) (q (q (q (q (w 0xd6a460c5eb0451 0x3e43d848c3865a 0x112a44dc89b01ee 0xb643d548c5899e) (w 0xb5c3c948c78f22 0x1c8a463c8c705b6 0xe9a464c71f05b2 0x196a465c3a507a6)) (q (w 0x2336096865b8c86 0x1f42467c2390451 0x1822468c7a305b2 0x235626888d38b0a) (w 0xde426680f108a1 0x2366273851e91af 0x8a246dc325054d 0x127438a48dd869a))) (q (q (w 0x22ce1b588b291bf 0x1d2a470c5250c09 0x6bc10548e38332 0x107421e48e5835a) (w 0x23a6282889291cf 0x169a475c5e10c25 0x173c16748ed8afe 0x131429448ef8b82)) (q (w 0x23ce2ea82ce91e3 0x86247ac5b90879 0x132445f46758cea 0x23e61fa859e91ef) (w 0xfcc23e83d90785 0x123247dc5310a66 0x83a0b5c43102d6 0x9e42d848fd84f2)))) (q (q (q (w 0x213c22c48ff8b0e 0x1cec3a280269203 0x240e2eb82ce8e8b 0x24160d781b10ec6) (w 0x9a46dc28b11b5 0x1fec3eb81370266 0x11fe23f85d0920f 0x562484c4cd1139)) (q (w 0x9a41ae490b810e 0xfec03283a8921b 0x24461c3844c921f 0x582489c3390565) (w 0xdfc2a4491581ea 0x246620683a8922f 0x16e414d491b86f2 0x247e273851a923b))) (q (q (w 0x165c1d988850d8d 0x248e19f835a9243 0x18da492c5e70c35 0x4c33889278da2) (w 0xc7419182289253 0x4c493869e9257 0x9fc14c49278766 0x24be368869e925b)) (q (w 0x115a498c28b0551 0x162c2a2493389ce 0x24de19c835a926b 0xa5614a85eb0ba1) (w 0x8a249cc27f0565 0x26a49dc31f064e 0x190c320409b84c6 0x190614780bc84c7)))))) (q (q (q (q (q (w 0x190e21c83710a89 0x8a2457c0ef115d 0x176c2fa493d8522 0x250619c8938927f) (w 0x10ea4a1c5e90ba1 0x251e24f894581ba 0x252613f830d0535 0x252e2d7823d0b4d)) (q (w 0x8a22c7c5a70b1e 0x46c0a6494d8bde 0x25460688720929f 0x4a4a9c3fb0a41) (w 0x17e231bc6390c6e 0x13bc39f4639861a 0x255e273888892ab 0x17d2037c06f0299))) (q (q (w 0x9a41ad4959879e 0x257605f844092b7 0x17424afc28b0549 0x35c45042f585ea) (w 0x24a6494821892c3 0xc3406b85b50535 0x258e3c886398c72 0x8624b2c49d0c71)) (q (w 0x16cc2fa46718ce2 0x1a7c1d949678876 0xc8418d82288d3f 0x25a62d985f88643) (w 0x1940a7496b8872 0x25be24f844092db 0xa724b8c23f054d 0x35c4a8497381ae)))) (q (q (q (w 0x25d62c6854692a3 0x184a4bbc3710879 0x25ee48989798b6a 0x18c631986310025) (w 0x146a319c49f0875 0x15cc4a6497d893e 0x6940d48972929b 0x26061b8843892ff)) (q (w 0x1cfa4c1c11d0299 0x261e1ad8985867e 0x18724c4c3370571 0x127c391498b8bce) (w 0x263e08d8740931b 0x264622d85b9056d 0x17da4c9c3870a91 0x34c0a74995861a))) (q (q (w 0x26662da85f8932f 0x9f4166499b8536 0x267e1c38450933b 0x1ea24d0c0bf089d) (w 0x17424d1c79b09ce 0xa6a4d2c42b0526 0x26a618b89a781ba 0xa624d5c3371271)) (q (w 0xcfc30949ad861a 0x26c6213846a935f 0x22161d988850d61 0x22c0b045038a06) (w 0x26d6139835c9367 0xcaa4dbc5b308ad 0x176c44a49b9847e 0xd724dec4e71377))))) (q (q (q (q (w 0xdec2a249bf861a 0x270e213844c9383 0x1c8a4d7c4fb135d 0x12ac43649c581a2) (w 0x8e415249c781a2 0x272611e86030b92 0x119a4e5c4ab0875 0x11b24e6c42d0a0a)) (q (w 0x175c09e89cf885e 0x17c03082ce93a3 0x164c2ca88a693a7 0x275e247852893ab) (w 0x23bc166826103d1 0x15c0af49d98b9e 0x58401c82a893b7 0x13ec42449dd81f6))) (q (q (w 0x277e20585329093 0x14c2482c13b1209 0x24524f0c4070a12 0xbbc4dc49158102) (w 0x180a4dcc2a9054e 0x97446749e38afe 0x279607f844c919f 0xaa24f3c5cd0549)) (q (w 0x109c4f249e98b9a 0x27b620985ae93d7 0x11a2131c2630025 0x142c23449ef8a0a) (w 0x27ce177835293e3 0xaa246ec34f11b9 0x99416549f5839a 0x17542f3834f0c3a)))) (q (q (q (w 0xb4413082ce84cb 0x17ac11482618516 0x9844f949f78b7a 0x25c415449f385a2) (w 0x27e6285886e92e3 0x51600b80150289 0x26ba293c52702c1 0x27cc15349fb8bb6)) (q (w 0x99449549f38516 0xdfc0e842658516 0xe9a4fec2a9089a 0xabc48249ff8826) (w 0x27062c089c0920b 0x26d2500c5db0c21 0xc4c39149b58626 0x166c4a64a038faa))) (q (q (w 0x1cc24a6c6230c3e 0x1a3a502c8350626 0x1a3e1bb83b3125e 0x24be3aa81290fa9) (w 0x281e30085c50a95 0x188631085bd0c45 0x242311c4fb108d 0x16c04d4091807a)) (q (w 0x26e0d781e680b7 0xe6a0f3c56f0b3d 0xdbc29b439b86d6 0x10ce1b684328a6f) (w 0x7aa1c4c3690711 0x6bc0f441eb835e 0x7460d681d083d3 0x74a0e7c1ad039d))))))) (q (q (q (q (q (q (w 0x15bc47c41d3835a 0x233e0d688ce8b3f 0x15ea2bec5650af9 0x69c0ef457b8aca) (w 0xa260d4828883bf 0xe421bbc36106ed 0x159c2cb439186c6 0x14d62b485348b2f)) (q (w 0x241a0dfc1a5037d 0x4a44c448f98f1e 0x272619189c8920f 0x276247dc36911f5) (w 0x159c4ea45c18b82 0x266010809893ab 0x4a451c27f1145 0x18d4009463d8c7a))) (q (q (w 0x4e31d80128c6b 0x86231dc66d0431 0x19cc10c466d8cde 0x19be33f82888433) (w 0xeca144c6810511 0x1a741d946738d36 0x1a0635083b28cff 0xeca34dc6a30765)) (q (w 0x1ae429a43b38d4a 0x1a7636d85e48a6b 0x1792350c6d50bc9 0x1b4c31d45e58db2) (w 0x19ce36986728c77 0x18d2331c6d70cc5 0x1b5c33646358dae 0x19fe36b867e8cdb)))) (q (q (q (w 0x1992350c6d70d41 0x1b4434a46658da2 0x1a8e36886ba8d2b 0x4a29ac6d10a69) (w 0x1b2c10c40138d96 0x1a0636586808433 0x1942324c6b50c91 0x1ad432f46518d6a)) (q (w 0x1a4635a86908cbf 0x1aa234bc6b50d2d 0x1ad435646a58d6a 0x1ab635a86b28d53) (w 0x1a6a31ec6b50c79 0x1a2c344469b8d6a 0x194e34586528d13 0x9a144c68b0511))) (q (q (w 0xeec013468b8fe6 0xdb61b680268777 0x9a1b4c369004d 0x1fc401346b38ece) (w 0xd7e1af80268d6b 0x9a1b5c36b004d 0xedc013436f86de 0xf061e08026876f)) (q (w 0x9a35cc797004d 0x1f6c01346bb8fce 0x1b463fb80268d97 0x9a369c7fb004d) (w 0x1f1401346d58fbe 0x1b663f580268daf 0x9a36dc705004d 0x1ebc01347058fc6))))) (q (q (q (q (w 0x1ba637480268ecf 0xf0a013c727004d 0x1dac1e14025804a 0x6e00d83c28e4f) (w 0x1c9a010c0210785 0x1e1c34543c38f0e 0x14de0d985368d17 0x1ad2359c1a30d65)) (q (w 0x1da41af46b58f0a 0xdbe0d9836e86bf 0x1ae229ac1ab0a69 0x1dec35d46b98eb6) (w 0x1b2e3b786ca8d77 0x1b4a368c78b0da1 0x1dcc36a46d38f1e 0x1b5e3b186d68dab))) (q (q (w 0x1b6a36cc77f0db1 0x1ddc38246db8df6 0x1c9e3af87668e0b 0x9a371c6e30dd1) (w 0x5404c40278e3a 0x8400d836c8133 0x10ac42e85990dd3 0x1d9c28686e88ecf)) (q (w 0x10ac214856d0b0a 0x1ba6260844b10ce 0x1144215838106d9 0x24a23b3c4c10896) (w 0x6e43b5c2830502 0xea23c3c29f0536 0x1ebe209879786fe 0x1f1620983830751)))) (q (q (q (w 0x1f6e09b813306d1 0x1f7e19b81290569 0x16c42f582790651 0x1f8e2bf86090c02) (w 0x151c14685830655 0x71c4f482ad0552 0x141c28680208fcf 0x1fc612186048fd7)) (q (w 0x17bc4b8832b054d 0x237445c47f38b92 0x1fee19f83588fef 0x99c1a848678616) (w 0xd462f389250c3e 0x13e627c84f30d35 0x24a619f83370fad 0xe924ecc27f0fbd))) (q (q (w 0x4cc09b87db06d6 0xa2c0e282a89413 0xc3418987209417 0x23bc0f2836c941b) (w 0x28462038528941f 0x10ac1b44a138a1a 0x4dc09986b8942b 0x28661898842942f)) (q (w 0x225250dc48f0a35 0xfc1524a1d8bc6 0x108420f8926943f 0x23d647a829a924f) (w 0x1824302823d1181 0x28862f3861e9183 0x23aa511c1130c6d 0x138c28d48eb89c2)))))) (q (q (q (q (q (w 0x4c40098656944b 0x289e14382b48263 0x124421c4a298226 0x28b6270851a9457) (w 0x174c5104a2f8922 0x28962488a249463 0x28ce06281110291 0x181251ac5b90569)) (q (w 0x8643414a378bd6 0x4c32743198632 0x1a0e24a8a2c8c9f 0x28b6079810706bd) (w 0x112a51cc3370e85 0xf7c3024a3b820a 0x28f61c9885687bf 0x18f251fc4cb1119))) (q (q (w 0x16d41594a418182 0x6c01086d29487 0xd0c3094a45907e 0x1a408b814c948f) (w 0x288e08e8a229493 0x1482525c1190569 0x17dc41c4a4d893a 0x17d2527c5650ad6)) (q (w 0xa142dd4a518ad6 0x29562ef85f894a7 0x9343084307860e 0xd8421c4a578492) (w 0x93430a4a5986ca 0xa2c1704a5b8492 0x295a52ec2ad0556 0x290e12482471486)))) (q (q (q (w 0x1a9e20086730d4d 0x24922bec2310af9 0x189c5184a5f8c4e 0x92412382b894c3) (w 0x29462b28a5094c7 0x2952532c22f0bf5 0x193c0734a678606 0x1b406a814e81cf)) (q (w 0x31406084b08c9f 0x1a7c34086370d56 0x15f433b86c494d3 0x159c307457d8aca) (w 0x178c3094a6b8ad6 0xbf41ac4a6d8666 0x147c1f3860e94df 0xccc1ac4a7189d6))) (q (q (w 0x28ee2138a3a94e7 0xd6253ac04306d1 0xaaa53bc3030662 0x1a44c14a79817e) (w 0x9401086ba9307 0x8c45324a7b8036 0x29f61e3843894cb 0x29d253fc32d0c25)) (q (w 0x13742344a75835a 0x13ac3094a81821e 0x2a1619d835a9507 0x1c62543c5e30c21) (w 0xf6426b4a89899e 0x16644924a8b889a 0x2a3e2c3888e951b 0x189c4434a918646))))) (q (q (q (q (w 0x2a4e012836a910f 0x2a561e383cb1099 0x2a5e34d86c30af5 0x146a54cc6cf0b2d) (w 0x15744134a9b893a 0xc0c5394a9d8abe 0x9ac137867494e7 0x2a8619e835a953f)) (q (w 0x1b52551c6271521 0x2054012801b0042 0x1a1e343834a954b 0xa3c079897113f9) (w 0x4fc23649fd90f2 0x187a553c5d7072e 0x179c3138a9111ba 0x2aa620f84389523))) (q (q (w 0x25a555c5eb0c0d 0x1b342cb4aad8c96 0x2ac62f58602955f 0x2924519864f0c6d) (w 0x2ace0108a749493 0x2ad627584e10d35 0x2ade27584e10d3d 0x2912515c41f1455)) (q (w 0x1482522c83f004a 0x129428d4ab987fe 0x2af624e87d49577 0x2afe0828107004d) (w 0x2a4e1c983971525 0x21e2560c0f306d5 0xdf41d44ac3884e 0x2b1e2ee85f4958b)))) (q (q (q (w 0x2b2646583890749 0x218255fc0f3157d 0x105c1d34acb8672 0x15c429b407380e6) (w 0xe9c01d839e8a6f 0x2b3e1c4839e959b 0xa9a568c0f30899 0x1541d04a1f943e)) (q (w 0xe5c09f846895a7 0x2b5e2ed860e95ab 0x21aa56cc5990b1d 0xa9a56dc5850996) (w 0x1f3256ec1050642 0x2a1256fc79f05aa 0x3444e54a8584da 0x2b8e52c87d895c3))) (q (q (w 0x2b9608c83370569 0x15ec1bb86910d85 0x10ec11b803315cf 0x15dc1b9884c95d3) (w 0x2bae032820886e7 0x2bb619a81db0565 0x18f451181dd056d 0xd72511c6750ce2)) (q (w 0x2bc61888aef84e2 0x17ea579c1e10595 0x143c2334af58aea 0x2be60e2820e95ef) (w 0x13524c4c1191311 0x74226ac4db0772 0xce41ac44db86fe 0x2bf61f9839a95f7)))))))) (q (q (q (q (q (q (q (w 0x238257fc5d51315 0x18b430045238a46 0x10ce21985d091c3 0x16c2580c57f0c01) (w 0x4ec2354b038b02 0x4ec477846c960b 0x2c2603b836c960f 0x212a585c4e90a35)) (q (w 0x1540b04b0d8252 0xe0426d4b0f82b6 0x2c461fd83a289b7 0x1a36318868d06ed) (w 0x151a589c97103a1 0x147a58ac5830396 0x109c2364b1789d2 0x2c6e07786b89633))) (q (q (w 0x112258ec05d03d1 0xdfc2244b1f884e 0x2c8e20985b09643 0x2c6a592c10113e9) (w 0x137c28d4b1b8202 0x29941ae4b278926 0x104c2984a658622 0x11d423c843a9653)) (q (w 0x69c0d482b288f3 0x2cb6090845a9657 0x64433a865f02cd 0x1b9c1ad809d04e2) (w 0x1c943b2819b029a 0xd941b18b2c965f 0xd9406b843c9663 0x9fc14d4b3386c2)))) (q (q (q (w 0x2cde19c87f8966b 0x112a59cc0b708d5 0x52259dc4490082 0x12ac4384b3d81a2) (w 0x2d0624e8a58967f 0xab4153828f14e9 0x2d1606781489687 0xd6a5a3c43d0fb1)) (q (w 0x13ec22f4b49866e 0x2d2e068896e88bf 0x1d0a5a6c0b106bd 0xd941b1845b0252) (w 0x2d46273897c969f 0x2d325a9c4ab14b1 0x15643f44b4d81fa 0x2d5e209852896ab))) (q (q (w 0x11425accb310fb9 0x1d0a5adc1030702 0xc2c3924b5d8232 0x1eb4081827f0536) (w 0x2fc0588a2d06be 0x189c59b835896bf 0x2cde303860105fa 0x1f925afcb5f0895)) (q (w 0x2cdc2bf8b6196aa 0x2d8e3fa84810916 0xbf451cca3906b1 0x1204245862d0c0a) (w 0x2d9e5a6844a96cb 0x14ba5b4c4810912 0x43c235452f8832 0x2d8e5b187c296d7))))) (q (q (q (q (w 0xc44336809d1559 0x29dc531814d0322 0x1d941d7835b06b2 0x46419b800d0fda) (w 0xd941b18872813b 0x664209852a90e7 0x12042438b530e4a 0x1c941898b3e955b)) (q (w 0x2ab43ec4b6d8332 0x2743a14aad96d2 0x2dbe381809d82c6 0x2ab65b187c3155a) (w 0x1f725b8c33710d1 0x2da43814b73969e 0x1f845a087d9013a 0x2ab63e18b63155a))) (q (q (w 0xd941b1810f08b5 0x2da6313860496c7 0x194404680e502f9 0x1d9454f82730c92) (w 0xeac00880070fda 0xa341478174800f 0x1c3ca82db054e 0x1c9418583010f5a)) (q (w 0x8bc443848f099e 0x58c1ac835b05fa 0x1e5a68435028e 0x23616d81c70559) (w 0x3961b283631265 0x1f0a0bec30d06b1 0x71c1034649969e 0x5fc1808724969b)))) (q (q (q (w 0x192c05280a70cda 0x27c3738097010a 0x1d941d7851f07f6 0x8bc134800d0fda) (w 0x654125809506b2 0x21619b835b02c6 0x19b414281f30565 0x1e5413980970c96)) (q (w 0x654117824b010a 0x1d941d7835906b6 0xcdc0b1800d0fda 0xd7c43c87ac810b) (w 0x21bc3fa80b7061a 0xcdc1ac8427000e 0x221c3fa40078e86 0x1f645718b41091e))) (q (q (w 0x1fe41ac82fd000e 0xcdc04284dd09de 0x294a003c7e10e86 0x2561b3836505d6) (w 0x1f0c32480070fb9 0x109c5b34007955a 0x6c0478188812f 0x5fe3f7835f02e2)) (q (w 0x14aa0c4c19902e1 0x5fa0f9c5090806 0x7cc1af817101ea 0x7ce139835a82ff) (w 0x21c19c87950dce 0x27e40ac87f90116 0x5fc05880bb016e 0x148c316852882ff)))))) (q (q (q (q (q (w 0x945b6840b0fea 0xbe44fc846f0ff2 0x5cc05d80b705e6 0x1f640bf81990312) (w 0x117a04bc7ef012e 0x5fe094836506c6 0xbe61b2836308b5 0x14042dd86ad0bc9)) (q (w 0xd6419c832f0562 0x239c5718b5302f6 0xd9c1b08365075e 0x5ee22b87d90762) (w 0x2ab4003809716e5 0x143431040978f86 0x2ec59c42b18b32 0x142c2e985310312))) (q (q (w 0x2ee3a188730fba 0xebe012801b06bd 0x1fbc1ea845f880e 0x2ee31580ba8a47) (w 0x1c94325c31310e1 0x123c26084c30fea 0x25c29180bb0ff2 0x1e3e18aad000e)) (q (w 0x1f6405dc48f14b1 0x1132003c097000e 0x9040e7409786fe 0x1ab6045815c8a47) (w 0x181a22fc41108bd 0x2b345674873899e 0x2c8c209858514b3 0x2ce65728742959f)))) (q (q (q (w 0x1fd43e1800716dd 0x254117857c96a7 0x1d941ad83590a82 0xeae1d5836706c2) (w 0xeaa2bec5e711ed 0x71c11487e5048a 0xb840da81c1066e 0x5a415382ab0e86)) (q (w 0x1f0c3f78769064a 0x5a605c80b10be6 0xeac1ad824b0321 0xb840da81c70fca) (w 0x46417982a70556 0x58c3a18173066e 0x1c0c05c80b10f86 0x17cc0038aad02d2))) (q (q (w 0x9fc59c40b996a6 0x1c0c05c81698f5a 0x2d6205cc7c3000e 0x130459d824b884e) (w 0x71417043ab86be 0x5da5b3c2a70556 0x1c941928b67051a 0x1eb421e80bf01a2)) (q (w 0x1f641b083651666 0x1c0c55683ab0e06 0xd7c5a987c3000e 0x123c44341778172) (w 0x1c94192843515c6 0x2ccc3d683611696 0x8bc18c43ab8e06 0xd64521809516eb))))) (q (q (q (q (w 0x1fe419c8b7786b6 0x1d945998b4b0756 0x1c0c2f983610fda 0x2d9e5168b668757) (w 0x1eb443ec27f10f9 0x5d417b82f316ce 0x1f643818aad02f2 0xd7c0bb87e10756)) (q (w 0x2d4c3e180070172 0x133c1258b5e8173 0xeac3ec80b90e4a 0x1c0c5a981770fc2) (w 0x16ea003c7c3000e 0x2e61b383650bb2 0x5de23583f308d9 0x292a125c17f0e85))) (q (q (w 0xf6422642f784fe 0x2a2c22543ab8896 0x2a2e134820e9497 0x117a556c33702f9) (w 0x27643ee445f8fde 0x1fe25a9c50b0e86 0x13745a98b5f9376 0x2de619c861096a7)) (q (w 0x1d0a5bdc34705ed 0x17c2354b7d89f6 0x101c0104b7f88ce 0x3e40b84b818822) (w 0xe661cc84689707 0xad25c2c57f0a8d 0x825c3c27f0672 0x14cc24383f10822)))) (q (q (q (w 0xdfc2a24b898a5a 0x2e3619c86149717 0x28f43fc84ef0e85 0x123c240851b0042) (w 0x109c3f783ab0896 0xd641288b74971f 0xcdc0c8828506b6 0x1fb43b2898915ca)) (q (w 0x2d0459e8b330e86 0x1c0b18b8f0fb2 0x52405f86490fba 0x28fa0c8c7c30e06) (w 0x122c0ba4251884e 0x2d740c8448b8bd6 0x23120c8c7c30e06 0x9fc2dd4b5d81f2))) (q (q (w 0x1d0a5bac36706ca 0xe5c23484dd010a 0x19243ee81910272 0xea2042c7c3000e) (w 0x16643104191880a 0x2cc458f87dc971f 0x5ba5c8c51b091e 0x2cc43814b9385e6)) (q (w 0xca424488831663 0x1804179824302ea 0x5d6260848b0c0a 0x92e314824b0ff1) (w 0x1f0c003801d02ea 0x2e4a0bac0850fc2 0x5ec17c4489803a 0x122444b87f902fe))))))) (q (q (q (q (q (q (w 0x1c9405d836506c6 0x1c0ba87e10fb2 0x14b205dc0850f86 0xd941b1845709ba) (w 0x2ec0cc84c90fc2 0x1f0c12580850fc2 0x1f0c59880850fc2 0x5d624381708177)) (q (w 0x5c65b2801d02e1 0xce43f6876516ed 0x5fe31687e082f7 0x92e2de85c716fd) (w 0x132429681810c09 0x1f740b8824b02fe 0x1c04287e10176 0xcdc0c941718f86))) (q (q (w 0x5c426e87430232 0x58e3e181630e06 0x624264862d1711 0x743f7848702ea) (w 0x1f740b181391126 0x2143f080070176 0x2dcc09c88e88177 0x1eb20b1c7f516de)) (q (w 0x11a45a9817501ee 0x7409c839702b2 0x2e0c3ec417180ee 0x1f741b080bf11ce) (w 0x1c0c00e818902e2 0x17c4ff4171813a 0x62403b817102b2 0x743fa809d0e06)))) (q (q (q (w 0x2143f080bb02c6 0x14aa003c7c3000e 0xdec1d040858816 0x130c571409d8816) (w 0x286439240bb891e 0x1f0c3a1819902c7 0x5d612f85a682e3 0x22942bf892b1646)) (q (w 0x104c0b887f50c5a 0xdb20b8c7ef0ed2 0xe41cf842b00b2 0x1ebc1bf8b21122e) (w 0x7ca0bfc7690826 0x1c940cd86e7066e 0x1d0c08c814901a2 0x62a0bfc17f0fb2))) (q (q (w 0x66c048833714de 0x52405f80d10e4a 0x1d0c3e180070232 0x24448b87d88123) (w 0x71c2a385830a92 0x5c4381817f0f2a 0x2d7c3fa40918f86 0x14cc26e862d0c56)) (q (w 0x8422f417f8a56 0x626209817e8303 0x6220c5c37f08a1 0x2f2048c7c30122) (w 0x172c2e6813501d6 0x1dc1cb83a68327 0x14ca0c9c19306be 0x5fa22fc41302e2))))) (q (q (q (q (w 0x117c31587f916da 0x1f0c2a188e10fea 0x172c44187d90b8a 0x14aa22fc4130122) (w 0x64c0b8839b07e6 0xe7c1d480590102 0x244003841308be 0xcdc04a8b2e82e3)) (q (w 0x1b9c08c8843150a 0x344392819b0e86 0x443f68365087a 0x6243e183b106c2) (w 0x463e181710e06 0x172c0088b210fb1 0x10bc05e40118122 0x24609a80eb051e))) (q (q (w 0x25623788e90041 0x2d820b8c42b0895 0x58c3a140118022 0x2b8c26087f50176) (w 0x64e01083ae82c7 0x6021d7c57f1561 0x58a0c0c4070fde 0x4600887c3091e)) (q (w 0x16b20b1c7ef0325 0x4e41cc419384ba 0xec604087c48733 0x4e41cb809d0129) (w 0x10ac04b409580ee 0x1044263817e813b 0x1c940cc818888bf 0x2b8c21e848f01ba)))) (q (q (q (w 0xd841b28b330e06 0x1f0c00887d90f5a 0x141428481628313 0x122e19c83568913) (w 0x14b60cc8b390e05 0x137428284570fb9 0xd8c5ba85d9091a 0x604214800706ca)) (q (w 0x14b422f84c302fe 0x1f0c00887ad04fe 0x17b4246417f8312 0xc2c51c41818a0e) (w 0x443d6817f0e4a 0x2041d040118f86 0x626076835e82ff 0x1d0a22fc30d0bf5))) (q (q (w 0xc944f1452d89d2 0x221c3fc45438bce 0x1c940bd848f064a 0x10d41b08b4b15c6) (w 0x1f843e18b410fea 0x23a659987ad0022 0x2d9a51cc4050b5d 0xcdc572827d14de)) (q (w 0x1f643e181470e86 0x15640ef4ab191d2 0x1e540e386690fca 0x8bc0f882ab0cda) (w 0x298c421814d05fa 0x2b944c4828506b6 0x2f40878743066e 0x28b4558835f051e)))))) (q (q (q (q (q (w 0x1c00687ed0eca 0x23a43ec84270f86 0x7c60e38b60801b 0x7c43ca80971539) (w 0x2ac647487d9084e 0x72c26d83970749 0x23a43ec8795153a 0x53c03281f1001a)) (q (w 0x12320f8cab1017e 0x58c24784dd0496 0xfec20285210a3e 0xe5c03c88cb074e) (w 0x109c00887e1000e 0x92e00688e90fb2 0x2e442df84dd16fd 0x1e5454e837f122e))) (q (q (w 0x1f843e181f10496 0x23a43ec84270022 0x5a43e18b59001a 0x1dc1d2400d8f86) (w 0xdfc1cf41698776 0x92e1c9840503e3 0x16a226dc1b50a99 0x62404b48e98b3a)) (q (w 0xea42e583950072 0xdfc2a2854d073e 0x1c0c5b084050afe 0xcb41ac4189801a) (w 0x12e40c481629563 0x4d41af41898996 0x146c3f04b2f8272 0x2ce62478b318022)))) (q (q (q (w 0x11ac59780fd1221 0x13745b984270ba6 0x1fe400687031672 0x1fd43e18b750bb6) (w 0x6265aa87e50312 0x21e4597889306bd 0x1c0c00384270122 0x2dcc59884dd001a)) (q (w 0x123c0c487ad0f86 0x1c21c87d8800f 0x1e1b08365091e 0x1fa41bf85590fc9) (w 0x1c21384490313 0x1f843fa8b410fb2 0x224e3e18b730022 0xc94443817b0ff1))) (q (q (w 0x10d424f8ae282f7 0x22da008c0110fc2 0xbf4421491181fe 0x440bd872495c7) (w 0x1c0c14b89110fb2 0x1f742f98007001a 0x363e188930c92 0x1eb413f80b9166d)) (q (w 0x15fc00387c3001a 0x2c7a003c89316c2 0x27440b4400d86fe 0x1fbc3b48a9302c6) (w 0x127c21f4011800e 0x3a407687250fb2 0x1f8414980bd017e 0x2a9c243848906be))))) (q (q (q (q (w 0xd94008842d08d6 0x1c09d85d706c2 0x15743f440119232 0x46008808b0f2a) (w 0x122405cc42d08d5 0x1c2eb840b02c6 0xb642ae8794817b 0x5a600381638fd2)) (q (w 0x3f4392896f0fb1 0x5a40ae80bf01ea 0xe941f780bd0fc2 0xd8400880810752) (w 0x2d1a008c0070276 0x172c2a240bd81fe 0x152401c835e82f7 0xb242e6829300ae))) (q (q (w 0xb3a243c007059a 0x148c2a244898526 0xea2291c5cb0a92 0x14b422b46498826) (w 0x443ee836506c6 0xd623b4c7e10a5b 0x3fc3d687c38616 0x115c0c7843d0fb2)) (q (w 0x2fc3a1872508b6 0x2d8c0af815d0332 0x5a41b0836506c6 0x63e3b480110fba) (w 0x1fd439280bb112d 0xd6417e830d0616 0x1c2ea8487065a 0x2ec5be87f88177)))) (q (q (q (w 0x1f741b184570ed2 0x63c0b483650022 0xd9405f80bc8023 0x9cc37340bb86c2) (w 0x71c0ce835d0f2a 0xa9c154815b05fa 0x443d6828b0176 0x463b48169000e)) (q (w 0x154099808106bd 0x46003818f0022 0x57a05dc0ed0139 0x229205ec13700ee) (w 0x175c16941698c5a 0x15fc3138600831f 0x22c1d444878bce 0x1e54392c4130dcf))) (q (q (w 0x1f8400887e50abe 0x3fc15440118a5a 0xec020815c8a5b 0x224e2eb89b08ed3) (w 0x181a008c1890021 0x1ab43ca4189891e 0x116c3ee4b1f8aba 0x2fc58f810f0276)) (q (w 0xd841b28363087a 0x1fa400887d9000e 0x71c07582a88023 0x2cbe045815e963f) (w 0x42546c50d1519 0xa9a008c00702c6 0x71c498416385aa 0x101c56c4b3185aa))))))))) (q (q (q (q (q (q (q (q (w 0x1b2a56cc62b076a 0x201c010801b004a 0x3ac07d86ca966f 0x71c14682a49673) (w 0x2d4e20e845a968f 0xea41fa80590735 0x10c0e74b55873e 0x83c12d820a96b3)) (q (w 0x8a449d8aaa96bf 0x32c06f82629557 0x2d8e24e896a96c3 0x6c01080250db5) (w 0x3cc3204b658e26 0x237457f46418856 0x90c177822895ff 0xa6a5b3c6050c02))) (q (q (w 0x10b457b476b8ed6 0x46c22c4af78ba6 0x11a25b7c41d16db 0x12fc4464b738276) (w 0xa6411a85fa96eb 0x14c22d4b77862a 0xe425bec12b056e 0x139c4804b8387c6)) (q (w 0x13a439c4b898672 0x6a44d64b919096 0x1b825c9c75d034a 0x27c0ca4087810e) (w 0x1b84491833f02ce 0x1a040cb85e50cba 0xf8c1e4871b0d36 0x2c5c28d897d144a)))) (q (q (q (w 0x6a420e85bb08ae 0x1d9410a81ab001e 0x240204fc4e90f02 0x1de20b3c4fb067e) (w 0x15742ac87591662 0x1796277851a832b 0x22b232ec13b08d9 0x142c5b94765827e)) (q (w 0x22b619f87388f03 0x2dce16a80fb1415 0x2e5609b81330d65 0x82c0e385590ef1) (w 0x3ec35981e500ea 0x6543be82d501d6 0x15643be4b978efa 0x14dc17a4b998ef2))) (q (q (w 0x68c0e081c70452 0xbbc15242f58f06 0x83a5cdc2d50516 0x8a4152823b12da) (w 0x68c05a82f51736 0x2fc5cb86f90f06 0xb5414582d104c2 0x8a411d8a1e85eb)) (q (w 0x71401b820f1736 0xb440f282f50d66 0x1e0c0d182cf04c2 0x52217ac2d50516) (w 0x1be417a8b9b821e 0x59a17ac0bf172e 0x2e7639c81678236 0x17542eb878d0ee2))))) (q (q (q (q (w 0xbd65cb86f905ea 0x1df205bc0b70285 0x16aa0cac2f5032a 0x1a5436442f58826) (w 0x1df62ae877c8d93 0x1d625cbc1890871 0x6560ca877d8efa 0x6c01080250d65)) (q (w 0x2e7e0e589748d67 0x25a5d0c1ed05c1 0x172c48b4ba3884e 0x2cac19b8738974b) (w 0x2ea61fd851e974f 0x2eae2ed84e70c1d 0x21b2588c0651621 0x15ec2fb486d893a))) (q (q (w 0x2ebe19b8b2a975b 0x6560ca8ba70ec1 0x2e4a4fec42b13f9 0x166451c4b93832a) (w 0x2e9e14882ca9473 0x2ec60ca897f0eb9 0xa624c0c48f1301 0x6a40cc871b0616)) (q (w 0x227c0ca875d034a 0x37438d4bb38c5a 0x1d7424784c90876 0x2e4c3c48bb3032a) (w 0x2ece5d886f9083a 0x2e460ab810f1721 0x7da5dac7750116 0x43c0ab806506aa)))) (q (q (q (w 0x6a40d38b2b056e 0x2e540ad4157834a 0x55c3b08b910102 0x6a45da87590532) (w 0x1dd40ca875d034a 0x1574349839082af 0x139c1f484df0d42 0x854005845b1096)) (q (w 0x1a721aac41d1726 0x139c27484df119a 0x2e10a800f0016 0xf741c4857f0c0d) (w 0x10e4247818d007a 0xe8a01ec43506e2 0x2c22b8ba90716 0x1dd420e8b9306aa))) (q (q (w 0x7dc13980868017 0xabc01e800b00ca 0x17645c98789034e 0xa6417e81ab0b76) (w 0x1dd44a3871b034a 0x2ecc20e81950eba 0xb740d48bb10df2 0x2ecc0ca81570eb2)) (q (w 0x2e62005cbb10df2 0x25043c6862713c6 0xbf400582d90ec2 0x6940d381570532) (w 0x16ec2ec8b930f12 0x2ec437c81ab0352 0x10740ca875d1766 0xf604f87388017)))))) (q (q (q (q (q (w 0x1d740d281a90539 0x27e05f8087832a 0x2ecc3ba803d0016 0x2e5c98bb10df2) (w 0xc2c30284cf0e35 0xf60ca875d05fa 0x2d720abc08b02b1 0xc2c01e871b0b8e)) (q (w 0x2c3b68b930f12 0xa6437c81950eba 0x6543ae81a50352 0x2e4c3168788807b) (w 0x17842dd418d807a 0x7de0d581a90846 0x146c10ac3c90961 0x1e3427381f711b2))) (q (q (w 0x38c32986af0c4e 0x1dd404382990616 0x140d4803d031a 0x2e4c3c481a5001e) (w 0x160ca875d0016 0x16cc499400f973a 0x2da201eca7107c6 0x33c17e871b099e)) (q (w 0x1e342f3829d0532 0x6940d48005001e 0x2e4c3c4800b0eda 0x1aca002c1950eba) (w 0xadc3b0400b8f06 0x6a40d3810f0276 0x1df2007c0050ee2 0x21c05f815b05b2)))) (q (q (q (w 0x7de16c86ac831b 0xd6c37082730eb2 0xc2c38d818d032e 0x6a404380bf0532) (w 0x1d840ca875d034a 0xbf414c418d9656 0x2c2c2888f06ab 0x6940d485110a1e)) (q (w 0x6543ae80050ee2 0x1a4e456878c8ca7 0x1a4a329c18d0ca6 0x194c0c6832d14c2) (w 0x63600780050ee2 0x1d74267897f0ed9 0xf4c0054653832a 0x9dc2d485b10b3a))) (q (q (w 0x151c2a28043039e 0x17142f483271276 0x68c2bf8b01114a 0xd52349c1950f06) (w 0x6543ae81a50352 0x1be4329869286ab 0xdc42a04693831a 0x35c3b68427089e)) (q (w 0x6ac0d28087017e 0x6543ae80050ee2 0x1de41aa86090aea 0x63437c86530d26) (w 0x6ae2c38608834b 0xd562c284110b61 0x69438d80cf010d 0x6543ae818d0df2))))) (q (q (q (q (w 0x67420c8530831b 0x2e4c0c68788833b 0x244c0fb8760831b 0x3e0d481a7001e) (w 0x6965c988c50f11 0x33c3b6871b084e 0x2fc00786f91762 0x6543ae80050ee2)) (q (w 0x27c0ae400f810e 0xb64507809f80fe 0x1dc421781a30276 0x2ec437c41a7800a) (w 0x1dc4213876d034e 0x69438d41a7800a 0x69c04380bf019e 0x2ec43b681950eba))) (q (q (w 0x79404f83b6810f 0x22e4164800b0526 0x21bc30c850f0a22 0x21c37c813b05b2) (w 0x143b881a3034e 0x16007878d031a 0x1ce40028baf0ec1 0x4438140058efa)) (q (w 0x3e1b385348017 0x2ce2008cb330015 0xb54505408781fe 0x6363158a12813f) (w 0x150a0cac5d70ec9 0xb6c58f41a38c4e 0x69e2f387f2834b 0xdca0d4c02313f9)))) (q (q (q (w 0x175c58341f7894e 0xdce1df8ad886cf 0x2a421dfc62b0dd1 0x18b456744198baa) (w 0x69614781a48a6b 0x2b222a0c4a71529 0x273a2a1c3a50082 0x126c1d94619815e)) (q (w 0x33452046538922 0x9455940cd800a 0x41443288be8d27 0x14346469d899e) (w 0x1a8631489248d1b 0x10ea297c62b0a5d 0x1ace30086af891e 0x1b0a370c5370ba1))) (q (q (w 0x105429946c38d4a 0x109408a845a8a67 0xb9c17482b28dd3 0x1c0e090814a8df3) (w 0x174238dc82b14f5 0x182239cc5e70baa 0x1c6a3acc5870646 0x25323aec4b5098a)) (q (w 0x24942cd824316ce 0x18042c2871b0a0e 0x20ac546875d112e 0x6723aec5e70ef6) (w 0x45422c47618a16 0x1d40f2820a8ecb 0x4e409a86d28edb 0x1dd62af87a88ee3))))))) (q (q (q (q (q (q (w 0x43600e80150219 0x20f433f86b10a01 0x41c56047798ff2 0xada3c1c44b0efb) (w 0x10e2143c125050e 0x3823c4c4a712b2 0x38600286310c9a 0x1e3607f8b130a59)) (q (w 0x1fce27784e91031 0x1fcc3a484e70ead 0x13ec1a389008fe7 0x4ac07048658252) (w 0x58a456c121024a 0xc442fc41638516 0xacc027812e917f 0x16423448cd856a))) (q (q (w 0x13c430748d980aa 0x13cc22c49018bc2 0x217c30844f38236 0x256634c83909227) (w 0x1427884f7114d 0x214e140885292ff 0x146a4e7c5cb089d 0x27521e4c51f0792)) (q (w 0x143c349d5800a 0x18c600286308f0f 0x18d2009c0050025 0x144934635800a) (w 0x98e0028262924f 0x18f231bc0050c6d 0x1433a463d800a 0x19de00286768ceb)))) (q (q (q (w 0x18ea338c0050ce1 0x14336463b800a 0x86600282188cdb 0x229a098c0050261) (w 0x1454f48a7800a 0xc66002831893fb 0x29a2505c0051491 0x140734a0f800a)) (q (w 0x284e0028a2281cf 0x2d823b5c0050ed5 0x3c435c4005800a 0x1d40f2820c9447) (w 0x18f433581de9483 0x1f342ac87ce9493 0x1c5416c87d494d3 0x2a4634086aa94f7))) (q (q (w 0x18f433a4215842a 0x1a9c13888a6952b 0x2ace0938458953f 0x17ac16781e10451) (w 0x16aa560c5bd0b92 0x1912564c2410472 0x199a322c0710c62 0x1c12567c1bf0c7a)) (q (w 0x2084012801b0042 0x161420685a695b3 0x2c4e13183b2960f 0x2c7e26884bd16c9) (w 0x10bc2eb813d08d5 0x2cce2bf85b09657 0xdc59cc3d50741 0x2d861bc83ab1676))))) (q (q (q (q (w 0x2da61068039040d 0x224a5c8c2d704c1 0xc456748938276 0x1952567c2990536) (w 0xb544af46558c6a 0x38605480e09727 0x2e5627284df0d3d 0x24f25ccc24d0b2d)) (q (w 0x24f616487f703c2 0x27d607d82d713e9 0x269a312c8dd0c49 0x3f422849a78616) (w 0xdc1d04b9d8702 0xad25d4c38108a2 0x2db25d7c27f0242 0x15b45c54bb189f6))) (q (q (w 0x1a541c84b8b8ae2 0x4ec16746958d3e 0x57c05781609767 0x211c27a89d4976b) (w 0x2c741664bb78c22 0x3f40b04b1d8596 0x256613189589773 0x2eee41d88730e65)) (q (w 0x2ef615b85b91659 0x2d662a38b590a89 0xdaa5dfc12508b1 0x1744ed4bc181da) (w 0x4d4076815c80bb 0x2f0e09d815e93b7 0xdaa5e2c4e90ea5 0x1e325e3c0410162)))) (q (q (q (w 0x2c4a3c6c28b05ae 0x22442a34bc987ca 0x15b411382231056 0x28d459642238ae2) (w 0x109c59d42278242 0x28d6477846a9123 0x2eea5e5c3370ea5 0x15cc17e830b061a)) (q (w 0x26043034bbb8ada 0x20ec403841d0a8a 0x15cc17e830d1776 0x9a41ae85710ada) (w 0x4e409a868a979b 0x2fc06b871302ba 0x7241b8848f0882 0x151430381ff0402))) (q (q (w 0x2eec41d88070a8e 0x205448682fd061a 0x15c42b68573179a 0x15c42ac882a8ae3) (w 0x156411145719066 0x20cc2b885738f7a 0x15645c5882a8ae3 0x2eee1cb80729717)) (q (w 0x2f36419855d0f49 0xc4445345718ae2 0xcb408782d2979f 0x2f4e332867097a3) (w 0x2f562ee84970be9 0xa9a5ebc5db0bed 0x124c4ea4bd981fe 0x2f760da829e97b7)))))) (q (q (q (q (q (w 0xa625efc41d0871 0x30c5094be18376 0x44c0a44be381a6 0x2f9e140829897cb) (w 0x183a5f4c2850565 0x2aa25f5c4eb0b26 0x18ec35f4bed892e 0x12745c5880697df)) (q (w 0x104c41088330a42 0x15b42b785ab07f6 0x15744194bf18ae2 0x2fd627b83b297e7) (w 0x22dc40380d70ae5 0x20cc247814f017e 0x14347843c8ae7 0x1ef424d8653124e))) (q (q (w 0x15645c58223100e 0x1bc403580671066 0x1fbc2b184170ae6 0x15b42b785710b56) (w 0x11d427584e7102a 0x16ac1fd85210a3e 0x189c316883f1042 0x20ec2b8856d0ade)) (q (w 0x15bc5f88bcd0b52 0x15ce38985710ada 0x14aa378c333150d 0xc441ae4713882a) (w 0x45408f82629077 0x177c18285f6907f 0x2fde1b888e697e3 0x484026804b1779)))) (q (q (q (w 0xcf41998674977b 0x2fee20e878897f3 0x267a0c7c353031d 0xe742a643538206) (w 0x15b42b782f4873b 0xa62410c8210ae2 0x229a4cfcacf045a 0x218c3ef43e787ce)) (q (w 0x2ae25fec4e90252 0xcbc3384ab98942 0xd5c0f7893897ff 0x300607e815c83df) (w 0x4e46680130cad 0x195e4d385b9128d 0x1a2c39980e90d59 0x22c10781c90cae))) (q (q (w 0x156441582230f7a 0x15c416c8a411066 0x88e5e688210ae6 0x127c29083fb0b55) (w 0x20842b8856d0ade 0xb6c07b86ac8adb 0x37c31b456f8ae6 0x228433881231057)) (q (w 0x2bb411782ff0ea6 0x20cc1ad8359036a 0x1fbc2b1808b0412 0x13c13f85730ae2) (w 0x2f2c49c81d510d2 0x15b4399856f0f7a 0x88e5e682230fa6 0x88c0878bc508b1))))) (q (q (q (q (w 0x2be22b1c821083a 0x1a2c03f857105b6 0x1e941118139026a 0x15cc2b1881517e6) (w 0x1d4c0878b708adb 0x158c40a813b0fa6 0x15b43de82230ae6 0x201c5c588328447)) (q (w 0x47c0a542238446 0xe3c22d456380d2 0x15be41f82630adb 0x20da2b8c62d11ed) (w 0x207439888350afa 0x20bc2ea875c8ae7 0x15f63e6881b105a 0x115c345c3eb15ad))) (q (q (w 0x1aac257473389ee 0x25b41d244af8d02 0x2e0c22b46818716 0x47c034814c8d57) (w 0x125c2ee85f88ea7 0x1e9608d873c8ebb 0x19ba2bcc5790bed 0x20fc32942ed85da)) (q (w 0x1afc2ef8bac8f7b 0x1fbe2ef85f68fa7 0x1a3a403c02f0d19 0x116c0a583e9005e) (w 0x2086017814e902b 0xf3442584791029 0x11e620e843b087a 0xae240aca7d0a41)))) (q (q (q (w 0xce448988338aaa 0x18d44ac86b10a02 0x1340a646b187d2 0x15ac4ca48cd84c6) (w 0x35c39f48f78aca 0x2be6012872694fb 0x19ba5c5c11b0e7d 0x8457c466f8c7a)) (q (w 0xf8c28f4af98036 0x15e61888578975b 0x1b425e2c413073d 0x141c5b24bcb80ee) (w 0x3dc16b88da979b 0x300e16b88f297e7 0x1edc31485e71601 0x30163da87bf0f82))) (q (q (w 0x4b23f7c3030fdd 0x194c347865b0006 0x4b624883cd0016 0xb3232dc22313ed) (w 0x27de2de85d914fe 0x16ea53fc28b1805 0xa7a601c56b0ad2 0x291a603c1b70612)) (q (w 0xb9c3094a478bc6 0xc3441c45e38bc6 0x66444f4c09949e 0xb4e2ea82d29817) (w 0x303625384970d3d 0x2f9a607c57f0a99 0xcec3384be7860a 0xf343464c118662)))))))) (q (q (q (q (q (q (q (w 0x152a609c43b087a 0x16d42fa454b8bfe 0x1edc24387be982b 0x2f745034c178f82) (w 0x2f762bf88a505fa 0x253449282ef1151 0x15140d6823f0b7e 0x179c4f1857f181e)) (q (w 0x132460548a98446 0x2fd62788bf49817 0x199a60cc62d0f69 0x30761bb8c1b8d22) (w 0x2be260fc1370da1 0x301425a84c5151a 0x88c3da87c10c52 0x30161fa85a695f3))) (q (q (w 0x1f2a610c5c50a89 0x4945134c238c5a 0x30960198958944f 0x8a2613c58d039d) (w 0x88c04c42298446 0x23ee11188fa8133 0xc8249dc2231275 0x88c2c743218446)) (q (w 0x233e11188ce8b1f 0x24aa46ec22311b9 0x88c132492b8446 0x1fde11187f684cb) (w 0x230200dc2230035 0x88c01048c18446 0x9611180248043 0x10623f5c2230fd5)))) (q (q (q (w 0x88c56e44198446 0x2a4e1118a9295bb 0x2d9a04ac2230129 0x88c57f4b678446) (w 0x2e061118b8095ff 0x1a4a555c2231555 0x88c31246938446 0x24f6111893c8c4b)) (q (w 0x20e2111c2231581 0x2a432a4ac194a2 0x177c5294c298016 0x30ae00d872694a7) (w 0x386005812701c1 0x1b5a093c3350ce9 0x1bda616c01b004a 0x943684c2f89f6))) (q (q (w 0x102c2018a449863 0x9401086d88817 0x9fc5be4c338036 0x30aa61bc005186b) (w 0x151a61cc0250042 0xaa261dc1c30b06 0x153261ec1b1035a 0x1ae261fc1c30b06)) (q (w 0x58a620c01b004a 0xa341a8426584ca 0x35c3804c438b86 0x29f437b4c458f56) (w 0x30de20e8c3694fb 0x30c2623c5b50531 0xd5a618c01b0042 0x312614c8acf045a))))) (q (q (q (q (w 0x312e17f83090ce9 0x26ca626c3130e3d 0x311c2fc49b38332 0x314604589fe989f) (w 0x1bfa454c6271151 0x25464a886f501ba 0x1b7a471c8e30e31 0x2bca36fc719032e)) (q (w 0x19c0a64af391ba 0x315608d814898a7 0x8a245ec1371179 0x29f262bc27704f2) (w 0x46c5a24a7d852e 0x316e33081be98b3 0x147a5c9c1c71725 0x30a2588c14f1622))) (q (q (w 0xfdc2894c2981be 0x24f2289ca211316 0x97c495493d91ba 0x2c1c30185b118bb) (w 0x16b2583c585081a 0xc744958c570b36 0x1614300860307aa 0x8401346038bce)) (q (w 0x1c0262fc01b004a 0x23cc3b149c5938a 0x1b6a479c1b1035e 0x318637a80ef0202) (w 0x1f52631c3710e49 0xd46094c1f983e 0xc240de829898cb 0x31a6606843898cf)))) (q (q (q (w 0x3102635c22d06b9 0x29ec5974c418042 0x846164c6d828e 0x31be4e38736985b) (w 0x77a638c11b0ead 0xf8c1d94c73849e 0x147c51783c9107e 0x31d61b184e701aa)) (q (w 0x98a63bc9fb0e79 0x1cc263cc0c501aa 0x1cba63dc83511b6 0x1cfa63ec82d11b6) (w 0x280263fc6ff02ce 0x2e641ab4c8197f2 0x295c1ab4c838c22 0x2c042bf8c20990b))) (q (q (w 0x32260cc8156990f 0xa7414d8233037d 0x26ce07b89b29917 0x323639680d10e15) (w 0x10744258c7508ad 0x12be1e684ae98eb 0x25d2647cb0b0e7d 0x16742d64c918386)) (q (w 0x324e49585ff04ee 0x2c0264ac4e71095 0x16341144c978c5a 0x25d64ba82288b1b) (w 0x22ee04588bb18a1 0xe241f983b90a29 0x1c9462884130a52 0x13141c443b98c5a)))))) (q (q (q (q (q (w 0xe221dcc7250772 0xe2631487250c06 0x24ac5a389e712e9 0x25d6105820f04b6) (w 0xab25a3c1c70116 0x207264cc0f70642 0x25d264dc73116a2 0x25624bac1c711ca)) (q (w 0xcf44234c9d80a6 0x32560908c94993f 0x328625b84c70049 0x1cfa651c04b0c89) (w 0x101c6494ca5866e 0x1fc03a836e994f 0x71c0d28975170a 0x5160a287689953))) (q (q (w 0x32ae2cd827713d9 0x16062c0837b0a99 0x30e2656c3950041 0x3212657c4b5098a) (w 0xe2c22b4c85867a 0xfbc1cd4cb1874a 0x1532659c3a50752 0xb3265ac1c90706)) (q (w 0xd447a4cb79562 0xadc1f48c9c9973 0x327620e845b1096 0x7aa4e9c9d306d5) (w 0x83c1058cbb84b6 0x129c24b88a6997b 0x2fbe5f7857a997f 0x1462660c6371821)))) (q (q (q (w 0x10342d846ab8d56 0x263e090898e9987 0x2c4a662c4ab0de9 0x10f2589c38f071a) (w 0x331e14e8c13006a 0xc664c49b0d1d 0x331e663843d0876 0x6fa000c0011991)) (q (w 0x12bc21d4bd397a6 0xdd43de44af887a 0x1ef620e843d0876 0x2e12093c32f024d) (w 0x1a4a664cc970b8a 0x321c2f484070822 0x1a4e64b8cc90fc6 0x1f8e47a8c65053d))) (q (q (w 0x216a632c02d053d 0x9fc4d34ccb81ae 0x333e49d8604999b 0x2e12668c0dd0e6d) (w 0x4ac2b64cd3835a 0x18741fb8a208adb 0xbf414f4cd58bce 0x336629e843c99af)) (q (w 0x309e2a28c270a91 0x336e1c181cd0a91 0x10ec35580050d31 0x157c40d4699883a) (w 0x2e143bd46ab8f3a 0x6b40d9875b0abe 0x1dd63ba882e99bb 0x1c32472c08b11c9))))) (q (q (q (q (w 0x157c3c84cdf8abe 0xfac6124ce18f6e 0x1d5c3f98b0c984b 0x2fc4bb4ce388a6) (w 0x123c2e2864292ef 0x190e2bf88a513c6 0x304a672c4131665 0x2222609c0110506)) (q (w 0x484425488986c6 0x239c410868c99cf 0x2084254843a9043 0x14f447344a9883a) (w 0x45425448219142 0x239c1b08149023e 0x33a62478bdc8953 0x9dc675c1e10419))) (q (q (w 0xdec49a4ced9276 0x17146488222926b 0x33be2c382288447 0x30e20b6c16d0919) (w 0x166c57f4cf1880a 0x169a679c93b064e 0x8e42a34cf58b3a 0x12f43034cf796b2)) (q (w 0x26bc3a64cf98bd2 0x1bec679895099f7 0xfc42d34cfd8e2e 0x12f41a8859b185a) (w 0x1c8c49d831f09a2 0xd462bf87630fae 0x1f8a3b1cc550e95 0x13a439e47e3822a)))) (q (q (q (w 0x340631e8c4a99ff 0x10f22c6c5eb0b19 0x6663843b0002 0x162e2c584d10c01) (w 0x229a451c8a30531 0x16343044cc78502 0xca22c6c93b0c0a 0x176445a4d0385de)) (q (w 0x3416264858c916b 0x27d20dbc1b70531 0xb6445e49f58516 0x1db616c876c917b) (w 0x1d82546c6291519 0x18b41aa47618c56 0x290616c8a4086ab 0x26ca605c62d1815))) (q (q (w 0x6cc66949b385b6 0x33963168ce499a7 0x13ca493c365124d 0xd8434644f38846) (w 0x18962ea86248d1b 0x195251ac5d71469 0xd8c4ac46558016 0x201e1b1880692b3)) (q (w 0x180a070c11b01c1 0x35c61446038c4e 0x2d1e16d8b469853 0x32aa654c2db1951) (w 0x189c6794cab8c56 0x341e255899899e7 0x1efa1b0c3610d1d 0xd8c34a468f95f2))))))) (q (q (q (q (q (q (w 0x2be61458c428d2b 0x2c4a132c2d504c9 0x46442c4b1386c6 0x14d667285349887) (w 0x329a4fbc5c913ed 0x2d3c64e4ca78c5a 0x1ac61b186b0969f 0x201a457c325115d)) (q (w 0x17ac6774807809a 0x327649d86050c12 0x1bda677c1c71709 0x17c49e4d0990ea) (w 0x104c62888ff0736 0x2a362ea8a8d0c52 0x123c1b88c210c0d 0x342e03b83a69843))) (q (q (w 0x278c11485c5173d 0x169c12f892b075e 0x1b263648596973f 0x1c921efc3df111d) (w 0x169a1c4c389028a 0x2e7c6724c5d98ba 0xef42f58432973f 0xe6c16182c70452)) (q (w 0x1da41058b5f0a6e 0x23fc0218017002a 0x27fc20987250772 0x30141cd40178116) (w 0x10e4ff84130afe 0x51639281450771 0xb0e16d8b470711 0x534163c0650745)))) (q (q (q (w 0x1bec068871c8713 0x97423e86208867 0x15fc58385a909a6 0x24ac2cd81a31602) (w 0x1c7631385e713c6 0x1da637e80d10e3d 0x1cc2583ccd10f81 0x25625a3c7b901ba)) (q (w 0x48459682b900a6 0x2d7e513841d01aa 0x1954027838f0aad 0x1fac0128c2a8cab) (w 0x3443984c058a0e 0x315c6754c2b8e1e 0x33460b1831d1256 0x20da0a2c2c30289))) (q (q (w 0x33ae3d482c38aba 0x2a743cf85590f41 0x239c610843a9a1b 0x157440e4c21883a) (w 0x1c3a688c79d1a1f 0x345637e8d138aba 0x34442738a6b18ea 0xc94686857f1842)) (q (w 0x1c7c2ae87309a2f 0xb8c68b8d1116a2 0x337438e8d0c9a2f 0x346468b8cea9a33) (w 0x2e7a68bc43505c6 0x18b4686857f0826 0x2e7e68b82e319ba 0x10742738bad1265))))) (q (q (q (q (w 0x126c2488694975b 0x107422c80510d32 0x139c4998bad0d33 0x15fc5cb4d17883a) (w 0x10745a3843a972f 0x232268cc487091e 0x34642ae88c7128a 0x121c4f1848f19e6)) (q (w 0x337420e85e70c4e 0x2e7c16b82af1a1a 0x2d1c5fb8b549a33 0x18b42098c0b0b4e) (w 0x1ee44188d171a22 0x345e0a3800b08a6 0xcfc2da8c290001 0x154448086150c1e))) (q (q (w 0x24cc5d6884b00a2 0x2fda000c41d09ce 0x169c4648b5501ba 0x1e7431684131816) (w 0x15743d188c70002 0xb5c68c8ceb1a2e 0x51c0058453055e 0x34342bf8539173e)) (q (w 0x24ac2cd85a69a2f 0x189c38e89e30826 0x308238ec57f0bce 0x18542ec8b97184a) (w 0xce444a8125064a 0x2d442bf87cf0e62 0x139c22c893300a2 0x2e344634895883a)))) (q (q (q (w 0x24cc44a855d0aa2 0x51c005841d09ce 0x31743214c25852e 0x3444316841319ca) (w 0xb7438e8ceb184a 0x10d4686857f1a2e 0x2e7e5cf8cdd083a 0x2d9a4a3c41d128d)) (q (w 0x59c3a64c259436 0xf1c3464c5d8e1a 0x115c28c80a900a2 0xdc445484dd08b2) (w 0x123c21d84390066 0x10746888ceb090e 0x1ee2454cd0d0a72 0xd8c1f585510d32))) (q (q (w 0x16fc2e682cc8d33 0xdc411f8b96859b 0xb342a2854716b2 0x1e4a11fc57f13ee) (w 0x8fc19c87cf0aba 0x2e7c34c8615065a 0x43c53589331a1a 0x22a468884e708b2)) (q (w 0xa8c610423f883a 0x15142df89f3017e 0x34342bf8b9f181e 0x139c22c810f0c16) (w 0x8fc20e88a91a22 0x31ec2ae871e859b 0x239c5cb80bf064a 0x17cc4fb82cd06e2)))))) (q (q (q (q (q (w 0x43c5a88d0d173e 0x22a468884e708b2 0x1e4a166c23f083a 0x22542ae8551171a) (w 0x24cc1b1823f059a 0x10744548d1109ce 0x1574620423f9a1a 0x12d426285991866)) (q (w 0x33ac20984870b4e 0x8fc686862d0afe 0xcfc58e8740859b 0x122c2df85cd065a) (w 0x9a467b825f06ae 0x15fc2098ce50b4e 0x339244ac2fd0c5a 0x2254495841302ea))) (q (q (w 0x8fc31682cd0c86 0x337420e8d0d0afe 0x13dc5af4175973e 0x339c0908479047f) (w 0x35c6058716859b 0x5a23cc7c1160e 0x156441b401785b2 0x1ee2454c82f112b)) (q (w 0x1a524fbc7b70ab2 0x115c55983c907c6 0x1d3c2748b17144a 0x10742ac8831103a) (w 0x24f616c893c9567 0x1c3449e8bfd0f99 0xfec087811b11fe 0x1d342748b1708b2)))) (q (q (q (w 0x1074559877b1036 0x2c1e454862702ea 0x1c3a44cc8991039 0x20845a380d71816) (w 0x1c3a410c5590f9e 0x1164087811b127a 0x23fc46e894d09ba 0x15643bf874f0826)) (q (w 0x17543138175083a 0x46c49e870c96b3 0x253426e8459021e 0x1d3420988ff11ba) (w 0x10742ea8b590ef6 0x2d66454862702ea 0x20843a689d90f99 0x208658389f716b2))) (q (q (w 0x2d4c22b883f17e9 0xdc41e683750d02 0x107406b88e70876 0x332c3e883758022) (w 0x2d6668487008d03 0x115c21c84dd13ad 0x3144392838b06e2 0x1074209868116b2)) (q (w 0x1f3400b870c8d03 0x1dec3a6887502ce 0x24cc2a9894093af 0x209c414881b0002) (w 0x27dc5598011083a 0x5c38740019042 0x1a043bf883106ea 0x5d421a84530ab2))))) (q (q (q (q (w 0x18b44eb862d0c16 0x208430589f70002 0x60ba843508a6 0x123c2438ce30fad) (w 0x1f8a00bc41d0872 0x53c0a482fd0092 0x14e420e80d71842 0x30dc32943758022)) (q (w 0x20f441b87d7108a 0x239c21c848f090e 0x1a060038001083a 0xa6406580df1a01) (w 0x9fc4508c3515da 0x107441e88370fae 0x24b41a847e3800e 0x189c243888f05fa))) (q (q (w 0x15140da85bf0fc6 0x251c3408371181e 0x181a1a8c0010afe 0x22c111848f19da) (w 0x212c16c810f0a36 0x114c3f987370e2e 0x5d40008cd30afe 0x123c58587188447)) (q (w 0x189c243888f19e6 0x15fc4a383750446 0x23f2111c00119a6 0x251439646818116) (w 0x121c4478cf3091e 0x107411188250c4e 0x88e0008cd30afe 0xd443e589d90e95)))) (q (q (q (w 0x254425442238446 0x16c21a8c7210dfe 0xbf41ae826912a6 0x223c3f1c48f0953) (w 0x1f0460b87b50c4e 0x15fc29c85f30446 0x4b421e42238002 0x4b60288c290876)) (q (w 0x4b419f86990c29 0x24cc5d68a6b08b2 0x14e420e84e706ea 0xa7c0da8c0e825b) (w 0x308421e82fd06e2 0x115a1bac57f083a 0x13ec30a86998aa2 0x4b440e874b067e))) (q (q (w 0x2922410c41d055e 0x250430a855304a6 0x4b456580510672 0x7b420e84e71266) (w 0x3122096c01102ea 0x9fc61a81db1a02 0x207c3e583391282 0x37c410812d103a)) (q (w 0x107400883750196 0x15fc29c817503da 0x1852096c2230002 0x10744998551130a) (w 0x1ee411187b509ce 0x33cc398412d825a 0x1abc3494223906e 0x107467282771a0a)))))))))) (q (q (q (q (q (w 0x4096862d19a6 0x179c35946af82ea 0x33f416c8a8c8d67 0x1abc06b8479111e) (w 0x4669857f08a6 0x11e6096862d02ea 0x9dc6828ccd0e6d 0x18b466987d719ca)) (q (w 0x5d4000812d08f2 0x18b42bf86b288f3 0x22c65680428d5f 0x1324357895118a2) (w 0x11e424384b5098a 0x40ba841d08a6 0x3392021c12d0c5a 0x1bd4264858d04ee))) (q (q (w 0x1ab223cc62d19a6 0xb6465a808b1412 0x2fc669857f08f2 0x9fc61a8c4888f3) (w 0x302c380458d8672 0xbf423c858d0e46 0x37406580d70c86 0x1074021801106ea)) (q (w 0x429c817503da 0xd42021c12d0c5a 0x1a4c65783f518a2 0x33942d382771a0a) (w 0x4b431680430826 0x429c857f19a6 0x120c619400182ea 0x10643018aff07ee)))) (q (q (q (w 0x10e55186270efe 0x5342728bbd12b1 0x3546738121165a 0x1a32096c41d018a) (w 0x13409683c70ab2 0x484596814d0a42 0x10ec21c8033018a 0x1564387412d883a)) (q (w 0x339a1bac70d06a3 0xf8c3de423f847e 0x24cc535851f100e 0x146c08a849b029e) (w 0x222420e88e70292 0x1564397441989ce 0xdd45f98c9b08f3 0x120e44c8b510832))) (q (q (w 0x30ac068855918f9 0x22c2c6c0bf06ea 0x2fc46d8c3d19a2 0x5d42f982d50906) (w 0x1d3a241cb070002 0x21d44bd89330aa6 0x139c2418a690672 0x120e20e8b071132)) (q (w 0x10408580af04c1 0x2e4c59883251256 0x5c646410b85aa 0x42c5cb832511ce) (w 0xdc465484350b7e 0x71c5c285c5181e 0x120c6698001083a 0x2d4437a401782ea))))) (q (q (q (q (w 0x239c4e28c8d192a 0x42c5cb8325002e 0x303c2df85c506e2 0x32a40e38cd3170a) (w 0x5d420e84350906 0x10c39c40178002 0x156414585371152 0x40ba85f30afa)) (q (w 0xabc00b862d0a2e 0x24ac51b82288087 0x9dc4b6820c8217 0x1d6416a810b03c2) (w 0x15643bf44838c5a 0x123c241457d8ef6 0x1632241c57d0876 0xdd424180bf11b6))) (q (q (w 0xb5400b841d0be6 0xee2241c1750002 0x10c305848316e6 0x40ba843508a6) (w 0x11e42b94043802e 0x10c42d8a688773 0x179c2b8448386ea 0x145c2f988a90772)) (q (w 0xe3c35843b98c5a 0x212c5a9823f09e2 0x3541dc81670672 0x48424180d1018a) (w 0x145c000837514d2 0x51211fc043002e 0x8fc16d88e505b6 0x5d421a84530086)))) (w 0x21c0170002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139100301221973),(2,15089819494550180372486),(3,1491011),(5,548888),(6,125908847091925),(7,218259904036963),(8,5704802357),(9,14290539747242876090180290210366013444),(11,139103254011989),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,702641815212294172),(30,572010484829134927),(33,139103522447445),(45,13825794191),(46,828754151395762311),(49,7932847631706153353351),(55,22541666271249),(57,13288743047),(66,1013431976714674336),(67,815235655193903188),(70,8449455562006065258644),(72,968373436022988947),(74,1031448024155627655),(75,125908377288852),(76,4422080338314117699579800034803847),(77,100067236446375),(78,125908376780947),(79,824258248953725061),(91,963855542610223238),(92,1108007568822427798),(93,125908376821907),(94,828762947488784519),(102,14942159953224739758086),(112,26296055177628833498177540),(114,69825498636355),(115,207993875794555023565875363844),(133,77380587498728999716487330),(134,954862087519248519),(147,1819512527802261548),(150,3579082729299831611417),(152,212945636025492529259076435972),(171,761196308224721044),(177,846777347407683732),(179,69824827088921),(180,1139536614907412668),(181,9224371956933029240979),(182,75566055071195379099197597),(184,120960574455955),(186,139099495915605),(187,1108003719927685270),(189,129757741736132),(190,8389115957),(191,936857587298803845),(192,9408852908469007302810),(196,1139548160517439581),(197,125908847075476),(198,140202833838287),(199,628938526582790517986870739094),(200,13893140616),(201,9445804952206936891567),(202,7932928714643804070023),(206,1153045214564393105),(209,1148557008569802909),(210,1031423831812808851),(211,9408969982265559056532),(212,959367887847751827),(213,1153060607593250989),(219,270245118056177705),(223,10773348923201055662084),(231,810742502202318980),(232,1026915284316102788),(233,1026919682631049348),(239,10847144907794660253702),(243,139654017433774),(244,95668787273862),(245,100067236438150),(247,2287666511357753499685),(248,125908377272518),(249,4161085457),(251,68726255427661),(257,6936791021115222950025),(266,20605184100368234344513846969725632540),(268,1806001728584532012),(273,76471531784132958217879580),(275,391851654649405465),(276,102266259734690),(293,125908511531215),(296,139102651064525),(298,30239925592079),(304,9076626847213997645974),(305,1842008532686258180),(306,633902378469991892904226078868),(323,47832447107091),(324,15089697890763104739346),(330,9335160511064274591891),(344,1153061707440578750),(353,17046683689),(355,114362498449417),(356,855785096552431766),(358,21103644621073520929237128381209174041),(360,9076653869361651949718),(361,9408695262138332397718),(374,14905252968024146075666),(378,130857723240624),(379,279253417023758361),(380,5839020054),(387,68725651234845),(396,307041168527758110209454997532),(400,851279847053607069),(424,10201374744),(425,1031445275242373253),(426,139103322087600),(431,80273342496835),(432,32040223973969267557703684),(435,7932991765588678590617),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(441,1148556458747240655),(442,15302066200),(443,1459221259950268420),(452,936857587297755158),(456,1468229558850871302),(460,999917328669024391),(461,117661570228358),(462,1062975419496824969),(469,117112082899092),(471,1153060608197230779),(472,125909182128261),(473,15053020595190753755202),(475,923326993851793540),(477,932334193106534532),(479,9408979012006949699732),(480,986377388634980484),(481,119860593524899),(484,6510329933),(495,9445881522749269713084),(499,2251609936497483573855380341899308),(517,1144038015041675390),(524,4685909891720541315092),(537,734172511369601045),(559,68726725247029),(564,122060220711062),(567,123709488226454),(572,125354795393052),(575,9076816019291618558130),(579,140204712960220),(580,9076626847212990808211),(581,69823015346224),(596,1153051259663294556),(599,20605184107795874617124120365495451668),(618,1135030266232471708),(621,129757741613093),(633,50033617788953),(636,122407650373614628820762655),(641,2555846082063747991168796903096350),(649,633902378470275643323539177662),(657,8449559153044570308740),(659,77681785940469776760602760),(662,7859141737249454194841),(663,9408852909568585629841),(665,1153045214430232721),(666,1139534415011561648),(667,1868003),(672,68725181653069),(673,1026937276561793160),(677,76473007717346079250292900),(689,391835709247488007),(694,463918595878346759),(695,1012666085185398941849200246788),(700,68727664844845),(701,1639370194458083372),(702,1867939),(704,15369609380),(709,9445872513899338244253),(711,9445868003702574022860),(715,1648378493358686254),(719,139654017376430),(736,63777626210741915739144326),(753,69825297096763),(754,69825498677279),(780,1108003719121903763),(784,1153061708313116862),(785,572025877991768095),(786,77078245444448234050519202),(792,1751936540138848260),(793,436895898602283028),(794,1769950938648330244),(795,1787965337157812228),(796,563000536660877337),(797,1751958533056086060),(798,1823994134176776196),(799,3318039),(800,959366236768223379),(802,19948751844240868136501252),(804,15101100168),(805,69827377725469),(807,46731995848709),(808,3318037),(809,123314344747336099095494722),(810,18278974272894313203375646855651278852),(811,53332018634781),(812,9371635122109512581172),(813,626473526762809314453939830934),(814,9076766473646994022553),(815,3318043),(817,3219749),(818,3252517),(822,1769972931565568044),(823,163425616602537183589726994436),(824,1783483730447679532),(825,14352044320389790793794),(826,1819512527466643500),(827,1842030525603495980),(831,14499618272979467206722),(832,828757450534715545),(833,69825498669085),(835,120897230824728158263427102),(836,3350847),(837,572025878461669447),(838,3689691126247949647876),(839,74355579301687959164289076),(840,3318085),(842,32040297760945562395926534),(843,3318087),(844,499956189795901522),(845,14942340130748496445506),(846,1153060607123431581),(847,14610298737421724516418),(848,9408979023553500029150),(849,3252585),(850,3318097),(851,32039854998555396720312336),(852,3318109),(853,125359359328352),(854,828755250437603476),(856,15952663001182004917479537054637408260),(858,80273342496875),(860,756685010740740136),(861,1026900988382969956),(865,2990417),(868,1472738107891236910),(869,954843394345042004),(872,1134987379439861884),(873,1143994578694602878),(874,963850593599782998),(875,819735405523927094),(876,80273342496870),(877,684627416702812184),(879,725163654659670032),(880,1126035162075381938),(881,657604719426961424),(883,114362364010649),(884,47833453633555),(888,8523726907),(892,33539064520742),(897,391843405828882440),(898,1008886589873487968),(905,1013431976714305681),(909,1026940575633997924),(910,9408979014205906002082),(914,123708212846745),(915,810728206269186100),(921,572025877991931983),(924,9408979012556504359090),(930,80273342496798),(937,47831507476487),(940,1153060607593193645),(942,68725584339004),(944,1148541614467260561),(945,1008859098927800340),(946,423386199231766547),(947,9335065928322052685958),(948,6198808653876867432469),(949,2150098844208105591415719610859524),(950,824251651548455047),(952,9371914347487110922366),(954,139653278924926),(956,628911624662493794067850821662),(958,7859209291242790887558),(960,9408852905718818726041),(961,66498779337645340180627590),(963,2150098844208105591415721020260358),(964,563017029335531597),(966,68916630855267512113897604),(971,125908377272456),(978,756652568838610967),(983,125909182619784),(993,4161183773),(994,125909181988997),(1001,117270416639039205540323372),(1005,7268841412844082880644),(1007,47832447205407),(1009,1153051261811531873),(1011,76170776073269245562290324),(1013,1148541615004549255),(1015,8389492795),(1016,9445872513899875238061),(1017,139652338819167),(1019,77075810226508334890238102),(1021,8523317279),(1027,3689691127350883926025),(1034,436899747094741069),(1045,119989023840511190087385094),(1049,4095641094161963606038),(1053,8389001261),(1055,15089828501747556081668),(1057,4026982431),(1059,69827377741886),(1060,572025877991710751),(1061,51682885672982),(1062,563009333223923780),(1063,69825297276990),(1064,436896997308620825),(1065,382838957635182617),(1066,382838957366747161),(1067,1148536116574019782),(1068,46732801155094),(1069,47832447000596),(1070,1153061708313116883),(1071,67624126308374),(1072,572008833883758614),(1073,51682885394454),(1074,69824827285535),(1075,69822545387549),(1076,34088551882774),(1077,1153061709319864540),(1078,563003285574426644),(1079,1148539965200285846),(1080,69827377725500),(1081,9335178530960543547549),(1083,117112082432133),(1084,117112082702469),(1085,270245118056046617),(1086,30240126771225),(1087,1067452076055625780),(1088,1067469668241670228),(1089,990909030104211609),(1090,12950091770787864870978),(1091,140204712886460),(1093,139103590695108),(1094,120960574963917),(1095,1153061709319864508),(1096,120960709206149),(1097,999917329071923353),(1098,17046683749),(1099,1148557008301686972),(1100,15302656096),(1101,689132662241525788),(1102,120960574922900),(1103,140752589652128),(1104,30240126828564),(1105,6450078629181955299417894513049630),(1106,1153060608197492924),(1107,262470492037476332793191841836),(1108,17047519358),(1109,1148549309102653602),(1110,215421516141055859897210675204),(1111,1139511872942481555),(1112,959370087072440467),(1113,968383332164452484),(1114,1153060607592718397),(1115,120960709206164),(1116,9408695262688423854230),(1117,8301863588420474052743),(1118,855784545856987271),(1119,68727664771117),(1120,77380587498732848208527522),(1121,1564720),(1122,1139527817807241364),(1123,833250047327371304),(1124,6825997952930667626524),(1125,13758939272),(1126,123615284790505620648378372),(1127,105015844151461),(1128,833250050884157480),(1129,1153060607593390268),(1130,1153060606586618013),(1131,117111746961555),(1132,122060220211335),(1134,1148522920622260386),(1135,9297843613625530097688),(1136,1139548160517742812),(1137,725163659088871452),(1138,101166412488857),(1139,47834460618772),(1140,1153051260871901359),(1141,69825498669118),(1142,1153060608801546448),(1143,950360688727212182),(1144,9445872500154973159629),(1145,1148519070989205558),(1146,382843355748802580),(1147,8389484597),(1148,9371635123209427206198),(1149,9445746390018014355616),(1151,1153060606787821737),(1152,69826371084375),(1153,7932928714643804045462),(1154,968375087236669593),(1155,47832447107103),(1156,117111746961556),(1157,720660063086346385),(1158,1450044),(1159,13154000905),(1160,990910129817165977),(1161,572017629976780822),(1162,828750302903738501),(1163,125909249728676),(1164,13758922888),(1165,14295867528),(1166,45633759518740),(1167,69825498677335),(1168,274854729019115366590001463342),(1169,8523218975),(1170,9445881522749001547998),(1171,32039670540121858879045636),(1172,139650191056927),(1173,1139514621721690274),(1174,32989040255012),(1175,1135007169977704471),(1176,828762948898160788),(1177,572010484829143110),(1178,139103590695117),(1179,8523276336),(1180,34088551882790),(1181,1139514621251829917),(1182,77075773283475643096572054),(1183,69827377856604),(1185,9335160511064878760114),(1188,68723168157716),(1189,140753461969069),(1190,77380661402821425928437922),(1191,47830836387848),(1193,14026547292),(1194,810717758425391156),(1195,572010484829167686),(1196,3763487110841554223108),(1197,1450046),(1198,81919790981188),(1199,846777897297813668),(1200,382836208453320729),(1201,54407860551667615931891737),(1202,563003285439946777),(1203,563009333223923732),(1204,68725651431484),(1205,563000536661000252),(1206,9194119188),(1207,436895897662758932),(1208,828761849185280148),(1209,382835108740366361),(1210,9335083926778918805640),(1211,108311895253074),(1212,69825297104947),(1213,572008833883758630),(1214,53332622876701),(1215,2576128491667288936085707345477676),(1216,121509256011858),(1217,30239321432071),(1218,98964569841716),(1219,98964569751600),(1220,30239120154649),(1221,9445881522749001547966),(1222,6715317457704702353462),(1223,100061396803607),(1224,391851654179504150),(1225,1031448573777313925),(1226,68727664902197),(1227,29138735923205),(1228,68725651243059),(1229,563000534983155732),(1230,9076653869361651695667),(1231,2028404386586195586889184733970438),(1232,990909030104334357),(1233,9371909852130196578344),(1234,9224480046622218576019),(1235,46732801359901),(1236,562996686222671901),(1237,30240126844959),(1238,68723033915428),(1239,69827176357919),(1240,1108007568553975958),(1241,1013409433303359641),(1242,68722228437009),(1243,67626274054214),(1244,76169374120719644240347284),(1245,69827377741879),(1246,572025878663061559),(1247,8389042224),(1248,15369781453),(1249,118211795779732),(1250,6715317487940734992405),(1251,562997787881611289),(1252,9445872477612233072813),(1253,562996688168656916),(1254,1108009218089869510),(1255,1022438075987951764),(1256,118210789040275),(1257,609126650177158998776142250116),(1258,314470321470415540720478142508),(1260,47832447229983),(1261,7933059319581075726472),(1262,6789217068524942598277),(1263,1153045214430601376),(1264,1153045214095073440),(1265,1153060609606852796),(1266,959382182505652377),(1267,1022420481855627428),(1268,1022418282630906004),(1269,968391031027835033),(1270,140753462108336),(1271,1013430327111630998),(1272,1148541614467629206),(1273,76775866172376166591283348),(1274,1031424932129742981),(1275,15302295604),(1276,1148541614467727510),(1277,69827377684511),(1278,1819512527466668073),(1279,15101116552),(1280,69827377872958),(1281,1135007172124975158),(1282,138548934918205),(1283,77380587570812985120686244),(1284,6752237998240103989380),(1285,14647097636780345909273),(1286,98966516506685),(1287,168797668150216573936684183442075429158916),(1288,1153045214564942031),(1289,144296838723706290810476723457673614475268),(1290,7859263343234412232836),(1291,6752265019837868179496),(1292,68723167977501),(1293,14831853662),(1294,69825297080375),(1295,846777897163571333),(1296,9445881522749001416894),(1297,64381498707634834069553192),(1298,53332421550111),(1299,47832917008403),(1300,34088551653395),(1301,53332421550148),(1302,959366236432547907),(1303,69825498669141),(1304,9445881522747390746814),(1305,46731324760083),(1306,8191322743814277611670),(1308,140754602811568),(1309,990910129817165981),(1310,140202162667727),(1311,139102516822221),(1312,824255500174696583),(1313,69822679752751),(1314,1144034165945630846),(1315,69825297080351),(1316,252559716987521837668862312452),(1317,76170591758968490734878868),(1318,68725986992208),(1319,16912310332),(1320,8389484636),(1321,563003834994483255),(1322,68725651243067),(1323,69827176046639),(1324,1026937277233332422),(1325,69825296998447),(1326,6936791015617329299604),(1327,1148557009711120606),(1328,1148557008100319422),(1329,30239858483222),(1330,8389361709),(1331,8389361723),(1332,15302311990),(1333,8523702366),(1334,8523595835),(1335,1548350),(1336,69827176439887),(1337,8523849787),(1338,108312969494662),(1339,8389091359),(1340,846776247694688277),(1341,9297992271997732044824),(1342,684593876161511445),(1343,9408663735840623763606),(1344,118210788319255),(1345,572024229395554366),(1346,3154370577),(1347,69826370846779),(1348,1139532216054038556),(1349,828755251175686193),(1351,1153061709319471277),(1352,12876304794493026664514),(1353,8043748802220791185540),(1354,262463237744553761983627837444),(1355,269902968788186869195566759980),(1356,1837529677708247086),(1357,68725987065941),(1358,1867817),(1359,2150158271677774314969489413120046),(1360,8523218991),(1361,140204712566957),(1362,981902380337037398),(1363,118211594346631),(1364,50583642480708),(1365,76473265944715673285705885),(1366,68723168157727),(1367,1819515279198765102),(1368,1564732),(1370,122408425186410819356295234),(1371,119688342092277903713206338),(1372,68725986926609),(1373,68725987065885),(1374,9297978721614351212598),(1375,959366236432547868),(1376,16912310364),(1377,118211795656837),(1378,114362967720069),(1379,68726725247067),(1380,130855843766437),(1381,69825297047574),(1382,13960265861),(1383,2028404386586195586886435954900998),(1384,959382182505652371),(1385,936857587298787463),(1386,122060220588167),(1387,69827377872990),(1388,1008926177124515936),(1389,1153061709319676109),(1390,64382089111547529435299997),(1391,8412548563055132721192),(1392,562996688168656921),(1393,12684025887),(1394,30239925461017),(1395,4021840609817492029444),(1396,269901155104287026273338302525),(1397,792726454291169289),(1398,56628540227631),(1399,4026900497),(1400,8388976657),(1401,5172623571047844377542671662915746),(1402,130300517253180),(1403,140202431144134),(1404,9445881522747390468275),(1405,8523317303),(1406,122609909424262),(1407,77380661434355418943291554),(1408,1153060609606852828),(1409,1153047412648550576),(1410,9076798001593969991833),(1412,7785255666367503343748),(1413,53332488675359),(1414,423386199433338911),(1415,828750302635262087),(1416,7305793412048569442324),(1417,262474421489161483201370275844),(1418,125909249466541),(1419,53332153073695),(1420,1108003720128938134),(1421,6678478045741919027240),(1422,74355948497810652570960040),(1423,9335047910074916995096),(1424,125908847075538),(1425,140753327890608),(1426,8449437547608159789189),(1427,68725987041367),(1428,140752589668512),(1429,122060220588179),(1430,391858252256043033),(1431,828755250907390102),(1432,1031424932129874068),(1433,1153060608197394608),(1434,32989040254996),(1435,981901280825409620),(1436,995408230879887496),(1437,120960574963845),(1438,46731190542358),(1439,572025877857533981),(1440,68725986992195),(1441,7268863942938726662278),(1442,29139004497942),(1443,810733701679456277),(1444,3691380767),(1445,436895897662758937),(1446,8449437547608025669798),(1447,252566065286988412263367589892),(1449,47834460635158),(1450,131406002520260),(1451,140752589668572),(1453,120960574529669),(1454,1139527817807241369),(1456,959382183109771397),(1457,563003285440069692),(1458,981897982155882520),(1459,77380587633858430155210914),(1460,828759099802173573),(1461,1108007568553951255),(1462,423386199231815705),(1463,423386199433142297),(1464,30240126787606),(1466,123709354033357),(1467,563000534513369133),(1468,69827176546359),(1469,571987392802840601),(1470,391858251249369095),(1471,1108007568553951367),(1472,123709689569415),(1473,1468229559052197894),(1474,139103590695076),(1475,69822679785494),(1476,572010484828921878),(1477,810695765172363287),(1479,1153061707239252158),(1480,9076622342514455814294),(1481,1031427681043259561),(1482,119687567288493311217205314),(1484,1648378493358686257),(1485,10133643284),(1486,120960574496901),(1488,101717040627753),(1489,125908511531156),(1490,125908377297060),(1491,9076653871010986516646),(1492,990909029970133125),(1493,572025879535558743),(1495,391847256133115929),(1496,572004986935042073),(1497,74356870835014338048475289),(1498,828750302635253896),(1499,21104030036374498170841165133007650847),(1500,7859141725702904152197),(1501,14429593735),(1502,391843405828792327),(1503,423386199232012307),(1504,64382642428287602228510852),(1505,7932928714642595979400),(1506,15101116612),(1507,7342691439533838475398),(1508,2150170653798360943369593620054020),(1509,9297848144166145523836),(1510,77077323039681759478480920),(1511,2535563670948496279326199804018734),(1512,9076622340864583655447),(1513,262473513614020486333089488900),(1514,68726725238869),(1515,69827377856572),(1516,7859159753297432559769),(1517,21104030009139818081447655068085469228),(1518,77380587539282838314983444),(1519,50583374045252),(1520,454896551270432809),(1521,144296838723706290810587421937615168020501),(1522,30238247649299),(1523,68723436593188),(1524,34088820334630),(1525,572024229798355023),(1526,68725584339012),(1527,32947139744644019507281964),(1528,68726724976693),(1531,108307734503444),(1532,1819524075560099884),(1533,563017029469773901),(1534,53332152868895),(1535,14610298722576773791788),(1536,7859141721854412128389),(1537,7181320242),(1538,77077323039681759478710324),(1539,29140078370836),(1540,16912310325),(1541,139103321694361),(1542,119688268305299409180672066),(1543,139103590449316),(1544,1783483730783207455),(1545,247613700556247612757293187076),(1546,68726725247027),(1547,8117378109642684268596),(1548,1157564204535513140),(1549,2662693),(1550,1319609671501783044),(1551,76167972019532010070442038),(1553,1157564204669730870),(1554,633901773896437646095639388254),(1555,76473007717332334281031812),(1556,25691666153878105062809606),(1557,702645111599308821),(1558,981897982156128310),(1559,684616968724733976),(1560,1135026966690889852),(1561,119860593524838),(1562,391858251249393671),(1563,123615875171906914477318165),(1564,981897982156111924),(1565,125909249401001),(1566,101167217795220),(1567,125907236135081),(1568,981897982156013608),(1569,382836208453279769),(1570,6715425574331791884309),(1571,67623992074276),(1573,1819512527668027438),(1574,756690507694317608),(1575,563000534983155748),(1576,123708347064473),(1577,13745371881479),(1578,47830836387860),(1579,102266461036706),(1580,391842306719981593),(1581,14315123785353289572356),(1582,1026904286447829079),(1583,981897982155915292),(1584,6678405983748827086872),(1585,123706400776261),(1586,270245116042616837),(1587,55528894382125),(1588,980486293956976729561779175490),(1589,4026900517),(1590,76168562355878614921084982),(1591,76772545497202228338532377),(1592,1143983580423331863),(1593,10847144917140509089798),(1594,314468810091798113996593373205),(1595,756674564775927848),(1596,15089819494548301324294),(1599,810731504333938740),(1600,14905541237436853338156),(1601,110621398517228526578942012),(1602,69827176136751),(1603,1153060608197492932),(1604,8301796027828255506580),(1605,88255274419400942389723140),(1606,8264843990133075779605),(1607,810701265415364660),(1608,1139536614974136489),(1609,5192923322995532342541559224672418),(1610,4685909891720541560857),(1611,1139548160047980764),(1612,55617266207344130883035289),(1614,9445872497402972487837),(1615,69827377741871),(1616,1013431426018943123),(1617,19948751938817560292696068),(1618,98960274808884),(1619,626465670110148971608518500514),(1621,140202833469609),(1623,9335065932723052249140),(1624,882780300064251986),(1625,117660898623622),(1626,129757741392005),(1627,9076626847213796114492),(1628,3136216737647807332357),(1629,100067437764742),(1630,6789221567177035939974),(1631,2535563671855448907461402672087084),(1632,262463237929012188374643032068),(1633,140753327726768),(1634,5756068766866458976280),(1635,2150158270771006118239079124811820),(1636,1139536614907412644),(1638,46732935602205),(1639,77380587633858429014261917),(1640,626453277218428267470848688264),(1641,16980418723),(1642,9445881522749001294014),(1643,103907405889556),(1644,454910297111830548),(1645,125909249466501),(1647,125354526449688),(1648,125356406538292),(1650,139103590686896),(1651,423386199433338905),(1652,77380587539269637263237140),(1653,17047027838),(1655,1139536614974202025),(1656,981899631423553588),(1657,9408978992213727133853),(1658,1153051260939264175),(1660,1139540462795194525),(1661,1026890542216937559),(1663,756658070088245288),(1665,860291444757594268),(1666,77380587539285585618550941),(1667,562996686692442141),(1669,114362498097287),(1670,1867944),(1671,15033172009),(1672,15033761888),(1673,10200883224),(1674,11275534360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724649,get4 s2724649 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724649 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84012801b06dd 0x13142e289e3194e 0x334c6648b85096a 0x5c3168043038e) (w 0x2b3a000c1750002 0x43200bc21105fe 0xe6c3568b2f0332 0xd645e881488087)) (q (w 0x5d61f186a6828b 0x1cf211fc1150291 0x47c0a443b9867e 0x2e0c23b84568907) (w 0x11622b8c6970d36 0x15c423b8573823e 0x10ac46244778d36 0xfc228458d81e2))) (q (q (w 0x1d1a301c3871326 0x1fc443546438002 0xcb44ce46938bce 0x2562357c3590536) (w 0x86434346b387d2 0x1a1e12e82288433 0x133c25c84cb18bd 0x1cb448f87368f7b)) (q (w 0x5123f8c48f099e 0x2baa0a2c29b04fa 0x6d41ae814f04d2 0x2a243024821853e) (w 0x5161858144908b 0x11ea435c1c91325 0x11ee27884230bc2 0x161451f85c711c1)))) (q (q (q (w 0x2226140829a90eb 0x19a42128c030cd9 0x8cc17381df1492 0x2cd4127802d177a) (w 0x22845d782b70e06 0x484157800704fe 0xc24635829e83bf 0xadc029845c8467)) (q (w 0x133c667424f8256 0x1c0e62b835485cf 0xda2462c5c71641 0xe141e18021004a) (w 0xd9422b4385870e 0x59c3a0436586c6 0x236e0268958870f 0xd741ac833313f9))) (q (q (w 0x25060b5802491fb 0x251613f8ae50e95 0x29224a3ccf311a9 0x139446d4951977a) (w 0x38a46dc45908b6 0x264e00586310c9a 0x227a4cec425177d 0x1cf24ebc62d0982)) (q (w 0x2bea51bc71f10ce 0x19dc54c4a898616 0x2a663fd874a951b 0x15fc1bf817b012d) (w 0x12e4214844882f7 0x2b96669857c9567 0x2cd2575c5591051 0x10a42e84b07817e))))) (q (q (q (q (w 0xca417885d096a3 0x10a424386930a6e 0xbc62f385130972 0x2d662c3823b0b59) (w 0xbc25afc30b0e45 0x12e42cd860505ce 0xb9e2f385131316 0x278a178c3f116b1)) (q (w 0x17a41c2498b8b8a 0x2c025accb01190e 0x940844b738bd2 0x2fc5ee4b838036) (w 0xbc44924b8d889e 0xbc62cc85d515fe 0x2b625cbc405074d 0x8a25cfc4b90996))) (q (q (w 0x17ac6488c5711d2 0x2f02474c57f0b8a 0x1d5a5d6c3bf0fd6 0x2e741bc8bad13b2) (w 0x13045ab8c510e4a 0x1c5c56d8bcc977b 0x2ef62608b57177a 0xca421482f30301)) (q (w 0x2b6c44b86931872 0x1bfc3e089d70332 0x28820c0cbbd0982 0x175446e8b650a0e) (w 0x1c5c3808adb0d26 0x1db41cd43298982 0xde40e98bad0fae 0x31443928b9d11fe)))) (q (q (q (w 0x604194841316ae 0x2e0a0c0c4c108a6 0x225c1df8507030a 0x22a20c2c4c115b6) (w 0x42c13b89ed0b36 0xdaa194c4c10eb2 0x112c07681551176 0x2e7428a81d30852)) (q (w 0x24ec0cf415598a2 0x314413b827b1182 0xfdc1f9878f13da 0x130444f8b57031a) (w 0xfde4748b5887e7 0xdb2349c0af0211 0x1d6408548978786 0x1d661a086748217))) (q (q (w 0x2f8417e830b1089 0x1f7c3a685e70e7a 0x2bfc5af47df84fe 0x223c3028587099e) (w 0x1482422c5e705fa 0x9ac1ad44a38946 0x1a9c03582629183 0x53c11f84830766)) (q (w 0x147c1e48683019e 0x2e743c6423f89ce 0x13a41a78c248907 0x1d6c229873d05ce) (w 0x1ea43c985d50bce 0x2ff42af873c8f1b 0x14dc5a8851291d3 0x2a8c2ea828b11ba)))))) (q (q (q (q (q (w 0x1ea43c9878d0bce 0x23a42af84530eb6 0xfac36483908a27 0xacc499855504a6) (w 0x4ac427861512f2 0x4ae2738b890672 0x1fec4d784cf1169 0xfae2af873d146e)) (q (w 0x1a9c453830f15dd 0x914364c03d061f 0x146c1e4848f0216 0x1a7438f86830a3e) (w 0x29ac072875b0f22 0xfac2af84e714da 0x17543e643eb8a26 0x114c3a682e717fa))) (q (q (w 0xc2c1ac832d0ef6 0x1f32289c29707d6 0x133c3028cf30fbe 0xfac3bd85130e5e) (w 0x2ff43a645138bce 0x166c34ecaff0f9a 0x1e36551877b0216 0x12e438d85990d39)) (q (w 0x144c3db8aa30f1a 0x144e1f5877b15b6 0x1a0c1ae82730d4d 0x178467d469d8616) (w 0xf2401e869d042a 0x42f9851b0a3e 0x139c3cf87e51052 0xf2434186c88d3b)))) (q (q (q (w 0x1b262738a6d0a3e 0x4ac3e6848318b9 0x139c50d869d0f6e 0xfac2898483905e) (w 0xcf446043eb8d56 0x171c1bf8b8c8a27 0xa8c227469d9602 0x1e44151c37f140e)) (q (w 0x229458085c70afe 0x15743dc444f8d3a 0xa8c227869d0d57 0x15fc58088a50b8e) (w 0x123c2bf84a88547 0x223c3ab444f8546 0x123c585857f089e 0xa8c247891f0546))) (q (q (w 0x941b785448547 0x15fc1c280210036 0x344415183ea889f 0xfae585873c8547) (w 0x152a254c99d1325 0x6c1c2802506de 0xe1626584b90042 0x1cf22a5c3370e79)) (q (w 0x1fec39e45c797fa 0x296c1ad469d85fa 0x1ea44d186c9067a 0x1e8c3ca84530c4e) (w 0x1dee28b82a30d93 0x8542f089af0e79 0xf2428d851f007a 0x1e8c3ca80010be6))))) (q (q (q (q (w 0xa8c31389a30f52 0x8563bd84530a2e 0x20fa258ca910961 0x1b44cb477b80da) (w 0xf601e851e8fbf 0x2aba452ca6b1079 0x157c10a447788ee 0xccc19e830e842b)) (q (w 0x147c353827306b6 0xf2187c4e70d06 0x139c1e4433389ce 0xa8c31384828d07) (w 0x165a10ac2150a2e 0x213c241c60f04ae 0x14434a460f8b66 0x114234ac45708b2))) (q (q (w 0x1cdc1bf84cf01f2 0x137c24a851a916b 0xe2c22a83889183 0xa8c364871e8713) (w 0xccc18744558a2e 0x1fa439888310d06 0x189c22a855d19d6 0x73a151c5170546)) (q (w 0x21cc0818105064e 0x303c2a285c5139e 0x15fc15184cf06fe 0x17541734215842a) (w 0xa8e39d87570e82 0x1c641a784cf1939 0x189c39d87410546 0xc3e07f8cd08547)))) (q (q (q (w 0xc9e22887db02b9 0x19b222ac37f0dcd 0x172c49a4683865e 0x23a60908b448d93) (w 0x98e06980c304c5 0x11741f18495141d 0x125628f851b0792 0x12545ca83ff0945)) (q (w 0x18dc31a864700e2 0x19aa038c02b0182 0xdfc1d144958d2e 0xc8c579892a8947) (w 0x18d62ea828b05aa 0x134038842501cd 0x52422c845d0056 0x165a038c365029a))) (q (q (w 0xd964758901067a 0x2674127899f06b9 0x221c53482fd04fe 0x1c28d848f090e) (w 0x15643a645978ab2 0x121c3f189e28c8f 0x19ae31385e70afe 0x7b42cb84e90c8e)) (q (w 0x33c422a4597842a 0x165c4fb8c170972 0x156430582150be6 0xdd234bc62715b6) (w 0x1d3a34bc6970cd6 0x25e63e787e397fa 0xf4e1eb83d30a89 0x29a234bc69712f1))))))) (q (q (q (q (q (q (w 0x11524bcc8a90256 0x267e10a851f07f6 0x22d41858b0702f5 0x25e44cf84e70fae) (w 0x1eac09587c0916b 0x4ac38b48b5916a 0x1a5c45a812b8e02 0x340c2df8cd48d2f)) (q (w 0x12e461f85451872 0x305c4f1837f099e 0x2b6c2cb89f710fe 0x17cc30585e70c4e) (w 0x15122cbc559042a 0x1fc41bf80bf139e 0x145c09088e90292 0x24042a8893290ff))) (q (q (w 0xf2411f84b10846 0x1f5c2738333123e 0x25e42bf887f0fa2 0x1a5c00380010be6) (w 0x4845c4487f8b2e 0x21fc3d587c1116b 0x5322cbc6970b2e 0x30c19a82b712a2)) (q (w 0x9fc0ef886901a6 0x1c3e787b90242 0x8540f686970b2e 0x71c1bf8c0e83bf) (w 0x1d341348b488b2f 0x1e3425c871b1472 0x249234bc62715b6 0x16fc649859907e2)))) (q (q (q (w 0x334c24389e3070a 0x189c2f381c719de 0xe1434b87cc870b 0x25e21c2c559042a) (w 0x77c1c282150b2e 0x77c3e787e303bf 0x183c1b2869483bf 0xf2408f85710d9a)) (q (w 0x139c48f80710a3e 0x1b2451f40718666 0xe941f7839b0042 0xdfc04584551566) (w 0x108c34c890086cb 0xf2411f84b0870b 0xf6273803d0a36 0x114c1ac832d05cd))) (q (q (w 0x1ef211fc6270baa 0xc2c42286050b32 0x179c313823f05fa 0x9e40e9423f855e) (w 0x3b41b48a410eda 0xfec5ce83270752 0x139c28d851f091e 0x145c4fb823f1152)) (q (w 0x77c16c808b0afa 0xb64045830f042a 0x74e2be81df042a 0x28e4214801b06d9) (w 0x79415d81fb0e72 0x2b6c2ea85e7134a 0x33c0a2423f8c4e 0x33cc23c8222828b))))) (q (q (q (q (w 0xa8a111c60b0afa 0x88c302848f1616 0x77c157851708a6 0x88e31385e70c16) (w 0x52411f810f0d5d 0x88c067830b028a 0x14dc0ef82150baa 0x74c1ba89f70afa)) (q (w 0xe1419e8476828b 0xf2401e88eb1202 0x29ac072891f0a3e 0x51445484e70666) (w 0xdd400085f313ee 0x110c302403d83a6 0x189c31a873904ca 0x1c20a2c28b0bce))) (q (q (w 0x1d342ac87e91062 0xa5c0a288a902ce 0x15f40e98375007a 0x7b400085f30a6e) (w 0x228a01ec1df042a 0x1a242d5822d0b22 0xfec1348a5b17f2 0xd741ac83b30d36)) (q (w 0x2304199851f0792 0x29ac072830b10ce 0x841b7407189ce 0x2b6c25c82f1004a) (w 0x15fc3138487111e 0x33c185829e828b 0x31fa0e9c7170f82 0x1c60da81d300e2)))) (q (q (q (w 0x78417e80bf1041 0x133c5558873139e 0x171438b87c10e6e 0x181c05f8cd683a7) (w 0x1fc4111c5c5139e 0x1c40e98c7f0a2e 0x303c2a281b5028a 0xdfc1b28cb5187e)) (q (w 0x334c2bf81df08a6 0x81a038c215007a 0xc744958c5703c2 0x1c416a81c71726) (w 0x77c10a803d19a6 0x6b40d98916807b 0x18c43f6863a80e3 0xa0c08f81bf0cc2))) (q (q (w 0x8cc14f82490502 0xd741ac829b0292 0x53a0a2c30b019e 0x33c0a281d398ca) (w 0xe5428a41458616 0x1d9c1df84291a16 0x2d5c20980ff1106 0x34420efc62d0982)) (q (w 0x23144704215807a 0x34342bf82150982 0x8fe2608874842b 0x148a132c9070e95) (w 0x59c3a742a381fa 0xea402c839e8577 0xbc632c871685cf 0x602187c03d1131)))))) (q (q (q (q (q (w 0xca20c0c62d07e6 0x6060c083298c5a 0x3142199c1070db5 0x5521dfcb5715fa) (w 0x23fc1ca801f03be 0x104c5ab8c51077e 0x5564eb862d0982 0x2d5c0aa87eb077d)) (q (w 0x13041ba862d047e 0x77e10a8453061e 0x8fe202840d0035 0x6161f983290309) (w 0x227c3a681671152 0x15f4260862d16ae 0x85401e88990ab2 0x1d920efc1df028e))) (q (q (w 0x66c389430f884a 0x13041fb8c968653 0x1c2a1dfc62d19a6 0x2c821b2c3bf06ca) (w 0x114c1b243f1974a 0xd960ef8215007a 0x51439684cf0445 0x303c0da81c70f6a)) (q (w 0xf42bf837f0a8a 0x5a111c53903da 0x2e041d440178502 0xd941df822287e7) (w 0x1d3a0efc21503be 0x182c0aa422390ce 0x114c38783bf0302 0x1dfc01e881d042a)))) (q (q (q (w 0x61441b415583be 0x5540a3877f042a 0x18b4260889f16ae 0xaec01e81df103a) (w 0xfca0aac1df02aa 0x10ac0e486d900f2 0xdfc59083f11566 0x77c40e84c102aa)) (q (w 0x1d2a01ec03d042a 0x88408541559692 0x2a44c9410b844a 0x9d431d86788303) (w 0x77e2858466830b 0x123c24e800d1009 0x300210ac8391582 0x9e446e42218102))) (q (q (w 0x7d416587a316d2 0x1e140a6855703aa 0xb040fac5690ace 0xe2c087862b0c3e) (w 0x175c5bf86b508ce 0xaee4fc850b1656 0x43c15d85c903e9 0x2dfc35a84670716)) (q (w 0x27e42858b2b0bae 0xb060ea85568577 0x159c1c58461146a 0x19ba1b2c50b0ad2) (w 0x5240a680d7009a 0xa40fa85bb1466 0x27c4087813f0d6a 0x109c402875106ca))))) (q (q (q (q (w 0x2cac15d85cf0836 0x1fb42b482170ad6 0xa628587d10bae 0x1564414866b0429) (w 0x20f44188029103e 0x12742fc40299026 0x85e4ca87ba83eb 0x204c2ac82151051)) (q (w 0x19ac41442159062 0x20c441e82150ab2 0x8400d86b4842b 0x2cac05c8b67098a) (w 0x28c42f385d70f0a 0x28c41fa834f0a16 0x142c2eb86a10c52 0x15743d142bb93e2))) (q (q (w 0x20e41dfc21705aa 0x207c2b585650576 0x15941df43f18fa2 0x28c21dfc7d10ad6) (w 0xafc1df88390c52 0x85440f850b07e2 0x204c3e887110052 0x2a3a014c831107a)) (q (w 0xcb446e835905fa 0xafe2ae88d0842b 0x286c2ac84871051 0x85453043bf89ba) (w 0xefc3e887850c4e 0xaec40f4215907a 0x1f4409d883d042a 0x1e041b289f8842b)))) (q (q (q (w 0xe2c16042bb8276 0x15a42b38469146a 0x244410b42c18276 0x146c247849d100a) (w 0xb0426e856b0aca 0x85415d881f1072 0x20f44188029057e 0x1d42014c8130fa2)) (q (w 0x159c2b58611067e 0xaee19f8a00842b 0x1852014c2150051 0x247421d4215867e) (w 0x10340f38ac8857f 0x2652160c21b076a 0xa8c22443658aea 0x1ebc41642a388a2))) (q (q (w 0x1d1a1dfc8231012 0x8940b743f189d2 0xfce25a8b5682df 0xfde3ab88430fad) (w 0x1eca0b7c02302dd 0x1b2a221c7b10002 0x119a230c03d0002 0x142450844778726)) (q (w 0x11de28484768963 0x2b545958acd06d9 0x175c201839308ee 0x2a4c5e245158a12) (w 0x84012801b06d2 0x15a62eb865c8aaf 0x77a1f9c50507e5 0x11f454941df8ba6)))))))) (q (q (q (q (q (q (q (w 0xda22b8c6191362 0x5222cbc13f027a 0x25fa302c14d0056 0x19c2307c3110606) (w 0x6da31aca6514ce 0xbcc19541b7862a 0x2c5c1e481748657 0x5d627484f310a2)) (q (w 0x249a279c4930765 0x110421d8049005e 0x1a9a32cc149029e 0x299c5e7465d84da) (w 0x298c1ad466f92d6 0xa140258a948d13 0xad415c8605029a 0x119a142ca290d12))) (q (q (w 0x1f1a34bc5c30b9e 0x1fea350c7c90002 0xd942a646af861a 0xa7c14d81b50b6a) (w 0xf43ff4365861a 0x3e40d046c98002 0x290405e815d0146 0x11541d28cb300be)) (q (w 0x28e04582d906fe 0x2f6288850f1871 0x110e3d9803d0885 0x77a389c4b70785) (w 0x1aea0efc50b10ba 0xb64482455b8ab6 0x1c4e26387128e73 0x1c9a27fc88509fd)))) (q (q (q (w 0x82416d8269137e 0x15743ad808b11ca 0x1e2c3bf81af035a 0x7c00c802308c2) (w 0x210c39d44618df6 0x1d6c16d88e48ea3 0x1bec3bf875f0aba 0x1ce42ae86b88ecb)) (q (w 0x8c00c86d50efe 0x189c4f14739803e 0x131c04247678bce 0x32c06f8012810b) (w 0x16042be401384fe 0x55c16e4781835a 0x1d4436b415782b6 0x6437d84610e72))) (q (q (w 0x1e2a16ec023003e 0xb74186846195ca 0x32c41542dd8eca 0x1d46210843a8e73) (w 0x2a1a3b2c0710af9 0x124c56343418682 0x1f8e26184508f1b 0x18f421184f10ae5)) (q (w 0x35c06780c3095a 0xf0a211c6a901a6 0x2e4a256c4bf0966 0x4643a2457385fa) (w 0x31406a863c8d53 0x1fc62848b7e8fdb 0x1132410c50516fd 0x4dc36a482b81fa))))) (q (q (q (q (w 0x1fc36a48458266 0x2ebc073487380ea 0x21d61578007144e 0x148a43fc49d1081) (w 0x26b2442c09706fe 0x1540a0488f84fe 0x11dc1d080af0bae 0x2a4c522840b08de)) (q (w 0x109c3c78b750966 0x2c4454081488817 0x1b4c55387d6913f 0x1c5c17880bb1142) (w 0xfc05f8427036a 0x2102178c80b1746 0x15c439b84cb062e 0x2a9c36980af01e2))) (q (q (w 0xa7c45087d70bae 0x15c605f84270f1e 0x3cc3698397113d 0x102c41285710f82) (w 0xdfc0da82f1028e 0x2e8c01f80bf001a 0x12ec00d42f19016 0xb6c356440b899a)) (q (w 0xbc617888a88ae3 0x8de11b823106b9 0x227e0678317053d 0x1a22451c42b15a1) (w 0x71c4544689866a 0x210444787c11183 0xbc440c880b007a 0x231616187a9036a)))) (q (q (q (w 0x19ec08f8c5304e9 0x92433a866d0c7a 0x218a468c35d06b2 0x1a1408f834b09f2) (w 0x92433a866d0c7a 0xf4411b835d06b2 0xa0414f8c4f01a6 0x71c3e0830d0506)) (q (w 0x225441782c30f52 0x21040da87f9107a 0xbc440c880b007a 0x58c675434b918a) (w 0x1f040b1c737020a 0x17dc4ca82fd0626 0xf442085b50696 0x1f5c17888191016))) (q (q (w 0xc4c0b1434b918a 0x1f0446287d705fa 0x21040da834b135a 0x202c1788819007a) (w 0xf94200416386ba 0x14aa342c5210a36 0x209426e84c30336 0x39c0ba830f082e)) (q (w 0x253c62a806900da 0x1ea413986f30eae 0xd2c4d687f9107a 0x202c01e8841036a) (w 0x5e40b182f11032 0xd2c4d687c11182 0x202c01e8841036a 0x27f2036c2f11032)))))) (q (q (q (q (q (w 0x23043d48069019a 0x20f44a78a7718aa 0x1902034c8410ff2 0x1a43ab40cd8656) (w 0x1f040b1806d0e6e 0x21040da834b135a 0x202c1788819007a 0x1b61c6845680d3)) (q (w 0x126433a88a709f2 0x17e441b823107a2 0x20f42da85b90bee 0x33436941638ff2) (w 0x7040e28bd911f2 0x58c4d687c10516 0xb6445e875714ee 0x1a438b81b50fae))) (q (q (w 0xd64124832d02f2 0xf4420831306ba 0x33617888191016 0x210418982af07ed) (w 0x202c1788819007a 0x1dc36940cd819a 0x1dd405d83b10f5e 0x13941e586a682c7)) (q (w 0x17742fd8abb0a42 0x12941ae85f904e6 0x1fe441e8163104a 0xf442083130f52) (w 0x20640348717019a 0x146a066c80b05e2 0x123c26188250fe6 0x3e40c588a882c7)))) (q (q (q (w 0xbc4034871702c6 0x1a606687371016 0x10f421d837119d1 0x58e28280b8819b) (w 0xa7c1b2853d105d 0xc3406b88e706e2 0xbc61c0882a82eb 0x1f8a195c4bb0895)) (q (w 0x3cc225434b81f2 0x2cc1b543f78856 0xec50a4499807e 0xd2c58781610896) (w 0x20d201dc1990986 0x1504290434b8aba 0x162466144f9893a 0x150609a846c8a7b))) (q (q (w 0x16261da83bd09ad 0x190654983930035 0x30e2379c9fb0e7d 0x3d40ac47758966) (w 0x4e409a87268fc7 0x20ae13382288fe7 0x42244ac9550a3d 0x277c61c48bd802a)) (q (w 0x23061f989e1195e 0x16c42d782431055 0x1034581424385de 0x92c5ba87749057) (w 0x1dd621389f7001a 0x11ac242c4850ba1 0x1482059c0af0166 0x17461fd800d091e))))) (q (q (q (q (w 0x1154032814f0dfd 0x2e8c05f85d10752 0x1ee42ae879106fe 0x1dd43da445593ee) (w 0x2f4437445588aa 0x17462eb8b04817b 0x104c3da848f12a5 0x215e42e88568eeb)) (q (w 0xad44ea85b90f11 0x21762ed833916f2 0xd1e1a3811910c1 0x218631388950f81) (w 0x1dd42028b731871 0x27dc2bf882b0b62 0x1ed41fd8860912b 0x218644a89f719ca))) (q (q (w 0x1cfc10ac4ef0429 0x189c3e08ce50f6a 0x21842d58591112a 0x1e42430c9f70afe) (w 0x30641f946ab8d56 0x1f0244ac4430f6a 0x31440cf466b8cd6 0x2304262875f0c82)) (q (w 0x306444a8d05192e 0x17ac13b827b0f6a 0x1d7c4fb86ab18ae 0x19aa2f5c8610886) (w 0x9a42f5873f1246 0xd822f5c9f710c2 0x289439f466b8066 0x22560408b0890c3)))) (q (q (q (w 0x297a1a3c4ef068d 0x9a44c348c58ba6 0x166428888c491c3 0x120e2418612918b) (w 0xb3a472c4dd12f9 0x23a62eb8293027a 0x23e603c83950945 0x30e247fc49d1615)) (q (w 0x178c5e74901897e 0x176c3098ad704ae 0x178e00e88bc84af 0x22f62248bc70919) (w 0x241628285091871 0x2f3a48ec22f0509 0x29dc1ad835d0676 0x253e3138ada924f))) (q (q (w 0x187c5b382671249 0x249631382678bce 0x2402312c8ab0c49 0x65c04948ab8966) (w 0x315a049c0a5014e 0x29e2d7861b0bde 0x1a1a2f7c5591001 0x81411dc2ef0476)) (q (w 0x17c08686ac85df 0x34c01688a0821b 0x33c3954687932e 0x45c66049018e12) (w 0x45c31b49518222 0xcc431d41118222 0x130c29943318676 0xf43ec45338336))))))) (q (q (q (q (q (q (w 0x10c423f49538fea 0x11fe18987288863 0x1d2a4aacb150451 0x59c3aa497993f6) (w 0x10b44a1497f9082 0x11608080449287 0x261e0e583230555 0xa2c4b887f713e5)) (q (w 0x1e64000879a9327 0x267e68389a8932f 0x113422484bb0bc5 0x1544387444d8852) (w 0x268e20e845715ae 0x184a4d4c23106ad 0x1afc3398a0107da 0xc342ed89a90af6))) (q (q (w 0x129c24b87110022 0x176c2fc830d17ae 0x11d449046bf861a 0x184c308824d07da) (w 0xf442f98a4f06ae 0xc3443885db132a 0x12cc25f8c409243 0x233e14888ce9353)) (q (w 0x229a199c0f30665 0xd642fd82490796 0x26be5328a6706ba 0x12e026804b1321) (w 0xe461c8849518e5 0x1c4c2cc839310ad 0x18ac209850b0a52 0xaac4bb8548892b)))) (q (q (q (w 0x6b40d8841d0afa 0x29e432c41b38366 0x2a6c52684f907ca 0x1b5424a8777093a) (w 0xc4c3af80270366 0x6c401182fd061a 0x1e140d6801f0032 0x1d943b782dd1562)) (q (w 0x66c29741b188c2 0x181402988748367 0x484113885b0572 0x89c2a982b88a5f) (w 0x31cc15b47858242 0x18a41334875856a 0xd5c11885f69323 0x13045cf49cf8622))) (q (q (w 0x211609d884493af 0xcca24cc1ad0931 0x10b4410433381fe 0x150621785409043) (w 0x215a121c23b0485 0xc5c4cf48578a22 0x14e0298390933f 0x155a1c8c5671519)) (q (w 0x30f44c945578786 0x2a7c109865c9327 0x18d652886348427 0x95a009c00b0025) (w 0x29444d7425794d6 0x26be323874e8cbb 0x277e41a85591059 0x6940e3876d06d5))))) (q (q (q (q (w 0x2d4a3b6cc5113ea 0x10ec1e6814b100e 0x1f52403c8e7083a 0x2786000871510b6) (w 0x212c00183e906c1 0x1efa4f8cb53100e 0xd924f9c71501ae 0x284606b8a0797ee)) (q (w 0x10e42fd83cf0d19 0x36e18980db0956 0x117c627857509b5 0x10de1868371086e) (w 0x1cd44208cab0641 0x10ec528866a89b7 0x159410b466b8872 0x2ac1b088e6842f))) (q (q (w 0xba464140ab8006 0x229434a42e985da 0x145c471852a85db 0x2f545748aa8914b) (w 0x10741d684970eba 0x137458687568ebb 0x12dc20981990a56 0x286e1888284942b)) (q (w 0x31e2494c8431252 0x1adc21d85b516fa 0x1de428084a70f12 0x339c5a983e91252) (w 0x20f43fc841d0a2e 0x1f5c09080011082 0x10e2494c7170ef3 0x28541b887370956)))) (q (q (q (w 0x1f5c3bc87170e4a 0x10740008ceb1082 0x12ac497477988e6 0x2fc0ac843911c6) (w 0x21945a9805f11ce 0x1c941c5839b06e2 0x114c28b808b18a2 0x19aa02fc41d0002)) (q (w 0x12ac497cbfb0e66 0x438a86f50bb6 0x15743a74a15883a 0x2194518c73d1443) (w 0x275202fc3bd00be 0x2de44e7854f14a6 0x1c3c2ed8bfb0672 0x1074000805f0e2a))) (q (q (w 0x229202fc00708e6 0x115c24784ab09ba 0x1ccc1c5866b13f6 0x15745fd879318a2) (w 0x1c043ea87cf0bb6 0x104c20e800100be 0x2dba02fc4730a72 0x1de402f874109f6)) (q (w 0x20d419c87848a9f 0x159c1664a358002 0xb3619c8b790f0a 0x153c51a8a378bb6) (w 0x1c29c877900be 0x153e2da878880bf 0xa1c35880d5100d 0x1e142a9838f066e)))))) (q (q (q (q (q (w 0x1ac60908b5319ce 0x1d3c42183371435 0x14e428b86b11062 0x1de6090800708e6) (w 0xaac2e6828d12a9 0x3242b680da8f0b 0x1c62064c41d1396 0x2d4a06dc6f71366)) (q (w 0x15b609489070aa6 0x32f206dc0c901b6 0x1c3c16d808b1176 0x1de429c81c701b6) (w 0x3240cc871e81b7 0x1e2637e87a11652 0x1bbc0cc89b50e61 0x1574387819d1652))) (q (q (w 0x1af461b8a06833b 0x1af629c85610f72 0x145c37b88e31651 0x3242b685070c56) (w 0x6743c480db0d7a 0x18ac00385390ef2 0x14a2064c05f0a0e 0x104c20e87251302)) (q (w 0x136c0e3878481b7 0x1e2c05f80d113e6 0x1c5442d84db8e2a 0x15743d38cab01b6) (w 0x182c00080c9106a 0x32602f85070c56 0x28cc1b8863718d1 0x534032806b0746)))) (q (q (q (w 0x12dc0d987410dca 0x104c20e89c70e46 0x1f4400087d5000e 0xe3c2838b530716) (w 0x1f3c02f8b53071a 0x25aa0d9c98f0192 0x6641b8848f1406 0x1c0459487250a52)) (q (w 0x1f3c2ae87930366 0x18ac28380c90faa 0x17e209800100be 0x23742c1895b1645) (w 0x187c16e832d0193 0x18ac2ea85ed0a0e 0x31443ed80428367 0x1e9c3738a7b0eda))) (q (q (w 0x20d438a855d0762 0x10e15784130f16 0xb64628810d0735 0x285438b410d8eda) (w 0x14e421a8453021a 0x17c0d98473077a 0x1c5c4fd86f6821b 0x268a35ec1990adb)) (q (w 0x2cba3bcc717185e 0xe0c3bc82d90fb6 0x10c16e810d0d7a 0x6cc2298435077a) (w 0x15b2086c00100be 0x10c0d9810d0e4a 0x10d400083bd00be 0x31dc675410d88a6))))) (q (q (q (q (w 0x10c0d9855d021a 0x10d400083bd00be 0x12ac452410d88a6 0x19ac26e84fb091e) (w 0x176c5fd873305da 0x10c086870f106e 0x421a84530366 0xef429c8413083a)) (q (w 0xa22021c05f08e6 0x16ec50880ab05d2 0x19fc34d800f0d8e 0x1ccc007c3b30d3e) (w 0x1fa441b85db17f6 0x11cc29c841d1062 0x2ae021805f055e 0x19cc4ea860f0fa5))) (q (q (w 0x293a086c5950ace 0x6ce3d187bb0ae6 0x43634d810d1901 0x71c59889770a99) (w 0x15d439e873f0513 0x6cc086831117ae 0x157429c80011422 0x107439985db17f6)) (q (w 0x15d45eb41b389f6 0xa265c9828905fa 0x17c27d87430365 0x6ce23980430156) (w 0x6cc174c69915ad 0x27c2055c0ab083a 0x2fc21d843d094e 0x31c40ba87c11662)))) (q (q (q (w 0x17c2398539083a 0x2ac41e8ceb0086 0xf34017868c8157 0x10f40a78115023e) (w 0x107406881490876 0x4055897e8367 0x6c406440438086 0x17b4283861f065a)) (q (w 0x17c021862b0baa 0x17e46e894c8087 0x1664618837b187e 0x29e2ea878b014e) (w 0x7e4055c8dd174d 0x20ac61f8c5703fe 0x1434618837b0b02 0x104c31585d5014e))) (q (q (w 0x66439a40a78f16 0x1d54504886718da 0xec43b6808b0f7e 0xe12064c2af0f16) (w 0x2cc44f942ed89e2 0x13dc0364385817e 0x6cc1768385095e 0x29c42080c90e2a)) (q (w 0x10c29c841d0a2e 0x15743d387f51072 0x1d52036c001106a 0x403687d510ca) (w 0x2bf41bd87ea814f 0x114c628872501b6 0x136c4f040c98c56 0x29c4208cab0192))))))))) (q (q (q (q (q (q (q (q (w 0x20d42ae87a700da 0x4845a9406d8002 0x29c44786fe814f 0x311450387aa8193) (w 0x8041d1838b0192 0x16040e381b506f6 0x18ac3ae89288193 0x20da06dc06d0a72)) (q (w 0x1d7428b87d70d62 0x30b20d9c06d0a72 0x6cc51c8c330d62 0x1d7441580430a2e) (w 0x2d92100c53900da 0x20ac10087171472 0x18d2100c0db0086 0x15843518689181a))) (q (q (w 0x2cb435883e91062 0x1d7420e812119ce 0x1434461862085db 0xbb461683858b32) (w 0x1c02185170366 0x2d920d9c53900da 0x3240d98717070a 0x10c209820104d2)) (q (w 0x2c4a064c0db00da 0x35406282b70a9e 0x1d745a9885b0aa6 0x1e843d18121083a) (w 0x14e406487930dfa 0xb341c340c980da 0x1b42ed8539000e 0xce44e7810c8367)))) (q (q (q (w 0x1c04388870f1376 0x1d745fd87330366 0x14e420e80c90bb6 0x28da064c00700da) (w 0x32fa0d9c06d0a72 0xae417285f503ae 0x15d4114885f139e 0x169c4a5832d04ba)) (q (w 0xdec1c441d78c42 0x16640eb42018826 0x33ac1008c331472 0x13741f481b301b6) (w 0x10c2098ce716a6 0x1b4003877f03da 0x1c3c3e781211062 0x1d3a064c0c90aba))) (q (q (w 0x17a06dc4dd16de 0x1604619405f8baa 0x17c4a581cb0b32 0x18ac06d8a110f72) (w 0x104c387877f106e 0x36e064806d0086 0x9e411c85811881 0x160c4a58b230b32)) (q (w 0x6c45c741b38826 0x6cc02f87810786 0x15cc3e041d78aba 0x27b4134817506ba) (w 0xc84637420180da 0x1e3c0ba87c11726 0x291212ec06d0473 0x80413b859d1056))))) (q (q (q (q (w 0x10c3d4871704ba 0x80606d855d0192 0xa4445c81fd05a5 0xda411481430746) (w 0xf0c012801b15fa 0x315a0a1c50d0fd6 0x1e040fc81ff174e 0x104c0a185811056)) (q (w 0x75c2ae81b30baa 0x6c446e41439956 0x1bf45b7873c83fb 0x75c26e81fd0286) (w 0x10c22982010366 0x50e06d855d0192 0x9dc0f082d51699 0x1c5c0ba82390f82))) (q (q (w 0x15740a1862b0f52 0x36e064806d01b6 0xa240b38a110e7d 0x107403680db0192) (w 0x2d4c2db86548287 0x32c11a838f135a 0x2654306800501be 0x1bfc08686bf140e)) (q (w 0x13ec3a183b30286 0x2fec39982af05d2 0xa2410b85390eba 0x36c2ed841d0192) (w 0x28443dc400580da 0x107414480050e1e 0x1603680db0192 0x20c438787e9001d)))) (q (q (q (w 0x176c5fd85390eba 0x1cf2007c41d0e66 0x144fd800f0aba 0x1b406d80c9055e) (w 0x3104247818c800b 0x33ac1b8837b0872 0xba41c58c51178a 0x1b4021841d08ae)) (q (w 0x1cda007c55d000a 0x229431586bd09f6 0x123c25585290a56 0x140a3806d0826) (w 0x38439e40c989ba 0x19ac1e785fb0626 0x10dc5a9839b07c2 0x2f14324838b00ee))) (q (q (w 0x10e41b880330e4a 0x1d7400780c90876 0x1b429c841d08a6 0x2d1a007c55d000a) (w 0x2fc64486ad05b6 0xdc45a988e7021e 0x1462887250716 0x176c49740db801e)) (q (w 0x3240ce862b19d6 0x140a3841d09ba 0x1d7400780db0f42 0x1a52002c06d0a72) (w 0x10e461984a707c2 0xe2c5e2837106f6 0x10743ae800508ae 0x20c403680430a72)))))) (q (q (q (q (q (w 0xdc41634005801e 0x2d4c1c588e70296 0x256457583b2801f 0x129c0a6804d18f2) (w 0xe241b88439092e 0xfa400780d5018a 0x10745a9884b06c6 0x400289df0826)) (q (w 0x1d7429d8aa8801f 0x26ba021c49717aa 0x3e002800f0236 0x1ab445281291191) (w 0x137405f848f1912 0x115c4738439021e 0x1c941c5837116a6 0x1074007837518a2))) (q (q (w 0x146868a9d0826 0x10e46318374801f 0x277c00784ab138e 0x1420e80011a1a) (w 0x3e0b2847a800b 0xc545eb82351259 0xdb42b486d680db 0x11d42fc40c986d6)) (q (w 0x440040db8bba 0x31e2086c80f01c3 0x4a60a7814d023a 0x1c120a1c31710f5) (w 0x5c20b2c1350272 0x154c5a7417181e2 0x67601e880282eb 0x75e40881b38002)))) (q (q (q (w 0x1fea100c4b11865 0x1d3c46a821785fa 0x343211cc5e7106e 0x1dfc46a831f0e06) (w 0xfcc10082390b16 0x80631681d70992 0x8a211cc3e90d15 0x9762e682911876)) (q (w 0xa263d3803d0f31 0x1f8a163c42716e9 0xf6452c42cd8102 0x23ec32442d3873e) (w 0xbb62618b5a85cb 0x2c82042c0850c81 0x32c218fc4290966 0xbc24d8637172a))) (q (q (w 0x10ec08a811f00ca 0x239c1b88149029e 0x208c20e87f51072 0x12445074115800a) (w 0x212c28d805107c6 0x20e422b83c90a3e 0x14411841d0fea 0x236c0a6411f81aa)) (q (w 0xd8e20e883f0ade 0xd8c32988150765 0x31408f84e509be 0x1fd441c811501aa) (w 0x4560028823083a 0x255c2a882150ea9 0x210441a80051046 0x208c5fe8754823f))))) (q (q (q (q (w 0x45453d8363800a 0x2d4c2a98052870b 0x4960928287144e 0xe1e34081c313bd) (w 0xe1c49e810f1095 0xd8c3ea875509d2 0x1c5400288230f16 0x4561c2811f022a)) (q (w 0x45408fc34b0f4d 0xd8e0408bca822b 0x1f5404f8133183d 0xb6c3f389de870b) (w 0x12e024804a870f 0xe2609c81350da1 0xe8e21484b31105 0xef625f80ff1139))) (q (q (w 0x1e2c01d8387023d 0xb6c08f438781fe 0xe1e411838707b3 0x57435681a906c5) (w 0x47a1b1c3d901fe 0xe161b180ff070a 0xf664f583810711 0xd8c1ec8bfd102d)) (q (w 0xd8e1c28755070e 0xa2c07d80eb13a5 0x127c1b88440870b 0x22c4ff8823074a) (w 0xe5c07b8735017e 0x205c07d80eb0da2 0xe1e1b18809022a 0x4e41c481c51979)))) (q (q (q (w 0x22c1c385710276 0xd8c4048115102e 0xa2c481436385b6 0x4d421789f8870f) (w 0x47e1b1811e8713 0xd8e0a4877b029d 0x1eca1ecc4550f61 0xc9a239c3d9191e)) (q (w 0x11d63af87ab118e 0x11d423dcbfd0e7d 0x123c2528b9d1136 0x22c2f587bf0f62) (w 0x338223acc8f0f22 0x1dc393808b0176 0x582248c7b10102 0x139c64f416181f2))) (q (q (w 0x1ec424887ae895f 0x1fcc1b680bc8923 0x1ecc1bd83970712 0x1e4400286e718a2) (w 0x27dc2ae83b10922 0x2f63af87b90826 0x3042248c62b16ad 0x2e2c22e44db9416)) (q (w 0x13de432873e89e3 0x163a2a7cca50f55 0x20c1d443f587ea 0x13b445345538706) (w 0x1c9c2068ac48ac3 0x10bc44a83970c82 0x1d7c23584690172 0x148c01c89168ad3))))))) (q (q (q (q (q (q (w 0x12745ef456d8b96 0x13de27b87b28adf 0x1b141d9857b17a9 0x15ce2738a9a8ae3) (w 0x1efa2c5c23717ad 0x1676500858f8bd6 0x1efa2dbc0e90e4d 0x11543d984430de6)) (q (w 0x183603386368b77 0x29dc27c85611535 0x15643474561944a 0x27da307c60b0a2e) (w 0x187c3c885c51876 0x1eb43dd832d09b6 0x8ae3af805f0456 0x15643db85831645))) (q (q (w 0x1bfc115835b04d2 0x1d7c315805f0f72 0x1e42115c5d7017a 0x15d417a46558aba) (w 0x16442c98cbf127e 0x176c5008a7714ae 0x1fec11785eb0f7e 0x1f0419f892304d2)) (q (w 0x1ee43d687bb0456 0x8bc2f089d48457 0x1fec3098a470c2a 0xf1419f87ad1246) (w 0x137428589050f82 0x1a9a115c7b90456 0x158452684ed150a 0x299427c8a251536)))) (q (q (q (w 0x1eec2f587bf093a 0x8ae11587b50f5a 0x1408a88ff0f69 0x1cfc11587b30886) (w 0x8ac2dd87b08457 0x1ecc2ae847485eb 0x1ec43dc86ff08aa 0x268462a44758456)) (q (w 0x11cc3d9837f091e 0x11ce3d8845513ee 0xc4c2b0c65d0a41 0x11cc39f45bb894a) (w 0x11ce3da84750456 0x187a23ac4c11321 0x17641ac832d0c56 0x123c2618a0d0bf2))) (q (q (w 0x137423a87bf0922 0xbd43e085d508e6 0x11d63af822b0f62 0x7c22ecc22b07b1) (w 0x25b20f8c9f70826 0x1dd41d085e1817e 0x19ce590837f012e 0x19cc33fc5590f6d)) (q (w 0x8ac3d884f10716 0x17643d986ff08ea 0x181458944758f72 0xbd405e87c089e3) (w 0x11ce23a847305eb 0x43c22d838b03e1 0x11cc20d84270f66 0x17020f8c22b0f62))))) (q (q (q (q (w 0x11d600a808305c6 0x1e402b82e311dd 0x10ac3af84750e4e 0xbd411587b108e6) (w 0x128c33f41f183e2 0x2e045c5845b0716 0x10a4215841b0e4e 0x109c3dc87b30dfe)) (q (w 0x8ac3d882f508e6 0xe0465942e383e2 0x7c417182f5802a 0x8ac3d88473084e) (w 0x1c9c43589f683e3 0x11cc21585cb03ca 0x1bfa171c22b0f62 0xabc47788c716da))) (q (q (w 0x1ecc27481ed0836 0x8ac3d88473084e 0x116223ac1f10f6a 0x106c2748475021e) (w 0x1ec423984270f66 0x1cfc0f887b50456 0x7c63dc865505c6 0x128428c83cb0be9)) (q (w 0x46c18784f08457 0x1172171c4e910a2 0xcd431d44738236 0x17d42d9866a88eb) (w 0x11544de87b28947 0x1eac3da85eb0f7e 0x256c2d444f183e2 0x164449f85750c5e)))) (q (q (q (w 0x1ec424e89851402 0x182c2f587bf09e2 0x11ec3d544f18f6a 0x1efa23dc7b503e2) (w 0x1ed41ec85eb1536 0x249a2d4c47b0f66 0x140c453811914c6 0x11ec1ec87b28b83)) (q (w 0xf9443085c087b3 0x299c27c8a65149a 0x13c43d687bb093a 0xf6437f85a908f6) (w 0x163c0f887b50f56 0x28ac344866e87b3 0x1b9c2b48371021e 0x174c35587ad0f76))) (q (q (w 0x13e426e84f10f82 0x127429083e507f6 0x1eac3d885eb0f7e 0x1ecc1ec845503e2) (w 0xf662d487b508f6 0x283459f40bd817a 0x1f0422a87b10b1e 0xf640cc8721017a)) (q (w 0x1efc50687fa88f7 0x66439f847b0886 0x11ee05e87c107b2 0x1f040f88afb0f55) (w 0x2302278ca0d017a 0x15a61ec84430c5a 0x131c25b846f1871 0x15a43df84f107b2)))))) (q (q (q (q (q (w 0x94c42e83908b1f 0xc4456582b909ea 0x43c50085f90606 0x30e41f0873f0b1e) (w 0x1eb424784c7096e 0x7c43d5833907b2 0x15a43df84f10bb6 0x2f43e084550f62)) (q (w 0x56416685b684a7 0x22c2958463072e 0xf64129841318a2 0x13dc2b487bf09e2) (w 0x2f43e081f10f56 0x153a05ec6ab08f6 0x183c1ec425383e2 0x46450d43e18ba6))) (q (q (w 0x1cfc19684639086 0x1eb43dd875f129a 0x2f437f81f10f56 0x174c1ec850b0c56) (w 0x83c02b81ea88f7 0x27dc13c81c3040e 0x7c405e82df08f6 0x1ee41f0859b0d56)) (q (w 0x2d5c1bc8c0483d7 0x1ec4455841316aa 0x16640f587b3000a 0x27b20f5c3d90c56) (w 0xf64315825312b6 0x1fbc65f41eb83d6 0x273c2ca8593127e 0x16ac2ed8a010aea)))) (q (q (q (w 0x23842f584130f7e 0x1eb43dd84550f62 0x1eac19c87b907b2 0x94e0f587c103e2) (w 0x1efc5008833044d 0x1eac3d984430242 0x16442ce422783e2 0x1f0419c822704a6)) (q (w 0x7c43d587b903d6 0x190205ec0bd0dfe 0x211416841eb8786 0x18b447641f193ea) (w 0x147c11783e6844f 0x296c4758a470792 0xcfc1ad87fb042a 0x188411d85ac842b))) (q (q (w 0x2a942868599080e 0x15fc4f184b5098a 0x94e2f38773192e 0xf6625a84c51549) (w 0xf86283850d1549 0x284a1f3c48f0bc9 0x1fc401044438226 0x127c40444559042)) (q (w 0x13c631688f088f7 0x38c513833517fd 0x6fc33386650ca2 0xf407044f78062) (w 0x7be0f7892c81c3 0x14b20d3c1a70179 0x2022286c28b05ae 0x21da296c817022a))))) (q (q (q (q (w 0x290c12c454f8206 0xd1412a859503b6 0x143c0b588b283b7 0xc1452a416b8bda) (w 0x9661e78ae684ab 0x2e21e7c7391141 0x22722b4c5d30a1e 0xe541cf458f897e)) (q (w 0xf1c08e8bc88b3b 0x53c210841f005e 0x2d2c4be81490a42 0x107e24f80d10c66) (w 0x50c18b84a51331 0x13417189588287 0x214428f83c907c6 0x18140a684e9164e))) (q (q (w 0x13e42768658809b 0xb8e06b849d1536 0x1c222d4c50b00bd 0x16de38385ad800a) (w 0x170640c80051015 0x176639580050e51 0x17ae5528005166d 0x183e02b80550591)) (q (w 0x4f42cb836b073d 0xda41cf4621827e 0x190401080250c67 0x175c28a862102c6) (w 0x19460b183c28c43 0x4f44e881630c81 0x11bc01046558bae 0x19be2eb813f1042)))) (q (q (q (w 0x19ce40880051005 0x15ea33fc235053d 0x10061e584010d86 0x109c5538abf0895) (w 0x47e08f87148d03 0x1a2e24e84a50e51 0x2032346c0370775 0x384407468f8d92)) (q (w 0x1a662508bda8d2b 0x23f2351c2ff10a5 0x21b2355c5131896 0x16d44ca46ad81ae) (w 0x1af64fd87468d63 0x19da35fc0011019 0x1ac414d46c38622 0x1b264fd874c8d8f))) (q (q (w 0x258a373c4cf116d 0x12dc00d46f3852e 0x104c17246ff898e 0x1c0e55d872285cb) (w 0x452028c0511851 0xaaa390c00110da 0x4a392c28f01e6 0x43a44013809e)) (q (w 0xad400982b28e4f 0x1afc3ff401384fe 0x20044d3872e8d7f 0x7be18681ee8e67) (w 0x7ba195c4290655 0x32841b541ef8672 0x6c44b47398dfe 0x1d7662687a68e7f)))))))) (q (q (q (q (q (q (q (w 0x21c23afc3130e55 0x4640a6476d891e 0x260c3278a948ee7 0x1c53985131452) (w 0x1cfa3bac339055e 0x2c41b4473f8042 0x2c62248b3b091a 0x5f2359c6b308b1)) (q (w 0xc5c2fb47798672 0x11d619784748bef 0x112a3bdc4cf16b5 0x17a62f484b9117a) (w 0x18dc56785770d3d 0x177406380d916fa 0x17e459a85fb0b66 0x31e13f831716ee))) (q (q (w 0x31c2fc83e3136d 0x183434f43e3862e 0x289451984ed0d4e 0x13e43028a9b149a) (w 0x24222d9c119029a 0x14ec33545fb81f2 0x17d620e8bfb0bea 0x17d42da8175056d)) (q (w 0x1c840928b530066 0x132092c49d0ade 0x5d6187804d8236 0x133425d8a3d1881) (w 0x287c05e45f5884e 0x19ae2778a9a8c1b 0x2fe210ac4ef0429 0x36c32e458b8b16)))) (q (q (q (w 0x40e0818a228cbb 0x29320bac4e902e9 0x2e8c3cc84f90426 0x138c3d187951a1a) (w 0x1e8c0ba879b09da 0xa8c686421394ee 0xa8e1bc845101fe 0xeac5b086190d71)) (q (w 0x15459c4619884e 0x2c641bc86190892 0x109c51e85d31882 0xce4489461995ee) (w 0x1e1619b84628f03 0x13c2082c1050179 0x64c30e44118822 0x25a457041938b36))) (q (q (w 0x3de07b80bc89e3 0x2f22cdc30d1335 0x331c14d428f851e 0xd641ae82490466) (w 0x1e26249851a8c3b 0x142c39e8c550f35 0x20123c7c62b0a52 0x1e023c8c839007a)) (q (w 0x18b420985a70b22 0x48422988b50d1e 0x17cc40185591102 0x33c11947818002) (w 0x26541168c468f57 0x8de184823706ba 0xa8610482a10419 0x2f20e0c1c10179))))) (q (q (q (q (w 0xaa405e42a5854a 0xb4616880bc8553 0x2f2153c2a70179 0xaac05e40ff81fe) (w 0xab615680bc8557 0x2f2084c2970211 0x3bc05e41018202 0x3ae07580bc81df)) (q (w 0x2f2079c0f30179 0x41c05e40fb81f6 0xb6e16d80bc820f 0x2f20e2c1c50179) (w 0xb5405e42038406 0xb5e16b80bc85ab 0x2f2145c28b0179 0xc6c05e428d851a))) (q (q (w 0xc7618e80bc8637 0x2f20e3c1c70179 0x73405e41cb8396 0xb7e14b82de839b) (w 0x2f20e7c297039d 0xc8c05e4325864a 0x1eb644180bc8647 0x2f23d8c95f0179)) (q (w 0x279405e43218642 0x1ed64e480bc8f67 0x2f23dbc9710179 0x24ac05e47b99372) (w 0x98613080bc8f77 0x2f23dfc9dd0179 0x27a405e47c193ce 0x27e04f80bc8fa7)))) (q (q (q (w 0x2f23edca5d0179 0x21e405e41a98352 0x1f9e56e80bc8fc7 0x2f23f7cadf0179) (w 0x2c6c05e47f19476 0x23604680bc8fe7 0x2f2403cb430179 0x28b405e40918122)) (q (w 0x20ce59280bc902b 0x2f2043c0870179 0xa5c29141a38346 0x20fe56180bc8a47) (w 0x2f2428cb310179 0x244405e485d9262 0x6960d280bc90bf 0x2f23c1c7830179))) (q (q (w 0x2e4405e477d8efa 0x21964fa80bc90c3 0x2f232dc65b0179 0x2be405e486b94fe) (w 0x21e663080bc90db 0x2f243dcb930179 0x25d405e48839932 0x226e14b8c26912f)) (q (w 0x2f244ec8af0179 0x1c7405e48a599b6 0x42e08580bc8e3b 0x55a349c2970d25) (w 0xfdc05e4157852e 0x228e45180bc87ef 0x2f2455c8b10179 0x11405e48af9326)))))) (q (q (q (q (q (w 0x22c64c380bc808b 0x2f2226c2970899 0xa5c2f143338666 0xe8e1d180bc8bc7) (w 0x15b21c3c3870179 0xe1405e456d852e 0x7c60f880bc870b 0x2f2286c50d0179)) (q (w 0x1a0405e411f823e 0x1c9639280bc8d03 0x2f214bc2971109 0xa8405e43bd877a) (w 0x10f42dc8972817b 0x13fa017c02f005a 0x176c308884707da 0x37c0dc88a08543))) (q (q (w 0x37c65c829e8373 0x190e01e86428c23 0x1462063c4a5018d 0x15ac06384e507c6) (w 0xabc00384a50bf2 0x1c9c3a340c7862e 0xa3418d82aa87c7 0x5ce24081728637)) (q (w 0x1b0a240c50b1651 0x109c51e43038606 0x1b0e28584908a33 0x109c011888d0ca9) (w 0xb7406486da8e4f 0x1aec2ac86d88193 0x2a9c0068891110b 0x20da393c727084e)))) (q (q (q (w 0x1c9c3e786c30ef2 0x27343c185e9106a 0x14143bf842708aa 0x23641cb89fe911b) (w 0x22342de844b0162 0x2c621385050efe 0x2bc36c88d9074d 0x14241c98ba90896)) (q (w 0x1dfe213846f0806 0x2dd43bf80b10aad 0x2b4c58c40b1884e 0x223605781408eff) (w 0x11a401188bd0049 0x2cec349810908de 0x224616384270b7a 0x5040b181eb08d9))) (q (q (w 0x12320f5c47708aa 0x11bc0b783c30a0a 0x7ac2de814106d2 0x11bc4f7802082df) (w 0x2eec0cf4455872e 0x115423284130a56 0x7ac59d844902de 0x5be1638727084e)) (q (w 0x9428288910171 0x741fb80af08de 0x115200ec16f058e 0xb7422483690272) (w 0x109c0a38b9d01da 0x1544ff416f858e 0xb1e163839708aa 0xb1c22ac5590d75))))) (q (q (q (q (w 0x3c45ad80b1001a 0x109c225816f003a 0x1d345bd870c803b 0x2c65348559105e) (w 0x22a20b7c5db176d 0x27fc10182fd15f6 0x146428480b10d2e 0x4d40578ba30c82)) (q (w 0x1954259802508de 0x80e00e84bf0046 0x2c410182e10351 0x8c32a8519026a) (w 0x9423780af1746 0x29a400e84bf0966 0x2bc0118ba30caa 0x12fc259802508de))) (q (q (w 0x281443840b1803a 0x123c0588837106a 0x9428c84c30982 0x2c600e84bf0966) (w 0x111c1d088d90d19 0x50402a83a68353 0xe4c23784130162 0x50621384770bae)) (q (w 0x109c0d488770775 0x51c1cc82dd0726 0x2c400e85090282 0xdac31941418826) (w 0x50401084ad0036 0x12cc25f80b10826 0x1314320401d803a 0x118c3a340b1896a)))) (q (q (q (w 0x202419c87d9100a 0x186a0a0c7fd0f02 0x6a62e985ed0a1e 0x170c2e7828f03d5) (w 0x80e3c2874683d7 0x452163c7d9100a 0x4e40ac41158002 0x13f41c8415980ee)) (q (w 0xe861e8857a8723 0x111e18685f9132a 0x1532232ca71114d 0x2b9c5ea4477838e) (w 0x8fc1d443ad875a 0x15ee23a8c5a847f 0x170e06f8359125a 0x166c186843716c5))) (q (q (w 0x15744084437893a 0x3dc3af88168b9f 0x2340d28873112e 0x173c3cd408d85fa) (w 0x2a2c1ae808d0c37 0x186c0d28873038e 0x2fc40dd83a0811b 0x17e20d2c21117ce)) (q (w 0x3e404b4211894a 0x1c444a87968743 0xf5426b461b8176 0xc5c252899a8c67) (w 0xf5c1f7873e8d1b 0x172c1bf8545074a 0x2ec03888950852 0x1dc1b543d78c36))))))) (q (q (q (q (w 0x1f2a1f7c3a9073e 0x14841df874b155a 0x1ecc21a85390146 0x12e420983fb091e) (w 0xfbc20283d50042 0x2c8403880bb05e2 0x1dc1d2839707ae 0x148468840a386fe)) (q (w 0xfec24780a3077f 0xbc41f784131642 0xdfc1eb80710176 0x135c045889a8147) (w 0xdac1e0836f074a 0xfbc1ea84130146 0x1ecc1d08b2105e2 0xdfc03880bb07ae))) (q (q (w 0x2ee22784d68147 0x28c290814f0e15 0x2fc20983fb00ca 0x101405d8429012e) (w 0xe941cf83d50826 0xe6a178c48f06fe 0x114c01e83a18b12 0x53a1ebc51705e2)) (q (w 0x1cd21f7c521121e 0x92c1bf87bd06ca 0x1a321b2cba3017e 0x2acc05d444f817e) (w 0x92e125837f04a2 0x113c12583ef0e29 0xdfc5d180bf06ca 0xd9628b848f0146)))) (q (q (w 0xd9448083ef0e11 0x123c051837f07ae 0xf5e260868e86cb 0xbc2227c1b5113d) (w 0xe861b283d70742 0x2722c4c0bf029d 0x1ebc038836b0bc2 0x25a2f0c2f10742)) (q (w 0xdfc04180370ada 0x2fc18b899a8adb 0x178404e87150dea 0xe843d7856d06d6) (w 0x123c051807107ae 0x4ec36505e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,15100207189),(3,1491011),(5,548888),(6,125908847091925),(7,5719953972808401096545890828779538),(8,5704802357),(9,212951378718396210411173249045),(11,30225580726324976785965062),(13,119860593524869),(14,15101255893),(16,119860593524871),(18,119860593524883),(19,702641815212294172),(20,7181353014),(23,3136185197056112009221),(29,68009936495049693761577108),(30,16980287575),(33,68725584355413),(34,59243416400315122732539956),(37,47832446869511),(38,37782843009597782825836562),(40,25692293347692855668432917),(41,3763487110844574400551),(45,13825794191),(46,828754151395762311),(47,9445881505702342918306),(49,7932847631706153353351),(52,139649050722388),(54,572025875844210733),(55,22541666271249),(56,15369674915),(57,13288743047),(66,557140121105158535093331165341),(67,689132665597231156),(70,8449572657244570042420),(72,968358592548855860),(73,4219246330294658315468693994274948),(74,1031448024155627655),(75,125908377288852),(76,4422080338314117699579800034803847),(77,100067236446375),(78,69219157597705528589467701),(79,824251650474549300),(81,15369674905),(83,391859901523484697),(85,631423775873361286408464285858),(88,9335065932723656384674),(89,74357276821027540949966995),(91,963855542610223238),(92,1108007568822427798),(93,567044245993045367547785478300),(94,6494015113552253222964),(99,37782510923150869070675997),(100,7932757550916841160728),(102,77380587539208613629698068),(109,68725852823612),(112,139103522553943),(114,69825498636355),(115,207993875794555023565875363844),(117,84122639949876),(119,86321663205428),(121,117107988783156),(123,86321931657268),(125,84122639835188),(127,117108257234996),(128,86321663090740),(129,7859069666459330330664),(130,117108525670452),(131,117107988668468),(132,5756068780064155664437),(133,1153060607593242676),(134,1139536064413335652),(136,14647012049144898576388),(138,8322211925),(143,138546787024920),(146,2535541388028121224413571705012246),(147,1819512527802261548),(148,15089819494550314622984),(149,9371765728146027634712),(150,3579082729299831611417),(152,212945636025492529259076435972),(160,7896161296493316595737),(161,563003283292266521),(162,3689740657049234284569),(170,123151745212464),(171,6715335502893363134517),(172,968361891083747463),(176,7859141725703172726920),(177,1108009218089869462),(178,8265109703064537825376),(179,69824827088921),(180,1139536614907412668),(181,631415919036265032420110344324),(182,75566055071195379099197597),(183,2576175535806227546357594954498079),(184,120960574529683),(185,121508518396059),(186,4612163453320041848857),(187,1108003719927685270),(189,139103590588564),(190,8389115957),(191,936857587298803845),(192,25388475337674377253666820),(194,32038674262801896899411984),(196,1139548160517439581),(197,125908847075476),(198,140202833838287),(199,628938526582790517986870739094),(200,13893140616),(201,77380661420849021664755887),(202,7932928714643804070023),(206,139095066730580),(209,1148557008569606196),(210,13429792686745225437225),(211,9408969982263881269300),(212,1153061708313092311),(213,1153060607593250989),(216,17114325155),(217,16979378263),(219,562979093835259945),(220,382836208453361669),(223,10773348923201055662084),(224,95119098552372),(226,92919806599220),(227,125905424130100),(229,125905692565556),(230,125905155432500),(231,774711505958502453),(232,1026915284316102788),(233,270245116378251269),(235,16980295782),(237,572013781216280623),(239,9445881514501254865094),(243,139654017433774),(244,95668787273862),(245,68010010372108977739857972),(247,572025875844210729),(248,609135717342171543727269134388),(249,4161085457),(250,563017030140862524),(251,68726255427661),(254,140200551833772),(256,139103321694310),(257,64077680603021518066606105),(264,563017030140657693),(265,3407811281447620062960875039088665),(266,572015433302425631),(267,12684615711),(268,311992928758686608703401328670),(272,959367885968556165),(273,69825833902109),(275,1139541562978214096),(276,102266259734690),(277,563017030140936269),(281,3557138452),(283,8389042221),(284,69827377619015),(285,105016045478050),(287,119859921879173),(289,1153035866635477154),(293,76473007708338881270816924),(295,423386197420032007),(296,139102651064525),(297,77380661434350473959882838),(298,68725651234869),(299,314474552378742799696000467005),(300,490947339595644932),(302,8449433042908752453794),(304,9076626847213594787892),(305,15089733919008555704326),(306,1008859098928046118),(307,77380661434359819607441570),(322,32038969469258819210256406),(323,47832447107091),(324,756672912958324776),(325,12282388532),(326,12550823988),(327,12013690932),(330,9335160511064274591891),(331,8449568144848514482229),(336,21104029996758301810123584488713207838),(337,990909029768560793),(338,846777896962129972),(339,846777896961998900),(340,828760198978109492),(341,846774597487591476),(342,846777896022474804),(344,1153061707440578750),(349,69827377872927),(351,414377898989232148),(352,139651735462053),(353,17046683689),(355,954831846116876313),(356,855785096552431766),(358,720662262310944901),(360,9076653869361651695668),(361,1026942225304125638),(362,101717107875892),(363,101717107744820),(365,101716168220724),(366,1335320),(367,101717040627765),(369,37782843009596684790652953),(370,1153045213020946568),(371,13960249479),(372,4686036001306805198930),(374,123709353599109),(375,472950223541155074972583215240),(378,117662039474309),(379,279253417023758361),(380,5839020054),(385,1842040974185308206),(387,68725651234845),(391,51682885181459),(396,307041168527758110209454997532),(397,842263300809064500),(398,139100906020916),(399,125909182669013),(400,851275997957562420),(401,139100905906228),(402,139100905775156),(403,4462657530877443005536684248989828),(404,1013431976714281105),(405,120410818715796),(408,1751958533391613983),(409,959348643239198744),(416,69826370822199),(419,572010482681241625),(421,16912449577),(424,10201374744),(425,1031445275242373253),(426,139103322087600),(431,80273342496835),(432,32040223973969267557703684),(433,15089828501748629839892),(434,69219157593170591404007477),(435,7932991765588678590617),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(441,1148556458747240655),(442,15302066200),(443,1459221259950268420),(450,609126650177158989979445272628),(451,7932928714642998607924),(452,1148541614467260563),(456,314470321433544560674248949791),(460,999917328669024391),(461,117661570228358),(462,1062975419496824969),(465,1013430326977044532),(469,117112082899092),(470,37782621621646203585658884),(471,1153060608197230779),(472,125909182128261),(473,15053020595190753755202),(475,923326993851793540),(476,92367500075048),(477,932334193106534532),(478,1013427027905290292),(479,123156577353808),(480,986377388634980484),(481,119860593524899),(484,6510329933),(487,119989023840512291746643974),(489,125909249695949),(492,9335065932723589333078),(495,9445881522749269713084),(496,9408852910117939150934),(497,139102583947294),(499,121504558489631),(501,756658069886918696),(503,882758859452784660),(504,954816453692547156),(505,1153060607929049303),(506,77380550641284494938177735),(507,120960574447668),(512,4021840612566875078672),(517,995412629462950021),(520,139103322226893),(524,4685909891720541315092),(527,32040113270980228684161049),(529,67294743390343628106073905321132367893),(536,9076816019291618295955),(537,734172511369601045),(539,1031393040654835765),(545,144296838723706290810476723457673614516228),(547,13429792702690895503404),(550,8080633278767754698805),(551,743162661549875225),(554,1026900988382969959),(559,68726725247029),(560,1335420),(561,37782842869972452092665881),(562,21103969149529793086522174809884180524),(564,122060220711062),(567,123709488226454),(569,423386198426509337),(570,1751958533391704108),(571,1062975419295539252),(572,125354795393052),(573,9298113844446847803421),(575,954848891298807869),(576,1153061707440644256),(577,13503588686185123004494),(578,9076816020391130185906),(579,140204712960220),(580,9076626847212990808211),(581,69823015346224),(584,140202833854684),(586,1148541614467342493),(588,896314743211597958),(593,309517654508237859103854673996),(596,1906761929699564155888179903250436),(598,1013431426489106595),(599,572025878663061551),(600,1153045214430683343),(618,1135030266232471708),(621,262468980437421397846769524761),(632,4612100396326376939545),(633,1010196854899879905402200621122),(635,144296340689202846025530915252882672648213),(636,68725986992205),(639,2150173131189928875084353894891550),(641,2555846082063747991168796903096350),(646,959367336950964276),(649,8523210793),(650,1013428127551381666),(652,140202162692303),(657,8449559153043764707381),(659,77681785940469776760602760),(662,138552828133500),(663,3210111805282712780825),(665,1153045213960446097),(666,1139534415011561648),(667,1868003),(670,140751247114413),(672,1108003719121936531),(673,1026937276561793160),(677,92363205042216),(679,117112082505861),(681,125908041408645),(683,1013429777355882700),(685,8412372896833289904169),(688,37782510945688110338949180),(689,391835709247488007),(692,140202431144086),(694,1031441421851205685),(695,563003285574426692),(696,8275532635339926829490472726577196),(697,572025878663061589),(700,68727664844845),(701,262473513798528459466831339524),(702,1867939),(704,15369609380),(708,9999425544),(709,14905541237436584550460),(710,139102516387987),(711,123709353992340),(715,7932987261437885997188),(717,68725651185684),(718,114363102429319),(719,139654017376430),(724,77380661308241984993198242),(726,1013427574103777304),(729,309517049934616048953465233433),(731,1013427578130858008),(733,4612122917074501124125),(736,1144038014773264510),(737,2150183031686821664820223086493717),(739,756658069551112232),(743,14362001449),(744,999917328870596761),(748,1013427578130890780),(753,702645114753835061),(754,69825498677279),(756,626464763342024317485643481222),(757,8302016735550037934284),(759,125358553489492),(762,77077175429704218657923112),(763,563017030878797853),(765,117111746961561),(769,1031448574247477381),(770,1677901829),(774,846777896961876020),(775,855785096552194183),(776,46733271146501),(780,9408807868623033270312),(782,262470492037476332793326116884),(784,68010010390135471145762948),(785,572025877991768095),(786,77078245372370848803291298),(792,1751936540138848260),(793,9298167940976811319452),(794,217711691661358),(795,1787965337157812228),(796,563000536660877337),(797,1751958533056086060),(798,1823994134176776196),(799,3318039),(800,981902929958592674),(801,16979255326),(802,19948751844240868136501252),(803,15301664798),(804,15101100168),(805,69827377725469),(807,46731995848709),(808,74357239909520046816518294),(809,123314344747336099095494722),(810,8302003219251651166355),(811,53332018634781),(812,32039928803546090067664916),(813,626473526762809309505466318900),(814,37782437158706867698417724),(815,3318043),(817,3219749),(818,3252517),(821,572025878663045151),(822,1769972931565568044),(823,1013428127350055047),(824,1783483730447679532),(825,123709421158502),(826,1819512527466643500),(827,1842030525603495980),(831,490925348289355796),(832,8117535783462357073948),(833,14499618258134516482092),(834,1513262807285071888),(835,30240126738437),(836,3691372566),(837,954848891298914397),(838,563003283292266516),(839,139103255052384),(840,3318085),(841,5756068781163868618805),(842,139103523487844),(843,122060220711091),(844,2576175538225075449395465035399212),(845,14942340130748496445506),(846,103915124154408),(847,14610298737421724516418),(848,1139528367697477686),(849,46733204037657),(850,3318097),(851,32039854998555396720312336),(852,5387052824444715343895),(853,1819524075560017961),(854,4612122915425703338009),(855,69827377405983),(856,68726724927539),(857,252566065176379990021716885508),(858,80273342496875),(860,756685010740740136),(861,1026900988382969956),(862,954832948380229716),(863,1139533865390080096),(865,140202833838295),(867,563009331076177940),(868,1026890542418264151),(869,954843394345042004),(872,1134987379439861884),(873,1143994578694602878),(874,963850593599782998),(875,819735405523927094),(876,80273342496870),(877,684627416702812184),(879,725163654659670032),(880,1126035162075381938),(881,657604719426961424),(883,1139528917520195732),(884,47833453633555),(888,8523726907),(889,50779496524210751244927001),(892,33539064520742),(895,1013431426018943109),(897,6715317473098133651510),(898,1008886589873487968),(905,1013431426018992285),(909,1026940575633997924),(910,9408979014205905846324),(912,53332153114644),(914,959370085729984564),(921,8412670146501176369202),(924,68010231742054406217244806),(927,981900731069595794),(930,80273342496798),(936,50583239294995),(937,47831507476487),(940,122106193731488467680346156),(942,1134999475543580712),(944,1148541614467260561),(945,1008859098927800340),(946,1745059),(947,140204712960188),(948,6198808653876867432469),(949,2150098844208105591415719610859524),(950,121504558719036),(952,9371914347487110922366),(953,30238650343432),(954,314474552821442126820361445401),(956,69827377422389),(957,139102516387973),(958,7859209280796557885492),(959,74356870965632472479989895),(960,9335007334242862948377),(961,66498779337645338905329716),(962,4612163436275464134681),(963,2150098844208105591415721020260358),(964,68725987065947),(966,68726725288027),(967,631417430230401496605987643412),(968,68176902283348),(978,756652568838610967),(981,29140078272537),(982,990909030103982132),(983,125909182619784),(984,846777897297674292),(986,9445872477611964604468),(987,828760199582089268),(988,76169374120717993496444980),(989,1139514621251829812),(991,6789203547829985910836),(992,1022420481855488052),(993,4161183773),(994,125909181988997),(1001,1022418281489924148),(1005,6936732466622344888372),(1007,29139809804293),(1009,117112082309172),(1011,64382089098034530724585524),(1013,1148541615004549255),(1014,14942245541958624911366),(1015,8412548518521824772136),(1016,990910129816969268),(1017,6198813155830515793960),(1019,77075810226508334890238102),(1021,8523317279),(1027,7268863942936511954996),(1034,959348643239321652),(1040,1108009218089869447),(1045,140752857964720),(1049,8449437545957482864692),(1053,8389001261),(1055,118211795263540),(1057,4026982431),(1058,824242854582845526),(1059,69827377741886),(1060,572025877991710751),(1061,51682885672982),(1062,563009333223923780),(1063,69825297276990),(1064,1031424931324395572),(1065,382838957635182617),(1066,382838957366747161),(1067,9445881514500583710918),(1068,46732801155094),(1069,47832447000596),(1070,828762947757178932),(1071,990910129816936500),(1072,9076622339214444511284),(1073,51682885394454),(1074,1031424930250530868),(1075,69822545387549),(1076,34088551882774),(1077,9408663727593414115380),(1078,9445881522747390451764),(1079,1148539965200285846),(1080,69827377725500),(1082,88859811125191751070040070),(1084,5608481308422950846488),(1085,1031427681043161140),(1086,30240126771225),(1087,9372080965826292457557),(1088,1067469668241670228),(1089,55617007907890002828402740),(1090,125354124558468),(1091,140204712886460),(1092,32989308690452),(1093,139103590695108),(1094,819738705199800454),(1095,68723168157732),(1097,999917329071923353),(1100,15302656096),(1102,1139511871331786804),(1105,117111142899764),(1106,125909249073204),(1107,262470492037476332793191841836),(1108,17047519358),(1109,959370087072161844),(1110,215421516141055859897210675204),(1111,9076626847211917049908),(1112,9335083923479846879284),(1113,968383332164452484),(1114,572010484828921881),(1115,120960709206164),(1116,9408695262688423854230),(1119,68727664771117),(1122,140204712845519),(1123,833250047327371304),(1125,13758939272),(1126,123615284790505620648378372),(1127,860288146155643045),(1128,17614035677211874224287235609704153092),(1129,1153060607593390268),(1130,1153060606586618013),(1131,117111746961555),(1134,1148522920622260386),(1135,9297843613625530097688),(1138,122602056753181),(1139,47834460618772),(1140,968375087236694163),(1145,1148519070989205558),(1146,382843355748802580),(1147,8389484597),(1148,8449568166842706763911),(1149,9445746390018014355616),(1156,117111746961556),(1157,720660063086346385),(1158,1450044),(1162,828750302903738501),(1164,13758922888),(1165,14295867528),(1166,262463237892195274617109291030),(1167,69825498677335),(1168,4686036000755170132021),(1169,8523218975),(1170,9408979023552426246306),(1174,32989040255012),(1175,2576175541549510750351607013744722),(1177,572010484829143110),(1178,139103590695117),(1179,8523276336),(1180,34088551882790),(1181,1139514621251829917),(1183,69827377856604),(1184,75566055071188231870718099),(1185,9335160511064878801074),(1186,1008859096780546073),(1187,77380661434337277001351325),(1188,68723168157716),(1189,140753461969069),(1190,77380661402821425928437922),(1191,140204712829133),(1192,262463237929012188375112933380),(1193,68175560081475),(1195,572010484829167686),(1198,81919790981188),(1200,382836208453320729),(1202,563003285439946777),(1203,563009333223923732),(1205,563000536661000252),(1207,436895897662758932),(1212,1008876143908749399),(1213,572008833883758630),(1214,53332622876701),(1217,30239321432071),(1220,30239120154649),(1221,1153060608197550268),(1222,6715317457704702353462),(1226,68727664902197),(1227,1139528367697362984),(1230,51682885427219),(1231,68725181423645),(1234,9224480046622218576019),(1235,46732801359901),(1236,8302030245798761267240),(1237,30240126844959),(1238,68723033915428),(1239,1867806),(1240,1108007568553975958),(1245,69827377741879),(1246,572025878663061559),(1247,8389042224),(1248,15369781453),(1249,118211795779732),(1250,6715317487940734992405),(1255,68727664525357),(1256,118210789040275),(1259,1139532216055480416),(1260,47832447229983),(1261,7933059319581075726472),(1263,16913301628),(1277,69827377684511),(1278,1819512527466668073),(1279,15101116552),(1280,69827377872958),(1282,138548934918205),(1284,6752237998240103989380),(1285,14647097636780345909273),(1291,6752265019837868179496),(1292,68723167977501),(1294,69825297080375),(1296,335902),(1298,53332421550111),(1300,34088551653395),(1301,53332421550148),(1303,69825498669141),(1304,1376286),(1305,46731324760083),(1310,140202162667727),(1311,139102516822221),(1313,69822679752751),(1315,69825297080351),(1316,252559716987521837668862312452),(1317,76170591758968490734878868),(1318,68725986992208),(1320,8389484636),(1323,69827176046639),(1325,69825296998447),(1328,1148557008100319422),(1330,8389361709),(1331,8389361723),(1332,15302311990),(1333,8523702366),(1334,8523595835),(1335,1548350),(1336,69827176439887),(1337,8523849787),(1338,108312969494662),(1339,8389091359),(1342,684593876161511445),(1345,572024229395554366),(1346,3154370577),(1348,69822679785501),(1355,269902968788186869195566759980),(1356,123153825923132),(1357,68725987065941),(1358,1867817),(1360,8523218991),(1363,118211594346631),(1366,68723168157727),(1368,1564732),(1370,122408425186410819356295234),(1371,119688342092277903713206338),(1372,68725986926609),(1373,68725987065885),(1374,9297978721614351212598),(1380,130855843766437),(1383,2028404386586195586886435954900998),(1386,122060220588167),(1388,1008926177124515936),(1393,12684025887),(1398,56628540227631),(1400,8388976657),(1402,130300517253180),(1403,140202431144134),(1405,8523317303),(1406,122609909424262),(1413,53332488675359),(1419,53332153073695),(1420,1108003720128938134),(1422,74355948497810652570960040),(1423,9335047910074916995096),(1425,140753327890608),(1427,68725987041367),(1429,122060220588179),(1430,391858252256043033),(1433,1153060608197394608),(1434,32989040254996),(1437,120960574963845),(1438,46731190542358),(1439,572025877857533981),(1440,68725986992195),(1442,29139004497942),(1444,3691380767),(1451,140752589668572),(1453,120960574529669),(1454,1139527817807241369),(1457,563003285440069692),(1461,1108007568553951255),(1464,30240126787606),(1467,563000534513369133),(1468,69827176546359),(1471,1108007568553951367),(1474,139103590695076),(1475,69822679785494),(1483,13893157000),(1484,1648378493358686257),(1485,10133643284),(1486,120960574496901),(1488,101717040627753),(1489,125908511531156),(1493,572025879535558743),(1496,572004986935042073),(1497,74356870835014338048475289),(1498,828750302635253896),(1500,7859141725702904152197),(1505,7932928714642595979400),(1506,15101116612),(1513,262473513614020486333089488900),(1515,69827377856572),(1521,144296838723706290810587421937615168020501),(1522,30238247649299),(1523,68723436593188),(1524,34088820334630),(1525,572024229798355023),(1526,68725584339012),(1527,32947139744644019507281964),(1532,1819524075560099884),(1534,53332152868895),(1539,29140078370836),(1540,16912310325),(1541,139103321694361),(1544,1783483730783207455),(1545,247613700556247612757293187076),(1546,68726725247027),(1549,2662693),(1550,1319609671501783044),(1553,1157564204669730870),(1557,702645111599308821),(1558,981897982156128310),(1560,1135026966690889852),(1562,391858251249393671),(1567,125907236135081),(1568,981897982156013608),(1569,382836208453279769),(1573,1819512527668027438),(1575,563000534983155748),(1578,47830836387860),(1579,102266461036706),(1580,391842306719981593),(1587,55528894382125),(1594,314468810091798113996593373205),(1595,756674564775927848),(1596,15089819494548301324294),(1602,69827176136751),(1605,88255274419400942389723140),(1606,8264843990133075779605),(1610,4685909891720541560857),(1617,19948751938817560292696068),(1627,9076626847213796114492),(1629,100067437764742),(1633,140753327726768),(1634,5756068766866458976280),(1636,1139536614907412644),(1638,46732935602205),(1641,16980418723),(1644,454910297111830548),(1647,125354526449688),(1650,139103590686896),(1651,423386199433338905),(1657,9408978992213727133853),(1658,1153051260939264175),(1660,1139540462795194525),(1663,756658070088245288),(1666,77380587539285585618550941),(1670,1867944),(1671,15033172009),(1673,10200883224),(1674,11275534360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2724649 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15142ed85750bed 0x26c443785bf104a 0xbc600e842706fe 0x11f426b844f0b01) (w 0x2e8c2b6869305e2 0x1c2c396824b1046 0xd9404e801d0146 0x2e8c05782f08743)) (q (w 0x20942ed85f6815f 0x15d42d085a30352 0x2bc1e0803f0a9a 0xe841d4863308fa) (w 0x7412588230e5a 0x1c41b2809d1746 0x1ebc26b403f86fe 0xa5c2e580791382))) (q (q (w 0x178c226809702f6 0x28c1bf803f002a 0x10ac3018108802b 0x5422484510b96) (w 0x8200ac0a306fe 0xdb44e080790322 0x5c42e584290a46 0xdfc038844906a6)) (q (w 0x101447c403f802a 0x10ac39f852306da 0x167204ec37f00e2 0x1c12057c021080a) (w 0x2fc07886db07de 0x123c051809d012e 0x133425d80af0986 0x2761bf8015007e)))) (q (q (q (w 0x12ec04e856d047d 0x561bf8015007e 0x1cfc05788a50775 0x242404b832b0b96) (w 0x544518071020a 0x104c05d403f86fe 0xeec1b6839f0892 0x228c038836b076e)) (q (w 0xfe01f837f002a 0x276057840d05cd 0x2be45285cb0fc5 0x2bc1bf809d007d) (w 0xfec1df403f802a 0xf04173848f063e 0x11244518071015e 0xfc214837f002a))) (q (q (w 0x11dc2d280bc813b 0xb9c02c8061013a 0x228c03880af0782 0x5401f8429012e) (w 0x53c68a405986fe 0x1641d2806500f2 0x10a404b80bf0146 0x1c4057803f0782)) (q (w 0x561bf80151146 0xfe21584290e7d 0x1662c181cb0a99 0x1532038c7850e91) (w 0x1554499409d95ea 0x17f467a87ba815f 0xd8c3a982628177 0x5c608a8288817b))))) (q (q (q (q (w 0x1cf20bdc58b06b1 0x31dc0b8419194ee 0x8fe31582b08353 0x5c463b818d0f51) (w 0x130c125c01d0f36 0xdcc43887a884c7 0x5c401e80150eba 0x123c131801d0f36)) (q (w 0x6a43cd424b8496 0xa8c37e41a9803a 0x31042c780bf0f1e 0x1ea420984910a0e) (w 0x6a612589a90352 0x1394187804d0e79 0x6a43ce81710f46 0x117430288cc809b))) (q (q (w 0xf2424983b30f4a 0x1e543d1830f0a36 0x1340d4879d02e2 0x1360d4879d19fe) (w 0x1ea4125c2150e79 0x1edc3ca87a30fee 0x1d6c0d4879d01fe 0x13437e88c70516)) (q (w 0x219468642638f26 0x1bf43c98263142e 0x6a43ce85c7009a 0x229c1fe8274809b) (w 0xcc4124867904c7 0xd641e4878914ee 0xa2658b8237137e 0x1e8c39e84e9061a)))) (q (q (q (w 0x6a43ce81710f2a 0x98c28e404d809a 0x224c0df84dd0aee 0xcc43c986650cf2) (w 0xd74421833b1822 0x1e6c3ca87a306b2 0x6a43ce84a5009a 0x1a346278b7701b2)) (q (w 0x50c37e84a5061a 0x177439e81a90f3a 0x117c18385f90b6a 0xc340d4879d094a) (w 0x25c2ac879e81b3 0x109c5bf87a10206 0x98a04bc04d0f36 0x13743c4851f0792))) (q (q (w 0x64431d8679012e 0x5f41ae8249046e 0x174c18680d90e3e 0x1e743ca87a30f52) (w 0x25e026879b0352 0x124c1188a7308c9 0x2654642835d0942 0x3662ed830d10e2)) (q (w 0x291a081c4e10f11 0x1e8c06c417189de 0x25c0d4879d0f2a 0x1ea42fa87f0812f) (w 0x1e543d1873d042a 0x1e7404b804d0f36 0xf9455d40978352 0x17e42ee85210b76)))))) (q (q (q (q (q (w 0x1c7c3ae8191894a 0x6a43ce8795012e 0x1e8c12540978be6 0x143c2f442318f2a) (w 0x1d6c30c83970c82 0x109c04b87a7147e 0x852026c04d0f36 0x6a43ce87950f46)) (q (w 0x13639e804d0f52 0x222204bc3370f85 0xee442341a985fe 0x1a740b4424b8f4e) (w 0x92e12582310f3a 0x1ea42438a9b0f4d 0x98e02687990496 0x1ae43f981cd0fb5))) (q (q (w 0xa8e3c2873c852f 0xa5e3378b2b052d 0x1e7412586c30f51 0x143cd424b84c6) (w 0x1e64131879d0496 0x8b4496424b809a 0x43c2a5886884c7 0xbc644e871e8563)) (q (w 0x332009c0d70025 0x33606e89a70b72 0x1e9a183c62d16ad 0x118c3c942bb8576) (w 0x6641e286fd052e 0xc0c3ae830d0766 0x1e9c3ca87a305fa 0x14ac15d85950ff6)))) (q (q (q (w 0xcfc3ce83070826 0x137427784f509fa 0xa5e39e87a10496 0xe941d483d30c81) (w 0x10b42e585490072 0x191201cc75b0706 0xa140a6860504e2 0xcdc37e8a3306b6)) (q (w 0x1e4c39e810f0272 0x11c1cb8ad508d2 0x1e8c217803906da 0x1343cc87950eb6) (w 0x1e9a01cc24b09ba 0x118c6218b3d05e2 0x1cf437e82e1066e 0x1e8c59581350f26))) (q (q (w 0x43c02687990f2a 0x1b0c109879c808f 0xbf4192835d0f4e 0x2fc06b81cd0fb6) (w 0x1cf459e81490e3e 0x1bf414b87a90496 0x1ae4087804d0f32 0xe45bf886f008e)) (q (w 0x1ea42e9824b09ba 0x17344524213852e 0x17b424681830556 0x734022808f1882) (w 0x21a41c1824b09ba 0x2040878a3d01ea 0x2dfc43780470d72 0x17443c983370ba6))))) (q (q (q (q (w 0x84c39e824b09ba 0x11601c82970f52 0xad417e827d0555 0x1f0c0e680fb06b2) (w 0x1e4c19b80450e3e 0x1ae410985d10e7a 0x43c2e98b7f008e 0xa5c3d4803910de)) (q (w 0x1a9a01cc24b09ba 0x31e4088814d00ce 0xecc34f865901aa 0x1467f879c808b) (w 0x1e6401c879b0496 0x7341554039809a 0x24e40278868808f 0x9fc5bb85c2809f))) (q (q (w 0xd82033c30d0b36 0x10e421d83c701aa 0x11041e38658811f 0x172c49a84d28307) (w 0x265c09d85d10ad2 0x84e026803909aa 0x1da438f830b057d 0x84c38e804d0f32)) (q (w 0x123c3ad897d09ba 0x13543cc82310f52 0x1c7c02685170072 0x1e4c666871c8427) (w 0x1d6c38f84d50426 0x8c43d485170072 0x1ae2109c04d0f32 0x150434b8399008e)))) (q (q (q (w 0xc942e986411882 0x1d6c4cb84bd09a2 0x11e07b8039009a 0x1cf42718a970945) (w 0x11c3d384f914ca 0x1e543d184dd07ca 0x1ea401c848f0a72 0x1343cc82130462)) (q (w 0x11e01c848f0a36 0x26245a480a11945 0x31406a873d0ee6 0x1bf428d83e50306) (w 0x123c3ca87a3008e 0x1343cc87930072 0x11e01c848f0a42 0x1e643cd84370229))) (q (q (w 0x1902062c047009a 0x1e9c2b4846909a2 0x1d6c3d180670562 0x1ea401c848f0a72) (w 0x1e643c982130462 0x13740628047009a 0x11e01c848f0a36 0x3161f2830d0cb9)) (q (w 0x12f426888c51881 0x146c3ca80c50f4e 0x84c01c848f0a42 0x1c72062c2310f52) (w 0x1bf2125c04d0eb6 0x1cf416b84e3008a 0x1e543d181fd163a 0x1343cc8039091e))))))) (q (q (q (q (q (q (w 0x9c614583e50baa 0xdc413ec95d0555 0xc8413880590396 0x299c2b88677048a) (w 0x92c3d384f914ca 0x14841f280c50516 0x1e543ad87a30a36 0x1ea401c848f0a72)) (q (w 0x84c02687990462 0xfac3cd4047808e 0x11e01c848f008e 0x1e7402680050f31) (w 0x131c3104059808e 0x21c428a875d0dfe 0x123c3ad841305c2 0x1e6c023879d0072))) (q (q (w 0x11ba062c5f300b2 0x12d43b48c411736 0x3143d384c9098a 0x1e6c01c804d0f32) (w 0x1bf4023879d00b2 0x15d43b48966818b 0x73428a854d0dfe 0x2b5459586b90706)) (q (w 0x142c38e87a705c2 0x1e643ad80c50f52 0x1e6c01c848f009a 0x316023879d00b2) (w 0x1e6438f875d09e1 0x31020e5c5f3009a 0x1e7401c84c7096e 0x2c423641cd808e)))) (q (q (q (w 0x10ec3d3810f0836 0x1d6c3b481cb0292 0x1e6437e8039091e 0x1e7402c879b009a) (w 0x195435c4213808e 0x1d6c26388330cde 0x1e6c023879d0072 0x175c109828b00b2)) (q (w 0x31602c879b018a 0x131425a846f1881 0x72c0a487a7021e 0x1bf401c848f0ed2) (w 0x1643cd804d0f32 0xa8a0e5c0470f3a 0x13243d387950f46 0xe406287930396))) (q (q (w 0x31637e80470f3a 0x1e6426486f30f4d 0x1e7401c848f009a 0x72c06286fd008e) (w 0x3163b68038809b 0x1ea41c483b10d71 0x1e740268095018a 0x1e9c02c879b008e)) (q (w 0xe0c0bf40c58eba 0x100c23781350d72 0x12d40588c4102ff 0x25401c875b098a) (w 0x1e6c023879d009a 0x5fa062c0c500b2 0x131c25b81cd0c82 0x1e6c0268095018a))))) (q (q (q (q (w 0xe4023879d00b2 0x14fc62740398eb6 0x1274186845f16c6 0x23540c9893a808f) (w 0x3432026c40d0b0a 0x166442b40398072 0x139409240598c82 0x45439088ad1096)) (q (w 0x10fc2dc89a6818b 0x5fe26288d2824b 0x21a433483350d05 0x9fc00480a910ea) (w 0x2a61ce89d08013 0xdd20e5c2ef0595 0x15e45fc41cd802a 0xe40f986dc8427))) (q (q (w 0x1b6c3e2855300fa 0x13742098b2b15aa 0x176c00287090c26 0x19ac37b407d8e1a) (w 0xcb41a8807d0e16 0x1f40e6870680fb 0x8c643d803880fb 0x83c054c0a90db5)) (q (w 0x2a2122c383032a 0x91415e820900f2 0x10dc42840a98706 0x16dc473870b017e) (w 0x1c1c1b880a90e12 0x315c0e18c3f0b06 0x34541ba81cd04ba 0x1bec46e834d069e)))) (q (q (q (w 0x248203ec07d0e2e 0x47431840a98672 0x1b43ac42458226 0x2af43e3424b868a) (w 0x1a2c23d873484bb 0xa164c687c684e3 0xa5e40580011031 0x1f22151c4371015)) (q (w 0xac63e587c7000a 0x492086c55f0219 0xce4537412581ba 0x203c2ac81d68577) (w 0x94c10b8818857b 0x1f2210bc7490c5a 0x248a170c08d05ae 0x1d242d882ef84d2))) (q (q (w 0x85c0b483d9080e 0x18b4129857f1032 0x2a8210bc2bd02d3 0xecc0bd830314ae) (w 0x176c55c81030d36 0x5ee10780388207 0xaa20e3c1c70071 0xbea107c0eb051e)) (q (w 0x15bc08a42bd851a 0xa9e2e482a685e3 0xe217dc3f10ffd 0x3e401d407580ea) (w 0x3e610580388077 0x1daa105c1d504c9 0x1241ac87ab0492 0xc2c0a7814906ba)))))) (q (q (q (q (q (w 0xc40c04265819e 0x72a0c0c869009e 0x183401b87bb03c2 0x71416a828b013e) (w 0x14dc14a8228806f 0x1eec3d8887b0382 0x1d1409e842f04c2 0x28c416a8195006e)) (q (w 0x1cec32187490bae 0x89a01bc28b0eaa 0x282c338409f8826 0x5fe316817e832b) (w 0x202415888050f09 0x179c1ef41cb800e 0x1f2401e86a0844f 0x134425e8c2c84c3))) (q (q (w 0x1ffc10a8746852b 0x141428483c28607 0xc3e2378650860f 0x2e6a18fc57d06d1) (w 0x174c24a830f0866 0x151a187c2dd028e 0xd1649f833b8aea 0xcfc1a6caf102dd)) (q (w 0xca453987450dc6 0x123c25584a7004e 0xc1c18786d3068a 0xc7c669837b0da2) (w 0xdbc00e86d90d96 0xc1e1b48a7506be 0xc1c36a89fb0e75 0x6c411f430f86d2)))) (q (q (q (w 0xf0a0d8c369095a 0x6c4248818d0a0e 0x1e2a0d8c37906d2 0x6c4369830f007a) (w 0x6c61b483070daa 0x1b540d880050d95 0xcec42641b1860e 0xdc43b286cb093a)) (q (w 0x2e1436881b10e0a 0xda418f836f14ea 0x6c444588848363 0x254a183c6d106de) (w 0x4543c8430f822a 0xcee28583e0863f 0x4521a2c6ad0229 0x1c4c39c43518ae6))) (q (q (w 0xd7e54d811486a7 0xe121b0c0150e39 0xb5c0f8436385ae 0xd9631585a883e3) (w 0x2fba129c62904a5 0x7429a43698aca 0x2ce05a80b286db 0x2a5a021c0430229)) (q (w 0xc3436340b58aca 0xe162738c7486ff 0x2ea1cec5db1909 0x35401740bb8bfe) (w 0xabc47987f6805f 0x9e401c43a18516 0x7060e0803884f3 0xe213dc27b0071))))) (q (q (q (q (w 0x9dc01c41f983f2 0x7ee0fd803884ef 0xe2044c0890071 0x1fc01c408b8116) (w 0x1ee03d803880ff 0xe203cc0790071 0xb6401c41c5838a 0xb5616a803885b3)) (q (w 0xe20f0c1e10071 0x70c01c41e383c6 0x7260e480388387 0xe2041c0830071) (w 0x79401c41ff83fe 0xb6e16d803883cb 0xe2103c2070071 0x83401c4205840a))) (q (q (w 0xe61048038841b 0x7a204dc1ed0135 0x7b40e841e983da 0x73e0f681ce83a3) (w 0x464491891d0ff5 0x24741ac41ed8672 0x71c2a4420986b6 0x152412081ce8773)) (q (w 0x15741dc43bf8a8a 0x1b2c56c86d905c6 0x1ad43a28015178a 0xdac18381b106de) (w 0x1b6c1dd83c1076e 0xf0e2ae86d885c7 0xf0c1e3c08b0749 0xb8e1b581b105c6)))) (q (q (q (w 0x293436585891385 0x1941fd83070362 0xf1c36d83a5073e 0xdac0d88bc515b2) (w 0xe961dd83c1076e 0xb72034c5d500d1 0x1ac44d643b7828e 0xf0600a88848777)) (q (w 0x15642ae83b90d75 0xf261b786d90362 0xc1c2ac84370d75 0x1152183c3c90db2) (w 0x1b6418386cb0146 0x6c41b583c6860f 0x156a1dbc3c3076e 0x1b641b781b1077e))) (q (q (w 0xb8c0d68548877f 0xe920d6c36f0362 0x6b41df82e38afa 0x27f40d28634877f) (w 0x1e1c061863d0c6e 0x2f43a987df0d8a 0xd1438240bd861a 0x1b541db86db000a)) (q (w 0x6961e086cb077e 0x1aa41db814d0db5 0x63a1dfc3b70db6 0x6bc10f8225092a) (w 0x2f140d2828b06d6 0x43c0a780d1004e 0x6c400e86cb029a 0xefc36b83b70db6)))))))) (q (q (q (q (q (q (q (w 0x3461dc82e2804f 0x3420c2ca570309 0x3460d8836f034a 0x9c03281b10c91) (w 0xf9406d8560804f 0x24fc28140db8a42 0x36c28d418f8f1a 0x6b60d68884835f)) (q (w 0x34c0a5802d0539 0x52e10a8754805b 0x6c63aa8167102d 0xdda10fc5b91825) (w 0x10843a8843d079a 0x198433386310d22 0xbc024821f1916 0x83210fc14f0292))) (q (q (w 0xb645d942258116 0x74c13242e38bae 0x6b20e9c0cf0616 0x20e40e9426583ca) (w 0x9dc114436b8fea 0xc0df436f84f2 0x18fc31d812f0cc2 0xa7462582ff0612)) (q (w 0x4c15a81dd0536 0x117a001c27f0566 0x7941b34013893a 0x77604583a6825f) (w 0x6b215ac627128d 0xd9e5da815f026e 0xee61b380750359 0x2f9c14d8031037d)))) (q (q (q (w 0x198c33683050502 0x30c141829c8503 0x20fc4518704853b 0xa4c2428640877f) (w 0x11ac3828b190a6e 0x1ddc1c083790b2e 0xe062138aa70bae 0x5aa1e0c40b16b5)) (q (w 0x14641e08af70976 0xf0e09981ac82d7 0xd3c0f443c7826e 0x6b414988e91172) (w 0x574040808b00ee 0x19042a041e98276 0x1ddc0b281ad0ad2 0x144423442938ba6))) (q (q (w 0x15a43bb864115b2 0x16c1ee80a48793 0xed413d820d0752 0x9ec0bd40a5881e) (w 0xe061c083be876b 0x4ba0e7c2c1039d 0xdec48c42c19166 0x2b643208b96877f)) (q (w 0x2ee41b343cd8eee 0x2a9c00a838087a7 0x32ec07c4381884e 0x233c10643d782f6) (w 0x8a21ecc2c9059e 0x237414882c903c2 0x71c42e42918fee 0x6b409984888593))))) (q (q (q (q (w 0x208a1eec07500fe 0xf7e229868f12f2 0x1162182c3051111 0xa421f0c45b07d2) (w 0x5ec0e181c90786 0x1ddc0f288990116 0xf7410643c385b2 0x20942ea82d90786)) (q (w 0x22c01c420d87be 0x89416d888f036a 0x1f2c229868f1046 0x8343e5820b041a) (w 0x26fc4328898841b 0xa440f28133035a 0x1ddc0fd820b0f96 0x2094229868f1046))) (q (q (w 0x2aa0fdc26907be 0x5543e540ab8baa 0x9a41ef88250156 0x9e43bb836f03f6) (w 0x26fc16d41fb841a 0x208c106826903f6 0x7ee68784530d1e 0x9bc4fe812717d1)) (q (w 0x8361ec80f88417 0x81a1e1c1e500f2 0xed21ecc2cb0476 0x1654500407b80f6) (w 0x5444c433d867a 0x1eec1ea8192876b 0x179c2c282270c02 0x143c25e82668327)))) (q (q (q (w 0x10b42e842278ba6 0x7040bd42678a1e 0x15e0f180570452 0x155a1eac01513bd) (w 0x79a1eec4c5096a 0xfa666185a704ee 0x2e120d5c1ab00bd 0x71c05d83eb9316)) (q (w 0x16c21f7c5f308c2 0x15321f8c58304f2 0x2540d64403838e 0x54c1eb440b8762) (w 0xdf426c82670172 0xe5c459864914ea 0x174c28581dd0116 0x2e60cc83890826))) (q (q (w 0x30c4320859903bd 0x142c5ab84c7096e 0x15c103415388c2 0x8400d81ac80af) (w 0x7c0d2401b804a 0x6a010c0230032 0x1fc0d240258a0e 0x9040bd41a580ea)) (q (w 0x7043d841df847a 0x4cc07588ae847b 0xb6c3df83b88483 0x3ec13242678516) (w 0x175412088af10d6 0x714154426585b6 0x79409f838686fb 0xc8c11e413f85aa)))))) (q (q (q (q (q (w 0x7ec406423d85aa 0x11c24e80668647 0xe1e0918ace80cf 0x8221c4c1c11105) (w 0xabc00383370232 0x1b021dcc74b0233 0x99a207c1bf0cca 0xb24132824102a2)) (q (w 0x110a0a8c2d90baa 0x100460a42658466 0xd6c13682470566 0xf942b88677066a) (w 0x146c27c8a650a42 0x12745288a671682 0x5ec03f81ac848f 0x220c18d827700ae))) (q (q (w 0x71c16d820f01ee 0x1a2c23f81ae84cf 0x28643a5426d8fb2 0xace3bb82670e5a) (w 0x1cd219ac2d91785 0x1cc21b5c71506d6 0x4643aa44018402 0x23616d808c8837)) (q (w 0x9a207c40f088d 0x9e0118019003e 0x2314113804d0035 0xc1a026c5e70c4e) (w 0x7a407480f50582 0x195c391422785b2 0x1f544628487052a 0xa563e58a69086e)))) (q (q (q (w 0xa4c3208541060d 0x70c2a6837b0706 0x185c45c42938ba6 0x103429e84991592) (w 0x150c13c864102f6 0xa442b481df0526 0xb6409d83c303d2 0x22c2e98021052a)) (q (w 0x1362e9804c83bf 0xe433881b5079d 0x75409180170612 0x9a4434804f06b2) (w 0x1d545a483371356 0x19c41a855915da 0x9fc0a3800b0116 0xbf43b340179812))) (q (q (w 0x156419b873306b2 0x9fc66687310e32 0x77c0108017009a 0x43c5b8874a802f) (w 0x5c44c83bf0792 0x17a00bc08b03be 0x6c304850f0b0e 0x33cc31388c5163e)) (q (w 0x48e3808715056a 0x4443228a850ce1 0x4460178a33022e 0x126c01a8c1d1915) (w 0x33201ac43b087a 0x48c38a86f50c4e 0x3360108375086e 0x6c28784bd0355))))) (q (q (q (q (w 0x189c46282b519e6 0x1a8c0088110822f 0x524088c0d70466 0x1c62091c0d7029e) (w 0x1d543a1811703a6 0x3344b281230042 0x33614a84530052 0x33438581230e95)) (q (w 0x33600b84530052 0x1bd4033804d0e29 0x19e66680210e22 0x15641ad8831024d) (w 0x18f40bd8c8b04d2 0x47408980650cc2 0x8cc0a78245036a 0x35c343896110b2))) (q (q (w 0xb7c003827f00ce 0x25143854067855e 0x5e00b80cd00ce 0x14c40ee80b10171) (w 0x19e209862b16ae 0x2e600b850b0042 0x14fc1bb8c1b037d 0xa7c47a84a7046a)) (q (w 0xc3431c837f0c22 0x23141ee40cd81ae 0x48e0a9836a8227 0x25240be833714f9) (w 0x5f40a9873482fb 0x44c0914153999a 0x48e285862b16ae 0x1c041ba83f106c9)))) (q (q (q (w 0x104c01081230c72 0x142c3158b57091e 0x18ac5ab811302a6 0x5e00b850b0172) (w 0x1ca2033c50b00cd 0xc341858809009a 0x160c149404d8042 0x4ec2b482910786)) (q (w 0xdfa05cc5d305b2 0xeea091c30506d2 0x30441b48665037e 0x2f9a0a9c23714ee) (w 0x54c10c85df081e 0x9d455c812301a6 0xd6412482810cf6 0x54e186823706ba))) (q (q (w 0x74c39481171012 0x182c3e380b90e0e 0x1ffc3ec88050042 0x8b42bd40b99002) (w 0xa6c018835d06b2 0x13413f88050532 0x5c40185590172 0x1d1c19682f6809b)) (q (w 0xfc41b2894d0f8e 0x19c38385591002 0x13428584130c56 0x842e980171006) (w 0x1362ac85c2802f 0x10dc2968cf30ecd 0x84407872b0f92 0xd7c24e80da8173))))))) (q (q (q (q (q (q (w 0x204c026417d822a 0x2e459a892d045a 0x195c008835d02fa 0x14b43b3880e809b) (w 0x13417e830d022a 0x208c066870a809b 0x13205cc68f0646 0x10dc413404d8ab2)) (q (w 0x1340eb8835008e 0xd9a026c0170172 0x66404582d9122a 0x176424781248173) (w 0xdc419d81990a52 0x77432483bf05ca 0x1431584130116 0x6ac06687088357))) (q (q (w 0x156440782530a5a 0x5c0268673000a 0x3364ec8746809b 0x1d1a0d5c57708bd) (w 0x1ffc243848f1616 0x77e33c8274837f 0x20143a382fb0511 0x86618687ff0fb2)) (q (w 0x2524447823709ed 0x6fc10c88088467 0x2aa0dfc8010ffa 0x16041b781ff03f2) (w 0x8fc28385eb1056 0x18ac1f881fd00be 0x3343e3405f8826 0x156440081bf00be)))) (q (q (q (w 0x5c02688030ffa 0x21b44a140178042 0x64c29b801b0a1e 0x174c462862706c2) (w 0xf5c0e281ac8043 0x13616d8139026a 0x5440f483630a85 0x2ae16a85d30116)) (q (w 0x57a066c3b90e15 0x64e04582db009a 0x33640f82b30199 0x2120dfca250089) (w 0xca40cd83a7096e 0x21601384150112 0x151c1b885cd04f9 0x7a62ba819b8a9a))) (q (q (w 0x7e601380170041 0x131c25b80590035 0x142c3158b57004e 0x70403d83a480b3) (w 0xd9416a8b2b033e 0x9e013850b027e 0x8c41ec81e10641 0x1ee16a828b038e)) (q (w 0x2ac07b804d02b9 0x1c020cfc08b05b6 0x156403d81ff848e 0x67c385870f06ea) (w 0xb74010811f0ba6 0x19040ee419f802e 0x15a40d08417014a 0xb6c0558193009a))))) (q (q (q (q (w 0x36c4be404d8116 0x1c2c37a849d0626 0x47c005819f009a 0x13600b82dd0042) (w 0x2ae41c841b0fa9 0x2a6c1f281bf0e81 0x1f2c12e84f9149a 0x64e00384530052)) (q (w 0x16ca066c2470199 0x33444c89af1052 0x63c29d8bec819b 0x16cc52683e50a06) (w 0x2264418849d0a36 0x33429c855903ee 0x182c00380ab0326 0x13b402240ab88a6))) (q (q (w 0x13e45128a9b149a 0x277c022c49d1682 0x1ec01489af1132 0x114c01080ab055e) (w 0x2ae02680170ba6 0x8c00c801f0359 0x1f5420f87348033 0x7e00388231072)) (q (w 0x2264418841f0e61 0x64c06685390ab2 0xb4200fc007003e 0x2cf417e810f1562) (w 0xb544ef87350462 0x9a4032817a8047 0x2fc066c35d029e 0x71c11882c905fa)))) (q (q (q (w 0x1144d7418f85aa 0xa4011818f1132 0x114c055801f055e 0x6402680210ba6) (w 0x2234155401f802e 0x136412188210ad2 0xfc42c0894d03d6 0x16420985d3038e)) (q (w 0x8e285862b16ae 0x29a45288785135d 0x1c011837513be 0x2d5c240848f004e) (w 0x5c033862b00b2 0x7c0fc850b0032 0x3e40f183d6803f 0x11604582db1106))) (q (q (w 0x2074408849d0259 0x25ac1b8809c809b 0x203a055c313013b 0x75c0d181938ab2) (w 0x7fc385419f8002 0x6429c82670347 0x1c8401980c4837f 0x2042019c04305e2)) (q (w 0x226453480330326 0xf940474033800e 0x293420e80431536 0x1f443e587c9093a) (w 0x31e435b8500811f 0x216c021838f071a 0x203408c8ce7014e 0x23c0268247103e)))))) (q (q (q (q (q (w 0x1c0198539037e 0xe82026c1790c16 0xb542ea88610712 0x6fe13b817a818b) (w 0x4cc0d681c51106 0x6404580c5026e 0x79405b40c585aa 0xa4431282cb057a)) (q (w 0xa9c15681c103fa 0xf9417e8183017e 0x2a6c52684dd01b6 0x3141ba8b4114a2) (w 0xb5403d8899093a 0x14b402685d50516 0x7c00c8017033e 0x75c1b08192809b))) (q (q (w 0x27205bc0190002 0xdbc14682a505fa 0xc8c16d817b04e2 0x71c29680190116) (w 0x2034646885a818b 0x3140d1808f048e 0x6ba047c52d0a72 0x226401982710626)) (q (w 0xce2968007011e 0x1c2417e800b02f9 0x544118818f0e16 0xc4c23c8a04811f) (w 0x9c45a08a9b01b6 0x14b4019808f1132 0x7c00b804d016e 0xac403885b68067)))) (q (q (q (w 0x2dc02f808d0a5a 0x204c3ee8559101e 0xcc28b80050ce6 0x7e00b8019003e) (w 0x71409c8135076d 0x89c07b804502ba 0x1f1a019c08b05b6 0xcc03d87070406)) (q (w 0x20242e987d9100a 0x200400b876f0042 0x9b400f88030ab2 0x1dbc01088090ffe) (w 0x17ba019c01f002e 0x16424080270046 0x8401980670c56 0x7c401876f002e))) (q (q (w 0xb1411d82048043 0x9e13688088047 0x1564400836104ce 0x200c3b780170ffe) (w 0x1841eb4033803e 0x71c2f7404581f2 0xcc20981dd008a 0xb6c045801f1006)) (q (w 0x5442f74033802e 0x7c40180170066 0xa1c0ea80388067 0x5e418d80e706de) (w 0x2fc032804b0056 0x71c0a4814d004e 0x4843ec876f06c2 0x72c3a340278bde))))) (q (q (q (q (w 0x9c2f7876f06c2 0x17ba013c7fd0f8e 0xcc3838027031e 0x5c00f88030042) (w 0x7e17e81e8802f 0xd2010c3230e15 0x2841ad402799b2 0xecc34d8129024e)) (q (w 0xffc157800707fa 0x60423a864c8057 0x6f4004803101c6 0xce06587508013) (w 0xcc31b82550ce1 0x2a7400b40338022 0x29844728730806b 0x204414a8835022e))) (q (q (w 0x45400c855d103a 0xd8441a404d802e 0x64026855d006a 0x26fc01ac32d002e) (w 0x2ddc12c8012809b 0x1c3c0f88a9c8027 0x5c2e984530aba 0xd7418884da80bf)) (q (w 0x15743e7805f0fd2 0x114c0148017065a 0xd402680171442 0x127458585ce809b) (w 0x1864e0801a80bf 0xd4026805f1441 0xd600b8d0f002e 0xd419b8a21002d)))) (q (q (q (w 0x17142f68060806b 0x174c285861f153a 0x19cc11f862b002e 0xcb401a80170aba) (w 0x13e4342403586b6 0x127453386750d4a 0x17e3138b32809b 0x105c02f804d1069)) (q (w 0x9cc135826f0dde 0x157454e881d1062 0x13601a8269002e 0x1c31e87ed17c9) (w 0x44c243405f855e 0x157c41a8673104e 0x18602680170aba 0x30ac247857512cd))) (q (q (w 0x1d8402c8b571646 0x9a4285855d0dde 0x9cc030804d0c56 0x19ca01ac035002e) (w 0x13400b80350aba 0x136137883a806b 0xd7411b826b0179 0x1862ae880280b3)) (q (w 0x223a01ac035002e 0x9940a440678302 0x2522038c27f15da 0x2fc0a4406780ce) (w 0x23e1dc87ca80f7 0x88423689db1165 0x109c16c813b0116 0x2de25c801a8143))))))))) (q (q (q (q (q (q (q (q (w 0x174c4a788c5124a 0x3161898190817b 0x1a1c59a82ff00e1 0x32e0e3803880e3) (w 0x23a06dc1c902f5 0x235c320408f903e 0x14641e0816b1166 0xc5c10840e38032)) (q (w 0xa3c2188a4a81ef 0x22cc3be80e30f06 0x20fc5bf84670a6e 0x2f421385d3002a) (w 0x2ab453441138032 0x2f41ea8015135e 0xd40898019006a 0x50c23c87308227))) (q (q (w 0x119c1ba80e381c6 0xf5421385d3002a 0xed400c8035017a 0x2f608980351126) (w 0x109c457877d08e1 0x41c1be41178032 0x4fc08b813d035a 0x44c05e828b05aa)) (q (w 0xd400e85d3006a 0x2f400a8a9c817b 0x3f41db40bd806a 0x109c07f83aa81fb) (w 0x45e045891a8227 0x1444287801b006a 0x4de01a81cd017a 0xd40a1c0a31539)))) (q (q (q (w 0xd400a8cde82a3 0xe7a09bc13702a2 0x103400a83d501c6 0x6c01a825106f2) (w 0x4dc05e85110a1e 0x22cc3bf81ac81c7 0x112445181050c66 0x20fc12883790756)) (q (w 0xd421385d301c6 0x1444287801b0a16 0xd2071c019017a 0x38c05e850b076a) (w 0x29cc0818184817b 0x159c5bc802881c7 0x70c0bd41378ad6 0x6c29b80b282a3))) (q (q (w 0x4240bb8251001a 0x242a059c4270d26 0x96c04d4109832e 0x5f6100881c82d7) (w 0x10441f984b10035 0x237c38341818c5a 0x63e43f880a830b 0x109c45b8b3b0165)) (q (w 0x331438340b38bae 0x133425d801a8323 0x67e4a88358832f 0x58e23781630035) (w 0x24ea0d1c0190451 0x643dd41af8032 0x70e00c8a08837b 0x19020e4c0190fcd))))) (q (q (q (q (w 0x6432d41cb8032 0x7a600c8d0483c7 0xc9a0f8c01919e5 0x6428a41f78032) (w 0x7fe00c823a83f3 0xea058c0190161 0x6405d403b8032 0x80600c88b28177)) (q (w 0x8a101c01904cd 0x641b740238032 0x15e00c8056840b 0x282108c01907b1) (w 0x29d432440198032 0x2860d6808302f6 0xfcc1aa81cb06d9 0x2c416942198c5a))) (q (q (w 0x88607681a48163 0xefc2c08081039d 0x10141c981dc8103 0x89e25f801a839f) (w 0x8a63e781ef1069 0x12420f8c1f1110d 0x3b407e42358986 0x25ac023801281db)) (q (w 0x12742cd80df061a 0x5741e180ec8027 0x37e2558124808f 0x1d1a076c1330349) (w 0x1e40d64097812e 0xe743c340838106 0x16644a581fc81fb 0xb9c1cd4125847e)))) (q (q (q (w 0x85437b4133873e 0x8ee0eb8834834b 0x8fe39a803d0e55 0x159c0148b791079) (w 0x443ec42438ad6 0x214c5e9829e848b 0x9460f082ca848f 0x1f5a129c2150e81)) (q (w 0x6b212ac7c9017a 0x1fd40a542598b1a 0x96e10a87488297 0x99641b80bd1021) (w 0x205a133c5050035 0x207a135c841017a 0x1f82136c5671756 0x2f43ab427381ca))) (q (q (w 0x2f441242798e92 0x13040c0427d901a 0xa2613f8be28503 0xa4613f8aed0885) (w 0xa4e40980bd1079 0xa563ee80bd0ff1 0x1b1a153c2610fa9 0x122a159c3150cfe)) (q (w 0x2da131c30904c6 0x5f439840b78996 0x1b9c405417d906a 0x9e215ac8190e6e) (w 0x2f440742bd8232 0x8543a742c1905e 0xa740568026858b 0x12401781310506)))))) (q (q (q (q (q (w 0x74c162817c804f 0x9c0a7402f8fd2 0x1d1c013c0d710b2 0x2f4121802e8093) (w 0x8ea017c81104ca 0xaf2017c02f08a6 0x144c0ca40ad8526 0x6562af82c08263)) (q (w 0x1a8c60381310ea9 0xa0e409825a8487 0x1c8c05983e70e31 0x43c0bb80b6853b) (w 0x109c0bc8b450166 0xc7c01440b38bae 0xd6417f829082ef 0x4dc19c8b8704c6))) (q (q (w 0xad2148c2af000e 0xa4c03880bf01ae 0x21f434380070522 0xad605e8453055e) (w 0x340d68aa70f99 0xa74267877b0b1a 0xad40e98559084e 0xa743bd8258801b)) (q (w 0x3400380b3154e 0xbc15a8177084e 0x91410a8048801b 0xad40bb8453001a) (w 0x1634068400d805e 0x126213854f154e 0x21640a78111004d 0x1cdc024880b01ae)))) (q (q (q (w 0x3414a825503a6 0x114c05e82b502ee 0x1a1c148400d805e 0x1f7412d4027916a) (w 0xf8a059c03d0093 0x44612280d1842a 0x9c0bb800d0166 0xbfc1444027805e)) (q (w 0x2bb415780070612 0xcbc14440b384fe 0xd741ac892d045a 0xabc00380710166) (w 0x204a038c27f15da 0x133c0f840b3863e 0xa9c01e823f1032 0x53e05981d300e2))) (q (q (w 0x53a0f8c035052d 0x9c0f8803d0fba 0xba006c02f001a 0x74a006c00d0aba) (w 0x9e1858b3502ee 0x9a0a7c3b50ffd 0x9dc0f44027819e 0x1ca4400821902ef)) (q (w 0x53c3168027003a 0x9e0178559001a 0x9c0e9c0d7043d 0x3392013c02f0ab2) (w 0x5142ec862d02ee 0x1a3c34a8169007a 0xbc0068559004e 0x1f7400e87d8804f))))) (q (q (q (q (w 0x4618780110fc2 0x34008855d004d 0x74405400d805e 0x74a008c0bd104a) (w 0x20e40a540278ab2 0x740d8414b801a 0x340a588091046 0x90c3fa80268297)) (q (w 0x1fd4017814b01ae 0xd2013c00d1072 0x34013884107aa 0x23dc3f480d8801b) (w 0x2f43954027801a 0x9c132402f8e6e 0x52e01a880a804f 0x9c47b81750e9d))) (q (q (w 0x1d0c06c4027801a 0xb020bac8f70d5e 0x15640a941778ab2 0x3447b807102ea) (w 0x9b406c4027804e 0x13ca038c51701ca 0x218c01640d98942 0x39600e8746805b)) (q (w 0x1d3449084230425 0x27ec2ed88f70e86 0xc344388bd707a2 0xc34438848f0316) (w 0x1fa44684153817e 0x23dc1868a77046e 0x6c63a780c301a6 0x340d88c550e9d)))) (q (q (q (w 0x123c0c586468363 0x27ec3a3818b817e 0x74e002830d10e2 0x6a4159855906d1) (w 0x21c45eb83d1067a 0x74c3a541a9861a 0x23420d4c9fb0352 0x29dc08d823705f2)) (q (w 0x30c06988f7061a 0x8d40c680248187 0x1c642c784c30eae 0x2fc06780c3004b) (w 0x5b2069c0050296 0x6c10284dd0be2 0xe2c1ca803908ae 0x19241d381e5088a))) (q (q (w 0x104c04181ad1236 0x1d0438c82ed01e2 0x15640a24025804a 0x123c2dc81b5004a) (w 0x31542cd829b053e 0x140a580d31292 0x30c3a54025861a 0x9c0d881a9004a)) (q (w 0x6a40128763001a 0x9600680270362 0x1242041c0e50e91 0x130c40c858f0676) (w 0x1abc01780110296 0x94013800d0106 0x4606780d7017e 0x1d2a041c6af0105))))))) (q (q (q (q (q (q (w 0x34008827d0d5e 0x91a008c025004e 0x23d414f853f073a 0x1844159802906fe) (w 0x20e041830d10aa 0x20a061c4b3044d 0x2a640068011004a 0x20e006830d004e)) (q (w 0x5424883730185 0x4cc1bc833a8187 0x104c00a83730186 0x17cc00e8819003a) (w 0xacc308819e819f 0x1d5c069c30d0292 0x9f406780351016 0x440418293052a))) (q (q (w 0x460068027004a 0x742af8015101d 0x6ec09140258022 0x129c159829f073a) (w 0x9e18680d70b36 0x4401386af0e8d 0x1d2a012c025001a 0x3418687fb02ea)) (q (w 0xc3407e4025804a 0x20e1598122804f 0xf44041818b02a5 0xc344388995073a) (w 0x20e28b85db0abe 0x33e2af80150fc9 0x18f4367838f0905 0x6dc33a86770472)))) (q (q (q (w 0xd0c1a48a6b08e6 0x13ec0168863084a 0x20c08d8bb10c46 0x9a016c5db019e) (w 0x1aaa013c5630566 0xf4401380838846 0x176c1868871132a 0x1440282450a2e)) (q (w 0xf44041402d805a 0x176c1868871132a 0x4401680248107 0x9b4013402d801a) (w 0x9c0388082804f 0x94016827304da 0x9e4012c011001a 0xb600a8194804f))) (q (q (w 0xb401a80d31015 0x52a038c2950526 0x9c03880d7005a 0x9e0128011001a) (w 0x1d32016c62b0a65 0xb43764071802a 0x1bc00a882f0e5e 0x140a5811b18b2)) (q (w 0x140a5855f00e2 0xb601280270022 0x5418687e500b1 0x9c008800d0abe) (w 0x2092006c00d11ee 0x3401a880b068a 0x360128027005a 0x2141df850904cd))))) (q (q (q (q (w 0x1abc37b40118112 0x1c2400680bd0e2e 0xcfc1ab4025801a 0x3405e87170dee) (w 0x12c40bf801a804f 0x18b41f984c9035e 0x1bd41858026805b 0x8641348277005a)) (q (w 0xafa013c00d0e2a 0x2c10a402d893e 0x1c2c05e87170e22 0x9437b800d004e) (w 0x16da012c00d0e12 0x34229870b039a 0x340e64027804a 0x45420e82e880b3))) (q (q (w 0x1bc02c870680df 0x9c006870f09ce 0x73401a4025804a 0x344c00680250e2e) (w 0x97c0f3400d801a 0x74408402583f2 0xdc406f4027903a 0x2e404586490e62)) (q (w 0x34013881d1006 0x58c2c283e880b3 0x175c0fc862d0826 0x8ec41a881d0276) (w 0x1640068027006a 0xc8c10b8816804f 0x51c00580a880b3 0xd4c4a04071801a)))) (q (q (q (w 0x1c4111817c8107 0x9e01382650f9e 0x340ad822102bd 0x66404b85d880e3) (w 0x2160028453001a 0xe9c09287eb0735 0x104c08b862b0186 0x27ec41b80898116)) (q (w 0x7ec33981d70e9e 0x3401384530476 0x8ec424874e812f 0x2bf2067c7cf08a6) (w 0x33c41b80c30fd6 0x75c2098117074e 0x9c0fd84530ce6 0x25e04b800d0116))) (q (q (w 0x8ca067c33103bd 0x240068147018e 0x51c44780c71292 0x12a2004c097001a) (w 0xc40068147049e 0xc613f829b0532 0x9fc01a80131015 0x1c84028884a8027)) (q (w 0x14b4028c4e70cd6 0x25e35087c712ae 0x19dc34d80d90355 0xcbc09384e509be) (w 0x319c18680670062 0x51c0058aed0466 0x24063827f001a 0x19e21a803d1812)))))) (q (q (q (q (q (w 0x2641a88310011 0x45c1b985070e35 0xc8c45485590186 0x2400680a300ce) (w 0xf41ea8435007a 0x34051817680cf 0x1c2033c06704ca 0x1c600683d301da)) (q (w 0x34051806714d1 0x187405f81f68187 0x158424784a1173a 0xc3400681470016) (w 0xff406786de818f 0x92406384e50a3e 0x26fc1ac82371812 0x51c00580c5164e))) (q (q (w 0x1c4186808b007a 0x22a2038c00d05b2 0x30c03883230112 0x1c600680a3007a) (w 0x22c17a81c3008d 0x1c41ea404785b2 0x17540234071807a 0x19c03887c91032)) (q (w 0x197c0074047801a 0x92c5f5869904ae 0x1b44ce8031143a 0x51c00580091092) (w 0x176c3098bab001a 0x27ec4d7400989ce 0xf5400680470146 0x28c0c9400f807a)))) (q (q (q (w 0x3e0078811001a 0x1f5c08a80130645 0x3c00b880b0b82 0x2a43e74013801a) (w 0xc600681470016 0xc403780090f8d 0x139c07b88f70456 0x4c2ed85f3001e)) (q (w 0x1442487468013 0x3c00483230562 0x2ba004c013001a 0x139c4bd8615109e) (w 0x23ec0ee40318672 0x21431684130c92 0x8ec15380310d1e 0x22c00780090a5a))) (q (q (w 0x22a2004c013001a 0x170408a8323086e 0x3400780171016 0x11e02889568027) (w 0xc3435781f50e8d 0x14600985db001e 0xc8c033c0050d79 0x4c006800f00a2)) (q (w 0x2cc088801280a3 0x1be00780510a5a 0x2e42ec886707c5 0x144296806f0d1e) (w 0x4c0068009001e 0x5c3bc88188013 0x1caa009c009001e 0x7d4406899f0172))))) (q (q (q (q (w 0x20642ed87fd061a 0x1f24006800f002e 0x162009c0090026 0x20640a3800b01a2) (w 0x14b40048813002e 0x260068013001e 0xb340ee80e90401 0x1cd40cc841302ae)) (q (w 0x552007c009001a 0x1cba009c03904d2 0x109c1ea80a316ba 0x85200bc009001a) (w 0x340a3800b026e 0xa01cc00908a6 0x5c3a381db026e 0x9fc00681470ab2))) (q (q (w 0x114c54480390672 0xe01c874f0012 0x277c00781350815 0x3e00680091046) (w 0x2e1c02782fd070d 0xefc1e68cf904c6 0x2c44c872d0afe 0x156419c827f028e)) (q (w 0x22c0048453004e 0x302c0064017801a 0xfcc0e581dc809f 0x1cbc3168413077e) (w 0x22c0078017009e 0x2422980270ab2 0x5e433800d0006 0x3c3a58c0b0e31)))) (q (q (q (w 0x33340a7400f801a 0x39406e8b34809f 0x3c1858009009e 0x94a001c003002e) (w 0x343e881470016 0x1f2c61183f2801f 0xefc0e78c2d001e 0xc3ea8a690116)) (q (w 0xa82001c009001a 0xa007c4a7092e 0x20c39140178ef2 0xdc423580df0b7a) (w 0x1924282813503ba 0x1f2c20580950826 0x1f1c6168437085a 0x22c05183bf039e))) (q (q (w 0x24006801714d2 0x2b8c13c40038006 0x15fc4d3802f19f2 0x24229843704d6) (w 0xf740c0401784fe 0x20c01780df04d6 0x7741b8846b0b7a 0x104c32485050ee2)) (q (w 0x9f41d8840b012a 0x73c00d842d002e 0x28c045880b077e 0x3400182551152) (w 0xe00480bd08a6 0x3d40648201025d 0x574157814701d2 0x3409d82d90116)))))))) (q (q (q (q (q (q (w 0x24a00bc0030012 0x105c05280db02a2 0x16c0d089af04f6 0x83419a8017039e) (w 0x3409d82d90116 0x13e00180090bae 0x219c02740398072 0xe600b80390e5a)) (q (w 0x1aec2d385251655 0x167c1bd804107b6 0x57446583a903c2 0xf0c2098335041a) (w 0xb6405e808b02c6 0xc2eb800d0276 0x114c28b80270ab2 0xe601c80278012))) (q (q (w 0x202c41280bf0059 0x64013830b02ba 0x5c01c802f0116 0x175c16c80bd08a6) (w 0x2400680030276 0x20dc41882148007 0x51c005881d0e9e 0x34001855d017a)) (q (w 0x340a180028013 0x15741148836802f 0x333420040198006 0x743e788030032) (w 0x24001855d017a 0x58c0408a9c8033 0x4ec2eb8003017a 0x2600c8009001a)))) (q (q (q (w 0x66001855d0476 0x2400b84370ff9 0xc0f78096804f 0x640138009002e) (w 0x6400b80350546 0xac40f785c0804f 0x3400c80270646 0x5c01a80030012)) (q (w 0x12bc24e8032804f 0x14b40368c350646 0x1f3420e80050372 0x20a434a880f105e) (w 0x157c00680271002 0x2400b80350006 0x5c0308002804f 0x2482016c019086e))) (q (q (w 0x17040a3800b067e 0xb41918019006a 0x15740048017001a 0x19c00487490006) (w 0x6401683230b82 0x2400b8035001a 0x1402383228033 0x1a54407882f0a5a)) (q (w 0x9c15780191002 0x242af8017006a 0x2bea001c00d0006 0x48449b8339123a) (w 0xc0e38cc88013 0xc18e83ae801b 0x6638881a4802f 0x9e001808d0e11))))) (q (q (q (q (w 0xbf42ba87c10a8d 0x2a0c071835a805b 0xabc0038339139e 0x1e1413c40338bb6) (w 0x11e2a88b788073 0x1c22027c3cb0169 0x183a028c00305c2 0xb5410380f903fe)) (q (w 0xe0202cc00303ca 0x66a02dc003003a 0x29bc030c0030312 0x15fc033cb850b8a) (w 0x27400f893e80db 0x1b408f8185003f 0x1c1c01a87170672 0x71c00a82db0e02))) (q (q (w 0x25bc43c406f8006 0x15c0d680eb0e0e 0xc7405f804104ee 0x1f043e98371037a) (w 0x542bf8b850806 0x172020c003038e 0x3e41eb80730342 0x80c0e3808b008a)) (q (w 0x1fc1eb40578006 0x2ac39b405d835a 0x15e28b805680e3 0x61449f802d0139) (w 0x5402b87070e2e 0x1bc020811f038e 0xb600a80350006 0x288200fc003003d)))) (q (q (q (w 0x992020c137042a 0x10602080578aba 0x1ce3e8825304a9 0xb601680070081) (w 0x1f0403a81bf0379 0x71c1078b8500ba 0x26f438140418006 0x1c4405407f89ce)) (q (w 0x10408f827100fe 0xd40e3806f0406 0x1be001802d002a 0x26f4296855d0365) (w 0x24ba038c01508a6 0x97420e85db0086 0x1c43e382a704c2 0xb0c22980150a72))) (q (q (w 0xb400a803500de 0xb400a80350256 0xd415d880a805b 0x13745b581488087) (w 0x181c05f848f0a36 0x17342e580430556 0x22045c285bf0b8a 0x14e43fe82c71012)) (q (w 0x10e00181c7002a 0x19429081290ca5 0x7542d780cb07f6 0xd0437c8a710b22) (w 0xcc317831905d6 0x9a4521822f083e 0x24dc09b835900da 0x71c01a85170672)))))) (q (q (q (q (q (w 0xce00180150086 0x2e1419285c500c1 0x18600181c70afe 0x140c06a83ad1455) (w 0x13e453283e50cb2 0x21040c78a4d1536 0x46420f802f00c2 0x14e40218033107a)) (q (w 0x972017c015006a 0x543e3828500c2 0x1844e281828067 0x146c29087d509d6) (w 0x1f4412a8033003e 0x54003802f0f8e 0xc0e3802d028e 0x202c4028008805f))) (q (q (w 0x32540c74009806a 0xd40048001025a 0x1f5c1c284188003 0x1c00087c70fa2) (w 0xd1c3a34001806a 0xb400a80351016 0x7645388b988013 0x27f410582eb0682)) (q (w 0xce409b893706b2 0x20f415e40338d9a 0x260c327805f0066 0x401780350012) (w 0x1c039802d002a 0x600a802d0002 0x19f4094806b04e9 0x2adc55a86530c6e)))) (q (q (q (w 0xc641758a1d14e2 0xc117849d0936 0x1fb433e82748013 0x148427581830056) (w 0x8bc08e80090a36 0xd64514841f1486 0x4dc49b8a2f0412 0x138402740098672)) (q (w 0xae538851b0a42 0x54383855d0405 0x24340bd402d8006 0x17408f807508fe) (w 0x71c16d8041041e 0xc00a802d0e0e 0xb600a88030aba 0xbe00182db0081))) (q (q (w 0x341ee840707dd 0x4017870b0c5a 0xc152402f8006 0x10600182a88067) (w 0xab2021c0030555 0xc082404f8006 0x18600180ea80bf 0x3ea032c00301e5)) (q (w 0xc083406b8006 0x1be001828e80db 0xa32038c0030515 0xc3d640738006) (w 0x20600187b080ff 0x1ee2041c0030f69 0xc0de40858006 0x23600181a68113))))) (q (q (q (q (w 0x39a049c0030631 0xc0e440958006 0x28e00187ee812f 0x201a052c0030c19) (w 0xc04840a98006 0x2ae00188148123 0x217a057c003107d 0xc43240b38006)) (q (w 0x2e600181e2816b 0x21e2061c00310d5 0xc08540c78006 0x32e00183f68193) (w 0x22ba067c0031155 0xc45840d18006 0x356001833281a7 0x47a06bc0030a19))) (q (q (w 0xc34040d98006 0x376001872481b7 0xe8a06fc0030779 0xc07740e38006) (w 0x21e001808681cb 0x3fa073c00305ad 0xc08040e98006 0x3b600181ea81d7)) (q (w 0x71a05dc0030175 0xc16d40ef8006 0xde001803681e3 0xb52079c0030389) (w 0xc0e040f58006 0x3e6001820e81ef 0x8c207dc0030405 0xc16440fd8006)))) (w 0x406001824081ff 0x82c0030479 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15369420897),(1,53),(2,15100207189),(3,1491011),(4,314466089602835067515808579609),(5,548888),(6,1139536614907412520),(7,21104029996758301920804053878772842526),(8,8449622213883170267176),(9,67705970956116817477034024),(10,1876181),(11,140754468774075),(12,684616968858779672),(13,14631420108),(14,15101255893),(15,8449347445925241126997),(16,123159664394264),(17,472950223541218124266982146088),(18,9372022473464881799345),(19,1031441968183705624),(20,7181353014),(21,314473646237825457378113896492),(22,125906295881752),(23,9335083943821415088152),(24,572013784035156023),(25,103366442500260),(26,2089172),(27,12281937950),(28,38085775481308090322051097),(29,1013427026496037017),(30,16980287575),(31,117112150016204),(32,101167016476820),(33,103366039732372),(34,7342632903734402809896),(35,572024229798142007),(36,963840146359984214),(37,47832446869511),(38,8388976681),(39,103366442385556),(40,1031441968183820312),(41,3763487110844574400551),(43,8456421417),(44,851280945893924904),(45,118211795673184),(46,55617303055790233640550440),(47,14295474325),(48,10268876947),(49,7932847631706153353351),(50,14295408787),(51,9335115476714180485182),(52,1112489724348448852),(53,10268876933),(54,14295408773),(55,1466515),(56,1499315),(57,1532083),(58,84121834545192),(60,9195020328),(61,9999425558),(62,860288144343277592),(63,120960574963865),(64,103366442541220),(65,1153060605177241773),(66,9298019301845458190484),(67,84122639843412),(68,16980091054),(69,10268778536),(70,1148555906038071444),(71,123157516910617),(72,118207836004499),(73,37480611392548597035008028),(74,25389877308237277976117252),(75,959367887646474397),(76,4422080338314117699579800034803847),(77,100067236438057),(78,8449347444823514849340),(79,139104194699489),(80,8301863592267556634664),(81,1026922426577371176),(82,103366442500229),(83,391859901523484697),(84,887312493034242182),(85,117107988676675),(86,69275004362777),(87,14430150789),(88,76472970819354333479076048),(89,120960709206169),(90,125906363555973),(91,139103053717710),(92,9335183005970855198870),(93,1139532215719944381),(94,2089175),(97,1148518521434742934),(98,68725986836509),(99,684629065969401880),(100,140754468700347),(101,14765695123),(102,6789140442452037148692),(103,117110606332051),(104,1107986675685048468),(105,1139536611752910996),(106,117107988676632),(107,117110270623897),(108,16912449560),(109,990910129817182236),(110,117110606168211),(111,123709353992345),(112,139103522553943),(113,123709756711065),(114,10537312403),(115,12416639129),(116,14295441557),(117,10537312389),(118,8302003219251584196760),(119,15369281576),(120,12416393256),(121,11074052136),(122,12416639016),(123,11611185192),(124,101166076862611),(125,125904618725416),(126,125906699345960),(127,1031425482019733544),(128,1107986675685073043),(129,38388006936217795735076881),(130,139100503253032),(132,707149264204234897),(134,1139536064413335593),(137,968391031631585332),(138,8322211925),(139,117111746928680),(152,2576128488644199542721149545996313),(155,8523702358),(159,968374534258720808),(160,7896161296493316595737),(165,14228111444),(172,968361891083747463),(176,7859141725703172726920),(178,8265109703064537825376),(179,69824827088921),(180,1139536614907363414),(181,100067437764649),(183,2576175535806227546357594954498079),(184,69825498406943),(185,121508518396059),(189,828759099466383400),(200,7822122132365992763416),(203,121510330744989),(206,139095066730580),(209,12483674284),(214,9798992004),(231,118211392774184),(232,1026915284114505769),(235,16980295782),(238,114362498097192),(240,100617059360808),(242,100616522227752),(246,4685950412570302341145),(248,139102583947390),(249,4161085457),(253,123155570753623),(254,140200551833772),(256,118210855846020),(258,12483698728),(264,609123627862609962203474067496),(266,572015433302425631),(268,139103322169520),(274,828759099600740392),(277,563017030140936269),(285,14362312806),(296,74355948497810652570968104),(301,7895778478980990681154),(306,8456552534),(309,138546921832534),(310,1008876143908839511),(313,123153825849411),(315,11879702568),(318,123153758814294),(320,1139534415682789589),(321,963840145755914306),(323,47832447107091),(329,8456593494),(339,117659959001142),(344,963886880704430134),(352,125352782102614),(353,17046683689),(354,572015433638223938),(355,954831846116876313),(369,7932924208294592192552),(375,11879309343),(385,8265096177968984260674),(405,120410818715796),(419,572010482681241625),(421,16912449577),(422,2576175535806227546357594954391569),(424,69825498636373),(431,53332622893141),(442,15302066200),(456,314470321433544560674248949791),(460,999917328669024391),(483,100615582834820),(494,1139534415615680718),(495,123153825923159),(496,47834259382294),(499,121504558489631),(501,1153060608197230756),(506,77380550641284494938177735),(517,1031448024155627666),(525,1134975282932277273),(636,68725986992205),(639,2150173131189928875084353894891550),(649,8523210793),(659,77681785940469776760602760),(662,138552828133500),(663,3210111805282712780825),(667,1868003),(673,1026937276561793160),(697,572025878663061589),(704,15369609380),(726,1013427574103777304),(736,1144038014773264510),(754,69825498677279),(765,117111746961561),(770,1677901829),(805,69827377725469),(824,1783483730447679532),(825,123709421158502),(826,1819512527466643500),(836,3691372566),(842,139103523487844),(847,14610298737421724516418),(851,32039854998555396720312336),(857,252566065176379990021716885508),(863,1139533865390080096),(868,1026890542418264151),(880,1126035162075381938),(884,47833453633555),(888,8523726907),(954,314474552821442126820361445401),(960,9335007334242862948377),(962,4612163436275464134681),(1021,8523317279),(1058,824242854582845526),(1059,69827377741886),(1080,69827377725500),(1100,15302656096),(1108,17047519358),(1114,572010484828921881),(1119,68727664771117),(1167,69825498677335),(1169,8523218975),(1183,69827377856604),(1214,53332622876701),(1234,9224480046622218576019),(1239,1867806),(1245,69827377741879),(1246,572025878663061559),(1255,68727664525357),(1259,1139532216055480416),(1263,16913301628),(1277,69827377684511),(1279,15101116552),(1280,69827377872958),(1282,138548934918205),(1285,14647097636780345909273),(1292,68723167977501),(1296,335902),(1303,69825498669141),(1316,252559716987521837668862312452),(1318,68725986992208),(1325,69825296998447),(1331,8389361723),(1334,8523595835),(1335,1548350),(1336,69827176439887),(1337,8523849787),(1339,8389091359),(1357,68725987065941),(1358,1867817),(1370,122408425186410819356295234),(1373,68725987065885),(1388,1008926177124515936),(1429,122060220588179),(1430,391858252256043033),(1439,572025877857533981),(1440,68725986992195),(1451,140752589668572),(1454,1139527817807241369),(1468,69827176546359),(1474,139103590695076),(1486,120960574496901),(1488,101717040627753),(1534,53332152868895),(1627,9076626847213796114492),(1650,139103590686896),(1660,1139540462795194525),(1671,15033172009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2724649 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x44a083c003027d 0xbc01340038006 0xbe016811501b2 0x1bc03080d30345) (w 0x27c205801704be 0xba037c62d19ca 0x12ac04e402f8aba 0xbf44ff80ef0e5a)) (q (w 0x11410280730066 0x3e402e807502f6 0x3bc00080f101f6 0x80403c83a68067) (w 0x5e407580c701ca 0x3b4537804280bb 0x3bc209858100ba 0x192a021c0010e16))) (q (q (w 0xce402186f50322 0xcc00a80350e2e 0x1c2c2d6802d005e 0xbc01680010066) (w 0x440e402f8aba 0x1bc06c4033805e 0x36408a81690e1e 0x3c407c840a8087)) (q (w 0x7cc377405d81de 0x1be09a80610212 0x1bc3988a05167d 0x17419c85f30816) (w 0xb401780330086 0xb4002802f04ca 0xb400288110066 0xbc387802f0066)))) (q (q (q (w 0x1ffc0778066805b 0xd441283390afe 0xbe000855d002a 0x7c253849709fd) (w 0x26ec5bc80ef07da 0x207c00387850aba 0xbc41185db0ffe 0xd4412802d08a6)) (q (w 0x11a017c001002a 0x203429680a70bb6 0x2094016802f0d7e 0x5400087ff006a) (w 0xf72017c001103a 0x18b400683eb0176 0x114c20981370836 0x101c05d403381de))) (q (q (w 0x18b400683eb07ba 0xcc135400d81de 0xbc006802d08a6 0x7b4007801e8067) (w 0x541638a010ace 0x3e19c8001000e 0xb2021c4a70699 0xcc0778453001e)) (q (w 0xe61498038808f 0xb4003804708a6 0x97c0d140338066 0x5c04f8ce50106) (w 0x157441a80178c5a 0x2882023c1471742 0x1c500856703da 0xbc01980470672))))) (q (q (q (q (w 0x1c01c4067805a 0xbc019804708a6 0x5a2019c067005a 0x5401a85c10f02) (w 0x3c3ba80ee8073 0x273c2b38141000a 0xe42968a010bb6 0x5401a85c10672)) (q (w 0x3e019802d005e 0x1c04000805d0f95 0x15743e7402d801e 0x10a016c00f005a) (w 0x1d04372833f14ee 0x1c8c00380110f9e 0x1f54077801f0956 0x1f1c00087cb001a))) (q (q (w 0x1f2a006c00f002a 0x46000800f002e 0xcfc4e78a770261 0x1f543a080178bb6) (w 0x340a38ba10022 0x543e387d1005a 0x54158800f000e 0x1f5a000c001001e)) (q (w 0x540078001006a 0x1c2c0fd827c8003 0x3e01a8716801b 0x543838059010d) (w 0x3d407f80fd01de 0x175c10840118002 0x784008811500a2 0x1c415780d90112)))) (q (q (q (w 0x407e80f501de 0x5240878cb6803f 0x2fc07e82fd00e2 0xb600080f501fe) (w 0xbe00f80010bae 0x14b45c285bf0059 0x3bc00a801f005e 0x2d407c81ac803f)) (q (w 0xb600080f501de 0xbf400a8871001d 0x4083802d01fa 0x41c01680c70956) (w 0x4400080f501fe 0xb4007401f803e 0x14010835100b2 0x407e80ef002a))) (q (q (w 0x3e008801f004e 0x3f417e80ef0199 0x407a80ff017e 0x462ae800f801e) (w 0x207200fc0151006 0xa40058011058a 0x2e00082af08a6 0x4641187f50429)) (q (w 0x13bc0b8897d0125 0x2b6420485aa804f 0x164c34f402d878a 0x13d467c802d103a) (w 0x1bc4536872d0b22 0x282c098857f0602 0x4401387e10dd6 0x7cc17e826904de)))))) (q (q (q (q (q (w 0xa419f87fb1246 0x7c28982af08a6 0x2c01b800f0002 0x15c007400b8002) (w 0x3a005c4530016 0x9467240118696 0x443058001013e 0x114c02b400b8016)) (q (w 0x2e0058011801e 0x176c24e802b127d 0x343c00740259682 0x13e455a8a9a8057) (w 0x144c33a802b1682 0x114c014804d14e6 0x3c000801f055e 0x102c07381008057))) (q (q (w 0x175c007855d0e1e 0x1d3a015c02b0002 0x19c42ae87e91416 0xac539804d0a26) (w 0x114c014800f003e 0x2c0088001055e 0x14b42ae81d68017 0x46005800f002a)) (q (w 0x415789fb00a1 0xb0c007402b8016 0xd7c0a5402d806a 0x13a400a80110056) (w 0xabc00580510042 0x27ec0a540218002 0xabc0058051002a 0x14400880050002)))) (q (q (q (w 0x8400082af0016 0xabc01480168043 0x600780210002 0x2015c1670ff9) (w 0x2c010802b0fba 0x600889fb002a 0xb2008c1f10a59 0x1d22000c0150002)) (q (w 0x343a000c0010016 0x3c29c804d004a 0x14000801f022a 0x540168001003e) (w 0x5ac10d80988003 0x1dc03181a10136 0x74406e400582b2 0x2440b9821d05e6))) (q (q (w 0x12005c0010166 0x6b409c839907f2 0x3a405784050016 0x2cc25c80b70006) (w 0x2cc0e780b68007 0x454e40038006 0x2e1f380b2800b 0x3e05981cf032d)) (q (w 0x123c005864b0e31 0x14007400b8166 0xa002c0d90016 0x64213800516ba) (w 0xe0038283000e 0x22fc2bb816f1039 0xce42ed893f14ce 0x440d80b3091e))))) (q (q (q (q (w 0x275c68781ce800b 0x1d2c059800501b2 0xc3e5880d0e16 0x20141814003800e) (w 0x852001c0070006 0x1600383470fa2 0x14005c001135d 0xe001808f0006)) (q (w 0x1606780a50359 0x314438848f01b5 0x1417e8215006e 0x1c454e80f5020e) (w 0x1600082af0052 0x41c24780ab0895 0x143a18a9d0bca 0x852002c001084e))) (q (q (w 0xa400287470fb2 0x1b40d64005855e 0x3cc020400f80ca 0x14001401580da) (w 0xc15780290092 0x19409e80d0800b 0x3d40838015035a 0x203200cc5d700e2)) (q (w 0xc00287ff00b6 0x1612d880c8007 0x1c09b82150015 0x1ac1008542803f) (w 0x4045815d00c2 0x3cc0ea80128043 0x8408781650572 0x10d42af80f10116)))) (q (q (q (w 0x1f2c19c870b1036 0x4e001801f0002 0x85454e80090e81 0x23c0008137000e) (w 0x6b2004c0030026 0x22c0ae806100d6 0x4e08380f50276 0x1fec52d822f004d)) (q (w 0x7e54d80371246 0x293427c81030d4d 0x13bc2758743006e 0xabc0148a2f003e) (w 0x2262001c0090006 0x12001c0030002 0xe00187dd1026 0x6b403680f3009d))) (q (q (w 0x2607981ac800b 0x6b2002c0cf0009 0x1fc065803f072a 0x7e08b8b9d03ba) (w 0x6a012c0310005 0x940ce402787ea 0x26f4001811501b2 0x9600188b50006)) (q (w 0x8ec000855901c1 0xa600180d908a6 0x25c0f082770449 0x3c43e6802b80e2) (w 0x15cc38688010002 0x139c55d85590e5e 0xac3e7402d8002 0x139c55d873101e2))))))) (q (q (q (q (q (q (w 0x139c1af88028057 0xa4016870f0056 0xda014c0250006 0xae22982a702ce) (w 0x7840f280890009 0x94015400581ea 0x1a9a012c0030052 0x247c28f81030926)) (q (w 0x8ac139826d14e2 0xa62ed800309ce 0xf41a54025804a 0x14b2015c0250006) (w 0xac0128453021a 0x9601480010006 0xa600086951059 0xe001802507bd))) (q (q (w 0x18b420980b116ad 0x322012c0010502 0x94102850907ba 0xbbc10c40258432) (w 0x440780030e9a 0xa2015c001105a 0x22015c02b08a6 0x841cb8045026a)) (q (w 0x7420981dd0116 0x1c34157855d01e2 0x209c0008003101e 0x1e143a640098002) (w 0xac41487e50043 0x4a004c0010012 0x1f3438688270aba 0x4e000880f0012)))) (q (q (q (w 0x9a426e8b2b0141 0xc19f8923108e 0x1f34051874d020e 0x1d32016c001101e) (w 0x74400802d002e 0x203c41487e50006 0x4c01580090002 0x24364802a8013)) (q (w 0x2e437040098002 0x2940d6842f027a 0x175c07a8107020a 0x222009c00100e2) (w 0x44ef401783c2 0x743168024803b 0x7600480030abe 0x29dc4e78391108d))) (q (q (w 0xcfc4918a01049a 0x156400e89af0bb6 0x204200ec0010012 0x7600e80090ab2) (w 0x9600080f106e9 0xf406c89fb0015 0x156400184530ce6 0x1d3a001c01d0012)) (q (w 0x2400e81670ab2 0x9c0ee40038006 0x22c293801e8013 0x37c004841301d2) (w 0x26000841301c6 0x206c01d8a190e5d 0xb04417803517fa 0x1d34001800101e2))))) (q (q (q (q (w 0x441780bd0052 0x22c0b0400b8006 0x2c386401d81e2 0x20a4010400b8002) (w 0x2f4014800b0002 0x400387cd105e 0x2f438b400b8006 0x2a010c0030e12)) (q (w 0xe54054400b8ab2 0x7c0ee83a9030e 0x22c195801b080a 0x17c07885fb003a) (w 0x76004800c8037 0x5440c88450185 0x3d40388019000a 0x5c17140058006))) (q (q (w 0x8400280110026 0x1600180d900e2 0x14229803d03e1 0x2692002c00301b2) (w 0x354008c1ad011a 0xb2c0f081e5012e 0x5403e87170baa 0x4e001807101ea)) (q (w 0x35c1e3806901a1 0x10d400a801301d2 0x4e00180f500e2 0x4c00bc0351151) (w 0x40058537000a 0x156401440058006 0x942009c00b0032 0x175407a8071069e)))) (q (q (q (w 0x3e00780108033 0x4600080031151 0x212007c5d5001d 0xb3c165810f00f6) (w 0x6404b800f03ca 0x4c2f980110baa 0x3d40388537002a 0x5c00080050016)) (q (w 0x202002c0010006 0x1540fe80f70046 0x3c0f282cf0596 0x3d40388015012e) (w 0x20da005c0190baa 0x992007c003000a 0x1c3a008c003000a 0x4e01a80050036))) (q (q (w 0x1bd400e8bfd0e31 0xd401e80250026 0x1438740138006 0x3c401e8008802b) (w 0x24062800c8013 0xf406c8013002a 0x143e78003006a 0x260078011000e)) (q (w 0x1f2400480030159 0x14a006c00f017a 0x1094374828707c2 0x1814297804b012a) (w 0x1c0908149029a 0x2cb2008c035086a 0x292415b85b90d66 0x1a2430280c10096)))))) (q (w 0x4840088149029a 0x3400287cf000e 0xd2003c009001e 0xc29b88370016) (w 0x2a7400380050002 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h52 h58 h59 h60 h64 h79 h100 h108 h115 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2724649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4116,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1027,(R (R Z2034 u36 36) u56 56),(R Z3205 u122 122)⟩,⟨(R u100 Z182 100),(R u57 Z1242 57),(R u101 Z2311 101),Z3561⟩,⟨Z502,(R u32 Z1503 32),Z2406,Z3924⟩,⟨Z700,(R u100 Z1753 100),(R u120 Z2791 120),Z4005⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),(R u57 Z2074 57),Z3261⟩,⟨Z372,Z1328,Z2343,Z3666⟩,⟨Z522,Z1543,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3944⟩,⟨(R (R Z827 u79 79) u96 96),(R (R u100 Z1866 100) u108 108),(R u120 Z2888 120),(R Z4027 u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4167,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3327⟩,⟨Z460,Z1379,Z2367,Z3813⟩,⟨(R Z559 u79 79),Z1566,(R (R Z2566 u58 58) u178 178),(R Z3965 u79 79)⟩,⟨Z920,(R u101 Z1898 101),(R u121 Z2937 121),Z4049⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1166 85),Z2211,Z3488⟩,⟨Z480,(R (R Z1445 u96 96) u124 124),Z2385,Z3898⟩,⟨(R Z617 u108 108),(R u37 (R u1 Z1666 1) 37),(R (R u52 (R Z2670 u36 36) 52) u56 56),Z3985⟩,⟨Z967,Z1958,(R u57 Z3117 57),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4122,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1038 u116 116),(R u120 Z2047 120),(R Z3210 u122 122)⟩,⟨(R u100 Z186 100),Z1256,(R u101 Z2320 101),Z3612⟩,⟨Z506,(R u32 Z1511 32),Z2413,Z3930⟩,⟨Z719,Z1763,(R u120 Z2795 120),Z4013⟩⟩,⟨⟨⟨Z35,Z4142,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2096 121),Z3293⟩,⟨(R u1 Z408 1),(R Z1338 u122 122),Z2347,Z3694⟩,⟨Z531,(R Z1547 u96 96),(R Z2482 u108 108),Z3950⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 (R Z2907 u116 116) 120),Z4033⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1131 21),(R (R Z2164 u108 108) u122 122),Z3378⟩,⟨Z466,Z1388,Z2371,Z3821⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1573,(R (R Z2591 u116 116) u122 122),(R Z3971 u79 79)⟩,⟨Z925,(R u37 Z1907 37),(R u121 Z2941 121),Z4055⟩⟩,⟨⟨Z149,Z1182,(R Z2218 u108 108),Z3500⟩,⟨Z486,(R u21 Z1452 21),Z2389,Z3905⟩,⟨Z650,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z3991⟩,⟨(R Z985 u115 115),(R u37 Z1969 37),(R u121 Z3137 121),(R Z4089 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4126 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1046 21),(R u120 Z2051 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z296 u69 69),(R u121 Z1274 121),Z2330,Z3639⟩,⟨Z513,(R u32 Z1515 32),Z2425,Z3934⟩,⟨(R (R Z745 u16 16) u143 143),(R Z1788 u36 36),Z2806,Z4017⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4148 u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),(R u121 Z2109 121),Z3317⟩,⟨(R u65 Z437 65),Z1353,Z2354,Z3752⟩,⟨Z538,(R u32 Z1556 32),(R Z2486 u108 108),(R Z3954 u115 115)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1882 37),(R u120 (R Z2911 u116 116) 120),Z4039⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1141 21),(R (R Z2169 u108 108) u122 122),Z3418⟩,⟨Z472,Z1392,Z2375,Z3854⟩,⟨Z592,(R (R Z1600 u79 79) u96 96),(R u52 Z2600 52),(R Z3975 u79 79)⟩,⟨Z932,(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122),Z4059⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1196 32),Z2222,Z3521⟩,⟨Z492,(R u85 Z1478 85),Z2394,Z3913⟩,⟨(R (R Z666 u69 69) u79 79),Z1712,(R u101 (R u85 Z2745 85) 101),Z3997⟩,⟨Z995,(R u101 Z1986 101),(R u121 Z3150 121),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4132,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u120 Z2057 120),Z3247⟩,⟨Z333,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2339,Z3651⟩,⟨Z518,Z1525,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3940 u79 79)⟩,⟨Z816,Z1809,(R u120 Z2840 120),Z4023⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4158,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3322⟩,⟨(R u65 Z449 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2361,Z3769⟩,⟨Z547,(R u32 Z1560 32),Z2541,(R Z3961 u79 79)⟩,⟨Z897,(R u101 Z1891 101),(R u57 Z2928 57),(R Z4043 u115 115)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1154 u151 151),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3428⟩,⟨Z476,Z1428,Z2380,Z3871⟩,⟨(R Z613 u108 108),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R u60 (R u52 Z2649 52) 60),Z3981⟩,⟨Z945,(R u101 Z1936 101),Z3105,Z4081⟩⟩,⟨⟨(R u100 Z177 100),(R u120 Z1221 120),(R u37 Z2287 37),Z3545⟩,⟨Z498,(R u85 Z1493 85),Z2400,Z3920⟩,⟨Z671,(R u100 Z1749 100),Z2771,Z4001⟩,⟨Z1016,(R u101 Z1999 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4117 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1029,(R u100 Z2042 100),(R Z3206 u122 122)⟩,⟨(R u100 Z183 100),(R u57 Z1245 57),(R u101 Z2313 101),Z3602⟩,⟨Z503,(R u32 Z1504 32),Z2408,Z3926⟩,⟨Z705,(R u100 Z1754 100),(R u120 Z2792 120),Z4006⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4139,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R u57 Z2076 57),Z3262⟩,⟨Z399,Z1331,Z2344,Z3668⟩,⟨Z524,Z1544,Z2465,Z3945⟩,⟨Z830,(R (R u100 Z1867 100) u116 116),(R u120 Z2899 120),Z4028⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1111 85),Z2150,Z3328⟩,⟨Z462,Z1381,Z2368,Z3816⟩,⟨(R Z560 u79 79),Z1569,Z2573,(R Z3967 u79 79)⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z4051⟩⟩,⟨⟨Z139,(R u85 Z1167 85),Z2214,Z3489⟩,⟨Z481,(R (R Z1446 u96 96) u124 124),Z2386,Z3899⟩,⟨Z618,(R u37 (R u1 Z1672 1) 37),Z2700,Z3986⟩,⟨Z968,(R u37 Z1959 37),(R u57 Z3118 57),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4123,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1039 u116 116),(R u100 Z2048 100),Z3211⟩,⟨(R u100 Z187 100),(R u121 Z1265 121),(R u101 Z2322 101),Z3613⟩,⟨Z507,(R u32 Z1512 32),Z2414,Z3931⟩,⟨Z722,Z1765,Z2796,Z4014⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4143,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R u121 Z2100 121),(R u120 Z3298 120)⟩,⟨(R u1 Z414 1),(R Z1339 u122 122),Z2348,Z3746⟩,⟨Z532,(R Z1550 u96 96),(R Z2483 u108 108),Z3951⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1874 37),(R u120 (R Z2908 u116 116) 120),Z4034⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1132 21),(R (R Z2166 u108 108) u122 122),Z3384⟩,⟨Z469,Z1389,Z2372,Z3823⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1579,(R Z2592 u122 122),(R Z3972 u79 79)⟩,⟨Z927,(R u37 Z1908 37),(R u121 Z2942 121),Z4056⟩⟩,⟨⟨Z152,(R u32 Z1187 32),(R Z2219 u108 108),Z3505⟩,⟨Z488,(R u21 Z1456 21),Z2390,Z3909⟩,⟨Z651,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3992⟩,⟨(R Z988 u115 115),(R u37 Z1970 37),(R u121 Z3138 121),(R Z4090 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4127,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1052 21),(R u120 (R u100 Z2054 100) 120),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z298 u69 69),(R u121 Z1277 121),Z2332,Z3644⟩,⟨Z515,(R u32 Z1516 32),(R Z2430 u79 79),Z3935⟩,⟨(R (R Z747 u16 16) u143 143),(R u100 Z1796 100),Z2823,Z4018⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4149 u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1081 21),Z2112,Z3318⟩,⟨(R u65 Z440 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2356,Z3755⟩,⟨Z541,(R u32 Z1557 32),(R Z2487 u108 108),Z3956⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z4040⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1142 21),Z2170,Z3420⟩,⟨Z473,Z1393,Z2377,Z3866⟩,⟨Z597,(R (R Z1603 u79 79) u96 96),(R u52 Z2604 52),(R Z3976 u79 79)⟩,⟨Z934,(R u101 Z1932 101),(R u121 Z3037 121),Z4060⟩⟩,⟨⟨(R u100 Z174 100),(R u32 Z1199 32),Z2276,Z3522⟩,⟨Z495,(R u85 Z1481 85),Z2395,Z3917⟩,⟨(R (R Z668 u69 69) u79 79),Z1729,(R u101 (R u85 Z2746 85) 101),Z3998⟩,⟨(R u52 Z996 52),(R u101 Z1995 101),Z3158,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4133,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),Z2064,Z3258⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2340,Z3661⟩,⟨Z519,Z1532,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3941⟩,⟨Z818,(R Z1817 u115 115),(R u120 Z2841 120),Z4024⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4159,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3323⟩,⟨(R u65 Z450 65),Z1369,Z2362,Z3795⟩,⟨Z548,(R u32 Z1561 32),(R u52 Z2553 52),(R Z3962 u79 79)⟩,⟨Z898,(R u101 Z1894 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4044⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1156 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3430⟩,⟨Z477,Z1434,Z2381,Z3872⟩,⟨(R Z614 u108 108),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u52 Z2651 52),Z3982⟩,⟨Z954,(R u101 Z1937 101),(R u57 Z3106 57),Z4082⟩⟩,⟨⟨Z179,(R u120 Z1227 120),(R Z2299 u173 173),Z3546⟩,⟨Z499,Z1496,Z2401,Z3921⟩,⟨Z690,(R u100 Z1750 100),(R Z2776 u56 56),Z4002⟩,⟨Z1020,Z2011,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4118,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1036,(R u120 (R u100 Z2043 100) 120),(R Z3207 u122 122)⟩,⟨Z184,(R u57 Z1248 57),(R u101 Z2316 101),Z3608⟩,⟨Z504,Z1507,Z2409,Z3927⟩,⟨Z709,Z1755,(R u120 Z2793 120),Z4007⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),(R u57 Z2080 57),Z3263⟩,⟨Z402,(R Z1336 u122 122),Z2345,Z3670⟩,⟨Z528,Z1545,Z2471,Z3947⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2901 120),Z4029⟩⟩,⟨⟨Z87,Z1129,Z2152,Z3351⟩,⟨Z463,Z1384,Z2369,Z3817⟩,⟨(R Z564 u79 79),Z1571,(R (R Z2588 u116 116) u122 122),(R Z3968 u79 79)⟩,⟨Z923,Z1905,(R u121 Z2939 121),Z4052⟩⟩,⟨⟨Z141,(R u85 Z1168 85),Z2215,Z3491⟩,⟨Z483,Z1447,Z2387,Z3902⟩,⟨(R Z639 u5 5),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z3989⟩,⟨Z970,(R u37 Z1960 37),Z3129,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4124,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1040 u116 116),(R u120 (R u100 Z2049 100) 120),Z3231⟩,⟨(R Z270 u5 5),(R u121 Z1268 121),Z2325,Z3632⟩,⟨Z510,(R u32 Z1513 32),Z2416,Z3932⟩,⟨Z723,Z1782,Z2797,Z4015⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4146,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),(R u121 Z2102 121),(R u120 Z3304 120)⟩,⟨(R u1 Z421 1),(R Z1340 u122 122),Z2351,Z3747⟩,⟨Z533,Z1553,(R Z2484 u108 108),Z3952⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1875 37),(R u120 Z2909 120),Z4036⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1133 21),(R (R Z2167 u108 108) u122 122),Z3412⟩,⟨Z470,Z1390,Z2373,Z3824⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1592,(R (R Z2593 u116 116) u122 122),(R Z3973 u79 79)⟩,⟨Z929,(R u37 Z1910 37),(R u121 Z2943 121),Z4057⟩⟩,⟨⟨Z155,(R u32 Z1190 32),(R Z2220 u108 108),Z3517⟩,⟨Z489,(R u21 Z1458 21),Z2391,Z3910⟩,⟨Z654,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z3995⟩,⟨Z989,(R u37 Z1972 37),(R u121 Z3143 121),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1053 21),(R u100 Z2055 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z300,(R u121 Z1280 121),Z2333,Z3645⟩,⟨Z516,Z1518,(R Z2434 u79 79),Z3938⟩,⟨(R (R Z748 u16 16) u143 143),(R u100 Z1798 100),Z2824,Z4020⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4152 u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),Z2117,Z3319⟩,⟨(R u65 Z441 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2358,Z3756⟩,⟨Z542,(R u32 Z1558 32),Z2511,Z3959⟩,⟨Z883,(R u101 Z1889 101),(R u57 Z2925 57),Z4041⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1143 21),Z2188,Z3424⟩,⟨Z474,Z1422,Z2378,Z3867⟩,⟨Z603,(R u32 Z1608 32),Z2613,(R Z3979 u79 79)⟩,⟨Z936,(R u101 Z1933 101),(R u121 Z3038 121),Z4063⟩⟩,⟨⟨Z175,(R Z1205 u56 56),(R u37 Z2278 37),Z3524⟩,⟨Z496,(R u85 Z1488 85),Z2398,Z3918⟩,⟨(R Z669 u69 69),Z1732,Z2753,Z3999⟩,⟨(R u52 Z999 52),(R u101 Z1996 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4134 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u57 Z2067 57),Z3259⟩,⟨Z359,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2341,Z3663⟩,⟨Z520,Z1533,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3942⟩,⟨Z821,(R u100 Z1848 100),(R u120 Z2842 120),Z4025⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4160,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3325⟩,⟨Z455,Z1372,Z2365,Z3800⟩,⟨Z554,(R u32 Z1562 32),(R u52 Z2557 52),(R Z3963 u79 79)⟩,⟨Z901,(R u101 Z1895 101),(R u121 Z2935 121),Z4045⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3446⟩,⟨Z478,(R (R Z1442 u96 96) u124 124),Z2382,Z3895⟩,⟨(R Z615 u108 108),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R u60 (R u52 Z2656 52) 60),Z3983⟩,⟨Z956,(R u101 Z1938 101),(R u57 Z3111 57),Z4083⟩⟩,⟨⟨(R u100 Z180 100),Z1235,(R u101 Z2304 101),Z3550⟩,⟨Z500,Z1500,Z2402,Z3922⟩,⟨(R (R Z693 u16 16) u142 142),(R u100 Z1751 100),(R Z2777 u56 56),(R Z4003 u115 115)⟩,⟨Z1023,Z2020,Z3200,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4119,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1037 u116 116),(R u120 Z2045 120),(R Z3209 u122 122)⟩,⟨(R u100 Z185 100),(R u57 Z1251 57),(R u101 Z2317 101),Z3610⟩,⟨Z505,Z1510,Z2411,Z3929⟩,⟨Z713,Z1758,(R u120 Z2794 120),Z4008⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4141 u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1073 85),(R u121 Z2093 121),(R u120 Z3292 120)⟩,⟨Z404,(R Z1337 u122 122),Z2346,Z3689⟩,⟨Z530,Z1546,Z2477,Z3948⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 (R Z2906 u116 116) 120),Z4032⟩⟩,⟨⟨Z88,(R u21 Z1130 21),Z2161,Z3352⟩,⟨Z465,Z1387,Z2370,Z3820⟩,⟨Z565,Z1572,(R (R Z2589 u116 116) u122 122),(R Z3970 u79 79)⟩,⟨Z924,(R u37 Z1906 37),(R u121 Z2940 121),Z4054⟩⟩,⟨⟨Z146,(R u85 Z1170 85),(R Z2217 u108 108),Z3495⟩,⟨Z484,(R u21 Z1449 21),Z2388,Z3904⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z3990⟩,⟨(R Z984 u115 115),(R u37 Z1961 37),(R u121 Z3132 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4125,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1041 u116 116),(R u100 Z2050 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z291,(R u121 Z1271 121),Z2329,Z3635⟩,⟨Z512,(R u32 Z1514 32),Z2420,(R Z3933 u115 115)⟩,⟨Z743,Z1785,Z2804,Z4016⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4147,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1078 21),(R u121 Z2106 121),(R (R Z3313 u96 96) u124 124)⟩,⟨(R u65 Z434 65),Z1341,Z2353,Z3749⟩,⟨Z534,(R u32 Z1554 32),Z2485,Z3953⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1878 37),(R u120 (R Z2910 u116 116) 120),Z4037⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1140 21),(R Z2168 u122 122),Z3417⟩,⟨Z471,Z1391,Z2374,Z3825⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1597,(R u52 Z2595 52),(R (R Z3974 u79 79) u115 115)⟩,⟨Z930,(R u37 Z1911 37),(R u121 Z2944 121),(R Z4058 u115 115)⟩⟩,⟨⟨Z158,(R u32 Z1193 32),(R Z2221 u108 108),Z3519⟩,⟨Z491,(R u85 Z1475 85),Z2392,(R Z3911 u115 115)⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z3996⟩,⟨Z990,(R u101 Z1985 101),(R u121 Z3144 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4131,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1057 21),(R u120 (R u100 Z2056 100) 120),Z3246⟩,⟨(R Z323 u5 5),Z1288,Z2335,Z3649⟩,⟨Z517,Z1519,Z2435,Z3939⟩,⟨Z814,(R u100 Z1800 100),(R Z2829 u56 56),Z4021⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4153 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),Z2135,Z3321⟩,⟨(R u65 Z443 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2359,Z3757⟩,⟨Z546,(R u32 Z1559 32),(R Z2537 u115 115),Z3960⟩,⟨Z894,(R u101 Z1890 101),(R u57 Z2927 57),Z4042⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1144 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3427⟩,⟨Z475,Z1423,Z2379,Z3868⟩,⟨Z612,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2620 u59 59) u179 179),(R Z3980 u79 79)⟩,⟨Z941,(R u101 Z1934 101),(R u121 Z3041 121),Z4064⟩⟩,⟨⟨(R u100 Z176 100),(R u120 Z1215 120),(R u37 Z2281 37),Z3525⟩,⟨Z497,(R u85 Z1490 85),Z2399,(R Z3919 u79 79)⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1735 u36 36),Z2770,Z4000⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1998 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),(R u57 Z2070 57),Z3260⟩,⟨Z363,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2342,Z3665⟩,⟨Z521,Z1536,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3943⟩,⟨(R (R Z824 u79 79) u96 96),(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2858 u115 115),Z4026⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4161,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),(R (R Z2142 u58 58) u170 170),Z3326⟩,⟨Z459,Z1373,Z2366,Z3810⟩,⟨Z558,(R u32 Z1563 32),Z2560,(R Z3964 u79 79)⟩,⟨Z906,(R u101 Z1896 101),(R u121 Z2936 121),Z4048⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1159 85),(R (R Z2196 u59 59) u171 171),Z3447⟩,⟨Z479,(R (R Z1443 u96 96) u124 124),Z2383,(R Z3897 u79 79)⟩,⟨(R Z616 u108 108),Z1659,(R u60 (R u52 Z2662 52) 60),Z3984⟩,⟨Z959,(R u101 Z1939 101),(R u57 Z3112 57),Z4084⟩⟩,⟨⟨Z181,(R u57 Z1239 57),(R u101 Z2310 101),Z3560⟩,⟨Z501,(R u32 Z1501 32),Z2404,Z3923⟩,⟨Z699,(R u100 Z1752 100),(R u120 Z2790 120),(R Z4004 u115 115)⟩,⟨Z1026,Z2026,Z3204,Z4115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

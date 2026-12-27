import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s2751670 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126455917625396) (lf 57349) (lf 57349)) (lf 88859811084653856798556166) (lf 1630403) (lf 141303419363505)) (node (node (lf 11342585993) (lf 138553766936676) (lf 11342585993) (lf 11342585993)) (lf 1417261) (lf 5436465223) (lf 139104127525053)) (node (lf 99516339626117) (lf 1466419) (lf 53332555702301) (lf 3309867)) (node (lf 1319067) (lf 8254890043) (lf 136904835899561) (lf 92369446043676))) (node (node (node (lf 1089541) (lf 138550679928886) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 954875284410613892) (lf 679987)) (node (lf 9731956871) (lf 15906218125) (lf 101553901350691461298487312) (lf 17249050865)) (node (lf 12282159239) (lf 33538661720085) (lf 53332555735073) (lf 3244363)) (node (lf 1297089471455658000) (lf 33539064504349) (lf 1941613) (lf 12080021539))) (node (node (node (lf 13221798021) (lf 16644595832) (lf 13221798021) (lf 13221798021)) (lf 128104447402121) (lf 4765294601) (lf 2023655)) (node (lf 1812127763) (lf 11745419407) (lf 50583239802948) (lf 3293449)) (node (lf 972878685320429716) (lf 1499191) (lf 55531914428452) (lf 3195245)) (node (lf 55528357437477) (lf 139100905971885) (lf 139104127590605) (lf 15435874339))) (node (node (node (lf 13355901063) (lf 1925206) (lf 13355901063) (lf 13355901063)) (lf 368675) (lf 7315529805) (lf 8255135803)) (node (lf 10182836931262867980292) (lf 7583703081) (lf 16711885013) (lf 3244321)) (node (lf 51131384602653) (lf 9076653869361651826838) (lf 60480052314150) (lf 92368640737296)) (node (lf 125906229502117) (lf 1564847) (lf 16040911023) (lf 11274993704)))) (node (node (node (node (lf 286739) (lf 136351522422836) (lf 286739) (lf 286739)) (lf 127005338443943) (lf 5704884293) (lf 141303419314353)) (node (node (lf 9887797121271134814221) (lf 136354877866086) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4094009381) (lf 6510223439) (lf 1139548160517701820)) (node (lf 7822230220957683957892) (lf 3959873587) (lf 68725718556701) (lf 3211583)) (node (lf 1269911) (lf 12819341499) (lf 1117020816129425576) (lf 116558702215196))) (node (node (node (lf 2483200005) (lf 1597526) (lf 2483200005) (lf 2483200005)) (lf 26391030841380) (lf 6912860231) (lf 2023635)) (node (lf 1187857) (lf 4228259887) (lf 16107839632) (lf 3162371)) (node (lf 12416376969) (lf 270245118056103956) (lf 53332488618016) (lf 3178833)) (node (lf 10805813393) (lf 4094074909) (lf 68727060930637) (lf 548899))) (node (node (node (lf 2617319431) (lf 14227865684) (lf 2617319431) (lf 2617319431)) (lf 128104447385737) (lf 4698177544) (lf 136905775456441)) (node (lf 14161207443) (lf 16040452239) (lf 121510599237843) (lf 3178773)) (node (lf 1269787) (lf 34638307581975) (lf 128108474179749) (lf 3244399)) (node (lf 55528894341157) (lf 1135011022429913260) (lf 8855504637150434525356) (lf 1335403))) (node (node (node (lf 1140924423) (lf 15301640288) (lf 1140924423) (lf 1140924423)) (lf 483363) (lf 3984911095072614285324) (lf 2056379)) (node (lf 10537312403) (lf 97318524493969) (lf 549489738181656602) (lf 3227941)) (node (lf 86322065875085) (lf 136901614297269) (lf 9076870068535266394278) (lf 116557896908816)) (node (lf 8412526040113757855906) (lf 4094042145) (lf 62129856946225) (lf 11275165736)))) (node (node (node (node (lf 1335429) (lf 12214517814) (lf 1335429) (lf 1335429)) (lf 100617059360903) (lf 6778560517) (lf 9445818464107209818288)) (node (node (lf 95118293082253) (lf 16643981419) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 6510223437) (lf 2105583)) (node (lf 1252030384766599174) (lf 12148170899) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 1564823) (lf 16845889723) (lf 893035) (lf 126454307012636))) (node (node (node (lf 9463472261) (lf 15302418532) (lf 9463472261) (lf 9463472261)) (lf 97318121824421) (lf 6912794631) (lf 2056371)) (node (lf 7674566190327676371080) (lf 7449468967) (lf 5704933395) (lf 3227907)) (node (lf 14563942549) (lf 99517816152213) (lf 15504023779) (lf 3277149)) (node (lf 417827) (lf 8389107741) (lf 110016382146554406048989228) (lf 14227767331))) (node (node (node (lf 4765048839) (lf 15772319828) (lf 4765048839) (lf 4765048839)) (lf 128105521160329) (lf 745551) (lf 1153058410315186392)) (node (lf 1220629) (lf 62125695688745) (lf 990910679573217428) (lf 3326229)) (node (lf 102814874558611) (lf 34088551759894) (lf 1044961022799544484) (lf 3252619)) (node (lf 88255274414894044026257412) (lf 4228309039) (lf 62129856897071) (lf 16644333688))) (node (node (node (lf 2751602697) (lf 16107044960) (lf 2751602697) (lf 2751602697)) (lf 1532077) (lf 14027432077) (lf 68726792364093)) (node (lf 117108525670547) (lf 132503030833321) (lf 53332555816989) (lf 3211559)) (node (lf 103914654638221) (lf 12416622761) (lf 132506789404901) (lf 126453501706256)) (node (lf 30239724216359) (lf 4161142816) (lf 62129789829168) (lf 138549740404776)))) (node (node (node (node (lf 1597575) (lf 12214689846) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 125908377247941) (lf 1007699)) (node (node (lf 112710479093893) (lf 136355548954736) (lf 112710479093893) (lf 112710479093893)) (lf 11611185293) (lf 7584096337) (lf 16846282943)) (node (lf 1237127) (lf 6863008549520194945170) (lf 139103053652125) (lf 3342661)) (node (lf 2214830097) (lf 1548349) (lf 1941739) (lf 136349911810076))) (node (node (node (lf 11074117765) (lf 1925315) (lf 11074117765) (lf 11074117765)) (lf 101716705222823) (lf 15436669122) (lf 1126035161941164210)) (node (lf 7674638256168252833928) (lf 11879702695) (lf 116562394103954) (lf 3318163)) (node (lf 14564139169) (lf 846777897163571348) (lf 55531981545509) (lf 3228003)) (node (lf 1466531) (lf 103916399665309) (lf 132507057823949) (lf 786467))) (node (node (node (lf 13355786375) (lf 786518) (lf 13355786375) (lf 13355786375)) (lf 8560118005452542083208) (lf 15705145538) (lf 1153058409375531192)) (node (lf 29139004465157) (lf 62125695672361) (lf 5839142982) (lf 3326231)) (node (lf 51129505521691) (lf 7010591510958326464662) (lf 61029808136231) (lf 3342715)) (node (lf 99517145063557) (lf 1564859) (lf 13503516619794991923246) (lf 100066832859176))) (node (node (node (lf 11342520455) (lf 15301697636) (lf 11342520455) (lf 11342520455)) (lf 1925295) (lf 15906611405) (lf 68726725247036)) (node (lf 14295474325) (lf 1080961229026328744) (lf 53332555767885) (lf 3162411)) (node (lf 8117288054694580748428) (lf 1116994424628740264) (lf 132506789404841) (lf 136349106503696)) (node (lf 56627600613383) (lf 581699) (lf 141303419363565) (lf 116560312827956))))) (node (node (node (node (node (lf 155653) (lf 12080472116) (lf 155653) (lf 155653)) (lf 88859811120685952352403462) (lf 1728707) (lf 141303419347177)) (node (node (lf 756683911430455428) (lf 15435915366) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288703013) (lf 7449747535) (lf 1153060609606910172)) (node (lf 117108525670533) (lf 3691421747) (lf 68725987057693) (lf 3326251)) (node (lf 1319063) (lf 4228341811) (lf 136905372803241) (lf 98966515908636))) (node (node (node (lf 1409359877) (lf 14227767363) (lf 1409359877) (lf 1409359877)) (lf 22542605918217) (lf 1026932878448541828) (lf 67076786634802)) (node (lf 11745239183) (lf 8707709976289488437388) (lf 132505178579089) (lf 17249018097)) (node (lf 10805764245) (lf 32988906012708) (lf 6510313552) (lf 3260747)) (node (lf 1319069) (lf 68723570860085) (lf 68727060930661) (lf 12080930868))) (node (node (node (lf 7231862348606289805445) (lf 16912449603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222821) (lf 5436399625) (lf 2023607)) (node (lf 3422740499) (lf 16040452263) (lf 50583239802900) (lf 3178765)) (node (lf 972878684649324680) (lf 34638307680295) (lf 59380406452260) (lf 3309933)) (node (lf 29139809902597) (lf 139100905971869) (lf 139104127590573) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 16107044950) (lf 13356032135) (lf 13356032135)) (lf 483373) (lf 6241755205) (lf 13946297033705294348346)) (node (lf 10182981046450943836164) (lf 62125695639569) (lf 16644776148) (lf 3293473)) (node (lf 51131384569877) (lf 9076653868811560468630) (lf 131407277777095) (lf 98965710602256)) (node (lf 125905692565637) (lf 4228358193) (lf 1080995317913796782) (lf 11275075624)))) (node (node (node (node (lf 9518817198302440767492) (lf 138550545711156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707719) (lf 6778626117) (lf 9445818464107210014928)) (node (node (lf 86321394720901) (lf 138553901154406) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 7583965263) (lf 1153060608667254972)) (node (lf 1237015) (lf 3691405331) (lf 68725718491165) (lf 3277119)) (node (lf 1269903) (lf 12685107379) (lf 1117024664621465768) (lf 10469687324))) (node (node (node (lf 4630683653) (lf 786499) (lf 4630683653) (lf 4630683653)) (lf 22542538801160) (lf 5302181895) (lf 2023603)) (node (lf 2951695242168969035784) (lf 7449485359) (lf 1728595) (lf 3187075)) (node (lf 14563860617) (lf 32988905898004) (lf 1859683) (lf 3293521)) (node (lf 1335331) (lf 8389107765) (lf 68727060930605) (lf 1597475))) (node (node (node (lf 4764803079) (lf 125358553464916) (lf 4764803079) (lf 4764803079)) (lf 101716705222793) (lf 5369282568) (lf 141303956185305)) (node (lf 12013756563) (lf 8781505959783715618958) (lf 117112149942421) (lf 3227925)) (node (lf 1270064574820999186) (lf 34088551858214) (lf 130307497435301) (lf 3285391)) (node (lf 55528894275589) (lf 1135011022429847708) (lf 9298240007368015970476) (lf 1925283))) (node (node (node (lf 2751537159) (lf 15435874400) (lf 2751537159) (lf 2751537159)) (lf 10994736881380318609442) (lf 14027432133) (lf 2072701)) (node (lf 12147925139) (lf 132503030849705) (lf 1810525) (lf 3309861)) (node (lf 103914386186389) (lf 12416639145) (lf 9076843046387410583718) (lf 9664380944)) (node (lf 8412490009117514285188) (lf 4161241136) (lf 62129856716849) (lf 15771959336)))) (node (node (node (node (lf 1597573) (lf 12214599734) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 55531042086981) (lf 9445818464106941382832)) (node (node (lf 112710479126669) (lf 16644923512) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 7583965261) (lf 17248936127)) (node (lf 1252047976952643590) (lf 12550856883) (lf 139103053717709) (lf 3178821)) (node (lf 1564815) (lf 12550824091) (lf 909419) (lf 10469859356))) (node (node (node (lf 10000343173) (lf 15436636262) (lf 10000343173) (lf 10000343173)) (lf 101716168335525) (lf 56630687948871) (lf 1859795)) (node (lf 7674638247921714299016) (lf 4228243471) (lf 6107619411) (lf 3252619)) (node (lf 12416360585) (lf 103916265447589) (lf 8634112179769926238370) (lf 3342685)) (node (lf 811043) (lf 33538661785629) (lf 110016824881924623630434348) (lf 14228414548))) (node (node (node (lf 9597689991) (lf 131955623329876) (lf 9597689991) (lf 9597689991)) (lf 6789194545579406164104) (lf 12175328519692063703106) (lf 1153058410315186360)) (node (lf 29139004465171) (lf 3288719377) (lf 972894631594852500) (lf 3211543)) (node (lf 12550627475) (lf 105015777091751) (lf 1062975421309026468) (lf 3187075)) (node (lf 99517413531813) (lf 1432179320012849198) (lf 13503521126143666995278) (lf 16912449571))) (node (node (node (lf 9740061023700435124228) (lf 16643981408) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1925293) (lf 14832738501) (lf 68727664902236)) (node (lf 117110136283283) (lf 132503030833297) (lf 68725718605909) (lf 3227943)) (node (lf 121508719763613) (lf 136901614280873) (lf 136904835916005) (lf 9664552976)) (node (lf 56628003282983) (lf 4026925088) (lf 62129789599792) (lf 100067638165556)))) (node (node (node (node (lf 1335443) (lf 15772074038) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 117111747289221) (lf 1007667)) (node (node (lf 918828891648401540) (lf 138554572243056) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218149) (lf 6510223377) (lf 1958079)) (node (lf 1499287) (lf 1482805) (lf 138553297895628) (lf 3211591)) (node (lf 53328528777233) (lf 4094124085) (lf 1958123) (lf 138548935098396))) (node (node (node (lf 13221601413) (lf 16107044931) (lf 13221601413) (lf 13221601413)) (lf 128104984289447) (lf 13356253318) (lf 2040055)) (node (lf 1204243) (lf 12819243183) (lf 1744981) (lf 3326211)) (node (lf 14564139145) (lf 828761849185206420) (lf 59930162274341) (lf 3309923)) (node (lf 1859747) (lf 139100906021045) (lf 132507057823917) (lf 1335392))) (node (node (node (lf 11208351879) (lf 15301640278) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 1679437) (lf 2056315)) (node (lf 46731190509573) (lf 3288702993) (lf 5839142934) (lf 3162395)) (node (lf 33537051025429) (lf 9076653869361651925158) (lf 60480052543558) (lf 85771570872336)) (node (lf 125906229469349) (lf 12819292335) (lf 16175194343) (lf 11274838056))) (node (node (node (lf 9731907717) (lf 15772450916) (lf 9731907717) (lf 9731907717)) (lf 1532067) (lf 14832738445) (lf 141304224768237)) (node (lf 12147925125) (lf 1080961229026328720) (lf 68725987057749) (lf 3195179)) (node (lf 8117414157133615939732) (lf 1531963) (lf 136904835915945) (lf 138548129792016)) (node (lf 56628540203047) (lf 680003) (lf 132507192107217) (lf 12080300084))))) (node (node (node (node (node (lf 155655) (lf 15772057652) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 1859779) (lf 141303419347121)) (node (node (lf 1155085) (lf 15772467302) (lf 1155085) (lf 1155085)) (lf 4094042157) (lf 7449731143) (lf 1153060609606910140)) (node (lf 117110136348821) (lf 3959857203) (lf 68725718556749) (lf 3211569)) (node (lf 1564833) (lf 8254906427) (lf 1117024664621465828) (lf 100066027552796))) (node (node (node (lf 2483101701) (lf 14228676692) (lf 2483101701) (lf 2483101701)) (lf 26940786663433) (lf 1630279) (lf 2056439)) (node (lf 11745222791) (lf 1433647) (lf 16107839692) (lf 141304224751857)) (node (lf 14563860629) (lf 32988906012692) (lf 6510313504) (lf 3293515)) (node (lf 10805813393) (lf 68723570860061) (lf 62129722662989) (lf 12214255651))) (node (node (node (lf 1105927) (lf 16913031292) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 5436383241) (lf 16577781943)) (node (lf 10134659219) (lf 12819226767) (lf 46734747664404) (lf 3293453)) (node (lf 972878685320429704) (lf 34638307680279) (lf 130307766132933) (lf 3342701)) (node (lf 55528894308389) (lf 139100905906333) (lf 130307497500845) (lf 876579))) (node (node (node (lf 7305658333200028598407) (lf 16643981398) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 876589) (lf 7315497029) (lf 2072827)) (node (lf 10182981059645553156114) (lf 7583703057) (lf 6241869907) (lf 3178789)) (node (lf 51131384569869) (lf 101717107974313) (lf 131407277777063) (lf 100065222246416)) (node (lf 125906229436549) (lf 4228358177) (lf 1974385) (lf 125355600674856)))) (node (node (node (node (lf 1106053) (lf 13087719478) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 6778691653) (lf 9445818464107210014896)) (node (node (lf 95117487743109) (lf 16107044971) (lf 95117487743109) (lf 95117487743109)) (lf 7315365933) (lf 62128917192783) (lf 17249034479)) (node (lf 47832446984211) (lf 12282405043) (lf 105180088500219139439820828) (lf 3309887)) (node (lf 1564827) (lf 12685107355) (lf 1117024664621449384) (lf 10469769244))) (node (node (node (lf 4630814725) (lf 1597536) (lf 4630814725) (lf 4630814725)) (lf 26391030841352) (lf 6912925767) (lf 2056419)) (node (lf 97316510998665) (lf 4228243495) (lf 5839167571) (lf 3195139)) (node (lf 14564139159) (lf 101716973740197) (lf 6913040483) (lf 3178845)) (node (lf 303139) (lf 4094009373) (lf 68726792429645) (lf 1335363))) (node (node (node (lf 2617434119) (lf 126458065109076) (lf 2617434119) (lf 2617434119)) (lf 128105521225897) (lf 5369266184) (lf 141303956185273)) (node (lf 14161240211) (lf 1450033) (lf 121510599237829) (lf 3277077)) (node (lf 10537361555) (lf 34088551858198) (lf 1062977070778040516) (lf 3309935)) (node (lf 88253503491431971867082756) (lf 1564735) (lf 1957999) (lf 16107044899))) (node (node (node (lf 1140924421) (lf 876640) (lf 1140924421) (lf 1140924421)) (lf 1433773) (lf 14832771277) (lf 68727732019293)) (node (lf 14295408787) (lf 132503030849681) (lf 53332555817045) (lf 3326245)) (node (lf 103914386186381) (lf 136901614297257) (lf 9076870068535266164902) (lf 9664462864)) (node (lf 8412526040113556504708) (lf 4161241120) (lf 62129722499121) (lf 131952670539816)))) (node (node (node (node (lf 1204359) (lf 125356540198966) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 55531042021381) (lf 9445818463007429755056)) (node (node (lf 112711552868493) (lf 16912449643) (lf 112711552868493) (lf 112711552868493)) (lf 15906250925) (lf 62128917192781) (lf 2105535)) (node (lf 1237139) (lf 12282388627) (lf 121510330736797) (lf 3227973)) (node (lf 855771900466610318) (lf 16845856923) (lf 876643) (lf 15771861020))) (node (node (node (lf 11074084997) (lf 1925187) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 56630687883271) (lf 1859763)) (node (lf 7674638256168252850316) (lf 7449600047) (lf 5839151123) (lf 3260675)) (node (lf 14563844233) (lf 101716973625493) (lf 1876069) (lf 3318163)) (node (lf 1351843) (lf 68723570810925) (lf 110016824868412175078228012) (lf 704547))) (node (node (node (lf 10134560903) (lf 136353669906516) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123428) (lf 1679555) (lf 1153058410315055288)) (node (lf 46731190509587) (lf 7583703087) (lf 990909030104334484) (lf 3277079)) (node (lf 102265051635858) (lf 101717107859607) (lf 1062977070777794724) (lf 3219847)) (node (lf 95119098552453) (lf 12819325111) (lf 13503521126143666995246) (lf 16912769148))) (node (node (node (lf 9731907719) (lf 16912449632) (lf 9731907719) (lf 9731907719)) (lf 1433763) (lf 15906480325) (lf 68727664902204)) (node (lf 10537312389) (lf 132503030800529) (lf 51133398294557) (lf 3309863)) (node (lf 121508719730829) (lf 16711622837) (lf 128108608659625) (lf 15771762704)) (node (lf 30239321546759) (lf 1597507) (lf 62129655382064) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 131953610063926) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 125907840311429) (lf 811091)) (node (node (lf 918828892453707908) (lf 138555109113976) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992653) (lf 7583965201) (lf 1153058960071049406)) (node (lf 12282159239) (lf 33538661834789) (lf 121510263619740) (lf 3162443)) (node (lf 6509830173) (lf 4094124061) (lf 1925347) (lf 11274616867))) (node (node (node (lf 11074183301) (lf 16107724912) (lf 11074183301) (lf 11074183301)) (lf 101716168335497) (lf 126457193447558) (lf 16712130791)) (node (lf 1543675923) (lf 16040468655) (lf 51132995624981) (lf 3350935)) (node (lf 828750302433935496) (lf 846776247694688404) (lf 59380406698052) (lf 3342691)) (node (lf 1351717) (lf 139100906021021) (lf 139104396091597) (lf 15301640227))) (node (node (node (lf 13355835527) (lf 15435874390) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034107016) (lf 5436448837) (lf 8389615707)) (node (lf 46732801187861) (lf 7583703085) (lf 47834259308566) (lf 3178785)) (node (lf 33537319477269) (lf 9076653869361651925142) (lf 60480052543526) (lf 9663963152)) (node (lf 125905424130181) (lf 12819292335) (lf 132507192058031) (lf 13087604776))) (node (node (node (lf 92918464454789) (lf 131956697071716) (lf 92918464454789) (lf 92918464454789)) (lf 1925307) (lf 15906480269) (lf 141304224653501)) (node (lf 14295408773) (lf 1080961229026295952) (lf 53332555767837) (lf 3244331)) (node (lf 8117414157133615939724) (lf 4228358203) (lf 136905372803301) (lf 10469269532)) (node (lf 56628540137479) (lf 811075) (lf 132507192107185) (lf 12080382004))))) (node (node (node (node (node (lf 286727) (lf 131953475846196) (lf 286727) (lf 286727)) (lf 96218610196615) (lf 1613893) (lf 141303419314385)) (node (node (lf 9887652997286160605188) (lf 131956831289446) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 7315267629) (lf 1712209) (lf 1153060609606779068)) (node (lf 117110136283269) (lf 3557187603) (lf 51132995575837) (lf 3244337)) (node (lf 10403111055) (lf 4501284810151336230938) (lf 1080992019110461608) (lf 13087506460))) (node (node (node (lf 4630585349) (lf 704579) (lf 4630585349) (lf 4630585349)) (lf 216195324652584968) (lf 5839118407) (lf 2023651)) (node (lf 95667176464518) (lf 3288719399) (lf 14027423888) (lf 141304157634800)) (node (lf 14563942551) (lf 29140413874196) (lf 6510215200) (lf 3342667)) (node (lf 1319057) (lf 4094074925) (lf 62129722662957) (lf 12215148598))) (node (node (node (lf 1543577607) (lf 14227783764) (lf 1543577607) (lf 1543577607)) (lf 128104984289445) (lf 5369282628) (lf 2039929)) (node (lf 14161191059) (lf 16040583343) (lf 50583239688212) (lf 3211535)) (node (lf 972878685320413320) (lf 30239992635415) (lf 130307766132901) (lf 3211631)) (node (lf 55528088969221) (lf 851282596235411612) (lf 139104127393965) (lf 1925155))) (node (node (node (lf 1122313) (lf 16912449622) (lf 1122313) (lf 1122313)) (lf 876591) (lf 7315628109) (lf 16980598971)) (node (lf 10182981059645083369476) (lf 91882494582086001678942224) (lf 8255152219) (lf 3195173)) (node (lf 3394471143134332092428) (lf 12416639157) (lf 9076870068535266394310) (lf 13087408144)) (node (lf 6641602578041397330052) (lf 4228259873) (lf 62129856946257) (lf 126455112319016)))) (node (node (node (node (lf 1204357) (lf 116560447045686) (lf 1204357) (lf 1204357)) (lf 127004935774343) (lf 5704818693) (lf 8892402629997261095088)) (node (node (lf 112709673787525) (lf 16108052592) (lf 112709673787525) (lf 112709673787525)) (lf 11879686309) (lf 53331750412305) (lf 17249001711)) (node (lf 47832446984199) (lf 12550840499) (lf 105181121531399715726917660) (lf 3326271)) (node (lf 1237135) (lf 16845873339) (lf 1925227) (lf 125354795368476))) (node (node (node (lf 2508919334607006007301) (lf 15301640259) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 26391030824968) (lf 5839052807) (lf 2056403)) (node (lf 6493974569610265067656) (lf 3154436111) (lf 6107603027) (lf 3219847)) (node (lf 12416458901) (lf 103915996995749) (lf 106993846205060452603936802) (lf 3195229)) (node (lf 319523) (lf 8389107757) (lf 68726792429613) (lf 1597603))) (node (node (node (lf 4764917767) (lf 14227955796) (lf 4764917767) (lf 4764917767)) (lf 128104984289417) (lf 647245) (lf 141303956054201)) (node (lf 7748434236364146507923) (lf 3288719401) (lf 990910679573217476) (lf 3293461)) (node (lf 12550643867) (lf 30239925518358) (lf 1062977070778040484) (lf 3342703)) (node (lf 88255274378863047984037892) (lf 4228341815) (lf 62129856897103) (lf 16107462768))) (node (node (node (lf 2751537157) (lf 1925216) (lf 2751537157) (lf 2751537157)) (lf 1417379) (lf 15906513101) (lf 68727732019261)) (node (lf 99516339626131) (lf 97318390276241) (lf 68725987057755) (lf 3162407)) (node (lf 121508719730843) (lf 16711622839) (lf 9076870067985174806694) (lf 125353990062096)) (node (lf 1368103) (lf 34088887386144) (lf 62129789829200) (lf 136350717116456)))) (node (node (node (node (lf 1335431) (lf 126456051843126) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 97926681115943859833552900) (lf 1007715)) (node (node (lf 95118293049477) (lf 16913358972) (lf 95118293049477) (lf 95118293049477)) (lf 12684992677) (lf 53331750395921) (lf 2056431)) (node (lf 12282159251) (lf 12550824083) (lf 139103053717661) (lf 3293509)) (node (lf 1318945) (lf 9224227824150620029082) (lf 1007723) (lf 131951865233436))) (node (node (node (lf 13221568645) (lf 1597547) (lf 13221568645) (lf 13221568645)) (lf 128104447402149) (lf 98531217821735768159698950) (lf 1728691)) (node (lf 7674638256168252850312) (lf 4058562945784431820814) (lf 14295916691) (lf 3293443)) (node (lf 14563942537) (lf 846777897163571364) (lf 59930162520101) (lf 3162467)) (node (lf 1368227) (lf 68723570810909) (lf 139104396091621) (lf 1335382))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (lf 8560081976655523119240) (lf 1925325) (lf 1121531562716496056)) (node (lf 46732801122323) (lf 3288703017) (lf 990910679573102740) (lf 3293463)) (node (lf 1286173) (lf 105015642841255) (lf 1892455) (lf 3309947)) (node (lf 125905692598437) (lf 12819325111) (lf 13503521126143666798638) (lf 98967321215016))) (node (node (node (lf 92918464454791) (lf 126459138850916) (lf 92918464454791) (lf 92918464454791)) (lf 1532079) (lf 13758931085) (lf 68727664771132)) (node (lf 12147990677) (lf 797232803100295312) (lf 68725718605853) (lf 3326247)) (node (lf 6936696433977169445004) (lf 16711622825) (lf 136905372803303) (lf 131951059927056)) (node (lf 56628540153895) (lf 565315) (lf 132507192107241) (lf 13087703092)))) (node (node (node (node (lf 873787397950718084) (lf 136351656640566) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 125908377182341) (lf 811059)) (node (lf 1215997189231337478) (lf 15906349229) (lf 62128917192721) (lf 17249050873)) (node (lf 12282159251) (lf 29140480991253) (lf 138553297830044) (lf 3195211)) (node (lf 6509830161) (lf 8389107771) (lf 2056427) (lf 11275624488))) (node (node (node (lf 13221666949) (lf 16643981379) (lf 13221666949) (lf 13221666949)) (lf 128105521160359) (lf 5436399685) (lf 16712130743)) (node (lf 5570207763) (lf 12819226791) (lf 51132995510293) (lf 3211529)) (node (lf 972865490509791368) (lf 846777897163456660) (lf 59380406698020) (lf 3178861)) (node (lf 29140078370853) (lf 103915996946589) (lf 139104396091565) (lf 15302156388))) (node (node (node (lf 11208417415) (lf 876630) (lf 11208417415) (lf 11208417415)) (lf 385069) (lf 6241787981) (lf 8389615675)) (node (lf 46732801122309) (lf 3288670225) (lf 5839044630) (lf 3211553)) (node (lf 51129505521685) (lf 9076626847213796245654) (lf 56631426072614) (lf 10939924496)) (node (lf 99517413499013) (lf 1564855) (lf 16175194287) (lf 116559507521576))) (node (node (node (lf 11342520453) (lf 136354743648356) (lf 11342520453) (lf 11342520453)) (lf 1053944579064430754) (lf 8707854109071898083468) (lf 141304224522429)) (node (lf 14295670933) (lf 1080961228892078224) (lf 68725987057741) (lf 3260715)) (node (lf 8117414157133615890572) (lf 4094124083) (lf 132506789388457) (lf 10940022812)) (node (lf 88858040197222780681601030) (lf 1614019) (lf 132507192074417) (lf 125356405981236))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1362331c5970cc5 0x10cc26c489f885a 0x1a2428b87989143 0xd82451c3990752) (w 0xcfa1acc3590c56 0xd8608081df077e 0xcfa452c30d06b9 0x136a453c10103b2)) (q (w 0x3dc0f348a9895a 0xa640bb48ab81ea 0x186426048ad852e 0x10342a148af8ce6) (w 0x11dc04d48b18b46 0x22d621684489167 0x22de2af861f069d 0x15a245cc42d09bd))) (q (q (w 0x136a45dc62b0c6a 0x18bc26848bd8c42 0xc0c1a648bf8d06 0x230e33286829183) (w 0x5da462c4ad0985 0x7a463c14d01de 0x552464c1150232 0x230a465c3150626)) (q (w 0x202440588cd8d3e 0x23463128682919f 0x1342469c52d0ab5 0x12b426c48d581fe) (w 0x23662ef82ca91af 0x1c7a46dc5b71185 0x199434348dd8eaa 0xdc41ba87ee91bf)))) (q (q (q (w 0x238e34f865091c3 0x652472c3df06b1 0x18742a048e787be 0x190c1ef835c91d3) (w 0x1f5c1bb880891d7 0x199434248e191c2 0x76c43d827e91db 0x442477c1b503a6)) (q (w 0x68c0ca48f18da6 0x1e0c07f878891e7 0x23de315833891eb 0x4f2369c6d30225) (w 0xabc1a548f98346 0x11f434442af8566 0x23ee18183268567 0x23f627585a10d11))) (q (q (w 0x1f5a47fc30507a5 0x3fc407490181fe 0x3fc42a49038fe6 0x16dc34549059012) (w 0x1ae635c86d6920f 0xd2a36bc6310d09 0x3fc429490983de 0x1cd4392490b900e)) (q (w 0x243613584530e02 0xce2487c20b06bd 0xcfa488c0f30622 0x1af4381491383a6) (w 0x190c1ae470384d6 0x245e1058358922b 0x150248cc31506b9 0xf0c343491b8c3e))))) (q (q (q (q (w 0x247e333827e923b 0x24863f083710ff5 0x1fe2491c1a3027d 0x23d647a80f701f2) (w 0x1fca492c51709a1 0x1f62493c7d706d6 0x249e493837106ce 0x24a63c0836b0f09)) (q (w 0x9fa36cc6bd0db1 0x210400f492b851e 0xdac40c48418fa2 0xddc40f492d8fd2) (w 0x16f4345492f86d6 0x12b426249318a32 0x145c332891c9267 0x24de1e18338926b))) (q (q (w 0x135249cc3d704fd 0x1a7c329493b8c6e 0x96249fc63b127b 0x1a2a4a0c1b5036e) (w 0x18dc1af49438b42 0x13ac34349458c52 0x2526321835e928f 0x9aa4a5c6210989)) (q (w 0x20a446447018e02 0x1ecc464494d8f6e 0xc3449b48c9904a 0x253e2d18678926f) (w 0xfca4a8c3030649 0xdd43fc4953832e 0xdbc1ba87f292ab 0x25660e2832292af)))) (q (q (q (w 0x172a4adc0f5028d 0x23743a3495d88ea 0x6f411448dd88a6 0x25863a886b092bf) (w 0x172a4b1c00b0dfa 0x25962a685510536 0x172c14a829b04b9 0x25a61e0827e92cf)) (q (w 0x13524b5c5a10be9 0xeec4b4496d89d6 0x2c4b0872092d3 0xb4115496188a6) (w 0x1ab435788f092df 0x107c4b246af8016 0x25ce181832292e3 0x14fa4bac7510e41))) (q (q (w 0xc3419d49778c2e 0x25ee2e0854e92f3 0xd2a4bec3990671 0xf1413f497f8606) (w 0x7142a04981877a 0x1aee35e86ba9307 0x257235ec311019d 0x9742a882950c0a)) (q (w 0x18161b981db0a9e 0x13044aec61d0a79 0xf5414b827e930b 0xc34452833b0672) (w 0x261e189863887ab 0x8a24c4c0ef126d 0xc4c13f498b838a 0x263e0808936931b)))))) (q (q (q (q (q (w 0x264627e80dd0985 0x14a24c9c3ab0649 0xa5430549958932 0xf7c34e460b8c26) (w 0xae411c8218932f 0x266e334827e9333 0x8b24cec3ab07e5 0x1264225499f85c2)) (q (w 0x268e2d586749343 0xb341f949a58756 0x26a624f8526934f 0x13024d5c40d098d) (w 0x1ac400549ad881a 0x10343ff46b18d66 0x26be20688148d67 0x6dc109898d06b9))) (q (q (w 0x26ce18683369363 0x9aa4dac20904fd 0xda44bc496392c6 0x26e624d8528936f) (w 0x111a4ddc3170c71 0x1bf413549bd8932 0x26fe30b853c8dfb 0x9fa390c72108a5)) (q (w 0x19da4e0c3bf0772 0x271626089c38c32 0x226a4e3c40d088d 0x271a4e4c69f0d46) (w 0xa5c0f449cb8932 0xb844c549cd8666 0x274601e8338939f 0x26524e9c2970671)))) (q (q (q (w 0x32c18c49d589fa 0x275e0c580ae8197 0x26ca4ecc08b02fd 0x53c1cb49db86d2) (w 0x277e25280b893bb 0x13024f0c5c30a9d 0x1aa400549e389f2 0x13f426146a98d56)) (q (w 0x14924f2c79b0d57 0x42c26f49e789fa 0x266e2cf899a93d3 0x13024f5c4fb0a49) (w 0x199434e49ed880e 0x26660db899893df 0x10ea4f8c4fd0f09 0xc0c1a7443b8802))) (q (q (w 0x27d6310834e93e7 0x13724fbc41f0aa1 0xeac33a49f98c42 0x27f60e2822a93f7) (w 0x10ea4ffc14d02f5 0x24405a4a0180c6 0x281630d86769407 0x1d4c36d4a07864a)) (q (w 0x282617980b48db7 0x18e2505c41f09ad 0x33a506c4b7062a 0x28460788a0f829a) (w 0x2bc05b80930949 0x65c2934a138352 0x285e0ce89d4942b 0x286606e84fd1189))))) (q (q (q (q (w 0x4f250dc06b1341 0x1ec0584a1d8236 0x28862708656943f 0x2dc05784710949) (w 0x28964d487649447 0xfca513c14d0329 0x68c0a04a2985c2 0x28b606e83249457)) (q (w 0x6742924a2f876e 0x2882519c5031463 0xe4c31c4a3586ee 0xb7c1f94395872a) (w 0x28e608584dc946f 0x42c51dc0670279 0x28fe0458a1e947b 0x2682520c38d0791))) (q (q (w 0xb040534a4380ce 0x291e17283ee948b 0x1362524c4fb1329 0xdd432b4a4b8c32) (w 0x293e0cf8528949b 0xa5c1e54a51893e 0x674281899494a7 0x295e2d0867894ab)) (q (w 0xd7252cc3770ca5 0xdbc3294a5b8236 0x297e270865094bb 0x194a530c63d0ca1) (w 0x11d42a74a6386d2 0x299e20384d694cb 0x17d2534c5a10be1 0x14244d64a6b893a)))) (q (q (q (w 0x296e1b78a5a94db 0xc9c537c61f0a7d 0x29ce28488c494e3 0x11bc3064a7581ba) (w 0x65c05c4a778c26 0x29ee24e844a94f3 0x130a53ec0a3016d 0x14c42b54a7f8a12)) (q (w 0x5fa540c63d0ae6 0x178413f4a838122 0xc344e889da950b 0x2a1e203855293a3) (w 0xcda544c52d0ab9 0x2a2e138830f03d6 0x2a36030806306bd 0x5fa547c1bd067d))) (q (q (w 0x18742af4a918532 0x2a5629885689527 0x25141ae82bf0435 0x7dc2b049458c6e) (w 0x51c01a833a952f 0x16843424a9981f6 0x2a7635984c49537 0x168c33a4a9f895a)) (q (w 0x2a8e212856e9543 0x502552c5a30a85 0x1342553c1450066 0x15cc32b4aa981fa) (w 0xe245294aab8c7a 0xcfa529c33b0672 0x12742264aad81ee 0x2a6c2a14aaf80e2))))))) (q (q (q (q (q (q (w 0xcfc19c81bd0c62 0x2ace109835a9563 0x150255aca9309b9 0xd419f4ab7880e) (w 0x34454740338066 0x2aee0a7817a9573 0x217255ec5b70d09 0x218a55fc84d095a)) (q (w 0x10b426e4ac1885a 0x24ae15d892a9587 0x34407b8a7f0f31 0x2b1e02c856a958b) (w 0x1a72564c0ff09a5 0x19042b78acb8c5a 0x2b3e31a8336959b 0xcea568c4070899))) (q (q (w 0x1aec0054ad38c6a 0x2b5632085688d77 0x113256bc2950aa5 0x85c1af4ad980e2) (w 0x2b76216856095b7 0xf2a49cc3dd1271 0x79419d4adf84ee 0xf342e6869c95c3)) (q (w 0x1a74161835a95c7 0x2b96321866507ba 0xc3445282bf06bd 0x2ba632288a495cf) (w 0x2a3a4e9c9d30675 0xb7c3bb4a8f8732 0x24e44524aeb85c2 0x2bbe01c817e95db)))) (q (q (q (w 0x10b4578c52d0abd 0x2bd614782f895e7 0x2bb21eacae707a9 0x2b944b44ae78c86) (w 0x16c0574aed861a 0x37453f4af780ae 0x2bee01b84d295f3 0x50257ec2950a9d)) (q (w 0x25d438a4aff8236 0x46c475497588a6 0x10344404b01861a 0xe414c81ea9607) (w 0x22ce01d88b2960b 0x2c12522c05b1489 0x6e418c4b05836a 0x178e2cd85e28633))) (q (q (w 0x14ca21cc4010871 0x100c25c4533880a 0x10861ff84208973 0x862211c3ff0845) (w 0x6dc10e4219836e 0x86e0db821a843b 0x172221ec4010879 0x16642e545c98b32)) (q (w 0x7ae0da81ea8b97 0x7b20f3c1b503cd 0x6d40f441ed836a 0x27360da89cc83d3) (w 0x298a065c3930195 0xd9c58043938c7e 0x24ae0da892a94c7 0x16ca2dac5910b69))))) (q (q (q (q (w 0x16442d845b38b22 0x7fe0d781fe8b63 0x802101c1af0405 0x6d44554201835e) (w 0x105e1fb84169157 0x73221bc3f9086d 0x164c2eb41cd835a 0x17662c985d88baf)) (q (w 0x17522e9c5930ba5 0x165429745d58b26 0x73e0d681ce8a5f 0x27420e8c1ad03a1) (w 0x18fc52d49d186d2 0x28fe0d48a3e94b7 0x259a4d8c6451361 0x9ec54549678b32))) (q (q (w 0x251631489449517 0x2a47fc30311fd 0x1ab400546b78d6e 0x2e35a800a8d5b) (w 0x9aa35ac6f904d5 0x1bfc13546f98df6 0x1bee38e845284d7 0x114a37fc71f08a5)) (q (w 0x1c94229471d8e46 0x114e39384528e3f 0x14ba391c7390a5d 0x1cec29747258e7a) (w 0x14be39b852e8e4f 0x198a39bc7590cc5 0x1d4c37746638eae 0x1ad63a986b48ddf)))) (q (q (q (w 0x14ba37dc7530df5 0x1d54373452f8ea6 0x1cbe3aa872e8dcf 0x1ab239cc7550e81) (w 0x1d5437c46ad8eaa 0x1bfe3aa86fe8df3 0x1ba2365c7510d95 0x1d4437946e98ea2)) (q (w 0x1c563a887148de7 0x2a391c7510e45 0x1d2c135400b8e96 0x1c763a5871c84d7) (w 0x1b12360c7350d81 0x1cd436746c58e6a 0x1b8e39a86e28d9f 0x1caa38bc7350e2d))) (q (q (w 0x1cd435b472b8e6a 0x1c7e39a871e8d6f 0x1bb2387c7110e1d 0x1c4437b46ed8e22) (w 0x1b4638886d08def 0x7a388c839003d 0xffc00f44038806 0x1cd63d5801e87ff)) (q (w 0x7a39dc837003d 0x100400f43f587ea 0x1016202801e8803 0x7a22ac455003d) (w 0x20c400f473d8fba 0x1d2e412801e8e83 0x7a3a8c845003d 0x20a400f4753907a)))))) (q (q (q (q (q (w 0x1d5e406801e8eab 0x7a3acc833003d 0x1fdc00f47ab905a 0x1d9e3b3801e8fbb) (w 0x116200fc787003d 0x1ebc22c401d803a 0x4e00984588f0f 0x1e1a00cc01908b1)) (q (w 0x1f2c38844598f96 0x14ce0dd85328e23 0x1cd2065c1b90195 0x1f2439d47358356) (w 0xfd63d683f48e77 0x1c92202c1bb0809 0x6cc39347258366 0x14be0d9852e8e4f))) (q (q (w 0x1cf2391c1b30e45 0x1efc3a0473d8f3e 0x1d2e3d9874a8e83 0x1d4a3a8c7d50ea1) (w 0x1edc3aa47538f9e 0x1d5e3d387568eab 0x1eaa3acc7c30eb1 0x1e8c3ee47878f76)) (q (w 0x1d7e3af87668f57 0xd6200fc77f003d 0x160430247679362 0x1ebe30f83268c0b) (w 0x154a3eec1c514e1 0x13ac31986790b42 0x150a3fbc4d709a6 0x246c191480d838a)))) (q (q (q (w 0xeac3cd4825838a 0xc144b148298752 0xc940e1882d860e 0xd40f548318656) (w 0x2102419c33b13a6 0x224c0098019003a 0x47408b83fe906f 0x20f61d483f29073)) (q (w 0x834422c6450ad5 0xc3c2dd83ca9127 0x2b4c19f833b0a9e 0x1a1a48dc57f03b6) (w 0x29c62e489b1853e 0x134426b84750c5e 0xaec17d4b01917e 0x2c2614781ec960f))) (q (q (w 0x2c2e0ed83110675 0x29aa586c9391229 0x2c461728b0f8b46 0x1ac2589c42d1001) (w 0x136c26f84b5085e 0x2c5e17283f0962b 0xc3458cc1d90675 0xeac1d887829637)) (q (w 0x29c65388682963b 0x9641ad83d71255 0x176c2bc88bb04b6 0x1eaa58fc20d0c86) (w 0x8342b44b21822e 0x13ac2924b238bb6 0x2c9e20384d4964b 0x2ca6550861b12b1))))) (q (q (q (q (w 0xb1615d82c5015d 0x2a2c187803d066d 0x2cae24c85f49517 0x2cb619f8b0502fd) (w 0x14fc597c6170ce5 0x12c425789609663 0x2cce24c844c92c3 0x187419f81bd0a81)) (q (w 0x2cd626384c101a2 0x247a59bc94b0649 0x247e3458687052a 0x2ce60f981f912c5) (w 0x2a2e1878a8b0671 0x2cee246849508a5 0x52a59ec0ef0e95 0x7dc54440c18182))) (q (q (w 0x14a447e85f48297 0x277259fc49911fb 0xd241164b41861e 0x16442c985f09687) (w 0x6bc0d68228968b 0x1c7c3a185b4968f 0x2d2e185834c9693 0x250a5a6c4ed0981)) (q (w 0x18841a64b4f89d6 0x2d4e033822e96a3 0x2725aac6670d0d 0xeb41f94b5788ee) (w 0x2d6e0fb855e96b3 0x13425aec4790d0d 0x14ec2fa4b5f820e 0x7d41a74b61845e)))) (q (q (q (w 0x2d960c580b496c7 0x1a245b3c4eb0985 0x2dae2d085ee96d3 0x2db60508091015d) (w 0x14f24b6c0d112d9 0x19d444a4b6f8b46 0x2cc25b8c5910b2e 0x108a5b9c5a309f6)) (q (w 0x5fc26a84770076 0x165c3394b75820a 0x2de62f6852896ef 0xe945bdc65f0ced) (w 0xfec1fb84c0874b 0x1bec39f85b296fb 0x1644143846116ff 0x2dfe2c88b7e9703))) (q (q (w 0x6f41154b83850e 0x2e1e0158542970b 0x16ca394c6fb0e51 0x165429f45b3850e) (w 0x166c16189689713 0x187c2af4b8b836e 0xaa41538350971b 0x2e46154834a971f)) (q (w 0x8aa5bbc59116ed 0x19e25c9c1af035a 0x104c4c24b95850a 0xe7c5bd4b978b5a) (w 0x11744df86729733 0x13c2af4b9b8b5a 0xaac1538a88973b 0x2e86296853e973f)))))))) (q (q (q (q (q (q (q (w 0x14f25cec04d1739 0x71c5c34ba38a5a 0x16cc3818744970f 0x119c29e4ba58b22) (w 0x2ea62968b9c974f 0x2e225d5c5a10d05 0xa1433a4b898b22 0x14dc3114bad8b5e)) (q (w 0x26fc33a466d8cda 0x2ec6244844a975f 0x2eb25d9c04107fd 0x8aa5d6c5af12ee) (w 0x643a04bb58052 0x2e525dbc013003a 0x6d45d94b95850e 0x16442ca853c9767))) (q (q (w 0x134c239851e9773 0x2ef62ed856e9777 0xf045dfc5bf11d9 0x2f0e35088de9783) (w 0x16c25e2c1ef06c5 0x19da5e3c71f0e86 0x176c2b44bc98cba 0xb3c16b87009797)) (q (w 0x2f063508bc0979b 0x7400980190ea9 0x1c2c1e94bcf90c2 0x56e0ad84e88e17) (w 0x1a22274c4af0981 0x10442244bd18cce 0x2f56296854097a7 0x14b40a584850abd)))) (q (q (q (w 0x11cc2114bd783ee 0x3cc5ecc4d109a6 0x16fc3424bdb801e 0x1e525eec27f12d2) (w 0x4c2114bdf8786 0x2d362578b4c97c3 0x26125f1c69f11d9 0x2f8c34385a109d6)) (q (w 0x168c2fa4be58cca 0x2fa624b852897cf 0xcda5f5c49b0a4d 0xcea5f6c1b9036a) (w 0x13ec4104bef8c62 0x2cd41cc89c497e3 0x13ec2d1898497e7 0x414083801e97eb))) (q (q (w 0xcf4582817697ef 0x7400c875297f3 0xebc1f94bfb911e 0x2ffe1d883f297fb) (w 0x8625fbc0f317ed 0x30062b585670586 0x2f8a299c59d0a65 0xe6454d4b5d96ba)) (q (w 0x9fc1ec869c9537 0x300e17982ed1336 0x230a602c09302fd 0x2d2603c5bd0a26) (w 0x1a72604c2ed0146 0x2aca605c5df07c2 0x270419c4ab387b6 0x2840574c0d820a))))) (q (q (q (q (w 0x184e6018612981f 0x300e31d86a30ca1 0x149a608c1f70bb1 0x2e7c1f84c138912) (w 0x102c2d6853c973f 0x305e23a8422982b 0x30661e881fb0695 0x156a60dc1fd069d)) (q (w 0x149c60ec4830902 0x30863a385d6983f 0x308e05b80310169 0x732612c2db07e5) (w 0x15e45914c278516 0x159c50085689647 0x10ea614c63b1403 0x6744f34c2b80c2))) (q (q (w 0x30b607b833893cf 0x17c2617c5e30d39 0x190c4f74c318b46 0x45408c873c9867) (w 0x30de1728a6a986b 0x1a0a61cc4b90c71 0x15145384c3b8b6e 0x2fce2068bf2987b)) (q (w 0x2eba56dc64515b5 0x10342244c3f8b46 0x2b1e02b8ac69883 0x310e1af80570285) (w 0x253a622c3ab187d 0x168429e4c478756 0x312e24c85269893 0x1952626c07b028d)))) (q (q (q (w 0x1a8c32c4c4f8d4a 0x314e24f85f498a3 0x1d40d381190289 0x173c214855a98ab) (w 0x1042a481ea98af 0x50402a814698b3 0x31766158acc98b7 0x7aa62fcad30aa1)) (q (w 0x318e19d8c6193a6 0x227a632c0910171 0x7842a74c679526 0x18f43294c698b76) (w 0x31b62bb865298d7 0x14c42a74c6f8c7a 0x1224368845298e3 0x31d62be865298e7))) (q (q (w 0x12b444f4c778d46 0x3d403d813c98f3 0x15cc298854c98f7 0x28c15c80ae98fb) (w 0x7bc5794c7f8432 0x320e10b8a809903 0xd62642c6a518e9 0x14c45004c8783de)) (q (w 0x194a644c63d0ae6 0x2dfa645c63d0ae6 0x23446424c8d8516 0x274c62c48d18b6e) (w 0x32462068540991f 0x25742624c938a5a 0x60c0c4817892bb 0x325627785248313)))))) (q (q (q (q (q (w 0x325e1d78b9507e5 0x32660d781b10695 0x2ca264dc5310c71 0xa7c1e54c9d8756) (w 0x256e03f895a993f 0x2eca5bec4fb16f9 0x328619f83390622 0x6744ca4ca389aa)) (q (w 0x329e3508682994b 0x32a61fd83f909b1 0x32ae1b881db067d 0x1122656cca9104d) (w 0xea41924caf80ce 0xc0c659c0dd1963 0x32de28b8688996b 0xce265cc6651815))) (q (q (w 0x20409e4cbb86ea 0x11cc2694cbd834e 0x2eec2684cbf89a2 0x33061d583ec9777) (w 0x1942661c2df07e1 0x2982662c63d0aee 0x24c42104a618ae6 0x25ec2108550998f)) (q (w 0x332e06883249993 0x344666c3031961 0x33460ed833a999f 0x1342669c4b70805) (w 0x6641f94cd5896e 0x3366068813e99af 0x154266dc2a10b95 0xebc4d14cdd8a62)))) (q (q (q (w 0xb9424e85f29347 0x33861ba865499bf 0x195a671c29f0b95 0xb842f94ce58af6) (w 0x33a61d5867899cf 0xd32675c3ab0645 0x24c05c4ced8216 0x2af2678c4a319df)) (q (w 0x32e2679c6650786 0x6f42aa4cb98d42 0x33de0ce883c99eb 0xd3a67cc19d07d9) (w 0xdbc32b4cfb8216 0x33fe106825899fb 0x1a22621c11d1885 0xf7c1b14d0192d6))) (q (q (w 0x341632186371a07 0xfca683c3cd07d5 0x34409e4d09833e 0x19942db8ca69a17) (w 0x343615885d6994f 0x1952687c69f0ca9 0x13ac5d54d1189c2 0x1a943294bab8a7a)) (q (w 0x345635186529a27 0x209268bc2df045d 0x8341af4d198756 0x347607f833a9a37) (w 0x347e31f836f1441 0x1a22690c5771a25 0x3ac19d4d2389d6 0x65c0a24d2583b6))))) (q (q (q (q (w 0x190c2e689ee9a4f 0x34ae14c81e69a53 0x1cae250872b0de9 0xd3a681c6431a05) (w 0x743a54d2d917a 0x34be42880190026 0x27045a0c3d91681 0xbcc176827f1336)) (q (w 0x3ac07d874a9a63 0x3a407a874a9a67 0xf3c05e89629a6b 0x34de1a58c19069e) (w 0x34e60ed830f066d 0x26042ee82eb0c19 0x19141ad4d3b8d16 0x34fe32085669a7b))) (q (q (w 0x15b24c3c645130d 0x35062ed856d8c82 0xa5c6a1c04103cd 0x18b46a2c54f0a9a) (w 0x1a942db89070d06 0x157c15881fe9a8f 0x14c44494d498ab6 0x9fc4c08bd09a97)) (q (w 0x35c06f86ba97a3 0x353e27d89c49a9b 0x354625b80f30d79 0xd32619c9391865) (w 0xe2413f4d53917a 0x35563438683053e 0x2fee447801317f5 0x355e01c803104a5)))) (q (q (q (w 0x248a416c82d0649 0x138c0a04d598232 0x357621f85229ab7 0x12b427d89c509b2) (w 0xc1c01686ae9abf 0x12fc192832b0606 0x35862e285528d5f 0x73a6a5c5751a95)) (q (w 0x1adc374810f16c6 0x19e26b1c7010dfa 0xb242f14d658516 0xed46b283229acf) (w 0x9b413b83c89acb 0xd3c02884dc9ad3 0x10b42af4d6b821e 0x6b40d88cea9adb))) (q (q (w 0x35c638f86629adf 0x35ce3e381ab07a9 0xb843ae80810f39 0x68c3be4d7585ca) (w 0x35d43e98bff1aef 0x35bc3d04d79832e 0x3446bc81409af7 0x35f6113879c9af3)) (q (w 0x35fe0d681af06ee 0x1e403f8b0b0e69 0x1ef46b787a11afa 0x35e427087b11162) (w 0x6bc0338d751afe 0x1a8c3e680d1035a 0x14a26b7c69f0fa6 0x65c5244d7989f6))))))) (q (q (q (q (q (q (w 0x193c270813d0f62 0x50c1ba8d7a9493 0x1f343e98d6f1492 0x1ee406886a30d3e) (w 0x46c1a787a49493 0x292408581b1035e 0x35be2568ac29493 0x137a6bec2e1168d)) (q (w 0xa441294d7f884a 0x6cc0d78d6c9b03 0x360e2708ac89adb 0x324258cc1071631) (w 0x2c6a6c2c1b3035a 0x2aca6c3c36501f6 0x35b43da4ab38c8a 0x362e32287c11b13))) (q (q (w 0xd946c5811b1ae5 0x3ac07d87349ae7 0xd7c1058d731b1b 0xd941868d8b0236) (w 0x363e1d883ec9ae7 0x2a5255bcab709a9 0x348c2604a958426 0x11042634d23895a)) (q (w 0x1f042af87b909fa 0x3dc10b87b10efa 0x6cc0688d8d01fe 0x1e740d681af0456) (w 0xd9c186835f1ae6 0x65c4be83ec9b23 0x22941e68d91027a 0x6bc1158067061a)))) (q (q (q (w 0xd9c6b9879d035a 0x35ce6b687c092fb 0x25f608d8d8b12f9 0xd3a6c5c6370675) (w 0x2e4a6c8c1b1035e 0x19044f74d9380ce 0x365e6b98d958bb6 0xf343da8d7d0f9a)) (q (w 0x1e941b8879d1932 0xf3464c4d9992fa 0x1e946c487c11b2a 0x35f43e64d8992fa) (w 0xfca6cecd891b37 0x13ac3be819d16f2 0x23b434183990786 0x6cc0d6853f0b42))) (q (q (w 0x19943dc8d890f9a 0x81c6c68cbc96f3 0x35d417282530eba 0x1df40ce83f3059a) (w 0x6ac1cc89690786 0x1f346cc87b90f8e 0x6bc1a7810b1b12 0x2de43de81db0362)) (q (w 0x25f43d28d9d0f3a 0x13ac46287b09aeb 0x32ac34380d101fe 0x36743ce87b51aea) (w 0x2de65bc87bd0cca 0x44c29486d91675 0x130c25788c5033a 0x3dc3d8877d09fa))))) (q (q (q (q (w 0x2400380d101fe 0x1f343dc87c50f52 0x25f43d28d910d42 0xe64344400796f2) (w 0x17d41f984eb0b42 0xb9424f819f0a52 0x42c0038cbc8013 0x1d746be879d1b22)) (q (w 0x1f344be87a50012 0x1ee45bc86650d42 0x1f346be879d06e2 0x17ca003cb790d42) (w 0x160c68a449f8932 0x35d623a842096f3 0x35ca6c4c5771ae5 0x18ac68e4d738af6))) (q (q (w 0x18ec68a4d8d9442 0x126c28185289a2b 0x68c3ae877d1b23 0x23126ccc13d197a) (w 0x3fc3d88d9d89f6 0x367e00387d301a2 0x368625b814d0d79 0x13ec39a877d0f62)) (q (w 0x14a403f80790a06 0x1d740cf849b1b32 0xd3c0858371197a 0x25f43d280070fa6) (w 0x19d26ccc1b1035e 0x15043a186190b62 0x1114277871f09b2 0x149424484910886)))) (q (q (q (w 0x2d1c1f383e30a4e 0x36643ce8d7d1726 0x9840d981ad1b3e 0x1f4c64c87c50f52) (w 0x1e4be87a5000e 0x1ee2130c3711979 0x8aa003c7b5000e 0x11d44b3497d80ce)) (q (w 0x175a5a3c54f0aa2 0x1e409e4b9391ba 0xc5439a4d99823a 0x366409e835f00fe) (w 0x1cd608d8645041a 0x35ea21ecd99087a 0x17342f74d7b800e 0x367e21d88929b33))) (q (q (w 0x368e03f81d504b9 0x288251cc4251471 0x114a6d2c63d0aee 0x176c6144da78e1e) (w 0x36ae189835a9b53 0x36b631f836d0cad 0x17226d7c3991285 0x1ef26d8c47d0542)) (q (w 0x361421e87c11a96 0x42c6ad443d9ada 0x6bc21e87a5069e 0x89a21ec4bb0362) (w 0x42c09e806707c6 0x6c40d78c99069e 0x364c50e4227835a 0x1e7419182270f4a)))))) (q (q (q (q (q (w 0x1e840d681b1087a 0x138c09f4227800e 0x6bc08d897d0976 0x89c3ce8379035a) (w 0x12346b841af800e 0x149429384e709f2 0x9a63e287a904d2 0x9a43e686a11b2d)) (q (w 0x1e9464c83cd07ca 0x89c19181af06d6 0x188c6bd87d3035a 0x1e843dc81b30362) (w 0xc9a0d7c4ad000e 0x1c3d081ad0362 0x68c0d780d10367 0x12b43dc89910efa))) (q (q (w 0x366a0d7c0070f42 0x1f0464c83cd1b2a 0x89e6bd87d31ada 0x1e72134cd891b35) (w 0x10f60d78377044e 0x35cc3d4c63b0ca5 0x6bc21e82270f3a 0xdb46b98652844f)) (q (w 0x18fc52e443d8c7e 0x6bc11387a50f7b 0x1e9421e879d04d2 0xc9a113c1af044e) (w 0x1e840d681b11492 0x6be0d78227000e 0xea434385170ef9 0x18bc26a42278732)))) (q (q (q (w 0x10f60688a6684d3 0x1e823e2c63f19f9 0x19941918007044e 0x1ec46bd87d3035a) (w 0x6c400387a1035e 0x25f61748a7c844f 0x1d742438a498102 0x53c13f800911fa)) (q (w 0x32dc0bf817b0542 0xf943be85170346 0x1e741cc83e30752 0x6cc0688d7d0646) (w 0x199435087b90f9a 0x6ac0d88c99044e 0x6bc3d881ad0f8e 0x1c3d08d7b0fa6))) (q (q (w 0xc8c1d48d768357 0x6c40d680070f42 0x35b439a87c0800f 0xdac0d980d1000e) (w 0x1442003c1ab0f4a 0x1a843e641ab88be 0x89c003879d1afa 0x2a52003cd7b0fa6)) (q (w 0xc4c4ee41ad8c8a 0x6c63518c6c835f 0x2d3a0d9c5771b51 0x10421042278732) (w 0x1e00387b48e6b 0x1c8a393c3fd0e4d 0xff4392472387fa 0xff61fe852e8e4b))))) (q (q (q (q (w 0x3652297c47d19b5 0x3fc699475d8d42 0x1e7631d8d0e8efb 0x2c6a0d8c6410361) (w 0x190459147a186ca 0x1ec631e8c9a8f4b 0x33ca3dac6a511a1 0xdc469247b98d42)) (q (w 0x1f1e1ba8d8c8f83 0x2e5a3e6c5ed1701 0x19945ae47d38a0a 0x23f62c88b4891a3) (w 0x2ff24eec2831759 0x15e469d4a5d85ba 0x2a5634f8be494cf 0xbf617e826d05fd))) (q (q (w 0x1f0217fc63b18ed 0x12dc5ed47c18622 0x234634f88d09637 0x2e6a591c57d1a8d) (w 0x71447d4b4988be 0x13b427c8452969f 0x260e296898296bb 0x20944d682271019)) (q (w 0x2e0623e85c8844f 0x1a2c5cbcdb102fd 0x2f45ce89629737 0xc9c19182a906fa) (w 0xc0c4bf834f0452 0xc8a4b1c00703ee 0xc0c4b18229050a 0x8c193428583ee)))) (q (q (q (w 0xa166568303050a 0x7dc115814b0b26 0x1c9431149638a5a 0x2f6e0e58326975b) (w 0x194a5f2c4ad1359 0x1a0a636c63f06da 0x7dc1a74b6796ce 0x32662c18d1298ef)) (q (w 0x347266dc4750d15 0x18a43158ac9191e 0x13841ba80ff0caa 0x33ce2398734991f) (w 0x1ed42a68cfd8a9e 0x35345ae47b58b6e 0x343e00389ad098a 0xd2a689c58318d9))) (q (q (w 0x108a1bec37d06fe 0x156a1bfc0410a92 0x34ce2968d25885a 0x136422384ab164d) (w 0x2ede43d8bb6964f 0x199469dc6430c71 0x16fc1e0868a9a8f 0x35c602481fe9adb)) (q (w 0x30b26b9ca631041 0x82c12c4c2d86e2 0x340844d7780f2 0x169429e4d7b802a) (w 0xd3a6bec61d0816 0x17626c2c10d0616 0x1b240704d898562 0x356a6c6c0070d52))))))))) (q (q (q (q (q (q (q (q (w 0xa0c0e84d9386e2 0x365e37281d09b2b 0x3472626c0fb1899 0x192630c0ff18c2) (w 0x17842b64d9b8872 0x1a3c34686389b53 0x126424d87768d1f 0x36d608b87869b67)) (q (w 0x36de2d189771541 0x36e608c81150f0d 0x19042b7859b1509 0x4c00e875e950b) (w 0x148a6ddc7750032 0x43c6c64dbd89f6 0xac42f94dbf821a 0xebc33b4dc1854e))) (q (q (w 0xd2c02681129b87 0x2c2c58d4dc5869a 0x18cc26a4b0b81e6 0x149c22f85249b8f) (w 0x20c600388309b93 0x1aa259cc0071671 0x1c00546a9800e 0x1ab600386ac8017)) (q (w 0x1aea4b0c00712c1 0x1c35846bb800e 0x1ade00386b68d63 0x1c0a380c0070e01) (w 0x1c37e4703800e 0x1ad600386b48dfb 0x9aa37cc0070df1 0x1c58a426b800e)))) (q (q (q (w 0x2436003890c962b 0x2e925e6c0071799 0x1c69b4ba5800e 0x1abe00386ae9a6f) (w 0x3532416c0071059 0x1c6b14d4d800e 0xb342438614800f 0x372e244890c9ac7)) (q (w 0x21926e6c5811b59 0x3a44204dcf89c2 0x1e4105825a9ba3 0x15ec2c088769ba7) (w 0x375e27088529bab 0x21026ecc6a51a25 0x136a6edc0e901ea 0x1bd41004ddd8216))) (q (q (w 0x1c743984ddf8d6e 0x1c026f1c1ab1bc3 0x1bd40ff4de58d6e 0x1bd605e8b9d0d6e) (w 0x211a6f3c6b10e91 0xd7a6f4c6471b9e 0x2041294deb9176 0x37be24d877a9bdb)) (q (w 0x37c60e786b70dd5 0x37ce37e86f303fd 0x7400980190f0d 0x1aec2294df590de) (w 0x2f326fcc4811bef 0x37ee1f683f3079e 0x12246fec427088d 0x336e2398cda9bff))))) (q (q (q (q (w 0xc9a700c51d0d15 0xd412a4e03838a 0xa7c0bf4e0584b6 0x6dc4da4e078542) (w 0x38260668154936b 0x143637d872d0a19 0xc8c19280291be1 0x382e0f185549be3)) (q (w 0x1c92706c42709b1 0x383e216842f1a9a 0xf1a478c6ad11e1 0x1c2a708c26d04ee) (w 0x724191426b84d6 0x384e1b289b28e17 0x263270ac0bd1b19 0xd641ae898d840a))) (q (q (w 0x2c3270bc36d0c7e 0x281a4c6c359131a 0x2b8270cc50901ba 0x37da70dc0fb06ce) (w 0x191468d4e1d8812 0x313e31f8c4e9a37 0x22c270fc10709a9 0x7bc5514e21838a)) (q (w 0x3896106856e9c47 0x389e2cc859f0d09 0x22a4068810b0281 0x1cd42a74e29918a) (w 0x16742cc84570a9a 0x38b60f7856e9c57 0x13ac27d868b112d 0x16421d4e2f8b32)))) (q (q (q (w 0x38ce35a87129c63 0x8ba71ac5710ad1 0x18dc5644e37838a 0x3fc62d83391942) (w 0x15a403185669943 0x38ee2ce859b1c73 0x34407b8a730f29 0x38fe71388969c7b)) (q (w 0x39060a280c5028d 0x390e08b811d0e21 0x2a1a722c1f712fd 0x8bc2268e47837a) (w 0x206a724c59d0b32 0x16ac4864e4b86b6 0x393e0fb822c9c9b 0x111a728c1190e21))) (q (q (w 0x190434e4e53885a 0xd8c21289e89cab 0x1e524f4c6450ade 0x108272bc897196e) (w 0x115c19f8553007e 0x201272cc59d0b32 0x350c2a64e5b838a 0x16641398d438a9e)) (q (w 0x12d43114e5d8b3a 0x398607a813c9cbf 0x24663888e431231 0x14a2721c10d09b5) (w 0x3ec3884e6389d6 0x12ac31c4e6581d6 0x10ea733c59d0b3e 0x39ae3208e699c76)))))) (q (q (q (q (q (w 0x39b62ce859b1a7d 0x20140e28e5d10f5 0x39ac7364e6f86ce 0xc341b38c609cd7) (w 0x103440288511cdb 0x1fac1178449038a 0xeac71f4e7190f6 0x23c426e4e3f8732)) (q (w 0x38fc1918621060e 0xd0441a8e6d100a 0x235c4288e6d1cb6 0x340228e7100de) (w 0x1fac16684250876 0xcea72dc86110f6 0x214420684c501a2 0xc3473383671a3a))) (q (q (w 0x8a40de81c5100a 0x191472d856f03de 0x1fac166859d0b36 0x39ac2b8887b0c12) (w 0x396e13c827305f2 0x363427a85070e41 0x39b641a858f0d62 0x3614738c1ef1509)) (q (w 0x167413e87cb04e6 0x89c1d588969ce7 0x109c7398e6d104a 0x12b446b84c50982) (w 0x2184037806b081a 0x21ec72d881b0c12 0x9cc17c8e6b0ae2 0x8b2736c7eb04f2)))) (q (q (q (w 0x9f43e58e6d1ce2 0x9cc3f582cd0b3a 0x109446b88609cdb 0x38fc1914e6d9cda) (w 0x1362738c303038a 0x3952739c861084a 0xb342cd859f1a0e 0x9cc17c8e6b0c12)) (q (w 0x12cc7394d0784f2 0x7bc0f88065121a 0xd2c3888b490912 0x13ac056808b0a46) (w 0x5dc430886f0602 0x64c5fc8d5102f6 0xf340c88185031a 0x163c2cd859f1caa))) (q (q (w 0xe7c1d782f7106a 0x225c1d88795020a 0x201468383991c4e 0x206c73688511ce2) (w 0x18242b8887b1cb6 0x9e413982f91cd6 0x23bc2a740ad8fd6 0x166413e827910f6)) (q (w 0x3dc3ca41918b3a 0x3e404e80b085ef 0x214465e81a7094a 0x93417d84d9095a) (w 0x115c13c82730af2 0x346158425015a 0x2b54430805d00b2 0x10ec2ce859b00c6))))) (q (q (q (q (w 0x166c3228e2491df 0x9cc5424bf98b3a 0x341e2ce827d0f96 0x166c683823b1a7d) (w 0x2b647780ad0b3a 0xd6211dc6171a49 0x2da2477c36b0236 0xec44288897095a)) (q (w 0xce43ca80d101fe 0x16642cf8371185a 0x4543884b698732 0x2c64122813d0232) (w 0x9161b88d1d01fe 0x22141228d6f10a1 0x2da41f98197015a 0x916430862b059a))) (q (q (w 0x2184122834915e5 0x22140c886431036 0x2da41f54245815a 0x218431582cd048a) (w 0xea41d58e56848b 0x341e2cc859f0732 0x1ac4712c4b509b5 0x1bf441a834f03fa)) (q (w 0xd2469b4e578b1e 0x7240e58e57021e 0xfac1918325079e 0x306416688350b1e) (w 0x395e05688850606 0x130401580d70d61 0x12b42758d6b118a 0x1bf444b88510d12)))) (q (q (q (w 0xe9c1d5839b1a0e 0x163c2cf8e570732 0xc0c60c88350b32 0x214272dc0ad110a) (w 0xeac68388971a46 0x6f420383230732 0x396c43d854f0a9a 0x206c12288050606)) (q (w 0x16642cf864310c2 0xc0c72542458b3a 0x6f412183230602 0x16641f583cd0a9e) (w 0x38aa691c2cd0b3a 0x348e1228d231a0e 0x24345bf85d1093d 0x221416688350b1e))) (q (q (w 0x30742234e4b815a 0x21bc7258e5b8852 0x119c05688850a5a 0xc8426284c7095e) (w 0x221429685410a7a 0xeac1cd83a7015a 0x2432725cd0710a2 0x10347254e6b87a2)) (q (w 0x348c43d8d0710a2 0x39b6477881a9c97 0x39c635880df17b5 0x4341818c190dfa) (w 0x23bc26d881b1752 0x2b444288350b1e 0x4347384e73895a 0x30641a68d6b0dfa))))))) (q (q (q (q (q (q (w 0x39cc1ef881b0606 0xe6c6838851095a 0x20d42c783eb074e 0x39c60568885059a) (w 0xf347258e571cd9 0x348c43d88611ce2 0x392e0ec87109a47 0x96408c8e57822a)) (q (w 0x1dd407b808104c2 0xfcc0ce819f0f2a 0x201443782cd06e2 0x42c5614e6d9a46) (w 0xd94186835f1cce 0x399e43080ad110a 0x20140de837104b1 0xf94293886e9ce3))) (q (q (w 0x4f419882589ce7 0xd340cb810b06e2 0x2da418082cd07e2 0x21847368e671036) (w 0xcc61228d23100a 0x92c01980790e21 0x1be460e8c208497 0xf3c739828d0bce)) (q (w 0x92c73883310a7e 0xc041888c191a4a 0xe64733881b16d2 0x9142c788611cda) (w 0x348c40281910a5a 0x14fa0c8c0ad110a 0x1dd2122c289051a 0x1a7c52c424b8102)))) (q (q (q (w 0xeac1f543318c76 0x348e1ef88ee94b3 0xcdc19d80f70795 0x39b613e82731ccf) (w 0x39c618283071671 0x243273ac1c30645 0x260a73bc39f075e 0x21ec4288e79881a)) (q (w 0xc344028e5d1a0e 0x39ee3f580ad110a 0xd6273ec6ad0da5 0x2012737c7eb1cde) (w 0xd9c1808e7b0646 0x46c737835906c6 0x39be321819107be 0x157c356842d0da5))) (q (q (w 0xd441a5861f0616 0x2b44428835079a 0x10b463346d39036 0x206c0fb88611cf7) (w 0x22143f58e6f1cff 0x2ad20c8c191015a 0x2ab2737c435021e 0x1bc3694e8186ea)) (q (w 0x206c0fb8e4f00d6 0x2b444282cd07be 0x3a0e0fb8e7a8da7 0x167c34e86431cfd) (w 0x2b444286d30b36 0xbde0ce82f68da7 0xfac6838d1d1009 0x137c46b834910a2))))) (q (q (q (q (w 0x218440d842d1cf6 0x167c34e862b0c86 0x2b444282cd0b36 0x225c33885229cff) (w 0x223c24c8e270bea 0xe640cf877505ea 0x39fc1e683eb07e2 0x1fac1268247059a)) (q (w 0x225a369c1910da6 0x160434f887b0b46 0x1c42742c5f51cff 0x3a1e7208c5512b6) (w 0x3a2607481151979 0x4f40b486950329 0x5a605081190162 0x5e40bb867f0d4d))) (q (q (w 0x3d465e81870c96 0x5a43888a3f0116 0x1e5474384a51d12 0x3a1e22b8197033a) (w 0x3d40bb81871979 0x1c441cc8a3f0116 0x3a24252816907e6 0x93474382cd08ae)) (q (w 0xbec0d482f9049e 0x9e40c886d30c12 0x3fc19f416984e6 0xfcc40283991cb2) (w 0x2b41668585107a 0x93c1268e87048e 0x9cc13c82fb05f2 0x1e540c886d30c12)))) (q (q (q (w 0xb3424c8e8502d2 0x9cc13c82f9111e 0x5a60c886d30c12 0xd2a0c8c6e90df9) (w 0x1362127c1f7171a 0x5a443746d38c42 0x2e36315833682d3 0x39ea72cc0d711e1)) (q (w 0x22140b48e8583de 0x1d3a056c861015a 0x174448641698e06 0x4ec0ba80ae9d0f) (w 0x67c0ce87750f2a 0x21bc0c281930a4a 0x2b431d869d0ca2 0x1a0c2758e270b36))) (q (q (w 0x862745c59f0b32 0x3a3631e85691c76 0x2e82745ce8b112d 0x166c7464e8f838a) (w 0x3a3a746c59d04f2 0x201472e887b0b46 0x22141ba8e918fd6 0x223c74583771d1a)) (q (w 0x16642cd80ad0c1a 0x31e44424e8b86de 0x138442888611852 0x3a2c32c859b0b3a) (w 0x3a3607f83389d17 0x21ea749c69f1d15 0x38ac24c842d138e 0x166c614888510c2)))))) (q (q (q (q (q (w 0x3a2c351888f0b3a 0x38ae31d8a2110a2 0xdd474886a3111d 0x30a44428e2b06ee) (w 0x225c745859d0b36 0x3492715c86f1d26 0x148a745c89f0c3a 0x223c4378e918932)) (q (w 0x1a0c2758e2b0b06 0x1302749c59f0b32 0x103429e4e95895a 0x18ec68888511d2f) (w 0x225c2c1888f0b46 0x15ec442852d1d26 0x3a4e715858110f6 0x65c0cf824b028d))) (q (q (w 0xeac40280ff0a52 0x1e52125c4990cf2 0x13ac28184d701f2 0x101c20688510496) (w 0x223c29687eb0a7a 0x3e428f424b90f6 0x2fd274cc4cf09a6 0x92c44b4bf5881a)) (q (w 0x22143ce8e7f10de 0x160c44785810af6 0x38ac3f58e930c96 0x39fe310889e8497) (w 0x206c749c1f715e5 0x167c31d869d07be 0x15f443d824b0b36 0x223c2bb888510c2)))) (q (q (q (w 0x3a6e44786a31c56 0x5d405a4e9d9896 0x27bc47686830326 0x16642cd859f0d3e) (w 0x225a74fc63b015a 0x1dd43ca8e9f17ce 0xb840cb819f033a 0x179422b84a50496)) (q (w 0x92e74e8e9b0932 0x19c42884e11a4d 0x22e44d08c790216 0x15cc4428861085a) (w 0x3a74715824b10f6 0x13ac5f2424b9d36 0x92e125886e9a4f 0xdd440d8e451009))) (q (q (w 0x15dc3f5888506de 0x1a741e6888f0b06 0x38ac125864d0c92 0xfaa74dc59b0b3e) (w 0x1fac40282e11c7e 0xf3474d837706ea 0x19342cd859f0d3a 0x92e715824b0c92)) (q (w 0x1312324c2e107d5 0x13bc291464d881a 0x38fe27d8bf29c57 0x309e2a08c270a79) (w 0xd2a74dc3050645 0x2ea435b4e9d8612 0x103427984e89d3f 0x3a8635a873e89d3))))) (q (q (q (q (w 0x8ba751c6b71799 0x1282752c1c105ae 0x47c50844a18e52 0x1502394c4b7062a) (w 0x2bc2508c1c7082a 0x14a2753c1f9086a 0x2e9e248840b174e 0x1ac2754c3a90f29)) (q (w 0x17d2755c6fd03ea 0xe8c33a4ead85c2 0xd944524eaf8cbe 0x2fe4615835886cb) (w 0x10345b74bf9841a 0x1a9c34e4b6f8a5a 0x166c2cf89969d63 0x22e444249978c86))) (q (q (w 0x3ad627c85289d67 0x154a75bc2d51219 0x1a2275cc59d0b32 0x14a4275850117be) (w 0x3aee2cc859f092a 0xfb275ec6f90de1 0x3af41004ebf879a 0x43c01286b09d7b)) (q (w 0x3b066c28229045a 0x38f607f8e3d10a1 0x3562761c03709ad 0x391c43d4ec580ea) (w 0x10b4579822b0892 0x38c42b7888503ee 0x19c2ce85990b36 0x22142c68d3e9c8f)))) (q (q (q (w 0x3b2607b8d929d8f 0x20f2765c40d1049 0x69c3ca877505be 0x1572766c1970346) (w 0x39ec4424ecf8c2e 0xdac4778bf903de 0x3b460868b1497f3 0x24ca769c0710895)) (q (w 0x3e475c8851080e 0x22ae13980d11156 0x1c4275cccf710dd 0x284271808b141a) (w 0x19c509813f0172 0x16742cf88ab1c92 0x1fac1258643015a 0x1b4a724c457094a))) (q (q (w 0x2094191822f0882 0x1dd4724887b038a 0x1264625819f07ca 0x17941708eb90f2a) (w 0x20143f58ecd0236 0x23c276ac86f14c6 0xc1c36988bd085e 0x71441283230822)) (q (w 0x23c2369c341106a 0x7e431084b51cea 0x20d444f88b91cf6 0x39a42b34e758682) (w 0x39d444285711cd3 0x225c1d586d310f6 0x1fac76a888f0d42 0x298c40289970b3a)))))))) (q (q (q (q (q (q (q (w 0xc9276ac59b0c86 0x32f406880f51d52 0x3b52754c0090eea 0x3b1a5fcc3cd17f2) (w 0x109424c889f1c92 0x21443ba84ad09b2 0x3ae4683819f0f2a 0x223c17083eb07e2)) (q (w 0x46c2ce859b0d42 0x2fe453188051d9a 0x92c43789970fd6 0x22142b88e5c97f3) (w 0xeac3698e7510f6 0x20145fc88970d4e 0x1fac125899714c6 0xc0475489188da7))) (q (q (w 0x46c47788eb0416 0xdac321859f07be 0x223c53188050da6 0x246643789970d42) (w 0x221473d81ef1a45 0x1b4c48c86a70f4a 0x1b4e4cb824b0b3a 0x136a3d2c07f1cc1)) (q (w 0x2314260802b1b7e 0x1a2442884eb095a 0x6743ca83c3196e 0x206c41a85990b3e) (w 0x2466402886f0da6 0xfcc1cc8b250d11 0x21bc2cc859f1232 0x674294491985c2)))) (q (q (q (w 0xf0c2758795132f 0x18447138683090e 0x167c48c888f0d42 0x201405685990b36) (w 0x3a0c442491990de 0x166c2cf8e5517f3 0x3a42713c6d31036 0x21bc0c6817b09d6)) (q (w 0xe641d881970f2a 0x389c1e683eb07e2 0x38f444786a705c2 0x2a12713c24b112e) (w 0x9cc0f783491afe 0x35fe2ce827d0f96 0x70443d85710a9d 0x6f401286b70e02))) (q (q (w 0x34b4114822d021e 0x16642c78d7f1b0a 0xf441e788350b3a 0xf9c5fc86d31036) (w 0x1c7a724c6d31036 0x149c6e484ef0912 0x163c7248dfb0a4a 0x21bc369881b106a)) (q (w 0x397630380b69c93 0x15a4723843b00ba 0x1f2c2cd8273150a 0x206c056859d04fa) (w 0x3972723c6410da6 0x86402b8e3b00b6 0x2b413c86411c8e 0x2fe471dc7eb0da6))))) (q (q (q (q (w 0xb7c3ba83ed032e 0x1b4c40d8e4907d6 0xc244844e478fd6 0x221448686410ade) (w 0x2c9c212842d084e 0x148c27584ff09de 0x391c4288611090e 0xfac16b82cf1abe)) (q (w 0x16642c7859b1c92 0x206c05688350b3a 0x246444b8e3d0da6 0x2426402886f0fd6) (w 0x14946e484ef1b95 0x163c1e883e51ce6 0x21bc369881b106a 0x26b26e5c3af073e))) (q (q (w 0x13ac0bd4e4789f6 0x3954243818d0a46 0x166c2cf8e3b0c22 0x21bc71e80ad0b32) (w 0x67c3ba8bf90346 0xe6443786d31036 0x2fe63f583b10f2a 0x1364442861d183d)) (q (w 0x1dd430884811c76 0xb3c24384ef121a 0x149c2928dc905be 0x163c2cd8bf907e2) (w 0x21bc05688350b32 0x1e540d183af073e 0x2fe63f58dcb0762 0x372e27f84910a51)))) (q (q (q (w 0x225c4028bf91211 0x3942484c7eb1232 0x9841e18e89114e 0x21bc0ce82f70f2a) (w 0x13c45ef42f786e2 0x1234275890d0d12 0x163c2cf85270a4a 0x21bc75d88350b32)) (q (w 0xfb415482dd079e 0x2f7e369881b07e6 0x39941308e57067d 0x14a424380b70142) (w 0x2f7c1cc868909d6 0xdc40d3808105ee 0x246400487eb0eea 0x201405685990b3e))) (q (q (w 0x22c4ef491990de 0x20413081190e22 0x67c3ca87751d12 0x2b422b8197033a) (w 0x39b24efc37110de 0x18ac08a81191c96 0xf343ba869d04c2 0x167c1f983ed05ca)) (q (w 0xdc444b8e3d0b36 0x2dd431b8b6897bf 0x2dcc598885109d6 0x21ec0de81a30b46) (w 0xec4655833f0f2a 0xdc44ef8bdf0732 0x389c3538e3d0fd6 0x20144478919112e)))))) (q (q (q (q (q (w 0x14a248cc86f0496 0x121c27584a705ee 0x167c35086110d06 0x2b42cc84570b36) (w 0x15e410e42f790de 0x76422bc25d04a6 0x3a24253c1190e22 0x1e543ba808104c2)) (q (w 0x2b413c819d033e 0x129a2ccc37110de 0x9e40408261022a 0x21ba056c371015a) (w 0x13fc5f4427997d6 0x2b413c8774894f 0xbdc44b8e3d0b32 0x201436989191212))) (q (q (w 0x22ac5a7887a815b 0x1a13cc7eb01a2 0xf3c1e886fd1da2 0xfac0e181c5037e) (w 0xc0c41a858f0646 0xbde05686d31036 0x341c1f28ced1ab5 0x9e417b83030496)) (q (w 0x206c766831b06f2 0xb8475c87950da6 0x92c44780ad0fd6 0x149c2468b5c84f3) (w 0x21bc41a858f0a4a 0xe6c1e888510e06 0xfcc1f88d07074e 0x206c2c782e104f2)))) (q (q (q (w 0x223c3f580ad0da6 0x166608786b084f3 0x1bf22cfcd851a5a 0x167c4bf8711879e) (w 0x70c0df82cf0442 0x20d42c7832305ee 0x2b4369881b0606 0x38bc2718e2885ef)) (q (w 0x341c44b88510d42 0x3b3417b83990756 0x2b43f5831b06f2 0x9e4369824b10de) (w 0xfac110897e84f3 0xd246bf8eb285ef 0x2caa3bac6d31036 0x201616e87eb8516))) (q (q (w 0xf443ba859f0dfa 0xa441a858f079e 0xc0c43783250646 0x167e05686d31036) (w 0x2cec2d2841308d1 0x2284330872116ba 0x38c29684ad0c46 0x1b243808201010e)) (q (w 0x1adc35886f10d86 0x37c435686a90d76 0xb540ce810f021a 0x25fc1a682dd05ca) (w 0x163c2cf83eb07da 0xa413c821f106a 0xc0c43783250646 0x21e05686d31036))))) (q (q (q (q (w 0x166c2bc86411cd1 0x67c17344138b3a 0xfac1f687050506 0x22e408683490d5a) (w 0x221460c8e7b03fa 0xa4043888f0826 0xc0c41a83250646 0x87c05686d31036)) (q (w 0x130a043c86f04f2 0x1c045ae86b701be 0x163c60c88a10e06 0x12b4181886f106a) (w 0x11a627181448827 0x2a1469f823f0482 0x42c0868413110a 0x22a40d18d6b084a))) (q (q (w 0x21443ca84ad11ae 0x341c1d383a90736 0x1f2c2cd8273010e 0x206c181859d04fa) (w 0x9e412580ad0da6 0x2b60fe8e6e810f 0x8fe15682b50ab9 0x50a125c3011789)) (q (w 0x884191427381fa 0x88618183eb12fe 0x9e66e2800b0da9 0x283a13ec1f50d6d) (w 0xa141154413862a 0x2cd2142c1c50a5a 0x1034474458f881a 0x1bc751459b935a)))) (q (q (q (w 0x67c661459d80d6 0x32cc31089908b3f 0x187419085408d87 0x2182369c9ad1356) (w 0x37c3584087810e 0x1c7c0e087008dab 0x1dd60278e148e0b 0x32b425688a909b2)) (q (w 0x8c0e3822e8f2b 0xfc40ae83ea8f97 0x206e08786ba82bb 0x143a41ac4e70c45) (w 0x193238ec71d0e62 0xf7c3ae4731895a 0x21862798bc890a3 0x80a437c5af0ce9))) (q (q (w 0x21ee115822f054e 0x340a442c0510455 0x225e410888f861a 0x80a450c65f0ce9) (w 0x36540e8822d04be 0x17bc44648ab90f6 0x242623284c091d3 0x22aa331c6630c45)) (q (w 0x1ab435b86f10dd6 0x8ac6ca822c9233 0x16442cb89fa93bf 0xe9c0e4832a966b) (w 0x27a610b89e89677 0x2ba2437c3af10dd 0xf844f74b6986ce 0x2b9a5b9c6410bc2))))))) (q (q (q (q (q (q (w 0xd9c1868949036e 0x1e1a5e2c785010e 0x1bcc4554bdf81d6 0x2fa637d87210dca) (w 0x24de07b8367126d 0x2fe6311834713bd 0x1c9437286f71155 0x298c40943fd87fa)) (q (w 0x188c2738be89157 0x30e48c80c307fa 0x1c9437584e717f1 0x1aec35b845307fb) (w 0x110421680c3021a 0x118c65684ad084e 0x1ae40884725809e 0x22a4207872497d3))) (q (q (w 0x2282392c4ad09b2 0x109c6fb4bf9873e 0x1c942624cc3881e 0x1c9639884ad0986) (w 0x330c35d86b707f9 0x10b422084ad081e 0xff6231804f021a 0x1c92676c2e11689)) (q (w 0x24745e2472590da 0x20725e2c6a11782 0xe043114d0794c6 0x11041fe80c29aff) (w 0x12b444f840f084e 0x32b4206804f08c6 0x30e45484ad09b2 0xd1c0de84410455)))) (q (q (q (w 0xf0c1808819067a 0x1e4c311893701ee 0x165c2ca8803112a 0x1c9427d84fd0186) (w 0x22a426184c509b2 0x141c6fb40c3895a 0x2ed21fec0db09ea 0xa411747258046)) (q (w 0xd9c4104bb58046 0x2fa65f48bcc9b2b 0x3716050807500c9 0x113270ac88f1025) (w 0x3852250c4270942 0x8c014822b03de 0x3856454810b0f2a 0x32b470a80db11e1))) (q (q (w 0x12b426c804f017a 0x2f0c4384e159152 0x188a713c78d0786 0x1284714c5970b2a) (w 0x389c43a850509e6 0x8ac16f82e1068e 0x1e540118029176a 0x22a425f84eb195a)) (q (w 0x128670a84ad09b2 0x58c0af886d1bf5 0x13c05e80db0d6e 0x32b445484ad09b2) (w 0x389e0618e150942 0x19940858bc51a0d 0x225e085889705c2 0x2f1624084850bdd))))) (q (q (q (q (w 0x38be0df83a70655 0x32b471dc0df1cb1 0xac20689189c7b 0x392665688f09233) (w 0x13c71d4e4b809e 0x2840324e3b995a 0x176c2988d3e9ca3 0x23c272cc5711caf)) (q (w 0x13c72eccad0386 0x9c5f4822e9cc3 0x398419383051c96 0x12b426c84c5009e) (w 0x17d44384be99152 0x154c2d085b7087e 0x188c295840710d2 0x6f443a84ad09ce))) (q (q (w 0x398616783ab038a 0x143c39684270df5 0x10b43914e6588c6 0x139c73086230dfa) (w 0x32cc1cd83ab1cca 0x6fc0e28cad095a 0x10b438f87268e47 0x1c7c3314e61884e)) (q (w 0xc92331c4271cc2 0x2fa418383270e46 0x12b426c84c3098a 0x2dc41d588948e47) (w 0x30c436872297d3 0x399632183628e47 0x1c82734c4670b69 0x3a6a736c50509e6)))) (q (q (q (w 0x389c3fe4e6f8746 0x10b422089189c4f 0x136471d87229233 0x1caa71dc8a9095a) (w 0x21ec16f82e108be 0x8c0148bb5089a 0x385440183fd0f2a 0x109c21689190982)) (q (w 0x3922395ccad095a 0x2f4395487b817a 0x12b426c804f0e46 0x20d2391ce3b1152) (w 0x7142318cc30e4e 0x38a447d84c3098a 0x1cae21684ad0606 0x117c4bf82230899))) (q (q (w 0x139c39b850f079e 0x12b40e28e0f0c46 0x143e25f87330606 0x246611481f10df9) (w 0xf440f882af056d 0x330c3308007179a 0x383c26086230812 0x10b42e9872b0a1e)) (q (w 0x1adc2568e29084e 0xc0c65986bb0e9e 0x1cda157c1bf038a 0x23ea2e9c4e70702) (w 0x1caa707c0df0386 0x2d0a395ce0f0d6e 0xb8426083eb0882 0x12b415783210a1e)))))) (q (q (q (q (q (w 0x1cac06e8e0f0d76 0x2462157c10d021e 0xc8c1d3839b179a 0x2424229450f8606) (w 0xabc4308e6d0cf2 0xc0c714850f0642 0x1adc35886bb095a 0x434087872b1c1e)) (q (w 0x110411742af884e 0x242623286788e57 0xff2157ccad055d 0x11041a384c11c52) (w 0xff248cc22f0452 0x2d0e20689ad1772 0xd141a382b70df9 0xe1431142b78612))) (q (q (w 0xd241f543458696 0xff4260844113be 0x24640e8828904ca 0xff665686b70dd6) (w 0x188c5e686611985 0x10244ef83471c52 0x1bac71384c10882 0x1adc216872707fa)) (q (w 0x30c3ca8427195a 0x43408784d9055e 0xff625687231152 0x12b4430865d02b5) (w 0x109c5a1415b8a12 0x4340878795095a 0x136415780c3195a 0xff439188a9095a)))) (q (q (q (w 0x130425087fc87fb 0x30c1fe802b01b6 0x1c8c45484d9055e 0x38a433140db895a) (w 0x13b4357831d0736 0x10fc204822f0a46 0x13640278cad0882 0x329c44642af895a)) (q (w 0x21e444a8ced063b 0x13142758d4d16ba 0x13c65682af0982 0x12b426c84271152) (w 0x149c1f486ae855f 0xff60278cad087e 0x2d7443c831d1129 0x13ac1fe84c51a9a))) (q (q (w 0x109c0278cad095a 0xff66ae84c0863b 0xc7625682e1063a 0xc1c3318d7f0649) (w 0x13142568e611986 0x13b427c8b5d1a9a 0xaba220c427095a 0x12b445484d9063a)) (q (w 0xabc27d83fc855f 0xabe06d84ad09b2 0x1ffc4058ca7100d 0x188c1c08dfa863b) (w 0x198c730871f0a42 0xd1c7148427089a 0xb840f7831d112e 0xa4117822b09b2))))) (q (q (q (q (w 0x12b445487950046 0x13e427684eb195a 0x12fc06d84fd09f6 0x1e521c0c2af0186) (w 0x1304292802b033a 0xac3ba44a1895a 0x12b445484c109b2 0xe042504661995a)) (q (w 0xabe06d82af0186 0x1adc358850f11e1 0x22a425684d9009e 0x193406f80d7195a) (w 0xabc25681c51712 0xe1c1f485268703 0x1bbc10183490182 0x2e94240873f0db6))) (q (q (w 0xa9c0278b830b66 0x185c29682e1050e 0x28445c3822b0c3e 0x1e5401180290f96) (w 0x32b427684f909fa 0xe0406182af01b6 0x30625684d91152 0x30c06084a101b5)) (q (w 0x56c6fc40c18702 0x13043308523082a 0x30427d87d316ee 0x22a405e84d9009e) (w 0xabc06d8cad095a 0x21c2060c3810186 0x10bc66140c38d42 0x12c44240db8812)))) (q (q (q (w 0x89e206822682b7 0x137402680470455 0xe4695415b82b6 0x6fc1d9832a855f) (w 0x128608684dc8703 0x190429885db1c69 0x10bc03584488a1f 0x198e08e87868b67)) (q (w 0x1d4236dcced1119 0x18b42a646ef823a 0x1dd62b8854c8e47 0x79a3cac10d1695) (w 0x57c1f647cb8b86 0x14c43ba488582c6 0x9fe043827e8eeb 0x1d9a44bc08712e1))) (q (q (w 0x21c1ea4767810e 0x1816043860487ab 0x2702478c0871301 0x21c4b24919810e) (w 0x24ae043892a92cb 0x25a249cc0871271 0x21c5764969810e 0x26060438ae692e3)) (q (w 0x2c7a4e0c0871619 0x21c0094ae7810e 0x247e043891e8027 0x7200cc0870031) (w 0x21c5ee401d810e 0x2c360438be095db 0x184a58fc0871819 0x21c6aa4613810e)))))))))) (q (q (q (q (q (w 0x2d2e0438c329687 0x34c2533c08714cd 0x21c5e84b83810e 0x2e960438e16970f) (w 0x26324dac0871369 0xc241a24087810e 0x26365bb8894868b 0x198a5e8c28b03a1)) (q (w 0x4543a84bdd822e 0x22ae45587fc97c3 0x1e12606c0130f55 0xd241144c3394c6) (w 0x34c61e887009a57 0x19e26aac5db1a7d 0x391a547cb31151e 0x381c2e44b31895a))) (q (q (w 0x5fc5e1868908fa 0x1d5a6aec6650786 0x1d426bfc013003a 0x643ac4df9803a) (w 0x357270ac013003a 0x2a3a70bc0f70346 0xc0c6b54a8f8b46 0x76c2bf8c5e9c4f)) (q (w 0x7400c8c0c98bf 0x1a6034844a981b 0x38a60dc81b50675 0x155271acd651be1) (w 0x38ee2bf81d70b76 0x46c043c3df010d 0x4c00e873c9cc3 0x39d61f0827e9ce7)))) (q (q (q (w 0x10a6a4cb9d1a91 0x12c26e4e9b8116 0x3ace30d83229d53 0x37e266ec57519b9) (w 0x37c26fcc0130032 0xeac6b283230a76 0x35c713830319d2 0x3ae625684c10986)) (q (w 0xc8c6f8828307d5 0xe6c1d387009d77 0x3b3675986769d8f 0x1372768c5df12d1) (w 0x1e1276ac10f085e 0x2b0c43b4ed7994a 0x24404985c89db3 0x23c276dc17f0d12))) (q (q (w 0x68c3c64edd87c2 0x68c0d3875a9dbf 0x3b8e0118b329dc3 0xd6a772c1a30f01) (w 0x172449c84550416 0x1a245f681d303b6 0x26244c78bc31c26 0x1994321830d0786)) (q (w 0x263e6c987e29313 0x33726c9c39f07d9 0x2f744c04cdd83b6 0x3b9e3dd81d303b2) (w 0xf7449c89191225 0x23c417480ae9227 0x22c0bc817f030e 0x3ba6271895a830f))))) (q (q (q (w 0x245a775c0a3015d 0x3d43c34917823a 0xbc413f4eed81d2 0x53c13f4eef85d6) (w 0x23c40bf817b0122 0x3bce37281ce9de3 0x11a277ac1db1c25 0x76c76d4ef780f2)) (q (w 0xf0c19c833f0c62 0x3bee20684409df3 0x1aec29c85d30c45 0x109c77d8d0e8a73) (w 0x177c30844418882 0x11b41dd89691dde 0x19942de86830d0a 0x13ec25684408ba7))) (q (q (w 0xc945ed85388883 0x136229cc4c5064e 0xd921fec4ad07fa 0x202c32180f71226) (w 0x1fc43ea88210f36 0x24dc3eb4365924e 0x2072308c7d90f02 0x1a840cb81a9144a)) (w 0x191c4c4891d1d92 0x6858cca 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1182075622925584638699248678375628351238979588),(4,1139548152262303761),(5,1805979735667294212),(9,1671301),(12,1671303),(14,1671315),(15,702641815212294172),(25,846777897163235461),(52,43985162870791),(67,6789226072426266509462),(86,56630687752199),(96,5839167529),(97,141304223629408),(101,100067639189659),(109,262470492369558261266127536146),(165,495452590638030889),(173,391858250309730311),(174,34088081924117),(180,1652879341253935148),(195,344402312522002174164126464620489035808901),(196,990878239818940556),(200,1319612968828518444),(213,105181121517887267174752284),(214,8781695141208258961583),(215,9224227824150620070045),(216,136905372786872),(217,136905372786914),(230,10773132750418941878276),(231,10773348923201055662084),(232,10773348927599370608644),(243,810742502202318980),(244,1026919682631073957),(245,1026915284316102788),(246,1026919682631049348),(255,10846928735012546469894),(256,10847144907794660253702),(257,10847144912193109417990),(268,819750800968704134),(269,1035923583082487942),(270,1035927981531652230),(272,279256165937225769),(275,77380586962747861326274601),(285,67627347927127),(287,56631426015279),(290,55531914371117),(293,9076653868809680478247),(295,463909248687333417),(304,815244451354149009),(308,1130524467044843668),(309,3910993502292410744876),(313,7969952807728293412997),(316,212945636320753039272520499204),(318,122406174453919455710953476),(319,102266259734690),(322,32040334703960659788636198),(343,98967322140813),(345,9335178522163913654413),(347,8032106581893267862889342724923406),(354,7047444454062500708488),(379,2287666511357753499685),(382,131953274978448),(383,136905372770488),(396,837769598330101906),(398,8117378108542367334452),(408,139104932921513),(418,441397847418920998),(428,855785096552431766),(432,828761848849604741),(434,76167861217419794969853980),(446,33539064520742),(447,128106796458149),(448,238715522013962260),(457,1153058409375260853),(458,1108009767241474203),(466,68725651234845),(490,74355727132377067843403924),(506,80273342496835),(510,53332488675413),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(521,7748456756011550802067),(523,11953940565911115702276),(528,116561924366468),(529,125358017388676),(539,12027736550504854511622),(540,1884359),(541,1630342),(542,990910679572062229),(544,2150175606465433851065698259214342),(553,15053020595190753755202),(554,923326993851793540),(555,4888516331427128422211278550925446),(556,1671331),(564,9150539924846748549256),(591,62129789739056),(592,391858252256043027),(595,563003284902903825),(604,14228807826),(628,68726255476821),(646,2150173130585465956269840052797468),(647,132506655170726),(663,138554573168781),(665,15436906723),(668,168796837382706830172427590960017418895366),(694,1071984270166769830),(711,6936804533558808641621),(716,119989097627488584571437060),(717,55531511914532),(718,32038969451241121964507145),(719,53330475032593),(728,13429734148748914294828),(729,47833319546887),(730,13429788191944442740780),(740,1080994217999302828),(741,1135039063399170220),(745,77380587593317786500538530),(746,1648379043718676526),(747,1648379043718479918),(748,1648378493358686254),(753,131957436235950),(770,636377351706831180215142916232),(773,9445818464106941382829),(776,9334809135724735299612),(777,633899657944423628239222882449),(804,62126568210473),(806,55531042127892),(816,3394592769462872801301),(817,824241754735673440),(822,37782953708079925550268453),(834,344402313394200262830180151439584263938102),(839,1157556511042060466),(852,1751936540138848260),(853,436895898602283028),(854,1769950938648330244),(855,230282539526695494737429979142),(856,1787965337157812228),(857,1026919676791791668),(858,1751958533056086060),(859,1823994134176776196),(860,3318039),(861,1842008532686258180),(862,7748447747163028619411),(864,3318025),(865,53332018634781),(866,3318029),(869,3252501),(871,3318037),(872,3350805),(873,3726656680788855595061),(874,119989023840511190087385094),(875,1153060608666992819),(876,3350807),(877,16107003945),(881,3318049),(883,3219749),(884,3252517),(886,3350821),(887,9297983254904349687932),(889,3252519),(890,17115798285296357108853676720672382980),(891,3350823),(892,1769972931565568044),(893,14352044320389790793794),(894,1783483730447679532),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(898,17614319690372888063741565640026431525),(901,454896551270432813),(903,3350847),(904,14610298722576773791788),(906,3252549),(907,3318085),(910,2515281263158786803703400460992540),(911,14942340130748496445506),(912,14610298737421724516418),(913,1130533264413204676),(914,22542538678277),(915,222108194734179),(916,117110270566547),(917,319793509916024868),(919,3219805),(920,55531176370196),(922,116561924366501),(923,1837536825943212090),(924,3219821),(925,80273342496875),(926,756685010740740136),(928,1026900988382969956),(933,954843394345042004),(936,1134987379439861884),(937,1080944183911415920),(938,80273342496854),(939,819735405523927094),(940,1035908187637710950),(942,139104396042430),(943,657604719426961424),(947,8523251547150365327510),(954,1085497268072390852),(958,99515802632276),(963,80273342496864),(970,47832917008403),(974,139104932790456),(976,824258248953725061),(978,6789163015433608151173),(980,140754200363192),(981,810728206269186100),(983,54429382639636),(984,9224493560170953719986),(986,626472924403049034315885871288),(988,1139543212245295261),(990,140754200363191),(992,125906229469331),(994,136904768684215),(995,1121523864859746468),(997,76473302878739515617616004),(998,37480722203630075017445425),(1001,68726255427661),(1006,486444288650321940),(1013,508960087428407333),(1019,567041827846159126976353247292),(1026,62128916897829),(1030,486444289657053225),(1037,123615875086332472095555588),(1042,454900949786730537),(1044,138548934582325),(1046,2150098844208105591415719610859524),(1048,2150098844208105591415721020260358),(1049,68915560935102388437680265),(1050,441403896880578610),(1051,16644669560),(1052,887309742778802308),(1054,29140279623709),(1056,1116972980930379896),(1058,8560329705973257527462),(1064,139104396042423),(1072,68725584339004),(1079,68727664844845),(1085,243207025671061508),(1090,51131451678741),(1095,100617462005910),(1097,8560329705973257527465),(1099,623994323909329235074650570885),(1103,6912925778),(1104,68726724984891),(1105,626473226892776360600414953525),(1106,9076653869361651949718),(1107,6936804533563372576901),(1108,5839167510),(1109,6442893364),(1110,6383316631413488566420),(1111,563009333223923780),(1112,563012082606972964),(1113,108313439240333),(1114,56630687858696),(1115,463909248217432086),(1116,6912925718),(1117,1071984270166614182),(1118,5838888982),(1119,77380587570808037050065044),(1120,34088551882774),(1121,140754468831452),(1122,50583374045204),(1123,6936791011218812985484),(1124,116558367064148),(1125,100617327706267),(1126,139104932954332),(1127,8707854093673298853940),(1128,139104932700348),(1129,60480052568134),(1130,990910679573217461),(1131,5839167558),(1132,8892186424225972928654),(1133,1153060609002873052),(1134,13540387581146570522690),(1135,140754468700348),(1136,101712879058984),(1137,1139547611433074904),(1138,101167352037526),(1139,824246703075016846),(1140,1080924390957080656),(1141,101167352135830),(1142,140754468831420),(1143,104465886945446),(1144,1139514621251829917),(1145,855770251199168654),(1146,81919253839900),(1147,1112492474403037332),(1148,828748653166493832),(1149,30240126828564),(1150,307042076661112988414421516332),(1151,1432179319677280302),(1152,959359089606295592),(1153,819737051435286580),(1154,1116974629257904180),(1155,9445872508951536042172),(1156,563000536124137532),(1157,1080945831702069300),(1158,262470492037476332793191841836),(1159,74355727132375419045724295),(1160,959370087072440467),(1162,855785096552530070),(1163,855785096552456327),(1164,851279847053607069),(1165,623994626029900987564490457236),(1166,9445872513898734067869),(1167,77380587498732848208527522),(1168,101710597357608),(1169,972863841242349704),(1170,9335025395928627650708),(1171,101708449873960),(1172,833251696594714652),(1173,105015844151461),(1174,101712006660136),(1175,101716167950390),(1176,9445872508949925167261),(1177,47834460618772),(1178,1153060607123431581),(1179,139100503318685),(1180,105015642783906),(1181,990909029164671124),(1182,1139547611433074872),(1183,139104932921528),(1184,1044936279962443912),(1185,1153060607593250925),(1186,569516195697485668369336287366),(1187,1153060609606516829),(1188,828762948696850582),(1189,46733808001044),(1190,10134519894),(1191,563012082607030332),(1192,32989040254996),(1193,10805018672),(1194,1121512867863625780),(1195,136901613240372),(1196,454896551270432809),(1197,7969822195093433720965),(1198,486444290798026772),(1199,90712930852902),(1200,262468981064678267941168398340),(1201,3800484172986658922532),(1202,76171182117838041390874820),(1203,623994324093810174514053849224),(1204,1139514621721690274),(1205,130299711848496),(1206,959382182504931349),(1207,310770916827136005),(1208,77380587359119061139497122),(1209,32989040255012),(1210,11990861078954968186946),(1211,67627213692964),(1212,828762948898160788),(1213,9335097462319832735908),(1214,7674633757517434462344),(1215,34088551882790),(1216,6789226077374270161046),(1217,463926291520200745),(1218,486444291267928132),(1219,9224412492627606724791),(1221,454892702644117542),(1222,16912310364),(1223,614082339232430204792766988328),(1224,436895898602479645),(1225,68723033915412),(1226,62128917282848),(1227,53332488618013),(1228,833265998501306502),(1229,138000387637410),(1230,68723033899040),(1231,62125158744072),(1232,62128917102600),(1233,68727664943149),(1234,563017031214342189),(1235,11878760480),(1236,62128916791313),(1237,55531511914516),(1238,55531511914578),(1239,1026920776303419446),(1240,9445872513899875238061),(1241,846777897297813668),(1242,1040433780048076967),(1243,1121496924677243028),(1244,53332488224785),(1245,9224480046622017282195),(1246,62128917102660),(1247,67627213692996),(1248,6789226075725002719382),(1249,68725651431484),(1250,563000536661000252),(1251,55531042111558),(1252,141303955292272),(1253,508962289740324934),(1254,1026924631305814181),(1255,508962286787174438),(1256,1121499673590669445),(1257,828761849185280148),(1258,508960089911328797),(1259,6493974575108024533128),(1260,66497856775238581375606917),(1261,1121499673590669476),(1262,68726255132717),(1263,88255274414892394825711620),(1264,9335097462319832473764),(1265,436895898602676292),(1266,76168082578372321199407124),(1267,6510256157),(1268,589329282504707861550000562263),(1269,68725986992160),(1270,108308070047826),(1271,1153060609338491070),(1272,6715317457704702353462),(1273,30240126844950),(1274,45633423851542),(1275,8560320698775009263749),(1276,47833453846550),(1277,68727664902197),(1278,454892702174330888),(1279,8117414157133615890579),(1280,1108016365787996386),(1281,62870636653085369849487502),(1282,68725651243059),(1283,563000534983155732),(1284,72845455256526777146785932),(1285,8449599696438547349637),(1286,9224480046622218576019),(1287,7748434238013413949587),(1288,454917444138770437),(1289,8855229875236396712072),(1290,10805321808),(1291,62128917225501),(1292,436896998315434013),(1293,508960088904769543),(1294,828762947488743560),(1295,7674566190327676371077),(1296,1121531562716471480),(1297,8855229876885664153736),(1299,7010483410271739207822),(1300,62126433837088),(1301,972878685119103124),(1302,382838957232504861),(1303,562996686222671901),(1304,6510313501),(1305,8389402653),(1306,1121531562716471465),(1307,32988100558865),(1308,109411541114962),(1309,828750302433935369),(1310,828750302298693641),(1311,936835043887792261),(1312,1135011022027194523),(1313,75324130598982),(1314,11208360079),(1315,508940846780121105),(1316,936844941103202449),(1317,8255103046),(1318,1121531562716496053),(1319,53332488618001),(1320,62128917282833),(1321,76169374120719644240347284),(1322,68727060832285),(1323,130300517253180),(1324,68723637919792),(1325,136901949841586),(1326,68727060406304),(1327,1153058410315186389),(1328,1153058409308528856),(1329,1499317),(1330,8560320698774472663204),(1331,5192923329041194566386265514852509),(1332,130299712094256),(1333,62129655119889),(1334,563005484463439901),(1335,59380406312996),(1336,77380587633869427754893516),(1337,562997787881611284),(1338,562997787881807901),(1339,9445818464106941358256),(1340,7674638247921580048417),(1341,62127104729096),(1342,7674638264415596716168),(1343,562996688168656916),(1344,1121523316177813670),(1345,66497856833787026402869393),(1346,69823804902881143901438114),(1347,1062975421308764229),(1348,60480052568102),(1349,8412562077158187901096),(1350,9076694401758298259591),(1351,55617266090229096805867612),(1352,66497856833789775383339156),(1353,56630419439654),(1354,9335174000965120073796),(1355,495452588557656105),(1356,7969822201691711471749),(1357,1153060609605869629),(1358,8412525992279229759508),(1359,8412525993378942713876),(1360,563017031214735420),(1361,9076870067985174544455),(1362,563012082606833700),(1363,972878685320429701),(1364,990910679573217413),(1365,1121523316177961144),(1366,846777897163456669),(1367,62126970707985),(1368,633901771609009859605614600260),(1369,1040432681274720431),(1370,463918595072901142),(1371,66498779337617297264885796),(1372,846777897162416149),(1373,8117414171977224265876),(1374,9445872513900143747260),(1375,126458065109075),(1376,131948912369735),(1377,56630687973398),(1378,74960079208566763698167890),(1379,9076843046387410083975),(1380,972894631594852533),(1381,1153056760510832830),(1382,9445804949457486725286),(1383,1022420481855627428),(1384,13221101576),(1385,1022418282630906004),(1386,1071984270166999206),(1387,8449626707038779580580),(1388,43985028849681),(1389,8523224525002509566087),(1390,60480052453414),(1391,1135011021691650204),(1392,8449437547608159715461),(1393,1153058960070008895),(1394,9445872477612367298735),(1395,8892371076209278525576),(1396,8523251547150365401238),(1397,131951059410985),(1398,633901773896662832675353378978),(1399,66497856797758229383905413),(1400,56631627399206),(1401,56631627538470),(1402,1080961229026295973),(1403,6494006103054195196039),(1404,562996688168853533),(1405,7969952822021810364549),(1406,8560320698772593418404),(1407,972878686864015508),(1408,633901773527669423100053332116),(1409,1135032458745126981),(1410,125355601207437),(1411,1080968925809049744),(1412,1026919682966593668),(1413,7969952807730374058131),(1414,15302492357),(1415,563012082606669841),(1416,68727060865041),(1417,1035926876180766772),(1418,1787976885251260420),(1419,62126567981073),(1420,7859141737249454235781),(1421,1026939476591943827),(1422,98966516506685),(1423,64382089111547529435299997),(1424,6752319061932744146996),(1425,76473745654667421699965096),(1426,14831853600),(1427,8117526740522532208710),(1428,4612194980714644938793),(1429,62129655521328),(1430,4624934140076169162931527503552660),(1431,68726725304412),(1432,563005485268787285),(1433,62128917086216),(1434,8389484597),(1435,382843355748802580),(1436,2150190453584585897409895756611588),(1437,55528894341140),(1438,64079746868077093224218708),(1439,76473782309401008938549280),(1440,1126003273486475421),(1441,77380587633858430155210914),(1442,7584178224),(1443,5111761501465225093715592209531016),(1444,68726255394893),(1445,9445872507299181199522),(1446,53332421550148),(1447,454893802491289620),(1448,45633893752854),(1449,75319768064036),(1450,1153060607593251003),(1451,887303695062114436),(1452,26391299227677),(1453,463924642386993193),(1454,123314344747336099095494722),(1455,8117540287063797440645),(1456,34155881006742070077235208),(1457,247725470047715335),(1458,7674638256168923963532),(1459,77380587633867219133939732),(1460,1040435979809628310),(1461,130299712094288),(1462,53199119357155448965890183),(1463,563012082741321813),(1464,16912310332),(1465,140754468790447),(1466,564567156693471044646867304605),(1467,8389484636),(1468,1121531563320213673),(1469,68725651243067),(1470,68725986992195),(1471,307042983687519092713074475052),(1472,1080994217999040653),(1473,8892145892378209919121),(1474,90712461066248),(1475,76473265944715673285705885),(1476,7181475876),(1477,1139542110049312935),(1478,1112492474403037348),(1479,30239858483222),(1480,247725470584791078),(1481,277332120402534598015944507438),(1482,68725651152941),(1483,594282856124500891624589729940),(1484,8389361723),(1485,5192923328738667914020240177209492),(1486,56631425687559),(1487,463926291117498400),(1488,59380540940324),(1489,59380540940356),(1490,75262642858011976906588310),(1491,454917444944371744),(1492,56631627014151),(1493,77380587633793002971570244),(1494,15053092659383337893938),(1495,563009333827764284),(1496,53331616120840),(1497,108312969494662),(1498,26391030702085),(1499,15302492260),(1500,7181475908),(1501,9298131907781208539284),(1502,9076883578784056918182),(1503,1153060609002537133),(1504,139104395632813),(1505,139104395952316),(1506,62129655373895),(1507,2271899778577775274351287710793772),(1508,68725651497020),(1509,9076883579334148505766),(1510,1819512527466668073),(1511,1671254),(1512,10773389486384832880644),(1513,55530034888709),(1514,56631627382820),(1515,463926292258414633),(1516,8412688192243149996164),(1517,454892702778163205),(1518,100615448461408),(1519,815233455163998304),(1520,1134990128218931324),(1521,139104932954300),(1522,55531511930965),(1523,563012082606932016),(1524,16912310325),(1525,6509821969),(1526,103366442524835),(1527,1130504673687797908),(1528,9297978721614351212598),(1529,6789217039383924539477),(1530,563012082607071317),(1531,959366236432547868),(1532,8389492795),(1533,16107798640),(1534,68722698330144),(1535,68722698223645),(1536,609136625549358428175966994566),(1537,136905372795096),(1538,66498484090639526938181777),(1539,1153060609002741965),(1540,8892267488468502978700),(1541,1153058960071073967),(1542,13691682868),(1543,6493974569610130817159),(1544,110620808023233943598080039),(1545,6510207008),(1546,68726255534157),(1547,130307430326404),(1548,56628540227631),(1549,463901001544548359),(1550,56631426162767),(1551,463924644199129120),(1552,1765472634030112814),(1553,7674638256168252850309),(1554,32988368994321),(1555,88255311515560969450618884),(1556,1121527164670107874),(1557,1630359),(1558,846776247694729373),(1559,77380476935390587122073774),(1560,563012083211083824),(1561,99516271738908),(1562,92369111253032),(1563,7584186385),(1564,9224480046622151426194),(1565,9445872513900143747292),(1566,5192923331761425261500518847054021),(1567,563012082606833724),(1568,55531042029576),(1569,74356907728502485467431047),(1570,563012082606833717),(1571,563012082607030325),(1572,130298906689604),(1573,7584096288),(1574,7969822201690503389317),(1575,9335174030109896540343),(1576,1121528813937426616),(1577,508966138030718993),(1578,118759605018759),(1579,62129319985231),(1580,1049447026616762533),(1581,972878685320413319),(1582,9445804949456949657751),(1583,72846230123373860933148820),(1584,68916630859771112412479620),(1585,68915560935102388437680260),(1586,62870636653085369849487496),(1587,56630687875110),(1588,8892375604550803300525),(1589,1153058409375654072),(1590,1153058409375260841),(1591,1153058409979633848),(1592,1062977070912282788),(1593,83722024154955344087973954),(1594,9445854497302611009720),(1595,463901001544704022),(1596,6912925781),(1597,6789122481387224572037),(1598,1121526065091354820),(1599,450660955346235410771977764998),(1600,91816133959767),(1601,9187519006128649724039),(1602,9335174032860353700024),(1603,855785096552300583),(1604,136905171460325),(1605,1153058409308528824),(1606,307042983687519092713074475045),(1607,9445854490153905987752),(1608,55531914567716),(1609,56631627522084),(1610,68725987041312),(1611,68725651120160),(1612,9335174032860353331369),(1613,9224480049372071608498),(1614,563012082606710825),(1615,1135037410910355612),(1616,7969952809929598738592),(1617,544758000333941088814342766726),(1618,62128917282845),(1619,139104396026076),(1620,712771),(1621,1031427680908943508),(1622,67),(1623,9194487876),(1624,29140413816852),(1625,46732801359901),(1626,46732935602205),(1627,9335178530960543547549),(1628,139104731668655),(1629,1121499673456427156),(1630,828755250236260497),(1631,972894631594926228),(1632,68723637919776),(1633,17614096576441723279861470218716069894),(1634,1153058409979633880),(1635,633901773564490841007171281028),(1636,76473118411324070242320516),(1637,81917643235378),(1638,30240126771220),(1639,81917307691037),(1640,8449437547608159887508),(1641,959382729979379844),(1642,990910679572709523),(1643,32988570296337),(1644,972865490509692949),(1645,1153060606586691772),(1646,1040457421158785193),(1647,7584202769),(1648,1153058410315055285),(1649,1135039063399170237),(1650,9187586561223779877033),(1651,62129789599785),(1652,68726725247029),(1653,68723033915428),(1654,7584178217),(1655,62871706577752443885592712),(1656,72845344589573134576918664),(1657,121510263562405),(1658,1062977070777794597),(1659,53329871110173),(1660,53330475188253),(1661,83016819294246),(1662,71335183677961896854192325),(1663,70126220762173494038659208),(1664,76473782453557429774450736),(1665,100617260679318),(1666,116010759012502),(1667,131953542955062),(1668,53330340872209),(1669,828750302433837077),(1670,1648379043718479911),(1671,17614319707706164455336192668613386246),(1672,1153058410315030712),(1673,1153058409979240617),(1674,136905372795064),(1675,22542404427784),(1676,563005483322351657),(1677,8523224525002509721750),(1678,959367887847833764),(1679,136904768659639),(1680,9335174032860353716408),(1681,12282306726),(1682,60480052543575),(1683,121502813577301),(1684,1153060605579944047),(1685,2324537477657939705879),(1686,47832447107094),(1687,14228750420),(1688,14905446627756328017964),(1689,60480052568151),(1690,954849442665644116),(1691,17614360195764021198591594200123359236),(1692,8449455565305607004329),(1693,1126024165750923442),(1694,8523251547150365376678),(1695,1071984270166999238),(1696,1085495069048881318),(1697,71335183677961894102401192),(1698,71335183677961894706446504),(1699,1139534964633034930),(1700,88859848212345678522023959),(1701,1040457421293019305),(1702,15089819494550180372486),(1703,563003285440069692),(1704,959366236768223379),(1705,47832917008406),(1706,1085495069049110726),(1707,6789194545579405975685),(1708,972863841108033671),(1709,9150539924846748549268),(1710,76472970796814341418229908),(1711,563003285574426684),(1712,8449626711987856973988),(1713,9445818463007428714545),(1714,563000534513369133),(1715,131957436235919),(1716,138551150149807),(1717,391858251249369095),(1718,9445872508950931742893),(1719,56630687997974),(1720,10846928735012546469897),(1721,138550612820022),(1722,130306356584580),(1723,8560118013149324804231),(1724,563003285440167968),(1725,954862087519248519),(1726,62129185644621),(1727,112162400944182),(1728,57128534157826009028919432),(1729,1121513419298078901),(1730,47832447107091),(1731,100617462030469),(1732,1648378493358686247),(1733,950360688592978068),(1734,19949194611137382822494212),(1735,68723637747741),(1736,563003281882980369),(1737,68723637968928),(1738,1135008823070654518),(1739,14315123789751604518916),(1740,131399223705680),(1741,8486249953917439901831),(1742,563003285574426644),(1743,8560329705972250779782),(1744,7859128213254553370771),(1745,8560118009301302583429),(1746,1121528813870293176),(1747,11769500150070453567554),(1748,1044962120431952038),(1749,9076653871010986516646),(1750,1121523865061089449),(1751,1153060607592603709),(1752,131957302001805),(1753,131951059804241),(1754,824241753930367072),(1755,563012082606768164),(1756,10134519904),(1757,13691387920),(1758,68725986992208),(1759,215421516141055859897210675204),(1760,62127776063527),(1761,68727664771117),(1762,891803995751981191),(1763,1022438075987951764),(1764,6510190624),(1765,68725986926624),(1766,1121522215793647785),(1767,119311306784854),(1768,9150292207624044707960),(1769,8560118013149794607239),(1770,1121524411662123108),(1771,1121528263174127700),(1772,1139547611097129129),(1773,1116979029250982008),(1774,10134151250),(1775,252559716987521837668862312452),(1776,12876304794493026664514),(1777,20605184100368234344513846969725632540),(1778,262463237744553761983627837444),(1779,1652857348336697348),(1780,136903760986196),(1781,609138438975003848568770707606),(1782,6789194545579406164113),(1783,1134986279256858705),(1784,2028404386586195586886435954900998),(1785,262460819745340580137078677510),(1786,1671264),(1787,262470492037476332790507159556),(1788,16913105020),(1789,14905446626106859135008),(1790,47834125164612),(1791,53332153065540),(1792,77380587570803638198042780),(1793,454892702778335252),(1794,8560118009301034123397),(1795,8744747577974843482260),(1796,116010960257179),(1797,8707908163811694452869),(1798,5839142991),(1799,382836208453361669),(1800,103915929854108),(1801,846777347407683748),(1802,15436709990),(1803,1139536064815734941),(1804,562996686692458525),(1805,1031424932129947781),(1806,2150158272886700103058918511525892),(1807,8117526774614708363397),(1808,4612194980716322660393),(1809,9076870067985173766183),(1810,5838651411),(1811,391858251249393671),(1812,101167217795220),(1813,68725987041360),(1814,9076870067985174806567),(1815,29140078370836),(1816,1630345),(1817,1463728156904374316),(1818,20771215902900592399545999120702521350),(1819,454892702644117512),(1820,9076870068535266394247),(1821,1085493417432424617),(1822,3136189716049103593478),(1823,6789217039383924580437),(1824,972878685320405128),(1825,47834259185683),(1826,463904850171043881),(1827,563005485268770898),(1828,243207025469734916),(1829,319785261900906500),(1830,20771479616327491572077834781940203566),(1831,463901001410486280),(1832,7305658333200229924999),(1833,56630687957060),(1834,1153058959534121150),(1835,1085495069049135302),(1836,132506655170758),(1837,56631426146372),(1838,16322454104337234301960198),(1839,549493036447842323),(1840,828762948294221986),(1841,121502545084448),(1842,855784546461073558),(1843,76169189653278907144962212),(1844,13429788191944442880044),(1845,2150158270771006118244577152786476),(1846,119688268305299409180672066),(1847,68723436593188),(1848,2150190453584401461496005454520324),(1849,112161461420072),(1850,105015844110498),(1851,309517049676330112222436499502),(1852,463926292661051433),(1853,6912925734),(1854,3173137230899041058820),(1855,6912925747),(1856,1121499673456312477),(1857,56630687752233),(1858,11208024151),(1859,18777597050402363529304283675741339692),(1860,828755250706014353),(1861,7382818903),(1862,959370087072440498),(1863,486445391383273513),(1864,7584096348),(1865,463926292795285545),(1866,50583374045252),(1867,59380406698069),(1868,9298131907781208932548),(1869,59243416400319521383055493),(1870,34088820334630),(1871,122407539720160235898421252),(1872,1643872141999194156),(1873,262463237744567271133242507268),(1874,55528357437448),(1875,463926292795170823),(1876,391858249034440711),(1877,17613609726801645310645872814238875652),(1878,62129655382057),(1879,68726724976693),(1880,76171551124786456408473790),(1881,67623992074276),(1882,436895898468458528),(1883,2292174755704676234238832587186220),(1884,309512818325312516277162909736),(1885,2028404387190916764624879892971526),(1886,262474118076930293647676858374),(1887,12818284576),(1888,982950687764386498554651525143),(1889,8117540287059636330629),(1890,972863841108107399),(1891,1819512527668027438),(1892,74961223050838713706979478),(1893,454910295635566633),(1894,563000534983155748),(1895,67627347927078),(1896,9335138000211553984674),(1897,43985163067409),(1898,47834259185671),(1899,6715317466501063868470),(1900,8486529149602854748182),(1901,42041906563379013144303608042341171345),(1902,1139515721770090653),(1903,10805313564),(1904,10804756496),(1905,508960088770387973),(1906,92369781587996),(1907,6789226077374068858976),(1908,74961223064349512589090949),(1909,6494042131851214160008),(1910,86321663098976),(1911,1085469776657326242),(1912,626464157218677832465591206033),(1913,14315123785353289572356),(1914,1031427681043259561),(1915,74961223064349512589033607),(1916,42041703689752075433236790510676508817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751670,get4 s2751670 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751670 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a43d5820b11c9 0x1fcc0d18d5b01ea 0x42c32384bb0d0a 0xf040e98e128d0b) (w 0x1e143c1877f1302 0x249c1b286110d0a 0x68c76443658216 0x1fc43cd880b0c23)) (q (w 0x6439e46858216 0x53400487610116 0x5ec0bf85c10fda 0x3dc70b86890d42) (w 0x1f5c772891d0786 0x1842489c6650f02 0x36c262491d8c8e 0x168453388009313))) (q (q (w 0xa42a085430a5a 0x13ac65684bf1b1a 0x1a8446d8a9d0f46 0x13640278807063a) (w 0x244c48e810d095a 0x13f41b286470d0a 0xff427580c109f6 0x236e25d88a90216)) (q (w 0x23c434a80a311e5 0x363234ac1a302f6 0x13c65684bf1dc6 0xd9408684ad09b2) (w 0xff427584fb09fa 0x236c4c488a90182 0x13b425684d9195a 0x13f427d8365021a)))) (q (q (q (w 0x30445483fd09d6 0x7400c801e86cb 0x1a842e988db8026 0x204234491d8efe) (w 0x1e5c0048ee10eb6 0xd943c18371123a 0x12ec34286651226 0x22a408580c10c8e)) (q (w 0xff427e84fb09d6 0x18c41068c2e86cb 0x190c1ef88eb11ca 0xff4220836488d3) (w 0x32b445484d9009e 0x25a43434365895a 0x6dc4a487a687fb 0x330c26244418372))) (q (q (w 0x119432e8cc28d0b 0x19841d886790cee 0x32b426184c1017a 0x22a425684d9009e) (w 0x1f8c308878c8cc3 0x1d7a489c6470976 0x20403f876f0f82 0x344342491d80f2)) (q (w 0x42c06089128d0b 0x198633085091152 0x1ff24c4c14d0f55 0xf0419b46618cc2) (w 0x1eec18689811dce 0x174c6fa498186e2 0x174e3dd80c310e2 0xf441e78b590df9))))) (q (q (q (q (w 0x1db42e982e5162e 0x263c13086b1032e 0x130448980d10056 0x204c086810f0986) (w 0x21d4454810b1302 0x191c25684bb0fc6 0xd943308cad0182 0x299e58984d8944b)) (q (w 0x28961b28a250ff9 0x361c19d80c50cc5 0xdc41868ee71302 0x21a420a86b08cc7) (w 0xeb465584c50dfa 0xf3c1f9839902c6 0x1db458b82e507a2 0x263c13085d3032e))) (q (q (w 0x32b432384ad0976 0x3043f186631026 0x244c28384f50d0a 0x42c086810f09b2) (w 0x21d433188131152 0x32b406084ad0fc6 0x141e377882089eb 0x28941b2866109e9)) (q (w 0x36a27ac3650ffa 0x12b419284c5060e 0x109c736466190c2 0x37c3588e3d1d72) (w 0x20ac1d58661017a 0x1a22330c04f0182 0x1abc1cc8df50b8e 0x1eec04386651056)))) (q (q (q (w 0x13ac409836b0216 0x21d471e84c3098a 0x12b426c804f0cc2 0xd9445480c10fc6) (w 0x3bdc776466389ea 0x1a1632384bb1ab6 0x30ea357c3a70e15 0x1bbe33288710186)) (q (w 0x15b443885cd19bd 0x8f4435876d1a82 0x4fc21682510102 0x191c25d80d109c6) (w 0x3b7c21280c10fc6 0x2eb211ec3031966 0xb421684e70d76 0x131447d853901b6))) (q (q (w 0x3b7c342823d0986 0xc0c0868cb30f1a 0x136402786610cc6 0x20ac3f188a90216) (w 0x13d41b280c1095a 0x8f618a8d1a81b7 0x17646c483d112fd 0xd9600c8e7284a3)) (q (w 0x2c227ac0191afd 0x17442f945398146 0xf4416a83f08cc3 0x23c455d827e8cc7) (w 0x26c31882b28d0b 0x5fc19c8ef903a6 0x34f2159c8a7067e 0x46409e470b841a)))))) (q (q (q (q (q (w 0x1e4129491380f2 0x103c70e4981840e 0x117c22343f787ee 0x23be49c88ee88bf) (w 0x34406e8edf0279 0x15fc2db8722931f 0xa2c2fa47239876 0x2a7614d827e944b)) (q (w 0xc9c1928289039d 0x8342ae88829577 0x2d662ca859303de 0x352c5d6ce9710f1) (w 0x164c2c88d251106 0x30406d87e90b2a 0x103466e88789987 0x16542c98d251106))) (q (q (w 0x101c06080db0fd2 0x21e40688cd09aff 0xc046bf8bb9098a 0x1fa42ca85970c46) (w 0x36c40184ad0182 0x3043f4880306e2 0x28e44a44bb981b6 0x20645ac83011986)) (q (w 0x12b42cb86230606 0x3043f48bb90b2a 0xc0c060892d01b6 0x165425685970c46) (w 0xf52060c0db1772 0x10ec2b540db8236 0x22224a4c57b125b 0x2c0c2a04a39913e)))) (q (q (q (w 0x42c4544b599102 0x330e0cf85269773 0x3346011802b1665 0x2e360e98d811719) (w 0x130a6bfc69f11bd 0x15ec6354d8189f6 0x36260eb89e09b0f 0x384e08a81191081)) (q (w 0x2d0270ec5dd0ad1 0x26e25a0c27f1336 0x38fc43949b9833e 0x3443984e3d8182) (w 0x3a5e06088729ce7 0xf0c30888a71c25 0x1e6427e8be4914f 0x30425d88a71d73))) (q (q (w 0x3b2627e89ac914f 0x30444e88a71d2d 0x10b444448a79c7a 0x154c20389c49c7b) (w 0x2b4c18783cb053e 0xe6433581db0676 0x68c7748e129dc7 0x3b8c19f46118c22)) (q (w 0x12ec3088ac503b6 0x21fc74b84ad09f6 0x2db2308c0c1114e 0xf0c5564ac580ee) (w 0x16dc2bf854e955b 0x3b8e27588c496db 0x1e62773c5c304fd 0x21cc0ed8aad13ce))))) (q (q (q (q (w 0x3ba6060889d10fe 0x3ba24f0c9e104fd 0x2782308c8a70c22 0xae44b48d39159e) (w 0x1d5a453c25904ba 0x178461449e1822a 0x2e8c4354d398af6 0x2de443885a31a72)) (q (w 0x2b4c2068d4f081a 0x38a419f89190732 0x184407b833b0c56 0x2de445888709dd3) (w 0x3bde2568e470c76 0x3bda5a0c9191681 0x3ba63088ee9037a 0x12b47238a6d0f19))) (q (q (w 0x1e43a84a6d9dd2 0xa46df4ee980fe 0x2b4c69c89189b7f 0xc3c6164ef7867e) (w 0x2d62616c91904fe 0x74c6168d390a56 0x394c4458ef7037a 0x18ec5bc889b0932)) (q (w 0x14d458187d501ee 0x3b243cd4b5990ea 0x12b4536887516b2 0x4543a04a6d8c22) (w 0x153c23a85ca96b3 0x160417f8c2d8aa2 0x26e43b74ef790d2 0x97277dc2e91df3)))) (q (q (q (w 0xafc0a3869d0c96 0x10c12981710586 0x3bec4c0874100fe 0x18c41cc8d4f080e) (w 0xcec315831109f6 0x3dc714833f1232 0x5c42c08c2c82e3 0xefc3158ef716f2)) (q (w 0x3dc19f8ad30676 0x2476527891c82e3 0x4f277dc91316b1 0x3dc0d18efb123a) (w 0x18ec5bc887d0932 0x76c0ec886909f6 0x5c6536861102e2 0xcec2a7830f193d))) (q (q (w 0x76c2c08cab15a6 0x2de4652887c923b 0x1e3c2848869193f 0x3bee19d891d0c56) (w 0x154477ecd750a9d 0x12b453f878c9dff 0x12b477d80d11b02 0x36063088a6d02e2)) (q (w 0x1424434863b193d 0x5c46c081db0f1e 0xcfa0b8ca6d0c22 0x21d264fc0f71232) (w 0x1e6c48e80d10d56 0x97412c82b9193e 0x16040ed87c11dd2 0x29b40b887d51102))))))) (q (q (q (q (q (q (w 0x1e420b8c611095a 0x312434146ab9d92 0x13ac4d6491d8d3e 0x103448ec52d123a) (w 0xcec31884ad10d6 0x103448e86aa94db 0x15ec48eca6d095a 0x29b619d8631155a)) (q (w 0x82412c80791291 0x18ac3188a6d123a 0xcfc569833b12d2 0x21aa48ecaad1c52) (w 0x39cc48e46ab8d56 0x21a450b887c923b 0x18ec556878f1932 0x1a7c558491d923a))) (q (q (w 0x103425686ab0786 0x6f40b886111926 0x23442e48be28d57 0x5c4355891c94db) (w 0x15ec49e46ab8c22 0x1aae30881710d56 0x39cc355863b0c21 0x74c1e18a6c8d57)) (q (w 0x21a44f3878f1932 0x184448e86ab0c76 0x250445346ab82e2 0x101466448a783b6) (w 0x1f04453807f00f2 0x12ec355858103b6 0x9520b8c1710c22 0x1962308c20905d2)))) (q (q (q (w 0x3392355c5830d4a 0xfc6ba491d8c7a 0xcec01fc5510a9e 0x9fa49ec6270c56) (w 0x74c13f4ab1854a 0x332619c833f061e 0xbbc5624ce59232 0x35d60fd855c958b)) (q (w 0x16a47264d818ba2 0x39ce08a87aa9c9b 0x1ffc2568e470ff9 0x3bee0b8880b02e2) (w 0x235a74ac4fb1d29 0x17345b54f019626 0x101c7808c8918fa 0xbfc40384991d2a))) (q (q (w 0x202477d880b0ffa 0x272a5b5c0c102e2 0x2de46c388071626 0x20245b5863b0d3e) (w 0x5c43ff87fd0182 0x272c2c0893e9397 0x5c45b580c11012 0x272e5d584c082e3)) (q (w 0x23825b5cdc11bbd 0x5c60608171043e 0x2eae2fa84830be1 0x9fa6e0c42112c9) (w 0x11e428e4efb861e 0x3c1631d8b789e07 0x1502783ccb911e1 0x3c2631184c5063e))))) (q (q (q (q (w 0x168c20689bf1541 0x1932786c3ab1e17 0x43c6ef4f0f81a2 0x2f8608c8be09e23) (w 0x2bf60eb8afd04ad 0x37f2789c1ef069d 0x353425f84530916 0x1414279832502e2)) (q (w 0x13ce0b883030756 0x1940508cdf0ef1 0x37f610689488a0b 0x278278ac9391749) (w 0x10346a749e18232 0x22741d5887f1e2f 0x3c66060887302e2 0x13742128e571c79))) (q (q (w 0x38f62bf84ad0216 0x38ec72bc4071a9d 0x3043e8836b010e 0x2044dc87789c77) (w 0x12ec27181a3027e 0x3443cc80c110e6 0xc0c5038a2f1e37 0x3c6471e8e3b103e)) (q (w 0x1a9c43983ab09f6 0x38ee0b880c1113a 0x38f64348f0d10e1 0x5c4786c3ab1e2d) (w 0x13742178e349e33 0x20541818a0701ae 0x13ec656821f1e32 0x12b40b883ab0216)))) (q (q (q (w 0x1a8c08d8e3d1e3b 0x22ea78fc1711c76 0x83468d83590d26 0x38f671e81709a37) (w 0x281c0688cbd1df1 0xddc0b883ab1e32 0x3c7c3518e3d09f6 0x2a342004ef99c76)) (q (w 0x346e2bd8d1a9e3f 0x3c8624c842d138d 0x272408d8d1b1116 0xddc77c888110ea) (w 0x37fc5ae4f239c76 0xf3c7354f259a9a 0x3b5479284c49cd7 0x26b4792c4ad081a))) (q (q (w 0x210c7924f27895a 0x12b44d681711042 0x220443a8f231e4b 0x19c4c74ef99df2) (w 0x3ca60d187a49e47 0x259e23a807f12cd 0xc542a8854f07fe 0x75c4758d770c6a)) (q (w 0x160417f8441010e 0x38ec77c811b06da 0xa5412e4f2b8682 0x14c40ee854f1dee) (w 0x46408a886b0f0e 0xddc32b812b1ade 0x14d4085863b0b02 0x29ea77bcef91c76)))))) (q (q (q (q (q (w 0x32f409e876d00ce 0x28bc3c68edf1dda 0xc92796c1710606 0xeac1818079131e) (w 0x8d42a84f2f82e2 0x13042988949080e 0x10bc21684f310d6 0x3cbc7768f2d027a)) (q (w 0x18ec35188711dbe 0x1e342c084ad06ee 0x3bdc0b88303145e 0x32b477c8e3b1026) (w 0xae410e44f39e56 0x3cb612e82591def 0x3cb40ee8d6f0eb1 0x3cbe0858119022a))) (q (q (w 0x4545d9845512c9 0x14c45a381dd0232 0x195c09589411e5e 0x16041bb863b0d46) (w 0x25067958e3b1df2 0x34465e8a4f0ec9 0x207424c84fb118a 0x1dc2527c6a306ee)) (q (w 0x43c71a4b479372 0x35c181821f1ade 0x13ec0b883ab140e 0x281c0688cbd168e) (w 0x2ece27d81710756 0x2ecc71ac6911911 0xddc6568535149e 0x38ec79584f31282)))) (q (q (q (w 0x38d477c44f39df2 0x31e444549419c76 0x16c2279c4f31282 0x3c6c50349419d42) (w 0xeac06084ad1322 0x293e5dc84fb02e2 0xdac043826d08d1 0x22745278e9688d3)) (q (w 0xf6c1b14a4f8182 0x48431f8dfc87b7 0x13cc6898a4e9bfb 0x38ee2c08c6c9a27) (w 0x296a750c36d1b0d 0x391c4354ef987be 0x42c22084689e37 0x12b478d83411ade))) (q (q (w 0x293c1b684f31d42 0x227c43b44699a26 0x12b42348ea11e37 0x11a62798a4f1c76) (w 0x42c2628caf131d 0xddc2068d6f085a 0x3c640b884ad10d6 0x6c471e4caf949e)) (q (w 0x6c271ec53506ee 0x3c6471e4f2b86ee 0x1ea2657ca4f195e 0x21a43d4c58106ee) (w 0x3c662c086529c7b 0x1ea440a4f2f8c76 0x2ecc78c8f1c8f53 0x293c27983770c76))))) (q (q (q (q (w 0x32bc71e87a9195a 0x361a3d4c4f3149e 0x293c3d48bb386ee 0x226a234c46909e6) (w 0x22044458d131e42 0x293c43a8e3b1d42 0x21d23d4c46909e6 0x1ea623487a91e4a)) (q (w 0xddc3d48f2f1101 0x11a62348a4f09e6 0x37da279c63d1291 0x379221ac4350866) (w 0x18d42b747a983fa 0x293e0cf8bea9293 0x5146ad80791ba1 0x1e640d1895b1c26))) (q (q (w 0x94a4adc4e31322 0x20447781d705de 0x12ec4ad887291df 0x256e0608171095a) (w 0x1de258bc19f162d 0x3c9a5f5c081149e 0x32be0b880c1107e 0x3445f58bb9027d)) (q (w 0x5c44c887990346 0x2aea5dcc0c1095a 0x24cc20786a90dca 0x2ee4454810f021a) (w 0x12ec74b84e3195e 0x24bc181821f107e 0x24be0b880c112b6 0x9fa499c3e90a51)))) (q (q (q (w 0x73a4adc2ef05d2 0x1b9c35f4abb8322 0xf3c1e88de49773 0x32be21d856e97d7) (w 0x34c2629c2e518a5 0xe640bf4d13879e 0x37462e088369a63 0x24ba6fbc519106d)) (q (w 0x61a71dc4690d3e 0x2043d389e101ea 0x1c76249871c830f 0x14b4784865b1395) (w 0x1a1a4e5c4ad081a 0x361c4354ea191e2 0x272c71e4f0986ee 0x23c454a4e3d9e12))) (q (q (w 0x3ca43ac4f09881a 0x11f40bc8189029a 0x68c489868314e2 0x2d1c25280b49e3b) (w 0x3c74275851902ea 0x29b44f782c9057a 0x68c784826d07c2 0x2de46c387c30f22)) (q (w 0x2d1e29a866506ee 0xddc5a38dd5127d 0x1cc46ea4b4781a2 0x18ec5a38377127e) (w 0x38ec71e84ad1322 0x31e40b88469125e 0x32c0a68c3888d3 0x6d45b687ce968f)))))))) (q (q (q (q (q (q (q (w 0x2de6006842096db 0x37564358c8b10d1 0x21da71dc49b15b1 0x30e271ec5770afa) (w 0x1b5a784c01b0372 0x1b5e19f8cbb0a8e 0x147278ecbe50ffd 0x234434386d701ee)) (q (w 0x2a5a28ec66506ea 0x199434e8a978b9a 0x10ec6004f21885a 0xe061c088309e4b) (w 0x1f761958daf0fb9 0x15426d7c29703cd 0x15aa3e5c54d0f96 0x17842b44f2780be))) (q (q (w 0x3c0e78188ec9e5f 0x241c700846d0c29 0x26d479746158b6e 0x9fa483c64104fe) (w 0x199c61485dd08b2 0x26d62de85bf0c5a 0x2dcc2df83d904fd 0x1832700cbe30eba)) (q (w 0x29f2797c5bf0522 0x19146f54a7d85da 0x6be0d7827e9bd7 0x23c41e285df1695) (w 0x23b42de88369e63 0x17dc5a545bd8d42 0x321e49c8c868bef 0x15f42988cfd18f9)))) (q (q (q (w 0x189c6a28abc99fb 0x15f435285b70c4a 0x23b460588f09e67 0x153a79ac5b70cca) (w 0x17da79bcd43051e 0x19945b38f398b7e 0x1a94256864d0f7e 0x3ce463c87c296cf)) (q (w 0x1a943de857717c6 0x1a947848f389e77 0x1e3a79ec6650c7e 0x3c247984f3f97ca) (w 0x3cf434184eb1e7e 0x2d9c06e86651e76 0x1ef42bb85330c7e 0x23ca5b3c4bb0d4a))) (q (q (w 0x3cf44674f09829a 0x14cc5b38f1d09d6 0x19ac25d87bd0aee 0x3b8c3434b678d4a) (w 0x26443c78c0b11e2 0x19343df86650c76 0x3802771c6a5095a 0x26b279dc6a50f7e)) (q (w 0x23b435289b5128e 0x251e35284ad1e76 0x237e4d684eb11bd 0xf6473a49b5895a) (w 0x21dc31d8f211ceb 0x16fc4da87bf102a 0x251c4dac8ed0d4a 0x3c1c3c749478d4a))))) (q (q (q (q (w 0xe64765863b0f7e 0x26d2765cee301ba 0x1a9476589470aee 0x1acc54a87fe928f) (w 0x3126624860c936b 0x3cbc1c4827f0576 0x6cc2ed875d0a56 0x2b0a765c6a50aee)) (q (w 0x324c27e8a9f1b7e 0x32b425688011e3a 0x26d476587ff0fe6 0x251c3d187ff0d66) (w 0x1a9446f46b396ce 0xe644124947895a 0x1acc434840d128e 0x1cd2359c6b30ffa))) (q (q (w 0x18b42a6854f19b6 0x15f42db86a5157a 0x264479a87908e6b 0x1e124a3c4ad0f86) (w 0x157a4dac7a71e6a 0x7dc4f6854d0a56 0x16dc25689b513db 0x374352857d09d6)) (q (w 0x1ef44a3842d118a 0x2316352857d09d6 0x251e352857d0f79 0x21ac409842d13d9) (w 0x13ac25688c5128e 0x15f42db8b2319fa 0x255a462c4bb1e66 0x1a9432989478682)))) (q (q (q (w 0xf1c54b8f2e936b 0x1fcc79083891e6a 0x1e8c4008b13136a 0x3ccc67e8735118a) (w 0x1acc2db857d1646 0x3802359c6a50976 0x18f4783879f0d4a 0x12b44c887810f3e)) (q (w 0x1f8c35289cb0fce 0x14641b247358fae 0x2c8c3f189910f02 0x1acc3eb87350fca) (w 0x16cc68746b3895a 0x1cd620684ad1bfe 0x2316439883f1122 0xa5c0208cc70c29))) (q (q (w 0x350c2a6854f1e6e 0x18562db85710a62 0x18544dacc791111 0x1fbc25d88c510fe) (w 0x185635086b31012 0x1952359c57118e1 0x5da462c63f06de 0x178447842a18542)) (q (w 0x71440a87bf1696 0xf14192832b0606 0x2dcc47849ed8732 0x5e2591c687152f) (w 0x6164f7818d030a 0xfca0c6c5e11695 0x178c4f74b67833a 0x31c624785268bc7)))))) (q (q (q (q (q (w 0xdbc663c11b0289 0x33f60f889ce99b7 0x3b5435b8ec70645 0x33f418181c5095a) (w 0x2bfe1b78afe9a1f 0x6ba6dfc6671dcd 0x6be34485c31272 0x38062e085190d05)) (q (w 0x2644765c79717f6 0x21f4771c665095a 0x2f8a773c4ad0c9a 0x1e3c2fa85a113da) (w 0x286417084ad0c9a 0x3479249ed8932 0x32242e68ce69e0f 0x27b624c89ed1e3b))) (q (q (w 0x1f0c5f18edd13dd 0x173463c863b0f22 0x27b42fa85f30b42 0x3b9c24c82e11432) (w 0x3b8c113887c93db 0xf347224edd895a 0x89a773cf211dc7 0x2a5c5cd4f2f895a)) (q (w 0x149c291819709d6 0x344797878f0f7e 0x126478e849901ba 0x205477388769737) (w 0x161c3de863b1e5e 0x380470a4ee79736 0x3b9c63c87910cca 0x27b406e8edd1736)))) (q (q (q (w 0x148c2758b2293db 0x28643c086650f3e 0xc144864b238932 0x3b7644f87e69737) (w 0x27b43f684ad1646 0x2c8e2378a7093db 0x12b4773c64d10d1 0x19947008df49e5f)) (q (w 0x1e3465a88129e67 0x3cbc79985730f7a 0x1eec54b88de8f7b 0x1e3a46fc4ad10d2) (w 0x37425688df044e 0x237c799878c91bf 0x1ef64f687bd01ba 0x23c43438dbf0d15))) (q (q (w 0x1ac0fc822c91bf 0x36fe44f886a83f3 0x1ef64f687bd095a 0x1f8a591cb230d05) (w 0x1a2a3dec9ed0f7a 0x27b6478827f0b8e 0x127a1edc21307b5 0xc4c52d4f2f85c2)) (q (w 0x1ef2799c93904fe 0x3c7454f47bd8d3e 0x1ff42568a670932 0x18543de87d7100e) (w 0x23c42f08184953f 0x1a1c538878308fa 0x26b427584fd119e 0x1e8c3358f1d0ffe))))) (q (q (q (q (w 0x126431d869f0cca 0x616256880714ce 0x46c4f7856511c9 0x6143fe456587be) (w 0x1ef43eb8a9f01a2 0x173424f41858c2a 0x17840d647bd9912 0x299e2e78e86919f)) (q (w 0x1a2254fc09308fd 0x37dc743c665172e 0x3cee0df83229e6b 0x1a224ecc0f513b1) (w 0x37466fb86651ba2 0xe64256864d10fe 0x61440483a90f32 0x13140f38a869bef))) (q (q (w 0x15bc33e843b001a 0x24e42f0821313de 0x1f446e883c511e2 0x193443f85310c82) (w 0x12b440489910f32 0x254440f4991830a 0x37dc0c288091322 0x6144da818510e6)) (q (w 0xf6e32283da9323 0xe5c066c0cd0971 0x8b21cbc313130e 0x68c79a4a8780d6) (w 0x3743cc80d10a6a 0x20fc4488d0e9bef 0x5da687c0d701be 0x51c5a38e130062)))) (q (q (q (w 0x14c427181a30282 0x1fbc25d8d0f10fe 0x1e6406886151132 0x1994404899101ba) (w 0x6141bc881f0c82 0x343e03a8840968f 0x36a445d8c2b1cc9 0x23c449c85e10426)) (q (w 0x163443f8df7078a 0x37de06e87990fa2 0x4fc16581a905f9 0x10ec71884e300ba) (w 0x17841098a851856 0xf141de88f11272 0x12ec6fb85311ba2 0x3743cc80d10fa2))) (q (q (w 0x384c0188188877b 0x2dcc0a081470cfe 0x23c425d84e30346 0x1e640688b470fa2) (w 0x26441de837901ba 0x26d40c286151012 0xb246574031830a 0xec5ab42c9814a)) (q (w 0x185607c8d34877b 0x245a5a3c30d1c35 0x46c4f0491786d6 0x2d5e1b58d7693c3) (w 0x2db269ac36b1ba5 0xfec4b04b6d8376 0x35de6568d8c92c3 0x346a6c6c36b1cc1))))))) (q (q (q (q (q (q (w 0x38a46724d1b86da 0x2fb65f68cc899cb 0x3ce2664c6a11e61 0x38a41ea4dd18c06) (w 0x23be1b588ee87ab 0x10d26e9c5911c99 0x15f43da43f987f2 0x1ed62c98a66886b)) (q (w 0xaca160c2c10591 0x19142b242b38786 0x15960e289628593 0x305a0c3c1a5030d) (w 0x13542a58ca3001a 0xce431886890c6e 0xf0c082833f0a2e 0x258e0d28ac48a97))) (q (q (w 0x61a533c3b71c31 0x23c40d741878236 0x2b1631e8d20835f 0x29b2651c2e10f79) (w 0xf0c5568be30536 0x67427e852894db 0x2b14326887c9a43 0x1e3a6fbc4ad06ea)) (q (w 0x12b424c864d1a42 0x17941ba8a6d1dce 0x24fa536c4ad1bee 0x614536857306ea) (w 0x3214313843494db 0x34861ec8aec886b 0x37de256889f102d 0x302c4b48a8b15d9)))) (q (q (q (w 0x1f0c33285871c33 0xf0c5b387909c37 0x221c28e82e10732 0x24fc4358e1b05fe) (w 0x1a7c31d84bb06ea 0x386e0ce8a288a3b 0x3b74256889f0a39 0x6160c284ad14da)) (q (w 0x11a228ec1a9028d 0xcc40c24a6d90f2 0xcc42c08a6c8663 0xd8a0c2c1850e62) (w 0x2642198c6250c62 0x18960c28891125e 0x2d2a398c061010d 0x1a843e885bd1da2))) (q (q (w 0x34843ae45bd9782 0x2646350866516e6 0x18943e884ad1472 0x28e60c28899030a) (w 0xcdc4768a8b1539 0x29b61b38ae512e2 0x20da0b4c1690bb1 0x21044638a9d8126)) (q (w 0x3dc09f807500f6 0x67c3cc87790786 0x138c6258197033a 0x21cc572c10b0976) (w 0x22a451c8625030a 0x18961868a6c830b 0x3b1a51cc11b07a9 0x9f667e89cf04fa))))) (q (q (q (q (w 0x312a536c42d1341 0xeec5454d21833a 0x199465c8aec9c9b 0x1a7c0688e290c76) (w 0xcfa730c3751c9a 0x25a413f88ed0536 0x161c5b98ed19c52 0x194c7268e611dcf)) (q (w 0xdd4068869f0c76 0x1e4469088869cc3 0xf8434f863b1e42 0xf0c4b489711bee) (w 0x398417f86d70ae6 0x3441ba86531c52 0x1a7c31d8031030a 0x32e45b985868daf))) (q (q (w 0x1f9a6fbce4d1da2 0x194c6fb857318f2 0x18ec34f86d706ea 0x1b5e018818501a2) (w 0xc443f8d271c2d 0x1b5c43f8eb90dae 0x1d7415f850e9a4f 0x37dc74188889bef)) (q (w 0x16f455e881f12d2 0x16f63e886650d42 0x22a26fbc07b027d 0x1fbc2de889915ca) (w 0x16f669380310dae 0x18ec33283751c31 0x3b9a36bc7bb0d3e 0x1b5c1ba86531c9a)))) (q (q (q (w 0x1a7c31d818501a2 0x61601885bd10e6 0x14d41ba889f1ba9 0x1a7c2568031030a) (w 0x8a2018c5bd10e6 0x33120c2c1f705c2 0xc4c4ad45bd8d4a 0x22a631d88e28daf)) (q (w 0x11a444189cb10f1 0xddc6c3863b1e32 0xc40b880310d3e 0x16442ca8bac91c7) (w 0xb7416a87029397 0x2eb64b48bec95cb 0x238c448892f0061 0x2f0449c875c8063))) (q (q (w 0x24be235842091c7 0xd72018c0c10061 0x21a313c6270c6a 0xdac313408786d6) (w 0x33243c846278236 0x25a45aa827e97db 0x6ec2ed8ad496ab 0x4c2024ad5836e)) (q (w 0x241a662c019003a 0x24e469e86350626 0x4647394d27841a 0x386638b8d129b0f) (w 0x283a3eec1c50fb9 0x72c4164a0f896e 0xd9259dcb3b0656 0x12dc4924e618a26)))))) (q (q (q (q (q (w 0xf426b492581e2 0x3ae620f89f71ce7 0x26c633289b11185 0x3b463ae8939164a) (w 0x3b9e045810302fd 0x154a790c1c30d6d 0x17d2798c5c10832 0x20da79ac28b0506)) (q (w 0xaec13f4f398a26 0x53c04b8ab08577 0x1adc0bd817f1d8e 0x236a04bc0210206) (w 0x7744fb4ab18a26 0x6ec5a14f3d8a62 0x10044494f3f8c5a 0x75467f4893880a))) (q (q (w 0x3d067638b3a99ff 0x3d0e1ce83ad0e01 0xe861d083b30e01 0x2c542598d7d0e41) (w 0x11ac21143b389b6 0x24e418983629e8b 0xe641f48d009e8f 0x3d2618283249a03)) (q (w 0xfca7a5c0f113fd 0x3d361d3832b0506 0x137a7a7c4991d59 0x3d46087834f00a2) (w 0xffa750c5171d41 0x106422c8019003a 0x100c26a4f53883e 0x640098b0d003a)))) (q (q (q (w 0x101c6e34b0d88b2 0x3d5e03083589eab 0x1d2a7acc713082d 0x5ec0bf808b029a) (w 0x7140df800682f7 0x15ec68d8c6c9eb7 0x32b41818f5a9a37 0x19945b98ea09eb7)) (q (w 0x29a615a8a689ebb 0x145c4d8818d1d41 0x3324498418d8cca 0x28c1f082ca9d43) (w 0x17841048f5f85d2 0x3d727b0c1a51de2 0x30327b1c78d0f76 0x302c5a18f658a26))) (q (q (w 0x19943d186a10eba 0x12740344f678c82 0x1aa4370842f0342 0x32b407186c90d96) (w 0x1b8625984da80d3 0x32b435486c901c5 0x3da401483229ed3 0x390e25a8e429ed7)) (q (w 0x286a7b6c1a51de1 0x21ec7124a1b885e 0x6741f74e259ed2 0x3dbe28b8f6087df) (w 0x1d8267bc2e119ed 0x8f27b8c2e105ca 0x1ada11ec36b022e 0x3f43c34f7380d6))))) (q (q (q (q (w 0x1c41164f7581da 0x3de605080b09eef 0x3e44a883a90f19 0x43c5b14f7b81a2) (w 0x3df61d48ede96c7 0xcaa537ca6f12b1 0x10f60e28825087a 0x34c7bfc0d90d6d)) (q (w 0x2d4e5a981449f03 0x262a7c1c3771239 0x3aa2125c9590496 0xd8c0f7822d008e) (w 0xc941c083010c42 0xe867c083a09d53 0x25627c0c30312b1 0x323c32c4f858752))) (q (q (w 0x3e1e08d88e4991f 0x32ba46cc0a311b1 0x32be00b81b70376 0x2ada093c1270ecd) (w 0x351a3b3c4ab0c3a 0xe2c31c4ab78626 0x3e261d487848717 0x6413f84030715)) (q (w 0x14cc22c801d0026 0x18ec65c86650eba 0xe2c22c8b428717 0x199465389b10d0e) (w 0xe2e31d8cb9180e 0x25645db857d0f95 0x10141d486390602 0x2ac41b2840307fe)))) (q (q (q (w 0x116400e80130032 0x145c603863b0cca 0xf7c18c438b8716 0x160c52f4cb987b2) (w 0x2d0a1c5c63b0716 0x34425a1c66507c2 0x305c2674f8b86ee 0xd6a267c6831552)) (q (w 0x2a6c4ac4aa99902 0x1aaa54dc3031d1e 0x1c8a355c4e106ee 0xdd464747239ea6) (w 0x3a3c4354c8f89c2 0x3a3e3fe87e310d2 0x15027c6cc071be9 0x227a7c7c1c70822))) (q (q (w 0x144c6fa4f918966 0x1d22391c7231f27 0x173474547498de6 0x3e5e31484d49f2b) (w 0x23127ccc575120d 0x3443ee48c589c2 0x13846478b010ffa 0x100a7cdc7e310d2)) (q (w 0xc044ac4f9d88b2 0x18845614f9f9df2 0x2d566b68b549f43 0xa126b6c2f504b5) (w 0x3e5c4f7428583ee 0x1a0429e8b43080e 0x39844614f978b42 0xe644a880d11f2e))))))))) (q (q (q (q (q (q (q (q (w 0x39843434fa38f3e 0x2a6c69985cd1f46 0x1f927d1c6650a5a 0x25627d1cfa31d06) (w 0x168447683991cfe 0x34ca7d2c1c51742 0x1f64694c3df1a52 0x301c7d18bb71f4a)) (q (w 0x1a1c28b87909f47 0x1f9c4ac83990752 0x2ac47c283649f4b 0x176c6578f5d1686) (w 0x19947d286410eba 0x301c1818bb7180e 0x3e966038e149f0b 0x16fc28b8b4b1f11))) (q (q (w 0x19941cc88ed0d0e 0x2f340ad86b68b7f 0x188418283070056 0x2e244ac88250656) (w 0x21443ec4b89838a 0x32a42df83eb1712 0x1d742ed8caf079a 0x3e8c7c28fa50c82)) (q (w 0x6340ce878e8b7f 0x1efc43b88151da2 0x3e8c7c285bf10d2 0x1d1c7c886fe831b) (w 0x67460f8ba70bae 0x34cc49a81fb0f02 0x32b43f487d715e6 0x16fe2f28e930a5a)))) (q (q (q (w 0x176c65789911ecd 0x16fc657cfa50c82 0x1fca2dfcc07176e 0x2d2c27a4d299a52) (w 0x17346994ed19782 0x301c69484591da2 0x32bc0c68f8d0b7e 0x18943ff4459831a)) (q (w 0x16fc22c87bf102a 0x20f20c6c18d1f1a 0x11660ce83a91712 0x71c208806f005d) (w 0x32be7a18dfa8b7f 0x140624885010a51 0x32bc1e882cf07e1 0x345e0388d16995f))) (q (q (w 0x150c22687cd045d 0x16cc35b81c700de 0x29ba3e6c71f0816 0x1a1c46183990b42) (w 0x9a2537c665038a 0x1f763ee868301a2 0x3e5a694c5171561 0x2f0c5aa88c30bbe)) (q (w 0x52c5eb85d69da3 0xe340ca4f858e8e 0x13ac5188d289f13 0x2ac27d1cca71f2f) (w 0x6327d3c517033a 0x3e4c3774fa39f46 0x6367d1818d0bca 0x1fb2377c2ed04fd))))) (q (q (q (q (w 0x2e244034fa39896 0x2e26170883b10fa 0x340a7d4c3f31f46 0x28c5c580b50306) (w 0x344c3ec830d1696 0x13c4538871f08fa 0x3dc424686651186 0x1fb43c0896905ba)) (q (w 0xb343ed879f0fd2 0x2d2e24383c1126a 0x37ec72184890f99 0x20ec3358625103a) (w 0xb8443e87cf111a 0xb843cb84f107e6 0x14942938dc91696 0x3ea449a83f307da))) (q (q (w 0x2c9a3e6c18d0732 0x3d743f38499085a 0x1e7c3f6878101f2 0x21f453788069697) (w 0x3ea62d08f4e9717 0x1e425c5c8c31716 0x9fc5b98c331d26 0xf041dd878f0efe)) (q (w 0x6745a58b8b126a 0x1f367cb818d0f9a 0x23b4343847917f5 0x1a1a5c5cc4b0cca) (w 0x2e2c0ce86651a52 0x1a2e7d4868a9717 0x1f360c687cd1715 0xbe25c5ce431ed1)))) (q (q (q (w 0x12645684f978522 0x3d44790832295a3 0x3c866898e430606 0x1f3446185c117f5) (w 0x3b2a7d4cb25031a 0x1f347d48665033a 0x3ea66258ecb831a 0x2d2e3c085171695)) (q (w 0x3c8679083031e75 0x17344f7864309e9 0x230c2d085c10be2 0x3c8469482e11f57) (w 0xfac1e68b45195a 0x3a0c4004fad85c2 0x1e0c28b8f5d1f56 0xfac1e68fad0f46))) (q (q (w 0x3eae1cc819d05c2 0x9435887eb0df9 0x393c05682291b0a 0x2dcc1e7879103ee) (w 0x1dfc13f8c33054a 0x3eac49a83c10776 0xe641f58cad033a 0x2d2c3e682e1168a)) (q (w 0x3b2c0c68fa9033a 0x145c65287808f9b 0x1fae332868709d6 0x1a2a49ac2b504d5) (w 0x1fac625819d1a52 0x1352345cecb0f9a 0x27bc31487cd81fe 0x11d42d085f10b9a)))))) (q (q (q (q (q (w 0x29bc53888c30ffa 0x21c417088690cca 0xb841f583cd1f26 0x63434588710fc6) (w 0xf447ad418d8732 0x29be2e08df48fd7 0x3e4c345818d1186 0x3e4c343418d8d16)) (q (w 0x636345818d0cca 0x36e07f836701b5 0x6343508d210fd9 0xfb416e8d128d17) (w 0x29a43444b4587e6 0x30ce350818c9697 0x284c6e3806715a1 0x17846d48d3f0572))) (q (q (w 0x1fb4212842d0fce 0x126459380a301f2 0x6a476d88f10b1a 0x1e0428b879f01f2) (w 0x199400487610d16 0x1a2e61987ed0c8e 0x3572568c2111ca1 0x14426aec517020a)) (q (w 0x57c1954de19bc2 0x1d409e416182c2 0x1bc2088b329d97 0x3eae1098da89f53) (w 0x3eb628b8b97196d 0x206a7d7c3071ed1 0x3d4240dcca91c86 0x32a435d881b117a)))) (q (q (q (w 0x10cc46948bd9c86 0x5942df4fb18b9e 0x14946fd88bd02c6 0x11644038d07033a) (w 0x149427884530e3e 0x6746e4888d195a 0x149c3458c330912 0x29a44864163833a)) (q (w 0xe741f886650d12 0x33b42468399075a 0x13c40b18a2905c2 0x3724292852709d6) (w 0x58e656868b033a 0x2e240e2872b1049 0x3eb46ae8399100e 0x1166332879701f2))) (q (q (w 0x80c31185370451 0x1be437b88bd0706 0x10b42ec87470e9e 0x136426d804f1f52) (w 0x3ab41f585a7056a 0x11641708d0119ce 0x378425984e709b2 0x199465680310cd6)) (q (w 0x148c2758527032e 0x80e6ae8806809f 0x118c756880d0f2e 0x148c027819708ce) (w 0x1162027c6db0a4e 0x378c25984d90346 0x1b6c65680310cd6 0x25621c1c797009e))))) (q (q (q (q (w 0x201c1cc84d90c42 0x65c70b8fad08b2 0x145c07c83830a4a 0x13c24c86650f2e) (w 0xe0e34581631866 0x1e5c0cb880d0405 0x12546e4846108ba 0x58c345804f0706)) (q (w 0x3e4593404f9866 0x1aea101c79708b2 0x286c7d484d9096a 0x1ccc1018ce7090a) (w 0x148c0cb84eb0a22 0x32b4018866b0a4e 0x13c2448451089e 0x13e34581631866))) (q (q (w 0x2cfa0b1cd07100d 0xfca101ca290732 0x80a1c1c3ad05ae 0x21f41708665033a) (w 0x80e619868b009e 0x116607c81a91f59 0x243b78a290732 0x12563c7866510fa)) (q (w 0x10b440a8fab10ed 0x21e45938f21084a 0x3db41cc83eb105e 0x1ffc07c84590932) (w 0x12540cb8d5d0b1a 0x1efc101878f0a2e 0x243b7868b05c2 0x30cc323866510fa)))) (q (q (q (w 0x14c42c5404f809e 0x16840de85530aaa 0x2b642fa822f080e 0x1c4a101c2e300e2) (w 0x84c54242e38d52 0x156c0f985d688b3 0x227c2168e7b0c3a 0x107c02283fe83e7)) (q (w 0x36426a8b1510f6 0x188c19284ab01a2 0xb3c5e688ff070a 0xea441e8a0d07da) (w 0x19046578163103a 0x7cc44387270a62 0x1c7c390870d0e9a 0x329c3f687cf111a))) (q (q (w 0x32b402785350cca 0x14942788c4b0a02 0x137a0f9c5270912 0x227c216861d1a92) (w 0x7ce59281f2870b 0x1d4a24ac4f10a49 0x5345428a3f042a 0x1a5413682770582)) (q (w 0x42c29886411eda 0x227c26d8425110e 0x378c3bb84b309b2 0x3724243849b0912) (w 0xc433585250a4e 0x145c44687cf195a 0x634350879701f2 0x7ce62581f3009e))))))) (q (q (q (q (q (q (w 0x284c26a807b19a5 0x2a1410a82b91ea6 0x109421687e70a62 0x30cc3f68499164e) (w 0x3db413682770146 0x1e043b0851701f2 0x67c0ce804f0f3e 0x1ac354453783e6)) (q (w 0x13642258027096a 0x14442138dff0e5a 0xae450945119bc2 0x11342988a8500ce) (w 0x10945608463110e 0x1f3c2918b270a22 0x9b43cb80f9111a 0x2a7a2dfc0a304ee))) (q (q (w 0x121c7a98bfb0b82 0x1ec3a9468b8a2e 0xae434a8a13029a 0x14c4542810b042a) (w 0x2b04259888709b6 0x1a2c59385bf084a 0x3db413682770146 0x1f3c3bb851701f2)) (q (w 0xc43358c330f2e 0x67c0ce804f031a 0x16fe29b81f3195a 0x98c1458d2b07a5) (w 0x1d3c39c870f1cd2 0x136c44f85d90e8e 0xfac22884b3056a 0x13ac2338d010a22)))) (q (q (q (w 0x126424f85231d5a 0x32b40ce80310cd6 0x16fc676866505c2 0x7cc02785350a6e) (w 0x34942c98b92809f 0x227c0fd861d0966 0xb9c41e41f39cf6 0x114c383826504ce)) (q (w 0x372472188bd0d62 0x3d44293849b0912 0x7ee29284f10606 0x7ec132c0d91999) (w 0x99e7b5895083f7 0x7ec33286870732 0x87c01883031ea2 0x390c2f28cad009e))) (q (q (w 0x2d52228c52509d6 0x15e45b98f6715aa 0x7cc22885119f4a 0x1794656804f0912) (w 0x149427585271b92 0x14de1b88bac88a3 0x3da2228c6a108a1 0x25441918029033a)) (q (w 0xc0c01886870732 0x11447218fa70cca 0x16fe35083031ea2 0x2c9c248848903e5) (w 0x3e9c47a8511085a 0x32b40278031033a 0x1a842df84510bca 0x3e45248ef083e7))))) (q (q (q (q (w 0x1bc439781aa88a3 0x6ae44f83850966 0x36341e988191b4d 0x1a1c1e3827b06f6) (w 0xaa465686651362 0x12541d4883d07da 0x372418d804f02ae 0x149427585270912)) (q (w 0x205c3e18bec86f7 0xe641f683cd0eba 0xdec0d586650d0e 0x13c10f80310cd6) (w 0x1494275852703e6 0x363427a41ab8d42 0x1e9c4f08d0286f7 0xdec0dc8011036e))) (q (q (w 0x1a846038d291362 0x13c0d5837b833a 0x3b445db41ab83e6 0x303430e80ff1c52) (w 0x249c6038511113e 0x149435084eb043e 0x7cc02781ab06f6 0x201c48585368357)) (q (w 0x3e47b6437b8f9e 0x25f41bd81fb0f2e 0x1f3c3bb8081034e 0x87c0188c4b0936) (w 0x121c0d58cad009e 0x7ee29284eb0a4e 0x1c7c5a286631e85 0x12cc6ee813c8a23)))) (q (q (q (w 0x1e5c6f080f90352 0x348a29bc88d195a 0xe1444385bf841a 0x14dc24a87210de6) (w 0x20743bb836b0102 0x312c244849b111a 0x13c10f80310cd6 0x149c6e481ab195a)) (q (w 0x32f20fdc1fb0a4a 0x69c3b246958236 0xece21383b28de7 0x3db405182e91425) (w 0x145c07c87770102 0x1c363e78797033e 0x3402387ccd11ed1 0x148c27589510cca))) (q (q (w 0x1d8c7b08b128e4f 0x1cb63d187830e57 0x2dc2388d570139 0xba41048081015e) (w 0x1d6c3c8826d0146 0xdc471482b3175a 0x10bc38787270e5a 0x65c0188b27085a)) (q (w 0x126429184eb1c86 0x13c0d5819d0e1a 0x23d204ec1fb033e 0x126404e80d10e4e) (w 0x13c018819d0e1a 0x205a04ec1fb0356 0x24a43d387651ec2 0x1cb6027821f06d6)))))) (q (q (q (q (q (w 0x1a563c286950eb5 0x1d7a0c3c1871979 0x1dc408d823d0f4a 0x1a5448981870eca) (w 0x126429184eb032e 0x2c9c216872d033e 0x126429184eb009e 0x474472472d833e)) (q (w 0x7c3c289290416 0x1cb407e80ed01f2 0x87c04e819d0e1a 0x2760fd81ab009e) (w 0x22f44be826506f5 0x1ddc2298081034e 0x13ac2788ca7111a 0x312c24384890936))) (q (q (w 0xc429385251b92 0x67404e8cad009e 0x13ac653809c8357 0x11443bb41fb8a4a) (w 0x2db477081fb0f2e 0x312c243849b09d6 0x27402785270a4a 0x34a465341fb8356)) (q (w 0x2c9c216888686f7 0x145c07c868b1ec2 0x11465b687970eee 0x114424c870f0e4d) (w 0x390c01883031ea2 0x13c04e81ab03e6 0xaca228c1fb033e 0x201c28b868b86e2)))) (q (q (q (w 0x15d4453470d8f2e 0x1e0c3c8808106e2 0x1e8c395470f8eb6 0x2c9c216870f0d16) (w 0x1c3424c852309d6 0x7cc0cf845111ea 0xc40d581fb032e 0x329a0d5c09d009e)) (q (w 0x2740ce852509d6 0x367c6c4873083e7 0x221c29885751a96 0xdac22986f7070a) (w 0x13c440e8b6d111a 0x14946e48c4b0912 0x674656821f0a4e 0x6ac04e804f03e6))) (q (q (w 0x7ee0c3877083e7 0xdee0f9837b0139 0x1ddc1b580810a6d 0x312c244849b103a) (w 0xe1629385251b92 0xdac28b80f9030d 0x61e40e87970eee 0x3f4076820b003d)) (q (w 0x24a43ad869511de 0x7e10f87850efe 0x1e9c40b8f6f0ec9 0x352c0fd445181f2) (w 0x1094216845106d6 0x13ac00f80f9164e 0x67c0c384990a46 0x6ac0f9837b070a))))) (q (q (q (q (w 0x27402780310cd6 0x6dc6f6875e803f 0x6c0088017036a 0x2760868598809f) (w 0x61e2c98d331105 0xd3c1e883cf1d79 0x164c47441ab9182 0xac461041f38b22)) (q (w 0x34cc57981fb8dfe 0x358c1f94187830e 0x2af427583990a52 0x111c013841686f7) (w 0x1244fa43858896 0x12d425044519daa 0x10b40568f690943 0x1afc25086ac89e3))) (q (q (w 0x111c225802700e6 0x1286656842d015a 0x99a29bc4b31bc1 0xdec65342678606) (w 0x15321bdc6650b6e 0x1666252846f08d6 0x1532345c5170d09 0x12d472446959b8e)) (q (w 0x2e7472e83228def 0x22e4310861d096a 0x32dc3c6470d913e 0x39c44ac83990752) (w 0x14b42d085a71f1e 0x20ac4348e8f139e 0x1ff43f1886b10da 0xf3c0378f5a8e1f)))) (q (q (q (w 0x393c6c2822907a2 0x1a22393c1f71c8a 0x1c341cc872b94de 0x21c417087270cca) (w 0x1cb600f886d10d6 0x145c3c683a90e19 0x21c417087270e5a 0x1c3c00f886d10d6)) (q (w 0x21c433287e30ffa 0x22aa386cc33003e 0x1c3418d801f1d06 0x1c3600f886b0fc6) (w 0x2b0a387c12106c5 0x7c7c6472796a2 0x17ac250472d8d42 0x114a397c2e50bd7))) (q (q (w 0x2b0c38184b31afa 0x1e32398c349079e 0xea40cb87339f5a 0x1cc41f583f10732) (w 0x32b46998af30e5e 0x21c46c08fb110da 0xc0c3578f7b0a5a 0x1cb410f801f10d2)) (q (w 0x1ce61a488b88e63 0x42c0cc82610ed9 0x1cbc39c872707e2 0x1e3410f8d3315e6) (w 0x1ff407f83710a96 0x199443488710e62 0x22e2393c01f0e5a 0x7bc1ef83590216)))))))) (q (q (q (q (q (q (w 0x7c434872d95e6 0x7c393881306d6 0x27460d47278e1a 0xf3c68986fd0d6e) (w 0x1c8e35087228e5f 0x10b424984170891 0x2d142fa819900e6 0xb7414586bf0e26)) (q (w 0x1cbc35686a90d6e 0x9944a8832301a6 0x32b429a821f0752 0x2b418183d110da) (w 0x1d7e01484f08e63 0x1dfe18189510646 0x1a142438a490ed9 0x16842e185f514d6))) (q (q (w 0x1dfc1cc83e3196e 0x1cc43c68edf0a2e 0x7c7bd87bb0062 0x154c20f87868e63) (w 0x189c0eb85c3141a 0x190c33287bb1b1a 0x1cc44098627922e 0x1cc6332801f079a)) (q (w 0x1a1404084a512f9 0x5fc2e085c30136 0x3b7c28b8cb7012e 0x3aec1cc83a90f1a) (w 0xc0c7bd8795015a 0x1eec4368535043e 0xf7c3134097803e 0x199439880971026)))) (q (q (q (w 0x7c3918cad10e2 0x37d204bc70d0e4e 0xdc4569809b9e62 0x25c3fe81db01fe) (w 0x25e00f870d0e4e 0x25e04b801f10d5 0xe641d48edf0e65 0x7141818f7b0646)) (q (w 0x1c12313c01f10d2 0x137c2598767084e 0x7045f5468589b6 0x43c1a48229038e) (w 0x390c586845b0d0a 0x25a41f582a5079e 0x21b441583990cfe 0x30c17088690f76))) (q (q (w 0x1a1600f87e3031a 0x2c3423a8dc71401 0x16842f885cd0c82 0xb8404b86650d12) (w 0x163407f87e30186 0x7c0c686a10c8e 0x1ff407f86851f26 0x63435086650c4e)) (q (w 0x3eb2313c01f0fc6 0x380c3c68edf01a2 0x92c18083990752 0x7bc1ef811b06c6) (w 0xb843328869139e 0x1a8431388ab1026 0x63406180970c82 0x2c52125c01f0fc6))))) (q (q (q (q (w 0xf3c1e886fd013a 0xd3416a8f108c4f 0x21c4313897f07d6 0x21b441585571f1a) (w 0x1abc04b824b043e 0x7c43487fd0606 0x99431383ea8d0b 0x189e1d483030d5e)) (q (w 0x1adc37e810f1629 0x1abc1f68b45079e 0x3c441a647058606 0xb5438283e712fe) (w 0x155c34280c30c4e 0x87c436882b012e 0x99418188690496 0x1ff41d4895101a6))) (q (q (w 0x16fc4094265803e 0x25c12582650b7f 0x390c0344265803e 0xfcc4a883230396) (w 0x1db47d682e50732 0x3d8c7b786a10186 0x1eec01883031dbe 0x19943fe88690496)) (q (w 0x7c132878d01f2 0xecc26f4069812e 0x92c03485be84cb 0xb2a034c097003e) (w 0x18d445d82c1048e 0xe641e6833f0672 0x91e10483f307e2 0xece0cc8f5f0ed9)))) (q (q (q (w 0xb9416580a30ed9 0x174c1f08247059a 0x2eb410485e10766 0x7c3dd80ff06e2) (w 0x1a412580970c82 0x1e341b8854a848f 0x92c00f8069048e 0x91e13d83c680d3)) (q (w 0x1c3a017c1c7005d 0xf3c3f5424b842e 0xea40ae80d30646 0x2d8c5da8f690606) (w 0x21b40188e430606 0x23ec0de809a82bb 0x25c034853102ba 0x19f46a2415d803e))) (q (q (w 0x136472584da8767 0x303a2dfc9870956 0x107c1ff85d380ea 0xf1c14b829d0aa6) (w 0x384433e8f970b7e 0x1a42988a0d0d42 0x16fe04b86650c82 0x65c0cc876d0e56)) (q (w 0x1a40ab883d01a6 0x57440986650f76 0x63406182e1176a 0x189e00f87e30ffa) (w 0x6a44ec82170801 0x17343b685690ace 0x1a242d085f114d6 0xece3dd85310766)))))) (q (q (q (q (q (w 0x1352342c0bd1ed1 0xf6c6fa86370832 0x189c3c6811b035e 0xb840ae88130f76) (w 0x1f8c3fe818d0186 0x25c00f866500d2 0x16fc5a58ea88c4f 0xf340e1876d0236)) (q (w 0xcac0cb8199060e 0xea441e832507d6 0x1eec436882b02ae 0x30c17086410cca) (w 0x1f8c3fe818d012e 0x1e1a2dfc01f1026 0x18dc0d489d913d2 0x24e426a85cd0eda))) (q (q (w 0x170c2a285f114d6 0x7c3dd86890b42 0x19040348531141a 0x3992382c665012e) (w 0x24e410983010236 0xe641e288f1064a 0x16fc3c683b30e0a 0x204c50687bb0c4e)) (q (w 0x63406182e102ba 0x1a429887e30ffa 0x25c00f86650c82 0x3e42df878c8187) (w 0x3e4c06180d11ef6 0x652061c01f0ffa 0x12dc70484030232 0x3d4c79884d503ca)))) (q (q (q (w 0xf8416081971bea 0xe641dd896907e6 0x30c3dd80690a62 0x1cac04b8641003e) (w 0x30cc43882e10cca 0x55c00f87e300d2 0x19945378cb682bb 0x30c0ae878d0786)) (q (w 0x7c7c9801f00d2 0x26a061c0c301fe 0x3b7c345409b8a62 0x6f419183a90f1a) (w 0x25c7bd83030136 0x9dc00f87bb00d2 0x5761b58d268137 0x1ff4483809b1026))) (q (q (w 0x15d46c4801f0f76 0x26e04b80690a62 0x1f0445380790f0d 0x15d479e809b06e2) (w 0x25c034801f0186 0x1a65518448803f 0x25e0f2841f0aa5 0x256204dc4e11151)) (q (w 0x2222061ce030742 0x7c43f87ef1d26 0x28c43cc418d8136 0x16843ee84eb0a2e) (w 0x14b42a08ba1080e 0x7c3f78889038a 0x46c03a8ad08767 0x106c03d80428777))))) (q (q (q (w 0x10e40b683bb1082 0x28c1f081e9032a 0x28343e888f1078a 0x3e432185330cca) (w 0x3e441b8fad0236 0x6740cf87990ef2 0x16844518a29032e 0x199435088991742)) (q (w 0x21fc3f78889038a 0x207c1d9801f1012 0x7c439887f1012 0xe2a0c6c18d0136) (w 0x1a946038c0d0d4a 0x6360c685890b0e 0x18941c5ce93103d 0x7c3f7887f0fa2))) (w 0xeee647818c8767 0x1a841d9c18d0766 0xb7f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1182075622925584638699248678375628351238979588),(4,1139548152262303761),(5,1805979735667294212),(9,1671301),(12,1671303),(14,1671315),(15,139102516093015),(23,30527885887121991804190725),(24,16979255381),(25,846777897163235461),(31,8560320698774942154901),(39,828759099802148880),(52,74357719596934549868150792),(67,824253301151514774),(75,8707894651364685815941),(77,139104932921557),(78,14647106643980540108804),(86,56630687752199),(96,8120885333),(97,2150185501824244315472405742198790),(101,100067639189659),(102,14228807835),(109,1108002618603905186),(147,69823472825457921337163937),(165,495452590638030889),(173,391858250309730311),(174,8560329682332012585122),(176,418863904819781661),(177,131948911968308),(180,33551602663459632861003820),(184,92914571714612),(189,4462655056205441681642625868808276),(194,508963386433019940),(195,4665231538542250625440836231987266),(196,990878239818940556),(198,76473044619837026803712087),(200,1319612968828518444),(213,2150187974379776882291625731211270),(214,8781695141208258961583),(215,626473226191728011716364353693),(216,136905372786872),(217,136905372786914),(230,10773132750418941878276),(231,10773348923201055662084),(232,10773348927599370608644),(243,810742502202318980),(244,1026919682631073957),(245,1026915284316102788),(246,1026919682631049348),(249,16107003984),(252,56628070391815),(253,277332120402534598015944507431),(255,10846928735012546469894),(256,10847144907794660253702),(257,614090803484090946724596883473),(268,819750800968704134),(269,1035923583082487942),(270,1035927981531652230),(272,279256165937225769),(275,77380586962747861326274601),(285,67627347927127),(286,127005875314835),(287,56631426015279),(290,55531914371117),(291,851279297163583644),(293,9076838520244908998791),(295,463909248687333417),(296,13503516617594357866549),(304,815244451354149009),(306,34156065568768296159985668),(307,25389656068923176257732614),(308,1130524467044843668),(309,3910993502292410744876),(313,7969952807728293412997),(316,212945636320753039272520499204),(318,18777495625963761244252174157982351364),(319,102266259734690),(322,3911173669917072728105),(336,71635791567149200395419796),(343,98967322140813),(345,5132043907440438895658787904135316),(347,8032106581893267862889342724923406),(349,860289795288826018),(352,1108012517094187151),(354,7047444454062500708488),(356,9445872504553623453879),(369,1463706163987136516),(379,2287666511357753499685),(382,131953274978448),(383,136905372770488),(396,837769598330101906),(398,8117378108542367334452),(408,1130507972356915350),(418,441397847418920998),(428,855785096552431766),(432,828761848849604741),(434,13691584552),(445,77380587593332633128149024),(446,33539064520742),(447,128106796458149),(448,2150098844208105591414070947512326),(449,24741763350557),(450,11953940565911384195142),(453,74960115971438426020569129),(457,1153058409375260853),(458,1108009767241474203),(459,619039843447656071188343906487),(464,262463237855265752723526688774),(466,68725651234845),(473,633901773158734537774349475927),(477,633901773859719828023924818007),(478,108313439338637),(490,9076626847213997441172),(493,1040432131183337622),(503,436883252742324253),(506,80273342496835),(507,32039855016569794759639046),(508,262474421489161483201370275844),(510,77380587633858429484122274),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(521,7748456756011550802067),(523,11953940565911115702276),(528,116561924366468),(529,125358017388676),(538,9335174030110769184952),(539,12027736550504854511622),(540,1884359),(541,1630342),(542,66498890031566697129222185),(544,101166009729078),(552,391843405627465735),(553,15053020595190753755202),(554,923326993851793540),(555,4888516331427128422211278550925446),(556,571996609764402336888499044514),(559,51132458647620),(564,92915846799445),(586,53332421115933),(591,62129789739056),(592,3800421136335905292304),(595,563003284902903825),(604,14228807826),(615,633901773896604304574244364498),(628,68726255476821),(632,31133049966878133858770948),(633,9187519004477435986054),(634,13691699254),(640,53331481591837),(642,5030527856137127425520776399167598),(643,9297839136966555172918),(646,2150173130585465956269840052797468),(647,132506655170726),(648,2292174755704676234238832385720349),(654,7969822188495558549640),(663,138554573168781),(665,15436906723),(667,20605184100367327650158143197099343900),(668,7674633752568625463432),(677,1139527816062607517),(690,463926290647785513),(694,1071984270166769830),(711,6936804533558808641621),(716,1080991469287522513),(717,55531511914532),(718,32038969451241121964507145),(719,53330475032593),(728,13429734148748914294828),(729,47833319546887),(730,13429788191944442740780),(734,1139547611097522392),(735,626470506145563412237430612055),(740,1080994217999302828),(741,1135039063399170220),(745,792721505079361671),(746,1648379043718676526),(747,1648379043718479918),(748,1648378493358686254),(753,77380587615855029379383470),(757,279808000370411370678407462928),(763,633901773564603450788729421986),(770,636377351706831180215142916232),(773,9445818464106941382829),(776,70126220762169095992148113),(777,633899657944423628239222882449),(778,86321663098964),(804,62126568210473),(806,55531042127892),(816,508963388110798895),(817,62126098341920),(822,37782953708079925550268453),(834,3099179117818564100100),(839,1157556511042060466),(842,71335183677958597782306964),(852,1751936540138848260),(853,1139547611097374889),(854,1769950938648330244),(855,55528894382125),(856,1787965337157812228),(857,1085497268072390820),(858,1751958533056086060),(859,1823994134176776196),(860,3318039),(861,1842008532686258180),(862,7748447747163028619411),(864,3318025),(865,53332018634781),(866,3318029),(869,3252501),(871,3318037),(872,3350805),(873,3726656680788855595061),(874,119989023840511190087385094),(875,6752314572629116993681),(876,3350807),(877,16107003945),(880,6107619350),(881,3318049),(883,3219749),(884,3252517),(886,3350821),(887,8892168410377017901201),(889,100066363097104),(890,17115798285296357108853676720672382980),(891,3210107297282891235332),(892,1769972931565568044),(893,14352044320389790793794),(894,1783483730447679532),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(901,8523251547150365376681),(903,9076653868811560468615),(904,14610298722576773791788),(906,3252549),(907,3318085),(910,20605326109423714648438051064443846684),(911,14942340130748496445506),(912,14610298737421724516418),(914,22542538678277),(916,117110270566547),(918,828762943663153239),(919,144296839149656701945826493130459018575876),(922,262473817284506097866183712809),(923,1837536825943212090),(924,463918594603278375),(925,80273342496875),(926,756685010740740136),(928,1026900988382969956),(932,3006759),(933,954843394345042004),(936,1134987379439861884),(937,1080944183911415920),(938,80273342496854),(939,819735405523927094),(940,1035908187637710950),(942,139104396042430),(943,31133049966878134462808085),(954,1085497268072390852),(958,99515802632276),(963,80273342496864),(970,47832917008403),(974,139104932790456),(976,824258248953725061),(978,6789163015433608151173),(980,17614360195764928077432756408097587204),(981,810728206269186100),(983,54429382639636),(984,9224493560170953719986),(986,279808000370424893023302664236),(988,1139543212245295261),(990,9187519006122944766000),(992,125906229469331),(994,136904768684215),(995,1121523864859746468),(997,626467786025566774630070681732),(998,990909030104334517),(1001,68726255427661),(1019,567041827846159126976353247292),(1026,62128916897829),(1030,486444289657053225),(1037,1842020080041517060),(1042,454900949786730537),(1044,138548934582325),(1046,2150098844208105591415719610859524),(1048,2150098844208105591415721020260358),(1049,68915560935102388437680265),(1050,441403896880578610),(1051,16644669560),(1052,887309742778802308),(1054,29140279623709),(1056,1116972980930379896),(1058,8560329705973257527462),(1064,139104396042423),(1072,68725584339004),(1079,68727664844845),(1085,243207025671061508),(1090,51131451678741),(1095,100617462005910),(1097,574474000446768720772995268740),(1099,623994323909329235074650570885),(1103,6912925778),(1104,68726724984891),(1106,9076653869361651949718),(1108,139104932921560),(1109,6442893364),(1110,6383316631413488566420),(1111,563009333223923780),(1112,563012082606972964),(1113,108313439240333),(1114,56630687858696),(1115,463909248217432086),(1116,6912925718),(1117,1071984270166614182),(1119,77380587570808037050065044),(1120,34088551882774),(1121,140754468831452),(1122,140754200207543),(1123,6936791011218812985484),(1124,116558367064148),(1125,100617327706267),(1126,139104932954332),(1127,1044962122512392367),(1128,139104932700348),(1129,60480052568134),(1130,990910679573217461),(1131,5839167558),(1132,8892186424225972928657),(1133,13691486236),(1134,13540387581146570522690),(1135,77380587539282836839481501),(1136,101712879058984),(1137,9335137995813104820386),(1138,101167352037526),(1139,824246703075016846),(1141,101167352135830),(1142,140754468831420),(1144,1139514621251829917),(1145,855770251199168654),(1146,81919253839900),(1147,1112492474403037332),(1148,828748653166493832),(1149,30240126828564),(1150,307042076661112988414421516332),(1152,959359089606295592),(1153,819737051435286580),(1154,1116974629257904180),(1156,563000536124137532),(1157,1080945831702069300),(1158,262470492037476332793191841836),(1159,74355727132375419045724295),(1160,959370087072440467),(1162,855785096552530070),(1163,104465886945415),(1164,851279847053607069),(1165,623994626029900987564490457236),(1166,1121523315305283753),(1167,77380587498732848208527522),(1168,101710597357608),(1169,972863841242349704),(1170,1139529467276009619),(1171,101708449873960),(1173,105015844151461),(1174,9076843046387410321542),(1175,116562259910788),(1176,9445872508949925167261),(1177,436899746759024689),(1178,4095654600562530762796),(1179,139100503318685),(1180,105015642783906),(1181,990909029164671124),(1182,74659729681894428019957924),(1183,139104932921528),(1184,277331515939669825596911108140),(1185,1153060607593250925),(1186,569516195697485668369336287366),(1187,136901614297140),(1188,9076870067983295602854),(1189,46733808001044),(1190,10134519894),(1191,563012082607030332),(1192,32989040254996),(1193,10805018672),(1194,1121512867863625780),(1195,136901613240372),(1196,454896551270432809),(1197,837766848812695697),(1198,486444290798026772),(1199,90712930852902),(1200,32039670540121858879045636),(1201,779215654804922503),(1202,76171182117838041390874820),(1203,623994324093810170665763152005),(1204,1139514621721690274),(1205,130299711848496),(1206,959382182504931349),(1207,310770916827136005),(1208,77380587359119061139497122),(1209,32989040255012),(1210,11990861078954968186946),(1211,67627213692964),(1212,828762948898160788),(1213,9335097462319832735908),(1214,7674633757517434462344),(1215,34088551882790),(1216,6789194548878142374023),(1217,463926291520200745),(1218,486444291267928132),(1219,9224412492627606724791),(1220,6641535016898080571444),(1221,454892702644117542),(1222,16912310364),(1223,55616122338037386487177237),(1224,1139543212379512994),(1225,68723033915412),(1226,62128917282848),(1227,53332488618013),(1228,833265998501306502),(1229,138000387637410),(1230,68723033899040),(1231,62125158744072),(1232,62128917102600),(1233,68727664943149),(1234,563017031214342189),(1235,11878760480),(1236,62128916791313),(1237,55531511914516),(1238,55531511914578),(1239,1026920776303419446),(1240,140754468700333),(1241,846777897297813668),(1242,1117019159478853717),(1243,1121496924677243028),(1244,6510313489),(1245,9224480046622017282195),(1246,62128917102660),(1247,67627213692996),(1248,6789226075725002719382),(1249,68725651431484),(1250,563000536661000252),(1251,55531042111558),(1252,141303955292272),(1253,15301697621),(1254,1026924631305814181),(1255,508962286787174438),(1256,1121499673590669445),(1257,828761849185280148),(1258,508960089911328797),(1259,6493974575108024533128),(1260,8117414157133615865989),(1261,1121499673590669476),(1262,68726255132717),(1263,88255274414892394825711620),(1264,10134519862),(1265,436895898602676292),(1266,76168082578372321199407124),(1267,6510256157),(1269,68725986992160),(1270,633901772789696058665725083805),(1271,1153060609338491070),(1272,6715317457704702353462),(1273,30240126844950),(1275,8560320698775009263749),(1276,47833453846550),(1277,68727664902197),(1278,454892702174330888),(1279,8117414157133615890579),(1280,1108016365787996386),(1281,62870636653085369849487502),(1282,68725651243059),(1283,563000534983155732),(1284,72845455256526777146785932),(1285,8449599696438547349637),(1287,7859114702455671259283),(1288,454917444138770437),(1289,8855229875236396712072),(1290,10805321808),(1291,62128917225501),(1292,436896998315434013),(1294,828762947488743560),(1295,7674566190327676371077),(1296,1121531562716471480),(1297,8855229876885664153736),(1298,508950741579571237),(1299,7010483410271739207822),(1300,62126433837088),(1301,972878685119103124),(1302,382838957232504861),(1303,562996686222671901),(1305,8389402653),(1306,1121531562716471465),(1307,32988100558865),(1308,1107986675685302420),(1309,828750302433935369),(1310,828750302298693641),(1311,936835043887792261),(1312,1135011022027194523),(1313,75324130598982),(1314,11208360079),(1315,508940846780121105),(1317,8255103046),(1318,1121531562716496053),(1319,794641),(1320,62128917282833),(1321,76169374120719644240347284),(1322,68727060832285),(1323,130300517253180),(1324,68723637919792),(1325,136901949841586),(1326,68727060406304),(1327,1153058410315186389),(1328,1153058409308528856),(1329,1499317),(1330,8560320698774472663204),(1331,68725181423645),(1333,62129655119889),(1334,508963389251969032),(1336,77380587633869427754893516),(1337,562997787881611284),(1338,562997787881807901),(1339,9445818464106941358256),(1340,7674638247921580048417),(1341,62127104729096),(1342,8892267488468502978696),(1343,562996688168656916),(1344,1121523316177813670),(1345,66497856833787026402869393),(1346,69823804902881143901438114),(1347,26391030841351),(1348,60480052568102),(1349,8412562077158187901096),(1350,9076694401758298259591),(1351,55617266090229096805867612),(1352,66497856833789775383339156),(1353,56630419439654),(1354,9335174000965120073796),(1355,9445872503451293073565),(1356,7969822201691711471749),(1357,633901773896041289189075361833),(1358,1116979028982603896),(1359,71334740861516989099909265),(1360,563017031214735420),(1362,563012082606833700),(1363,972878685320429701),(1364,609123930094064865856539369559),(1365,1121523316177961144),(1366,1139511872942538909),(1367,62126970707985),(1368,1139532216055070748),(1369,1040432681274720431),(1370,463918595072901142),(1371,1139534964633067703),(1372,846777897162416149),(1373,262473513614020486333089488900),(1374,9445872513900143747260),(1375,126458065109075),(1377,56630687973398),(1378,1139547611097522360),(1379,9076843046387410083975),(1380,972894631594852533),(1381,1153056760510832830),(1382,9445804949457486725286),(1383,1022420481855627428),(1385,1022418282630906004),(1387,8449626707038779580580),(1388,43985028849681),(1389,8523224525002509566087),(1390,60480052453414),(1391,1135011021691650204),(1392,8449437547608159715461),(1393,1153058960070008895),(1394,1842034377115516977),(1395,8892371076209278525576),(1396,8523251547150365401238),(1397,131951059410985),(1398,633901773896662832675353378978),(1399,66497856797758229383905413),(1400,56631627399206),(1401,56631627538470),(1402,1080961229026295973),(1403,6494006103054195196039),(1404,562996688168853533),(1405,7969952822021810364549),(1406,70126147164342885991891080),(1407,1121515066753286292),(1408,633901773527669423100053332116),(1409,1135032458745126981),(1410,125355601207437),(1411,1080968925809049744),(1412,1026919682966593668),(1413,7969952807730374058131),(1415,563012082606669841),(1416,68727060865041),(1417,1035926876180766772),(1418,1787976885251260420),(1419,62128917037073),(1420,7859141737249454235781),(1421,1026939476591943827),(1422,98966516506685),(1423,64382089111547529435299997),(1424,6752319061932744146996),(1425,77380587633869427754893521),(1427,8117526740522532208710),(1428,4612194980714644938793),(1429,62129655521328),(1430,4624934140076169162931527503552660),(1431,68726725304412),(1432,563005485268787285),(1433,62128917086216),(1434,8389484597),(1435,382843355748802580),(1436,2150190453584585897409895756611588),(1437,262473816140686350512724017158),(1438,64079746868077093224218708),(1440,815247201609728157),(1441,1153060607593275554),(1442,14905478176593353826336),(1443,125906363785349),(1444,68726255394893),(1446,53332421550148),(1447,454893802491289620),(1449,65288783381667507522052132),(1451,1044935730206638215),(1452,1026903737162039396),(1453,463924642386993193),(1454,123314344747336099095494722),(1455,8117540287063797440645),(1456,34155881006742070077235208),(1457,391843407506776071),(1458,7674638256168923963532),(1459,53330340872221),(1460,1040435979809628310),(1461,2292164849161604518157858751168516),(1463,563012082741321813),(1464,16912310332),(1465,140754468790447),(1466,564567156693471044646867304605),(1467,8389484636),(1468,116561924366471),(1469,68725651243067),(1470,68725986992195),(1471,307042983687519092713074475052),(1472,1080994217999040653),(1473,8892145892378209919121),(1474,90712461066248),(1475,76473265944715673285705885),(1477,26297235877335941832032260),(1478,74657958578269128305721480),(1479,30239858483222),(1480,247725470584791078),(1481,277332120402534598015944507438),(1482,68725651152941),(1483,594282856124500891624589729940),(1484,8389361723),(1485,2150158270771006118239079124811820),(1486,56631425687559),(1487,463926291117498400),(1488,59380540940324),(1489,59380540940356),(1490,75262642858011976906588310),(1491,454917444944371744),(1492,56631627014151),(1493,62129655373872),(1495,563009333827764284),(1496,53331616120840),(1497,140754200354985),(1498,26391030702085),(1499,15302492260),(1500,2400521),(1501,9298131907781208539284),(1502,9076883578784056918182),(1503,1153060609002537133),(1504,139104395632813),(1505,139104395952316),(1506,62129655373895),(1507,2271899778577775274351287710793772),(1508,68725651497020),(1509,9076883579334148505766),(1510,1819512527466668073),(1511,1671254),(1512,10773389486384832880644),(1513,55530034888709),(1514,56631627382820),(1515,463926292258414633),(1516,8412688192243149996164),(1517,454892702778163205),(1518,100615448461408),(1519,815233455163998304),(1520,138548599619708),(1521,139104932954300),(1522,55531511930965),(1523,563012082606932016),(1524,16912310325),(1525,262463237929061735117369688068),(1527,1130504673687797908),(1528,9297978721614351212598),(1529,6789217039383924539477),(1530,563012082607071317),(1531,959366236432547868),(1532,8389492795),(1533,16107798640),(1534,68722698330144),(1535,68722698223645),(1536,609136625549358428175966994566),(1537,136905372795096),(1538,66498484090639526938181777),(1539,1153060609002741965),(1540,8892267488468502978700),(1541,1153058960071073967),(1542,13691682868),(1543,6493974569610130817159),(1544,110620808023233943598080039),(1545,6510207008),(1546,68726255534157),(1547,130307430326404),(1548,56628540227631),(1549,463901001544548359),(1550,56631426162767),(1551,463924644199129120),(1553,7674638256168252850309),(1554,32988368994321),(1555,88255311515560969450618884),(1556,1121527164670107874),(1557,1630359),(1558,76171182117838041390612644),(1559,77380476935390587122073774),(1560,563012083211083824),(1562,92369111253032),(1563,7584186385),(1564,9224480046622151426194),(1565,9445872513900143747292),(1566,5192923331761425261500518847054021),(1567,563012082606833724),(1568,55531042029576),(1569,74356907728502485467431047),(1570,563012082606833717),(1571,563012082607030325),(1572,633898146676441593119226216516),(1573,7584096288),(1574,7969822201690503389317),(1575,9335174030109896540343),(1576,1121528813937426616),(1577,62129655521297),(1578,118759605018759),(1579,62129319985231),(1580,1049447026616762533),(1581,972878685320413319),(1582,9445804949456949657751),(1583,72846230123373860933148820),(1584,68916630859771112412479620),(1585,68915560935102388437680260),(1586,62870636653085369849487496),(1587,56630687875110),(1588,8892375604550803300525),(1589,1153058409375654072),(1590,1153058409375260841),(1591,1153058409979633848),(1592,53331615809553),(1593,83722024154955344087973954),(1594,9445854497302611009720),(1595,463901001544704022),(1596,6912925781),(1597,6789122481387224572037),(1598,1121526065091354820),(1599,450660955346235410771977764998),(1600,91816133959767),(1601,9187519006128649724039),(1602,9335174032860353700024),(1603,6789226072425796648999),(1604,136905171460325),(1605,1153058409308528824),(1606,307042983687519092713074475045),(1607,1153058408100176040),(1608,55531914567716),(1609,56631627522084),(1610,68725987041312),(1611,68725651120160),(1612,9335174032860353331369),(1613,9224480049372071608498),(1614,563012082606710825),(1615,6789217066326187851933),(1616,7969952809929598738592),(1617,9187519006122944765993),(1618,62128917282845),(1619,139104396026076),(1620,712771),(1621,1031427680908943508),(1622,67),(1624,29140413816852),(1625,46732801359901),(1626,46732935602205),(1627,9335178530960543547549),(1628,105015441514642),(1629,1121499673456427156),(1630,828755250236260497),(1631,972894631594926228),(1632,68723637919776),(1633,6510215185),(1634,1859788),(1635,972878686864015496),(1636,9335137972723360481437),(1637,81917643235378),(1639,81917307691037),(1642,990910679572709523),(1643,32988570296337),(1644,972865490509692949),(1645,1121515066753286280),(1646,1040457421158785193),(1647,7584202769),(1648,1153058410315055285),(1649,1135039063399170237),(1650,6789217066326523355284),(1651,62129789599785),(1652,68726725247029),(1653,68723033915428),(1654,7584178217),(1655,62871706577752443885592712),(1656,72845344589573134576918664),(1657,121510263562405),(1658,1062977070777794597),(1659,508960087763918877),(1660,53330475188253),(1661,83016819294246),(1662,4169419054460850004009),(1663,574474000483725265364055031941),(1664,76473782453516195873660961),(1665,100617260679318),(1666,116010759012502),(1668,53330340872209),(1669,828750302433837077),(1670,1648379043718479911),(1671,9150242665829321703544),(1672,1153058410315030712),(1673,1819512527802261548),(1674,136905372795064),(1675,2751758353),(1676,563005483322351657),(1677,1121523313090568342),(1678,959367887847833764),(1679,136904768659639),(1680,7584096285),(1682,60480052543575),(1683,70126220762173494240026786),(1686,47832447107094),(1687,14228750420),(1688,8117288054694178029629),(1689,60480052568151),(1690,1044935730676441223),(1691,17614360195764021198591594200123359236),(1692,1121523315976298665),(1693,1126024165750923442),(1694,8523251547150365376678),(1695,1071984270166999238),(1696,1085495069048881318),(1697,71335183677961894102401192),(1699,1139534964633034930),(1700,88859848212345678522023959),(1701,1040457421293019305),(1702,15089819494550180372486),(1703,563003285440069692),(1704,959366236768223379),(1705,47832917008406),(1706,1085495069049110726),(1708,972863841108033671),(1709,9150539924846748549268),(1710,9335079439122209964189),(1711,563003285574426684),(1712,8449626711987856973988),(1714,563000534513369133),(1715,131957436235919),(1716,138551150149807),(1717,391858251249369095),(1718,72846340749786860317974664),(1719,56630687997974),(1720,10846928735012546469897),(1721,138550612820022),(1722,495452590436704303),(1723,1918587496001439842308),(1724,563003285440167968),(1725,954862087519248519),(1726,62129185644621),(1727,139104932823228),(1729,1121513419298078901),(1730,47832447107091),(1731,98966181019700),(1732,9335097462319832473769),(1733,950360688592978068),(1734,100616858050722),(1735,68723637747741),(1736,563003281882980369),(1737,68723637968928),(1738,1135008823070654518),(1739,14315123789751604518916),(1740,131399223705680),(1741,8486249953917439901831),(1742,563003285574426644),(1744,7859128213254553370771),(1745,8560118009301302583429),(1746,1121528813870293176),(1748,1044962120431952038),(1749,9076653871010986516646),(1750,1121523865061089449),(1751,851279296895164548),(1752,131957302001805),(1753,131951059804241),(1754,824241753930367072),(1755,563012082606768164),(1756,10134519904),(1757,13691387920),(1758,68725986992208),(1759,126450280357970),(1760,623994323909329235074583462020),(1761,68727664771117),(1762,891803995751981191),(1763,1022438075987951764),(1765,68725986926624),(1766,1121522215793647785),(1767,119311306784854),(1768,9335137999114995163298),(1769,309519165997544756919495245870),(1770,9445854463208421359712),(1771,1121528263174127700),(1772,1139547611097129129),(1773,1116979029250982008),(1775,252559716987521837668862312452),(1776,2515281262251981731506388558430236),(1778,262463237744553761983627837444),(1779,1652857348336697348),(1780,136903760986196),(1781,71939646596753318401589398),(1783,1134986279256858705),(1784,2028404386586195586886435954900998),(1785,262460819745340580137078677510),(1786,1671264),(1787,7969714098256210960517),(1788,16913105020),(1789,14905446626106859135008),(1790,9187519004478375534743),(1791,53332153065540),(1792,9445872513899338244253),(1794,8560118009301034123397),(1795,8744747577974843482260),(1797,8707908163811694452869),(1798,5839142991),(1799,382836208453361669),(1801,136349576364152),(1802,15436709990),(1803,1139536064815734941),(1804,1463728157239992364),(1805,508960088233680925),(1806,74357830281905344559308966),(1807,8117526774614708363397),(1808,4612194980716322660393),(1809,9076870067985173766183),(1810,26297235872832342204661764),(1811,391858251249393671),(1813,68725987041360),(1814,9076870067985174806567),(1815,29140078370836),(1816,1630345),(1817,1463728156904374316),(1818,141303956168933),(1819,454892702644117512),(1820,9076870068535266394247),(1821,53330877685777),(1822,1121528814003601508),(1823,6789217039383924580437),(1824,972878685320405128),(1825,5838921747),(1826,463904850171043881),(1827,563005485268770898),(1830,9335079424828760301736),(1831,463901001410486280),(1832,7305658333200229924999),(1833,56630687957060),(1834,1153058959534121150),(1835,887277852578979900),(1836,132506655170758),(1837,56631426146372),(1839,549493036447842323),(1840,1139532216055169064),(1841,121502545084448),(1843,76169189653278907144962212),(1844,13429788191944442880044),(1845,262470492037476332793527459884),(1846,119688268305299409180672066),(1847,68723436593188),(1848,2150190453584401461496005454520324),(1849,8117540287062857785477),(1850,12819202210),(1851,309517049676330112222436499502),(1852,463926292661051433),(1853,6912925734),(1854,3173137230899041058820),(1855,6912925747),(1856,1121499673456312477),(1857,56630687752233),(1858,11208024151),(1859,626470203840285489743847989396),(1860,828755250706014353),(1861,7382818903),(1862,959370087072440498),(1864,7584096348),(1865,463926292795285545),(1866,563003285574426692),(1867,136345885007957),(1868,9298131907781208932548),(1869,59243416400319521383055493),(1870,34088820334630),(1871,122407539720160235898421252),(1872,77380587593317786634698909),(1873,262463237744567271133242507268),(1874,55528357437448),(1875,463926292795170823),(1877,17613609726801645310645872814238875652),(1878,62129655382057),(1879,68726724976693),(1880,76171551124786456408473790),(1881,67623992074276),(1882,436895898468458528),(1883,2292174755704676234238832587186220),(1884,70126147164368727669645445),(1885,2028404387190916764624879892971526),(1886,262474118076930293647676858374),(1887,12818284576),(1888,982950687764386498554651525143),(1889,8117540287059636330629),(1890,972863841108107399),(1891,1819512527668027438),(1892,454916894383292445),(1893,6789122477538799657095),(1894,563000534983155748),(1895,67627347927078),(1897,43985163067409),(1898,47834259185671),(1899,6715317466501063868470),(1900,8486529149602854748182),(1901,42041906563379013144303608042341171345),(1902,1035920279111090216),(1903,10805313564),(1904,10804756496),(1905,860244157368016937),(1906,92369781587996),(1907,66498779238544706290983045),(1908,1135000024628928636),(1909,6494042131851214160008),(1910,86321663098976),(1911,1085469776657326242),(1913,14315123785353289572356),(1914,1031427681043259561),(1915,1035927981732978822),(1916,16711606450),(1917,815249950523097250),(1918,70126147164364328347664516),(1919,8560320698774942154884),(1920,1035926876180881460),(1921,9445872497955278651548),(1922,136905372401833),(1923,74357498236005666428092549),(1924,855770250930708622),(1925,563012082606972988),(1926,563005485268770869),(1927,81920394960978),(1929,91812912316438),(1930,9187302802008508219542),(1931,563005485268770876),(1932,9445854497301805334697),(1933,1035953265332379730),(1934,9187519006122944626729),(1935,609126650177158998776142250116),(1937,55616122157887351930658825),(1938,74357498236005666428092550),(1939,74357498236005667501695111),(1940,828755250706038917),(1941,136905372786857),(1942,574473698252265855907775185030),(1943,62129789739049),(1944,9335083949870810767524),(1945,1121496924207546530),(1946,62127776047141),(1947,71335183677961894102442152),(1948,1139547059999383672),(1949,270245118056177705),(1951,9445872501254350430382),(1952,1000287592003346619396503273478),(1954,125358352932996),(1955,74355837812836562566922390),(1956,32989308690452),(1957,8117526762517664342163),(1958,29140078297108),(1959,62129655521321),(1960,47832447205383),(1961,15369674949),(1962,1022438075987558469),(1963,7342659926432953974919),(1964,14315123807345938309124),(1965,17614035657403322253988199937570127876),(1966,9445872503452903686301),(1970,1139532216055267380),(1972,3099179116718851145732),(1974,76472675441733133644497041),(1976,92368641335345),(1977,14942159959821339664388),(1978,117107988676704),(1979,26391030841361),(1980,7674566190327542120583),(1982,88517128986677),(1983,122406174444905658178486278),(1984,454896551404675113),(1985,136904701575337),(1986,118478862856832460708495401),(1987,12349530278),(1988,7010614031154278482062),(1989,1153058410315030697),(1991,55531914207237),(1992,6912958551),(1993,139103053717600),(1994,16039862359),(1995,1080967826297438376),(1996,69823915709446375725146274),(1997,5192923331459193766057317611405408),(1998,950371681360199812),(1999,9187302762968529674281),(2000,56630687719446),(2001,1080956276055539744),(2006,5132068672287477158941551637012628),(2007,25389397796478001449320452),(2008,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751670 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fc3f78a630715 0x13421c5c01f031a 0x293431488f70cfe 0x189607f84e106ea) (w 0xecc2df85870716 0xeec444438b831a 0x18921d9c38b003e 0x22241d986a50b0e)) (q (w 0xe2e0c6801f0716 0xece00f8c07106d 0x1f440ce8f5d0f31 0x226424c801f0a4e) (w 0x21cc1c583b3003e 0x68c6ae43b3803e 0x16fe69087988777 0x226400f88730776))) (q (q (w 0xe644ac43bb803e 0x3e433281a31f5a 0x7c43f881f0606 0x84c45d83da8c4b) (w 0x46c7d688f10bc2 0x189407c86650346 0xeec4048cf70f32 0x21cc1c588990b1a)) (q (w 0x1a8400f87ef0fa2 0x15dc52f43b38766 0xe2c1d9863d0d4a 0xb845b08b328777) (w 0x3e4c7cd43db8932 0x1d6a312c3b30776 0xfca313c19d033e 0x189c7d1868b95d6)))) (q (q (q (w 0x4bc09984031ef2 0xe6407680fd01f2 0x1a1c58084cf1702 0xeec46189b11646) (w 0xecc31e8d1109c2 0x4be31286650716 0x30345588cf717f5 0x323c28b85131cc2)) (q (w 0x4bc07c82468267 0x4cc4d886871602 0x323c1dd86650c4a 0xecc34f83b309c2) (w 0x4ce7708146825f 0x72c37c839b0645 0x1abc1008ddf0de2 0x25fc3ca834d021e))) (q (q (w 0x11b428d42018606 0x7ca123c0b902fe 0x31aa0f9c88d0932 0xe2e45d83590d26) (w 0x32421d9c5771805 0x13ec33b43bb838a 0xa6c6e885c8899f 0x276c5f188d10a8e)) (q (w 0x28da1c9c39312e2 0x18961cc85c9833e 0x1c162ca85930ab9 0x16562ca85930ab5) (w 0x3da2386c1f11d55 0x1ac43908e6d09ee 0x3d6c19144f7995a 0xa455d47238606))))) (q (q (q (q (w 0x1cae23285b08e4f 0x3074398c61d09b1 0xc345c6835e8e67 0x245c1058d7b1272) (w 0x214c4a7884a8ecf 0x140c6d68f050b02 0xea4424879d10ae 0x1d9c3be87f90f12)) (q (w 0x336c0d1836d0286 0x36b23b3c7b30236 0x1d2c18a835f0482 0x46c3b3807f00f2) (w 0x3142120c36d0c7e 0x140c4a747678b06 0x23cc02980a68eff 0x18c10c40538256))) (q (q (w 0x1312053c5690ace 0xc43fd47a7881e 0x151c0f647dd8ff2 0x1d2a2a3c25b04a6) (w 0x2e8a3f5c01f0062 0x59405548a3881a 0x2f3c0188d2e8157 0x229e319856e82cb)) (q (w 0x22f62d585a31be1 0x143a461c6650d11 0x3cea474ce5900c6 0x18dc65f48ef876a) (w 0x23fe5c58e2491ef 0xf2a483c1530795 0x114a489c16f071a 0xc4407492989de)))) (q (q (q (w 0x1274101494f9022 0x1c0c3a285b48407 0x276e34f8bb28b6b 0xd624f4c11b16d1) (w 0xf7c08d836f1902 0x23d419c49f59096 0x283618d83990762 0x154250dc30d1df1)) (q (w 0x327442b4a318ae6 0x212c50d87f90f3a 0x15dc429836f1556 0x18fc32b857b0fbe) (w 0x33fc3a54a3786de 0x8f40ae811d0256 0xdbc3d9857b1a36 0x3c74425415d946e))) (q (q (w 0x126450d87f9193a 0x24fc42b815d0fbe 0xdbc0d888531092 0x327416488569493) (w 0x15cc325884b0fbe 0x214c51b815d1492 0x286c3fc836f0362 0x213464289f482bb)) (q (w 0x313c31f8de902ba 0x3e7a164c85706de 0x27d650d87f90756 0xdbc4fa82ff1095) (w 0x368c3a542c98592 0xd745d2831505e2 0xdbc31f87b3122e 0x1d2a4fac5830236)))))) (q (q (q (q (q (w 0xd5c7778d351c0a 0xd5e3d983150626 0x97414c81a70171 0x121c24d87690102) (w 0xb243ef85830a4e 0x3a243b44a1b86de 0x28de0ce819f0f12 0x1d2a524c7b31e29)) (q (w 0x67451b87890f4a 0xbc450d47a5832e 0xd7c1058a490f4a 0x46c2c189f506ae) (w 0xb243ef863f06de 0x19746e942c99092 0x69c3b443578cbe 0x26840338071028a))) (q (q (w 0x1f7c4248847085a 0x574426836f0482 0x37a2120c2c910a6 0x9040ae884d1d0a) (w 0x57608d836f11ca 0x90670282f11271 0x9645ab807f1125 0x8f611e836b041a)) (q (w 0xb26018801f1091 0xeee1dd861d0c99 0x1e963fd801f0fb9 0x8a21a2c3450df1) (w 0x224e0e08ba1050e 0x6d40dc826f1ccd 0x20417d427b84f6 0x5c13782551e5a)))) (q (q (q (w 0xbee13a81b7036a 0x13e16682e5009d 0x32743df85731859 0x6ec0da826f0cd6) (w 0xc43be49f58f9e 0x6e41ba833b04f6 0x9ee3db81b5002e 0xc43a586ab0319)) (q (w 0x63600b80110036 0x103423488250e79 0x1f541d58d110f66 0x5c3d587c9031a) (w 0x155c29a801b0022 0x25ca0c6c6a30c76 0x3a4c3ab477d8756 0x6341bb836f0e7a))) (q (q (w 0x4400b827b0f6e 0x15dc496418d8036 0x6dc0c687c30c7a 0x63600b87d10376) (w 0x4421084e11805 0x15f42a8854f08ea 0x6343df81bb036a 0x1a7c2f1418d8fa2)) (q (w 0x3a0c3db4a1b8c76 0x29262d18b2a946f 0xf3450d87d50f76 0x9d62ab87cf04ea) (w 0xc434f8f8b0e95 0x1d0413a8a590faa 0xddc02782fb0b02 0x1edc1a08a370f3e))))) (q (q (q (q (w 0x6343e7827b0f56 0x5c00d863b0aae 0x1d5a027c7d10022 0x1f440dc804f1df2) (w 0x13e00d8011002e 0x6ec0db801709e5 0x4bc2b988a884eb 0x1f54018874b09c2)) (q (w 0x1f0c13a873d13ea 0x9ec3d5818d009e 0x4400d87d10f6e 0x16dc359404f802e) (w 0x6dc00b892c831b 0x1f0c32082758376 0x1e8c47a833c84f7 0x6e41cc83ab0762))) (q (q (w 0x12cc26c42fb836a 0x117e231845e89e7 0x1d043e789dd1d6d 0x2f343cf85750af2) (w 0x1c7c00b80110036 0xe124eec7c90f5a 0x340a2f6c5a30bda 0xf3c4fac7570236)) (q (w 0x5c00881b90036 0x19042b74a37836e 0x1f0c0dd81b70876 0x15d43df4a69802e) (w 0x339c2f7879f0b46 0x2a8e7a9855294df 0xb84558c5f10b42 0x4400d85750e7a)))) (q (q (q (w 0x2b060dd81b5002e 0x17c4450865d13b9 0x2b043a085a31542 0x1f3c53784930916) (w 0x5c008801b0bb6 0x1f543a582fb0b9a 0x29a43db87eb0182 0x5c008801b04f6)) (q (w 0x13ac33c427b8f86 0x6d42a747c389ae 0x95c3cf47cf8376 0x121c2258067044a) (w 0x6dc0da82cd0c1e 0x1c2439c83d2844b 0x8941f58a370df2 0x16842d185af0ea6))) (q (q (w 0x30417d842d0f92 0x34cc57982b10b9a 0x6c00b87eb0faa 0x292c33a42258022) (w 0xbec216822507a7 0x5c3f587d50182 0x157a112c0110036 0x30742f28d2503f6)) (q (w 0x172c30b865d08be 0x106433a8679088e 0x1f3c2a885a1080e 0x6d413782250f7e) (w 0x10b43e487ad0376 0x1f5406082fb0e96 0x4400d80170fd6 0x1f5421683d283f7))))))) (q (q (q (q (q (q (w 0x4400d80170fd6 0x1cf40fb89f4844b 0x6e42f387530afe 0x101c22381fb036e) (w 0xbec11285a10aa6 0x3043df81bb036a 0x1fac3ea827b085a 0x6c00b8011009e)) (q (w 0x896398855a8377 0x10b474581bb18cd 0x61a0ddc04f04f6 0x155c3d6873309e6) (w 0x1f542968c15085a 0x4400d80170fd6 0x6e41b88d1c84df 0x228438041b9836a))) (q (q (w 0x34c29d81c90d6e 0x111c01384f112e6 0x16240dc87ab1676 0x1794137844b0092) (w 0x155c32385350b0a 0x1f243a5842d03f6 0xac43d680c105f6 0x9ec0dd8d3315e6)) (q (w 0x4400d87eb0faa 0x1ab21e9c04f002e 0x1bd437884dd096a 0x1eac59d83d31ae2) (w 0x111c01380490372 0x87c2f2826f0896 0x2bcc2c485850562 0x6ec29a852d1a66)))) (q (q (q (w 0x3043a582fb03f6 0x1eb43f587d5085a 0x5c008801b0f92 0x13c13d85570c8e) (w 0x101c29d87c2809f 0x6ee65f84228373 0x2af20fdc3091219 0x127a137c6650d42)) (q (w 0x17045cb427b8f6a 0xbee28c8bc30d12 0xc0c06b80df04f1 0xf4e06b86d484f3) (w 0x4400d804f0ea9 0x12c42614011802e 0x108e4e184c2809f 0x3aca278c92f0aa5))) (q (q (w 0x14ee4d283b50392 0x13ac2818bf709a9 0x1b561868d3a8bcf 0xc6c0b88d830e95) (w 0x11545e783ff0806 0xffc6c146f58022 0x2eda384c0110806 0x1cc62d085a318fa)) (q (w 0x1cc433984fb1be9 0x1d2c1ff81650ea2 0x26fc00884550e12 0x30042b98741081a) (w 0xffc202863d0e62 0x5943a886f50802 0x1c243a5801108aa 0x31e43ac46f594c6))))) (q (q (q (q (w 0x1c243a58bcf0dea 0x1cf237ac01108aa 0xa5c548470988d2 0x2f3a398ce070aa6) (w 0x1ce6008845518f2 0x1d4439d8c9d0e11 0x4422a8bcf0062 0x2592384c6f50f56)) (q (w 0x1d643848bb70ae6 0xffc20285e50e72 0x4422a8bcf0062 0x1ce61478ad68e13) (w 0x1eb631e857b1469 0x1d2c20183ff1d31 0x138400884550e12 0x3e2a3e1c7090e96))) (q (q (w 0x1d2c3e1863b0d3e 0x138474c47c38e12 0x1d2c20183ff0cd6 0x1f2600884550e12) (w 0x286c13b88c50631 0x1f2c31c85731972 0x1d4409786650d3e 0x1d2c3e1863b0f92)) (q (w 0x10142f286f50e12 0x11545e7840307fe 0x185426a46f58022 0x3a44275850311b6) (w 0x3043a5840307fe 0x11545e787eb0ea2 0x37d437a88410022 0x26b237ac01108aa)))) (q (q (q (w 0x73a384c6730c32 0xc14191832501be 0x3ec3aa47c38736 0x4743aa47c981d6) (w 0x1d43aa47cf822e 0x1fc3aa47eb80f6 0x3744a548db80f2 0x8fc5cf49a59966)) (q (w 0xdfc26949bf8a5a 0x277619f837f997e 0x2562194ca050651 0x30f432849f5940a) (w 0x22fc314862f08ea 0x360a45fc4d109ae 0x27ca0ddc4e10376 0x1047394a0583ee))) (q (q (w 0x29a60de8972946f 0x2962537c3a90b91 0x168c5d04a9185c2 0x2b467938c009583) (w 0xfca56ac5150025 0x2112146c28d050e 0x379c2eb4ad78a62 0x2c36156826a9603)) (q (w 0x5fa592c14d02f1 0x3642520c1791482 0x13dc5e4419b8336 0x1ac424584930e42) (w 0x88c67d813e89ef 0x117420b422380ce 0x2cae1d88cd688bb 0x28c238ec48b0e39)))))) (q (q (q (q (q (w 0x107c74d4a318a62 0x2d2e2708140967f 0x1e7443a4b5186de 0x1e94519880a96ab) (w 0x265e281899696c3 0x1ffa5b4c46d1819 0x6643b14b6d935a 0x2e260de8ba09703)) (q (w 0x30325c5cd990add 0x2b425c6c4e1197e 0x1f145c686330876 0x342708f830c7a) (w 0x29443b14b8d9b0e 0x2e7e006843a972f 0x63c0c18a1f172d 0x303423d846d0ffa))) (q (q (w 0x2e342bb88071b0e 0x106c6064a1f89d6 0x13846c38a1f09ae 0x27bc7b28b42943f) (w 0x2384170849f0b9a 0x1e8c3238d110ffa 0x2d0e405869f0c76 0x1fec3ce8377025d)) (q (w 0xc725c6c4e11016 0x3d945c685351686 0xc7640587dd1016 0x1f7604984a31811) (w 0x15425a1c46b1819 0x259e0ee854f12ce 0x2b2e31d8acb1851 0x1ada5c6c3090e19)))) (q (q (q (w 0x128c6064b97805a 0xb6616c85f4974b 0x159c2b480631331 0x26660a7817680c7) (w 0x1dd218bc317019d 0x23a421d4bad8b72 0x1c341a74bc99cb2 0x1f5a5f6c6210962)) (q (w 0x5c43eb4bfb88d2 0x17d4499867882e3 0x306e5ce8c1a9267 0x308634485f90d0d) (w 0x278a184c309070d 0x1d47bc49e38812 0x2bee07e8afa985b 0x248a619c0fd1d85))) (q (q (w 0x10a491c78311ea 0x28c3d5827f03aa 0x2e4057846b0142 0x6940bc814f12b6) (w 0x2d261ec0930f46 0x12a423f4c4f8142 0x301e3508c0698cf 0x31ae29885751b11)) (q (w 0x32be01d84770841 0x257620685a312b9 0x1cca659c3770fe1 0x45c3a547338902) (w 0xa4415d4ccd823a 0x186c47742bb8712 0x155c0c34cd19346 0x2041bb8d6c830f))))) (q (q (q (q (w 0x2204749888a99a7 0xd043f889f71802 0x4ec0214cd7801a 0x107c04b8ac90a5e) (w 0xcb421d8cd70b1a 0x191c31586350c6e 0xcb6006801f01fe 0x110c3bd8a790a4d)) (q (w 0xe401a822b149e 0x28c48c4443837a 0x65c0ce8c230f36 0x23c23f4a798faa) (w 0x13ac6fc8c238836 0x17243bd8a790a4a 0x1364221833d0732 0x181c304860310ea))) (q (q (w 0x176c2b78e5503de 0x1fc4083858d0b12 0x110e32386390956 0xc3419c83550d79) (w 0x6b4163836286ab 0x21120d6c6450426 0xb1e00a85310876 0xc341c483530671)) (q (w 0x2ba41998efe86a7 0x18bc0078531072e 0xb1a064c0c9096e 0x32606380c906a6) (w 0x3145748335007d 0xe44163835501e6 0x32431c8395071e 0x32618685310c8a)))) (q (q (q (w 0xfa163c3b10f11 0x153c14f833d01e6 0x14c4109827f03c2 0xcd6064801b061a) (w 0xd4e1b186990c71 0x15a418680c5018e 0x3163228531066a 0x7842a7829f0679)) (q (w 0x9fc08f81ac818f 0x6c06480c5018e 0x212200dc30d0a62 0x2e7c20040c58182) (w 0x15a42b381b7042e 0x32600d85310c8a 0x14c4322899b1871 0x31a08fc01b061a))) (q (q (w 0xc3429881e1007e 0x30ac422411f823e 0x14c408f8213035a 0xffa08fc011061a) (w 0x1d4a0d6c55113ee 0x6b40f281b78dea 0x31c2658550835b 0x1a6449c863903c2)) (q (w 0x85c422806106c6 0x6c1868531035a 0x324322811f04ea 0x10a00dc0c90bb6) (w 0x19a454240c78202 0x47e28986888193 0x218a0d6c6450495 0x3582125c7e1133e)))))))) (q (q (q (q (q (q (q (w 0x47456d427583c2 0xd561868367066b 0x15c41aa8b47036d 0x45c1ea401b8036) (w 0xd5600d864506ce 0x6e1aa80eb0035 0x3be0778101036d 0xd563ef80310fc1)) (q (w 0x12e47988daf023d 0x351c1b1893918d6 0x85c00d85310c8a 0x138a1c4c5c10cca) (w 0x15cc271438f823e 0x1704298854f1e62 0x1994468838e8723 0x36bc14b8f98871f))) (q (q (w 0x6c2988391071e 0x641c483130b82 0x20a41914389823a 0x1f5c58e8a28871f) (w 0xe461c7880b100e 0x65c09c8adb0602 0xe3c5c087828273 0x32e41ac813b1ca2)) (q (w 0xd4c18082170722 0x15bc00c84c90a2a 0x12a21a9c2170c8a 0xabc1a9847f1b8a) (w 0x6c7a98553037a 0x85c2988d4b0032 0x6dc00883890242 0xd6409d850486a7)))) (q (q (q (w 0x17341708a59079a 0x19146a587ef0ade 0x202444e88990a62 0xe3e00d82171502) (w 0xe5610b869b06b1 0xc7c45e84f719cd 0x3b3433c802901ae 0x1db21cbc3ab0846)) (q (w 0x337c1cb84fb1ca2 0x1d143954397808a 0x3b3433c8d4d037e 0x21c427d8d4f0846) (w 0x1141d583970fda 0x3cbc43a4397995a 0x1ff2211c89b0fe2 0x201c264c7d71e5e))) (q (q (w 0xe5409d8423072e 0x173429a80c110be 0x352c29886450ade 0xe5600d81b7042e) (w 0x214c66f8dc50ed1 0x4841a9838f072a 0x15bc2e680110712 0x6dc10b85310c8a)) (q (w 0x24e4189870e8243 0x178409085c504fe 0x85c29886450ade 0x48600881b70032) (w 0x9fa1a9cf530a99 0x28bc3c5438f9e8e 0xe5642387fb10ce 0x4e60aa813911cd))))) (q (q (q (q (w 0x4e428a8a1318cd 0x79c14782710b8a 0x6400d81bd055e 0x18402c80110712) (w 0x3d4c0db812100ba 0x24e41988eb08273 0x154c2a885c50ac6 0x19147a984e10272)) (q (w 0xe2400c82170a62 0x6dc09080610022 0x15cc1c58a8c8273 0x18410b864506de) (w 0x55409c84e282ab 0x2d5a09cc1b70242 0xa3e2ba808703ae 0x4409080610272))) (q (q (w 0x3043fd4121836e 0xe263fc81399012 0x239c47981970721 0x344193438b87be) (w 0xc041c588cb1ab2 0x85c02e80591a06 0x6c0de81550712 0xd4c0088061051e)) (q (w 0x6409085c50a62 0x11cc344438b836e 0x36bc1c586650f96 0x44147801b0a62) (w 0x6dc00c85c500c2 0x6dc00c85c50a9e 0x1914467838f0a62 0x6dc03082170022)))) (q (q (q (w 0x32bc49780b08717 0x170479881a70aa6 0x9fc16582fd0d4e 0xcc41b1869d0626) (w 0x14c432281e71272 0x17402c80190036 0x184008828f02aa 0xe2c2b181b7042e)) (q (w 0x2154018886485fb 0x4fc0cb868a871f 0xe6414881090166 0x11dc1aa88c3035e) (w 0x4420c846b08e6 0x3df21c8c5c504da 0x4fc0cb83f30a4a 0x11b408480b315d6))) (q (q (w 0xe241aa84eb0a32 0x36bc157811f0d12 0x14c41c885530e72 0x17402c81210036) (w 0x17140aa8011051e 0x85c198801905fa 0x1a7435381b700c2 0x1840aa86450662)) (q (w 0x6dc1c58563042e 0x11dc63e405d87be 0x10344c240b388fa 0x47e189892a8213) (w 0x2102090c2df1655 0x632147c0ed01fa 0xbf62db877519e6 0x246c2b482091231)))))) (q (q (q (q (q (w 0x76c01f893d1956 0xe2e2bc83710a62 0x1bd21c8c1191d95 0xcfc0f283390622) (w 0x11f63108ed4872f 0x1374212843f1715 0x150c29f861d0a56 0x18741228674887f)) (q (w 0x234a122c6190b5e 0x2762265caf11a1a 0x1a845df44f78352 0x158e2c18cd28a0b) (w 0xe4a2c4c51913d9 0x16442da43938d3e 0x180e0818b3e8b6b 0xbea064c62d0191))) (q (q (w 0x3fc0dd42fb8cca 0x1a2e21384de8377 0x5ea34ccca91629 0x37c3d3417b834a) (w 0x99665482648d37 0x2fb213cccad04f1 0x87c10143fb87f6 0x3b342d08cf48407)) (q (w 0xeac20384bf19d2 0x290414b817e8e1f 0x381c5204739855e 0x22cc520452f8a5e) (w 0x1dd649c8daa8ea7 0x18b44cd82b90ad1 0x4c0db47a78c82 0x3bf2422c14d0f97)))) (q (q (q (w 0x22ce2988cdd03b6 0x153c01b85fd04b9 0x33740ed88b30716 0x2b7a1c5c3710a62) (w 0xc442548bd84da 0x124475a48cb90b6 0x46c1b38d5a919f 0x5fc14b804291a7)) (q (w 0x239e236846b1482 0x8a248dc2830a7d 0x6a4123492b9722 0x24be0788cd4848f) (w 0x21324c2c3731239 0x32da4cfc031003e 0x7c3ef49d991e2 0xad42b049ed8fe2))) (q (q (w 0x11742244a2f855a 0x30444e4a798896 0x2a362758d309503 0x11a256fcce10639) (w 0x2c0c2624ae9912a 0x22de0fb88b695e3 0x69c05c84a31bf1 0xb8416f889b0ef6)) (q (w 0x10ec5424b03859a 0x3a345458635162b 0x7dc1f9888b0732 0x1f540d38c7f0452) (w 0x77c0de8341001a 0x219c06088571606 0x2a2e3f8803903ca 0x1fc45458d170ef5))))) (q (q (q (q (w 0x1a72545c80b037a 0x1904353858d0f4e 0x2bc44582ed057a 0x39d45a080a31d26) (w 0x67c3cd877b10ce 0x2a2c0cb8875033a 0x7940ef80391102 0x1fc440586470faa)) (q (w 0xa4414e80ae8f4f 0x222c21d8a85031e 0xc3c1a78c7703de 0x30442b8d1d0602) (w 0x69c09e810b10ce 0xcfc1cc85c90ef6 0x1fc43ea87a715a6 0xa7607d831b001a))) (q (q (w 0x1ec01986250ef5 0x37e214ec7f1053a 0xf8447947a78126 0x138a0b6c0a302da) (w 0x219c7288425164e 0x121c0a689130ea2 0xb1405882b9032a 0x2464051816d015e)) (q (w 0x4fc32387d5077e 0x5b60d380f717c2 0x5fc0b683330085 0x37e40d3846d08d6) (w 0xd04323813d06f2 0x219a0b6c1a70162 0x5b407c88570182 0x4fc28a84e282db)))) (q (q (q (w 0x37e40d381790c8e 0x3d6c43342c58316 0xa417b83d1079e 0x2464405895112e6) (w 0x2ec0a681770732 0x1ec04087510fe2 0x69c3ea8895058a 0x296a162c0a10146)) (q (w 0x7bc6c242f7862a 0x2a2e559891894b7 0x3002559c00d1b81 0x12ec46b842516f2) (w 0x2a042b9863d0682 0x28c42a784750a62 0x71444085730a62 0x2c0e3f88a81037a))) (q (q (w 0x25cc421889504f9 0x2c7667e8ec684fb 0x14d457880df04f9 0x9f4651888084fb) (w 0x21d42568b031c86 0x9f6540888b0fe2 0x108623a8f070841 0x9f663c827d1015)) (q (w 0x344a397cc190e5d 0x1adc4b98895074e 0xc9a578c84301be 0x3502581c30301ae) (w 0x2a042bb88d7084a 0xd2a46bc88b03de 0x235c47d830315e2 0x31e42568ed51606))))))) (q (q (q (q (q (q (w 0x235e405827d1136 0x14c435984211461 0x235c0de81c51102 0x31e4445863d0aee) (w 0x12ec405827d1136 0x9f61a087f11502 0x9f4210c3750361 0x184a46bc88b1502)) (q (w 0x17342114af18bb6 0x20cc0c4813c8847 0x39543bd86310126 0xefc5148e75033e) (w 0x37e42758b2d0732 0x3dc0d184230a46 0x220424c8ec90f36 0x12b43ea83751916))) (q (q (w 0x226c540888b04fa 0x108e43a88d70fe2 0x20cc5828c7f1b51 0x18d4569843b1607) (w 0x2f82582c5e11852 0x2c143258141189a 0x17241ba877b0722 0x68c59683991232)) (q (w 0x2a043ea837501ee 0x1fc4445827d0682 0x13f43cd84eb0846 0x12b444089ad10ea) (w 0x173467387f08847 0x222c24c84231912 0x235c44d88751502 0x34407b89e48847)))) (q (q (q (w 0x31345f0814491af 0x19c038877b034e 0xc6c56f89c91342 0x2b824f2c63b06ea) (w 0x4945f08c770602 0x235c09e4b058216 0x22043bd81a7160a 0x2684749806700e2)) (q (w 0x10b44f28375095a 0x2a043f8827d0846 0x2bcc44048d790ea 0x7dc46b889b05fe) (w 0x2a041ba87f10846 0x42c6b7427d84fa 0x1e6c07b83d50847 0x22044458be509fa))) (q (q (w 0x18fc43a8c7518de 0x9f4410831d06d2 0x227c44548d79502 0x17944e488d693cb) (w 0x176c56548d79502 0x27243294acb8d46 0x9f4410863f06de 0x2202582c5e51502)) (q (w 0x15dc2be888b1cf2 0x1fc454088d7160a 0x2c161b4865691af 0x322a59fc27d1ae5) (w 0x225439a88811c6a 0xdbc43a87f11086 0x202c540827d1042 0x2ba425689e5167e))))) (q (q (q (q (w 0x32bc0eb8a4084fb 0x14c42978c7d0a9e 0x1e8408b85068e6b 0x226c69088748a0f) (w 0x141e283882093cb 0xc3c45e8eef08ad 0x1fc0ec8b19067e 0x141c1a08be10232)) (q (w 0xdc413e88570faa 0x149a22bc79b13ca 0x1dec0cc88751bde 0x115e3cd845704c2) (w 0x274c1c688bd04fd 0x12dc18886bd1222 0x2bec31b8a988a0f 0x22f60a0814717c2))) (q (q (w 0xb7c2e480ab0a51 0x1d4403a877b1bde 0x115c283819d0fe2 0x2ae03387d50f36) (w 0x141e3bd8def1985 0x141c03a8da10ea1 0x11c22840ab8156 0x25cc1d088fa88a3)) (q (w 0x1ec03a875093cb 0x6ec31b8c609503 0x2c2c77441bb9556 0x2ba607f8371028e) (w 0x2ef245ec0ff1179 0x31fc445832d0876 0x1dec749862b0c6a 0xec71d8881067a)))) (q (q (q (w 0x3fc203841f0082 0x2f84094811906ce 0x21d43f88d9510ce 0x2b4201dc375113a) (w 0x10944458e750886 0x137456181df03ca 0x18dc2558633067a 0xec26986290c5e)) (q (w 0x2f841b380ff0faa 0x2274574810b10ce 0x147a01dc8bd06ea 0x135c0218175011e) (w 0xcb420d8df8865b 0xe6419985c90ef6 0x3fc0948be10076 0x22f443a8ae90fe2))) (q (q (w 0x1af40a68bba8077 0x2a042834129896e 0x3fc01d813f0252 0x4a60c1803b90ea) (w 0x3fc57d80351b15 0x110e24a890c865b 0xf442938497091e 0xfcc1d6839d0b3e)) (q (w 0x65c43a8843112a 0x115c3f882df0f36 0x69c3bd81a301fe 0xcb4055403b8076) (w 0x3fc01d8d950286 0xee433812910ea 0xb3c094c4890885 0x14041f8839d0a4e)))))) (q (q (q (q (q (w 0x110e0ce8cf90706 0x1e9c0b6c2c502d9 0x167c221877b0f36 0x4b407f8843112a) (w 0x1fc443a8d950276 0xec270889d06e2 0x5b6049816c858b 0x67429383830251)) (q (w 0x1e6c0b685068253 0xf3c6fc845b0252 0x4ec3f882c507a2 0x22546ca8371025a) (w 0x227443a80ff1086 0x4f2096c03b09c2 0x68c5f080ab8156 0x4b443380ff053a))) (q (q (w 0xec270889d10ea 0x3fc79480aa8077 0x68c096886710ea 0x106c31b87cc8157) (w 0x2f84055416d9632 0x4b428a803b02da 0xf441e781288077 0x1e6c22b87f10886)) (q (w 0x210c44a845b0076 0x37e443a886701fe 0x1a6437e403b9ae6 0x4a60d383908157) (w 0x130c25784b107ed 0x14c4440412d898e 0x215c13e886682db 0x222a01dc03b053b)))) (q (q (q (w 0xb160f781f70a1e 0xfde2d18b890675 0x131c326846712c1 0x2240174443881a) (w 0x126c2068ad8805f 0x140c47a408990b6 0x2e4a22bc523164e 0x125e39984990922)) (q (w 0x12cc69282b108ae 0x200c44f8e7b0c3a 0x130e21687f90fea 0x202226ec2e51655) (w 0x202c18e86998f4a 0x1e9e3fe82e11492 0x17342ed8d331001 0x102c5a4844c8fab))) (q (q (w 0x22f62138bb09087 0x71c2958e2d0455 0x27e41a649619f1e 0x292620d84d693f3) (w 0x300a377c2f30ddd 0x1ef47804ad18b06 0x1fec3d382e10ffe 0x1fec4018bfb0ffa)) (q (w 0x2ba62be8c0295b3 0x2b644038be50ffe 0x1fec3fe831d09f6 0x2c2e74987fa95b3) (w 0x2c2c3f986a31189 0x15f42bb87ff1002 0x2c2e56c87f91806 0x2c2e5858ad10fad))))) (q (q (q (q (w 0x23d458cc1a3028d 0x191c47080670f06 0xec43bf4b3f95b2 0x16043ff8b3f0eff) (w 0xc743eb863b146a 0x2c2c4038ad90ff2 0x23d428e4b3f8ffa 0x19c18e89970f06)) (q (w 0x1d8c3fe849915b2 0x2c2c4038b3f00e2 0x2de630f8b5a8a3b 0x287c4008b13116d) (w 0x23d40d4813f0216 0x14744ab89970f06 0x126459f80710ec6 0x2b643fc8b0b100e))) (q (q (w 0x1fec3fe831d00ce 0x1ff458989a08a3b 0x300250fc51d0ff6 0x287a56cce31158e) (w 0x1ffc17087fd0f7a 0x287e32388e10f4e 0x300c2be8e930ffd 0x23843fd83b31002)) (q (w 0x287c40389570c8e 0x2c2e0d18b50943f 0x1f5c7c18b130895 0x1a8c40387a70932) (w 0x14743fc863b1a22 0x2cc43fe87fb143e 0x1ffc3fe87fb063a 0x1ff428e89a0967f)))) (q (q (q (w 0x287c59f8aab1626 0xbfc403451d8ff6 0x147650f8b3f0a3a 0x13843fc8f010ff5) (w 0x1ff417087bd0a3a 0x201c5e48f00943f 0x1fec27087f9143e 0x13ec2568b6d0a3a)) (q (w 0x14743fd84e10ff2 0x18e218ec31d0ffa 0x5c2065c0cd0196 0x13843fd87f9063a) (w 0x24450440cd8a3a 0x15d40eb823c82e3 0x147610688e4863b 0xc762ba831d1a4d))) (q (q (w 0x1d8c3d28b0f1015 0x94c40382cd05de 0xc743ff820d15ce 0x1fe606688090f46) (w 0x1fe402a807f1641 0x15459047f98a3a 0x10fc2d1880a9413 0x33440487fb0f4a)) (q (w 0x2b9c403810b0c8a 0x1fe40de81d51412 0x147418e87ff041a 0x30ac54241d58f46) (w 0x24e438586350626 0x147410687a303aa 0xc7631a8d0283ab 0xd040ea821f124d))))))))) (q (q (q (q (q (q (q (q (w 0x10fe0378bd283ab 0x258228ec4ab09b1 0x10fe21f806f084a 0x1c2e322831d0add) (w 0x22c05c8b430085 0x1ca40d187ab00f6 0x20223fcc78311ea 0x1ce24b0c0cd16c2)) (q (w 0x7543fc80b916d2 0x22c03d81a311ea 0x1fe63c187290f56 0x7a452084cd0085) (w 0x22c49187f905e6 0x23d408d81d500f6 0x1e0c39487ab0346 0x1d8c16f8f7683d3))) (q (q (w 0x1f5c0f7821703d2 0x1bdc26c41e983aa 0x10ec212804509be 0x10fc4b081e90e16) (w 0x14d432283410236 0x1ff43d287fb0182 0xe243d388070bb6 0x33440481d50fae)) (q (w 0x3d4c6b08c0c83d3 0x9fc4cd8986899b 0x54006805c8def 0x7a43ff8bc90876) (w 0x1334170895e80bb 0x1f5c3d584b70dee 0x7541c48bc9100e 0x84c0f780cd0f46)))) (q (q (q (w 0x191402e856f042e 0x1c2e0f487ff0a62 0x1e8c4cd81e30999 0x2f243d286a683c7) (w 0x84c38581e31caa 0xe24322805d0ade 0x1ffc29880cd1012 0x17141a9405d83d2)) (q (w 0x17340ea84c883c7 0x17602e85db100e 0x1720eac8f502fd 0x126c769405d87be) (w 0x4e6066813883d3 0x2002264c0f51bed 0x13363fd805d1172 0x1b6402684b50221))) (q (q (w 0x12442298e7b113e 0xd043fa88031f22 0x12243fd805d1002 0x130a088c4cd0a46) (w 0x174400811109d6 0x4e43d2880b0ff6 0x114a02ec0cd1012 0x1743fe41118e66)) (q (w 0xa9c155856080bb 0x19ca09cca2f07e2 0x118627f852308c2 0x15342a981dd0b15) (w 0xe2606683888987 0x277a266c3d10d69 0x1ba435881f500d6 0x158602e87f30fea))))) (q (q (q (q (w 0x1916013802d045d 0xdf216cc5ab05b1 0x1c7c450874d1822 0x109c22b437d921a) (w 0x148c27584ef06fa 0x200c2fa85ef0556 0x126416c84bb0fea 0xb8a1bec05d0fe6)) (q (w 0xe14228806f1c86 0x752171c427117a 0x101c2a982af1b5e 0x1bc5898b330a62) (w 0x1c542b083850042 0x13bc28187210f06 0x312c291819709d6 0xb8c3ff88031c86))) (q (q (w 0x1743f987d70932 0x12ec1be85a10fea 0x16a449941d58fae 0x75624c81d509fe) (w 0xabe2128e591625 0x354c26d82451a25 0xb8e2778b98848b 0x22f4421870d0e42)) (q (w 0x42c09e80671d4a 0x390c35886b7048a 0x916320843f03ea 0x8b422982e31799) (w 0x1adc03388bd1086 0x42c087881b027a 0x23d41228d851a5a 0x1e0c320843f0346)))) (q (q (q (w 0x3a4c3ea89611002 0xde425d87f51006 0x1f5c3fe83890ff6 0x91602e87f3019a) (w 0x18745ad8bc91001 0x1743f987d709b2 0x9143fd87ff055e 0x1e9c0ea87fa848b)) (q (w 0x1f5c3fe8245100e 0x33434c41d58712 0x9140ea880a848b 0x916246852283ab) (w 0x30f2157c7fd100e 0x30340408093164a 0x149c47a819f0ec6 0xabc24684eb09f6))) (q (q (w 0x1e0c0d181d5100e 0x1ff43d2880b1466 0x33ba157c0cd1012 0x1d8c17a8081174a) (w 0x12246068527033e 0xabc0d181d50ffa 0x1e944058a330f06 0xabe3fe80cd1012)) (q (w 0x2e4171c0931819 0xdf60d182f50102 0x1ff4243849b0ec6 0x140c3c1852703aa) (w 0x20243d2880b0ffa 0x39dc5a24389819a 0x13bc27f871f0cc6 0x1743f98389100e)))))) (q (q (q (q (q (w 0x202c3fe88030fea 0xabc06688090f4a 0xb8e1718a408713 0x2444b1898902f1) (w 0x7540cf876305c6 0x140c47a878309d6 0x1e9440587fd09f6 0xe240cb80cd1012)) (q (w 0x114c21786bb0042 0xabc3fa84ef09fe 0x1e944058e431006 0x1743f980cd1012) (w 0x9c40d42e38ffa 0xb8c26f84470896 0x13fc229805d0fe6 0x20243d2880b09de))) (q (q (w 0xabc3fa8803019a 0x1763fe83890a42 0x7560ea8ba506f9 0x1d8c0ea8a330f05) (w 0x20243d2880b1372 0x33602e87fd019a 0x201c02e8e910ff9 0x1e2a02ec7fb019a)) (q (w 0x288a066c85913ce 0x24aa0eac0a100ea 0xedc4a842af83e2 0xdf63ae885c85c7) (w 0x215a1c4c47d16c5 0x304425443f89fa 0x2c2469a447d803e 0x2041bc448d96ae)))) (q (q (q (w 0x216a26cc13f0282 0xf4438845618182 0x1ba436780e30f2a 0x198e01481cf0dd6) (w 0x1584339cf5111fd 0x25444b980290606 0x1a6620d8bb68ac3 0x4fc6ac84d716b2)) (q (w 0x239a36cc1a301f2 0x2bc0518bb71232 0x1ba604587bf0172 0x256c4e686990085) (w 0x6240a7813d0dd2 0x1efc0458ee702f2 0x21fc23e81a301f2 0x1a6636c885b09c2))) (q (q (w 0xc6c032842508ad 0x1bbc17c8a410572 0x2bc243895b0522 0x5343a080a11ef2) (w 0x5fc0bc8189029e 0x3e40d284bb0f7e 0x216c23e88810d32 0x1b6443484e110fe)) (q (w 0x1a6608c8b5880cb 0x19436cc093176d 0x234a374c07500cb 0x357a385c1a501ee) (w 0x21a4385805d0756 0x212c42d80311102 0x243416a8bc68e17 0x1d361bb8e888e23))))) (q (q (q (q (w 0xaec05a846d176d 0x3a43df817702f2 0x53436c81a50326 0xc0c6b28d128327) (w 0x1f9476a86b70442 0x21fc503874d01be 0x20bc43c8561095a 0x158642d80bb02ae)) (q (w 0x158440a82f70e15 0x13ac5db85151096 0x220448c805d0732 0x5340ca80a311e2) (w 0x5e217bc7bf034a 0x69434c82f701d2 0x64e0c9814d0db2 0x5340c980e902ed))) (q (q (w 0x36f20c9c6d9034a 0xc2c5c642f78932 0xc341b38d1c8ac3 0x1c2e08a81b68d33) (w 0x1d3663180eb036d 0x32222fec5fd1e6d 0xc442947638bb6 0x23fa3d1c01f0f07)) (q (w 0xab43d447a58052 0x1e9e18188c1069e 0x397a3d1c7a31135 0x1bac61347a9860e) (w 0x15c02a83588dd7 0x1efe576805c8f57 0x1e223eac28b0655 0x21723ebc4fb0a06)))) (q (q (q (w 0xb2442c47f3933e 0x1fd623e885a8593 0x172a3fcc4e1129d 0x14c4518854f0832) (w 0xddc55547fb8ae6 0x1fee0f387fa8ffb 0x1741d58a571a85 0x153c14f82a08fff)) (q (w 0x1ffc0d182a1915a 0x299c503878501a2 0xeac40780cb09f6 0x13d23ffc82100ba) (w 0x3ae20f1c53103c6 0x350c3fd85cb08f2 0x18f434687ff03c6 0x14c461487fd14c2))) (q (q (w 0x298435188130ae6 0x78c18d895683c7 0x78e2b988a91556 0x10ea346c94f09c2) (w 0x29c2b48567042a 0xddc64540a78a62 0x1fee1d58d4e8acf 0x153c20381db00ba)) (q (w 0x1a3441085f90a9a 0x15cc29888131852 0x295c63e47fd8ace 0x22cc02e83ab1cae) (w 0x259c409882109f6 0x1a340f185670c9e 0x203c3fe85730a62 0x1a362b988b28acf))))))) (q (q (q (q (q (q (w 0x78e0f184e10acd 0x20740f18ca30fb1 0xa720f1c7631026 0x1ff62b985679a3e) (w 0x85e10b8f571905 0x15323ffc4e102b9 0xdbc64585f91cae 0xeac29885731852)) (q (w 0x1ff43ff801b00ba 0x31f22fcc5730f8a 0x15cc3e247fd88f2 0x5560aa8c828fff) (w 0x45c645869306b9 0x14c4614863d06de 0x5540db83150ae6 0x37f468d41558bf2))) (q (q (w 0x200e2e58d429003 0x171437b84e10971 0x15ac109841d18fa 0x15cc31e800d0876) (w 0x55400780110a62 0x1fec0ae42138ffe 0x259444b84070ace 0x14c400d805d0426)) (q (w 0x5560aa85f90ae6 0x24fa109c5311001 0x78c0aa857306de 0x159e20e801282ab) (w 0x37022b5c61b13f5 0x49c29745f98026 0x31f44b285c508f2 0x14c461486930036)))) (q (q (q (w 0x49e1b78c8b0ae6 0x20e40db83151229 0x2abc3b6452f8022 0x153c14a829f048e) (w 0x107402080371006 0x49c2038caf0a5e 0x1e3434982171dda 0x21c442c8a751852)) (q (w 0x347c0ae8c8b0fc6 0x15cc298887506de 0x5543ff801b00ba 0xc442c412783c6) (w 0x49c68f815d042f 0x1d8c0f181550ae6 0x2002093c1e30426 0x1a4c0aac35b0c6a))) (q (q (w 0x31b4106836d0c7a 0x18f40aa41e38af6 0x37aa0aac20d06da 0xdb410681e30236) (w 0x3d2c37a41e38af6 0x11a440842139dce 0x18f440c8a35101e 0x78e0f182478af6)) (q (w 0x207464e812f1041 0x49c40a81e30fb2 0x255a1adc9571022 0x2044018827d193a) (w 0x49c40a835b101e 0xd6e0f187d9103a 0x9f220ecc9d00b9 0x49c40a80311662))))) (q (q (q (q (w 0x51a297c8111026 0x101c57d8aaf0de6 0x240a349c4d317b2 0x5cc51b46f3993a) (w 0x6ec68e8e8d1532 0x32743bf805d0f0a 0x208437986930c6e 0x20542708811025e)) (q (w 0x204c0f187d9024e 0xd6c297880f103a 0xd6e58887608377 0xc92297c3af0e05) (w 0xc43c5456b8ad6 0x13ac4fa46938f12 0x28e221ec43d0de7 0x18f419a874d01f6))) (q (q (w 0x1d8e18683690def 0x1fee018812f10a5 0x226a3ffcef90375 0x2562400c1c519d6) (w 0x226c3ff83010756 0x1743f6887d0ff6 0x49c0f181bb0ec6 0xdbc0dd476390c6)) (q (w 0xea40d1878a8fff 0x46c5a981971452 0x4bc6f482e1038a 0x3274433480382ba) (w 0x51c0d4877a900f 0x3e4117806700e2 0x1e6a404c4e105c2 0x71464e880919ee)))) (q (q (q (w 0x49c0f187ff1006 0x200e0dd815d0ec6 0x316c08b807b0de9 0x6a45a88809828e) (w 0x1dba405c0f909c2 0x265c3c7880b0b92 0x216c09788810756 0x1ffc24c815d1006)) (q (w 0x1d8c09381e30376 0x202640481409007 0xe4463d81930de9 0x3443b781a90236) (w 0xeac27d8a070b92 0xc450c88810f1e 0x6a450e46f590b6 0x1dac06880dd0f16))) (q (q (w 0x8bc03380710776 0x388414e803105c2 0x200c25d86f5038a 0x49c0dd87630ffe) (w 0x1f8409783548deb 0x1e04405835a9007 0x200c3f881bb0efe 0x1bd43f287630ffe)) (q (w 0x1f7a1adc1e3024e 0x200c3f8835b1662 0x49c37a87e50fc2 0xc3437b435b83c6) (w 0x49c3ff835b00ba 0x36da1adc1bb03c6 0xe644db86f5837a 0xcd43a689d101f6)))))) (q (q (q (q (q (w 0x212219ac30d10d2 0x21d437bc031025e 0x107419ac859066a 0x21d220ec7e310d2) (w 0x21d220ec41d042e 0x1f8c42c812f193a 0x2124434833500ba 0x78c0dd8763083a)) (q (w 0x6ec1b7835b024e 0x78e68f88488377 0xc446b840d1a31 0x15dc42c81e3043e) (w 0x49c43488130376 0x5541208bdc83c7 0x8343dd85771a36 0x204c0f187e306da))) (q (q (w 0x2f7440941558376 0x2b1452989e883c7 0x3ec545830d06d2 0xc343dd81e313a2) (w 0x204c0aa805d06d2 0x3ec5ef41e38376 0xda431e83d515b6 0x55402e81e3061a)) (q (w 0x18b472a41559026 0x5fa0f1c1b30bb6 0x12b440842419232 0x10340aa84fb0982) (w 0x5560938815101e 0xcd627083ab0879 0x49e0aa8127102a 0x6ec09389571b49)))) (q (q (q (w 0x91c3ec412782aa 0x1fe42de4127824e 0x49e09388210376 0x6ec093836f18dd) (w 0x55628c8d2e824f 0x91e3c481011679 0x49e09386a30375 0x264a0ddc2e11861)) (q (w 0x367413e435b8606 0x33dc02e43698062 0x132403a840286db 0x362c268441d827e) (w 0x17221ec4e106ea 0x323c02e476386ea 0x4c56a8a488ff3 0x200e1e78d928fff))) (q (q (w 0xddc0d8888d08d1 0x1c2e38581409037 0x15ec29889670d19 0x20be51a88528d1b) (w 0x15ec31e881b1e56 0x20e61728d089037 0xf9c16a82010cc5 0x137a44bccad05ba)) (q (w 0x802217c10f085e 0xa435b48ad854e 0xc943578d13021e 0x25fc1a78d850646) (w 0x17d2459c303195a 0xc8c1928c4b112e 0x168c24c83ab0606 0x37a471a884b0efe))))) (q (q (q (q (w 0x213c093821f0aae 0x2ecc42481b1105e 0x15ec31e8377146a 0x1bd2417c377123a) (w 0x34e431a8ad3141a 0x1dfc47a878919ca 0x212c40d805d1092 0x1744c28de906ee)) (q (w 0xe2c34646f5905e 0x19ac00883770dea 0x28d4417805d0af6 0x215a1c5c57b0c7a) (w 0xe2e1c587ad13b6 0x1bd642c886d08d2 0xe2c27d8b7708d1 0x14c44b344698dea))) (q (q (w 0x19ac2f289ad10b6 0x1cd472b87fc8f5b 0x1eb442d85311b82 0xc0c1ca857b135a) (w 0x281c068866b0976 0x13ec02e83ab024e 0x13ec4e1473590c6 0x1dac79581a90e6a)) (q (w 0xc0c1d583951372 0xddc25d812700ba 0x327a1cac4fb0cd6 0x6f43c5876b0c22) (w 0x216c458877f14a2 0xddc25d88630d1a 0x18462bd84fb0cd6 0x1f240ec894d04c1)))) (q (q (q (w 0x158c17a820f04ba 0x158e1bb857b0102 0x18442b189b90ed5 0xe2c27d8469072a) (w 0x9e21cac6f50022 0x22c4a64279809a 0xe544ed829c88d3 0xd2a1c5c38b0976)) (q (w 0x9e6181834d04f2 0x5a210bc2171091 0x15841a8439587a2 0x21622b0ccad069a) (w 0x17464e88750dee 0x2984670887110d2 0x158e3f1863d0766 0x2cc7bc8cdf0ed9))) (q (q (w 0x2b6479285cd0b32 0x14c42b980a70bf2 0x2be476f8c9d10d2 0x12b409383410c7a) (w 0x2164424803110ea 0x2eba059c7e310e2 0x3b7c07b8b2d0732 0x168c27585090f1a)) (q (w 0x322c6ea840d135a 0x21c4059805d06ea 0xc4256887503c6 0x158c27088591092) (w 0x78e1c583cd0aae 0x246431a8b0315a5 0xe445968f250876 0x1e3476f876d01ee)))))))) (q (q (q (q (q (q (w 0x26b42758509155e 0x12b43f18869081a 0x1a44053457b90b2 0x49c1a0863d0af6) (w 0x1a8c438869f10ea 0x2cc02e40a79092 0x192c270864f014e 0xe2c00881e30d46)) (q (w 0x2ca471a8868814f 0x1a7c43a87e30756 0x1d32059c6a310e2 0x1db22bdc7870622) (w 0x3b7c0d385f989ba 0x21a458888708c23 0x313462a857a8c9f 0x18442bdc64f0eda))) (q (q (w 0x2cc02e83751556 0x1a8c43a8871014e 0x29e1c581e30d3e 0x21a464e857b00b9) (w 0x21d455587e310e2 0x21d430883b30f3a 0x78e1d988710f3a 0x327443a869f0ac5)) (q (w 0x1f8c1d9887110d2 0x158e0f1837500ba 0x1742b180b314c1 0x2aca059c1e306ea) (w 0x28c42a78f2508ea 0x6f429885731792 0x18f44ac832310d2 0x216401887e30682)))) (q (q (q (w 0x78e09383031092 0xdd40d8864910e1 0x78e3f181e300ba 0x103c3718aaf0341) (w 0xd2c0f8870d0e02 0xebc1d88cad0f2a 0xc0417083f1073e 0x3dc0d88cbb10e2)) (q (w 0xec402e878d06ea 0x21d40f183990756 0x138442c88490062 0x1f8c43680a70166) (w 0x3362053c1270716 0x2d3c02e40b380ce 0x103e1d5822083c7 0x32b41578b630185))) (q (q (w 0x229a061c1c50606 0x3741dd456380ae 0x218c5fa885a8af7 0x2ebc0dc8db68c23) (w 0x1a8c578464f8b46 0x1b8e3058e748d1b 0x1a3237ac1a71859 0x1a36008863d0aee)) (q (w 0x146a37bc193036d 0x2bd40bf804308e6 0x28fc05c80a31f2e 0x69c37b80f500f6) (w 0x29543c7451b8dea 0x146e335887d0a36 0x18f429885731e49 0x1cd61c581270682))))) (q (q (q (q (w 0x29c1c5868d0a36 0x1ffc37b451b8dea 0x12644cb878f01f2 0x138405383b310fa) (w 0x1bd428d87350d1b 0x17f41ba8c8a8a37 0xaf414982f90c02 0x3c9456380a1016e)) (q (w 0x18f429885731912 0x69c1c581270682 0x1d44d380b68527 0x21f22fec1a70142) (w 0x1741ba81b114aa 0x1a3442584ad15f2 0x1e3c0ce83b10bfa 0x29c28d82930db2))) (q (q (w 0x174740878e8363 0xa4e1cc83ab0762 0x12e42f08efb0d1d 0x79c1ba8c8b1442) (w 0x14c4008838b0c7a 0x1ec228dcc890ae6 0xc641a984b90d2e 0x146c13885c503c2)) (q (w 0x15cc29881270682 0x28c225cc0151912 0x3c9400c84b914ca 0xe2c09383410c7a) (w 0x3c1c25cc5730a62 0xd0431e85310ae6 0xe5228dc38b024e 0x268458b839f084e)))) (q (q (q (w 0x1c424f85c914ba 0x155c0d9887d0b8b 0x1dbc0cf82df10f2 0xe2c0d8851b0fca) (w 0x17122fec0a7024e 0x1722e2c2df033e 0x17241cc83ab1976 0x126c4cb878f01ea)) (q (w 0x1f943b785fd0c6a 0x29c1c581b10a36 0x176c351860a8bfb 0xa4c43e81eb0aee) (w 0x1dbc2fe85c90b8a 0x6c428d87e510f2 0x29c1c581270aae 0x13844f5884a8363))) (q (q (w 0x12a4053819f0766 0x1ec37b42938152 0x398c032c6e900ca 0x212a254c5e5090e) (w 0x121c3c784a91af2 0x1dbc24380a7132e 0x14545db44a98526 0x6743c785e500ca)) (q (w 0xa4c3b780a70952 0x98c12f872280cb 0x8845b18bea84bf 0x97c2fec303195a) (w 0xeac50380d701be 0x36a212fc4fb10f2 0x18f421d869d0c96 0x10ec06446018bc2)))))) (q (q (q (q (w 0x31fc73a8b410c02 0x1bdc03d8361189a 0x1741ba80f70722 0x1b64032884b04be) (w 0x1794254819d0f1e 0x4405381270682 0x1dbc0d3838b0fca 0x2eda032c1b10526)) (q (w 0x1dbc032887d0946 0x12e2032c1b10526 0x17ec63e854f0082 0x166464485730a62) (w 0x6c403285310ae6 0x29c3de885a8083 0x1043f0886305c2 0x216c29881b30716))) (q (q (w 0x1f844ac80418082 0xeac09383030716 0x15dc1e68aca80cb 0x194210805c8193) (w 0x218c2d18f4e80cb 0x29c1c587e100ca 0x1e4c2e240658082 0x2ffc0d187971dc2)) (q (w 0x6c60cb81a715d6 0x1da41cc819f1451 0x2bec0198c4d10a6 0x20cc08a8637036e) (w 0x6c40a3814118b6 0x2002019c53500ba 0x155c0198303193a 0x19ac053838b024e)))) (q (q (q (w 0x1c2a019c04100ca 0x6c60d38c55189a 0x1940538b310065 0x2cc405340338082) (w 0x29a0d9c04100ca 0x97e02085a31e9e 0x138412f8b3110a5 0x19402080a70066)) (q (w 0x1d842758a508067 0x45439e807b1866 0x13840a3814118b6 0x2cc43bf87df1dca) (w 0x29c1c580330fda 0x1e02019c0650082 0x2cc43bf87df01f2 0x2cc43bf88f484bf))) (q (w 0xda212fc25f193a 0xc0c400429381a2 0x97c3f682931216 0x29c1c581270066) (w 0xce03280410cd6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1182075622925584638699248678375628351238979588),(4,1139548152262303761),(5,1805979735667294212),(8,163),(9,1671301),(12,1671303),(13,127008962437301),(14,1671315),(15,139102516093015),(23,364799480384324320418199528555119802122245),(24,16979255381),(25,1121528264114241661),(29,16912916604),(31,8560320698774942154901),(32,136904700829796),(39,50583239294995),(41,65591236260554299518615689),(46,1474612),(49,609138438975003871658649239729),(52,74357719596934549868150792),(67,824253301151514774),(68,8412152194060115058705),(75,8707894651364685815941),(77,139104932921557),(78,14647106643980540108804),(83,16711999584),(85,32039744214490568699592708),(86,56630687752199),(89,972865490508750857),(96,8120885333),(97,32040260853933970167242781),(98,116556353503319),(99,59244043621148172366184581),(100,136905372786751),(101,75566940541928664752095387),(102,10469687381),(109,1108002618603905186),(119,1080963426908545158),(132,59380406648917),(136,1010191112391524742975638306882),(143,860288146155643045),(144,68722228437009),(147,16711999542),(148,101165003055239),(150,3911124121526621863942),(151,1139536064345866327),(153,7969822183546949959696),(156,56629546836000),(165,495452590638030889),(170,1139532215987970132),(173,391858250309730311),(174,136903426236500),(176,418863904819781661),(177,131948911968308),(178,16980279500),(180,33551602663459632861003820),(182,1135034114925101156),(184,72845455256526777952116878),(189,544757697290689814531754999892),(194,508963386433019940),(195,277329702366427932968436203586),(196,990878239818940556),(198,1139543212379906212),(200,1319612968828518444),(201,8412422443576889213028),(205,68725986533393),(213,2150187974379776882291625731211270),(214,1040435979809603719),(215,626473226191728011716364353693),(216,8855410034067314475153),(217,136904700829781),(219,131951194325124),(220,534854477731978009061391564837),(221,563012083211083817),(230,10773132750418941878276),(231,10773348923201055662084),(232,10773348927599370608644),(234,1080960678330769543),(241,810703461955215380),(243,810742502202318980),(244,53331011903505),(245,1026915284316102788),(246,1026919682631049348),(249,16107004001),(252,56628070391815),(253,2150158270771006118240178636439596),(255,10846928735012546469894),(256,17614340000019892293831591029203386408),(257,9150666050372171538449),(265,544757999522158233935733112945),(267,16980279392),(268,819750800968704134),(269,1035923583082487942),(270,1035927981531652230),(272,279256165937225769),(273,534838459464552835211485028361),(274,60480052453446),(275,77380586962747861326274601),(285,67627347927127),(286,8560329682331811217570),(287,56631426015279),(288,544748327599101491687795622028),(290,62128917282895),(291,7822234720708013490204),(293,1080956275317325832),(295,463909248687333417),(296,13503516617594357866549),(304,815244451354149009),(306,4169441597750035791876),(307,25389656068923176257732614),(308,1130524467044843668),(309,3910993502292410744876),(311,139104396026044),(313,7969952807728293412997),(314,8449626711987857039533),(316,3173222820734921252885),(317,2292167330180503428140553277407276),(318,138546787311701),(319,102266259734690),(322,3911173669917072728105),(326,7315234848),(327,1117009815576559736),(334,16913170556),(336,574473397570296917097165570196),(343,247725470450524196),(345,5132043907440438895658787904135316),(347,8032106581893267862889342724923406),(349,105016045478050),(352,1108012517094187151),(354,76171218997757654090457127),(355,954848891298807869),(356,16979533920),(364,563012081197359145),(369,562980193548083220),(379,68727060832341),(381,9334975842585475784852),(382,9335137995816192155860),(383,136905372770488),(388,4501284810151336271898),(395,7748474768760792842387),(396,837769598330101906),(398,124806852034710),(404,4612100382582011887636),(406,7969952807730373795973),(408,1130507972356915350),(410,9187437884154241785897),(418,973052911028459847600014983206),(425,1062977070778040533),(426,139102449369128),(427,37783470270965980770877486),(428,855785096552431766),(429,68723168157716),(434,13691584552),(438,810710061843554333),(445,77380587593332633128149024),(446,1139543209627402326),(447,8597155632980245651604),(448,2150098844208105591414070947512326),(449,24741763350557),(450,11953940565911384195142),(452,47832447131655),(453,16711999657),(455,139104865648760),(456,828750302299693191),(457,9335173998771600531618),(458,274854729019061315146927759404),(459,69217939977471082215030897),(464,262463237855265752723526688774),(466,68725651234845),(473,136905372786904),(477,454910295165706260),(478,108313439338637),(489,14647097636781151133702),(490,9076626847213997441172),(493,508962289739964424),(503,436883252742324253),(506,80273342496835),(507,455616644918064994845545259109),(508,262474421489161483201370275844),(509,2150145892881106406623418683408388),(510,77380587633858429484122274),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(519,562984041973194793),(521,7748456756011550802067),(523,11953940565911115702276),(526,4381522934052738601692297142878353),(528,136905372786869),(529,83020040822869),(535,5838921735),(538,9335174030110769184952),(539,12027736550504854511622),(540,1884359),(541,1630342),(542,9187469457735514620052),(543,9298113844446847803421),(544,101166009729078),(545,269902968825057839341090422788),(552,47832446869511),(553,15053020595190753755202),(554,923326993851793540),(555,4462657513042613988432316111306804),(556,571996609764402336888499044514),(558,11953940565911451246596),(559,6241755206),(560,68727664812109),(564,707148164357005398),(574,1139536058171293783),(582,70126110077203802886299780),(586,53332421115933),(587,2251609940427082846475225064292398),(591,62129789739056),(592,3800421136335905292304),(595,563003284902903825),(609,614090803742624650714901151877),(612,7969714102104635875461),(613,13503521121745284743238),(614,14352044305545041469484),(615,563017030140862524),(620,614083548195233385059600990353),(622,68727060275217),(628,68726255476821),(632,71335072983978958327677060),(633,6107619398),(634,13691699254),(635,990895282651799685),(640,53331481591837),(642,139104395690157),(643,138548129792097),(646,2150173130585465956269840052797468),(647,132506655170726),(648,2292174755704676234238832385720349),(653,16711999717),(654,14160683078),(663,15089999660526044921902),(665,15436906723),(667,20605184100367327650158143197099343900),(668,7674633752568625463432),(669,563012082606710829),(675,4807386692408058821700975837905028),(677,1139527816062607517),(688,32038821863774984626946052),(689,74357719596926305678991495),(690,463926290647785513),(691,15369543813),(693,563009331076177940),(694,1071984270166769830),(701,454910295165706269),(708,77380587431177754084917405),(711,6936804533558808641621),(714,7181492294),(717,55531511914532),(718,32038969451241121964507145),(719,53330475032593),(728,13429734148748914294828),(729,47833319546887),(730,37480722248663321169739820),(734,1139547611097522392),(735,1116978477548839009),(740,53330340814865),(741,1135039063399170220),(745,792721505079361671),(746,1648379043718676526),(747,1648379043718479918),(748,1648378493358686254),(753,77380587615855029379383470),(755,527425932573040667241065750621),(757,279808000370411370678407462928),(758,802222928558244474498673328177),(763,633901773564603450788729421986),(764,648587073402175517),(766,2150150837689829395888759013261316),(769,69218862224589580804358277),(770,636377351706831180215142916232),(776,8855464044821612249173),(777,633899657944423628239222882449),(778,86321663098964),(786,103910358720529),(787,85771571437601),(802,37936372719621),(804,62126568210473),(806,55531042127892),(807,65289853238766847614820412),(816,508963388110798895),(817,17614299400537456790225941803330404373),(822,37782953708079925550268453),(825,26297235877348036929822724),(834,3099179117818564100100),(837,5839118358),(841,139102449270812),(842,71335183677958597782306964),(844,117110270763172),(845,46734747541509),(852,1751936540138848260),(853,1139547611097374889),(854,1769950938648330244),(855,55528894382125),(856,1787965337157812228),(857,1085497268072390820),(858,1751958533056086060),(859,1823994134176776196),(860,3318039),(861,1842008532686258180),(862,7748447747163028619411),(864,3318025),(865,53332018634781),(866,3318029),(869,3252501),(871,3318037),(872,3350805),(873,3726656680788855595061),(874,1126024165750923445),(875,6752314572629116993681),(876,1026907036435193956),(877,16107003945),(880,6107619350),(881,77380144857964063808282786),(883,3219749),(885,122105234464770586342391812),(886,3350821),(887,1085469776657268881),(889,8154023886062407295017),(890,114358941220999),(892,1769972931565568044),(893,14352044320389790793794),(894,1783483730447679532),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(898,7181492262),(900,563009333827960917),(902,2150098843603716459575852614696964),(903,70126146709430938404036629),(904,18112881625602677411431079099358388268),(906,3252549),(907,3318085),(910,2515298597341762042045660530229276),(911,14942340130748496445506),(912,14610298737421724516418),(914,22542538678277),(915,262473513614020486333089488917),(916,117110270566547),(917,13429734148748914237484),(918,828762943663153239),(919,17614360247760827874246398087079804932),(920,567044850418962585529831628948),(921,56630687965263),(923,1837536825943212090),(924,623988277361495025147052269716),(925,80273342496875),(926,756685010740740136),(928,1026900988382969956),(932,3006759),(933,954843394345042004),(936,1134987379439861884),(937,5111711973283744732749792606847120),(938,80273342496854),(939,819735405523927094),(940,1035908187637710950),(942,139104396042430),(943,31133049966878134462808085),(945,16711622708),(947,1121528812863422633),(954,74355837817346209910931618),(958,68723168157732),(961,1139542661348065367),(963,80273342496864),(970,47832917008403),(974,139104932790456),(976,824258248953725061),(977,1080932088410931287),(978,3210111791537005436934),(979,17614360195764928077464281604348329988),(980,549493036447866899),(981,855785096552194183),(983,54429382639636),(986,279808000370424893023302664236),(988,1139543212245295261),(991,633901773896662832674883518516),(992,125906229469331),(993,88255274563521079140515880),(994,136904768684215),(995,1121523864859746468),(996,99515802632278),(997,131955086737542),(998,990909030104334517),(999,100615448461398),(1001,68726255427661),(1002,490925348289355796),(1003,954848891298914397),(1006,8892253977669620965521),(1013,80274080735318),(1017,139103656943718),(1018,139103522725988),(1019,567041827846159126976353247292),(1020,1153058408100069428),(1021,9335133490563202809943),(1023,972894628037689477),(1025,68723436609568),(1026,62128916897829),(1027,9297667975438615879721),(1028,65288783485255803221450865),(1029,75263491412749013681840241),(1030,486444289657053225),(1042,454900949786730537),(1044,138548934582325),(1046,2150098844208105591415719610859524),(1048,2150098844208105591415721020260358),(1050,441403896880578610),(1051,16644669560),(1052,62128917020689),(1054,29140279623709),(1056,1116972980930379896),(1057,68726255362056),(1058,1080976071292313734),(1064,139104396042423),(1072,68725584339004),(1079,68727664844845),(1085,243207025671061508),(1090,51131451678741),(1095,100617462005910),(1097,463926289976598566),(1103,6912925778),(1104,68726724984891),(1105,59380540940373),(1106,9076653869361651949718),(1108,139104932921560),(1109,6442893364),(1110,144296673280162957671068393711234342780967),(1111,563009333223923780),(1113,32040260853936719080628262),(1114,56630687858696),(1115,463909248217456662),(1116,6912925718),(1117,1071984270166614182),(1118,53332153065480),(1119,633901773859764859622353707156),(1120,34088551882774),(1121,139104060407996),(1122,140754200207543),(1123,6936791011218812985484),(1124,116558367064148),(1125,139103523471460),(1126,139104932954332),(1127,53332018831392),(1128,139104932700348),(1130,990910679573217461),(1132,8892186424225972928657),(1133,92918531563606),(1134,13540387581146570522690),(1135,77380587539282836839481501),(1136,101712879058984),(1137,9335137995813104820386),(1138,101167352037526),(1139,41874921398441836868142348497662836869),(1140,132506655170695),(1141,101167352135830),(1142,140754468831420),(1143,562979093835259945),(1144,1139514621251829917),(1145,855770251199168654),(1146,81919253839900),(1147,972894631259168916),(1148,828748653166493832),(1149,30240126828564),(1150,307042076661112988414421516332),(1151,3210111786588733227012),(1152,959359089606295592),(1154,1116974629257904180),(1155,9298010288047657279635),(1156,563000536124137532),(1158,262470492037476332793191841836),(1159,74355727132375419045724295),(1160,959370087072440467),(1161,1135028614817218715),(1162,855785096552530070),(1163,104465886945415),(1164,851279847053607069),(1165,486444291670286381),(1167,77380587498732848208527522),(1168,101710597357608),(1170,1139529467276009619),(1171,101708449873960),(1172,1010196854899879905402200621122),(1174,9076843046387410321542),(1175,990910679572783251),(1176,9445872508949925167261),(1178,4095654600562530762796),(1179,139100503318685),(1180,105015642783906),(1181,990909029164671124),(1182,74659729681894428019957924),(1183,139104932921528),(1184,277331515939669825596911108140),(1185,1153060607593250925),(1186,569516195697485668369336287366),(1187,136901614297140),(1188,9076870067983295602854),(1189,46733808001044),(1190,10134519894),(1191,139102449483830),(1192,32989040254996),(1193,10805018672),(1194,1121512867863625780),(1195,136901613240372),(1196,454896551270432809),(1197,837766848812695697),(1198,563012082606972948),(1199,90712930852902),(1201,779215654804922503),(1204,1139514621721690274),(1205,130299711848496),(1206,959382182504931349),(1207,310770916827136005),(1208,77380587359119061139497122),(1209,32989040255012),(1210,11990861078954968186946),(1211,67627213692964),(1212,828762948898160788),(1213,9335097462319832735908),(1214,7674633757517434462344),(1215,34088551882790),(1216,6789194548878142374023),(1217,463926291520200745),(1221,454892702644117542),(1222,16912310364),(1223,55616122338037386487177237),(1224,1139543212379512994),(1226,62128917282848),(1227,68725986951197),(1228,6936818032816577216652),(1229,138000387637410),(1230,68723033899040),(1232,62128917102600),(1233,68727664943149),(1234,46733808017437),(1236,62128916791313),(1237,55531511914516),(1238,55531511914578),(1239,1026920776303419446),(1240,140754468700333),(1241,846777897297813668),(1242,1117019159478853717),(1244,6510313489),(1245,9224480046622017282195),(1246,62128917102660),(1247,56631627210784),(1248,6789226075725002719382),(1249,68725651431484),(1250,563000536661000252),(1251,55531042111558),(1252,141303955292272),(1253,15301697621),(1255,508962286787174438),(1257,828761849185280148),(1258,508960089911328797),(1259,6493974575108024533128),(1260,76473782525628771802038429),(1262,576945348160505232766885339284),(1263,88255274414892394825711620),(1264,10134519862),(1265,53332018872397),(1266,262463237633904823839481896966),(1267,6510256157),(1268,127006345191605),(1269,68725986992160),(1270,6198664521646495924264),(1271,1153060609338491070),(1272,6715317457704702353462),(1273,30240126844950),(1274,4612140932571314167849),(1275,8560320698775009263749),(1276,391851654649405462),(1277,68727664902197),(1278,454892702174330888),(1279,8117414157133615890579),(1280,1108016365787996386),(1281,62870636653085369849487502),(1282,463901001746030614),(1283,563000534983155732),(1285,8449599696438547349637),(1286,6789217068522593222717),(1287,7859114702455671259283),(1288,454917444138770437),(1289,8855229875236396712072),(1290,10805321808),(1291,62128917225501),(1293,9335174029561080299694),(1296,1121531562716471480),(1297,8855229876885664153736),(1298,508950741579571237),(1299,7010483410271739207822),(1300,62126433837088),(1301,972878685119103124),(1302,382838957232504861),(1303,56629546967087),(1305,8389402653),(1306,1121531562716471465),(1307,990910679572848773),(1309,828750302433935369),(1310,828750302298693641),(1312,623988277361513036796581281932),(1313,75324130598982),(1314,11208360079),(1315,508940846780121105),(1317,8255103046),(1318,1121531562716496053),(1319,794641),(1324,68723637919792),(1325,91815059841043),(1327,1153058410315186389),(1329,1499317),(1331,68725181423645),(1332,90713736273973),(1333,62129655119889),(1334,508963389251969032),(1335,436878303664775185),(1336,77380587633869427754893516),(1337,562997787881611284),(1338,562997787881807901),(1339,9445818464106941358256),(1340,11953940565910712549380),(1341,62127104729096),(1342,8892267488468502978696),(1343,562996688168656916),(1344,1134987380178100348),(1345,66497856833787026402869393),(1346,69823804902881143901438114),(1347,26391030841351),(1348,60480052568102),(1350,5903665250101810143293),(1351,55617266090229096805867612),(1352,563012079989465129),(1353,56630419439654),(1354,9335174000965120073796),(1355,9445872503451293073565),(1356,7969822201691711471749),(1357,633901773896041289189075361833),(1358,1116979028982603896),(1359,71334740861516989099909265),(1360,563017031214735420),(1361,1062975421309165732),(1362,563012082606833700),(1363,972878685320429701),(1364,609123930094064865856539369559),(1366,1139511872942538909),(1368,69219342060615725136855088),(1370,463918595072901142),(1371,1139534964633067703),(1372,846777897162416149),(1373,262473513614020486333089488900),(1374,9445872513900143747260),(1375,126458065109075),(1376,563012082741321764),(1377,56630687973398),(1378,1139547611097522360),(1379,9076843046387410083975),(1380,972894631594852533),(1381,1121528813937549502),(1382,9445804949457486725286),(1383,1022420481855627428),(1384,136905372663977),(1385,1022418282630906004),(1386,121510330343557),(1387,8560329707622524969126),(1390,60480052453414),(1391,9445854497300932427828),(1392,8449437547608159715461),(1393,1153058960070008895),(1394,1842034377115516977),(1396,136905372770520),(1399,66497856797758229383905413),(1401,56631627538470),(1403,6494006103054195196039),(1404,562996688168853533),(1406,70126147164342885991891080),(1407,1121515066753286292),(1408,277332119369408825901073874948),(1410,9187586561773535682741),(1411,1080968925809049744),(1413,9187437916043837882516),(1414,3910993502292410728487),(1416,68727060865041),(1418,69823804848830251388911750),(1420,972878685119086728),(1421,1026939476591943827),(1422,1000289707808156016120263254057),(1423,64382089111547529435299997),(1425,77380587633869427754893521),(1426,8117288054694178087052),(1427,8117526740522532208710),(1429,68722698199057),(1431,68726725304412),(1432,563005485268787285),(1433,62128917086216),(1434,8389484597),(1435,382843355748802580),(1436,2150190453584585897409895756611588),(1437,262473816140686350512724017158),(1440,815247201609728157),(1443,125906363785349),(1444,68726255394893),(1445,9187437916593795022996),(1446,53332421550148),(1447,454893802491289620),(1450,1121515066820100192),(1453,463924642386993193),(1454,123314344747336099095494722),(1455,8117540287063797440645),(1457,391843407506776071),(1458,7674638256168923963532),(1459,53330340872221),(1461,2292164849161604518157858751168516),(1463,563012082741321813),(1464,16912310332),(1465,140754468790447),(1466,564567156693471044646867304605),(1468,463909248217538601),(1469,68725651243067),(1470,68725986992195),(1471,307042983687519092713074475052),(1473,8892145892378209919121),(1474,90712461066248),(1475,76473265944715673285705885),(1479,30239858483222),(1482,68725651152941),(1483,14942173484365392265222),(1484,8389361723),(1485,2150158270771006118239079124811820),(1486,56631425687559),(1488,59380540940324),(1489,59380540940356),(1491,454917444944371744),(1492,56631627014151),(1493,62129655373872),(1494,1085494519158907076),(1495,563009333827764284),(1498,26391030702085),(1500,2400521),(1504,139104395632813),(1505,139104395952316),(1506,62129655373895),(1507,2271899778577775274351287710793772),(1508,16175128805),(1509,9076883579334148505766),(1510,1819512527466668073),(1511,1671254),(1512,10773389486384832880644),(1514,56631627382820),(1515,463926292258414633),(1516,8412688192243149996164),(1517,454892702778163205),(1518,100615448461408),(1520,138548599619708),(1521,139104932954300),(1522,55531511930965),(1523,563012082606932016),(1524,16912310325),(1527,1130504673687797908),(1528,9297978721614351212598),(1529,6789217039383924539477),(1530,563012082607071317),(1531,959366236432547868),(1532,8389492795),(1534,68722698330144),(1537,136905372795096),(1538,66498484090639526938181777),(1539,139104395894989),(1540,8892267488468502978700),(1541,1153058960071073967),(1543,6493974569610130817159),(1545,6510207008),(1546,68726255534157),(1547,130307430326404),(1548,56628540227631),(1549,463924641380319239),(1550,56631426162767),(1551,463924644199129120),(1552,9335178533711067709628),(1553,71334740884036637108084869),(1554,32988368994321),(1555,88255311515560969450618884),(1557,1630359),(1559,77380476935390587122073774),(1561,990910679572619397),(1562,92369111253032),(1563,7584186385),(1565,9445872513900143747292),(1567,563012082606833724),(1568,55531042029576),(1569,74356907728502485467431047),(1570,563012082606833717),(1571,563012082607030325),(1572,633898146676441593119226216516),(1573,7584096288),(1575,7674638256168252833927),(1576,1121528813937426616),(1577,62129655521297),(1578,118759605018759),(1579,62129319985231),(1580,1049447026616762533),(1581,972878685320413319),(1582,9445804949456949657751),(1583,72846230123373860933148820),(1585,68915560935102388437680260),(1586,62870636653085369849487496),(1588,8892375604550803300525),(1592,53331615809553),(1593,83722024154955344087973954),(1595,463901001544704022),(1596,6912925781),(1597,6789122481387224572037),(1600,91816133959767),(1602,9335174032860353700024),(1603,6789226072425796648999),(1606,307042983687519092713074475045),(1607,1153058408100176040),(1608,55531914567716),(1609,56631627522084),(1610,68725987041312),(1611,68725651120160),(1612,9335174032860353331369),(1613,9224480049372071608498),(1614,563012082606710825),(1615,6789217066326187851933),(1616,7969952809929598738592),(1618,62128917282845),(1619,139104396026076),(1621,1031427680908943508),(1622,67),(1624,29140413816852),(1625,1135044007711178792),(1626,46732935602205),(1627,9335178530960543547549),(1630,828755250236260497),(1631,972894631594926228),(1632,68723637919776),(1634,1859788),(1635,972878686864015496),(1636,9335137972723360481437),(1637,81917643235378),(1638,954863736451006548),(1639,81917307691037),(1640,563012079385419817),(1645,1121515066753286280),(1647,7584202769),(1648,1153058410315055285),(1649,1135039063399170237),(1651,62129789599785),(1652,68726725247029),(1653,68723033915428),(1654,7584178217),(1656,72845344589573134576918664),(1659,508960087763918877),(1660,53330475188253),(1661,83016819294246),(1664,76473782453516195873660961),(1665,100617260679318),(1666,116010759012502),(1668,53330340872209),(1669,828750302433837077),(1671,9150242665829321703544),(1673,1819512527802261548),(1674,136905372795064),(1675,2751758353),(1678,959367887847833764),(1679,136904768659639),(1680,7584096285),(1682,60480052543575),(1687,14228750420),(1689,60480052568151),(1690,1044935730676441223),(1691,17614360195764021198591594200123359236),(1694,8523251547150365376678),(1695,1071984270166999238),(1696,1085495069048881318),(1700,88859848212345678522023959),(1702,15089819494550180372486),(1703,563003285440069692),(1704,959366236768223379),(1706,1085495069049110726),(1708,972863841108033671),(1709,9150539924846748549268),(1714,563000534513369133),(1715,131957436235919),(1716,138551150149807),(1717,391858251249369095),(1719,56630687997974),(1722,495452590436704303),(1723,1918587496001439842308),(1724,563003285440167968),(1726,62129185644621),(1727,139104932823228),(1729,1121513419298078901),(1730,47832447107091),(1733,950360688592978068),(1734,100616858050722),(1735,68723637747741),(1739,14315123789751604518916),(1741,8486249953917439901831),(1751,851279296895164548),(1752,131957302001805),(1753,131951059804241),(1754,824241753930367072),(1755,563012082606768164),(1756,10134519904),(1757,13691387920),(1759,126450280357970),(1760,623994323909329235074583462020),(1761,68727664771117),(1763,1022438075987951764),(1765,68725986926624),(1766,1121522215793647785),(1767,119311306784854),(1771,1121528263174127700),(1772,1139547611097129129),(1773,1116979029250982008),(1775,252559716987521837668862312452),(1776,2515281262251981731506388558430236),(1778,262463237744553761983627837444),(1780,136903760986196),(1781,71939646596753318401589398),(1784,2028404386586195586886435954900998),(1785,262460819745340580137078677510),(1786,1671264),(1789,14905446626106859135008),(1791,53332153065540),(1792,9445872513899338244253),(1797,8707908163811694452869),(1798,5839142991),(1799,382836208453361669),(1801,136349576364152),(1802,15436709990),(1803,1139536064815734941),(1804,1463728157239992364),(1805,508960088233680925),(1806,74357830281905344559308966),(1807,8117526774614708363397),(1809,9076870067985173766183),(1811,391858251249393671),(1813,68725987041360),(1815,29140078370836),(1817,1463728156904374316),(1819,454892702644117512),(1820,9076870068535266394247),(1821,53330877685777),(1822,1121528814003601508),(1823,6789217039383924580437),(1824,972878685320405128),(1825,5838921747),(1826,463904850171043881),(1827,563005485268770898),(1830,9335079424828760301736),(1831,463901001410486280),(1832,7305658333200229924999),(1833,56630687957060),(1834,1153058959534121150),(1836,132506655170758),(1837,56631426146372),(1840,1139532216055169064),(1844,13429788191944442880044),(1845,262470492037476332793527459884),(1847,68723436593188),(1848,2150190453584401461496005454520324),(1850,12819202210),(1852,463926292661051433),(1854,3173137230899041058820),(1855,6912925747),(1857,56630687752233),(1858,11208024151),(1859,626470203840285489743847989396),(1861,7382818903),(1862,959370087072440498),(1864,7584096348),(1865,463926292795285545),(1866,563003285574426692),(1867,136345885007957),(1869,59243416400319521383055493),(1870,34088820334630),(1871,122407539720160235898421252),(1872,77380587593317786634698909),(1873,262463237744567271133242507268),(1874,55528357437448),(1875,463926292795170823),(1878,62129655382057),(1879,68726724976693),(1881,67623992074276),(1885,2028404387190916764624879892971526),(1886,262474118076930293647676858374),(1887,12818284576),(1888,982950687764386498554651525143),(1890,972863841108107399),(1891,1819512527668027438),(1894,563000534983155748),(1895,67627347927078),(1898,47834259185671),(1899,6715317466501063868470),(1900,8486529149602854748182),(1901,42041906563379013144303608042341171345),(1902,1035920279111090216),(1903,10805313564),(1904,10804756496),(1905,860244157368016937),(1906,92369781587996),(1909,6494042131851214160008),(1910,86321663098976),(1913,14315123785353289572356),(1914,1031427681043259561),(1915,1035927981732978822),(1921,9445872497955278651548),(1922,136905372401833),(1924,855770250930708622),(1925,563012082606972988),(1926,563005485268770869),(1927,81920394960978),(1929,91812912316438),(1931,563005485268770876),(1932,9445854497301805334697),(1933,1035953265332379730),(1935,609126650177158998776142250116),(1937,55616122157887351930658825),(1940,828755250706038917),(1942,574473698252265855907775185030),(1945,1121496924207546530),(1946,62127776047141),(1948,1139547059999383672),(1951,9445872501254350430382),(1952,1000287592003346619396503273478),(1954,125358352932996),(1956,32989308690452),(1958,29140078297108),(1959,62129655521321),(1961,15369674949),(1962,1022438075987558469),(1964,14315123807345938309124),(1965,17614035657403322253988199937570127876),(1972,3099179116718851145732),(1974,76472675441733133644497041),(1976,92368641335345),(1977,14942159959821339664388),(1978,117107988676704),(1980,7674566190327542120583),(1983,122406174444905658178486278),(1984,454896551404675113),(1986,118478862856832460708495401),(1987,12349530278),(1988,7010614031154278482062),(1991,55531914207237),(1992,6912958551),(1994,16039862359),(1998,950371681360199812),(2000,56630687719446),(2007,25389397796478001449320452),(2008,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751670 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19632783ab1995 0x32740d987df09c2 0x49c18180410716 0xcc1ba805d0756) (w 0x97e4bb89fa8367 0x102149cd130699 0xe2c3f681271f02 0xcc1ba805d0756)) (q (w 0x10621080338366 0x3240208cc100b9 0x128c69740418066 0x4431e87690c26) (w 0x29c3518577033e 0x121c37140c98bb6 0x176c06484fb0a46 0x29c00886a31596))) (q (q (w 0x10627085770082 0xeca064c2a707d5 0x212a019c0330082 0x220442d8031025e) (w 0x106019838b0a36 0x34407c83bb10ad 0x4fc03383da8367 0xd8667b879b0346)) (q (w 0x1e6c1b087ff17c1 0x6cc14e87f119ee 0xecc44d8cf70f36 0x1043f8803b00ba) (w 0x6ce053838b0066 0x2c7210ac2151509 0x8bc06b80df1ee6 0xc0c0e283bb12b2)))) (q (q (q (w 0xb8471b4361995a 0x3dc0f143698082 0x218c1b6878a83c7 0x4bc07c80ff0fc2) (w 0x1a7c56f436d8a6a 0xcc31e8cf70767 0x29c0d9838b06aa 0xf6c0f1869287b7)) (q (w 0x29c1b6835501a2 0x16f4020838b024e 0x1e0c43141e38366 0x29c1c5836d03c6) (w 0x78e0d985bd0082 0x1a7c5b981551ed9 0x441b480710ed2 0xda62de803110a6))) (q (q (w 0x5040a380351191 0xda402e8955155a 0x214c1ed86930346 0xd540f185bd0062) (w 0xeca1b4c38b0366 0x2a521b6c0330c7a 0xd841b643b3952e 0x217c431884705c2)) (q (w 0x49c1c5835506d2 0xd860d985bd0082 0x33dc1b4c5170f15 0x29c31e8adf117e) (w 0x218c1c587e10066 0xd84097869f0b7a 0x14d41c581b303c6 0x67434941b38082))))) (q (q (q (q (w 0x13ac14d8529155a 0x25a41fe827f17c6 0x1fec726849916e6 0x29c02e8955158a) (w 0x1a7c33285350022 0x6cc270829d0062 0x78e020838b0066 0x2dcc47881550d0d)) (q (w 0x440538cf70d26 0x1a7c332838b06aa 0x1384019829d0062 0x39d21b0c1e30366) (w 0x2b2c19183990a0a 0x7141b08dd70aee 0x4401881e30606 0xe2c1aa8041024e))) (q (q (w 0xcc0d984e1053a 0x15ec1d98692824f 0xa741aa869f0022 0x10341c5803309c2) (w 0x6cc09380411bd2 0x2a541e1869283c7 0xdd45628863142e 0x37a420681e300ba)) (q (w 0x6cc270829d024e 0xce0208033014e 0x852020c0131f39 0x5c48c83bf0772) (w 0x41c51b8d8a802f 0xec43c540a796be 0x7400c87ca824f 0x2a941cc8ab88367)))) (q (q (q (w 0x78e2068f0b12ba 0x6ca020c0190081 0x14640d9421591a2 0xdb628981b286c3) (w 0x1721bac6fb1eb1 0xf3c266437386e6 0xc4539827c8717 0x69408d8c7a8767)) (q (w 0xa5614a8e0a87b7 0x10862d185a90709 0x1c82254cca100b9 0x35ac3588df10b5a) (w 0x186432e80d301b2 0x359433b89510cf2 0x292a25cc303076e 0xedc25c86770902))) (q (q (w 0x13362f3805c8973 0x14663ef80c10fc1 0x27ea28dc0c113d9 0x1722b9c3ab1d66) (w 0xfdc02e4577820a 0x1fb40d88f7087ef 0x1e040ce83f30d46 0x293462c84d70a2a)) (q (w 0x34744e98a0d0c52 0x238464788f7197e 0x17425d864709c2 0x281a2bdc7f11202) (w 0x1cf22ccc3ab0a06 0x14543ff892f1ab2 0x16643c080f90b5b 0x3442d645bd89c2)))))) (q (q (q (q (q (w 0x140c29245ad89c2 0x16f42d687810b8b 0x101c45a45ad80ce 0x1e042dec51509ae) (w 0xcc3f380d10b8a 0x16f22e2c5ad09c2 0x17142cc878101f2 0x138401987e70b5a)) (q (w 0x30d420e45998fc2 0x14543ff8cbf125e 0x67c3c0876101f2 0x13842cc8197033a) (w 0x10763f8879f0af6 0x1f8425680331db9 0x17220ec41d0fbe 0xeac50340f781ee))) (q (q (w 0xc46188805c8af7 0x18dc32b854918c5 0x29c46a84d70c52 0xdbc62140a7887a) (w 0x3d345cd8324887b 0x15261f683f30552 0x243220ec41d06c9 0x414120459997f2)) (q (w 0x308c050873c820b 0xf24148829f1406 0x5fc7b6814d029e 0x906049879f02f2) (w 0x53c0be82bb0329 0x3de405a80550dde 0x40c078873d0142 0x24c3cf8c090482)))) (q (q (q (w 0x225400f884e80ab 0x27ec1418eb281e3 0xa361d3828d07e6 0x1721dfc3bf00b9) (w 0x74c02e41df83be 0xc6618d831883a7 0x17219bc33700b9 0x229402e433b8676)) (q (w 0xce619c805c8793 0x17207fc0ff00b9 0xcfc02e433d867a 0x16b6463805c867f) (w 0x172080c10100b9 0x3cc02e40eb81d6 0x3ee07d805c81e7 0x172083c10700b9))) (q (q (w 0x76402e437186e2 0xd9e1b3805c83b3 0xf1a186c30d00b9 0xcbc02e43c78636) (w 0xc3e187805c865f 0x1721dcc3b900b9 0x78402e41db83b6 0x7960f2805c83c3)) (q (w 0x79a1bcc31b06f1 0xc6c0f641e78636 0xcce199805c83db 0x1721e1c3c300b9) (w 0x26cc02e43c18782 0xf561ea805c8b7b 0x1722e2c60500b9 0x293402e45e79232))))) (q (q (q (q (w 0x1806531805c8bf7 0x172302cac900b9 0x25a402e460b93a6 0x18f64b8805c8c27) (w 0x172346ca9900b9 0x2b3c02e468f95c2 0x1b8e569805c8d2f 0x172374cbc100b9)) (q (w 0x2c6c02e46f796ea 0x1c8e58f805c8e17 0x17239acbf700b9 0x1ee402e474d9956) (w 0x1e0e68e805c8eff 0x1723d6c31b1ad1 0x354402e46bd8d7a 0x1ee64bc805c8f63))) (q (q (w 0x1723dec7c100b9 0x98402e47c19706 0x1f1e3e3805c84c3 0x1723e5cbf300b9) (w 0x2d1c02e47df9c3e 0x1ff671f805c8ff7 0x172400c93700b9 0x2a3c02e481b911e)) (q (w 0x20ce62f805c905f 0x172447cb4100b9 0xacc02e48979dea 0x229670b805c8567) (w 0x172453cc9f00b9 0x2ab402e48b1927a 0x152e2a5805c916b 0x172463ce4d00b9)))) (q (q (q (w 0x238c02e48d19322 0x25e04b805c91a7 0x17246aca0d00b9 0xff402e43938726) (w 0x235e4f4805c87fb 0x1722a3c31b0a8d 0xc6c52048e19d1a 0x1b5636a805c91c7)) (q (w 0x17247bc9dd00b9 0x360c02e47cd8f9a 0x240e18d8dae9203 0x1ce2485c91100b9) (w 0x36c02e47398636 0x31e063805c81b7 0x1d4a13ac27500b9 0x31a402e47538636))) (q (q (w 0x239e18d88e69223 0x172077c0ef00b9 0x6c02e4397872e 0xee01d805c8037) (w 0x17248ccbef00b9 0x1e8402e491d9b16 0x32e18d80ca8f43 0x172196c32d00b9)) (q (w 0x2c1402e46998d32 0x1f263e4805c9247 0x17226cc31b09b1 0xc6c2464247848e) (w 0x163e2c7805c891b 0x172495cce100b9 0x5c02e41b18362 0x78e0f1805c802f))))))) (q (q (q (q (q (q (w 0x172053c0a700b9 0xc6c120405d820a 0x15618d8054820b 0x90620a894b17b5) (w 0xc6e1b587cf0279 0x105642a80331099 0x24ce1168e230895 0x6ca49bc0f51d35)) (q (w 0x29dc662493d8a2a 0x12e429145698ad2 0x32b428186770b2e 0xc442e43b7876e) (w 0xc3c31c44b9882a 0x2d2448646398cd2 0x6ec75682b50906 0x2a0c44744838b46))) (q (q (w 0xee419e494b8bce 0x11e42a943b9861e 0x106431b832f09aa 0x14be1cf852e865f) (w 0x25763868a870d6d 0x168c2d5819117a1 0x25860e48ac08323 0x282a481c9030aa5)) (q (w 0x20a44a8496581fa 0x246e143891a92cf 0xcea13ec03104f9 0x306c73e49698c56) (w 0x25c631084b1069e 0x3d607a80e908a9 0x25de323820310c5 0x1edc3e789390329)))) (q (q (q (w 0xea41b4886692f3 0x119c2d843698756 0xeac33b89fb0b63 0x261e588876a930b) (w 0x216a4c4c0f707a9 0x2fd46f449918ffa 0x264e78c865510b6 0x9fa384c5a30e11)) (q (w 0xa4415d81311f12 0x16c34b86e3040e 0x171412e825900be 0x76c2fd88db1e5a) (w 0x1c2442d85810f7a 0xd0401987b709f6 0x21641bb89930cd6 0x6c44c3405f90ca))) (q (q (w 0x160442d80ff10c6 0x17c4238de9146a 0x21941bb8f0510c6 0x171625b8bd880bf) (w 0x1604431806510b5 0x211c6f48a350ece 0xeac181886506ee 0x13ec623406580be)) (q (w 0x13ec674476790b2 0x267e1c58ef29327 0x269e06f827912e6 0x1d9c2bd89930b56) (w 0x17c1d5821f10be 0x219431d806509f6 0x3c5c42d476790b2 0x1943b3886305fe))))) (q (q (q (q (w 0x216431d805f0756 0x326202fc86506ee 0x19643283770c76 0x68c3b580810a71) (w 0xe644788db11072 0x35fc46685811646 0x1edc49f86650d3e 0x194431886506ee)) (q (w 0x216427e878b09d6 0x19941b086828a73 0xcc451885c8ecf 0x16843b349b390ca) (w 0x1a7c2c0885b1366 0x14e4652878b127e 0xddc42c806510c6 0x19602f886710ca))) (q (q (w 0x1e7229cc2e5093d 0x21944d9c86706ee 0x219402f80651bd2 0x196568886480bf) (w 0x216c0328c4710c5 0x219402f88111b9a 0x1e2c4058986936f 0x2fd442389b70a06)) (q (w 0xddc42c806510c6 0x17c4088dcd10b6 0x19643289b310ca 0x219c12e81bd0651) (w 0x218c64c858305ea 0x13f41d480dd142e 0xd7c36b82528653 0xc6c07487550416)))) (q (q (q (w 0x6a404087b70f9e 0x258c0f646d787b6 0xc4c4ad8d350b02 0x3a43aa820b06be) (w 0x1b5c1ed87cf0636 0xca43c581a90f6e 0x18fc0328de90102 0x21641bb805f1022)) (q (w 0xaec2a341ed90ca 0x29c434186870b8e 0x37641bb848d0c96 0x34d2194c9170416) (w 0xca42c08afd160e 0x245c1af86310c6a 0x4d407487550416 0x1f3c31f83770f6e))) (q (q (w 0x68c18d41359bb2 0x37a427d8867026a 0x1940f684eb10b2 0xc6e432805f1022) (w 0xd7c10288f113fd 0xc6c46d8137062a 0x13ac27d8867026a 0x18fc1bb88590f6e)) (q (w 0x7b443280651bd2 0x14a402f88110f9e 0x7b43b5849b033e 0x46c794413590b2) (w 0x17c4088377026a 0x35e4433413590ca 0x1e2c50b88631932 0x1dac0cf849b026a)))))) (q (q (q (q (q (w 0x21640328de903da 0x17c408863f06ee 0x1f3c487406590ca 0x4d618680fb0f92) (w 0x4d43d087cf07a9 0x17c408863f00ca 0x196202fc86506ee 0x1a942be84351b9e)) (q (w 0x4d63fd87ce80cb 0xb7c0d18b2b0f15 0x17c3f081a70ed6 0x21945378762826f) (w 0x1dac0d1878b10b2 0x7b602f87e1034e 0x1e7443280891bd1 0x7b409b886710b2))) (q (q (w 0x1f840d3876b10ca 0x29bc3c5408980be 0x1dac02f87e10346 0x204218dc859034e) (w 0x92c0de81f70b7a 0xfcc1cc87e1045e 0x1f8416f803310ba 0x10d64ea88468653)) (q (w 0x224032831b0651 0x17c3f0886500e2 0x219c0d3876b032e 0x1d52044c1ed026e) (w 0x1edc1c889450826 0x46c044805f0066 0x4de432836f07b6 0x33245f185050bed)))) (q (q (q (w 0x216c1dd80dd0f16 0x1a7c31f87b7190a 0xf7c4f741ed927e 0x286a18dc69f0c7e) (w 0x46c1ef88e50586 0x7b418d836f0066 0x21941b7879d1bd2 0x21620f6c05f0fc2)) (q (w 0x1f8443182e1093e 0x3b8c4f7431b80be 0xcc42e831b0b9a 0x7b4408805f0fc2) (w 0xc6e432869f0c76 0xaee4f782bb0c19 0x177c4788a2d0f15 0xe644548de90576))) (q (q (w 0x1edc55e857d0b6e 0x216a15dc69f0cca 0x1a7c18d82bb1536 0xcc42e863b0cca) (w 0xc0c02f87e110ca 0x211a0f6c1ed1022 0xcc42e88c51cf2 0x2194351805f0fc2)) (q (w 0xaec7c088108577 0x1f8442d880710c6 0x17c0f688670756 0xeac3878d4e8577) (w 0x37a418dc4fb0af6 0x7b4433857d1806 0xca643282bb10b2 0x19dc13dc65d04f5))))) (q (q (q (q (w 0x264c2d585a91732 0x21644138de909f6 0x21740f688670756 0x218c17088650066) (w 0x104e02f87e10652 0x2e6433b846504f5 0x209c6a78d6519d2 0xb841d5803310ba)) (q (w 0x21640f6886709f6 0xc0c432805f0fc2 0x268213dc32910c6 0x7dc1118d370862) (w 0x25cc47782e1176a 0x265c3c580f912a2 0x104c13d88470932 0x2164044882710be))) (q (q (w 0x21740f688670756 0x218c18188650066 0x88e02f87e10652 0x211c6f480f915fd) (w 0x219c044885909f6 0x34409b427b90ca 0x9ec2e4876b0af6 0x218c24c89970f16)) (q (w 0x88c408836f05fe 0x7b443383ab0576 0x17c3f0885910ca 0x199460587be826f) (w 0x1a9403288c70c76 0x1d8c02f87b710ce 0x1964318865026e 0x23d44238de9014d)))) (q (q (q (w 0x2164275850309f6 0x7b6432876300be 0x37a40538515179d 0x21943b1805f108e) (w 0x1a8c495422381ee 0xc3463b881084f7 0x264215dc7e10602 0x2164432876305fe)) (q (w 0x4dc03288630446 0x211c20689c48447 0x1a8c17f87f910b6 0x4dc0f688630ec6) (w 0x194093886500be 0x6f419d40658446 0xb7c057876a83db 0xc0467d4223859a))) (q (q (w 0x1d8c044868d154e 0x21743f081f7026e 0xca602f88650066 0x1d43c581210ed5) (w 0x5140a087c901ee 0x1d8c0448329129a 0x204443287e1026e 0x19c125412180be)) (q (w 0x1f840fb80650bca 0x17c408803310ba 0xaec347424b90ca 0x92c09e810b129a) (w 0x265c308878b01ee 0xcc42e81211bd2 0x179443287630112 0x2164032849900be)))))))) (q (q (q (q (q (q (q (w 0xfdc42d4121826e 0xcc42e80fb0ff6 0xc3403288650ec6 0xfba125c1370242) (w 0xf3407b878b024e 0x92c3e783c907aa 0x4dc3b181210c7e 0x194170885910ca)) (q (w 0x10d2090c05f0fc2 0x20043c5819d01b6 0x4dc42c87b70c7e 0x484433806510ca) (w 0x21644ca80648497 0xca642c819d09fa 0x1d8c45a81bd0309 0x4844338065026e))) (q (q (w 0x2194019885d0fc2 0x19602f824b1022 0x3fc254867f014d 0xca44238de90ff2) (w 0x48443380650f16 0x17c43281370ec6 0xad44bf405f8112 0x168c55d40658562)) (q (w 0x19dc6b286790cbe 0xb4403285f28113 0x3e4171878a814f 0x144c5e7412181a2) (w 0x329c62588628497 0x152c3c5819d0496 0xc4450742e3908e 0x3fc3aa894d0653)))) (q (q (q (w 0x4a468b876a8793 0x6f40f283ef8eaa 0xfde07f833f1216 0x104e42c85c90ed5) (w 0x1af41c682e30795 0xe441e48755096e 0x21642e4876b034e 0x12ec14b81e5129a)) (q (w 0xa5e1fb839901fe 0xb7c171cd0910b1 0x1d5409484128723 0x1a0456a83ca8793) (w 0x107c04b87df053e 0xcec18783110792 0xe6414b86e3123a 0x172a14bc0ff07ee))) (q (q (w 0x1f7c419829f0d02 0xcbc48e841f012e 0x25e0ed86e30676 0x219c16689810c25) (w 0x21643c5819b05c6 0x32f409e876b0346 0x236c04b894d0eaa 0x76c3a687bd0732)) (q (w 0x3fc3db82970fc2 0x66e1888338812f 0xfba14bc1e51299 0xce40de81e50622) (w 0x3152197c399067e 0xfbe3b583c989c6 0x191c0de822f00e2 0xf221fbc7c900be))))) (q (q (q (q (w 0x2172218c05f0c8e 0x1c44bb8e4f031a 0x16f440884310ed6 0x17c04b839907ee) (w 0x3dc09388670f92 0xb7c1f743f7865e 0x191c19787c907ee 0x4b2197c09700be)) (q (w 0x17d42e787451cd2 0x127466f82e50e06 0xeb4218876b1832 0x11442e8863073a) (w 0x15d42bf878b024e 0x3dc3e488110602 0x1a5c19b803f01a2 0x1f840ed874d112e))) (q (q (w 0x14d442f8399065e 0x218a01fc097108e 0xb34172825d0afe 0x4b60ce8858824f) (w 0x69c0ea432f87e6 0x9743b5857f03ab 0x1e2c19782cd024e 0x76c01f80f70f92)) (q (w 0x982197c7bd11b6 0x94c3b581ef19f6 0x1ef446d82cd024e 0xcec18087b91022) (w 0x94a093c1db065e 0x1daa130c95b1e26 0x1edc085826105c6 0x20443de88db007e)))) (q (q (q (w 0xcec18783010f72 0x98609381db065e 0x49c13089530279 0x1ef446d803f065e) (w 0x986006894c824f 0x219c3c580d514fd 0xf041df83fb0e1a 0x217c1e78b150502)) (q (w 0xc3c3f088270f6e 0xd3c0f782bb10ba 0x1d54010834d0602 0x1b8c19f810b108e) (w 0x9843e4833b0602 0xc4404b81271022 0xa5c13087c90676 0xc440f640d5826a))) (q (q (w 0x4f403387eb0456 0x4d41e487c8826b 0x69c5e4885d03ee 0x28a416f88630ed6) (w 0x17c04b864707e6 0x35409387e1007e 0x3dc096878a83db 0x143c431412d8252)) (q (w 0x7dc117885d05c2 0xcec09a81bd03de 0x4f403387eb0622 0x3540cb81270fc2) (w 0x98409687c884c3 0x1f8401f841303da 0x6a46ad412d824e 0x3541c8876b01ee)))))) (q (q (q (q (q (w 0x25c01f81270fc2 0xd620f6c05f0c8e 0x321c09a42619272 0x1edc03a87c90c16) (w 0x20441c8876b061a 0x49c3f080d5025a 0x214111412d807e 0x67427e83f302ce)) (q (w 0x3443e480a110b2 0x1dac423812d027a 0x49c3f080d50722 0x7b43c58097007e) (w 0x1f841c8876b034e 0x16c201fc03f024e 0x98c7378eaf038a 0x25e29287e2810b))) (q (q (w 0x10206ac2d10cc1 0x10cc1124041896e 0x67404b41278b9e 0xe4a04bc7e30f02) (w 0x140c04b412d928e 0x245204bc1570fe2 0x1ffc021813b1276 0x4d607c841b0132)) (q (w 0x6b40f78af30fcd 0x59e32183df06c6 0xc0419287a50645 0x4d439e804502ce) (w 0x3e41d583650e72 0x190c1ef879f01b6 0x1ca425d89ed0fca 0x1fbc00f80970f02)))) (q (q (q (w 0x182c4e040458fc6 0x249c186879f01fe 0x36e3ec811b0fb2 0x1e7c4a5851506c9) (w 0x59e52787e2826b 0x4d609a87dd06c9 0x2b3439e82b915ed 0x1f9c35885e10042)) (q (w 0x128421284270e42 0x10bc24c84571c56 0x14540498179029a 0x12ec3ed87e908b6) (w 0x4d435387ed1c86 0x1e0477281670ec2 0x7c32380ff012e 0x1f8c06d851b07c2))) (q (q (w 0x59c3b081350366 0x3fc04b87811dca 0x252a06dc01f0fc6 0x1d8409a80db127a) (w 0x1e0407f879f02ce 0x1f8c00f80971dca 0x4d62978c2481b7 0x1bf438f809d0dc1)) (q (w 0xf3c6898029091e 0x129c3be89510a4e 0x67c1f6899d0552 0x14d45e341678756) (w 0x13ac2778c13008a 0x9ac08d8b991142 0xfb415481670fb2 0x67c253828d133a))))) (q (q (q (q (w 0x1f8c32387db0fd2 0x146c06d83ab0346 0x14542518054808b 0x1794022876106ca) (w 0x239a022c1a301b6 0x1cf202ac09300f6 0x53408280550ba6 0x5e447187ad0522)) (q (w 0x6cc28a809302fe 0x68c07c80db0ec2 0x15600f8781008a 0x154172819f1339) (w 0x1f8c28d80450fda 0x7c04b878101b6 0x145460240458fc6 0x11602287e080ab))) (q (q (w 0x1a94328857d025d 0x23342e08364812f 0x4bc02287ef1cc2 0x1e5475d40db8fc2) (w 0x36c20e87e2820b 0x248a022c0450fde 0x29d413e40db8c7e 0x25fc02688c082cf)) (q (w 0xc0c6b289a6809b 0x148a0d6c3ab0af6 0x73c37286fb0912 0x186432e8ecd13c6) (w 0x37c1d58535099e 0x186c6b241ed8af6 0x7b61d584cf03da 0x1ca111c4990e39)))) (q (q (q (w 0x1ab435f8225949e 0xfa42f9426381ae 0x110c59b84851826 0x12c1318499088e) (w 0x902131c499088e 0x12bc5bf424181be 0xa5e59b84c50756 0x12bc25e89c316fd)) (q (w 0x188c2738b7e8577 0xc7c15d84c10cda 0xa5e14582970642 0x401284371881) (w 0x1bfc376871b184e 0x187464884af08a6 0x11342408c408577 0x107428c87ee85a3))) (q (q (w 0x11602283550fc6 0xb8e656895d0e01 0xc7e02480511881 0xc7c6ef83d10191) (w 0x2f40d540c9995a 0x2b0a0d5c303000a 0x32b43978349096a 0x6642f582e6863f)) (q (w 0x1e5404e8f690e0e 0xc7c4fc83ed07d6 0x3064056842d1a66 0xf3c17142e7995a) (w 0xe6c38642e387a2 0x3e46678798865f 0xd560188905071e 0xb8444c8f39194d))))))) (q (q (q (q (q (q (w 0xf3448b8045025e 0x21041c783ed07e6 0x3e43cc83a901da 0xd5440f8031120a) (w 0x21ca1aac38f01fa 0x3e43cc8355033a 0x10426a4355871e 0x22c0498f4506c7)) (q (w 0x204174897d015e 0x1f447b680a3025e 0x284a1b2c38f0a2e 0x28c1748391994e) (w 0xe3c28b87d11eda 0xf0a1c9c07506ca 0xbec2e085311206 0xe3c41b84391ea6))) (q (q (w 0xae41c8439d801a 0x1d41c9839d1ca2 0x145c3e88f6d0146 0xde21c8c365071e) (w 0xf0c2618c7b08b2 0x84c42085c11b8e 0x22640a688371ea6 0x9b41f08ca7032a)) (q (w 0x1f447b680a304ee 0xe441b2838f0a2e 0x6743cc819f0ef2 0x84e1aa819710e6) (w 0x2041748a9d015d 0x28c1c8843b0426 0xe3c28b87d11eda 0x6743cc819f0ef2)))) (q (q (q (w 0x84e1aa819710e6 0x384c1b2c08b0311 0x1e643bc85170426 0xe3c439819d033e) (w 0x145c1b2421386aa 0xd967098355071e 0xd8a1c8cf39071d 0x236046808f077a)) (q (w 0x107c2db86090d29 0xbd4333812f1876 0x63c05743638dde 0x4a046c363011a) (w 0x22620c7c4d50836 0x224441f845b0a22 0x21cc3458799092a 0xe44046818f0082))) (q (q (w 0x1f440d3807b06ca 0x42c1098355071e 0x23608d881f1c26 0x5f2097c081025d) (w 0x234432418f9b62 0x2e6425f8f48811b 0x1442ad4213873e 0x1bf430b8ecf07a6)) (q (w 0xeac5cc8677140e 0x281c3938ecc80a3 0x35da1aac3ab1732 0x113422380230096) (w 0xd961e1869286c7 0xd521c8cbf1101d 0xc0c6b2897f07a2 0x1f5c21f879a86ab))))) (q (q (q (q (w 0xe764f8880e8727 0xeb640780c11021 0x23ca1dec0c110b1 0xc43b543c1948a) (w 0x191c02f43c98ed2 0x6cc70083c687df 0x286c1368277042a 0x85634f86650066)) (q (w 0x3db407a8845031d 0x28c05088f111be 0x11416680811426 0x216424c8f4f0bea) (w 0x17942d081970f6e 0x63e2d08c370ed6 0x63c3c5819d0591 0x1d720c7c3ef10ca))) (q (q (w 0x2044064897f079a 0x193411e80d70642 0x1140de861d0af2 0x20342a1853d0fe6) (w 0x216c20682411146 0x1edc0c788630b6e 0x3262d083ef10ca 0x3b6a0c7c6a110c5)) (q (w 0x14f43c5861d1e1e 0x8f642d840d134a 0x1144a88d8d1021 0x216424c8f4f1a02) (w 0x1dac11e85c30f6e 0x19ec0c785e5186e 0x65c2d080c90cfa 0x11404384d88643)))) (q (q (q (w 0x21642718f4f129a 0x30dc3b581970f6e 0x3743c584f707de 0x8f42e1832101a2) (w 0x63c2f28c370ed6 0x1684064867d0cf6 0x2042043c4bb032e 0x112064c03f06ce)) (q (w 0x18d419c40dd84ba 0x76e0ed8044831f 0x8f607583110675 0x66a12ec0f70565) (w 0x3a5413e419b81d6 0x1f04632888e8567 0xd40db432194fa 0x11219ccc5b028e))) (q (q (w 0x1eac7ba407980f2 0x13844098aff19b6 0xfee7c0874087ef 0x3e0443444138eae) (w 0x964022441d9026 0x10b472c886a84b3 0x12f43364431884a 0x10de456897e886b)) (q (w 0x209212fc1c504bd 0x10341dd84bd0da6 0x11e45e74227844e 0x10fe01486848873) (w 0x622221c8c1009a 0x3043aa418995aa 0x1a8421c88ec88af 0x7c4a744599786)))))) (q (q (q (q (q (w 0x6a412e44799022 0x314c02289270eca 0xf0c46185a11d5a 0x3d043e1425d8bca) (w 0x1c7c48686ed1a9a 0x111c0258bc516ba 0xaac27684f91666 0x12642fa82dd0bde)) (q (w 0x55628b815485bb 0x25a1ffc01107fd 0x20dc35584e10c76 0x11540db8755003e) (w 0x1d440b287510022 0x3c204bc01108aa 0x1cd412340f184fa 0x91e3f984b882cb))) (q (q (w 0x31ea240c1a90991 0x40c3ff448d8352 0x3e0078192891f 0x9f20c9c07b126d) (w 0x164c0b444a993d6 0x10f631f843c82d3 0x235225cc5911281 0x16445e344bd8756)) (q (w 0xe562c98394897f 0x642261c3ab0ad5 0x190449641918b22 0x40e08181888993) (w 0x17b20c4c1c31eb5 0xa1c38844e78b52 0x13de6568e7c850f 0x11061a084411381)))) (q (q (q (w 0x1121bbc3770089 0xbbc02245058b06 0xbc6178804485df 0x1120e9c1d30089) (w 0x15fc02245118b02 0x146e2ba80448a33 0x1122a1c5790089 0x8c402242f585ea)) (q (w 0xbae17580448463 0x112174c2e90089 0x8e4022424d849a 0x20604080448473) (w 0x11203fc07f0089 0x1dc022407d80fa 0x7660ec804480ef 0x1121b5c36b0089))) (q (q (w 0x81c0224205840a 0x8261048044840f 0x112107c20f0089 0x75c022420d841a) (w 0x7760ee804483af 0x112121c2430089 0x92402242338466 0x8d611a80448493)) (q (w 0x11211bc2370089 0xdc4022420b8416 0xdce1b9804486e3 0x11212ac2550089) (w 0x96c022425384a6 0x11612b804484b7 0x86a10cc21f0431 0x87c0f5421b843e))))) (q (q (q (q (w 0x79e10f81e683d7 0x163212bc21f05f1 0x87c2c542f9843e 0x156e10f85868a8f) (w 0xde2041c21f0105 0x1794101421f843e 0xde60ed85508407 0x15d62d081bd0ae5)) (q (w 0x15342a8829b03cd 0x15e61bb86568537 0x15422bfc9e10279 0x1df404b45818a32) (w 0x1d0457987548b07 0x1c8c28f458783de 0x19ac3be87cd061e 0x100c0de83ff012e))) (q (q (w 0x162e0da827f08aa 0x1d64106877d0ead 0x25c0eb81d30b0e 0x8242c5458d837a) (w 0x161a2c6c58d0466 0x16343ac858303b6 0x16842b94583837a 0x1d642c3835306f2)) (q (w 0x25c2c18757041a 0xffc11b81bd080a 0x12842438320846f 0x160e0ab8ee10102) (w 0x8ac6e1806f0e5d 0x7dc30f8617021a 0x160c5ad824f116e 0x26e46dd86010eae)))) (q (q (q (w 0x6dc39d83f5085a 0x25c0da8455037a 0xc8c33787a8836b 0x1d545798e711672) (w 0x3e3c5d08e6f0b5e 0x25c39d83f5038a 0xeac04b424f8a5a 0xdac39687548b0f)) (q (w 0xe9437e424f849e 0x10fc05e85030d62 0x25cc4a881cb0392 0x16365618754874b) (w 0x270c281c5031ed1 0xe942c64591817e 0x72c2c8873b07ea 0xc0c60d895112e6))) (q (q (w 0xe9604b84bb0a5a 0x161c1d280651ae9 0x14b43c3824f0eae 0x1d5c749858280cb) (w 0x26e40da8dbb0d32 0x13343e6851f0eaa 0x19ac1ff81b700ca 0x1e1c04b84550806)) (q (w 0x2d6c2d08b2e80cb 0x147c0da85810aa6 0xffc0db84cd0f9a 0x1154201866b080a) (w 0x1d043aa842d012e 0x29a20dac78700ca 0x6d474185810b0e 0x1d5420283ff036e))))))))) (q (q (q (q (q (q (q (q (w 0xcaa0dac0650e82 0x1532127cecd12da 0x6dc28c85810aea 0xe9604b840507fe) (w 0x6dc0328d550eb1 0x1d62266c401080a 0x1961d2874100ca 0x6dc03285430999)) (q (w 0x19600883a50e82 0xac0ad85030f0d 0x27d41958621060e 0x25c0e28959104a) (w 0x25b426143a58976 0x6f42a985a119d2 0x100c1d28741049e 0x10141ff80110756))) (q (q (w 0x1963aa8065012e 0x3a8a127c2bf0431 0x1674114406b80d6 0x15bc0f78d850456) (w 0x3a4c3ac86410bb6 0x10140db873b07ea 0xc341b388e0857f 0xc843038c0a874b)) (q (w 0x15bc09d86310432 0x19042ed833f067a 0xafc3ac81bd099a 0x100420281b71d26) (w 0x26e47708dbb1732 0x1f3428f815709d6 0x19ac22a83a50eae 0x134c3c380970eaa)))) (q (q (q (w 0x19407f80110806 0x2f243ac42bf87fe 0x1d5c15f81b50e82 0x19400881b7074a) (w 0xf840958194857f 0x5bc17680a3015e 0x3b8415f85e702ea 0x13ac0db89b91b76)) (q (w 0x1f3428f81570f0e 0x134c04b866b08aa 0x19407f80110806 0x150c6aa40af87fe) (w 0x1b543ab81b50eb2 0x10140db86770cb6 0x2bc3e684eb0802 0xffc04b80110806))) (q (q (w 0x2a143ac416f80ca 0xc3c0da81d3046e 0x15fc1cc84bd067e 0x36ec770808102de) (w 0x55c05783711372 0x1f34275851f0f0e 0x44201840108aa 0xffc25d806501fe)) (q (w 0x19604b866b080a 0xec40708c7306c5 0x26b46a781c7017e 0x10342cd84e91356) (w 0x1d2a057c7d309f6 0x3142032c06508ae 0x3452070c3770a0a 0x6dc0b7c50506ee))))) (q (q (q (q (w 0x1d8a0bac0651082 0x1d0417f857d0536 0x1e1c3a584fb17ca 0x6dc04b84e10eaa) (w 0x194420840507fe 0xeac1fd41b582ea 0xdbc3b187570536 0x210420283ff012e)) (q (w 0x6dc628817500ca 0x6d60da80651082 0x1e1a11bc63b04f5 0x1d5413dcbe509f6) (w 0xffc04b89010e96 0x15f43a080110806 0x6dc0328841036a 0x231413d874a8537))) (q (q (w 0xa6c04b83ab0826 0x6d42be874102ea 0x19442081b70d46 0x196032829b026e) (w 0x25e10685431795 0x3e3c7800f0edd 0x9fa09bc20b00c9 0x20920bac2f105d6)) (q (w 0x714206859b151a 0x27f4035898a836b 0x1b9400181ce80d7 0xe9c35c86b50226) (w 0xc941938ec70736 0xd2c13c834d03fa 0x1a8475040038606 0x6400980648227)))) (q (q (q (w 0x10642aa4013803a 0xe40f3401d8b72 0x7f62a9847f0532 0xcf213dc91d09a9) (w 0x474032429b8602 0xbb67208145057f 0x154a190c42d1569 0x1e403243639b8e)) (q (w 0xa40e743f585da 0xe8c1828e6f064a 0x2e1a1fdc6e70df2 0xffe2e0897b03ae) (w 0x100e4348c3f10e1 0x101608e811700c9 0x104e08c811500c9 0xdda0a8c151062d))) (q (q (w 0xcc32a86510ab6 0xe642a2841c862f 0xdbc1bb876309ae 0x22a428b8d7f119a) (w 0x107607c887516aa 0x2a440cb83cd07ed 0x19222ac3ab1452 0x6f43fb8115083e)) (q (w 0x68c4b98c5b0282 0x21cc07c83ab08aa 0x51c1968082883f 0x3e40d181b118b6) (w 0x12f431b88f6865b 0x106426b44558732 0x65c1fb44578a2a 0xea4514881306de)))))) (q (q (q (q (q (w 0x204c46286a310e2 0x12dc21e806487ef 0xf7c1fb443d8c6e 0xfde439878d1026) (w 0x23bc06c80d30bf9 0xea4436885912a2 0xfde1fb83030f1a 0x25644348ee30429)) (q (w 0xc0c019886b0752 0x3fc0d885f888ff 0x1d8c11b8b5510e2 0x18ec2bc44bd8f1a) (w 0x193a269c511099b 0x3c7a274c87101fe 0x1fc1394503822e 0x14c40ee89f684e7))) (q (q (w 0x3dd40a3451f8a36 0x1536658878c8a8b 0x1a3a2b7c0d11dda 0x69c2a2457581f6) (w 0x76c3e3454598aa 0x15f628887c48af3 0x3fc34c843d06fd 0x76c19d40db81b6)) (q (w 0xdfe1b8870b0622 0xd7a06dc7fb01b5 0x1e1c08b83151902 0x18fc1bb807900fe) (w 0x50a2bfc03310d6 0x35bc256810b1e1e 0x15fc1bb803310d6 0x1db22c0c57d10d2)))) (q (q (q (w 0xea41e68545148e 0x65c105878d06b2 0x5147ba80ff01f2 0x21a42bf83770286) (w 0x347c28288710afa 0x151608d85811092 0x13a22bec3ab0c9d 0x2d54510857d08aa)) (q (w 0x179425d83770c76 0x115408c8f7488ab 0x1154070887088ab 0x1e425b806481c3) (w 0x9ce139814317b2 0x51c62d8c3300c9 0x3b7c07c89250a2e 0xeac1d488750f1a))) (q (q (w 0x1514409837712a2 0x21a4070827288ab 0x34426980e186ee 0x14442bc427388aa) (w 0x38613980ff01c2 0x14440ed88b10cad 0x14140f1887084e7 0xddc1398869099a)) (q (w 0x9ce070884904fa 0x5040a280791dd9 0x3bb403f814688ab 0x3b7c22a81191b72) (w 0x12b41398af90f1a 0xddc070884904fa 0x37477b825881c3 0xcc211886a84e7))))) (q (q (q (q (w 0x108e07084e11092 0xd641af811f04b5 0xd64102827e823f 0x11564e089390626) (w 0x1414266c2f101b9 0x239418a813689d3 0x11d46e0454591d6 0x21a4288854f06f2)) (q (w 0x229c3c685090e12 0x21243dd86350632 0x21c400a827104da 0x561bb807909d2) (w 0xcdc138c98f06b5 0xddc28880dd0522 0xc6457988688633 0x7bc10e8079002a))) (q (q (w 0x9f410b803310d6 0x108c07084e11092 0x95200ac81304da 0x1db210bc50505e2) (w 0x10b4033808114f6 0x1db218cc03310d6 0x144417788691622 0x21c418c825904a6)) (q (w 0xddc2a28015042e 0x384270884904fa 0x81479940158846 0xde62828d14842f) (w 0x3e222a2c27104f9 0xc3c19d83370262 0x16e103805b04fe 0x151402d823d0f0d)))) (q (q (q (w 0x39d41bc88710632 0xddc3dd82171026 0x108c07084e11092 0x78c434405b802a) (w 0x964282851110e2 0xddc11e806500f2 0x384270884904fa 0xddc138413180b6)) (q (w 0xbac73a805283c7 0xc64438850504aa 0x1e40408787029a 0x1eec57c878d03c6) (w 0x2124256827d06ee 0x5421180e109c2 0x204a098c13100b6 0x5402d813104c2))) (q (q (w 0x5621183770f76 0x75c02dcc9310d1 0x204c1ac89390263 0x6f4019886b0f76) (w 0x9863be827c83c7 0x21ac13081db00b5 0x38427088490066 0x85a130c015037a)) (q (w 0x98440981e30262 0x21ac3dd8015037a 0x138442483770066 0x16a00ac42301c2) (w 0xcc43581bd03ba 0x5407084e11092 0x101c24e8e5280b7 0x37417782950eda))))))) (q (q (q (q (q (q (w 0x21ac27488710a22 0x2dbc13e41318066 0x85e10b825883c7 0x9861bb850509d2) (w 0x21a42888131042d 0x1eec130887103c6 0x21241bb803310d6 0x5403f80e109c2)) (q (w 0x78c434413180b6 0x9cc282851110e2 0x3403f805b0262 0x3842708849002a) (w 0x561bb803310d6 0x231468f86a30ab5 0x39e4424405b8066 0x54749881300b6))) (q (q (w 0x386019886b0a6a 0x142408589890f19 0x21d44248be51ade 0x21ac3dd812d00b6) (w 0x14d431d80150066 0x204a02dc0e10ec6 0xcc435805b1d26 0xcb425e405b802a)) (q (w 0x138457480150ec6 0xfda070c05b10d2 0x543238b55083e 0x21a42708ae910e2) (w 0x55c21f412d80b6 0xeac1ad83f712e6 0x11fc3c641318976 0x4c42708875083a)))) (q (q (q (w 0x3841818c77021e 0x21ac32384e115d2 0x5402d88690066 0xd6c4778d3681c3) (w 0x3b5413e830303ee 0x21ac436882b0d36 0x268a098c4ad0066 0x1cbc0fb855f0c2e)) (q (w 0x9f40fb842d0696 0x8b20f1cc77021a 0x2de40f1421780de 0x10b40fb82e1042e) (w 0x4c43b182ff10e2 0x21b441580e11092 0x21a4019886b002a 0x4c645580e180b6))) (q (q (w 0x86c19287ab1a15 0x65c1ae83590602 0xeac5488a29079a 0x8b47768a3a83c7) (w 0xf741ac81ef0422 0x28a40cb82e103c6 0x299c3c6811b0756 0xcc424827d0262)) (q (w 0xdbc17f88710c76 0x16c43480e11026 0x4b406d4015802a 0x204c1b7801509c2) (w 0x5602d886901c2 0x153202dcfa118ed 0x1ee206dc0d101f2 0x5474b40e183b6))))) (q (q (q (q (w 0x7c414d834a825b 0x8a2098c33f06e2 0x6f40e982cf03e2 0x1eec1e88131111e) (w 0xe940624131854a 0x4f2062c01510e6 0x1db408583710102 0x65c0cc8b8f059e)) (q (w 0xec40f1c3ed07d6 0x204c1e881310f1a 0x21cc1648875018a 0xecc3c640c5802a) (w 0x34407f80f71092 0x7c61a088aa8263 0x7c440983d103c5 0x3141cc85e70f1a))) (q (q (w 0x31615287bb0262 0x1e5460c84371d75 0xc0c110804d07d6 0x150c12d41e387a2) (w 0x36d422a41f1841a 0x96c0eb81dd0416 0x2a24434851901ba 0x1db404081f110d6)) (q (w 0xa9c16a82d310e2 0xdac3dd82cd0556 0x19403f813c83bb 0x82c18083150ade) (w 0xf3408d835911d6 0x7744ce83eb032e 0x15420eec3ab06d6 0x1574435420b9ea6)))) (q (q (q (w 0x2124105852b0a62 0x257c00a88730182 0x2ac4438420b90d2 0x2b7443585710a62) (w 0x3041148849037a 0xad44c588690416 0x77416783eb055a 0x3141d581e31026)) (q (w 0xb2443a886d1056 0x23ea062c01510e6 0x3d220eec02d0056 0x25c435420b8746) (w 0x25e3218635113e 0x25c1af820d1b7d 0x37aa04bc36b0c86 0x8462a185db041a))) (q (q (w 0x25a10bc10b11c9 0x10b410b81ef1526 0xdac085821110d6 0x834190886a812f) (w 0x1fc281426183de 0x7c41088d411176 0x22e443585430bb6 0x190c3dd809704c2)) (q (w 0x143c5ec409786d6 0x1172108c065096e 0x112c22487190372 0x21ac056842d0d76) (w 0x4ec03280bb0422 0x114033807900fe 0xc0c06d83ab1056 0xa40de80c11092)))))) (q (q (q (q (q (w 0x204c1b8877d06b6 0x21cc1648875012e 0x1abc1734045802a 0x150c434886b1166) (w 0xd6c01480450a32 0xdc41d583030efa 0x21d404b881310da 0x5443980c10592)) (q (w 0x6e62798186808b 0x94c033844b0e66 0x192108c42d037a 0x1fc1248271847a) (w 0xd0c18f424980f2 0x4f40cb8edf1b1e 0x92412981d91b72 0x2e8409884110b5e))) (q (q (w 0x3054108877d17aa 0x21a4435852d15e6 0x21b441585190a86 0x21d404b88130bca) (w 0x11400a88730592 0x3d142ef860e8423 0xe343e6827f182e 0x74c09580cf1226)) (q (w 0xdfc188890b03b6 0x3dd4032877d096e 0x95403c807f037a 0x2124022821104b6) (w 0xb2443a87bb0182 0x25c409801510e6 0x1fc11a8270808b 0x2bcc43540cf80f2)))) (q (q (q (w 0x84628c854310d2 0x162c0c084b70d79 0x2bcc4358209041e 0x21a40ec8db909c6) (w 0x4c40f781d303b6 0xb2443a81bd0efa 0x50c09e801510e6 0x1df409881d91b72)) (q (w 0xb2443a80dd037a 0xf020c0c01510e6 0xb6c595878d029a 0x22cc1e6810f1be2) (w 0xeac181897f13e6 0x33c0328db90eda 0x60403c807f0102 0x7bc6c2886d1056))) (q (q (w 0x5443982c910ea 0x15542dc8df4819f 0x6843c680a90ea6 0x13ac36f819702be) (w 0xd543568281051a 0xa408788691be2 0xd6c4f988b301a2 0x8cc1d583030efa)) (q (w 0x361410880cf06e2 0x25c409804503de 0xb2443a886d1056 0xf02022c01510e6) (w 0x53c73a89f30216 0x1eec595878d114e 0x5443982c910ea 0x115204bc1ef0eda))))) (q (q (q (q (w 0x8c404b88130236 0x25e16687bb0472 0x1a72054c6430ee9 0x502067c5ff0c12) (w 0x68c03f80531b72 0x21ac0e482e680a7 0x150c10880c110d2 0xc0c1d5886d0a32)) (q (w 0x223c3be835b0052 0x1db41668b2b0f1a 0xbac17887bb05ea 0x21cc1648875008a) (w 0x14c12c4181802a 0x6f406881811cea 0x223c0a7877d06b6 0x2a44098b2b0f1a))) (q (q (w 0x5443982c910ea 0xbac04b876d059a 0xbc43dd817505ea 0x12b47134053808a) (w 0x1b3c72180e30d6e 0x21b441581c91a26 0xb2443a877d0052 0x37d204bc01510e6)) (q (w 0x4b4424801d803a 0xc941f5809710d2 0x267440981990606 0xdac121824d0756) (w 0xbd43b6805306e2 0xb2443a8045059a 0x36fa022c01510e6 0x3da200ec01d0ae2)))) (q (q (q (w 0xb5c1468bb502c2 0x39bc18384670972 0x56c67585731d9a 0x31429a801d037a) (w 0xb2443a83ab0bca 0x54022884910e6 0x10442d78de4803b 0x97c0ad8e6f060e)) (q (w 0x20ac0e28959104a 0x21d41d580c510da 0x14e00a88730592 0x114029801d10d1) (w 0x30742198384803b 0x1acc38f871710d6 0x21a42d084670e86 0x27ec33b8985037a))) (q (q (w 0x12cc67588ef12b2 0x7431086190c3a 0x1142f2886d1056 0x21cc16488750756) (w 0x5443980c1002a 0x39c00586cc803b 0x361439283890017 0x6c0f7881300a7)) (q (w 0x304022882b0a1e 0x25e00a8873003a 0xf52029c1f700a5 0x190c1b387fb17ba) (w 0x25c43580531026 0x30406880451056 0x14e00e801510e6 0x2f5c6c287251601)))))))) (q (q (q (q (q (q (w 0x3a9c45581f70296 0x1142f280c51056 0x25e0298869003a 0x11441a88ea51a25) (w 0x1b2436786a9021e 0x2a054cd8501ce 0x2e05481f51c86 0x1504034c52b00d1)) (q (w 0x1c94015802303de 0x2c45540a9838e 0x21ac32085db0152 0x3040298869012e) (w 0x114436882b003a 0x1c32005c01510e6 0xd3443783cf1f1e 0x186430e84b5069e))) (q (q (w 0x21d4436882b0c42 0x136c00a88730592 0x1a200ec8ab008a 0x19047c7841100de) (w 0x1bc11540538bb6 0x14e0e3805303de 0x70417182b70695 0x344c74e40698452)) (q (w 0x27a04bc2d7179a 0x25c116806900e2 0x1b1c35886b710da 0x1c32034c82b0d5a) (w 0xe1a04fc39f075e 0x68432f8b9902b2 0xfb41f582df179a 0x1a41a48347013e)))) (q (q (q (w 0x1adc3a786dd0baa 0x43c02986bb0d52 0x20ac435801d021a 0x1142f280c510da) (w 0x5443982c910ea 0x22ac0228e931156 0x142c7068720803b 0xfcc30c865d0342)) (q (w 0x2f441d786750cf2 0x277c114807103a2 0x1ac436e86e5012e 0x21b441586a90d6e) (w 0xb2443a8d850712 0x1542029c01510e6 0x14c42b881ef170a 0x25bc02940698a1e))) (q (q (w 0x101c034886b03ee 0x10c445580450892 0x21aa034c01d10d2 0x14c0f781f70a1e) (w 0x74434806900de 0x12e200ec0451156 0x281c10581c508ce 0xeac1958e2f0986)) (q (w 0x1794022800b003a 0x21cc1648875018a 0x57c0d0400b802a 0x1b7c20b85b31062) (w 0x20ac38186f90e32 0x28a466880c510da 0x21a406082030756 0x21d400588710b52))))) (q (q (q (q (w 0x7600a88730592 0xc1406d8f5306c5 0x30442485a1003a 0x6f4434801510e6) (w 0x1432022c4eb0386 0x2eac249865d02be 0x11475686750986 0x304170886d1056)) (q (w 0xeac00588711452 0x5443982c910ea 0x19dc7068356808b 0x14e1d589c319d2) (w 0x39bc1958bb50039 0xb8402980450ae6 0x2c43880c51056 0x21cc16488750756))) (q (q (w 0x9ac52c401d802a 0x15cc2d58e6f0efa 0x83428d8ad6808b 0x139c692842510d6) (w 0x21cc16488750182 0x2c43885e9002a 0x16ac3818719008a 0x15cc73788130c3e)) (q (w 0x314436877d19d6 0xb2443a800b10e2 0x19d2029c01510e6 0x2b746a485e90c2e) (w 0x7bc4358261085a 0xdac06e82530a36 0x21cc16488751026 0x1db404082cd002a)))) (q (q (q (w 0x1a6005887105ca 0x1b941c5804d0209 0xc0c1ad8029039e 0xa0c1fd86f100d2) (w 0xeac062886d1056 0x5443982c910ea 0x21a400e8053037a 0x1db40498df4809b)) (q (w 0xa042d588e314d6 0x13ac0af878d133e 0xd6c06880290112 0xeac062886d0606) (w 0x2964434801d00a6 0x26740cb800b10e2 0x21cc1648875009a 0x8346174053802a))) (q (q (w 0x24541ac826d0c62 0x190c1b5811b08aa 0x29641e680531026 0x21d43dd801d009a) (w 0x21cc164800b0d4e 0x4a410e401d802a 0x146c124876d04a6 0xa7c3c6854f09ba)) (q (w 0x1ee41368291077e 0x76c1b8833f0dc6 0x94c1248254809b 0x9fc34e82bd0586) (w 0x1b8c31c804d1cea 0xdc448e89691232 0x21c443a87bb03b6 0x21cc164800b0d4e)))))) (q (q (q (q (w 0x21a400e8131002a 0x2eac249850c809b 0x16ac16c865d0cf2 0x68436f86f91346) (w 0xfcc1f58157079e 0x4a41cb83990796 0x21d4170886d1056 0x1ec403240538eda)) (q (w 0xe5c2ba838d1b72 0x3140298129061e 0x2124101876d0262 0x21c4164801d0182) (w 0x54439804d0016 0x84171405390d2 0x17c472187870b56 0x395464d85cd096e))) (q (q (w 0x3a0c1f5886b0c82 0x95c3c681d50762 0x9dc334830f111e 0x1db417086a710da) (w 0x7406088490406 0x2c43882c910ea 0x21a400a8873009a 0x2c2034c7bb1cea)) (q (w 0x1814236847b0276 0x1784435408989aa 0x18bc255869d113e 0x37d47a980890c52) (w 0x39d40d381310d4e 0x80c3b680a30f76 0xb2400e80c11092 0x21cc026800b10e2)))) (w 0x1a413f8869002a 0x29c0530f76 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,17614360279953314336452625570325708840),(3,1182075622925584638699248678375628351238979588),(4,1139548152262303761),(5,16174022743),(7,1026901535856230416),(8,163),(9,204),(10,16710893655),(11,69823804902882792161992756),(12,1671303),(13,127008962437172),(14,54982024552501),(15,139102516093015),(23,364799480384324320418199528555119802122245),(24,16979255381),(25,2040039),(29,16912449588),(31,125906430115892),(32,14295916748),(34,37783101304528520849244196),(38,54982024552488),(39,50583239294995),(40,20771418761670133760808066312709718060),(41,774674117932277815),(42,64382863906313925882445969),(45,463918594066292758),(46,544757999005658408721193205812),(47,983126),(49,609138438975003871658649239729),(50,9798992004),(53,2150185501824428796421192739340292),(59,79723788034088),(60,9195020328),(62,79723788017704),(63,9195003944),(64,9731907624),(65,648593671881523241),(66,110016861775403971802210345),(67,76473302838155436353822753),(70,1139547055301206136),(77,139104932921557),(78,14647106643980540108804),(83,4169324478868675223593),(85,32039744214490568699592708),(86,56630687752199),(87,309517050082244055184768925737),(89,972865490508750857),(96,8120885333),(97,32040260853933970167242781),(98,6443163695),(99,59243416400315122732539956),(100,125899853185076),(101,75566940541928664751890485),(102,10469687381),(103,9224480054869898018993),(106,508963388110790697),(110,8560118009300698333224),(112,8449437548705657290792),(117,10000425012),(119,1080950232232017972),(120,68177841971287),(121,117107988783156),(122,923326994590113926),(123,10537312308),(125,10000310324),(127,14295408692),(128,86321663090740),(129,959353042427281541),(131,117107988668468),(132,59380406648917),(136,1010191112391524742975638306882),(137,9335137981519453503645),(143,4990047222293879299030754662613032),(144,7858984080469995741237),(147,62129319895119),(148,101165003055239),(151,9335079439119793856599),(152,81920059433012),(153,7969822183546949959696),(154,123617277219021112790482961),(155,824250550828695592),(156,56629546836000),(165,495452590638030889),(168,7748474770410060284051),(170,139103053258836),(173,391858250309730311),(174,136903426236500),(177,131948911968308),(178,671110017394835484),(179,47834460495901),(180,4095636594410358423596),(182,1135034114925101156),(183,16712081448),(184,72845455256526777952116878),(186,1085469776657268776),(189,544757697290689814531754999892),(194,508963386433019940),(195,277329702366427932968436203586),(196,2150150837085366486082543937691666),(198,1139543212379906212),(199,1022420481855356980),(200,309519165997400627436425879556),(201,882795697455374469),(205,103366442246196),(213,262474117966281354402810994707),(214,2535563673971327382243277839704104),(215,626473226191728011716364353693),(216,8855410034065099857972),(217,1966284),(218,396188268370608367459728007209),(219,131951194325124),(220,277329702366414417221617500226),(221,563012083211083817),(230,10773132750418941878276),(233,95118829191208),(234,131953207681159),(235,125905692565544),(236,90718635196456),(237,125905154768936),(238,37936842579973),(239,95118829854772),(240,125905692565556),(241,32039744250527063038402607),(242,125905155432500),(243,774709854475821097),(244,53331011903505),(245,1026915284114505769),(246,4644981316286167174668517500166184),(248,72846303856306410151280680),(249,16107004001),(252,56628070391815),(253,2150158270771006118240178636439596),(254,4787215711312213236697871264686121),(255,10846928735012546469894),(256,17614340000019892293831591029203386408),(257,1117018609252900881),(258,100617059360808),(259,96218475716648),(260,127005338427432),(261,68723436593172),(262,127005875298344),(265,562996687296487477),(266,9335174029561013190709),(267,101167352037399),(268,819750800901324841),(269,1035923583015108649),(271,1116994424627699753),(272,279256165937225769),(273,307043285808307049324398264348),(274,9740317742073334775812),(275,9445872431976057053225),(283,136905372663860),(285,67627347927127),(286,101166076813364),(287,56631426015279),(288,55531041890309),(290,62128917282895),(291,139103657689190),(292,1049439877441421352),(293,139103053717590),(295,860287595594170409),(296,13503516617594357866549),(297,6789194543930004275240),(298,8560118009300832780328),(300,8560118003803140194344),(301,8560118009300832550952),(302,5131994378353075763644472014323764),(305,1260140484443277444373002052506779837163184132),(306,4169441597750035791876),(307,25389656068923176257732614),(308,1130524467044843668),(309,3910993502292410744876),(311,139104396026044),(313,574473698252265853157117050920),(314,8449626711987856973876),(316,3173222820734921252885),(317,66498779274586697919266868),(318,8322211925),(319,102266259734690),(322,3911173669917072728105),(323,2211045120312826832450082897870897),(326,68723033874464),(327,1117009815576559736),(329,14905446623357744545814),(331,152464613160789033019430487050509244342309),(334,16913170556),(336,574473397570296917097165570196),(343,247725470450524196),(345,53332153114692),(349,1182078347511074713879857831663255667318620200),(351,100615448576132),(352,1108012517094187151),(354,76171218997757654090457127),(355,954848891298807869),(356,16979533920),(360,454910296910757896),(364,563012081197359145),(366,18777536203171739296275575131827773480),(369,262462330939517593770287841284),(371,9683596973183489454575477441587040233508581842948),(372,97318524297256),(373,132503030849576),(374,7969822202790014943364),(375,97318390079528),(376,132503030833192),(378,132503030603816),(379,68727060832341),(380,1117024664621449257),(381,9334975842585475784852),(382,9335137995816192155860),(383,136905372770488),(388,4501284810151336271898),(390,12282388532),(391,12550823988),(392,12013690932),(395,9445854497302543892696),(397,8560320643241886785589),(398,124806852034710),(404,7859020123015071555636),(407,17613609734229285804612571495567343620),(408,1130507972356915350),(409,103916265316404),(410,9187437884154241785897),(412,72543518999070644892762258),(413,828760198978109492),(414,846774597487591476),(415,846777896022474804),(418,973052911028459847600014983206),(425,1062977070778040533),(429,68723168157716),(432,139104328851613),(433,71335072956957909446852756),(434,1139527266641281052),(435,12416639028),(436,995412621409099829),(437,12416639016),(438,139104328851669),(440,12415565864),(441,136901613223976),(442,2150183033198864486649485104529412),(443,16711622696),(444,136905372401704),(445,77380587593332633128149024),(446,1139543209627402326),(448,2150098844208105591414070947512326),(449,24741763350557),(450,11953940565911384195142),(453,1751958533391704108),(455,139104865648760),(456,9298113876332685008950),(457,1135023664799686749),(458,33551454981412405790564396),(459,69217939977452939333476404),(462,7822239228153448603702),(464,262463237855265752723526688774),(470,116560447348790),(475,37782510923150869070675997),(476,842263300809064500),(477,454910295165706260),(478,8120959061),(479,103915459944500),(481,139100905775156),(483,851282595698409525),(484,139102449172496),(489,14647097636781151133702),(490,9076626847211917049908),(493,828762947287392389),(503,2039894),(506,65288783485255803087126568),(508,262474421489161483201370275844),(510,77380587633858429014261812),(511,42041541452770862087124372520032247848),(512,896305396087570564),(513,8855464044821544992828),(514,12282159236),(519,562984041973194793),(521,1237124),(522,116556286443604),(523,11953940565911115702276),(528,97927603583770077453484102),(535,5838921735),(538,309517956776590751757066608661),(540,15906611286),(541,1630342),(542,75263602223833240040538244),(543,3099219652964123844614),(544,828762948696899734),(545,25389729855899471700000789),(553,15053020595190753755202),(555,8449581680390233628820),(556,139104395690070),(559,6241755206),(560,68727664812109),(564,707148164357005398),(572,139100435718198),(574,1139536058171293783),(576,972863841242325125),(577,20771479608898340179036984503186063401),(582,828748653166469253),(583,118761551274117),(586,53332421115933),(587,2251609940427082846475225064292398),(591,62129789739056),(592,3800421136335905292304),(595,563003284902903825),(596,53332153114656),(604,33853944789819433645621292),(607,277331515718263861816842534956),(609,68726724927508),(612,1044962122310926470),(613,13503521121745284743238),(614,72846340749789059206938664),(615,563017030140862524),(617,136904567357480),(620,614083548195143307569361199157),(632,71335072983978958327677060),(633,6107619398),(634,13691699254),(635,387322213545590788),(640,53331481591837),(643,138548129792097),(647,132506655170726),(648,136904835899432),(652,132506789388328),(653,128108608659496),(654,14160683078),(655,1040457422299242536),(663,1842040974185308206),(665,15436906723),(667,20605184100367327650158143197099343900),(668,62129789739025),(669,563012082606710829),(673,132506789404712),(675,1117024664621465641),(676,2150158270771006118242927549612052),(677,1139527816062410804),(685,1080992019110461481),(688,32038821863774984626946052),(689,74357719596926305678991495),(690,463926290647785513),(691,15369543813),(692,633899657944423628240766501030),(693,563009331076177940),(694,1071984270166769830),(697,68726724927524),(699,117108525670452),(701,68725651185684),(705,40046279512133381938827426363370438672),(708,77380587431177754084917405),(711,6936804489577739493428),(714,7181492294),(716,2535568627544799430176282276905004),(717,55531511914532),(719,53330475032593),(726,6936696433976699617332),(729,47833319546887),(730,37480722248663321169739820),(735,1116978477548839009),(738,8412688192238989238404),(740,53330340814865),(741,1135039063399170220),(747,1648379043718479918),(748,1648378493358686254),(753,77380587615855029379383470),(755,851275997957562420),(765,1121531562716495924),(766,2150150837689829395888759013261316),(768,1499188),(769,69218862224589580804358277),(773,828760199582089268),(777,1139514621251829812),(778,86321663098964),(786,103910358720529),(787,85771571437601),(798,77380587359119061139341364),(802,37936372719621),(804,62126568210473),(817,17614299400537456790225941803330404373),(825,26297235877348036929822724),(837,5839118358),(838,7969822200041235849268),(841,139102449270812),(842,71335183677958597782306964),(844,117110270623796),(852,1751936540138848260),(855,55528894382125),(857,1085497268072390820),(858,1751958533056086060),(859,1823994134176776196),(861,1842008532686258180),(864,3318025),(865,53332018634781),(866,3318029),(869,3252501),(872,3350805),(876,1026907036435193956),(877,16107003945),(880,6107619350),(881,1022418281489924148),(884,139104395567156),(885,122105234464770586342391812),(887,1085469776657268881),(889,8154023886062407295017),(890,114358941220999),(891,564567156693471044645457993780),(892,1769972931565568044),(893,14352044320389790793794),(894,1783483730447679532),(896,1819512527466643500),(897,1842030525603495980),(898,7181492262),(902,2150098843603716459575852614696964),(906,3252549),(907,3318085),(911,14942340130748496445506),(912,14610298737421724516418),(913,64382089098034530724585524),(914,22542538678277),(916,117110270566547),(917,13429734148748914237484),(920,567044850418962585529831628948),(921,56630687965263),(923,1837536825943212090),(932,3006759),(938,80273342496854),(942,139104396042430),(943,31133049966878134462808085),(945,16711622708),(947,1153060608935821469),(958,68723168157732),(959,1139543212245098548),(961,959367887646392372),(970,47832917008403),(974,139104932790456),(977,1080932088410931287),(979,17614360195764928077464281604348329988),(983,54429382639636),(984,959351393092788276),(986,279808000370424893023302664236),(992,8892127869733027586100),(994,136904768684215),(997,6788964824610048221236),(998,990909030104334388),(999,100615448461398),(1002,490925348289355796),(1003,954848891298914397),(1013,80274080735318),(1017,139103656943718),(1018,139103522725988),(1021,125906363392052),(1022,6788964824610383765556),(1025,68723436609568),(1026,62128916897829),(1028,65288783485255803221450865),(1037,100616455241780),(1042,454900949786730537),(1044,138548934582325),(1046,2150098844208105591415719610859524),(1047,55616048501530842670792756),(1050,441403896880578610),(1051,16644669560),(1052,62128917020689),(1054,29140279623709),(1056,1116972980930379896),(1057,68726255362056),(1064,139104396042423),(1072,68725584339004),(1085,243207025671061508),(1090,51131451678741),(1095,783720904035377204),(1097,463926289976598566),(1103,6912925778),(1105,59380540940373),(1106,1139536064815538228),(1107,6789185535631103860788),(1109,6442893364),(1111,563009333223923780),(1113,32040260853936719080628262),(1114,1139511871801630772),(1116,6912925718),(1117,1071984270166614182),(1118,53332153065480),(1119,633901773859764859622353707156),(1121,139104060407996),(1122,140754200207543),(1124,116558367064148),(1125,139103523471460),(1126,139104932954332),(1127,53332018831392),(1128,1139543212379357236),(1129,9335137995813104664628),(1131,127006345191476),(1132,8892186424225972928657),(1134,13540387581146570522690),(1136,959370087072415796),(1137,623988277066311086771828523061),(1138,101167352037526),(1140,132506655170695),(1141,101167352135830),(1143,562979093835259945),(1144,1139514621251829917),(1146,81919253839900),(1148,828748653166493832),(1149,30240126828564),(1150,307042076661112988414421516332),(1151,3210111786588733227012),(1154,1116974629257904180),(1155,9298010288047657279635),(1156,563000536124137532),(1157,959370087072161844),(1158,262470492037476332793191841836),(1160,8892375604550803234868),(1164,1130504672546816052),(1165,55531914272813),(1166,950360687451996212),(1167,77380587498732848208527522),(1168,101710597357608),(1170,1139529467276009619),(1171,101708449873960),(1172,1010196854899879905402200621122),(1175,990910679572783251),(1176,9445872508949925167261),(1177,609138438938087785239549386760),(1178,4095654600562530762796),(1180,105015642783906),(1181,990909029164671124),(1182,131956228137117),(1183,139104932921528),(1185,1153060607593250925),(1188,9076870067983295602854),(1190,10134519894),(1192,32989040254996),(1194,1121512867863625780),(1195,136901613240372),(1196,454896551270432809),(1200,4612194981816908029997),(1202,1031445275444158597),(1203,1134992871695753236),(1204,1112490274037334068),(1205,130299711848496),(1208,2089330851418863430242561637531652),(1209,32989040255012),(1210,11990861078954968186946),(1211,8855468546221477797905),(1212,55314702647991253133721686),(1215,34088551882790),(1217,463926291520200745),(1222,16912310364),(1225,563009333559468085),(1226,62128917282848),(1227,68725986951197),(1228,6936818032816577216652),(1229,138000387637410),(1231,262473513798528459466831339524),(1236,62128916791313),(1238,55531511914578),(1239,1026920776303419446),(1240,140754468700333),(1242,1117019159478853717),(1244,6510313489),(1245,9224480046622017282195),(1246,62128917102660),(1247,56631627210784),(1249,68725651431484),(1250,563000536661000252),(1251,55531042111558),(1252,141303955292272),(1253,15301697621),(1255,508962286787174438),(1259,6493974575108024533128),(1260,76473782525628771802038429),(1264,10134519862),(1266,262463237633904823839481896966),(1267,6510256157),(1269,68725986992160),(1271,1153060609338491070),(1273,30240126844950),(1277,68727664902197),(1280,1108016365787996386),(1282,463901001746030614),(1283,563000534983155732),(1288,454917444138770437),(1289,8855229875236396712072),(1290,10805321808),(1291,62128917225501),(1296,1121531562716471480),(1297,8855229876885664153736),(1298,508950741579571237),(1299,7010483410271739207822),(1300,62126433837088),(1301,972878685119103124),(1303,56629546967087),(1305,8389402653),(1310,828750302298693641),(1313,75324130598982),(1319,794641),(1325,91815059841043),(1327,1153058410315186389),(1334,508963389251969032),(1340,11953940565910712549380),(1342,8892267488468502978696),(1344,1134987380178100348),(1347,26391030841351),(1352,563012079989465129),(1357,633901773896041289189075361833),(1359,71334740861516989099909265),(1360,563017031214735420),(1361,1062975421309165732),(1362,563012082606833700),(1364,609123930094064865856539369559),(1371,1139534964633067703),(1375,126458065109075),(1379,9076843046387410083975),(1387,8560329707622524969126),(1393,1153058960070008895),(1394,1842034377115516977),(1396,136905372770520),(1399,66497856797758229383905413),(1401,56631627538470),(1407,1121515066753286292),(1413,9187437916043837882516),(1414,3910993502292410728487),(1416,68727060865041),(1420,972878685119086728),(1425,77380587633869427754893521),(1426,8117288054694178087052),(1427,8117526740522532208710),(1432,563005485268787285),(1433,62128917086216),(1434,8389484597),(1437,262473816140686350512724017158),(1445,9187437916593795022996),(1446,53332421550148),(1447,454893802491289620),(1453,463924642386993193),(1457,391843407506776071),(1458,7674638256168923963532),(1459,53330340872221),(1461,2292164849161604518157858751168516),(1464,16912310332),(1465,140754468790447),(1469,68725651243067),(1470,68725986992195),(1482,68725651152941),(1483,14942173484365392265222),(1484,8389361723),(1486,56631425687559),(1488,59380540940324),(1489,59380540940356),(1491,454917444944371744),(1492,56631627014151),(1493,62129655373872),(1494,1085494519158907076),(1495,563009333827764284),(1498,26391030702085),(1500,2400521),(1505,139104395952316),(1506,62129655373895),(1508,16175128805),(1511,1671254),(1514,56631627382820),(1515,463926292258414633),(1516,8412688192243149996164),(1522,55531511930965),(1523,563012082606932016),(1524,16912310325),(1530,563012082607071317),(1532,8389492795),(1534,68722698330144),(1538,66498484090639526938181777),(1539,139104395894989),(1540,8892267488468502978700),(1543,6493974569610130817159),(1545,6510207008),(1546,68726255534157),(1548,56628540227631),(1551,463924644199129120),(1552,9335178533711067709628),(1557,1630359),(1563,7584186385),(1570,563012082606833717),(1572,633898146676441593119226216516),(1573,7584096288),(1575,7674638256168252833927),(1578,118759605018759),(1579,62129319985231),(1582,9445804949456949657751),(1592,53331615809553),(1595,463901001544704022),(1596,6912925781),(1606,307042983687519092713074475045),(1608,55531914567716),(1610,68725987041312),(1611,68725651120160),(1614,563012082606710825),(1619,139104396026076),(1622,67),(1624,29140413816852),(1625,1135044007711178792),(1626,46732935602205),(1627,9335178530960543547549),(1635,972878686864015496),(1636,9335137972723360481437),(1637,81917643235378),(1638,954863736451006548),(1640,563012079385419817),(1647,7584202769),(1649,1135039063399170237),(1651,62129789599785),(1652,68726725247029),(1653,68723033915428),(1654,7584178217),(1656,72845344589573134576918664),(1659,508960087763918877),(1660,53330475188253),(1664,76473782453516195873660961),(1665,100617260679318),(1666,116010759012502),(1671,9150242665829321703544),(1673,1819512527802261548),(1675,2751758353),(1679,136904768659639),(1680,7584096285),(1689,60480052568151),(1691,17614360195764021198591594200123359236),(1694,8523251547150365376678),(1695,1071984270166999238),(1696,1085495069048881318),(1703,563003285440069692),(1709,9150539924846748549268),(1714,563000534513369133),(1715,131957436235919),(1717,391858251249369095),(1726,62129185644621),(1727,139104932823228),(1730,47832447107091),(1739,14315123789751604518916),(1741,8486249953917439901831),(1752,131957302001805),(1753,131951059804241),(1755,563012082606768164),(1757,13691387920),(1763,1022438075987951764),(1765,68725986926624),(1771,1121528263174127700),(1773,1116979029250982008),(1776,2515281262251981731506388558430236),(1780,136903760986196),(1781,71939646596753318401589398),(1785,262460819745340580137078677510),(1786,1671264),(1789,14905446626106859135008),(1791,53332153065540),(1799,382836208453361669),(1801,136349576364152),(1802,15436709990),(1804,1463728157239992364),(1805,508960088233680925),(1806,74357830281905344559308966),(1813,68725987041360),(1815,29140078370836),(1817,1463728156904374316),(1819,454892702644117512),(1820,9076870068535266394247),(1821,53330877685777),(1822,1121528814003601508),(1825,5838921747),(1826,463904850171043881),(1827,563005485268770898),(1831,463901001410486280),(1833,56630687957060),(1834,1153058959534121150),(1836,132506655170758),(1837,56631426146372),(1845,262470492037476332793527459884),(1847,68723436593188),(1848,2150190453584401461496005454520324),(1850,12819202210),(1852,463926292661051433),(1855,6912925747),(1857,56630687752233),(1858,11208024151),(1859,626470203840285489743847989396),(1861,7382818903),(1864,7584096348),(1865,463926292795285545),(1870,34088820334630),(1871,122407539720160235898421252),(1874,55528357437448),(1878,62129655382057),(1879,68726724976693),(1886,262474118076930293647676858374),(1887,12818284576),(1888,982950687764386498554651525143),(1890,972863841108107399),(1891,1819512527668027438),(1894,563000534983155748),(1899,6715317466501063868470),(1900,8486529149602854748182),(1901,42041906563379013144303608042341171345),(1904,10804756496),(1909,6494042131851214160008),(1921,9445872497955278651548),(1924,855770250930708622),(1926,563005485268770869),(1933,1035953265332379730),(1937,55616122157887351930658825),(1946,62127776047141),(1951,9445872501254350430382),(1952,1000287592003346619396503273478),(1961,15369674949),(1962,1022438075987558469),(1972,3099179116718851145732),(1974,76472675441733133644497041),(1983,122406174444905658178486278),(1984,454896551404675113),(1986,118478862856832460708495401),(1987,12349530278),(1992,6912958551),(1994,16039862359),(2007,25389397796478001449320452),(2008,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751670 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d46fa8f5304e9 0x21a4300881300a6 0x21cc00e80c11092 0x14c45514069802a) (w 0xcf414f8e8310d6 0x204c02981e100d2 0x13406088490c02 0x21cc434801d0262)) (q (w 0x704241401d802a 0x13ac13d83710c92 0x19e432e81bd080e 0x20ac5508db70806) (w 0x168c5fc853510da 0x2e5c5d0404d90e2 0x2eac0b480ad1746 0xfa438087950be2))) (q (q (w 0x168c5fc83af07ca 0x2124098804c80a7 0x21d4005801d0182 0x13600a88730592) (w 0x22cc29d82e71d79 0x35ac0268c9d1676 0x100c30d8619005a 0x21b44158aa11b6e)) (q (w 0x2fe40608535018a 0x2c438801d0b46 0x5443982c910ea 0x6ec57183f0805b) (w 0xdc4315863105c2 0x992026c33f067a 0x6f45528411013a 0x14c09886fd009a)))) (q (q (q (w 0xb41cc83ab075e 0x1a9c062886d1056 0x21c400e85a317f2 0x21cc16488750016) (w 0x136455802d802a 0x136c435820d042d 0x186432e890d1f62 0x27ec29d836b08c6)) (q (w 0x13464e8c4519d2 0x2fe4062886d1056 0x2c438801d0b46 0x5443982c910ea) (w 0x303a005c02d1026 0x47c12c401d80ee 0x16bc0e4853e805b 0x14e1648874809b))) (q (q (w 0x228c5ea8e5b1919 0x74c06e40698a5a 0x15e103805704fe 0x2262a182091c39) (w 0x25e03882df1c9d 0x224175852b1891 0x95204fc5430bba 0x16ec359405780ae)) (q (w 0xe7476b40a983ae 0x192062c813103a 0x39e03c80db80fe 0x46c4758145062a) (w 0x24429410586d6 0x69c34983c90d86 0x138c23c81050346 0x191c35386650592))))) (q (q (q (q (w 0x13ac2c78814820b 0xf0c45a825d03b6 0x203c40e8499018a 0xf52062c3711026) (w 0xfd2075c11701d6 0x47e18683710d1a 0xf5440d80fb026d 0x3ee1b8864301d6)) (q (w 0x48c03281d90675 0x3ac08f80fb023a 0x314186864309c6 0x191c353810506e2) (w 0x239410285e2818b 0x190c1b5811b07be 0x2052062c0c508f2 0x20741c88bf503da))) (q (q (w 0x216a082c80f1042 0x30427d8f0d03da 0x46c50a8144823b 0x10b424c844b00ce) (w 0x4744268853108e 0x32b4082836b195a 0x2162082c29d166a 0x138c082812d8016)) (q (w 0xeb2062c647018a 0x31606281058c02 0x271a098cae508a5 0x127c4bf80030ab2) (w 0x306424c83e907ca 0x18540bd40038606 0x13ec0d6413782aa 0x88c226414f9e1a)))) (q (q (q (w 0x131c2628025095e 0x32b406f81dd11f6 0xf9c51287a682b3 0x9e406b810b079e) (w 0xf244b9895109b2 0x65c0cf80031996 0xa7462581590932 0x474361885d10c6)) (q (w 0xd0465686470182 0x1282001c1f30606 0x214c4238499149e 0x4b40018159909a) (w 0xe062864709c6 0x2ccc38f80250dd5 0x32442d28c57169a 0x216c29688a3081a))) (q (q (w 0x32b442e8863007e 0x57e06081f306e2 0x5620b0c1d3114d 0x4b400180c502be) (w 0xbd404080dc8007 0x20543b2851903b6 0x1a65a68068818b 0x10346488c1f052d)) (q (w 0x9bc42d852d1146 0x217434988cf1992 0x32b400885e508f2 0xa720acc6c30182) (w 0x5660ac815f93d6 0x1a8423c863d08b1 0xea0b4c3710022 0xc0ac816913d6)))))) (q (q (q (q (q (w 0x1ff406241598182 0xdac0408cc6818b 0x191c27184790ed6 0xa720b4c19f032e) (w 0x30442f8cad023a 0xdc430080c4823b 0x67c0b4811d0076 0x31600180c102b2)) (q (w 0x3ac0928123023d 0xdac32180e101f6 0x3ee678801281c3 0x476350851906f5) (w 0x216c467840d00d1 0x1794335811d10ba 0xc0af80c1195a 0xbd404080fa80d3))) (q (q (w 0x30400186930ed6 0x1a40ce819f032e 0x2fa40a7829c80d3 0x31603480c1018a) (w 0xfc08fc7cb10b5 0x3141b8803b09f6 0x20d2034c0c100d2 0x22147a040c589ca)) (q (w 0x243438f8de1079e 0x48e18186af018a 0xbac02b80db01b9 0x146407b88a70772) (w 0x15e0ed8371047a 0x344a06dc7d70a49 0x14bc1f983ed1236 0x307c64a84530e3e)))) (q (q (q (w 0x15c425852d137e 0x213c3d98dcb01b6 0x1d240ff41259046 0x11f457984cb1752) (w 0x179408e8c130272 0x2043b44159885a 0x5640cb819f028a 0x11e41b584df0216)) (q (w 0x14920acc847085a 0x11f42968ba70246 0x2b4335811d1826 0x4da056c3031832) (w 0x29f405b88f10142 0x1e2417a8081090e 0x67c0ce87690942 0x1ecc0ac80ad032e))) (q (q (w 0x2b64238823109e 0xc3449c8aa908f9 0x1ba41b8864301c2 0x14b45d381b881c3) (w 0x179408e8c1308fa 0x160c3c4411d885a 0x48e0cf819d0ed2 0x2b4070880f023a)) (q (w 0x2b642388230f66 0x32540c384bf0b31 0xa346e58c130272 0xf6c17640e1885a) (w 0xd6a08ec08106d6 0x474407877d0ebe 0x67c0ce87690f12 0x208c42780e1032e))))) (q (q (q (q (w 0x203c091812481c3 0x2b442b80e10c02 0x179432384e3108e 0x1a442687b30006) (w 0x267c74f87a68007 0x12e2034c3cf1a26 0xef442440ad8812 0x16a43da40038006)) (q (w 0xdc401f405180a2 0x386208ec85b01c3 0x127461b84210b56 0xdc40b0888e8247) (w 0x9401188fa824b 0x94a09bc1dd1666 0x12e4261413983de 0x67406d41598416))) (q (q (w 0xc0c33940db8f12 0x57e1ad877d0052 0x12520b0c1d30999 0x36c42b4169833a) (w 0x98c16e81088303 0xa8c23784a48213 0x11320ccc0910172 0x4dc24c840d0212)) (q (w 0x6862f083fe8213 0x1e2c1b081b31402 0x4418d827d053a 0x14c41d68cb50c82) (w 0x216a0d6c0030a36 0x272c06088630212 0x4b41d68cad035a 0x6b61b58f868213)))) (q (q (q (w 0xc08481b9841a 0x2ebc21a89c48213 0x1841b5802c8377 0x146c56b84c9158e) (w 0xb610686410a62 0x2712030c2fd194d 0x19ac40989af0722 0x21a420681ba8383)) (q (w 0x1df41ad8b35029e 0x28020a7c3ab0606 0xbd430684391e7e 0x103404f8a4f0ed6) (w 0x1a843ae806110b6 0x190413e829d10b2 0x27e00185430bb6 0x7c20ddc5430635))) (q (q (w 0x45c1eb80e702ea 0x22ec1b58deb1a7a 0x45e2ed8543041a 0xc00881bb0382) (w 0x53a0bac09f0756 0xef40dd81750182 0x27e0848003013e 0x32b409b849916d5)) (q (w 0x51c08a80e68213 0x168420388ae829f 0x14c40ed854f0aa2 0x7345dc807282eb) (w 0x10ac24285a719be 0x122c01289c7178a 0x1762039c40d05a2 0x17bc5e282d511ba))))))) (q (q (q (q (q (q (w 0x13e446185a10bea 0x1cc15d41bb89d6 0x10344d6859b1afa 0x5d628d817480e7) (w 0x34fc10485e7031d 0x63e2a185db1a82 0x150c175820904b5 0x13f41b281ba8383)) (q (w 0x209c03989c709da 0x474431849910be 0xc2ab827d053a 0x1cc42d411d813e) (w 0x5d406089cb10c6 0x1ce27d8557195a 0x6ee10683df1a79 0x27c00180730239))) (q (q (w 0x234414e4073877a 0xc039809f0022 0x304490811e80e7 0xc04f84fb02ea) (w 0x1e22039c12d00e6 0x27e06886151962 0x38c221838b0d91 0x47e0d5811d8052)) (q (w 0x6ca0bac1b90005 0x190450081550342 0x1e24008851b0a62 0x212442980031a42) (w 0x27c0a341a180e6 0x344c4bf409f98aa 0x10bc72181090d6e 0x4dc0d0884b0d5e)))) (q (q (q (w 0x203c1818823109e 0x214c001855702ea 0x4de0398849108e 0x203a0d0c19f1351) (w 0x6040ab817502be 0x21244238137053a 0x4408b413780e6 0x15a208bc003026e)) (q (w 0x39d44bf82f103de 0x1904350875d079a 0x57a0bac5430bb6 0x5d442b815f876e) (w 0x4dc42480030022 0x1cc08b880f108e 0xdc447a81b0822f 0x348400481378ed2))) (q (q (w 0x2124429864709c6 0x5d603981170cca 0x191c27181a1026d 0x212406d815710a6) (w 0x28c17482ca826f 0x71e2f0820907c2 0x5d442b8117026d 0x11d4671413780e6)) (q (w 0x45c468813682eb 0x5020e6c0110006 0x3dc0d1818f1856 0x73442b80db06e2) (w 0x45c09b864709c6 0x1cc42480110006 0x1c841e98e2e80e7 0x173c27684f911fa))))) (q (q (q (q (w 0x127c0fc85f50a46 0x209c17084991cf2 0x1cc335885f10ba 0xc442c803110c6) (w 0x217411f826a822f 0x218a09bc0c11522 0x197c09b818f8182 0x19dc0df85970c2e)) (q (w 0xa7427d83ab1d9a 0x4de1de811700e6 0x264c60c8b9900a1 0x13ec1d588ef10c2) (w 0xc0c060829d10ba 0x1cc09b86db195a 0x2b44e24051822e 0xeac4778993079e))) (q (q (w 0xa1460c8e4509f6 0xc0c02888871136 0x45c03981370db6 0x42c7918e4e80a3) (w 0x21d450282e106b6 0x45c028886b10e2 0x191c09b8341043e 0x35c027405180e6)) (q (w 0x17c44788942809f 0x2b62e685e10d22 0x20b208bc1a91809 0x35c197413787a6) (w 0x3e0412089cf0d5e 0x7361818cad169e 0x73e1d1865f099d 0x6d60da80d10775)))) (q (q (q (w 0x19c4bc816b027d 0x24cc344826d0146 0x6d442d8531035e 0x21c1e484810126) (w 0x138c24c8c4b149e 0x68c17080110c8e 0x216408d86c30d26 0xd8400980ad0182)) (q (w 0x199402886410022 0x2164361869305c2 0x3d2043c0730182 0x24c271817918aa) (w 0x241e483610026 0x73442d85310196 0x68c0438479043e 0x191c33286c30d26))) (q (q (w 0x217c02886410022 0x14603980c110b2 0x144043c2f70539 0x1460c780c110b2) (w 0x2b60808aef0679 0x1e2a065c0ef072d 0xbec5e740ef9a42 0x1440d180f70786)) (q (w 0x30442c80870182 0x216450b878a80a3 0x1460c780510182 0x21e3c482c71c35) (w 0x3d618182af13c9 0x186425a846107f1 0x1b8426d84df0042 0x86427810b199a)))))) (q (q (q (q (q (w 0x40644f81270a6d 0x19c0f384f10161 0x6bc499826d0582 0xc720c7c0110a62) (w 0xbe44e78a0103de 0x404426818f1096 0x6743c484810126 0x312c0d98769032e)) (q (w 0x168423384eb149e 0x127c75685230b9a 0x213c32384e30932 0x190c42388491046) (w 0xb8442b86650236 0x406039805110a6 0x203a0c7c39b1269 0x23fa080c0510202))) (q (q (w 0x70c10581ef150e 0x1a74022826b0662 0x190c24f85cd056a 0x55c5488cd105c2) (w 0x213c32380870d4e 0x211c039884910a6 0x144407811b07be 0x356a022c1010cd6)) (q (w 0x27c30a807b1192 0x312c0cf876918aa 0x68c424864709c6 0x191c690821f0f12) (w 0xd04039884910a6 0x11602880450606 0x5540bd40878c02 0x1da432384e31d8a)))) (q (q (q (w 0x34843c483c311ea 0x11442b86650012 0x27e02888531092 0x42c2b08e4305c5) (w 0x24cc033806f027e 0x173442586410a62 0x138c16c8be7109a 0x213c24c8e83093e)) (q (w 0x68c07b8647108e 0x36c1708087101e 0x1cc0228853013e 0x3b02022c0511092) (w 0xdf414e40518692 0x1e2c0898012810f 0x44408829d013f 0xea45b380528203))) (q (q (w 0x55613e80450202 0xfcc1cc8f031785 0xec0ce81570d42 0x9f402288ab0202) (w 0x2a1c354415582aa 0x1cac135873f055a 0x3c341098993037e 0x32b44e184c11d9a)) (q (w 0x13ec50380df01ae 0x1794060885f0756 0xef40aa8073008a 0x111429340d7820a) (w 0x4dc25883e5098a 0x6fc37e8d3709ee 0x7dc02387050452 0xf3c6568e4f140a))))) (q (q (q (q (w 0x37e1818e0f07a2 0x353c47784650971 0xeac1818f0d1326 0x4de1c58d96820b) (w 0x13ec6a7872b0cf1 0x5541f2852482ab 0x13ec4c6838b0e7e 0x2634057417b8cd6)) (q (w 0x6be656866b09f6 0xf3c37c8f85026d 0x1dfc3c541b387a2 0x224c1f9885b033a) (w 0x9406f81b30512 0x217c72781f70452 0x179413e8087053a 0x35c03983cd008a))) (q (q (w 0x4140d7817a81bf 0x23620bdc3cf07a2 0x1f04114888f03de 0x6743b5828b0f16) (w 0xebc64b85c90cf2 0x44060817b0502 0x37c08284fb079a 0x179406b83cf07a2)) (q (w 0xd3a06bc073008a 0x13da06fc30b017a 0x35c42c417b808e 0x1ec67840d78182) (w 0x73c027870c835f 0x13ec4c68cad12fe 0x23a4127404f8cd6 0x24c400941b38a1e)))) (q (q (q (w 0x35c1f583990d42 0x16b43f541b5808a 0x1f040098cf10126 0x1e2c0da829d0756) (w 0x65c0ce83990ed6 0x21641f883eb0b3e 0x35c02280730022 0xc0c47740d78182)) (q (w 0xa744698810836b 0x14920e6c01104fa 0x1ad439f815507d2 0x2dea0aac4fb1732) (w 0x3c3405741d18746 0x217c5be81d782aa 0x77616b82cf0182 0x4414e89e7013d))) (q (q (w 0xb5c0eb80c1008a 0xeb442c8827059e 0x179403980c110be 0x356a04fc0d7008a) (w 0x1e2c08580d102e6 0x32d410f8a0512a2 0xe6406083410c8e 0x5cc3bf80cc82e7)) (q (w 0x304039826f194e 0x25c41a240cd808a 0x14b42eb8a110e8e 0x33442d8bd70296) (w 0x217442f829d03ee 0x1142f282cf05ae 0x1cc04f8cad01ae 0xaa408240cd8182)))))))) (q (q (q (q (q (q (q (w 0x2e5470781cf009e 0x2bc0aa404f89f6 0x19ac4c68cad059e 0x35c02784fb172a) (w 0x216403980450bca 0x13e04f80c1019a 0x208400d86c30201 0x304027804500c2)) (q (w 0x216c35082268037 0x1cc00d829d039a 0x14c0608045009e 0x2d3c1f182788037) (w 0x6cc46588d11f02 0x1140088087053a 0x304027855701ae 0x6e039801b0682))) (q (q (w 0x1142f281dd00e5 0x30442c801b01ae 0x13e16b8bfc8037 0x1a843218f9513dd) (w 0xf7c022801b10ae 0x6ba029c01b109a 0xc5418980650dde 0x8437a821b1a06)) (q (w 0x69425180931812 0xeac2e487690026 0x36c42680450022 0x2124423880f00a6) (w 0x203c300801b00e6 0x1ec07d40218036 0x211c741802080a7 0x8600d8073109a)))) (q (q (q (w 0x24c0688b6502f1 0x6a413580130416 0x13ac24382cd059e 0x149429383ed07e6) (w 0x17243b4884f051a 0x18600d80730756 0x4fc42580671c6d 0x3a043c4e31792)) (q (w 0x1945e481790de6 0x33c405a807b0316 0x1bd430a8087059a 0x46c00984a30126) (w 0x17243b48061032e 0x55c42b86470756 0x11401088510302 0x6c40780731092))) (q (q (w 0x3c1ef88d6801f 0x3e00d880f0042 0x4c1d485890f11 0x2dcc1e683d90442) (w 0x18600886a10eba 0x212c2fe8a5b0a1d 0xeac0da81c50386 0x211c03088570efa)) (q (w 0x8400d884f008a 0x211a030c073001e 0x31c438f40878036 0x344c37e80510dc2) (w 0x167c253839f07a2 0x67c02782df0b92 0x5940c58176809f 0x302462780b50bce))))) (q (q (q (q (w 0x1f0400984a30126 0x55c0278769034a 0x21c46888570302 0x213c022801100c2) (w 0x6c42480731046 0x1df2007c00f0042 0x6da00dc35b0886 0xe12010c07700fa)) (q (w 0x3b1c41640458e2e 0x28cc08f835a80a3 0x1b4438c40618efa 0x1de07c811680e7) (w 0x33c203ec0fd00c9 0xbd4043c0130352 0x24d4548409f8102 0x27c3bc40af99ce))) (q (q (w 0x146c2a740b58936 0x35e2888652819b 0x226207dc0f90f21 0x57440740fd9896) (w 0x156c68f88148203 0xf40cc41058066 0x740a6802100ca 0x9b40d28f6d02fa)) (q (w 0x4404882ef078a 0x861748eea803b 0xf644584fb1099 0x2462dc84a3153d) (w 0x9fa08bc5150025 0x444cd414b8022 0x59600888f082ab 0x184a0b9c0110bcd)))) (q (q (q (w 0x4420041778022 0x606008891e82fb 0x1f020ccc0110e45 0x4466441a58022) (w 0x6ce0088f6c835f 0x39d20dbc01107f9 0x4437741c38022 0x73e00889d8839b)) (q (w 0x15a02ec01100b9 0x4408940578022 0x4600881248227 0x5140a080e901cd) (w 0x4a4246884081d3 0x516723887e824b 0x840b289990295 0x7762e181c283af))) (q (q (w 0x20da066c5310199 0x6bc5e141e7980e 0x7240e580aa835f 0x10842e789748157) (w 0x4f20e4c5f50be6 0x72e04081d5051e 0x1da0eac0e70279 0x3b403e4077927a)) (q (w 0x68c39481d480fb 0x3b607c836b0236 0x20da0f6c07b1a1d 0x3e447182f319e2) (w 0x6ce28b81b283e3 0x2e20f8c11703e1 0x28cc44e4095812a 0x348444c81f583ce)))))) (q (q (q (q (q (w 0x59e432816710aa 0x3e441b809303ad 0x68c1c78517003a 0xa444eb401d8102) (w 0x145403b817911c6 0x1de04981a301f2 0x1dc0ebc2f710a9 0x20400e889d106e)) (q (w 0x1e6407e819f0ef2 0x289a00ec89902ce 0x6cc09283e10146 0x3f40cf8779011a) (w 0x3e400e821f0346 0x7e60b38799071e 0x2c4681846b1275 0x4c50980930572))) (q (q (w 0x6cc39480a303da 0x65c0cf8779011a 0x145c07c81f901fa 0x2360b38799071e) (w 0x72058c09d0ac1 0x22741d588991452 0x9a472a41b3811a 0x20dc44484190a2a)) (q (w 0x103c1e683cf0f6a 0x127c16c85a90b9a 0x20fc07c8e2b1d5a 0xb8424c81670f32) (w 0x227464e887f0d4e 0x226400e881f011a 0x7fe03d8e1283f3 0x15ec0688d5b028e)))) (q (q (q (w 0x2154271820589f6 0x6cc0cf877903f2 0x59c3cc821f0346 0x6ce046889d003a) (w 0x75c39481ed00ed 0x28a40cf87790026 0x23444e83ab0366 0x59c3cc8899003a)) (q (w 0x2360f3838e803b 0x59c3cc80b50a4d 0xeac6fd40b5803a 0x75e6e5871e8367) (w 0x42c0498b250249 0x68c3458837022e 0x32543bc81d701f2 0x224441f81b3149e))) (q (q (w 0x23444e80b5043e 0x21940b38799003a 0x7fc0a04125903e 0x17240688779028e) (w 0x215427184fb0af6 0x68c05a821f024a 0x1e64046889d0756 0x1e62046c01d02ce)) (q (w 0x1de400e8167013e 0x7c205ac08d033e 0x1de40cb807b0116 0x1e6400e81e7033e) (w 0x14540bc412582ce 0x21040a688370126 0x1e6407c8129024a 0x67c3bc819702ce))))) (q (q (q (q (w 0x49605a821f011a 0x2154271820504f9 0x1de405a821f024a 0x21940468197033e) (w 0x2d628b81ae811b 0x59c3cc80ed0119 0x7b404981f0824b 0x1ca42e487790026)) (q (w 0x2d444e83ab0346 0x59c3cc801d011a 0x12a442a4125824a 0x21fa0d7c865024a) (w 0x11cc10d8bad135a 0x53418a81791a06 0x12b427d813f03da 0x376c092885509c6))) (q (q (w 0x128c44e86f51812 0x4c04f81130126 0x65c0cf87790236 0x1e6400e808d035e) (w 0x51a00ec86502ce 0x5c2046cc5500fa 0x7443941138316 0xc8c1d08326803b)) (q (w 0xea475f8214824b 0x18ec6908dd7062e 0x741f780310d3e 0x23140ae4031833a) (w 0x70c1b689b082cf 0x1a4c2708317042a 0x7434f863b0062 0x13842694031825a)))) (q (q (q (w 0xddc270808c82e3 0x28cc44d408d8102 0x3a420c5c0311a42 0x2cc4a841af8fae) (w 0xb8463b8e4f0216 0x189c0d784e1011a 0x1e441818c4b032e 0x2363cd83ab0066)) (q (w 0x189c4048c5500f9 0xe4c2708c4b032e 0x2343c2836f1d22 0xc400e818b0f2e) (w 0x39c58c4031825a 0x3ec1bb84e1124a 0x1f60ab80331116 0x23617481650301))) (q (q (w 0x6540b583771695 0xcc0e189ef1ace 0x26c46bf863b032e 0x1264293869f0a2e) (w 0xfbc03e88b90216 0x1f6096801d0062 0x2ce0d1814f01d1 0x1f465980f909c2)) (q (w 0x2bfa03ec01d0062 0x38bc02840e98346 0x1bc2e88f690d6e 0x43c727810d093e) (w 0x2332028ccad05c2 0xc428b849912d6 0x4b403e82e1003a 0x28140748820829f))))))) (q (q (q (q (q (q (w 0xcc44584e101f2 0x144585882082cb 0x9f40ab81650216 0x3e444a80331116) (w 0xc403e812d029e 0x2e203ec01d07de 0x1da45918081011a 0x36c47488a4f09d6)) (q (w 0x199434f80d70ece 0xc41bb81a30c76 0x741f7827d10ae 0x232c0ee8214811b) (w 0x199434f87671536 0x91c4248101011a 0xc4019807d10ae 0x1f600e83ef04fa))) (q (q (w 0x156a046c3770165 0xcc3e2843d12ca 0x272445f40b381f2 0x214c28b8dd701f2) (w 0x9f4018807d1136 0x7203ec01d07de 0x39c099414f89c2 0x55c41c80f906ee)) (q (w 0xeac74884eb125e 0x4b403e8031003a 0x14463b40e7829e 0x12640e440518606) (w 0x115c0094133885a 0xcc07d887702cb 0x1d9207dcc9d02ae 0x259405980651d8a)))) (q (q (q (w 0x3a44275892f09a2 0x55c0288105149e 0x2cd407d80f9193a 0x7403e805f029e) (w 0xc425d812d01ce 0x12ec6eb808c8167 0x2cc00e803101f2 0x3a4c0b2887c811b)) (q (w 0x3a440e40e781f2 0xcc443808d01ce 0x2cc6eb80f900be 0x23601884bb003a) (w 0x2ce4358b311099 0x2cc43b85110635 0x23400e8033109a 0x2ce02f812d00fa))) (q (q (w 0xe1438981270df5 0x32b47488e2b09fe 0x2cd463c8499085a 0x2cc02f812d00fa) (w 0x2744b0829281cf 0x203c390871f0606 0x38ac0ae84110816 0x12645fa8fb10a7a)) (q (w 0x14b42d1808d003a 0x2cc073807d166a 0x2ce02f812d195a 0xcc04682f71099) (w 0x402073c07d003a 0x234018815700a2 0x39c03e801d166a 0x39c02f8c7900be))))) (q (q (q (q (w 0x221a018c12d0166 0x214c00e803318f2 0xc6018808d10c6 0x6d41c08f7f1a25) (w 0x7dc1d5897f07a2 0x5bc00e407d84ce 0x301c70a408d8062 0xc4019884d1116)) (q (w 0x1b8473540b3803a 0x171403240e7869a 0x71467580b281d3 0x297c40b8e3d0606) (w 0x1a8c019884d02ce 0x23400e863b0062 0x3ee60380128167 0x3ec44083ab00f9))) (q (q (w 0xc0c63b810d021e 0x17c656881510f2 0x138457486a302ce 0xc400e808d0166) (w 0x41619a801c80fb 0x3a4c08280fb1041 0x1a8c02f816700fa 0x2cc046801d0062)) (q (w 0x1f4741810080fb 0x17c00e808d0166 0x38f418d887680fb 0x26b4018801d0066) (w 0x17c13e84fb095a 0x17c03e8c7900fa 0x5ec4f9401d825a 0x2ccc4de804b0212)))) (q (q (q (w 0x1fcc445403181a6 0x1e6c00f878a8097 0x2362778e9080fb 0x63a059c4270709) (w 0x11e44104105874e 0xed43ea856a8213 0x53e73f8324821f 0x124427f8909088d)) (q (w 0x576289801282af 0x3041c284f30221 0x1c0c38c842d003a 0x1d0c39980448223) (w 0x117c2798085097e 0x7406081d11d5e 0x28bc1f54045885a 0x175c11d4085859e))) (q (q (w 0x113c22f874f0cee 0x10b402281110e06 0x25642088e70808b 0x116022898315e6) (w 0x24a2078c0f110bd 0x16841b1411189fe 0x39bc75784eb037a 0x43c0ac416583a2)) (q (w 0x82c0688164821f 0x34407c896682b3 0x59e0dc881081a3 0x8240a882a10295) (w 0x19426484b7029a 0x53628d85310a3e 0x17342f785a106a5 0x68c4f0814d1c72)))))) (q (q (q (q (q (w 0x14c428f881d0932 0x1e1407c86410a36 0x7409681091466 0x12dc4dd402d805a) (w 0x2a40be814b02aa 0xb472c88e90112 0xb6298851f0c82 0x1d94040807709e9)) (q (w 0x205400f881d1622 0x740848a330f0a 0x27c52787648113 0x1e1401680890153) (w 0x4b40b381091466 0x198a016c1b9003a 0x226c24c8d211e6a 0xc941918be902be))) (q (q (w 0x15400940898606 0x20a43bd8ee100ab 0x6840688d210732 0x57c5e4889b0112) (w 0x4b401684bb0a6a 0x4b2044c01d003e 0xf3c055415182be 0xc8c45982010692)) (q (w 0x2ae1818cad03c6 0x293c0afc0550ef5 0x68c01680d1025a 0x220405583991052) (w 0x7c5f4808902a2 0xb400e84bb0aae 0xa045e485ca8113 0x1544066899f0832)))) (q (q (q (w 0xd6c0de80290036 0x12ec335877d1466 0xb4096808910be 0x2ae28d85310a6a) (w 0x126479a8031023d 0x15440c6840710c6 0xc8c19281bd0052 0x155c096885f0606)) (q (w 0x62018c51b0a62 0x3e40d1814d05f6 0xc41cc83a90f16 0x147c01684bb0826) (w 0x6604480ab10ce 0x4b2018c0610259 0x1d7443140619896 0x67467c83cd00c2))) (q (q (w 0xc8c19281ab023a 0xc0c357803110ce 0x12ec016885f025a 0x2f0c74340618aae) (w 0x1e2c07c85170346 0x219c03083990752 0x6442d86af0062 0x12ec2ab808910be)) (q (w 0xc9200cc02d0606 0x19ca016c323087e 0xc0c19283230052 0x7400c800e8063) (w 0x18625d81508033 0x293c25984970941 0x12c60c889f1d16 0x646568be900c2))))) (q (q (q (q (w 0x4b400e801f0606 0x1224112844a80c3 0x188c32e890d0852 0x1405f852d182a) (w 0x1c0408e899f0d82 0x1df401483031832 0x28cc00d83cf06b6 0x27c4314005995a)) (q (w 0x14843b58f350037 0x146b2828d033e 0x12ec519877d0f16 0x18442e885f0606) (w 0x340462540058032 0xda45e188630932 0x1daa044c6650732 0x3145278e910036))) (q (q (w 0x1c0c29686230e6e 0x4741e7899f017e 0x217c25d807d0886 0xc944b980291832) (w 0x1443380890606 0x18400e801910ba 0x33e406980688037 0xc944b980290036)) (q (w 0x217c1818cad0112 0x14433801910ba 0x2014431401b80c2 0x67c03e876b013e) (w 0x25cc14183f3033a 0x184002801b074e 0x160308859003a 0x4b451980ed0f21)))) (q (q (q (w 0x37ca00dc019102e 0x22e45ce802d060a 0x1346998af30562 0x28cc1d584bb0a5a) (w 0x29e403980e28053 0x605e8001008e 0x53c0008e7f0059 0x12ec014842d1172)) (q (w 0x7c5f48a330756 0x4b4002801b003a 0x42474281ac8037 0x1400c801b0096) (w 0x3b43c5401b803a 0x6c00288111466 0x2ada014c01b10b2 0x329c4d883c70a66))) (q (q (w 0x27bc1258c210082 0x1e2c1d48cf9079a 0x190c60386a1016a 0xf6c3e7402d8cca) (w 0x3bc07c81a9027a 0x218c004876b0102 0x14408836b005a 0xa443386650032)) (q (w 0xc00d88590036 0x2202001c01d0032 0x16001888b0aca 0x1ebc09287251ed1) (w 0x36141e78b5b0312 0xb147228c19085a 0x3c465680050096 0xc0c00e886716c6))))))))) (q (q (q (q (q (q (q (q (w 0xe640af40058006 0x22040e28f811a2e 0x1406881a31792 0x7400184bb0212) (w 0x34c06c8006800b 0xe0c07a81e3079e 0x30c0ce8cf91962 0x2d8c002807d1052)) (q (w 0x3c465688671136 0x7400181090606 0x7c07d8862800b 0x40a002c01d000a) (w 0x24ca003c4130116 0x4f40338e3702da 0x1734320877b000e 0x14424f804b0342))) (q (q (w 0xb8407888670932 0x3e40d184bb0006 0x942003c01d00fa 0x16d43a381f7089e) (w 0x4741e786f901be 0x3e044b98221037e 0x1684461839912a2 0x126424f8ead014e)) (q (w 0xb8403e80070a2e 0x12ec078800519ee 0xc3238109043e 0x1d52002c12d003a) (w 0x47405d87eb0c06 0x6f40948a330f16 0x3e044b9876b10b6 0x4841d5835b0b92)))) (q (q (q (w 0xc0da8b350976 0xeac5198030800f 0x191c10f84bb000e 0x1e00e80050006) (w 0x205c21680850089 0xc65681bf1792 0x207400283ab1022 0x2ed46ff82868033)) (q (w 0x13bc0ad8f690056 0xcac310830709fe 0x15cc73783231d9a 0x28cc25d88150032) (w 0x204465680050756 0x56c7b440198006 0xcac31083070822 0xc0e28959104a))) (q (q (w 0x59420c84f48037 0x646688499015e 0x1e1407c801b102a 0x1c40883ab1466) (w 0x140018b350976 0x1600e800f025a 0xfb41e6875d0059 0x2d43c5819d0752)) (q (w 0x211c433800510c6 0xae46824007825a 0x1fac20c8a2309aa 0x46c39480130146) (w 0x126475685a1039e 0x6a428b80f90bca 0x1433280090ed6 0x66096800310ce))))) (q (q (q (q (w 0xcac01180491f5d 0x273c1cc822f0646 0x643fa8edb038a 0x145c004876b0352) (w 0x1794096807d01f2 0x219c42382e10cca 0x33dc0038003003a 0x1e001812d000e)) (q (w 0x7400384bb001d 0xeac2e48002800f 0x3d4c0484009800e 0x1dac00cc013022e) (w 0x263c588630012 0xc1c03581ef1a05 0x256473784110602 0x2442d81c5104a))) (q (q (w 0x140018cad0236 0x3c00383ab10be 0x4a004c12d003a 0x1ca43f5802380ee) (w 0x327442d89770ed6 0x19ac002801d0006 0x242f2878b000e 0x1a004c01d001e)) (q (w 0x1e09680091466 0x1c00f80190a0d 0x26096801d00fa 0xa600181c51a2d) (w 0x6a400d839900a9 0x2444080290ef6 0x3e4003801f0182 0x7c44d801d00fa)))) (q (q (q (w 0x14e2004c01d000e 0x1dec2e4859f020a 0xc5f480050682 0x2a040114029825a) (w 0x7c00280290e52 0x242f2801d000e 0x238a004c01d00fa 0x1cc42dc81fd08e2)) (q (w 0x45c7a98dbb1b8e 0x592011c0f90006 0x1ddc16c80af1ea6 0x1dbc77080231b66) (w 0x3043ad80f90036 0x4b400483ab0b92 0x7c5f480050682 0x8e00e8003000e))) (q (q (w 0xb5c5da800110f5 0x2140ab8045021e 0x141a0842d1172 0x1c65683ab0182) (w 0x238a000c01d0006 0x145420c80930e62 0x6444385310026 0x4b400485350002)) (q (w 0x74003801f17d2 0x6601181a901f2 0x128c471811302f1 0x21f436c80130a2a) (w 0x3e40d480190036 0x7c00483ab0182 0x66011801d000e 0x14d40008bc90f21)))))) (q (q (q (q (q (w 0x4b400480190f2e 0x74003801f17d2 0x1c060801a8003 0x1e3a00dc3ab003a) (w 0x2400d80190002 0x3d4c0ac80ae8003 0x2fa400283410932 0x4b4000801f19a2)) (q (w 0x24001801d000e 0x18b449988768033 0x1dc34e813300ce 0x190c00985cd08b6) (w 0x1e3c24c808d093e 0x2a4435383cd0032 0x6c00085e505c2 0x32b4323812d0046))) (q (q (w 0xc5f480c1000a 0x2400e8007003e 0x256420b85b28003 0x36406983050d76) (w 0x1c842a4890d0e2a 0xe0c60982cf08a6 0x6745f4883d0a02 0x30465681690752)) (q (w 0x4b4000801f0006 0x74007801d000e 0xe0ae8ca68003 0x32da002c0010076) (w 0x199407780010786 0x218c24c8ead0b42 0x140968007803e 0x401d801f01c2)))) (q (q (q (w 0x68c17d8836800b 0x2600080ff0786 0x243cc819d01f9 0x1d8c3ce40038006) (w 0x4b4000800309c2 0xe000803b000a 0x16000837301ad 0xf2a004c00101c1)) (q (w 0x428c80571222 0x6e00083288033 0x146c06681750aa1 0x40ed80030cd6) (w 0x3d4c08b87cc803b 0x247451987970047 0x19ac3c1830f0032 0x3fc0ed86e3067e))) (q (q (w 0x4001812d06e2 0x112c03683748053 0x49c72984a102ae 0xae24c8cad085a) (w 0x20405182e91425 0x6843c887710022 0xa4046802b1466 0x38425d853516e2)) (q (w 0x6400e812d0732 0xc3358783061e 0x3fc0ed86e3067e 0x8a014c00106e2) (w 0x8e00080ff123a 0x253400d87eb010d 0x3fc3b581a500a6 0x4da015c0010346))))) (q (q (q (q (w 0xb7c68b83af0c8a 0xac2cf85c91c76 0x217c29a8a330f16 0xae42c80010006) (w 0x940c881371d39 0x7dc0c280d51c9e 0x154a012c00105c2 0x402a8f530666)) (q (w 0x1dac012885d0a62 0x1e2c77085a1007e 0x265c10182d91d5a 0x217c07f85350932) (w 0x401588630006 0x1d4043402590b2 0x14c209801b00ca 0x40d180ff034a))) (q (q (w 0x17841f08e548057 0x3d4c08b817304d2 0x1dc2016c00100aa 0x220c3c8804f0056) (w 0x3a0c5e48031995a 0xfe00180251466 0x16847a981170d29 0x221c3c884991d5a)) (q (w 0xb43bb40418a8e 0x477080ff0f2e 0x1bc68980b0808b 0x37fc59987210e3e) (w 0x13ac5934047995a 0x19141ba8245084e 0xb6475685a9008e 0x1141708499011a)))) (q (q (q (w 0x28cc0278e830082 0x3fc65684bb0a6a 0xfc0f9866b0d4e 0x40018029004a) (w 0x2e01480250016 0x1de40158a330f31 0xe7c7194025812e 0xfac2e885ab0842)) (q (w 0xb9466f8c370246 0x1c5c0594029893a 0x3ab468983950b52 0xfe1e782d919ce) (w 0x418880f30675 0x55c01383748083 0x234216844b1ca6 0x207440b8499024e))) (q (q (w 0xe6400c8819003a 0xcfc371812d061e 0x3fc49386990f06 0xc33584bb0a6a) (w 0x24656800103b6 0x2c00080c88013 0x4cc01688168033 0x80c75687650b52)) (q (w 0x1a9c24c808d05c2 0xc33584bb103a 0x7a200ec00b1032 0xac40b8765085a) (w 0x68c07f801d1792 0x240968a330f0a 0x2c65680030032 0x3ac15f40098002))))))) (q (q (q (q (q (q (w 0xd9c0f086430882 0x418686990ff6 0x1e5a004c0090017 0xfbc00440199466) (w 0x9e0b88008803b 0x1dda016cae90011 0x50c52180010362 0x25c21680ff0ec6)) (q (w 0x7402d810b0002 0x4b401680270012 0x50408a8338804f 0x265c3c881a30046) (w 0x3fc3b180150932 0xc0168027110e 0x400e80090066 0xb200ec00909c2))) (q (q (w 0x8a013c00909c2 0x1e1451589e103ca 0x255c0018499132e 0x207400484e101fe) (w 0x4b4000801d004e 0x41b840038016 0x19403f82728013 0x76001800e8017)) (q (w 0xc011c00f10c9 0x21545e489b4804f 0xb600e80270006 0x13ec0168e911131) (w 0xc00e885504fa 0x9f402f401d804e 0x743b182fe804f 0x31e402f402d8002)))) (q (q (q (w 0xb44298887008b 0x7432380330006 0x27bc1f081b6805b 0x127c29485cd09d6) (w 0x1a7c332800505c2 0x1600084990c76 0x1da41e18129072d 0x6740cf878911ea)) (q (w 0xc4aa803b000a 0x4406d40058002 0x1e406e82590572 0x76c288823d0016) (w 0x255401680050066 0x1260008003003a 0x17c02d8a3d1c9d 0x265c3c488f50346))) (q (q (w 0x255424c804905c2 0x143238003082a 0x16000801d005a 0x74013c647004d) (w 0x26540164049800a 0x14024804b89f6 0x7942b381928093 0x104c784404d8002)) (q (w 0x70c051804d00ca 0x4a406583bf02e6 0x13600080f70bca 0x1e42028cc790ee1) (w 0x17c028804d18f2 0x7432380330ec6 0x1240cf819d005a 0x9f2002c001000a))))) (q (q (q (q (w 0x74323805f0096 0xe0028003101e 0x67c3c2804d0ec9 0x144ab8003033a) (w 0xe000802d003a 0x77a002c00f10a9 0x419d401d8002 0x126000833c805b)) (q (w 0x15da025c001067d 0x4083404d8002 0x14e000831080a3 0xc3202bc00101c9) (w 0x418740618002 0x1ae000833280d3 0x2552036c0011209 0x41ea40738002))) (q (q (w 0x1f6000817280ef 0x1802042c0010bf5 0x430540878002 0x22e00081768113) (w 0x662048c0010ded 0x43c140938002 0x28e00087b0812f 0x58a053c0010ff9)) (q (w 0x441740ab8002 0x2c600088a4815f 0x242a059c00111c1 0x406340b58002) (w 0x2f600080fe8177 0x246201dc0010075 0x448e40bf8002 0x30e000854a8183)))) (q (q (q (w 0x5a02ec00100b9 0x43b140178002 0x31e00080f6818b 0x66a064c00112d1) (w 0x40ec40cb8002 0x34600081d2819b 0x8f2069c001046d 0x412440d58002)) (q (w 0x46000801081af 0x2b206cc00102c1 0xc09640018002 0x2b6034814a8007) (w 0xe3a06dc05300c9 0xa06fc29d004e 0x3c06f4003810e 0x144066802c81bf))) (q (q (w 0x194066804a80a3 0x24a05ac0b5017a 0x150c0e080d9015a 0x1bc208802e8127) (w 0x1b2c04e86c500ae 0x43465686fd0e02 0x15e04481ea805f 0x2202056c7a31131)) (q (w 0x386001887f0fea 0x38e00180871029 0x19404489070145 0x22602880b5017a) (w 0x4024829903d5 0x18dc001804d02fe 0x15c01640018122 0x293c3b7402d8006)))))) (q (q (q (q (q (w 0x21a4519878f013e 0x128202bc00301c2 0x21a424c842d0052 0x12ec43c805710fa) (w 0x21fc42d80e1001e 0xa600188150006 0x3ec0968d2110c5 0x15e00480c30f16)) (q (w 0x52c05282071b35 0x46403c806901a2 0x2405a80b30096 0x37401c8e128097) (w 0x69c09781cb0042 0x79c16682e50ef2 0xfcc001801f0012 0x161402583990116))) (q (q (w 0x1e640ce81e7015a 0x2403680c3025a 0x155c25d8057003e 0x12025c0030076) (w 0x82025c04b01be 0x1dac040813d08d2 0x1e2c0d18011149e 0x29c0028a33017a)) (q (w 0x216401480090096 0x1b604c80ba8043 0x13bc08881351219 0x26fc60f84a70a4a) (w 0x2060cf852d1006 0x122424c8f91030d 0x14b460a80810942 0x32b4096842d0b2a)))) (q (q (q (w 0x20601480210096 0x4c2045c0a90155 0x3ec40468be717f2 0x305404584990b46) (w 0x12c2968cad025a 0x20440c80290042 0xa6519812c8043 0x12c04080210f0a)) (q (w 0x31c00d81d48043 0x190c03b404b8346 0x18402880bd080a 0x21c010407786d6) (w 0x15e02b800e8043 0x1fc588809310c5 0x12c0e3894d0ed6 0x4b4519878b0022))) (q (q (w 0x2174004805710ce 0xc007802110b6 0x33c09c834e80af 0x2fc06483010b0a) (w 0x1fc06680510016 0x46408a83e10216 0x24008804b0826 0x12a005c003017a)) (q (w 0x1fc03c80e90256 0x20605e80090126 0x3172045c003001e 0x12c1f085e10412) (w 0x22c025c6a70022 0x15c00f80090016 0x3b8409e400b801e 0x1a40288413149e))))) (q (q (q (q (w 0x240e080d90296 0x222028c543017a 0x1e4209806500a6 0x1a2a029c00900fe) (w 0x13fc09e81310216 0x2bc5fc8ee117ce 0x168c5888499011a 0x1e4c02980510f2e)) (q (w 0x8400587910f1e 0x15c00f803b195a 0xc00780bd0012 0x2c443b2400b825a) (w 0x22c008881d038e 0x2c40a88170f0a 0x15c00f803b0042 0xec0148003001e))) (q (q (w 0x2e0078057003e 0x204444401190ca 0xa6001800b0042 0x2c01481f50f31) (w 0x2224061804a8053 0x2c01480090042 0x2c01488990b7e 0x12b40a280de8013)) (q (w 0x440108009082a 0x2c43980030016 0x2403b800e8013 0x2c0dd88888017) (w 0x84004806106d6 0x2e06388f88013 0x22008c4e10285 0x2f4008402187de)))) (q (q (q (w 0x2c69087888023 0x4400a837910a6 0xa6010800906ee 0x2f42708183028d) (w 0xddc008800906ee 0x12b478d40118012 0x12b427d89ad0006 0xa4010801504fa)) (q (w 0x213200ac0090066 0x2401980211172 0x4600a810b0022 0x9c2568b311db1) (w 0x42c008805f025a 0x243238033002a 0x36dc42540118006 0x21f200ac00310a6))) (q (q (w 0x21da010c00317ca 0x13ec0108b3114da 0xec1cc81bd002a 0x32c06a805f025a) (w 0x35c0328a21127e 0x44033807f00f2 0xde431d86470066 0x26001800906ee)) (q (w 0x152008c11709ad 0x293c3b5401580fa 0xec519878b0056 0x104032402181f6) (w 0xa609d807b00ea 0x1ec03a80db0059 0x24ca020c0090276 0xb7c71d84eb1eaa)))))))) (q (q (q (q (q (w 0x2403889b90936 0x14624784128097 0x3a45ec80590ac5 0xdc00840538006) (w 0x134028813f00a6 0xc22008c6410346 0x524017865f079e 0x2ebc0bc82a50b5e)) (q (w 0x101c23b839900fa 0x7c01d84d50122 0xc004845b009a 0x1242128016805f) (w 0x5e31b86330a3a 0xbe08b802f0025 0xa942d781fb01cd 0xe6403e8baf1bfe))) (q (q (w 0x24422d86e1080e 0x45c009802f09aa 0x7c01d8a33002e 0x190402581a3195a) (w 0x134209801b00ca 0x106c03640178006 0x5e09680170026 0x9b414c811700b9)) (q (w 0xc00481a303d6 0x1ac081800a8037 0xe40d1804d02fe 0x2e00b801b022e) (w 0x304180802f01cd 0x7c01d8a33012e 0x5e0d1804d195a 0xb40f780591291)))) (q (q (q (w 0x6f401a822b0106 0x22f44218ea5002e 0x4400580670276 0x176c025876f0ee6) (w 0xec51980310c82 0x24026801f025a 0x18a008c02b0006 0x2dc1348dc7019e)) (q (w 0x2f437a80a108ee 0x5e25185db0c82 0x13540e684770171 0x19425b80a302a6) (w 0x2f4209813d002e 0x54c05140178946 0x1bd405c8065039a 0x4c251801708f6))) (q (q (w 0x128c04a40178826 0x5c0e1801305e6 0x5c0148052802f 0x6e2ed8641017a) (w 0x4c20d808f0085 0x6e05e801b00f6 0x2f400b804100a5 0x15b200bc5db0c82)) (q (w 0x2e410c8155019e 0x10ec00984a314fa 0x70c00685db0c82 0xd401c801d0012) (w 0x3b84006c01b002e 0x1e4c3c8804f0eb6 0xec5198e830022 0x32b40968021003e))))) (q (q (q (w 0xe7c58640118012 0x17242cf8ea5045a 0xac3b2807105be 0x4440c88150f0a) (w 0x8400f803b1466 0x460018009025a 0x2009c4e101a5 0x13ac31280090006)) (q (w 0x4c3bc812d1372 0x6004802b0346 0x22243bc81a70019 0x1e641d880250b92) (w 0xec009812d103e 0x44000800901f6 0x3a4c6f44001810e 0x1054425800501a6))) (q (q (w 0x4040018009001e 0x3a2000c001000a 0xc05e8ec5091e 0x462f08014801b) (w 0x3400880410015 0x13c77088870eee 0x2b451980191d06 0x21f4446883b0c8e)) (w 0x21c44298863017a 0x2e00180090002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1974356),(1,229),(2,16644735060),(3,9335133482313711362089),(4,40),(5,66527970361399),(7,1736825),(15,139102516093015),(17,16644735062),(19,16711123029),(25,2040039),(29,2064508),(30,9298194957618987671645),(31,170159960956097681649838954686006845431849),(34,8053907541),(35,18777495616067495444212095406186004521),(45,463918594066292758),(57,136903426252884),(66,136905708339416),(77,139104932921557),(78,14647106643980540108804),(85,16107044918),(88,139103523537053),(98,2039993),(113,819254),(128,136903425425462),(150,96),(290,62128917282895),(345,53332153114692),(364,563012081197359145),(442,2150183033198864486649485104529412),(522,116556286443604),(685,1080992019110461481),(735,1116978477548839009),(802,37936372719621),(804,62126568210473),(912,14610298737421724516418),(1183,139104932921528),(1238,55531511914578),(1296,1121531562716471480),(1375,126458065109075),(1523,563012082606932016),(1546,68726255534157),(1622,67),(1654,7584178217),(1780,136903760986196),(1813,68725987041360),(1831,463901001410486280),(1857,56630687752233),(2008,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2751670 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x18ec062855b1441 0x214c00588990066 0x2ac00480030002 0xc42d40018002) (w 0x219400380088017 0x2c2003c5e50076 0x7c2df80030a2e 0xec000812d000e)) (q (w 0xcc2ad809a800f 0x42f2803b000e 0x2a003c0090006 0x4b424c82e117ce) (w 0x9141ba400b8012 0x11c32486450ce2 0x205474185a9007e 0x33b416c8be70bea))) (q (q (w 0x424c82e11c56 0x32b400580030012 0x2e000812d000e 0x12641708be701c5) (w 0x2c1a080090002 0x1c82003c007025a 0x1bc04e8e2b1f62 0x215c727805b182a)) (q (w 0x1cc042893f1bd2 0x18ec411884f05c2 0x212c00784150a5a 0xcc2ad88490932) (w 0x42f28007000a 0x1408080030012 0x1625d8001800e 0x21fc20682b30046)))) (q (w 0x14000800f10e6 0x191c02240078006 0x26b2004c001000e 0x21ac43b8abf007a) (w 0x9c33580330012 0xc0028001000e 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h52 h58 h59 h64 h76 h79 h100 h111 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751670 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4043,(R u1 Z3 1),(R u1 Z3 1)⟩,Z959,(R u101 (R u65 Z1698 65) 101),Z2894⟩,⟨⟨(R u76 Z184 76),Z4146,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1076,(R u37 Z1959 37),Z3204⟩,⟨Z502,Z1235,Z2344,Z3524⟩,⟨(R u111 (R u79 Z754 79) 111),(R u21 Z1456 21),Z2688,Z3943⟩⟩,⟨⟨⟨Z35,Z4063,Z35,Z35⟩,Z990,(R Z1760 u100 100),(R u57 Z2928 57)⟩,⟨(R u79 Z331 79),(R u85 Z1112 85),Z2035,(R u127 Z3292 127)⟩,⟨(R u79 Z555 79),Z1305,Z2450,Z3665⟩,⟨(R (R Z799 u12 12) u15 15),Z1506,Z2753,Z3983⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4098,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,(R u36 Z1822 36),(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u1 Z417 1),(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3357⟩,⟨(R u76 Z614 76),Z1341,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3811⟩,⟨Z896,Z1544,Z2796,Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4128 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1045 21),(R u37 Z1908 37),(R u57 Z3124 57)⟩,⟨(R Z480 u12 12),(R u32 Z1200 32),(R u76 Z2265 76),Z3471⟩,⟨Z687,Z1392,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3900⟩,⟨Z927,(R u127 (R u79 Z1599 79) 127),(R u127 Z2850 127),(R Z4024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4047,(R u1 Z15 1),(R u1 Z15 1)⟩,Z969,(R u36 Z1723 36),Z2903⟩,⟨⟨(R Z271 u5 5),Z4151,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1081 21),(R u36 Z2016 36),(R Z3209 u122 122)⟩,⟨Z510,(R u57 Z1248 57),Z2348,Z3608⟩,⟨(R u111 (R u79 Z763 79) 111),(R u85 Z1475 85),(R Z2697 u100 100),Z3950⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4084 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u36 Z1771 36),(R u121 Z2937 121)⟩,⟨Z353,(R u21 Z1131 21),(R (R (R Z2062 u100 100) u103 103) u112 112),Z3317⟩,⟨(R u76 Z599 76),(R (R Z1313 u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u76 Z814 76),(R u32 Z1512 32),Z2767,Z3989⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4115 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1031,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3087⟩,⟨(R u65 Z447 65),(R u85 Z1171 85),Z2144,Z3412⟩,⟨Z618,Z1358,Z2583,Z3821⟩,⟨Z901,(R Z1548 u96 96),Z2802,Z4007⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4133 u112 112),(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1053 21),(R Z1931 u166 166),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u76 Z486 76),Z1214,(R (R Z2299 u47 47) u173 173),Z3491⟩,⟨Z702,Z1424,Z2642,Z3907⟩,⟨Z931,(R u32 Z1620 32),Z2863,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4055 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,Z979,(R u36 Z1728 36),Z2909⟩,⟨⟨Z287,Z4156,Z287,Z287⟩,(R u85 Z1104 85),(R u36 Z2022 36),(R u127 (R u111 Z3245 111) 127)⟩,⟨(R (R Z533 u12 12) u15 15),(R u121 Z1271 121),Z2354,Z3613⟩,⟨(R u111 (R u79 Z769 79) 111),(R u85 Z1488 85),(R u37 (R u21 Z2710 21) 37),Z3954⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4088,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1016,(R u36 Z1775 36),(R u121 Z2941 121)⟩,⟨Z401,(R u21 Z1142 21),(R u57 Z2074 57),Z3321⟩,⟨(R u76 Z604 76),Z1322,(R u121 Z2516 121),Z3746⟩,⟨(R u21 (R u1 Z847 1) 21),(R u32 Z1516 32),Z2776,Z3995⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1035,(R u37 Z1879 37),(R Z3099 u122 122)⟩,⟨Z459,Z1189,(R Z2166 u122 122),Z3420⟩,⟨Z650,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2591 u122 122),Z3854⟩,⟨Z908,(R u32 Z1558 32),Z2813,Z4012⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4137 u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1062 85),(R u101 Z1935 101),Z3178⟩,⟨Z492,Z1221,Z2333,Z3500⟩,⟨Z711,(R u76 Z1434 76),Z2674,Z3911⟩,⟨Z941,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4059,(R u65 Z27 65),(R u65 Z27 65)⟩,Z983,Z1755,(R u57 Z2924 57)⟩,⟨⟨Z291,Z4162,Z291,Z291⟩,(R u85 Z1108 85),(R u36 Z2028 36),(R u127 Z3252 127)⟩,⟨(R u79 (R u76 Z543 76) 79),Z1282,Z2375,Z3641⟩,⟨(R u32 Z791 32),Z1500,(R u101 (R u85 Z2736 85) 101),Z3958⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1020,(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R u121 Z2945 121) u122 122)⟩,⟨Z405,(R u85 Z1156 85),(R (R Z2112 u107 107) u109 109),Z3326⟩,⟨(R u76 Z610 76),(R Z1337 u122 122),Z2551,Z3769⟩,⟨(R u85 (R u65 Z873 65) 85),Z1532,Z2791,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4124 u107 107) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109),(R Z3104 u122 122)⟩,⟨Z476,Z1195,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3430⟩,⟨Z675,Z1388,Z2613,Z3872⟩,⟨Z923,(R u127 (R u79 Z1595 79) 127),(R Z2832 u63 63),Z4018⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4142,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1068 85),(R u101 Z1939 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z498 76),(R Z1230 u96 96),Z2340,Z3517⟩,⟨Z719,(R Z1442 u96 96),Z2680,Z3915⟩,⟨Z946,(R u37 (R u1 Z1672 1) 37),Z2887,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4044,(R u1 Z5 1),(R u1 Z5 1)⟩,Z962,(R u101 (R u65 Z1703 65) 101),Z2896⟩,⟨⟨(R Z190 u100 100),Z4148,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1077 21),(R u37 Z1961 37),(R Z3205 u122 122)⟩,⟨Z503,(R u57 Z1239 57),Z2345,Z3525⟩,⟨(R u111 (R u79 Z757 79) 111),(R u21 Z1458 21),Z2691,Z3944⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4081,(R u1 Z37 1),(R u1 Z37 1)⟩,Z992,(R Z1761 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z334 79),Z1128,Z2053,(R u127 Z3295 127)⟩,⟨(R u76 Z592 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3666⟩,⟨(R u79 (R u76 Z804 76) 79),Z1507,Z2764,Z3984⟩⟩,⟨⟨⟨Z87,Z4099,Z87,Z87⟩,Z1026,(R u36 Z1825 36),(R u127 (R u121 Z3038 121) 127)⟩,⟨(R u1 Z420 1),(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3372⟩,⟨(R u76 Z615 76),Z1352,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3816⟩,⟨Z897,Z1545,Z2797,Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4129 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1046 21),(R u37 Z1910 37),(R Z3129 u63 63)⟩,⟨(R Z481 u12 12),Z1201,(R (R (R Z2270 u100 100) u107 107) u112 112),Z3473⟩,⟨Z690,Z1393,Z2626,Z3901⟩,⟨Z928,(R u32 Z1608 32),(R Z2855 u103 103),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4048,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u36 Z1724 36),Z2906⟩,⟨⟨Z284,Z4152,Z284,Z284⟩,(R u21 Z1083 21),(R u36 Z2017 36),(R Z3210 u122 122)⟩,⟨Z512,(R u57 Z1251 57),Z2349,Z3610⟩,⟨(R u111 (R u79 Z765 79) 111),(R u85 Z1478 85),(R Z2698 u100 100),(R Z3951 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4085 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z1772 36),(R u121 Z2938 121)⟩,⟨(R Z379 u136 136),(R u21 Z1133 21),Z2064,Z3318⟩,⟨(R u76 Z600 76),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2488,Z3694⟩,⟨Z830,(R u32 Z1513 32),Z2768,Z3990⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4116,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1032,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3095⟩,⟨(R u65 Z449 65),Z1180,Z2152,Z3415⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2586,Z3823⟩,⟨Z903,(R Z1550 u96 96),Z2803,Z4008⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4134 u112 112),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),Z3158⟩,⟨(R u76 Z488 76),Z1215,Z2329,Z3495⟩,⟨Z703,(R u76 Z1428 76),Z2644,(R Z3908 u107 107)⟩,⟨Z932,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2869,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4056 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,Z1729,Z2910⟩,⟨⟨Z288,Z4157,Z288,Z288⟩,(R u85 Z1105 85),(R u36 Z2023 36),(R u127 Z3246 127)⟩,⟨(R (R Z534 u12 12) u15 15),(R u121 Z1274 121),Z2372,Z3632⟩,⟨(R u111 (R u79 Z770 79) 111),(R u85 Z1490 85),(R u37 (R u21 Z2716 21) 37),Z3955⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1017,Z1782,(R u121 Z2942 121)⟩,⟨Z402,(R u21 Z1143 21),(R u57 Z2076 57),Z3322⟩,⟨(R u76 Z605 76),Z1325,Z2537,Z3749⟩,⟨(R u21 (R u1 Z849 1) 21),Z1517,Z2777,Z3996⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4120,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1036,(R u37 (R Z1888 u5 5) 37),(R Z3100 u122 122)⟩,⟨Z465,(R u32 Z1190 32),(R Z2167 u122 122),Z3424⟩,⟨(R u79 Z656 79),Z1372,(R Z2592 u122 122),Z3866⟩,⟨Z920,(R (R Z1579 u15 15) u63 63),(R Z2827 u63 63),Z4013⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4138 u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1064 85),(R u101 Z1936 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z495,Z1224,Z2335,Z3501⟩,⟨Z713,Z1435,Z2675,Z3912⟩,⟨Z943,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,Z985,Z1756,(R u57 Z2925 57)⟩,⟨⟨(R Z296 u69 69),Z4163,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1109 85),(R u36 Z2029 36),(R u127 (R u111 Z3257 111) 127)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1288,(R (R Z2376 u109 109) u112 112),Z3644⟩,⟨Z792,(R u32 Z1501 32),(R u101 (R u85 Z2742 85) 101),Z3959⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4095,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1022,(R (R (R Z1813 u100 100) u103 103) u107 107),(R u127 (R u121 Z3026 121) 127)⟩,⟨Z406,(R u85 Z1157 85),Z2117,Z3327⟩,⟨(R u76 Z611 76),(R Z1338 u122 122),Z2560,Z3773⟩,⟨(R u85 (R u65 Z875 65) 85),Z1533,Z2792,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4125 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1040,Z1905,Z3105⟩,⟨Z477,(R u32 Z1196 32),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3441⟩,⟨Z677,Z1389,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3896⟩,⟨Z924,(R u79 Z1596 79),(R u127 Z2837 127),Z4020⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4143,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1069 85),(R u101 Z1940 101),Z3186⟩,⟨(R u76 Z499 76),(R Z1232 u96 96),Z2341,Z3519⟩,⟨Z720,Z1447,Z2682,Z3916⟩,⟨Z954,(R u37 (R u1 Z1677 1) 37),Z2888,(R Z4040 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4045,(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,(R u101 (R u65 Z1704 65) 101),Z2900⟩,⟨⟨Z247,Z4149,Z247,Z247⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R Z3206 u122 122)⟩,⟨Z504,(R u57 Z1242 57),Z2346,Z3546⟩,⟨(R u111 (R u79 Z760 79) 111),(R u21 Z1462 21),(R Z2694 u100 100),Z3945⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,Z995,Z1765,(R u121 Z2935 121)⟩,⟨(R u79 Z343 79),Z1129,(R (R (R Z2058 u100 100) u103 103) u112 112),Z3301⟩,⟨(R u76 Z595 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3668⟩,⟨(R u79 Z805 79),Z1510,Z2765,Z3985⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,Z1027,(R u36 Z1831 36),(R u121 Z3040 121)⟩,⟨(R u65 Z434 65),(R u85 Z1169 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3378⟩,⟨(R u76 Z616 76),Z1353,Z2579,Z3817⟩,⟨Z898,Z1546,Z2798,Z4005⟩⟩,⟨⟨⟨Z139,(R Z4130 u107 107),Z139,Z139⟩,(R u21 Z1048 21),(R u37 Z1911 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R Z482 u12 12),(R u32 Z1202 32),(R u37 Z2281 37),Z3488⟩,⟨Z691,Z1422,Z2627,Z3902⟩,⟨Z929,(R u32 Z1609 32),Z2859,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,(R u36 Z1726 36),Z2907⟩,⟨⟨Z285,Z4154,Z285,Z285⟩,(R u21 Z1085 21),Z2019,(R u127 Z3239 127)⟩,⟨Z528,(R u121 Z1265 121),Z2351,Z3611⟩,⟨(R u111 (R u79 Z766 79) 111),(R u85 Z1481 85),(R Z2699 u100 100),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4086 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z1773 36),(R u121 Z2939 121)⟩,⟨Z391,(R u21 Z1140 21),(R u57 Z2067 57),Z3319⟩,⟨(R u76 Z601 76),Z1316,(R u57 Z2490 57),Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 Z1514 32),Z2770,Z3991⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4117,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1033,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3096⟩,⟨(R u65 Z450 65),Z1182,Z2154,Z3417⟩,⟨(R u79 Z645 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2588 u122 122),Z3824⟩,⟨Z904,Z1553,Z2806,Z4009⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4135 u112 112),(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1060 85),(R u101 Z1933 101),Z3166⟩,⟨(R u76 Z489 76),Z1218,Z2330,Z3496⟩,⟨Z705,Z1429,Z2645,(R Z3909 u112 112)⟩,⟨Z934,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2875,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,Z1732,Z2911⟩,⟨⟨Z289,Z4158,Z289,Z289⟩,(R u85 Z1106 85),Z2025,(R u127 (R u111 Z3247 111) 127)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u121 Z1277 121),Z2373,Z3635⟩,⟨(R u79 Z771 79),(R u85 Z1493 85),(R u37 (R u21 Z2719 21) 37),Z3956⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4092,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,Z1785,(R u121 Z2943 121)⟩,⟨Z403,(R u21 Z1144 21),(R u57 Z2080 57),Z3323⟩,⟨(R u76 Z606 76),Z1328,Z2541,Z3756⟩,⟨(R u85 (R u65 Z862 65) 85),Z1518,Z2778,(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4121,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,(R u101 Z1890 101),(R Z3101 u122 122)⟩,⟨Z466,(R u32 Z1191 32),(R Z2168 u122 122),Z3427⟩,⟨(R (R Z669 u69 69) u109 109),Z1375,(R Z2593 u122 122),Z3868⟩,⟨Z921,(R u79 Z1591 79),(R Z2828 u63 63),Z4014⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4139 u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1065 85),(R u101 Z1937 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z496 76),Z1227,Z2336,Z3505⟩,⟨Z717,(R u76 Z1436 76),Z2677,Z3913⟩,⟨Z944,Z1659,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4061,(R u65 Z32 65),(R u65 Z32 65)⟩,Z988,Z1757,(R u57 Z2926 57)⟩,⟨⟨(R Z298 u69 69),Z4165,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1110 85),(R u36 Z2030 36),(R u127 Z3259 127)⟩,⟨(R u76 Z546 76),Z1293,(R (R Z2377 u109 109) u112 112),Z3661⟩,⟨(R u32 Z793 32),(R u32 Z1503 32),(R u101 (R u85 Z2745 85) 101),Z3981⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4096,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,(R (R Z1815 u100 100) u107 107),(R u121 Z3027 121)⟩,⟨(R u1 Z408 1),(R u85 Z1159 85),Z2124,Z3328⟩,⟨(R u76 Z612 76),(R Z1339 u122 122),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3774⟩,⟨Z883,Z1536,Z2793,Z4001⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4126 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1041,(R u37 Z1906 37),(R u57 Z3111 57)⟩,⟨Z478,(R u32 Z1197 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3469⟩,⟨Z683,Z1390,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3898⟩,⟨Z925,(R u127 Z1597 127),Z2839,Z4021⟩⟩,⟨⟨⟨Z179,Z4144,Z179,Z179⟩,(R u85 Z1073 85),(R u101 Z1941 101),Z3199⟩,⟨(R u76 Z500 76),(R Z1233 u96 96),Z2342,Z3521⟩,⟨Z721,(R u21 Z1449 21),Z2684,Z3941⟩,⟨Z956,(R u37 (R u1 Z1678 1) 37),Z2889,(R Z4041 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4046,(R u1 Z10 1),(R u1 Z10 1)⟩,Z968,Z1712,Z2902⟩,⟨⟨(R Z268 u5 5),Z4150,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u21 Z1080 21),Z2011,(R Z3207 u122 122)⟩,⟨Z505,(R u57 Z1245 57),Z2347,Z3547⟩,⟨(R u79 Z761 79),(R Z1470 u157 157),(R Z2696 u100 100),Z3948⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4083 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1010 u28 28) u148 148),(R u36 Z1770 36),(R u121 Z2936 121)⟩,⟨(R (R Z349 u69 69) u103 103),(R u21 Z1130 21),(R (R (R Z2059 u100 100) u103 103) u112 112),(R (R Z3316 u96 96) u112 112)⟩,⟨(R u76 Z598 76),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3670⟩,⟨(R u79 (R u76 Z808 76) 79),(R u32 Z1511 32),Z2766,Z3986⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4114 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1028,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3052⟩,⟨(R u65 Z441 65),(R u85 Z1170 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3384⟩,⟨(R u76 Z617 76),Z1355,Z2580,Z3820⟩,⟨Z899,(R Z1547 u96 96),Z2799,Z4006⟩⟩,⟨⟨⟨Z141,(R Z4131 u107 107),Z141,Z141⟩,(R u21 Z1052 21),(R u37 Z1913 37),(R u121 Z3138 121)⟩,⟨(R Z483 u12 12),Z1205,(R u37 Z2284 37),Z3489⟩,⟨(R Z697 u142 142),(R u76 Z1423 76),Z2641,Z3905⟩,⟨Z930,(R u32 Z1614 32),Z2862,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,Z972,(R u36 Z1727 36),Z2908⟩,⟨⟨Z286,Z4155,Z286,Z286⟩,(R u85 Z1103 85),Z2020,(R u127 Z3242 127)⟩,⟨Z532,(R u121 Z1268 121),Z2353,Z3612⟩,⟨(R u111 (R u79 Z768 79) 111),(R u85 Z1482 85),Z2700,Z3953⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4087,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z1774 36),(R u121 Z2940 121)⟩,⟨Z400,(R u21 Z1141 21),(R u57 Z2070 57),Z3320⟩,⟨(R u76 Z603 76),Z1319,Z2511,Z3743⟩,⟨(R u21 (R u1 Z842 1) 21),(R u32 Z1515 32),Z2771,Z3992⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1034,(R u37 Z1873 37),Z3097⟩,⟨Z455,(R u32 Z1187 32),(R Z2164 u122 122),Z3418⟩,⟨(R u79 Z647 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2589 u122 122),Z3825⟩,⟨Z906,(R u32 Z1554 32),Z2812,Z4010⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4136 u112 112),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1061 85),(R u101 Z1934 101),Z3167⟩,⟨Z491,Z1220,Z2332,Z3498⟩,⟨Z707,(R u76 Z1430 76),Z2646,Z3910⟩,⟨Z936,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,Z1737,(R u57 Z2923 57)⟩,⟨⟨Z290,Z4159,Z290,Z290⟩,(R u85 Z1107 85),Z2026,(R u127 (R u111 Z3251 111) 127)⟩,⟨(R u76 Z541 76),(R u121 Z1280 121),Z2374,Z3639⟩,⟨Z777,Z1496,(R u37 (R u21 Z2720 21) 37),Z3957⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4093,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1019,Z1791,(R u121 Z2944 121)⟩,⟨Z404,(R Z1154 u151 151),(R u121 Z2100 121),Z3325⟩,⟨(R u76 Z609 76),(R Z1336 u122 122),Z2548,Z3765⟩,⟨(R u85 (R u65 Z868 65) 85),Z1519,Z2790,(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u101 Z1892 101),(R Z3102 u122 122)⟩,⟨Z469,(R u32 Z1193 32),(R Z2169 u122 122),Z3428⟩,⟨Z671,Z1378,Z2594,Z3871⟩,⟨Z922,(R u127 Z1592 127),(R Z2830 u63 63),Z4017⟩⟩,⟨⟨⟨Z173,Z4141,Z173,Z173⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z497 76),(R Z1229 u96 96),Z2339,Z3506⟩,⟨Z718,(R u76 Z1440 76),Z2678,Z3914⟩,⟨Z945,(R u37 (R u1 Z1666 1) 37),Z2886,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4062,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z989,Z1758,(R u57 Z2927 57)⟩,⟨(R (R Z321 u5 5) u15 15),(R u85 Z1111 85),Z2031,(R u127 Z3291 127)⟩,⟨(R u79 Z550 79),Z1296,(R (R Z2379 u109 109) u112 112),Z3663⟩,⟨(R u32 Z797 32),(R u32 Z1504 32),(R u101 (R u85 Z2746 85) 101),Z3982⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4097,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1024,(R u36 Z1819 36),(R u121 Z3029 121)⟩,⟨(R u1 Z415 1),(R u85 Z1166 85),Z2135,Z3352⟩,⟨(R u76 Z613 76),(R Z1340 u122 122),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3810⟩,⟨Z894,Z1543,Z2794,Z4002⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4127 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1044 21),(R u37 Z1907 37),(R u57 Z3112 57)⟩,⟨Z479,(R u32 Z1199 32),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3470⟩,⟨Z684,Z1391,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3899⟩,⟨Z926,(R u127 (R u79 Z1598 79) 127),(R u127 Z2841 127),Z4023⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4145,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 (R Z1075 u69 69) 85),Z1957,Z3200⟩,⟨(R u76 Z501 76),(R Z1234 u96 96),Z2343,Z3522⟩,⟨Z723,(R u21 Z1452 21),Z2686,Z3942⟩,⟨Z957,(R u101 (R u65 Z1692 65) 101),Z2892,Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)

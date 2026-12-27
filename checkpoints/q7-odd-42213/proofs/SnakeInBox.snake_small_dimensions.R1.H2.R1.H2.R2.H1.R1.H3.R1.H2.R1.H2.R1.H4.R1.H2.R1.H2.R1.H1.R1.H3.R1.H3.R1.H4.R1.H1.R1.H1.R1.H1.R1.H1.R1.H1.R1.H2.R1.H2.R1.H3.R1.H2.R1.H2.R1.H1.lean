import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (lf 57349) (lf 34088551759894) (lf 132507057823917) (lf 57349)) (node (lf 7748434236364146507923) (lf 140200551866551) (lf 2039929) (lf 7748434236364146507923)) (node (lf 125906229469349) (lf 62128917192781) (lf 3309861) (lf 125906229469349)) (node (lf 7449485359) (lf 15101321437) (lf 7449485359) (lf 7449485359))) (node (node (lf 13221601413) (lf 136901614280873) (lf 13503584176538181550126) (lf 13221601413)) (node (lf 12147925125) (lf 15369609413) (lf 2072701) (lf 12147925125)) (node (lf 10847144907794660253702) (lf 1810581) (lf 3342661) (lf 10847144907794660253702)) (node (lf 3288703017) (lf 130307766132901) (lf 3288703017) (lf 3288703017))) (node (node (lf 1677795335) (lf 8389107771) (lf 62129789599792) (lf 1677795335)) (node (lf 1677901832) (lf 1794255) (lf 69826371108926) (lf 1677901832)) (node (lf 26391030824968) (lf 68725987057741) (lf 3252619) (lf 26391030824968)) (node (lf 3959857203) (lf 131407143297191) (lf 3959857203) (lf 3959857203))) (node (node (lf 113811198697607) (lf 851282596235411612) (lf 2023651) (lf 113811198697607)) (node (lf 123156108116120) (lf 6375989319) (lf 141304224751857) (lf 123156108116120)) (node (lf 3288703013) (lf 1826911) (lf 1277980) (lf 3288703013)) (node (lf 32988905898004) (lf 136905372803241) (lf 32988905898004) (lf 32988905898004)))) (node (node (node (lf 1204359) (lf 7010591510958326464662) (lf 139104127590605) (lf 1204359)) (node (lf 15944596496389) (lf 139650796044462) (lf 2056315) (lf 15944596496389)) (node (lf 810742502202318980) (lf 62128917192721) (lf 3309863) (lf 810742502202318980)) (node (lf 12819243183) (lf 17248821409) (lf 12819243183) (lf 12819243183))) (node (node (lf 2617319431) (lf 12819341499) (lf 140203907735759) (lf 2617319431)) (node (lf 1677910023) (lf 6912860231) (lf 68726725247036) (lf 1677910023)) (node (lf 127005338443943) (lf 1843353) (lf 3244363) (lf 127005338443943)) (node (lf 7583703081) (lf 1062977070778040484) (lf 7583703081) (lf 7583703081))) (node (node (lf 1677860873) (lf 4094009373) (lf 141303419363505) (lf 1677860873)) (node (lf 6789122479188201341064) (lf 7315529805) (lf 9445881521099734106334) (lf 6789122479188201341064)) (node (lf 8560118009301034123428) (lf 12839492372788972978204) (lf 92368640737296) (lf 8560118009301034123428)) (node (lf 12282405043) (lf 9076843046387410583718) (lf 12282405043) (lf 12282405043))) (node (node (lf 7674566190327676371080) (lf 516155) (lf 2056403) (lf 7674566190327676371080)) (node (lf 29139809902597) (lf 16040730831) (lf 1157564758855909600) (lf 29139809902597)) (node (lf 7315365933) (lf 6510338127) (lf 1835104) (lf 7315365933)) (node (lf 103916265447573) (lf 68727060930661) (lf 103916265447573) (lf 103916265447573)))) (node (node (node (lf 2483200005) (lf 9076653869361651826838) (lf 1135039063399170220) (lf 2483200005)) (node (lf 99516339626131) (lf 4161241136) (lf 8523833403) (lf 99516339626131)) (node (lf 1368103) (lf 1080987069898670284) (lf 3260715) (lf 1368103)) (node (lf 16040452263) (lf 15504023779) (lf 16040452263) (lf 16040452263))) (node (node (lf 4765048839) (lf 12819325083) (lf 140203773452463) (lf 4765048839)) (node (lf 3691175943) (lf 13826056326) (lf 1153060609606910172) (lf 3691175943)) (node (lf 127005875364007) (lf 14967087323) (lf 3277149) (lf 127005875364007)) (node (lf 132503030849705) (lf 1892455) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 92919001325703) (lf 95509714816837451367415836) (lf 8892402629997261095088) (lf 92919001325703)) (node (lf 1286173) (lf 15906480325) (lf 9445881518900173848766) (lf 1286173)) (node (lf 8560118009301034107016) (lf 16980386013) (lf 1245208) (lf 8560118009301034107016)) (node (lf 12282388627) (lf 136904835916005) (lf 12282388627) (lf 12282388627))) (node (node (lf 7674638256168252833928) (lf 8523341879) (lf 1728691) (lf 7674638256168252833928)) (node (lf 55528894275589) (lf 16040845519) (lf 3260675) (lf 55528894275589)) (node (lf 12684992677) (lf 140202833862875) (lf 2031736) (lf 12684992677)) (node (lf 828761849185206420) (lf 68727060930605) (lf 828761849185206420) (lf 828761849185206420)))) (node (node (node (lf 10000343173) (lf 136901614297269) (lf 62129856897103) (lf 10000343173)) (node (lf 99516071190661) (lf 1613893) (lf 17114816731) (lf 99516071190661)) (node (lf 56628540153895) (lf 1728709) (lf 3277117) (lf 56628540153895)) (node (lf 1450033) (lf 59380406698052) (lf 1450033) (lf 1450033))) (node (node (lf 13355901063) (lf 9224227824150620029082) (lf 1144045712428351662) (lf 13355901063)) (node (lf 100065759912082) (lf 5369266184) (lf 1153060608667254972) (lf 100065759912082)) (node (lf 26940786663461) (lf 9224371956933029675162) (lf 3162479) (lf 26940786663461)) (node (lf 1080961229026328744) (lf 56631426072614) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 756688309476966532) (lf 103915996946589) (lf 1007715) (lf 756688309476966532)) (node (lf 8117414157133615890572) (lf 1695823) (lf 141304359002337) (lf 8117414157133615890572)) (node (lf 1532077) (lf 16980353229) (lf 136349643374616) (lf 1532077)) (node (lf 33538661720085) (lf 136904835915945) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 10403111059) (lf 8523341883) (lf 16712130743) (lf 10403111059)) (node (lf 99517413531813) (lf 7583965263) (lf 3350935) (lf 99517413531813)) (node (lf 15906349229) (lf 53332690051153) (lf 15906349229) (lf 15906349229)) (node (lf 34638307581975) (lf 13429788193594314162220) (lf 34638307581975) (lf 34638307581975))))) (node (node (node (node (lf 141838207991812) (lf 105015777091751) (lf 139104396091597) (lf 141838207991812)) (node (lf 1220629) (lf 140200551833775) (lf 16712130745) (lf 1220629)) (node (lf 125905424130181) (lf 7584096337) (lf 3326245) (lf 125905424130181)) (node (lf 4228243495) (lf 15101305041) (lf 4228243495) (lf 4228243495))) (node (node (lf 11074183301) (lf 833265998702641304) (lf 140203907735783) (lf 11074183301)) (node (lf 1237015) (lf 15369543813) (lf 68727664902236) (lf 1237015)) (node (lf 10847144912193109417990) (lf 1613973) (lf 3227975) (lf 10847144912193109417990)) (node (lf 62125695672361) (lf 128108474179749) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 2751537159) (lf 4094074925) (lf 62129655382064) (lf 2751537159)) (node (lf 1677885448) (lf 14631420108) (lf 141304358985919) (lf 1677885448)) (node (lf 101716168335525) (lf 53332555702301) (lf 3187075) (lf 101716168335525)) (node (lf 3557187603) (lf 9076870068535266394310) (lf 3557187603) (lf 3557187603))) (node (node (lf 113261375774854) (lf 1135011022429847708) (lf 2023635) (lf 113261375774854)) (node (lf 1351717) (lf 7449862223) (lf 141304224686305) (lf 1351717)) (node (lf 4094042157) (lf 69825498701915) (lf 1376296) (lf 4094042157)) (node (lf 103916265447603) (lf 1080992019110461608) (lf 103916265447603) (lf 103916265447603)))) (node (node (node (lf 9798992004) (lf 9076653869361651925158) (lf 139104127590573) (lf 9798992004)) (node (lf 29139004497941) (lf 139650796011694) (lf 8523849851) (lf 29139004497941)) (node (lf 1026915284316102788) (lf 132506252353743) (lf 3162411) (lf 1026915284316102788)) (node (lf 11879702671) (lf 9445746397716005126304) (lf 11879702671) (lf 11879702671))) (node (node (lf 4764803079) (lf 12685107379) (lf 140203907735727) (lf 4764803079)) (node (lf 3691192343) (lf 6912794631) (lf 139105067180221) (lf 3691192343)) (node (lf 100616656707719) (lf 2039961) (lf 3260747) (lf 100616656707719)) (node (lf 62125695639569) (lf 1044961022799544484) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 2751602697) (lf 8389107757) (lf 141303419347177) (lf 2751602697)) (node (lf 119857237680274) (lf 6241755205) (lf 9445881521099734106302) (lf 119857237680274)) (node (lf 8560081976655523119240) (lf 16980353243) (lf 1179664) (lf 8560081976655523119240)) (node (lf 12550840499) (lf 9076870068535266164902) (lf 12550840499) (lf 12550840499))) (node (node (lf 7674638247921714299016) (lf 8523341883) (lf 2056371) (lf 7674638247921714299016)) (node (lf 55528894308389) (lf 14966972615) (lf 3195139) (lf 55528894308389)) (node (lf 11879686309) (lf 8523620447) (lf 1867876) (lf 11879686309)) (node (lf 101716973625493) (lf 62129722662989) (lf 101716973625493) (lf 101716973625493)))) (node (node (node (lf 4630683653) (lf 9076653868811560468630) (lf 1135037413527748780) (lf 4630683653)) (node (lf 12147925139) (lf 507964) (lf 17114833147) (lf 12147925139)) (node (lf 30239724216359) (lf 1794259) (lf 3309867) (lf 30239724216359)) (node (lf 16040583343) (lf 15436906723) (lf 16040583343) (lf 16040583343))) (node (node (lf 10134560903) (lf 16845889723) (lf 131407143362735) (lf 10134560903)) (node (lf 100615582834835) (lf 5369282628) (lf 1153060609606910140) (lf 100615582834835)) (node (lf 127005875298439) (lf 16846135515) (lf 3318163) (lf 127005875298439)) (node (lf 97318390276241) (lf 61029808136231) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 92919001325701) (lf 103916399665309) (lf 9445818464107209818288) (lf 92919001325701)) (node (lf 8117288054694580748428) (lf 13758931085) (lf 9408965512754617893054) (lf 8117288054694580748428)) (node (lf 385069) (lf 15101304989) (lf 123155503644696) (lf 385069)) (node (lf 12550824083) (lf 128108608659625) (lf 12550824083) (lf 12550824083))) (node (node (lf 1543675923) (lf 516143) (lf 1126035161941164210) (lf 1543675923)) (node (lf 10773132750418941878276) (lf 16040714383) (lf 3293443) (lf 10773132750418941878276)) (node (lf 11611185293) (lf 140202833862863) (lf 2064508) (lf 11611185293)) (node (lf 846776247694688404) (lf 62129722466349) (lf 846776247694688404) (lf 846776247694688404)))) (node (node (node (lf 11074084997) (lf 101717107875993) (lf 69826572574799) (lf 11074084997)) (node (lf 12147957909) (lf 6778626117) (lf 17114816699) (lf 12147957909)) (node (lf 56627600613383) (lf 1728661) (lf 3350935) (lf 56627600613383)) (node (lf 3288719401) (lf 59380406698020) (lf 3288719401) (lf 3288719401))) (node (node (lf 13356032135) (lf 1548349) (lf 1974385) (lf 13356032135)) (node (lf 1253401) (lf 181425459019852) (lf 69827176546398) (lf 1253401)) (node (lf 26940786647049) (lf 1810525) (lf 3211631) (lf 26940786647049)) (node (lf 1080961229026328720) (lf 131407277777063) (lf 1080961229026328720) (lf 1080961229026328720))) (node (node (lf 86321394720901) (lf 139100905971885) (lf 1007667) (lf 86321394720901)) (node (lf 6375858199) (lf 5436465223) (lf 141304358969585) (lf 6375858199)) (node (lf 1532079) (lf 16980353181) (lf 139648178307096) (lf 1532079)) (node (lf 32988906012708) (lf 136905372803301) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 12013723795) (lf 4228309039) (lf 17114783975) (lf 12013723795)) (node (lf 95119098552453) (lf 62128917192783) (lf 3227925) (lf 95119098552453)) (node (lf 1433647) (lf 6510329948) (lf 1433647) (lf 1433647)) (node (lf 34088551858214) (lf 13429788191944442740780) (lf 34088551858214) (lf 34088551858214))))) (node (node (node (node (lf 1106053) (lf 101717107859607) (lf 139104396091565) (lf 1106053)) (node (lf 15944596496403) (lf 105015844192430) (lf 17249018041) (lf 15944596496403)) (node (lf 125906229502117) (lf 6510223377) (lf 3211559) (lf 125906229502117)) (node (lf 7449468967) (lf 15101304993) (lf 7449468967) (lf 7449468967))) (node (node (lf 13221798021) (lf 1116994424628641944) (lf 132507192058063) (lf 13221798021)) (node (lf 1677910035) (lf 125358017388676) (lf 68727664902204) (lf 1677910035)) (node (lf 100617059377319) (lf 120960373522580) (lf 3162443) (lf 100617059377319)) (node (lf 7583703085) (lf 130307497435301) (lf 7583703085) (lf 7583703085))) (node (node (lf 22541666164741) (lf 4094074909) (lf 132507192107241) (lf 22541666164741)) (node (lf 10805780631) (lf 5436448837) (lf 141304358887615) (lf 10805780631)) (node (lf 101716705222823) (lf 68725987057693) (lf 3219847) (lf 101716705222823)) (node (lf 3959873587) (lf 9076870068535266394278) (lf 3959873587) (lf 3959873587))) (node (node (lf 97317584773261) (lf 1564735) (lf 2023603) (lf 97317584773261)) (node (lf 29140078370853) (lf 14027448519) (lf 1157564759124410608) (lf 29140078370853)) (node (lf 7315267629) (lf 6510338139) (lf 1474612) (lf 7315267629)) (node (lf 103915996995749) (lf 1117024664621465768) (lf 103915996995749) (lf 103915996995749)))) (node (node (node (lf 1409359877) (lf 9076653869361651925142) (lf 130307497500845) (lf 1409359877)) (node (lf 29138736029701) (lf 4228358193) (lf 8389615675) (lf 29138736029701)) (node (lf 1026919682362613892) (lf 132506252353741) (lf 3195179) (lf 1026919682362613892)) (node (lf 16040468655) (lf 1859683) (lf 16040468655) (lf 16040468655))) (node (node (lf 2617434119) (lf 12685107355) (lf 132507191861423) (lf 2617434119)) (node (lf 30238247673863) (lf 1468229558850871302) (lf 141304224653533) (lf 30238247673863)) (node (lf 127005875314855) (lf 16644833432) (lf 3293515) (lf 127005875314855)) (node (lf 7583703057) (lf 1062975421309026468) (lf 7583703057) (lf 7583703057))) (node (node (lf 2751668233) (lf 8389107741) (lf 9445818464107210014928) (lf 2751668233)) (node (lf 119859250954395) (lf 7315497029) (lf 9445881521099733975230) (lf 119859250954395)) (node (lf 8560118005452542083208) (lf 139103053766813) (lf 85772107743256) (lf 8560118005452542083208)) (node (lf 12148170899) (lf 9076870067985174806694) (lf 12148170899) (lf 12148170899))) (node (node (lf 7674638256168252850316) (lf 4228309039) (lf 1859795) (lf 7674638256168252850316)) (node (lf 55528088969221) (lf 16040714439) (lf 3227907) (lf 55528088969221)) (node (lf 12685025453) (lf 8523604059) (lf 1884262) (lf 12685025453)) (node (lf 846777897163571364) (lf 62129722662957) (lf 846777897163571364) (lf 846777897163571364)))) (node (node (node (lf 4630814725) (lf 101717107974313) (lf 1957999) (lf 4630814725)) (node (lf 86321931657349) (lf 507952) (lf 16980599003) (lf 86321931657349)) (node (lf 56628003282983) (lf 1728659) (lf 3326251) (lf 56628003282983)) (node (lf 16040452239) (lf 1876069) (lf 16040452239) (lf 16040452239))) (node (node (lf 11208302727) (lf 12550824091) (lf 1080995317645164718) (lf 11208302727)) (node (lf 100615582834823) (lf 4698177544) (lf 1153060609606779068) (lf 100615582834823)) (node (lf 819750800968704134) (lf 16846151899) (lf 3178861) (lf 819750800968704134)) (node (lf 132503030833321) (lf 60480052543558) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 92919001391241) (lf 139100906021045) (lf 9445818464106941382832) (lf 92919001391241)) (node (lf 8117414157133615939732) (lf 15906611405) (lf 141304359002361) (lf 8117414157133615939732)) (node (lf 163831125229612) (lf 123709890863261) (lf 125354526933016) (lf 163831125229612)) (node (lf 837769598330101906) (lf 136905372803303) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 10134659219) (lf 8523341871) (lf 17114800375) (lf 10134659219)) (node (lf 10773348923201055662084) (lf 1712209) (lf 3318163) (lf 10773348923201055662084)) (node (lf 15906218149) (lf 123160269373646) (lf 2080894) (lf 15906218149)) (node (lf 846777897163456660) (lf 68726792429645) (lf 846777897163456660) (lf 846777897163456660)))) (node (node (node (lf 13221568645) (lf 136901614297257) (lf 69826572574767) (lf 13221568645)) (node (lf 99516339626117) (lf 6778560517) (lf 16846119099) (lf 99516339626117)) (node (lf 56628540203047) (lf 14161584277) (lf 3178821) (lf 56628540203047)) (node (lf 62125695688745) (lf 55531914428452) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 1122313) (lf 4094124085) (lf 62129789829200) (lf 1122313)) (node (lf 1677901844) (lf 1695949) (lf 69827176546366) (lf 1677901844)) (node (lf 22542538801160) (lf 68725987057755) (lf 3285391) (lf 22542538801160)) (node (lf 1466419) (lf 128108608413863) (lf 1466419) (lf 1466419))) (node (node (lf 112710479126669) (lf 139100905971869) (lf 811059) (lf 112710479126669)) (node (lf 88521223381137) (lf 6376005711) (lf 141304358969569) (lf 88521223381137)) (node (lf 12483674284) (lf 139103053652125) (lf 92369446043676) (lf 12483674284)) (node (lf 32988906012692) (lf 132506789388457) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 14161207443) (lf 8523341879) (lf 17114783927) (lf 14161207443)) (node (lf 125905692598437) (lf 6510223437) (lf 3277077) (lf 125905692598437)) (node (lf 3288719399) (lf 6510329936) (lf 3288719399) (lf 3288719399)) (node (lf 34088551858198) (lf 139104396091621) (lf 34088551858198) (lf 34088551858198))))) (node (node (node (node (lf 1204357) (lf 105015642742935) (lf 132507057627309) (lf 1204357)) (node (lf 29138736029715) (lf 139650796044470) (lf 1153058410315186360) (lf 29138736029715)) (node (lf 125906229436549) (lf 7583965201) (lf 3227943) (lf 125906229436549)) (node (lf 11879702695) (lf 123709890896033) (lf 11879702695) (lf 11879702695))) (node (node (lf 1105927) (lf 4228358203) (lf 132507192058031) (lf 1105927)) (node (lf 30238247673875) (lf 1630279) (lf 68727664771132) (lf 30238247673875)) (node (lf 96218610196615) (lf 2040033) (lf 3195211) (lf 96218610196615)) (node (lf 3288670225) (lf 1062977070778040516) (lf 3288670225) (lf 3288670225))) (node (node (lf 1677795333) (lf 8389107765) (lf 141303419363565) (lf 1677795333)) (node (lf 10268893321) (lf 6241787981) (lf 140204578824383) (lf 10268893321)) (node (lf 6789194545579406164104) (lf 12839366271999406604316) (lf 83572547584016) (lf 6789194545579406164104)) (node (lf 3691405331) (lf 8781695141208057757862) (lf 3691405331) (lf 3691405331))) (node (node (lf 6493974569610265067656) (lf 4228341815) (lf 2056419) (lf 6493974569610265067656)) (node (lf 55528357437477) (lf 14966989007) (lf 1157564759124345056) (lf 55528357437477)) (node (lf 4094009381) (lf 69825498701903) (lf 1490998) (lf 4094009381)) (node (lf 103916265447589) (lf 1941613) (lf 103916265447589) (lf 103916265447589)))) (node (node (node (lf 2483101701) (lf 9076626847213796245654) (lf 1080994217999302828) (lf 2483101701)) (node (lf 10182836931262867980292) (lf 4161241136) (lf 8523833435) (lf 10182836931262867980292)) (node (lf 1026919682631049348) (lf 132506252353681) (lf 3244331) (lf 1026919682631049348)) (node (lf 12819226791) (lf 6913040483) (lf 12819226791) (lf 12819226791))) (node (node (lf 4764917767) (lf 16845873339) (lf 140203773452495) (lf 4764917767)) (node (lf 3691175955) (lf 127007486173319) (lf 141304224653501) (lf 3691175955)) (node (lf 127004935774343) (lf 6376104027) (lf 3342667) (lf 127004935774343)) (node (lf 91882494582086001678942224) (lf 1062977070777794724) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 84122371432583) (lf 68723570745373) (lf 9445818464107210014896) (lf 84122371432583)) (node (lf 119859250946194) (lf 7315628109) (lf 9445881521099197104318) (lf 119859250946194)) (node (lf 8560118009301034123400) (lf 15101305037) (lf 92369177608216) (lf 8560118009301034123400)) (node (lf 12550856883) (lf 132506789404901) (lf 12550856883) (lf 12550856883))) (node (node (lf 7674638256168252850312) (lf 516151) (lf 1859763) (lf 7674638256168252850312)) (node (lf 55528894341157) (lf 13893165199) (lf 3252619) (lf 55528894341157)) (node (lf 15906250925) (lf 8523604047) (lf 1966192) (lf 15906250925)) (node (lf 846777897163571348) (lf 68727060930637) (lf 846777897163571348) (lf 846777897163571348)))) (node (node (node (lf 9463472261) (lf 101717107974297) (lf 69826572574823) (lf 9463472261)) (node (lf 10537345173) (lf 491568) (lf 16980598971) (lf 10537345173)) (node (lf 30239321546759) (lf 1810643) (lf 3211569) (lf 30239321546759)) (node (lf 8781505959783715618958) (lf 59930162274341) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 13355786375) (lf 16845856923) (lf 1144046262788145326) (lf 13355786375)) (node (lf 83573018345606) (lf 5369282568) (lf 1139548160517701820) (lf 83573018345606)) (node (lf 1384489) (lf 16846119067) (lf 3309933) (lf 1384489)) (node (lf 797232803100295312) (lf 60480052543526) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 684626317392527492) (lf 139100906021021) (lf 9445818463007429755056) (lf 684626317392527492)) (node (lf 8117414155484147122316) (lf 15906480269) (lf 141304359002353) (lf 8117414155484147122316)) (node (lf 1433773) (lf 139103322218653) (lf 131951596797976) (lf 1433773)) (node (lf 1482805) (lf 132506789404841) (lf 1482805) (lf 1482805))) (node (node (lf 12013707411) (lf 1040447) (lf 16712130791) (lf 12013707411)) (node (lf 10773348927599370608644) (lf 6510223439) (lf 3326211) (lf 10773348927599370608644)) (node (lf 12684992653) (lf 1843297) (lf 139653412798566) (lf 12684992653)) (node (lf 1499191) (lf 68726792429613) (lf 1499191) (lf 1499191)))) (node (node (node (lf 11074117765) (lf 101716973658265) (lf 13503521126143398363182) (lf 11074117765)) (node (lf 12147990677) (lf 1459221259950268420) (lf 1144052860663316666) (lf 12147990677)) (node (lf 10846928735012546469894) (lf 1810629) (lf 3293509) (lf 10846928735012546469894)) (node (lf 7583703087) (lf 59380406452260) (lf 7583703087) (lf 7583703087))) (node (node (lf 22541666164743) (lf 4094124061) (lf 62129789829168) (lf 22541666164743)) (node (lf 13745371906056) (lf 1794253) (lf 69827176415294) (lf 13745371906056)) (node (lf 26391030841352) (lf 53332555816989) (lf 3342703) (lf 26391030841352)) (node (lf 3691421747) (lf 127008828350631) (lf 3691421747) (lf 3691421747))) (node (node (lf 918828892453707908) (lf 139100905906333) (lf 2056439) (lf 918828892453707908)) (node (lf 123705863938193) (lf 7449747535) (lf 141304358904033) (lf 123705863938193)) (node (lf 1417261) (lf 9298167940976811278492) (lf 98966515908636) (lf 1417261)) (node (lf 29140413874196) (lf 136904835899561) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 12013756563) (lf 8523341871) (lf 16577781943) (lf 12013756563)) (node (lf 99517145063557) (lf 7583965261) (lf 3178789) (lf 99517145063557)) (node (lf 4228259887) (lf 6510313552) (lf 4228259887) (lf 4228259887)) (node (lf 30239925518358) (lf 132507057823949) (lf 30239925518358) (lf 30239925518358))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8422bcc26f0525 0x832104c20908ca 0x3fc0fa42118392 0x122c25f457b813a) (w 0x15fe1b5827d0afb 0x1606232846f0789 0x33a2c1c4170979 0x8b606980d9045a)) (q (w 0x12c22c2c1bf03f9 0x122c25345878926 0x162e26a85868b13 0x149a2c6c45f0961) (w 0x124c25a45278a8a 0x164624984b28b1f 0x163a2c9c271097d 0x3e40ae459589b2))) (q (q (w 0x157e04d855e8b2f 0x15d22ccc1bf03bd 0xff425c459b88ea 0x144c299852c8b3b) (w 0x7ba2cfc1550576 0x168e04985a1839a 0x14522d2c0930015 0x83228ac15509f2)) (q (w 0x97425a45a788fa 0x16ae13282948b53 0x5722afc0970abd 0x11fc1e545ad82d6) (w 0xa040ae45af825a 0x15561f485548b63 0x16ce23a84d5090d 0x12fa2dac221090d)))) (q (q (q (w 0x125419c45b7891e 0x144e28981548b73 0x16520afc15f09ea 0x6fc0ee44f586a2) (w 0x16ee07581e08b2b 0x129a2d2c0a10b49 0x114427345bd868a 0x66414b45bf8826)) (q (w 0x170e24484a68b83 0x7ea2e2c2710529 0xc0c1be45c784e2 0xaec293853a8b93) (w 0x14ee13b82948a4f 0x6fc0fd45cb8352 0x173e24984c88b9b 0xc287854109d9))) (q (q (w 0x12bc19181f48ba3 0x12be08083a90756 0x174e12a825b02b9 0x7c22eac3e70949) (w 0xfa422145d78b2e 0x176e0df81da8bb3 0x110a2eec1c903e1 0x72c0ae45df8352)) (q (w 0x178e11d81ee8bc3 0x95e12b825f02b9 0x13da2f2c36b06f9 0x73404044f789f2) (w 0x13e60e784728103 0x572048c0910b41 0x9c42e645a1839e 0x17a6181837e8bcf))))) (q (q (q (q (w 0x5be22a816f0899 0x126c0c782030509 0xac417584c909a2 0xef423b803b090e) (w 0x126c0ae444d8782 0x17b612382968bd7 0x51409a82190aca 0x15922f7c4550332)) (q (w 0x159c09a82210bce 0x6a409f45e78222 0x158c2f9c04d0be3 0x17bc2b785e7025a) (w 0xc0c15b45e78222 0x158c2b7804d0bdf 0x179c0c3812908aa 0xa9c2ba82b105ca))) (q (q (w 0x179e1de83c10076 0x15422fac04d056d 0x302226c44d0bce 0x113424345e78146) (w 0xa226c3bd08ee 0xad2276c4ef09da 0x28c05e44ef809a 0xb3616684a28bef)) (q (w 0x8322aec04d0ab9 0x7b22fcc1310b42 0x8cc23945fb8392 0x4c40ae85f9039e) (w 0x17f60e6800a8bf3 0x5722bdc1ef0af6 0x17440aa45ff8252 0x180610c85dc8ba3)))) (q (q (q (w 0x552182c30506fd 0x11740fd450f8a1e 0x14a629482ba8c07 0x94e12c825302b9) (w 0x17f22bdc2210af6 0x17f60fa81ef01fe 0x175e235822f0bad 0x57409a849709f1)) (q (w 0x11540b78187028a 0x13e601181ee82df 0x752302c17103dd 0x8642fd407f80fe) (w 0x13402485488c0f 0x182610c82108a93 0x802305c40b0751 0x116c25f460d8156))) (q (q (w 0x15ec09a460f8b8e 0x184605680c08af7 0x132a309c0830179 0x17cc2b746158926) (w 0xb9422a86178ac6 0xec08882b10c33 0x4a42a883bd0782 0x234061461b830e)) (q (w 0x187e02380c28c3b 0xac2147c277051d 0x15d2310c45505ca 0xbac18185cf0bca) (w 0x11dc1e0803b0562 0x1794310856e8bcb 0x121c1e0803b028a 0xa3a0a2c3bd08ee)))))) (q (q (q (q (q (w 0x11a418b84b50476 0x17cc0cc856f02de 0xac42ba82e50c32 0x4d410186150ac6) (w 0xec088861b028a 0x121c2a883bf0782 0x15ba0a2c3bd08ee 0x514270836b0b92)) (q (w 0x5bc26a857482df 0x740054145828a 0x54423881cd064a 0x17f407c816d03e2) (w 0xc54005401d8b4a 0x16940f8847301fe 0x15ec1af801d0bc2 0x175c15882bd0582))) (q (q (w 0x4b409482210bfa 0x16941df83bd08ee 0x1214268401d8076 0x5141e08477093e) (w 0xec15882eb0582 0x5be15183aa82a3 0x5bc20984510c2d 0x54423983150016)) (q (w 0x44423b81e303ce 0x15441df83c1077a 0x55c1bb8145003a 0xaf40c3818f02b6) (w 0x54601d82b105ca 0x134c005816f0b7d 0xddc0f8846b039a 0xbac17282bd0b4a)))) (q (q (q (w 0x16fa0f1c4870562 0xc54101c00b020e 0xb9415e847309a6 0x79424382b105d6) (w 0x63c0c3815103c6 0xefc0a2837702ae 0x11dc01d83bd0782 0x127c26d861683c7)) (q (w 0x11dc0a8848703c6 0x742a883bd0222 0xb040ad8377028a 0x18620a8c03b0562) (w 0xf041de8111090a 0x78e2a8803b0562 0x11ac0e684d30405 0x78c24381ef03ea))) (q (q (w 0x16941e083bd08ee 0x55c1bb8145003a 0xaf40a88187031e 0xec15882eb05ca) (w 0x61e02680c082a3 0x41c20985c108a1 0x11cc27383150016 0x574117822909a6)) (q (w 0xac415e82e505d6 0x121c0f781710476 0x4d410c81c90c02 0x11dc2d2801d02a2) (w 0xf041de803b06ee 0x98a00ec145077e 0x4f20a8c179045e 0xec15841e381d6))))) (q (q (q (q (w 0x5142bf857283cb 0x57c2f542038ace 0x185c15d81290a5a 0x12242538341067a) (w 0x994136826709a6 0x44423b84db0b9a 0xb6412385510782 0x80c0f2857505d6)) (q (w 0x57e0a285730ace 0x30a101c0870179 0x5142b9435f8116 0x15fe0d482968af7) (w 0x127a2dfc04d0185 0x17e410681590986 0x17dc261c46b08d2 0xb041df8477090a))) (q (q (w 0x15440a2815f03ca 0x35c03280d48b83 0x8dc11781b70aba 0x136c228849f02b2) (w 0xcec1f380c10c2e 0x28c24484a7094a 0x12142614065848e 0xb942e0808300ca)) (q (w 0x44423b81e50582 0x5141df83c1077a 0x15440af8131025a 0x99414940658af6) (w 0xddc27384d301ab 0x6642ea845082bf 0x15d42458247052e 0xb941bb814509ce)))) (q (q (q (w 0x6de2bd83bd0782 0x1920f2c04d03c5 0x136c0af84890b7a 0x5141e08477036e) (w 0x1962bd824705d6 0x57e18a81d108e5 0x7600e80650ac9 0x51400e844d0ae5)) (q (w 0x76195803b0562 0xa52032c4e108a9 0x9bc2e6414584de 0x8dc11a8472836f) (w 0xefe0d38296846f 0x98a226c2eb0561 0xc9c2b4448982e2 0x121a2aec01d0987))) (q (q (w 0x13409f457b8432 0x170616883a88b7b 0x17560ab81590511 0x11dc1e883910791) (w 0x1c00280b68baf 0x7340e480b8816f 0x434085817103de 0x10c40ae40b9816e)) (q (w 0x72427c8606821b 0x17861c783b689f3 0x179601c803b041d 0xf122f5c2ed086d) (w 0x122c25d45f38722 0x17e615383cc8977 0x7c40f782290911 0x17f604d81ee8913))))))) (q (q (q (q (q (q (w 0x12ca30bc3510969 0x6242d6461987fa 0x186e01b83c88b5b 0x7b2310c4170975) (w 0x13dc001462388de 0x189624584a289ef 0x83a313c04b0571 0x8a414446298266)) (q (w 0x16c614185b08513 0x82a315c10703e1 0xa0c265862d8322 0x83a317c47d0926) (w 0x18c60e48211031e 0x18ce22f849702ba 0xa2610886310511 0x10fa302c60503e1))) (q (q (w 0xc1c2214631882e 0x18de00f80d88c6b 0x18e60e4828903dd 0x18be0e4862f0ba5) (w 0x12f231dc3910785 0x117c268463d8916 0x11e430444cf899e 0x1fe11a807e89a3)) (q (w 0x54211ac4790af5 0x86427c41518956 0x13ce27980028957 0xa275c4eb0005) (w 0x142c0aa400389e2 0x13e6286815489e3 0xaea0aac51102a9 0x14ac15d450b8a4a)))) (q (q (q (w 0x144629682ba8a1b 0x14e215dc52f0575 0x150c27845258a86 0x142e2a1850a89e3) (w 0x13e2275c54509d5 0x150427d44f98a8a 0x141e2a0850689f7 0xa291c5410a45)) (q (w 0x14f40aa40038a7a 0x143629e850c82ab 0x13ca28fc5330a3d 0x14cc28844f38a66) (w 0x140e28d85028a23 0x7060e181c10ba1 0x4b40e1c47f0791 0x14ae0bc84b48a37))) (q (q (w 0x6240dd452d881e 0x181413181ee8377 0x7c2297c46b0936 0x16c42d34533839a) (w 0x14f613b82928a73 0xa122a0c245052d 0x124c2e784cd0326 0x151607f81f08a87)) (q (w 0x2a296c52d0961 0x12e22bdc0b50166 0xc0c15c45a786b6 0x45408d85d08c13) (w 0x18fe24984cc822b 0x16da320c0a709d9 0xfac21e45b786c6 0x190e1b2837a87d7))))) (q (q (q (q (w 0x7e606081f9027d 0xfee288853707f5 0x14de022803f09ed 0x13dc0e280a703f9) (w 0x39c08b81130a2a 0x44e0a0813f01da 0x71e05381c703f9 0x44e0e385370225)) (q (w 0x12d229bc36306f5 0x55428c4645892e 0xc27e415584a2 0x94619f85368007) (w 0xa9227ec0ab0181 0x15d228cc2d1004a 0xb5425a45378a76 0x13f602684fc85ab))) (q (q (w 0x110a323c08509e5 0xc0c15c8141072e 0x116c0fd4397809a 0x192e05480c08c93) (w 0x7f2056c0ad0c81 0x8415246418156 0x27c06c832505a6 0x123624684a68043)) (q (w 0xe5e2b581a9072d 0x19360bf81810979 0x193e0bf81810981 0x7d40f981c90449) (w 0x142c29a83f8844b 0x5f4324864c87f3 0x4c1cf450b82fe 0x5fc0be82008a6b)))) (q (q (q (w 0x1236120848c8c93 0x23a156c2ad09dd 0xbc1dc40038006 0x6040be85e08ca3) (w 0x194e1c7839a8bc3 0x195617082e30769 0x30c060807309ed 0x194209dc13b01da)) (q (w 0xe3c1cc44f7805a 0x14d607685348ca3 0xe7a32bc2f70a51 0x12d21cfc2cb059e) (w 0x12fa32cc1f308d6 0xe6232dc26b0922 0xe3c27b465d859e 0x197e11d829289ef))) (q (q (w 0xa330c26b0525 0x94005466380e6 0x90413482928ccb 0x19a601f86108ccf) (w 0x502335c0110279 0x124425e466d809a 0x7fe05581fe8cdf 0x19c612d84050b21)) (q (w 0x107a339c4d70b1d 0x2ec196453f8a7e 0x904330467586ee 0x66c0d085128cc3) (w 0x19e613a82948cef 0x19ee21381310789 0xde602683790571 0xa5233ec04d0571)))))) (q (q (q (q (q (w 0xfd4251467f84da 0xa540cd81a10b3e 0x9c4245836706c6 0x2ac05e448d891a) (w 0x1a0e14e82b48d03 0xdea342c1190279 0x46410042dd85ba 0x17ec255810a8d0f)) (q (w 0x109c1e544ab8432 0xa242ea84aa8d13 0x934253428989a2 0xde424644d1868a) (w 0x19a409d813c86f3 0x66c33f41138226 0xd9c1b185288277 0xbdc2db8528891b))) (q (q (w 0x2b433fc48d06fa 0x9c4100829d0536 0x1a3617e82b88d17 0x44c15d468b8d16) (w 0x9c41b383630d16 0x302089c2710c1e 0xa7414d867f015a 0x148c156436384e2)) (q (w 0x4643468367091a 0x45e089811706c6 0x66422a84150981 0x122c26842ad852a) (w 0x164626a85908a47 0xd86181836106f9 0xa5a307c24d0525 0x64409a467f8496)))) (q (q (q (w 0x15fa345c3c90786 0x9bc343468d8476 0xb542c846878156 0xcce199849e85ab) (w 0x1a3e20183590b0d 0x136c11a84fd0acd 0x17642b944fd8cea 0x7e42b3469189aa)) (q (w 0x6a414a8691046a 0x19d427e856f0606 0x17620fcc56b009a 0x15cc27ec3030352) (w 0x176626d84d50ade 0x170e1a2824d0b85 0x180430280b90a71 0x11ca348c2190392))) (q (q (w 0x27c18d85610b86 0x7242b984750d22 0xc6e33a81370176 0xc6c2e1c6870acd) (w 0x19d41ea856d0726 0x18bc255431b83f2 0xc6c33885c30432 0x176409b83d50ada)) (q (w 0x7e633a856b03f2 0x8ec27e858f0ae5 0x6a42f4833b052e 0x19d42ec81f90ade) (w 0x2e430041f98ad6 0xa242688561013e 0x86423c85750916 0x27c12981ee8173))))) (q (q (q (q (w 0x4dc05d80b88637 0x164a05cc1f90cea 0x159c1b1848b06f2 0x15d42b5804d0172) (w 0xbd415640b983f2 0x15ac026811706fa 0x138411a856704e2 0x15d433a80b90ae6)) (q (w 0x179c14440b983f2 0x11e40fc804d026e 0x45e2b386750432 0x15b408b81190225) (w 0x13433a80b907aa 0x2e60fc85750ad6 0x15d405c85cb0add 0xba421b40b983f2))) (q (q (w 0x45e32482948227 0xe620fcc5e10529 0x7f2144c29b07ea 0xa92156c0ab04de) (w 0xda41be436385a2 0xdf2255c2f706f3 0xb741bf44d18caa 0x9b408e81fa85bb)) (q (w 0xb7c16d83b489fb 0x9cc0fc42db89a2 0xf0c2ae83c483f3 0x91c25244d188ea) (w 0x113601c844c8abb 0xc92067c079019d 0x5c02f4593874a 0xa4a00bc06d00de)))) (q (q (q (w 0x28c104406d84e2 0xa1c0ad828a80df 0xa2e23e8614850f 0x18a22e1c3fd0961) (w 0xd430d45d988fe 0xe661f383988bcf 0xaa620c82a90769 0x100620081050751)) (q (w 0xf1220cc3d5090d 0x121a30dc3c3003a 0xe441d3462987b6 0x64c316464987a2) (w 0x18a627086288c5b 0x11dc1e883910c35 0x11dc1e884868cab 0xff42c686288ce3))) (q (q (w 0x19d623a863e8c53 0x11ca343c3410bd1 0x73433246918722 0x2f2332c1f503de) (w 0x199419246938116 0xc3e187838a8ccb 0x1a5610f810103e9 0x132623d84230991)) (q (w 0x19d2320c1bf0c81 0x69c14a467589aa 0x1a5e13e8640834f 0xe2a34cc1e70751) (w 0x126419c438b86a6 0x5e4208433986e2 0x124c12e86188823 0x1a76216844e8d37)))))))) (q (q (q (q (q (q (q (w 0x53234fc2450525 0x135c25846a1825a 0x121a351c49307fa 0x4b410746a589c2) (w 0x1aa61ea86a48d4f 0x7ba355c5070245 0x4042ee46ad842a 0xc8c1d546af842a)) (q (w 0x1ac612382928647 0x1761aa805d01a5 0x53a069c18d086d 0x82a1aac1290362) (w 0x11ec1e146b388fe 0x108c23d83ca8d6b 0x1ae601281088d6f 0x119c1d483a702e2))) (q (q (w 0x13841fe859d0962 0xc5404980808d77 0xa2e2d8828a8d7b 0x12c40bc822902b9) (w 0x7040ee46bf896a 0x103620683ac8383 0x1512147c1a9051d 0x17dc10745458142)) (q (w 0x8ec29e45f788fa 0x3fc00c814c8d83 0x17ce09885f28033 0xa4a1cdc3e70735) (w 0x11ec30a45e38bc6 0x8ec25b46c38846 0x110c14b833b07ce 0x6b60d6830906fe)))) (q (q (q (w 0x121a184c4db090d 0xdfa26ec47509ba 0x4a434446c5868a 0x1b1e17682b08d13) (w 0x108c26846c9878a 0x1b3623483248d97 0x10622f9c47f0be5 0xf54365441989b6)) (q (w 0x115c17484388d97 0x135c3614439889e 0x106623d841888af 0x1a4230dc4770c35) (w 0x138431446c388ee 0x1a6e26b869a8c53 0x1721aac3d706a9 0xf5c344405d81be))) (q (q (w 0x14be249852e8d13 0xf2a16ac49305a9 0xb521e3c3c708c2 0xf6c35d42d589aa) (w 0x118604486468797 0x12e432c84690b25 0x27c12e835b096a 0x11a428c83248b27)) (q (w 0x9742d486590972 0x4f228cc35b013e 0xc3a2d4c11b007e 0x874243430f89be) (w 0xf84352464788f2 0x1aee1f086468cb3 0x6040bf8603076d 0x124c23e84728c07))))) (q (q (q (q (w 0x101412d84b88d9f 0x144095814c8da3 0x1b5615283248da7 0x12a236bc36b0ae9) (w 0xdea1a2c3e9068a 0xf32254c33b0dae 0x1ab2086c47b021a 0xb1c1bd46ad8392)) (q (w 0xbdc2cf46d986fa 0x1b6e195855085ef 0x138435d46dd8ae2 0x13cc28481208d77) (w 0x1b7e28685308a13 0x158a370c581041d 0x47a371c56b01d6 0x110208fc50f0a0e))) (q (q (w 0x6c0a446e58606 0x17fc1e3401b829e 0x1b9e10a85fa878f 0x168220fc181083d) (w 0x11e4104820d024a 0x85c315420d843a 0x16c426940998132 0x1a9e23f86a68b43)) (q (w 0xac22c1c48b0b05 0xf3c1e246e9806e 0xf1401d83c28dd7 0x46608c860c8ddb) (w 0x132a1f8c3f10b3d 0xa8c1d6460d88f6 0x1bc60e4820a8ddf 0x84a379c01101e5)))) (q (q (q (w 0x1ba37ac2650146 0x76414b406f84ca 0x1bde0d4866c83b3 0xe7237cc48b0949) (w 0x14f2076c0ed053a 0x6840a0439d848e 0x19741bf40e781ce 0x145a32ec2fd0536)) (q (w 0x6bc023804109d6 0x19be135866e8df7 0xa4237ec41d0a1d 0xcec2f446ff834a) (w 0x1c0e27c85048e03 0xfbc25182c70879 0x4863818120887b 0x1c0e13a826b0a25))) (q (q (w 0x167a22cc459076d 0x4e40ed42df85be 0x52a09cc2910b9a 0xfdc2524705821e) (w 0x5040be812287ef 0x11f42bb413d827a 0x782383c20f08fe 0xfda077c24301de)) (q (w 0x1aac28743f78496 0x19ae006866a8d57 0x1c2600680110281 0x12fa282c5050279) (w 0x1ad2248c491044e 0x12fe1e784230722 0x143a35ac47d0425 0x143a0cec1a3033a)))))) (q (q (q (q (q (w 0x18320d1c26904e6 0x108c375460d8846 0xe9a375c47b0722 0x9b4289470b88ce) (w 0x76e22d81da8e1b 0x116e11e82430a25 0x163a387c2410525 0x167a388c4d904ae)) (q (w 0x6d40ae471384d2 0xce416147158362 0x1b9e08086e68673 0x12d20b8c1710971) (w 0x74435347178ba6 0x1c660e486a683a3 0x9b6136819f0529 0xa4625e841f0521))) (q (q (w 0x1c2a20fc41d087d 0x170c1ee870b87fa 0xace16382b28e37 0xb1e1ec86c90791) (w 0x6a38ec5eb0789 0x163a38fc3e10362 0x1ba40a7458f89aa 0xbb40ae81b50e43)) (q (w 0x160428d81930bd6 0x73c237820907b2 0x182a391c479041e 0x109c1e240fd81fa) (w 0x11d426a85b48e4b 0x7d40e585968e4f 0x1ca6129859783de 0xb1a1f7c3ef07e1)))) (q (q (q (w 0xa428443f18bce 0xdc41b982c28a13 0x107e0cf841e86e7 0xb1a2f3c42f0561) (w 0x13142c0472b825a 0x1cb609686a70412 0x1cb22f2c5e50015 0x13b40d1472d87b2)) (q (w 0x11e623c872a8e5f 0x121a395c0b3041d 0x11dc16343df87be 0x77c12180f4858f) (w 0x99c38640f583ba 0x121e1ab871084cf 0x18fa386c2570969 0xbc624984cb05e2))) (q (q (w 0x17ca363c6c70d15 0x1c741e44711831a 0x1cc6202815c8e3b 0x1cce202816d089d) (w 0xa2a370c47f0dc1 0x95c12f842b8856 0x1116222828a84bf 0x111239ac0050211)) (q (w 0x10c41454445880a 0x10d621a86148e6f 0x1c4034818b0371 0x10241ae84b08e73) (w 0xfee16483fa8e77 0x182a21ac2f10869 0x116a0b8c40b02e2 0x10c09f473d833e))))) (q (q (q (q (w 0x2660e480988087 0x1b4a38cc2150e31 0x11fc33d46d38436 0x168623e85a08cf7) (w 0x97a396c21d0e59 0x112c222425f89ae 0x47608e8602888b 0xd8a048c25d0121)) (q (w 0xc941d28665000a 0x7bc23584b708e2 0x97404f81f506b6 0x112e2c98518874b) (w 0x1102235c4770d51 0x125c39843fb87f6 0x146612b84b50972 0x1342074c0e903bd))) (q (q (w 0x77e1c883d1085e 0x13460d2819f0a29 0x12ca2c9c5d30b2d 0x108c2d884050e66) (w 0x180e24984d708ae 0x19162e9864502b9 0x109c1aa86e9078d 0x119c25a435582b6)) (q (w 0x78407881c0878f 0x105422040ef81de 0x6a4332c30301e3 0x14ac2c346a98caa) (w 0x8f433b452b8926 0x1cc6098815c8b0f 0x1cce149873d0529 0x1cf620482a10759)))) (q (q (q (w 0x1c8a39fc3d90c8d 0x1c8e096821d0e5a 0xf6423c80390a35 0x1cb60c4815c88f3) (w 0xd2c3a0c3590585 0x2f437a82928e87 0x1c0a37ac1dd037a 0x91437a4745834a)) (q (w 0xe44081816e8deb 0x121c29587368e8f 0x144a243c35109b2 0xa5a3a4c23f0492) (w 0xa5a3a2c2930e8a 0x78612181e102c2 0x502386c35b0e19 0xa8416141d983b2))) (q (q (w 0x13ae27585048e97 0x14161ec87230c8d 0x19da391c2990731 0x1d3614b829304d6) (w 0xd6c29587370e19 0x10bc3a547378926 0xaf415f83748e9f 0x11041f986fc86eb)) (q (w 0x14a40ce82ff0886 0xdf41288656833b 0x6a42a042518db2 0xfce1a1859e85ff) (w 0x74610d80b303a1 0x14fa0ddc5d50375 0x32c11c44418a2a 0x14fe18984728197))))))) (q (q (q (q (q (q (w 0x114a32bc1cf0d9d 0x1016173840502da 0x11cc192807703a9 0x1c6c24a874a80ef) (w 0x12542e146cf8b86 0x1924212831f0e96 0xeba37ec3fd0caa 0x10142e7471b863e)) (q (w 0x1016214847d0516 0x19121b8c3710991 0x10a61a886d10856 0x3f438a869d02b9) (w 0xf741fe8467092e 0x1ba400287048857 0x119c34c44c98562 0x170c314859d0796))) (q (q (w 0x191234cc3db07fa 0xd0c1bf46458da2 0xa5234ec2fd0687 0x114a368c2750336) (w 0x8ec2bc47058332 0xa4c0d282668ea3 0xc041a14753852e 0xd2636f83488687)) (q (w 0x1872027c04f0191 0x68414b46df808a 0xebc1c883e48eab 0xa641f380e3075a) (w 0x12c31384430282 0x1204196404b8356 0x1d221f2c377075f 0x189e288875304da)))) (q (q (q (w 0x1b237ac08b0de9 0x11843a447538476 0x1a0e02386828eaf 0x54c0cf83fb083d) (w 0xfee0d4814482a7 0x107e230861f09e5 0x1bc2230c15b0c89 0x187e096821508fe)) (q (w 0x52a377c1070ddd 0x1d24149414b831a 0x18ae050862a8de3 0xe840ba8445081d) (w 0x18bc303859105aa 0x109431d440f846a 0x181e13b84c0888b 0x43a31dc4e10df9))) (q (q (w 0x1bf60a781470742 0x1d2600d8057029d 0x1cc61c887310799 0xd9e1b3841b0981) (w 0x1306060800d0179 0x13a233fc1a10cfd 0x13a625c84b70926 0xee25f803b0dd5)) (q (w 0x304014802b0771 0xa42e843b989ee 0x80426080c1038a 0xa60e3811703fa) (w 0xfaa025c3070095 0x157c0f741178602 0x7160eb823b049a 0x1a82100c3d10755))))) (q (q (q (q (w 0x2a180c21d07b2 0x4b40a686d300a6 0x1142183c1d10436 0x18142b243eb8826) (w 0x121435984a90b62 0x114605c85628827 0x104c39f85510aca 0xa94192801d00f6)) (q (w 0xaf400382ed0caa 0x1f403a80390562 0x135421a401d8656 0xb2c159407d88ea) (w 0x124c26b8618854b 0x104e18186c48567 0xa540d280ab0051 0x64421b443584e2))) (q (q (w 0x10421e1c3c90786 0x1bbc11283ab079e 0xe4435782a3020e 0x79c0a883ac844b) (w 0x1af418a823682a3 0x12a624c853e8547 0x14541f7824f0949 0xbf41a0837e849f)) (q (w 0x5ac0ba843889ef 0x6a4372417582ae 0x1456026835e8873 0xf6c1ffc3ff074d) (w 0x157e02686848a7f 0x192e27680410c95 0x1a16020802d0181 0x5960b48165052d)))) (q (q (q (w 0x70a0b4c0410c21 0x38c33646118722 0xa7e162829e8d43 0x18a100c3910401) (w 0x9bc0d34195832a 0xc2c18682c2858b 0xfbc1a384a28d8b 0x14c413f8279049e)) (q (w 0x93e24582bb0a1a 0xfb431881610ca5 0x18f406d84ba84f3 0x656179819484ff) (w 0xd1e023804109d9 0xee25f803b0561 0x12d213ec27d0c79 0x181a1f6c4b7088e))) (q (q (w 0x135c34743ef86d6 0x12ee1b2859e8947 0x94225fc1630529 0xd1c0604251891a) (w 0xa540b18028891b 0x64c2e7450d8526 0x133624984cd0d7e 0x1742298c193086d)) (q (w 0x173e1c785e10772 0x3f61c883d301f9 0x1746114816d0e59 0x8541ec80190c01) (w 0x158200cc0ff025a 0x155a045c5510116 0x15422f0c54f0096 0xb941f546018652)))))) (q (q (q (q (q (w 0x6c43448355057a 0xf8430d846f0636 0x1cba1aac4770442 0x6841f5c0a50152) (w 0x18c614982970182 0x7240f782050101 0x1a3e0c982128103 0x17ce23f81310be6)) (q (w 0x24364c6c90385 0x202369c47f0722 0x8dc11786d30126 0xe4423f831508e6) (w 0x24c0f940818392 0x57408283a902f2 0x2040e483910262 0xea40bc81f28103))) (q (q (w 0x20436446d3820a 0x2061c8847f0012 0xc4c3a583ff0585 0xe4109823308e6) (w 0x5740e483c10562 0x11fc1c8867b0802 0x41c00543c1884a 0x2a33dc13307ff)) (q (w 0x4cc33d816f82de 0x2041e083c90cf7 0x5ba1e0c47f0722 0xf120b7c00b020e) (w 0x11fc04083910cf6 0x1b4c18e83aa8cf7 0x131c2d88473020a 0xe42f982130bd6)))) (q (q (q (w 0xe440b781330386 0x19ec23f80810392 0x151a040c67b0782 0x1524060416f8bc2) (w 0x85c39585e48387 0x154218ec1c90132 0x15ba1d5c56309de 0x1ce21e0c081079e)) (q (w 0x59c3a2454980be 0x10fc07b81850842 0x147c1f385250a06 0xa7c1d6851d0a42) (w 0x17d4071801505f2 0x6a414c85bd0cda 0xe542b185510756 0xf4c0eb83910762))) (q (q (w 0xef423f831d054e 0x7ca07bc3c10102 0x1a3a0c2c10504b6 0x11fc0ae87310262) (w 0x332098c0f70392 0x4c408281f304b2 0x72435e82a3066e 0xe4423f815f0126)) (q (w 0x153c1df8546819b 0x18b439842a38386 0x181417cc22f02ba 0x24c07b81c90b46) (w 0xc761c8847f02be 0x153c2ab828f0ab5 0xe2c17a867c851f 0xc9414c832d01be))))) (q (q (q (q (w 0x127c19984e5066a 0x8bc049831504c6 0xcde39e82c2866b 0xcd42b1438b892a) (w 0x434219828f0716 0x3dc10283cd02ba 0x33405180b30546 0x2041e783d107a6)) (q (w 0xe4423f815f045e 0xce219ac31d03ce 0x44c17480e1070e 0x54403580670542) (w 0x55c12c816d02ee 0x1e40af8315066a 0xf340ca800700b2 0xe4423f831d040a))) (q (q (w 0x2cc151800901ee 0xf3c1e980cd0146 0xe0c2a440678102 0xcb41c2834f06a6) (w 0x7cc1d18105064a 0xf3c0e482a300ce 0x164051831507a2 0x241e980cd0166)) (q (w 0x19e04980070102 0x17c39c81c302dd 0xe141a783530706 0xe8c0828325065a) (w 0x724033823b03e6 0x28c18a83d1079e 0xf4c06680b300b2 0x24c00380810012)))) (q (q (q (w 0x17e24d810c80b3 0x19e24f82c1086d 0xf3403384990e9d 0x544377800b0266) (w 0x4140f9825902f2 0xe4423f815702b2 0x3dc04083cf0392 0x1342b1406780b2)) (q (w 0x7cc11d828f0182 0xccc05183250746 0x72423983d30262 0x2041e7847f0722) (w 0x5c0e1860080d7 0xc94196838506a6 0xaf417983a30146 0x10dc08981f30426))) (q (q (w 0x56c11782330372 0xf441e6805f00d6 0x3dc04083cf07a6 0x11fc1c881c908e6) (w 0x8bc1ff81f280bf 0x17c1dd81330e62 0x16407b808100ce 0x11fc1c881c908e6)) (q (w 0xd64192405f842e 0x574219874b0586 0x125424b81850e62 0x72423980f700be) (w 0x7ba02fc47f0722 0x11cc02f860505f2 0x3dc0e4839108fe 0x33c02e82a280bf))))))))) (q (q (q (q (q (q (q (q (w 0x28c1318411065a 0x79c1d683370476 0x12da02ec3130e96 0x18f42b9406786b2) (w 0xb0c033806b84ee 0x1740f983a10aea 0x10c43168433042e 0x1cc4098815d082a)) (q (w 0xf440e4839108fe 0x3dc04083cf07a6 0x17602f831308d2 0x15bc14b81a90ac5) (w 0x17e07181f30476 0x15442b786f70ac5 0xf3c1e981c900be 0x17c42b7405f8102))) (q (q (w 0x41420640678ac6 0x1ad405a805e80f3 0x4cc1e684370b62 0x2041e781c908fe) (w 0x1740ad82bd01ee 0x3361c882a100f2 0x334005809900bd 0x7a4065405f80b2)) (q (w 0x10dc24d85b10416 0x4cc0e4847f02b6 0x2f4035855a8197 0x28c31681eb0e7a) (w 0x32c086813102ba 0x2c09983cd082a 0x20c050809b013e 0xf3c0e4847f00be)))) (q (q (q (w 0xaf402c80f70102 0xe441508079057e 0xb0c254853080bf 0x141c091806680d7) (w 0x15bc0ce804d02a6 0x19bc25e848f0ac6 0x10bc033c5750c7a 0x7dc132806b05b2)) (q (w 0xf4c0e483b1072a 0x1054013805f079e 0xe4423f8133079a 0x19a035c08101ee) (w 0x10dc16c857504ee 0x184c02e4067882a 0x7dc033815702b6 0xf4c1e783b1072a))) (q (q (w 0x3dc1c883cd004e 0x1ac10980a30102 0x19e0e4847f0266 0x1ae21784a90585) (w 0xf3403580670aa1 0x72402f80f70266 0x1762033c47f0722 0x7240338217016a)) (q (w 0x102c12a805c80cf 0x41c377822503e6 0x19c00580a10132 0xf440e4839100be) (w 0x18e202cc0590102 0x1760e486050a72 0x192202fc74b074d 0x16b2033c2d705a6))))) (q (q (q (q (w 0xb3c2934079839e 0x122c2c484a50522 0xb8c24584a7065e 0xc3a040c63d0afa) (w 0xcf417b40b581be 0x32e36c837b06fa 0x3361ab84d90999 0x1d1a067c38d0bf1)) (q (w 0xf3c22240f787a6 0x44e26b8428821b 0x103a091c4d70809 0x134318413189aa) (w 0x12e09b804a8267 0x1c4034818b00c5 0x137c24c837080c7 0xa6125802880e3))) (q (q (w 0x11fc34482150e51 0xb0c157810c82a3 0x43623b83910a7e 0x54e15b829f0569) (w 0xd120acc2b10d15 0x77c01d416d849a 0x15e405580288077 0x5be24e82388053)) (q (w 0x26604c857b0421 0x1b641be816305bd 0xfbc32785b70cb6 0x58e13b82950a7a) (w 0x1d0208cc1190ad9 0xb2c16641778662 0xe335800282f3 0x6161c883cf0801)))) (q (q (q (w 0x62e311832303e9 0x15920cac27b0a11 0xcc104419d8a5e 0x116c3a64035806a) (w 0x15d20dcc4f30da2 0x1642b286cb073a 0x158a0e1c5730722 0x79e2b781cf8d52)) (q (w 0x79c0f4c4790a09 0x70e0e181e78722 0x70c31d81e70acd 0x7a20e1c4c30ace) (w 0x13140f3c20b08de 0x191c096821d08ee 0x11dc0f341e987b2 0x15ba0f3c12d043a))) (q (q (w 0xc9c0cc85690dca 0x8a42cb41eb882a 0x1d42ea815d021e 0x5240a780330016) (w 0x1a9c09681eb0036 0x64c2f5851b08de 0xf640e181e903ce 0x1a40dd41e9843a)) (q (w 0x31c2f2814f003e 0x4b418381d1018a 0x6642d581e6803f 0x24419384e680d3) (w 0x139a00bc21d002e 0x5c1c480e10122 0x1d2400585d5021e 0x7c034801b0292)))))) (q (q (q (q (q (w 0x191c096821d08ee 0xbbc17282bd03ce 0x5e01c83d90562 0xc040a481b300ad) (w 0x6e096821d07b2 0x15ba00fc0c10aa5 0x53c01e801f0bde 0x2c0e8801b02d6)) (q (w 0xa9c1ec812d043a 0x2dc07d83068037 0x5c2d084dd0036 0x113401c84670146) (w 0x16bc1e286e10b02 0x11dc10e812d03d2 0x5e2b383d90386 0x6e0e183970add))) (q (q (w 0x1b6a00fc0b90ac9 0x15a400b85630036 0x1d42f24017864e 0x11242e885af0d5a) (w 0x6e38c861f0392 0x159a01ec42706a9 0x1a1427540578e7e 0x21c046804d03c6)) (q (w 0x1b8c034c04d0186 0x70c1d885630ad6 0x159c11a856500ae 0x15e36d801707aa) (w 0x7c034c0eb00d1 0xec42b585510ac6 0x122203ac4c30386 0x2c049801d02a2)))) (q (q (q (w 0x1c6400d814f0066 0x15940e480190c3e 0x138426183d508ee 0x4b410e801700ae) (w 0x1d200cc39d0ace 0x13842b980190656 0x136c2ba801700ae 0xea200bc01700ae)) (q (w 0x10440c54019888e 0xe441d482010542 0x91c2bc401b8202 0x125c0e986c2803b) (w 0x5740a583c480af 0x6fc09c40758bfe 0x2e62e082008123 0x133204dc09b0ac9))) (q (q (w 0xd6c2b040c589aa 0x10943a5810c818f 0x3ee126856081c3 0x15ba086c4510ad1) (w 0x43636d810d0d52 0x2e61e883910171 0x5ba09cc391095d 0x57418981cb046e)) (q (w 0x1b1c21380e104a6 0x11441c881850caa 0x1b6c00b81f708ee 0x3861ea84c30aca) (w 0x130c1bb810d0ac9 0xf2070c0e10ac6 0x88423b865902ae 0xf626180e10aca))))) (q (q (q (q (w 0xf4086c09f0e51 0xf607085650442 0xe4408080190ca9 0x11dc2b285b50986) (w 0x66070803d07b2 0xf2201ec25d09cd 0x4a40c684330e42 0xf20a5c09f0e52)) (q (w 0x27c39481ef0862 0x8841bb814b08de 0xf6423b85650b6a 0xf6261801901c2) (w 0x15ba0a5c09f0ac9 0x97427384d306c2 0x119c237814b03de 0x130c1bb803d0c36))) (q (q (w 0x11dc2b285b50442 0x6600c80e107b2 0x178a01ec1930219 0xf430d814b08de) (w 0x130c2b283d90442 0x114201ec01904ca 0xf426185650caa 0x114426140e18db6)) (q (w 0xf62b286db007a 0x1ac18b806701ad 0xa140e582310d86 0x5c0fb8477013e) (w 0xe442b2819304a6 0x38400c84c7007a 0x5c0fb8019050e 0x15d413e85728033)))) (q (q (q (w 0x10542b7803b0c76 0x11442b186550d52 0x130c2b286db002e 0x15cc29185608077) (w 0x6420c86590aea 0x11dc2b282210986 0xd1c15c403d8076 0x67c11f829b0a1e)) (q (w 0x17141498627034a 0xc0c2db8367038e 0x15842b5856f04e2 0x6426186db002e) (w 0x139c09c8575007a 0x16d411084c306ee 0xec1ec84770aca 0x88400d4067807a))) (q (q (w 0x15aa00dc3d90aca 0x15cc2b0856f02da 0xf403387270036 0x130c2b2803b07b2) (w 0xcc416140198032 0x124c26a82d5096a 0xee0be81208037 0x1b6c00c8697002d)) (q (w 0x15840558692807b 0x19e36d8019002e 0x1adc11182eb0991 0x6240c783d508d6) (w 0x10c41ba86150a5a 0xd6c38684cd0a56 0x7dc23b832700ce 0x2ec00c81d7002e))))))) (q (q (q (q (q (q (w 0x15d424984d50db6 0x1cd409a403d807a 0x19c4033c5d70286 0x102c25682ed0866) (w 0xd6432482010586 0x5c0fb831f0696 0x75c19385690caa 0x19a04fc03d0032)) (q (w 0x5c0fb82ed0866 0x562033c01903ae 0x2ee1c8800501ee 0x6c204822b00d5) (w 0x57421b858b099a 0xf441c8817108ee 0xc4c24a869080d7 0x17c20482c281af))) (q (q (w 0x1ac0ad81d501ae 0x4240a182c70012 0x19c40b880670176 0x75c00b81f708ee) (w 0x261e883910032 0x34c1e181910e41 0xc5402b405f886e 0x175c0ae812f0016)) (q (w 0x40c02f82ed0866 0x1354354856301fa 0xe4423b8009090a 0x18ec2b7865507a2) (w 0x27c01e83270ad2 0x77c34b85748013 0xf436d8019002e 0x8ac00d843680af)))) (q (q (q (w 0xfc403a405f82b6 0x16e40e7805f0bfe 0x15c16180d700fe 0x2e4100860b0632) (w 0x18ec2b7809f0012 0xf4419385690caa 0x7dc23b803d0722 0x2600c81d7002e)) (q (w 0xf61a6835d0585 0x187202bc23d0241 0x7400c405f808e 0x260048573002e) (w 0x14ca00bc2210ac9 0x58a00cc2210126 0x9bc014406786d6 0x1ae0e685648053))) (q (q (w 0x76a03ac33d06f5 0x59414b855d02c2 0x9642b2407f8486 0x2e607c8564813f) (w 0x159205dc1d703a9 0x7c42b240d383da 0x3860f7856481af 0x159207bc2190ac9)) (q (w 0x7d42b240f983e6 0x27604e856481fb 0x1592049c0930ac9 0x87c2b240a18142) (w 0x3fe07f85648207 0x1592084c2150ac9 0x7242b2410d842e 0x4be0eb82608243))))) (q (q (q (q (w 0x1592080c1010ac9 0x41c2b24105820a 0x43e0eb810e820f 0x159209ac25d0ac9) (w 0x16d42b2413984b6 0x5462fd85648287 0x15920acc2350ac9 0x174c2b241638912)) (q (w 0x5b6317856482d7 0x1592010c0210ac9 0x1a542b2416f8636 0x61634d856482e3) (w 0xf2a0c4c5450ac9 0x1abc2b2418b83ae 0x64e2ee8564831f 0x1ae20d9c44b0ac9))) (q (q (w 0x18cc2b241bb83ae 0x72637385648387 0x15920e5c3a50ac9 0x75c03b41138226) (w 0x7362c9856480ef 0x15920e7c4610ac9 0x7142b241d18c8a 0x4c60988564838b)) (q (w 0x1bf20e9c7170ac9 0x17f42b241d583ae 0x76e2d1856483af 0x159202cc0590ac9) (w 0x16942b2405d80ba 0x78e315856483bf 0x159204cc0990ac9 0x142c37840198032)))) (q (q (q (w 0x12a0f3c2710b8a 0x1862025c43b0902 0x3a20f4c3db0e16 0x22c0ee40e9811a) (w 0xdb41b7824e83bb 0x9bc004811883d7 0x7b623280d68233 0x91c12280c70ae5)) (q (w 0xd6c04585ba818f 0xd9428841ef818e 0x7c61bf837b05fa 0x18a0f9c32b0ae1) (w 0x8b416082bf0622 0x1c002809500b6 0x8ec2c8400581ba 0x1354145840b0afe))) (q (q (w 0x5c43a8856680b7 0x262031c09b031e 0x15d42b3826508fa 0x15a403385790526) (w 0xca42b440958652 0x152c051804e8133 0x159c13781a703fa 0x41c0de81210016)) (q (w 0x8ec07e80e103b6 0x26c0318563012a 0x41e11d8094809f 0x5c606e82c50a95) (w 0xa5415981a90add 0xca42b480670aea 0x2540b880fb0ae6 0x384090856704de)))))) (q (q (q (q (q (w 0x13c0318563020e 0xacc2b9404f8136 0xfca031c23b01f6 0x2ac2b34095867e) (w 0x41e1a582c281f7 0x3e20b8c3130585 0x11d40624105820a 0xc6018811e818b)) (q (w 0x79a08fc4e10d31 0x12fc149418f883e 0x19340be845883cf 0x1734016858483eb) (w 0x5a40e3818e805b 0x6cc2ba856104e2 0x15420c7c60109ea 0xca42b78575086a))) (q (q (w 0x1d440c784e309b2 0x6fc1568600831f 0x1b7c0dc418f831e 0x71e0e485628373) (w 0x12ea0e4c4ab03e1 0xd04065c0cb0956 0x72633b819b0392 0x7c61e285e70791)) (q (w 0x13841d484670965 0x15d20fec3fd07b6 0xd7c2b0825f0a7a 0x15441ed801f009a) (w 0xc9c2b4848103e6 0x12e439186cc8403 0xe3c2708201096a 0x20c1af856106b6)))) (q (q (q (w 0x13406185db0ace 0x15a400f81370dc6 0x15441ed856b064e 0x242b6848103e6) (w 0x8161cd84b88403 0x15841ad82010476 0xe3c371804d06be 0x15b41ed856b003e)) (q (w 0xc9c2b484e10012 0x12040f98551026e 0x13841cd85a68403 0x3ac004856d071e) (w 0x3ae12285610476 0x7f40f481750375 0x6ee27080090566 0x8ec0dd80eb0ad5))) (q (q (w 0x1542075c1370402 0x7a624081f30b7e 0x7cc0f4835b0115 0x1b8c1c782050902) (w 0x242b681bb0ad6 0x6ee27081370402 0x97c2ba85a90371 0x62c37185db0ace)) (q (w 0x15b4043808b06b6 0x7cc09b85510012 0x7a40dd80eb0902 0x47c1fe871a81d7) (w 0x12040f98551003e 0x3ac09b83270ad2 0x38c2af411f8402 0x3ac0ac8567023e))))) (q (q (q (q (w 0x1384004856d0402 0x3ae24081f30aa2 0x47e041875301c1 0x1a7402380ad04a1) (w 0x158408f80c3017a 0x50c0d984650b36 0xc9c2b484e1002e 0x158c35d856707c2)) (q (w 0x12040f9855101d6 0x8c01286cc823f 0x12d42c78175021e 0x2411d80c70b3a) (w 0x3ac2b183e109c2 0x176c2b34023823e 0x8c07585630d76 0x1b3a011c0e3023e))) (q (q (w 0x772012c5c30856 0x1aec2b381bf018e 0x158c1ad848103e6 0x7b40a1410f81d6) (w 0x1384190810f002e 0x8c075856307c2 0x524093800a821f 0x74423287150312)) (q (w 0x5c0a18019039e 0x95a00cc3e109c2 0x22c08886d50e3e 0x8ec2ca85c70106) (w 0x166c2c684b50806 0x1a94314845f08c6 0x12040f983e109c2 0x8c0878019037e)))) (q (q (q (w 0x3ac2b186bb0ace 0x3540cb411f8906 0x5c40938061085a 0x6c403b83150016) (w 0x1aec004839302b6 0xd8c20180230032 0x12c40758563023e 0x772030c10f09c2)) (q (w 0x6fc24081f304ae 0x8c00c86bb0ace 0x138425a80eb0ac6 0x1b42ba4077821e) (w 0x19417380c500db 0x2ec2398171085a 0x56c0d88061000e 0xe4c258840300ee))) (q (q (w 0x13841f0811f0012 0x43c00c86bb0ace 0x1e07585630046 0x159c003849300d9) (w 0x1e07585630d76 0x143c27980ad0405 0x158428c817b08b6 0x17c122823d0486)) (q (w 0x640b48025000e 0x159c2708023021e 0x154407585630d76 0x16ca003c48103e6) (w 0x242e5857507c6 0x66003856f0ac6 0x158c0d4866500b5 0x14dc00c80070ade)))))))) (q (q (q (q (q (q (q (w 0x1c2b785630352 0x105c21c85628033 0x242b680070ade 0x194c1f3858a8047) (w 0x15b42b586e303de 0x158c24081f30012 0x94078805a804b 0x15bc2b181a90606)) (q (w 0x3dc0118575000e 0x154200cc4c30032 0x158c24081f30232 0x75200cc0190ace) (w 0x2dc03d800b006a 0x162c106821d0c5a 0x4bc137803d0ace 0x56c0c681910036))) (q (q (w 0xbc4265867502ae 0x7cc004826500fa 0x124c00c80070902 0x6a011c4d508ea) (w 0x11d417886750cbe 0x161200dc02309aa 0x1544011856701f6 0x15a2011c48103e6)) (q (w 0x1afc193833b0bd2 0x15bc00d80230506 0x6e26a8493000e 0x8e0e983210399) (w 0x150c1ba87010a59 0x63c2b4802302b6 0x5c09883df0ace 0x124c23a84d50036)))) (q (q (q (w 0x5e00c80070ade 0x105c2ba86d70c0d 0x5c004856d0aea 0x1e26180070ade) (w 0x1a8c2ce86c10ae9 0x159a004c4e306a2 0x4342b34017831e 0x11bc0704019809e)) (q (w 0x8e08085628037 0x158a012c0510ac5 0xb8c220403d829a 0xfd40bc865080a3) (w 0x16fc044813280b7 0x20c3a1832480bf 0x19612381c480c3 0x7c2036c18103e9))) (q (q (w 0xe3c1dc407788f6 0x1f61f0856280f7 0x158a044c1b50ac5 0xf742b140ad8172) (w 0x2e61e98562816f 0x158a05dc3d70ac5 0x6c42b140c5843a 0x15602a856281ab)) (q (w 0x158a029c0530ac5 0x86c2b140eb81fe 0x3de084856281e3 0x158a07dc1250ac5) (w 0x4b42b140ff8252 0x42609585628203 0x158a081c1030ac5 0x51c2b1410f8292))))) (q (q (q (q (w 0x47e0a785628233 0x190a085c1370215 0x11f42ba4125867a 0x48408681d6824f) (w 0x4ae23a83088253 0x22604480d502b9 0x160c310843d03d5 0x1bfa096c48b082e)) (q (w 0xbc05f41318486 0x1e408f402b8056 0x64a017c209041e 0x2ec08f40798046) (w 0x4c2cc40bf8202 0x2e43084015802a 0x1942bf41378202 0xf2032c10d0242))) (q (q (w 0x1f4095402f805e 0x2ec07f872480fb 0xe341cc844e81ff 0x2ec21380ff01aa) (w 0xc3420384528257 0x94029800a8287 0x14e0568150804b 0x51e1f584f30e65)) (q (w 0x14e07b813900a5 0xaea07ac45d01e9 0xb6c2cf413989a2 0x9bc055850c8293) (w 0x33439d8372829b 0x13a066c49309b2 0x11c1f5414f8206 0xa5c06180bd034a)))) (q (q (q (w 0xfac24641578526 0x1fc043808d0a1e 0x5660ab826904e6 0x1824007800d0b31) (w 0xbec1bc400d802a 0x81c2e88118802b 0xb40f380568233 0x9bc0a2857902fa)) (q (w 0x22405f402d836e 0x1acc0598281004a 0x4042c080f10dc2 0x33a012c4230176) (w 0x45c152865d082a 0xda41a0813880af 0xdfc14b8269065e 0x22618182930b92))) (q (q (w 0x130406080870329 0x1a0432080ab03fe 0xe401740ab837e 0x2e43088077006e) (w 0xbe080847b0722 0xde12381590525 0x199c27b824b0195 0xa4a01cc57904da)) (q (w 0x10a03bc2950b0e 0x68c03b40438236 0x11427684f303c2 0x2f406180a50152) (w 0x27431b80f8808b 0x27e04f8104813b 0x6ac31a804b0aa9 0x30401f84ec8097)))))) (q (q (q (q (q (w 0x1b7c04383eb0346 0x2ce13480ca807f 0x514333867f0391 0x12602486fa817f) (w 0x11c279845b0381 0x2f406180a9014a 0x2940a340cb83c2 0x55a067c1e1017a)) (q (w 0x11c06741058476 0x33e05e80c30152 0x5fc08bc4f70165 0x91c2f6807f0526) (w 0x51e0b082668237 0x302044c2470111 0x23404383eb0092 0xa4c0bf80cb00fe))) (q (q (w 0x16fa03fc2470bda 0x1da0abc04d03b2 0x68405384f304ce 0x3a40ab81870cd2) (w 0x68401f4077837e 0xfe14b8293008a 0x1aaa022c24d00bd 0x89c0b38183022a)) (q (w 0x16f433682950e12 0x17e2df81a90afe 0x4e2053c139052d 0x29a074c29704d2) (w 0x91c3588269002a 0x1ac413980b2802b 0x29e1a082470eaa 0x1ac429480db0919)))) (q (q (q (w 0xdec27b82dd024a 0x2c405784ec8167 0x40405c83c4815f 0x97c33940b18722) (w 0x1c2b940db86b6 0x5209cc571000f 0x55e09c868706ca 0x1a1c0ab80750029)) (q (w 0xc9c2b785690272 0xe7400340158ae2 0x15e42b340758ae2 0x1d42ba807d018a) (w 0x15c40038015048e 0x15c400380a7002b 0x542df80870166 0x15c42618571000e))) (q (q (w 0x48c08340158dba 0x1d625186a30566 0xada03ec47f0161 0x143a015c0410056) (w 0x67c04680870c96 0x14ec0678131047a 0x52053c2770a7a 0x29c2ba40b1875e)) (q (w 0xed401883b6814f 0x2ce07d820a8063 0x159c06784870115 0x15cc27a823b0af2) (w 0x29c058856d006e 0x15cc08284f4818b 0x33e05380b1006e 0x173c23e80cd0ad5))))) (q (q (q (q (w 0xa5c2b38269034a 0x13d411d814d0526 0x21c04580370ae6 0x29c06280cf011a) (w 0x32a01bc56f0162 0x1542045c53b00da 0x63c2b94037806e 0x2ae0558566814f)) (q (w 0x3ba058c0670ad1 0xc2c11d80610056 0x11b41e3829905ea 0x109c07f812b08aa) (w 0xd5c28c817b01aa 0x1bd4271856b0ac2 0x40423f85730012 0xdc058856d0176))) (q (q (w 0x180c2ba402b8156 0xac2b680bb0ae6 0x15aa015c0370156 0x2c400480a700d2) (w 0x1862b9802b006e 0x158403b87370acd 0xdc2ba851509ae 0x1842b9856d0056)) (q (w 0xfc21d807e8057 0xae0158037048e 0xaa01fc06d0cf1 0x1ec0a940618116) (w 0x147c27983470556 0xaac0a940698a1e 0x173c036c51f09e6 0x9d413587030092)))) (q (q (q (w 0x21c0468293052e 0x1a603485128093 0x234024823d007e 0x90c29e403f810e) (w 0x10ec0158061007e 0x31c339403f806e 0x3d41db40498aea 0x13cc0be81810a02)) (q (w 0xfac05281f9052a 0x30c02080470196 0x10601581e1017a 0x176c14b81470525) (w 0x13f40b484f308b6 0x9a40344047837e 0x18614b829302fe 0x21c030823b0091))) (q (q (w 0x15aa024c573011a 0x584329857500ea 0x1241218165052e 0x21c02385670ae6) (w 0xfc020807f011a 0xde01580370876 0x794036403f8b7e 0x23402681150a26)) (q (w 0x6843364041810e 0x66c09f404781ca 0x2340268041022a 0x8f40994041810e) (w 0xfc023808d0082 0xae2a880370056 0xaa004c0090add 0x26401540378652))))))) (q (q (q (q (q (q (w 0xbe078802e807f 0x9601580250ae9 0xbb43748711023d 0x40403e81370e3a) (w 0xe4405c80f108fe 0x2242b7402f805e 0x914074869e8083 0xdfc1b280570692)) (q (w 0x15ac02084ab06fa 0x15bc181810108fe 0x1060338567004a 0xac2b38025005d) (w 0x9601f804100ce 0x9601283b10059 0x110c14680af0b09 0x15bc1f38303001a))) (q (q (w 0x31c2878673096e 0x6fc27e823b047a 0x15cc2bc85750926 0x36012856d003a) (w 0xfc00682430af1 0xac08d8098801b 0x4bc1c98656805b 0xfb40b886a30a56)) (q (w 0x18fc30a82f102ee 0x1584122829304ca 0x11f425184d701b6 0x142bd402f8926) (w 0x25c1ad80dd0192 0xcbc2558712800b 0x17241bf81a5033e 0x9142a082930686)))) (q (q (q (w 0x152c02a80050ac2 0xbc2b78303035a 0x342b380f106ee 0x15cc24980250056) (w 0xac04c8575005a 0x16015809900ce 0x19c2ba400d87f6 0x264006856f0ce6)) (q (w 0x24411d80c70ae6 0x159c002802b04de 0xba006c567003a 0x914149826508ae) (w 0x2c42ba80db0ac2 0x362b9800d0ade 0x177c1f3868d09d1 0xd6c21d84810606))) (q (q (w 0x15a400a80050ae6 0x3417f800d0ac2 0x15a408d8037000a 0x262002c02b0652) (w 0x18c2bc400d80ce 0x159c0068575030a 0x142b9804f021a 0x761fd856e802b)) (q (w 0x13c0868567002a 0xf9400ac005029e 0xae00a8550804b 0x1bc05e402d829a) (w 0x5ac04180fb0526 0x3dc0e380790476 0x15cc015802d0ace 0x1a8407c402b800a))))) (q (q (q (q (w 0xbe002814b026a 0x16fc042804300bd 0x15b401785610352 0xb42b380590242) (w 0x942b480090352 0x15cc00a802b0aa2 0x1e0038571000a 0x53a004c00d0aa1)) (q (w 0x2fc003400d800a 0x362a8800d0132 0x56035809301ad 0x52006c14d0019) (w 0x140014015800a 0x1400c85508007 0x342b34019801a 0xf42e88034804b))) (q (q (w 0x1408480f7021e 0x4b42fb85748057 0x15b42b0856f0826 0x71c01580b700b2) (w 0x8c00a800b0212 0x20c0a5812103c6 0x1400380f700f2 0x4f41d9827e802b)) (q (w 0x4c008866b09de 0x13ec283808f0002 0x1984060850f00e6 0x1342df867f0da2) (w 0x3440038001800a 0x4440014011802a 0x15d42d886b50152 0x16fc06080a300e6)))) (q (q (q (w 0x48404f80d10022 0x9400a804d0296 0xe0028019001a 0x1c00180450ac1) (w 0xe00c8025002a 0x35a003c00501a5 0x14070400d800a 0x4e00280f88023)) (q (w 0x52a00ac00501f9 0x140504019800a 0x9600280f28047 0x542015c0050241) (w 0x140b1402d800a 0xd6002816a805f 0x67201bc00502d9 0x14010403d800a))) (q (q (w 0xfe00281548043 0x7a020c0050cc5 0x140b7401f800a 0x11600281b28087) (w 0x44a023c0050385 0x140eb4049800a 0x15600281da809f 0x77a02bc00500b9)) (q (w 0x140e54059800a 0x17e002809a80bb 0x40a030c0050219 0x1400d4063800a) (w 0x19e00280ea8037 0x2b2035c00501ed 0x14094406d800a 0x196002806480df)))))) (q (q (q (q (q (w 0x1bca029c00500a5 0x1404e4075800a 0x9041258050800b 0x146040857d0c7a) (w 0x3203bc0e30025 0xfe2011c02300ce 0xb8433e82c906da 0x1a0c14e85350922)) (q (w 0x1d5c0008041007e 0x16fc0fb853d0152 0x13407380c10da2 0x2c03380148003) (w 0xd400ac05500b2 0xd603580fb0212 0x167a01fc0030ad5 0xb8c1b6805100b6))) (q (q (w 0x14ec31e857d0c9a 0x122c1fb866104ee 0x5c2b94041807e 0x104028c1f70162) (w 0x28c023861680ab 0xac0088083017a 0x159c360806b00a6 0x154058857309c6)) (q (w 0xfc00480010012 0x15bc02080550ace 0x4c0b9810a8003 0xc00c80d9000a) (w 0xc2002c02108e2 0xe3c0fc82790cde 0x30a009c001082e 0x13fc012800f00ea)))) (q (q (q (w 0x92c2cf84f1073e 0xcbc20e841b0482 0x15f431e86250df2 0x1441f482710012) (w 0x172c001856b0002 0x42007c0010ace 0x28c149823b0c26 0x404359820f04ca)) (q (w 0x24009856d08fe 0x1ac01581f70ad6 0x42e58003001e 0x2603185508003) (w 0x6bc18284ab0129 0x5140fc84f90a2e 0x15842bc823f0492 0x5c2b4400f8ace))) (q (q (w 0xfc004805d001e 0xcbc313400f8ae6 0x172432e82a906fe 0xfc1c785690606) (w 0x13d42ba40118ace 0x15842bc823b0022 0x4004805d0ace 0x159a007c573001e)) (q (w 0x3e0078011829a 0x1c3c0f3811d0291 0xa241378145024a 0xfc2b3800f071e) (w 0x159a009c5510132 0x3e009800f0052 0x164005803d02bd 0x15ec09380568017))))) (q (q (q (w 0xac011855100be 0x4e007800100d6 0xd423e85b10415 0xac2b9857500a6) (w 0x5e007800100d6 0x1ac01582830165 0x42ba401988fa 0x2e23e800a8043)) (q (w 0x82c0518613005d 0x10c0058109041e 0x1284010847d0032 0xec41c98023002e) (w 0x4c007806b0056 0x464016400f8006 0x82c01985b100da 0x10c0058109041e))) (w 0x11f4035802b0046 0xb8032 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,127),(1,229),(2,8412706192894408761385),(3,103366442500260),(4,12415467544),(5,140202900643880),(6,101167016476820),(7,843816),(8,1490969),(10,103366442139688),(13,124807187726484),(14,16106577961),(15,125350835462169),(16,254),(21,1499315),(27,9445881522745175900343),(28,68727060832311),(29,30829748443186167944634374),(34,17181941917),(36,1148557009375469751),(37,45943793376372016097198097),(39,103366442500249),(44,1220742),(46,16980050077),(47,1253525),(48,12416639129),(50,824242852837859369),(52,31131979884579025349394436),(53,12416639016),(54,11611185192),(55,12617965721),(56,1148550411634614491),(59,103366039601189),(90,77077913344508114605678737),(93,132506789404712),(95,68725986746409),(115,55528357437448),(118,55531914207237),(128,127005875298344),(139,563003283963494444),(140,472950223541218124266982146088),(157,3691372585),(161,77380144857960215316136109),(162,450608),(211,4161085457),(243,507949),(252,6913040431),(441,140202833862860),(597,794703),(605,29319956358351318570876972),(615,1153061708313116862),(634,140204712927420),(700,491575),(703,7583793193),(728,140200551833772),(735,2751668244),(768,1843224),(774,9445881521099398504638),(775,8389115933),(819,1024059),(825,1148557009375428796),(846,6510190621),(857,8523251547150365376678),(858,9408695262138332397718),(866,132506252427473),(870,138003474841748),(886,9076870068535266394247),(898,9445818464107209818161),(899,55617340012335922936791142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x6f40fd80270075 0x8ec11f804f002a 0x9bc2bc814503ce 0x3c2b3805d0ac2) (w 0x1bb2009c5510012 0x2ec21180150036 0xe42bc856f0476 0x154402f847b0012)) (q (w 0x4c2b983290ad2 0x3c2b3856d0aa2 0x15da004c0110042 0xc00083930016) (w 0x46401980588017 0x16c40368007001a 0x40438386b30042 0x1ac015800f0016))) (q (q (w 0x15ba000c0010012 0x2003c04509ae 0x12ec1bd40098276 0x158419d823f0d3a) (w 0x15cc11d80070ce6 0x15e40f384ab0012 0x42b3826f017e 0x12003c0210ad2)) (q (w 0xda002c0010006 0x45c2b9400989ae 0xa4c0d0819b0012 0x184037823b052e) (w 0x1c2b485510002 0x7c2b440078042 0x400180070013 0x2e30080078ade)))) (q (q (q (w 0x3b4034400d8022 0x1cc2b6838f03f2 0x15ac07380c30182 0x3e0018001009a) (w 0x15842a583530169 0x133c132860f034e 0x4fa008c00109be 0x1b3408882d10e0a)) (q (w 0x108c015860d0d6a 0x6640a140138002 0x4c13285b1052a 0x1b1400883730702) (w 0x199c007842300e2 0x28c061808309be 0x15cc005804d0182 0x1c00680210092))) (q (q (w 0x22003c56f0002 0x2001c0010006 0x1c2b3843b003a 0x15fc11d806e8013) (w 0x2400380010aa2 0xd4c00240038006 0xdc0308550800b 0x2e2b984d909ea)) (q (w 0x151c2a680df0009 0xca4025823b049a 0x1600081a9052e 0x2c00280650ab1) (w 0x2400180070042 0x8ec03b40058002 0x16fc14b81410106 0xac0d48001009a))))) (w 0x40038009000a 0x419380028003 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h15 h16 h28 h32 h33 h36 h43 h44 h52 h53 h58 h59 h64 h79 h96 h106 h107 h108 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u17 := (R (R Z3997 u43 43) u107 107)
  have u81 := (R (R Z3998 u43 43) u107 107)
  have u97 := (R (R Z4084 u43 43) u107 107)
  have u117 := (R (R Z4128 u43 43) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2792,(R u1 Z3 1)⟩,⟨Z455,Z1592,Z3052,Z455⟩,⟨Z924,Z2025,Z3495,Z924⟩,⟨(R u21 Z1133 21),(R u108 Z2462 108),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1435,(R Z2832 u53 53),(R u65 Z68 65)⟩,⟨(R u106 Z505 106),(R u106 Z1755 106),Z3158,(R u106 Z505 106)⟩,⟨(R Z959 u17 17),(R u108 (R u106 Z2156 106) 108),Z3641,(R Z959 u17 17)⟩,⟨(R u32 Z1193 32),Z2580,(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R u36 Z150 36),(R u32 Z1504 32),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u36 Z150 36)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u101 Z1895 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2343,Z3854,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1242 57),Z2639,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z345,(R Z1547 u96 96),(R u121 Z2936 121),Z345⟩,⟨(R (R Z826 u79 79) u96 96),(R u37 Z1969 37),Z3301,(R (R Z826 u79 79) u96 96)⟩,⟨(R u21 Z1077 21),Z2382,(R (R Z3951 u43 43) u107 107),(R u21 Z1077 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2691,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1388,Z2796,(R u65 Z25 65)⟩,⟨Z470,(R (R Z1603 u79 79) u96 96),Z3105,Z470⟩,⟨(R Z930 u81 81),Z2031,Z3505,(R Z930 u81 81)⟩,⟨(R u85 Z1157 85),(R u108 Z2480 108),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1475 85),Z2840,(R u1 Z91 1)⟩,⟨(R u15 Z517 15),(R u36 Z1771 36),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u15 Z517 15)⟩,⟨Z969,(R u108 (R u106 Z2262 106) 108),Z3665,Z969⟩,⟨(R u32 Z1200 32),(R Z2589 u122 122),(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨(R u36 Z159 36),(R u32 Z1514 32),Z2894,(R u36 Z159 36)⟩,⟨Z612,(R u37 Z1908 37),Z3258,Z612⟩,⟨Z1037,(R Z2354 u42 42),Z3900,Z1037⟩,⟨(R u121 Z1265 121),Z2644,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z401,(R u32 (R u15 Z1556 15) 32),(R u121 Z2940 121),Z401⟩,⟨Z897,(R u101 Z1987 101),(R Z3315 u96 96),Z897⟩,⟨(R u21 Z1085 21),(R u15 Z2391 15),(R (R Z4124 u43 43) u107 107),(R u21 Z1085 21)⟩,⟨Z1326,Z2764,Z1326,Z1326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1392,(R Z2803 u117 117),(R u1 Z43 1)⟩,⟨Z491,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u57 Z3118 57),Z491⟩,⟨Z936,(R Z2058 u100 100),Z3522,Z936⟩,⟨(R u85 Z1168 85),(R u121 Z2516 121),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1487 85),Z2850,(R u1 Z104 1)⟩,⟨(R u15 Z529 15),(R (R (R Z1813 u97 97) u100 100) u107 107),(R Z3205 u122 122),(R u15 Z529 15)⟩,⟨Z980,(R u101 Z2304 101),Z3746,Z980⟩,⟨Z1215,Z2594,Z1215,Z1215⟩⟩,⟨⟨Z175,Z1525,Z2908,Z175⟩,⟨Z671,(R u101 Z1937 101),Z3262,Z671⟩,⟨Z1041,(R u106 Z2367 106),(R (R Z3930 u43 43) u107 107),Z1041⟩,⟨(R u121 Z1277 121),Z2675,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z405,(R u32 Z1560 32),(R u121 Z2944 121),Z405⟩,⟨Z903,(R u101 Z1998 101),Z3323,Z903⟩,⟨(R u85 Z1107 85),Z2411,(R (R Z4130 u43 43) u107 107),(R u85 Z1107 85)⟩,⟨(R Z1338 u122 122),Z2768,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1424,Z2812,(R u65 Z63 65)⟩,⟨Z499,Z1712,(R u121 Z3143 121),Z499⟩,⟨Z945,(R u108 (R u106 Z2145 106) 108),Z3602,Z945⟩,⟨Z1182,(R (R (R Z2562 u52 52) u58 58) u178 178),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z129 65),Z1496,(R Z2858 u117 117),(R u65 Z129 65)⟩,⟨(R (R Z561 u79 79) u107 107),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z3210 u122 122),(R (R Z561 u79 79) u107 107)⟩,⟨Z990,Z2325,Z3818,Z990⟩,⟨(R Z1230 u96 96),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨(R Z191 u100 100),Z1543,(R u57 Z2923 57),(R Z191 u100 100)⟩,⟨Z723,Z1958,Z3293,Z723⟩,⟨(R u85 Z1062 85),(R u106 Z2372 106),Z3937,(R u85 Z1062 85)⟩,⟨Z1305,Z2682,Z1305,Z1305⟩⟩,⟨⟨(R u65 Z443 65),(R u15 Z1569 15),(R u121 Z3029 121),(R u65 Z443 65)⟩,⟨Z920,(R u36 Z2017 36),Z3328,Z920⟩,⟨(R u85 Z1111 85),Z2437,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1358,(R Z2777 u53 53),Z1358,Z1358⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1372,Z2793,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z459,Z1597,(R u108 Z3088 108),Z459⟩,⟨Z925,(R u36 Z2028 36),Z3496,Z925⟩,⟨(R u21 Z1140 21),(R u108 Z2472 108),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1441 u96 96),Z2837,(R u65 Z69 65)⟩,⟨Z512,(R u106 Z1758 106),(R (R (R Z3179 u58 58) u64 64) u190 190),Z512⟩,⟨(R Z962 u17 17),(R u108 (R u106 Z2158 106) 108),Z3645,(R Z962 u17 17)⟩,⟨Z1195,Z2583,Z1195,Z1195⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1511 32),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u36 Z151 36)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3241,(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1017,Z2344,Z3866,Z1017⟩,⟨(R u57 Z1245 57),Z2641,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z1550 u96 96),(R u121 Z2937 121),(R (R Z352 u69 69) u79 79)⟩,⟨Z883,(R u37 Z1972 37),Z3304,Z883⟩,⟨(R u21 Z1078 21),Z2385,(R (R Z4024 u43 43) u107 107),(R u21 Z1078 21)⟩,⟨Z1315,(R Z2696 u100 100),Z1315,Z1315⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1389,Z2797,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z471,(R (R Z1604 u79 79) u96 96),(R u57 Z3106 57),Z471⟩,⟨(R Z932 u81 81),Z2045,Z3517,(R Z932 u81 81)⟩,⟨(R u85 Z1158 85),Z2485,(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1478 85),Z2841,(R u1 Z92 1)⟩,⟨(R u15 Z518 15),(R u36 Z1775 36),Z3193,(R u15 Z518 15)⟩,⟨Z970,(R u108 (R u106 Z2265 106) 108),Z3666,Z970⟩,⟨Z1201,(R Z2591 u122 122),Z1201,Z1201⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1515 32),Z2896,(R u36 Z160 36)⟩,⟨(R (R Z666 u69 69) u79 79),(R u37 Z1910 37),Z3259,(R (R Z666 u69 69) u79 79)⟩,⟨Z1038,(R u106 Z2361 106),(R (R Z3908 u43 43) u107 107),Z1038⟩,⟨(R u121 Z1268 121),Z2645,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z402,(R u32 Z1557 32),(R u121 Z2941 121),Z402⟩,⟨Z898,(R u101 Z1995 101),Z3319,Z898⟩,⟨(R u85 Z1103 85),(R u15 Z2392 15),(R (R Z4125 u43 43) u107 107),(R u85 Z1103 85)⟩,⟨Z1328,Z2765,Z1328,Z1328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1393,(R Z2804 u117 117),(R u1 Z44 1)⟩,⟨(R u106 Z495 106),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R u121 Z3132 121),(R u106 Z495 106)⟩,⟨Z941,(R u121 (R u106 Z2096 106) 121),Z3524,Z941⟩,⟨(R u85 Z1170 85),(R (R (R Z2537 u81 81) u97 97) u117 117),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1488 85),Z2851,(R u65 Z116 65)⟩,⟨Z541,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z3206 u122 122),Z541⟩,⟨Z982,(R u101 Z2310 101),Z3756,Z982⟩,⟨Z1220,Z2613,Z1220,Z1220⟩⟩,⟨⟨Z181,Z1532,Z2909,Z181⟩,⟨Z719,(R u101 Z1938 101),Z3263,Z719⟩,⟨(R u21 Z1044 21),(R u106 Z2368 106),Z3931,(R u21 Z1044 21)⟩,⟨(R u121 Z1280 121),Z2677,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z408 1),(R u32 (R u15 Z1561 15) 32),(R (R u121 Z2945 121) u122 122),(R u1 Z408 1)⟩,⟨(R Z904 u17 17),(R u101 Z2000 101),Z3325,(R Z904 u17 17)⟩,⟨(R u85 Z1108 85),Z2416,(R (R Z4131 u43 43) u107 107),(R u85 Z1108 85)⟩,⟨(R Z1339 u122 122),Z2769,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1428,Z2814,(R u65 Z64 65)⟩,⟨(R u106 Z501 106),(R u36 Z1724 36),(R u121 Z3144 121),(R u106 Z501 106)⟩,⟨Z946,(R u108 (R u106 Z2147 106) 108),Z3613,Z946⟩,⟨(R u32 Z1187 32),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z130 65),Z1500,Z2859,(R u65 Z130 65)⟩,⟨Z565,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3232 u59 59) u64 64) u191 191),Z565⟩,⟨Z1001,Z2329,Z3820,Z1001⟩,⟨(R Z1232 u96 96),Z2627,(R Z1232 u96 96),(R Z1232 u96 96)⟩⟩,⟨⟨Z284,Z1544,(R u57 Z2925 57),Z284⟩,⟨(R u15 Z743 15),(R u37 Z1959 37),Z3295,(R u15 Z743 15)⟩,⟨(R u85 Z1066 85),(R u106 Z2374 106),Z3939,(R u85 Z1066 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2684,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z446 65),(R u15 Z1570 15),(R u121 Z3036 121),(R u65 Z446 65)⟩,⟨Z921,Z2019,Z3415,Z921⟩,⟨Z1129,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z1129,Z1129⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2778 u53 53),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1375,Z2794,(R u65 Z19 65)⟩,⟨Z460,(R (R Z1600 u79 79) u96 96),(R u108 Z3097 108),Z460⟩,⟨Z927,(R u36 Z2029 36),Z3500,Z927⟩,⟨(R u21 Z1142 21),(R u108 Z2474 108),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1445 u96 96),Z2838,(R u65 Z71 65)⟩,⟨(R u15 Z513 15),(R (R Z1761 u97 97) u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u15 Z513 15)⟩,⟨Z967,(R (R u106 Z2168 106) u122 122),Z3661,Z967⟩,⟨(R u32 Z1197 32),Z2586,(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨Z155,(R u32 Z1512 32),Z2886,Z155⟩,⟨(R u108 Z598 108),(R u37 Z1906 37),Z3246,(R u108 Z598 108)⟩,⟨Z1020,Z2345,Z3868,Z1020⟩,⟨(R u57 Z1248 57),Z2642,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z393,Z1553,(R u121 Z2938 121),Z393⟩,⟨Z894,(R u101 Z1985 101),(R Z3312 u96 96),Z894⟩,⟨(R u21 Z1080 21),(R u15 Z2386 15),(R (R Z4040 u43 43) u107 107),(R u21 Z1080 21)⟩,⟨Z1319,(R Z2698 u100 100),Z1319,Z1319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1390,Z2798,(R u1 Z37 1)⟩,⟨Z473,(R u32 Z1608 32),(R u57 Z3112 57),Z473⟩,⟨(R Z933 u81 81),Z2051,Z3519,(R Z933 u81 81)⟩,⟨(R u85 Z1159 85),Z2488,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1481 85),Z2842,(R u1 Z102 1)⟩,⟨Z520,(R (R Z1791 u33 33) u43 43),Z3198,Z520⟩,⟨Z971,(R u108 (R (R Z2274 u100 100) u107 107) 108),Z3668,Z971⟩,⟨(R u32 Z1202 32),(R Z2592 u122 122),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R u36 Z161 36),(R u32 Z1516 32),Z2906,(R u36 Z161 36)⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1911 37),Z3260,(R (R Z668 u69 69) u79 79)⟩,⟨Z1039,Z2365,Z3918,Z1039⟩,⟨(R u121 Z1271 121),Z2646,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z403,(R u32 Z1558 32),(R u121 Z2942 121),Z403⟩,⟨Z899,(R u101 Z1996 101),Z3321,Z899⟩,⟨(R u85 Z1104 85),(R u15 Z2398 15),(R (R Z4126 u43 43) u107 107),(R u85 Z1104 85)⟩,⟨(R Z1336 u122 122),Z2766,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1422,Z2806,(R u1 Z45 1)⟩,⟨Z496,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u121 Z3137 121),Z496⟩,⟨Z943,(R u121 (R u106 Z2100 106) 121),Z3525,Z943⟩,⟨(R u85 Z1171 85),Z2541,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1490 85),(R Z2855 u117 117),(R u65 Z117 65)⟩,⟨Z546,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z3207 u122 122),Z546⟩,⟨(R Z983 u81 81),(R u101 Z2316 101),Z3810,(R Z983 u81 81)⟩,⟨Z1221,(R (R (R Z2615 u52 52) u59 59) u179 179),Z1221,Z1221⟩⟩,⟨⟨Z184,Z1533,Z2910,Z184⟩,⟨Z720,(R u101 Z1939 101),Z3291,Z720⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2370,Z3932,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1282 u81 81),Z2678,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z434 65),(R u32 Z1562 32),(R u121 Z3026 121),(R u65 Z434 65)⟩,⟨(R Z906 u17 17),Z2011,Z3326,(R Z906 u17 17)⟩,⟨(R u85 Z1109 85),(R (R Z2430 u79 79) u107 107),(R (R Z4132 u43 43) u107 107),(R u85 Z1109 85)⟩,⟨(R Z1340 u122 122),Z2770,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1429,Z2815,(R u65 Z65 65)⟩,⟨Z502,(R u36 Z1728 36),(R u121 Z3150 121),Z502⟩,⟨Z954,(R u106 Z2152 106),Z3632,Z954⟩,⟨Z1189,(R (R (R Z2565 u52 52) u58 58) u178 178),Z1189,Z1189⟩⟩,⟨⟨Z141,(R u32 Z1501 32),(R (R (R Z2880 u52 52) u64 64) u184 184),Z141⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u101 Z1889 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2332,Z3823,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1235,Z2630,Z1235,Z1235⟩⟩,⟨⟨Z288,Z1545,(R u57 Z2927 57),Z288⟩,⟨Z814,(R u37 Z1960 37),Z3296,Z814⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2375,Z3943,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2686,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z447 65),(R u15 Z1572 15),(R u121 Z3038 121),(R u65 Z447 65)⟩,⟨Z922,(R u36 Z2022 36),Z3417,Z922⟩,⟨(R u21 Z1130 21),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2790,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1384,Z2795,(R u65 Z21 65)⟩,⟨Z462,(R (R Z1602 u79 79) u96 96),(R Z3100 u122 122),Z462⟩,⟨Z929,(R u36 Z2030 36),Z3501,Z929⟩,⟨(R u85 Z1156 85),Z2476,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z88,(R u21 Z1449 21),Z2839,Z88⟩,⟨Z515,Z1765,(R (R (R Z3181 u58 58) u64 64) u190 190),Z515⟩,⟨Z968,(R u108 (R u106 Z2261 106) 108),Z3663,Z968⟩,⟨(R u32 Z1199 32),(R Z2588 u122 122),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R u36 Z156 36),(R u32 Z1513 32),Z2887,(R u36 Z156 36)⟩,⟨(R u108 Z600 108),(R u37 Z1907 37),Z3252,(R u108 Z600 108)⟩,⟨Z1036,(R Z2351 u42 42),Z3895,Z1036⟩,⟨(R u57 Z1251 57),Z2643,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z400,(R u32 Z1554 32),(R u121 Z2939 121),Z400⟩,⟨Z896,(R u101 Z1986 101),(R Z3314 u96 96),Z896⟩,⟨(R u21 Z1081 21),Z2390,(R (R Z4055 u43 43) u107 107),(R u21 Z1081 21)⟩,⟨Z1325,Z2753,Z1325,Z1325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1391,(R Z2802 u117 117),(R u1 Z38 1)⟩,⟨(R Z484 u42 42),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R u57 Z3117 57),(R Z484 u42 42)⟩,⟨(R Z934 u81 81),Z2057,Z3521,(R Z934 u81 81)⟩,⟨(R u85 Z1166 85),(R u57 Z2490 57),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1482 85),Z2849,(R u1 Z103 1)⟩,⟨(R u15 Z524 15),Z1810,Z3199,(R u15 Z524 15)⟩,⟨Z972,(R u37 Z2278 37),Z3670,Z972⟩,⟨Z1205,(R Z2593 u122 122),Z1205,Z1205⟩⟩,⟨⟨Z172,Z1520,Z2907,Z172⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1913 37),Z3261,(R (R Z670 u69 69) u79 79)⟩,⟨Z1040,(R u106 Z2366 106),Z3922,Z1040⟩,⟨(R u121 Z1274 121),Z2674,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z404,(R u32 (R u15 Z1559 15) 32),(R u121 Z2943 121),Z404⟩,⟨Z901,(R u101 Z1997 101),Z3322,Z901⟩,⟨(R u85 Z1106 85),(R u15 Z2402 15),(R (R Z4129 u43 43) u107 107),(R u85 Z1106 85)⟩,⟨(R Z1337 u122 122),Z2767,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1423,Z2811,(R u65 Z62 65)⟩,⟨(R u106 Z498 106),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R u121 Z3138 121),(R u106 Z498 106)⟩,⟨Z944,(R u108 (R u106 Z2144 106) 108),Z3546,Z944⟩,⟨Z1180,Z2560,Z1180,Z1180⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1493 85),(R Z2856 u117 117),(R u65 Z118 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z3209 u122 122),(R (R Z560 u79 79) u107 107)⟩,⟨Z989,(R u101 Z2322 101),Z3816,Z989⟩,⟨(R Z1229 u96 96),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨(R Z189 u100 100),Z1536,Z2911,(R Z189 u100 100)⟩,⟨Z722,(R u101 Z1941 101),Z3292,Z722⟩,⟨(R u85 Z1060 85),Z2371,Z3936,(R u85 Z1060 85)⟩,⟨Z1288,Z2680,Z1288,Z1288⟩⟩,⟨⟨(R u65 Z440 65),(R u32 (R u15 Z1563 15) 32),(R u121 Z3027 121),(R u65 Z440 65)⟩,⟨(R Z908 u17 17),(R u36 Z2016 36),Z3327,(R Z908 u17 17)⟩,⟨(R u85 Z1110 85),Z2435,Z4153,(R u85 Z1110 85)⟩,⟨Z1341,Z2771,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1434,(R Z2829 u53 53),(R u65 Z67 65)⟩,⟨(R u106 Z504 106),(R (R Z1737 u33 33) u42 42),(R Z3155 u117 117),(R u106 Z504 106)⟩,⟨(R Z957 u17 17),(R u108 (R u106 Z2154 106) 108),Z3639,(R Z957 u17 17)⟩,⟨(R u32 Z1191 32),(R (R (R Z2567 u52 52) u58 58) u178 178),(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨Z149,(R u32 Z1503 32),(R (R (R Z2881 u52 52) u64 64) u184 184),Z149⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1891 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2333,Z3825,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1239 57),Z2636,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R Z298 u69 69),Z1546,(R u121 Z2935 121),(R Z298 u69 69)⟩,⟨Z818,(R u37 Z1961 37),Z3298,Z818⟩,⟨Z1076,Z2379,Z3944,Z1076⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2688,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z449 65),(R u15 Z1573 15),(R u121 Z3040 121),(R u65 Z449 65)⟩,⟨Z923,(R u36 Z2023 36),Z3488,Z923⟩,⟨(R u21 Z1131 21),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2791,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

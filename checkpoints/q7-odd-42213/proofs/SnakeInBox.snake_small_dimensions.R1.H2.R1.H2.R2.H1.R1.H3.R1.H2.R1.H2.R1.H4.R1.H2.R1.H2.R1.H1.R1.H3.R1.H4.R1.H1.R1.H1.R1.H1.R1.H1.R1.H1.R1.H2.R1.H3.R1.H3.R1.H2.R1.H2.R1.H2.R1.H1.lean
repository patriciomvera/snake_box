import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2722820 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 139653010145376) (lf 548869) (lf 548869)) (lf 16040468655) (lf 5704933395) (lf 2023651)) (node (lf 11745239183) (lf 136352328261812) (lf 1810525) (lf 3187075)) (node (lf 1269787) (lf 35738289143856) (lf 123709890961569) (lf 3342715)) (node (lf 96218610196615) (lf 647245) (lf 16712016041) (lf 116560312827956))) (node (node (node (lf 2483101701) (lf 17046683755) (lf 2483101701) (lf 2483101701)) (lf 12953460911) (lf 50583239688212) (lf 2039929)) (node (lf 5570207763) (lf 1548349) (lf 8389369933) (lf 3211559)) (node (lf 14966595727) (lf 680003) (lf 57731139018789) (lf 138548129792016)) (node (lf 8560081976655523119240) (lf 5436448837) (lf 13429788191944845393964) (lf 126456722931776))) (node (node (lf 1543577607) (lf 417811) (lf 122610110881991) (lf 16980599003)) (node (lf 172037) (lf 8389107757) (lf 69825498701911) (lf 3350935)) (node (lf 15100813457) (lf 125908377247941) (lf 61029808365607) (lf 15033720928)) (node (lf 1053944579064430754) (lf 1695823) (lf 13503516619794991923246) (lf 876611))) (node (node (lf 1140924423) (lf 846777897163571348) (lf 1794139) (lf 139104999932092)) (node (lf 5838659591) (lf 8523358271) (lf 140202699612375) (lf 3244383)) (node (lf 10773132750418740527108) (lf 118211393151111) (lf 9076870068535266164902) (lf 12886278208)) (node (lf 12684992653) (lf 6510223439) (lf 15906709713) (lf 138552693194836)))) (node (node (node (node (lf 1106053) (lf 136354743648356) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 102157552558725185994768402) (lf 2056403)) (node (lf 13892968591) (lf 4228358203) (lf 68725718605909) (lf 3260675)) (node (lf 119859250946194) (lf 106115691421881) (lf 8302034753247350751392) (lf 98965710602256)) (node (lf 783718705347707014) (lf 745539) (lf 909419) (lf 126455917625396))) (node (node (node (lf 4630814725) (lf 139654889193596) (lf 4630814725) (lf 4630814725)) (lf 106114751766673) (lf 121510330671253) (lf 136905708339384)) (node (lf 10403094675) (lf 4094124085) (lf 123709890928845) (lf 3195179)) (node (lf 999903581619536014) (lf 1728707) (lf 486444291670442020) (lf 12080021539)) (node (lf 385069) (lf 7315497029) (lf 15906676909) (lf 138551351017536))) (node (node (lf 4764917767) (lf 837768498751226002) (lf 9076798002144061571222) (lf 16846119099)) (node (lf 5704425477) (lf 106115557138605) (lf 12913153249393756520526) (lf 3342663)) (node (lf 1335331) (lf 1026932878448541828) (lf 495453140528414758) (lf 15436374118)) (node (lf 3288702989) (lf 6375989319) (lf 16040911023) (lf 16644595832))) (node (node (lf 139273) (lf 4228276247) (lf 6376087635) (lf 69826438225983)) (node (lf 14429642899) (lf 11732696719620923932718) (lf 14967038159) (lf 3178861)) (node (lf 99517145063557) (lf 1035945575395639430) (lf 7047274597) (lf 14362673238)) (node (lf 1433647) (lf 12396644407632502292496) (lf 1071986469257216176) (lf 126458199326806)))) (node (node (node (node (lf 1204359) (lf 15772467302) (lf 1204359) (lf 1204359)) (lf 35737416622097) (lf 14698602707) (lf 1728691)) (node (lf 6493974569610265067656) (lf 8254906427) (lf 68725987057749) (lf 3178765)) (node (lf 6241624097) (lf 869299194305118384) (lf 1013430876934635680) (lf 116557896908816)) (node (lf 101716705222821) (lf 1794253) (lf 1958123) (lf 138550545711156))) (node (node (lf 13221568645) (lf 12953460905) (lf 990909030104334484) (lf 2056315)) (node (lf 12013756563) (lf 4362575925) (lf 1008927827197329612) (lf 3326251)) (node (lf 532513) (lf 6778626117) (lf 1062977070778040516) (lf 548899)) (node (lf 1433773) (lf 14832771277) (lf 139104127590605) (lf 14362001475))) (node (node (lf 11208302727) (lf 32988906012692) (lf 123709622509781) (lf 68726792364093)) (node (lf 117110136283283) (lf 864795044787683500) (lf 140202833862875) (lf 3260747)) (node (lf 811043) (lf 6912860231) (lf 131407277777095) (lf 1925283)) (node (lf 7315365933) (lf 14966989007) (lf 140203773452495) (lf 17047249022))) (node (node (lf 92368171745412) (lf 4161159190) (lf 14832853203) (lf 69826371108926)) (node (lf 1543675913) (lf 140200686117039) (lf 53332690051153) (lf 3211631)) (node (lf 125906229436549) (lf 7047012361) (lf 136904835916005) (lf 1376363)) (node (lf 4228243495) (lf 15101206733) (lf 1007715) (lf 138552827412566)))) (node (node (node (node (lf 1597587) (lf 16643981419) (lf 1597587) (lf 1597587)) (lf 106114751783081) (lf 50583239802948) (lf 16712130775)) (node (lf 7674638256168252850312) (lf 12819325083) (lf 8389402717) (lf 3227941)) (node (lf 10805797007) (lf 869298094524989600) (lf 15504023779) (lf 126453501706256)) (node (lf 128105521225897) (lf 1925327) (lf 68726792429645) (lf 116561118134336))) (node (node (lf 11074183301) (lf 434227) (lf 51682885648406) (lf 8523833435)) (node (lf 172051) (lf 8389140541) (lf 1826911) (lf 3211583)) (node (lf 6509830161) (lf 6778560517) (lf 1062977070777794724) (lf 14228414548)) (node (lf 1433763) (lf 13758931085) (lf 69826438291535) (lf 15301640259))) (node (node (lf 13355901063) (lf 103916265447573) (lf 123159866687700) (lf 68726725247036)) (node (lf 1237015) (lf 1564735) (lf 15101321431) (lf 3293521)) (node (lf 1859747) (lf 56630687948871) (lf 9076870068535266394310) (lf 16912769148)) (node (lf 15906250925) (lf 13893165199) (lf 16040960209) (lf 126458065109076))) (node (node (lf 112161729912964) (lf 136902151184565) (lf 14967070875) (lf 1148555359906676926)) (node (lf 2147663892) (lf 1144019871287689390) (lf 53332622934048) (lf 3342703)) (node (lf 1368103) (lf 43985163288584) (lf 136904835915945) (lf 17047027838)) (node (lf 7449600047) (lf 1008921229322190992) (lf 811059) (lf 15033262176))))) (node (node (node (node (node (lf 155655) (lf 126459138850916) (lf 155655) (lf 155655)) (lf 12819226791) (lf 6107619411) (lf 2023635)) (node (lf 13892722831) (lf 136351858458792) (lf 53332555817045) (lf 3195139)) (node (lf 12550627475) (lf 35738289143840) (lf 123709890896033) (lf 9663963152)) (node (lf 127005338443943) (lf 630851) (lf 1117020816129425576) (lf 117659824472116))) (node (node (node (lf 4630585349) (lf 17047576702) (lf 4630585349) (lf 4630585349)) (lf 11879702673) (lf 121510599237829) (lf 136905775325369)) (node (lf 3422740499) (lf 35738222026805) (lf 123709890978005) (lf 3227943)) (node (lf 855771900466610318) (lf 811075) (lf 486445941139456068) (lf 139647641436176)) (node (lf 8560118005452542083208) (lf 6241787981) (lf 110016824868412175078228012) (lf 12885778496))) (node (node (lf 2617319431) (lf 12550840499) (lf 119311441649815) (lf 16980598971)) (node (lf 434197) (lf 106115557187765) (lf 69825498701903) (lf 3178821)) (node (lf 15101075617) (lf 117111747289221) (lf 56631493189671) (lf 15301640227)) (node (lf 1417261) (lf 5436465223) (lf 13503584176538449985582) (lf 1925187))) (node (node (lf 73735) (lf 828761849185206420) (lf 6376104027) (lf 1139548160517701820)) (node (lf 712727) (lf 69823350956079) (lf 14967070935) (lf 3293535)) (node (lf 10773348923200854310916) (lf 127008023044231) (lf 9076870067985174806694) (lf 1376323)) (node (lf 15906349229) (lf 6510223437) (lf 15906513073) (lf 139652204838996)))) (node (node (node (node (lf 1204357) (lf 138553766936676) (lf 1204357) (lf 1204357)) (lf 16040452239) (lf 14430150867) (lf 2056371)) (node (lf 927837190414786694) (lf 4094124083) (lf 6241869909) (lf 3293443)) (node (lf 4093911067) (lf 106115691389105) (lf 1013431976714764448) (lf 105562780467216)) (node (lf 1035923583015338118) (lf 12175328519692063703106) (lf 876643) (lf 12080472116))) (node (node (lf 9463472261) (lf 12953460909) (lf 990910679573217476) (lf 136905708208312)) (node (lf 12013707411) (lf 68723570860085) (lf 139103322218709) (lf 3244331)) (node (lf 999903581216882830) (lf 1859779) (lf 486445941139210276) (lf 12080930868)) (node (lf 876589) (lf 7315628109) (lf 16980484301) (lf 139650862661696))) (node (node (lf 4765048839) (lf 1482805) (lf 9076770979996205891734) (lf 2072701)) (node (lf 5704687637) (lf 139101174472885) (lf 12913288357932669026382) (lf 3162443)) (node (lf 303139) (lf 1026937276495052932) (lf 468430992672604198) (lf 876579)) (node (lf 7315267629) (lf 7449731143) (lf 17114718415) (lf 16912449603))) (node (node (lf 92918464454791) (lf 3422871575) (lf 8255168603) (lf 69827176546398)) (node (lf 14429642887) (lf 12953575611) (lf 17114587351) (lf 3244397)) (node (lf 125906229469349) (lf 5436399685) (lf 8121032807) (lf 15033761888)) (node (lf 3288719399) (lf 15101206735) (lf 130857723101360) (lf 14362173526)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 35737416605713) (lf 14430134419) (lf 1126035161941164210)) (node (lf 7674566190327676371080) (lf 12819341499) (lf 6510321749) (lf 3244301)) (node (lf 270233571573268492) (lf 869299194305118368) (lf 1859683) (lf 117657408552976)) (node (lf 101716168319113) (lf 1925325) (lf 1925347) (lf 139650057355316))) (node (node (lf 10000375941) (lf 11879653521) (lf 1761367) (lf 8523849851)) (node (lf 14161240211) (lf 68723839311925) (lf 1135030266232520916) (lf 3178801)) (node (lf 794657) (lf 5167947781) (lf 1062977070778040484) (lf 1597475)) (node (lf 1417379) (lf 15906513101) (lf 139104127590573) (lf 14362894422))) (node (node (lf 13355786375) (lf 29140413874196) (lf 136903762043093) (lf 68727664902236)) (node (lf 117110136283269) (lf 1135012671898730676) (lf 15101321435) (lf 3293515)) (node (lf 1351843) (lf 6912925767) (lf 128108608413863) (lf 16643981347)) (node (lf 11879686309) (lf 16040730831) (lf 140203773452463) (lf 117661971955796))) (node (node (lf 1155085) (lf 3355754518) (lf 16846135515) (lf 1148555360443678942)) (node (lf 2214780937) (lf 17114341567) (lf 53332689952801) (lf 3244399)) (node (lf 6641602578041397330052) (lf 7047094341) (lf 128108608659625) (lf 1925288)) (node (lf 3154436111) (lf 123709085556881) (lf 1007699) (lf 139652339056726)))) (node (node (node (node (lf 873787397950718084) (lf 16644923512) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318524493969) (lf 50583239802900) (lf 17114783975)) (node (lf 7674638256168252833928) (lf 12550824091) (lf 68725718556749) (lf 3309861)) (node (lf 12819112091) (lf 1597507) (lf 8634112179769926238370) (lf 9664552976)) (node (lf 128105521160329) (lf 1794243) (lf 68726792429613) (lf 117660629778496))) (node (node (lf 13221666949) (lf 3959857203) (lf 47834259308566) (lf 8523833403)) (node (lf 3556941843) (lf 4094074925) (lf 53332690034775) (lf 3244351)) (node (lf 6510092321) (lf 55531042086981) (lf 1892455) (lf 14362001443)) (node (lf 1532079) (lf 15906611405) (lf 69826438291503) (lf 15302418532))) (node (node (lf 13356032135) (lf 101716973625493) (lf 136354006221012) (lf 139104127525053)) (node (lf 188435) (lf 4362592315) (lf 140202833862863) (lf 3227987)) (node (lf 1351717) (lf 56630687883271) (lf 9076870068535266394278) (lf 17046683683)) (node (lf 12684992677) (lf 16040845519) (lf 16040960177) (lf 14227955796))) (node (node (lf 1216014781417381894) (lf 136901614280873) (lf 14698569883) (lf 1148553160883421374)) (node (lf 1476558856) (lf 1581121) (lf 53332622835744) (lf 3252619)) (node (lf 6912598055) (lf 57179302821896) (lf 16712016101) (lf 105565196386356)) (node (lf 4058562945784431820814) (lf 1728595) (lf 679987) (lf 15772418144))))) (node (node (node (node (node (lf 286739) (lf 15301697636) (lf 286739) (lf 286739)) (lf 11745419407) (lf 5839151123) (lf 2023603)) (node (lf 11745222791) (lf 136352328261800) (lf 68725987057755) (lf 3227907)) (node (lf 14698111123) (lf 35738289045536) (lf 123709622460577) (lf 10939924496)) (node (lf 127004935774343) (lf 745549) (lf 1925227) (lf 123157382692916))) (node (node (node (lf 2483200005) (lf 138555109113976) (lf 2483200005) (lf 2483200005)) (lf 106114751766697) (lf 121510599237781) (lf 136904835801273)) (node (lf 3025491222364862709779) (lf 4362575931) (lf 139103322218715) (lf 3309863)) (node (lf 999887088542466190) (lf 1614019) (lf 486445941139456036) (lf 1376291)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 16980484325) (lf 15772155968))) (node (node (lf 4764803079) (lf 12148170899) (lf 9076798002144061571270) (lf 17114816731)) (node (lf 696341) (lf 139101174472891) (lf 69825364451415) (lf 3227973)) (node (lf 123708011454609) (lf 125908377182341) (lf 61029808136231) (lf 15302156388)) (node (lf 3288703013) (lf 6376005711) (lf 17114718439) (lf 1597547))) (node (node (lf 1140924421) (lf 846776247694688404) (lf 6241869907) (lf 139104060407996)) (node (lf 5838659603) (lf 8523341883) (lf 17114587355) (lf 3318163)) (node (lf 99517413531813) (lf 963883583311200390) (lf 1908841) (lf 1597608)) (node (lf 15906218125) (lf 53331750395921) (lf 130857723298000) (lf 123159664394326)))) (node (node (node (node (lf 1335429) (lf 139653278580836) (lf 1335429) (lf 1335429)) (lf 8781505959783715618958) (lf 14698586323) (lf 1859795)) (node (lf 1187857) (lf 8254890043) (lf 8389369947) (lf 3326211)) (node (lf 4093911061) (lf 106115557171361) (lf 1013431976714698912) (lf 9664225296)) (node (lf 92919941079177) (lf 1695949) (lf 1007723) (lf 15772057652))) (node (node (lf 10000343173) (lf 11879686289) (lf 990910679573217428) (lf 1121531562716496056)) (node (lf 10403111059) (lf 8389107771) (lf 139103322218701) (lf 3260715)) (node (lf 1318945) (lf 1613893) (lf 130307766132933) (lf 12885426211)) (node (lf 483375) (lf 3984911095072614285324) (lf 16980484269) (lf 14227767363))) (node (node (lf 9597689991) (lf 33538661720085) (lf 9076798002144061472918) (lf 68727732019293)) (node (lf 3556941829) (lf 139101174472877) (lf 12913288357382577635406) (lf 3195211)) (node (lf 319523) (lf 1630279) (lf 495453140528185382) (lf 1925155)) (node (lf 4094009381) (lf 7449862223) (lf 17114718383) (lf 16913031292))) (node (node (lf 92918464454789) (lf 4228177943) (lf 4501428942933745877018) (lf 69827176546366)) (node (lf 117657878806662) (lf 140200686117051) (lf 17114587343) (lf 3309933)) (node (lf 125905424130181) (lf 4765294601) (lf 8121032805) (lf 15302197348)) (node (lf 4228259887) (lf 123709085573265) (lf 130857454665904) (lf 15772336214)))) (node (node (node (node (lf 1597575) (lf 138553901154406) (lf 1597575) (lf 1597575)) (lf 1369121227842879504) (lf 1744981) (lf 17114800375)) (node (lf 7674638247921714299016) (lf 12685107355) (lf 68725987057741) (lf 3244303)) (node (lf 414364153214615564) (lf 869299194305052832) (lf 6913040483) (lf 123154966773776)) (node (lf 128105521160357) (lf 1695939) (lf 2056427) (lf 12885450816))) (node (node (lf 11074117765) (lf 12953460881) (lf 52232641470535) (lf 8389615707)) (node (lf 7748434236364146507923) (lf 4362575917) (lf 1135030266232520908) (lf 3211569)) (node (lf 6510092321) (lf 6778691653) (lf 1044961022799544484) (lf 1335363)) (node (lf 1532077) (lf 14832738501) (lf 9298226494919463764140) (lf 15033172035))) (node (node (lf 11208351879) (lf 32988905898004) (lf 136904298930391) (lf 68727664902204)) (node (lf 98966046916740) (lf 1135012671898730668) (lf 123710025162959) (lf 3342667)) (node (lf 1368227) (lf 5839052807) (lf 127008828350631) (lf 16644333688)) (node (lf 12685025453) (lf 14966972615) (lf 131407143362735) (lf 123159530176596))) (node (node (lf 9887797121270329483268) (lf 4161060886) (lf 14832853147) (lf 1148555360443678910)) (node (lf 2214764553) (lf 17114325179) (lf 53332555735073) (lf 3285391)) (node (lf 8412490009117514285188) (lf 5436383241) (lf 16712016103) (lf 16644374648)) (node (lf 7449468967) (lf 14027432081) (lf 1007667) (lf 125359358771296)))) (node (node (node (node (lf 1089541) (lf 16912449643) (lf 1089541) (lf 1089541)) (lf 11879702697) (lf 46734747664404) (lf 17114783959)) (node (lf 1204243) (lf 16845856923) (lf 6241820749) (lf 3326245)) (node (lf 12819112087) (lf 565315) (lf 1876069) (lf 15771762704)) (node (lf 6789194545579406164104) (lf 1053962173398220994) (lf 13429788191944845590604) (lf 123158187999296))) (node (node (lf 13221798021) (lf 3557187603) (lf 51682885550102) (lf 114248139091603012690067514)) (node (lf 5704425491) (lf 68723570810925) (lf 69825498701915) (lf 3277119)) (node (lf 53330676293649) (lf 55531042021381) (lf 57731273252903) (lf 14362632278)) (node (lf 1925295) (lf 14832738445) (lf 69826438094895) (lf 15435874371))) (node (node (lf 7305658333200028598407) (lf 103915996881045) (lf 136354476007638) (lf 139105000063196)) (node (lf 5838659603) (lf 69823350956091) (lf 15101321423) (lf 3277139)) (node (lf 55528894341157) (lf 98531217821735768159698950) (lf 8781695141208057757862) (lf 17046986878)) (node (lf 11611185293) (lf 8781650092566125265038) (lf 16040927409) (lf 15772319828))) (node (node (lf 9731956871) (lf 136902151184553) (lf 16846119067) (lf 9408965512754617893054)) (node (lf 2147663880) (lf 35738356260897) (lf 53332488618016) (lf 3187075)) (node (lf 6912532487) (lf 57179973926920) (lf 15638241449) (lf 12080144436)) (node (lf 11879702695) (lf 5839167571) (lf 67076786634802) (lf 136354475212896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772450916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 6107586579) (lf 2056419)) (node (lf 13892706439) (lf 1531963) (lf 6510321755) (lf 3252619)) (node (lf 14698373275) (lf 35738154827808) (lf 1013431976714764496) (lf 11275468816)) (node (lf 127005338427527) (lf 647235) (lf 893035) (lf 125356405981236))) (node (node (node (lf 4630683653) (lf 139654620758136) (lf 4630683653) (lf 4630683653)) (lf 11879686313) (lf 119311307415701) (lf 136905708339416)) (node (lf 10134659219) (lf 68723839311931) (lf 139103053766869) (lf 3162411)) (node (lf 999903581619568782) (lf 1630403) (lf 468429893160960036) (lf 1376419)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 15906676941) (lf 136352327729216))) (node (node (lf 2617434119) (lf 12550824083) (lf 8191327264458147414166) (lf 17114816699)) (node (lf 3556941829) (lf 139100906021045) (lf 69825364418639) (lf 3211591)) (node (lf 123158188531856) (lf 954875284410613892) (lf 495453140528414790) (lf 15435874339)) (node (lf 4094042157) (lf 7449747535) (lf 16040911055) (lf 16643981379))) (node (node (lf 73733) (lf 846777897163456660) (lf 8255152219) (lf 2089087)) (node (lf 5838659591) (lf 8523341871) (lf 140202699579599) (lf 3342691)) (node (lf 125905692598437) (lf 1035941177349128326) (lf 66527500755045) (lf 14228455508)) (node (lf 8707709976289488437388) (lf 6510223377) (lf 130857723297968) (lf 125358687682646)))) (node (node (node (node (lf 1597573) (lf 15435915366) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 14295916691) (lf 1859763)) (node (lf 44533509398541) (lf 4228341787) (lf 53332555767885) (lf 3350935)) (node (lf 6241394709) (lf 7121298999747529801888) (lf 1013431976446263456) (lf 13087408144)) (node (lf 101716705222823) (lf 1679555) (lf 1941739) (lf 136351522422836))) (node (node (lf 11074084997) (lf 106114751733905) (lf 972894631594852500) (lf 136904768684216)) (node (lf 12013723795) (lf 35738221977645) (lf 139103053717709) (lf 3309867)) (node (lf 270353) (lf 5704884293) (lf 128108474179749) (lf 12886237248)) (node (lf 10994736881380318609442) (lf 14027432133) (lf 15906480301) (lf 14228676692))) (node (node (lf 10134560903) (lf 32988906012708) (lf 9076798001593970114710) (lf 68727731888189)) (node (lf 5704687637) (lf 139100905971885) (lf 123710025195735) (lf 3244363)) (node (lf 417827) (lf 5839118407) (lf 495452590436827174) (lf 1335403)) (node (lf 7315234853) (lf 14027448519) (lf 16040714415) (lf 17046683715))) (node (node (lf 79174032212100) (lf 4161159206) (lf 14967087323) (lf 69827176415294)) (node (lf 2214780949) (lf 12953575599) (lf 1843297) (lf 3342701)) (node (lf 125906229502117) (lf 5436399625) (lf 15638257893) (lf 15436415078)) (node (lf 7449485359) (lf 14027448465) (lf 129757943038128) (lf 136353804124246)))) (node (node (node (node (lf 1335443) (lf 139653412798566) (lf 1335443) (lf 1335443)) (lf 1369129474381414416) (lf 51132995510293) (lf 16712130791)) (node (lf 7674638256168252850316) (lf 16845873339) (lf 6510321741) (lf 3178789)) (node (lf 10805797015) (lf 869299194036617376) (lf 106993846205060452603936802) (lf 125353990062096)) (node (lf 128104447385737) (lf 1794255) (lf 1941613) (lf 13087801408))) (node (node (lf 13221601413) (lf 1466419) (lf 51682885648454) (lf 8389615675)) (node (lf 1220629) (lf 68723839311917) (lf 1135030266232471756) (lf 3244337)) (node (lf 4362346513) (lf 5704818693) (lf 1062975421309026468) (lf 1597603)) (node (lf 1925293) (lf 15906480325) (lf 1957999) (lf 15033983072))) (node (node (lf 13355835527) (lf 103916265447589) (lf 136904298930389) (lf 68727664771132)) (node (lf 116558232961156) (lf 1135012671898681516) (lf 140202833862871) (lf 3178833)) (node (lf 1466531) (lf 6912794631) (lf 131407143297191) (lf 16912449571)) (node (lf 11879686285) (lf 16040714439) (lf 9372022478413690945710) (lf 125358553464916))) (node (node (lf 95117487743109) (lf 106115288703145) (lf 16846151899) (lf 1148555360443547838)) (node (lf 17593662603272) (lf 17114325167) (lf 53332622934096) (lf 3309935)) (node (lf 8412526040113556504708) (lf 57179973926980) (lf 15638257833) (lf 16912810108)) (node (lf 4228243471) (lf 15101206673) (lf 811091) (lf 126458870415456)))) (node (node (node (node (lf 1409359877) (lf 16913358972) (lf 1409359877) (lf 1409359877)) (lf 106114751783057) (lf 414377900465750036) (lf 16577781975)) (node (lf 1543675923) (lf 9224227824150620029082) (lf 8389369941) (lf 3162407)) (node (lf 12819112079) (lf 581699) (lf 55531981545509) (lf 136349106503696)) (node (lf 8560118009301034123428) (lf 1679437) (lf 13429720636300764741676) (lf 125357211287616))) (node (node (lf 1105927) (lf 483379) (lf 119311441748167) (lf 17114833147)) (node (lf 3556941843) (lf 8389107765) (lf 53332690001999) (lf 3309887)) (node (lf 12953329809) (lf 97926681115943859833552900) (lf 61029808365639) (lf 15033172003)) (node (lf 1532067) (lf 15906480269) (lf 13503584176538450182222) (lf 15436636262))) (node (node (lf 1122313) (lf 846777897163571364) (lf 136354476007636) (lf 139105000063164)) (node (lf 188423) (lf 4362592303) (lf 17114603743) (lf 3211615)) (node (lf 55528894275589) (lf 127008023109831) (lf 9076843046387410583718) (lf 12080971828)) (node (lf 15906218149) (lf 1712209) (lf 16040730801) (lf 136353669906516))) (node (node (lf 113809185431687) (lf 105565532881064) (lf 9224371956933029675162) (lf 3162371)) (node (lf 2147647496) (lf 35738356162593) (lf 123709890961617) (lf 3219847)) (node (lf 10847144907794593103878) (lf 57179973910536) (lf 136904835899561) (lf 13087703092)) (node (lf 12819243183) (lf 6107603027) (lf 2056439) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10da31ec58d0c79 0x12fc21b482b86a6 0x32c07c482d86b2 0x20c6319866e905f) (w 0x1062419c3fd0871 0x70241ac6530be6 0x19ba176c2ed05e2 0x32c12848378be6)) (q (w 0x111241dc2391073 0x10f241ec61d09ce 0x38c07c483f86a6 0x1e403f80949083) (w 0x1824339407f873a 0xec1a448438c06 0x1974215842d0b4a 0x3f2422c40d0c82))) (q (q (w 0x17d4138484780d2 0x1374269839c9093 0x21362fd84389097 0x213e32e86090859) (w 0x1972428c23904e1 0xff420d48538c7e 0x215e30e844890ab 0x111e22386030899)) (q (w 0xac4226c0c304a1 0x216e101818a90b3 0x21763c888530f25 0x217e3c885a50f0d) (w 0x21863f085a50fad 0x1ea2431c5ff0cb9 0x702432c7ff0286 0x151a433c2eb05de)))) (q (q (q (w 0x18fc33048698a2a 0x1ff40a187a690d7 0x21be2d2885290db 0x21c63bc87770eda) (w 0x702439c6ff0d99 0x1bfc354487585ee 0x102c275885690ef 0x21e63c187810f26)) (q (w 0x149a43dc2f30ced 0x1694298487d8bee 0x220626c844890ff 0x197a441c5f30cd5) (w 0xb8433748858c7e 0x22260c2805c910f 0x982445c5670fe9 0x8940e0488d8c0a))) (q (q (w 0x7dc0f9826e911f 0x7de118831883e7 0x1fca448c23904a5 0x1992449c6150c32) (w 0x182c32f48958b4a 0x1abc37286d2912f 0x70244cc1af0716 0xb1416685910b9a)) (q (w 0x227630c862a9137 0x227e068824504c1 0x1982450c2310621 0x1a3c35848a38596) (w 0xbb418846b1835e 0x149a452c2cb02ca 0x190c0e048a78bf2 0x74e0e981c09153))))) (q (q (q (q (w 0x1f263aa87c90035 0x18a2455c5ab0cc9 0x9ec31448ad8c2a 0x5ac11881a6915f) (w 0x54c0aa81a29163 0x22ce2cb86648347 0x179231cc6390cdd 0x190423f48b58b4a)) (q (w 0x48e0548122916f 0x107245cc4ad0a0d 0x1abc0d748bb8bf6 0x22f6255886a8d5f) (w 0x8e445fc2b104a1 0x126415f86569183 0x231611c82509187 0x195a463c5970bd1))) (q (q (w 0xb8418248c98c66 0x2336170826e9197 0x1a9a467c2b31191 0x1d40d786910dfa) (w 0x234632486128d23 0x942469c5f50cad 0x130421b48d58bf6 0xe2c43986f091af)) (q (w 0x17d444348d98b82 0x237609e84fa91b7 0x17b246fc63f0ce5 0x1bec34248e183fa) (w 0x239600386ab11c7 0x239e16382cf0381 0xe2c00388e30d9d 0x23a611c824e91c7)))) (q (q (q (w 0x1062475c5f10a49 0x8e413748ed866a 0x49414c82f891df 0x1a3c34642f98252) (w 0x1a3e12280b48d1b 0x194a478c0b70841 0x17dc29148f38b2e 0x23ba47bc41911eb)) (q (w 0x190430948f985c2 0x124c067841a91f7 0x194c2cb85e691fb 0x9ba480c63311ff) (w 0xacc32b49038bea 0x241e2758672920b 0x1e7a484c13b09f1 0x169c298490b866a))) (q (q (w 0x243e2488908921b 0x185c313844108b1 0x244620a855309de 0x179c1e785af0739) (w 0x63c489c3270bda 0x62448bc1c1122b 0x191432382030c52 0x2444339867b0b2a)) (q (w 0x154c02d81550c2e 0x7642f249118aae 0x110433949198bda 0x19ec22086269237) (w 0x247e2298626923b 0x24862f289190b69 0x19140e089150c51 0x16c0aa81890b2a)))))) (q (q (q (q (q (w 0x248e1ea8364922b 0x80c17a89150ce6 0x2456219805b064e 0x7f4492c18f0311) (w 0x248e491867a924f 0x10cc02d8327122a 0x24562ab85530c2e 0x6243228647122d)) (q (w 0x110410187dd0ce6 0x16c0aa891d123e 0x24a632381c0922f 0x17b448c867303fa) (w 0x1fb41b283cf07aa 0x24543148627122e 0x55430b83271222 0x24462ab855300b6))) (q (q (w 0x17b248ac2b3060d 0x23864708155124a 0x130448bc0e30879 0x24ae1e785ec924b) (w 0x6240fe892d86ca 0x24be02d8155064e 0x24ba496c3271259 0x24b2498c5530aae)) (q (w 0x155c02d8931031e 0x23e43cc49318aa6 0x5e413d827d0f02 0x24d611b88cc9267) (w 0xe74095847d0c26 0x7f42f685e70766 0x5540c482050406 0x185c19387dd02f2)))) (q (q (q (w 0x15542ab855300b6 0x230c3c049339266 0x18cc499879904f2 0x10fc22084430fc6) (w 0x189c498835f123e 0x230a498c5530c2e 0x138c22449338c66 0x24561078914926f)) (q (w 0x3f2498c9111261 0x24c4314493981b2 0x13f2498c5530c2e 0x18cc329493b87be) (w 0x63c4808792927b 0x154c30b862904f6 0x14ca49fc4910aae 0x155c48048f391e6))) (q (q (w 0x20ea480c5530922 0x24043d589418566 0x18a40c7827d127e 0x1a480c5530c2e) (w 0x106a342c6870d0a 0x24043bc46878bf6 0x108249fc9311222 0x7f447f4943866a)) (q (w 0x25160aa818891ff 0x155c2a9805b11fe 0x251e4a1879e91ff 0x24fc248863311fd) (w 0x23fe49889111202 0x250a343c68704a5 0x16d2480c0cb0922 0x24462f385ed0766))))) (q (q (q (q (w 0x165c498c32d1069 0xdea49fc5330a6a 0xa8432b4949866a 0x253606c82749297) (w 0x1e1a468c41111a1 0x36407c494f866a 0x254e1d4865292a3 0x7024aac20f0609)) (q (w 0x32c21049578306 0x256e065889092b3 0x13f2472c8e5035d 0x17d4128495d87ce) (w 0x241415980cb12bf 0x25863b0875f120b 0x91e32382470c25 0x9ba355c6ab035d))) (q (q (w 0x17cc32949638bf2 0x17c429149658836 0x1b3e367838a92cf 0x1c8a4b4c2c30381) (w 0x17cc32b496b87ce 0x25624b7c41912db 0x246c3134959866a 0xf7c470491b8c7e)) (q (w 0x16c314813309fa 0x25c602f80fe91c3 0x154c30b849311c1 0x169429948e18aae) (w 0x25d645d825292e7 0x18a24bbc0cb04a5 0x1a4383497984fa 0x25f62d9853292f7)))) (q (q (q (w 0x10824bfc6170c51 0x17d43374981818a 0x261603380fe9307 0x1a4c3c48f0831) (w 0x106a33fc6810cfe 0x38c21d46818926 0x262e24988549313 0x13e24c6c49309f1)) (q (w 0xff44c4498f8266 0x24a62ca89289323 0x13e24c9c0c50835 0x37c07e49958972) (w 0x266609f830e932f 0x249a4cdc63f0ce9 0xff421d492782aa 0x1e64229892e933b))) (q (q (w 0x267e1938364925f 0x16ac1ce893511f5 0x247c21f87e30bce 0x5e4193892b133e) (w 0x23842aa855700b6 0x24bc2a986170c4e 0x80c0fe81831336 0x189c4708557037a)) (q (w 0x1f8a21fc5530c2e 0x246c3cc878111f2 0x9ec0c7892d123e 0x23842ab805b02f2) (w 0x6242a986170c52 0x10fe02d8155087e 0x24b22aac23904e5 0x249c3b3862708a6))))))) (q (q (q (q (q (q (w 0x185c314843f12f2 0x23842ab855300b6 0x246e02f80fc887f 0x9ca495c05b1289) (w 0xd34496c43b0bf6 0xd1429a492f81c6 0x251626084f8926b 0x3fa4bcc8ff0fc1)) (q (w 0x21dc36f49a1818e 0x23844bc4877835e 0x234c12848e1887e 0x268e071892c92f3) (w 0x23724d2c3e709f5 0x13043bc48dd87ce 0xbd433e49a78ed2 0x1fc40bc89a29353))) (q (q (w 0x10fc1a6835f11fe 0xc9c48f8364887f 0x16c2a988e1087e 0x36413943658c2e) (w 0x238615f8838887f 0x195a47fc0a90249 0x102c22449ab8922 0xa7414d8612935b)) (q (w 0xe2c43986de935f 0x26a24d8c4cd10e7 0x81404549a98c8e 0x25a616489689367) (w 0xb5a4dac5970cb1 0x248a169c2d3036a 0x5540c48203123a 0x24a20c4c05b064e)))) (q (q (q (w 0xb5e2ca86451226 0x137c339491d82aa 0x249c0c48183123a 0x16c2ab86170aa6) (w 0x248c48b87e49247 0xd3448e86730972 0x6240c1805b124e 0x185c2a9855706ca)) (q (w 0x13ac16b8672923b 0x6240c1891d02aa 0x154c02d8617124e 0x154c30b86290aae) (w 0xb5e4c887e28313 0x1fca48ec6170c4d 0x247422a845705ae 0xd940c48801069a))) (q (q (w 0x56c12a41898aa6 0x154e2f9841c85af 0x247629a83b70a65 0x2102491c3cf0a11) (w 0x26de06289278262 0xc1a4dcc40b085d 0x195a4ddc2b90262 0x127c42a49bd893e)) (q (w 0x17b41d985e6937f 0x18b6229862c9383 0x151a4e1c35f08b1 0x25a24e2c43b0bee) (w 0x271e18b8313043e 0x18a24dfc0c5137d 0x115444e49c98af6 0x272e1108316913b))))) (q (q (q (q (w 0x106a4e6c0810131 0x115c31549cf893e 0x274e2ba862893a3 0x174c0e049d58c2e) (w 0x276626a844493af 0x276e20884cf0889 0x25a24eec0d901ed 0x19da4efc2cb103e)) (q (w 0x8ac18c49e189be 0x2796485841c93c7 0x97a4dec6331379 0x279e0da824302ea) (w 0x27a62dc85bb1131 0x278a4f5c5f70a95 0x1e3442549e38592 0x8ac433484b8efe))) (q (q (w 0x143a4f6c3130632 0x135428749ef89b2 0x7f418b49f187d6 0xb244b4886713e7) (w 0xc64114886693eb 0x20410649f78626 0x27d4433821f13f3 0x27d64fb82c912d2)) (q (w 0x26b24fdc9eb0875 0xbc13349ad88a2 0x169432f49fd805a 0x28061a9843a93ff) (w 0x4a20e9c1ff03a5 0xc429a4a03810a 0x281e3038674940b 0x97a4e5c2ed1395)))) (q (q (q (w 0x17143394a098c1e 0x283630782629417 0x156a346c68d000d 0x187c2af4a0f8c36) (w 0x4a2508c5190ade 0x1f404c4a138102 0xb560dd82d4942b 0x17b250bc17104c5)) (q (w 0x14542a44a1987d6 0x287626b88569437 0x152a50fc5a50a6d 0x288e1a98a218a2a) (w 0x19d2512c35306f5 0x219c18b4a279252 0xd4c4ce4a298286 0x4400480d69457))) (q (q (w 0x28be255842c945b 0x702518c2011251 0x1562519c2cd058a 0x18cc3364a358a32) (w 0x19dc2e68928946f 0xb6433b4a398cf6 0x26a443a8a389477 0x14da43ac61b0b8a)) (q (w 0x28fe32e8a3d8c0e 0x24a40e082f50ced 0x19e42ff867a9483 0x19ee19a880a8cf3) (w 0x92202ac0551365 0x16442eb424982ae 0xd9e19383668baf 0xd1a28dc32b0a35)))))) (q (q (q (q (q (w 0xc941a44347864a 0xd2e192834a8693 0xda20c5c1550315 0x163c2da4369864e) (w 0x5d60a981748b6b 0x5da0b9c15302e5 0x55442d417782a6 0x247e30c891e90b7)) (q (w 0x74a316c6190c59 0x161c2ce41d382a6 0x168e2c385a28b3b 0x167a2d0c5870b41) (w 0x5340bf459f8b0e 0x1026190840882ff 0xd7219fc31d067d 0x52c0b0435d863e))) (q (q (w 0x170e2c485c282c3 0x17022dfc5890b7d 0x162c28b45c18b12 0x58e0a581628a2f) (w 0x244a4d9c5691445 0x6fc4f341b7836e 0x279e09f89f69227 0x27a2422c39b1089)) (q (w 0x4fc4fa49e98b12 0x22960a988a493eb 0x1a03fc01500fd 0x1a0c003468b8d16) (w 0x1e34480068d07 0x6ba344c6a7035d 0x1ab40d746a78d52 0x1aa6365838a835f)))) (q (q (q (w 0xe2a356c6cd0715 0x1b4c1c546cb8da2 0xe2e36a838a8d9b 0x1022368c6db0811) (w 0x1b9c28b44098dba 0x18f6380863c8a2f 0x1a2234fc6fd0d3d 0x1bf435446898dfa)) (q (w 0x1a0e37f86828d53 0x1ab2353c6ff0d4d 0x1bec34c46ad8dfe 0x1a8e37d86a28d33) (w 0x1b42362c6fb0d89 0x1bd400346d18df6 0x6be37a81ae800f 0x1b62365c6f50d95))) (q (q (w 0x1b9437146d38dca 0x1a2e372868a8dab 0x1a72366c6e50d99 0xe5400d469d8d82) (w 0xca6194801a872b 0x6a192c3250035 0x1f1400d46c18e66 0xc6e18d801a8db3)) (q (w 0x6a193c3270035 0xe3c00d432b8656 0xe6e1cd801a871f 0x6a36dc7650035) (w 0x1ebc00d46dd8f76 0x1b963cb801a8dc7 0x6a373c7cd0035 0x1ecc00d46f58fa2))))) (q (q (q (q (w 0x1bf63df801a8df7 0x6a37fc7b70035 0x1c3c00d47018efe 0x6600c839c8037) (w 0xe72387c7370739 0x541ce400f801e 0xe763a8870e802b 0x1b0228dc1590a35)) (q (w 0x1d3c36c46c18292 0xc6e39a831a8db3 0x145a195c1590655 0x1c9c36d451782a2) (w 0x1b763a286dc8db7 0x1b92371c7390dc5 0x1d6437346e58e5e 0x1bd63ae86f48dcf))) (q (q (w 0x1bf237dc73d0df5 0x1d0437f46fd8e92 0x1c0639587008dff 0x211200dc7050035) (w 0x9dc45247058722 0x1fe004807e8e1f 0x1cce11e823b11c9 0x3c00a80190f91)) (q (w 0xfc42f247379036 0x78c33047518b4e 0x1dfe12282628ecb 0xd4c3c4479782d6) (w 0x10141aa86848f5f 0x20323d9c439087a 0x5a413147b7866a 0x1efe2b6880c8f77)))) (q (q (q (w 0x141a3e2c56d0fad 0x15b43c347cd87d6 0x206e2b6880a8fa3 0x19dc33c81d51461) (w 0x13ac17983170626 0xcb421848458c3a 0x27de2db866c914b 0x90c511c03904bd)) (q (w 0x17c432949139226 0xffc4714a318a4a 0x124c4c048e38802 0x291606280fe9487) (w 0x17dc133815b0a4d 0x291e2108419016e 0x22a2524c8bb04a1 0x766332866103b2))) (q (q (w 0x22a630c84530c55 0x5d2525c63f0ced 0x97c130803903be 0x5d633286610c16) (w 0x244e121891304c1 0x8a6114821f0381 0xc3a526c0db0d09 0x12f431c4a4f85b2)) (q (w 0x294606080fe8c73 0x9c2529c0e90169 0x1bb42d14a5581de 0x90413845a38d9a) (w 0x106252cc0db14af 0x12f427c44838906 0x18742758a4a94b7 0x297e30e8a4a94bb)))))))) (q (q (q (q (q (q (q (w 0x9c2530c4e10e6d 0x190c3304a638bf6 0x13ac1798a5e94cb 0x296e2438a5a94cf) (w 0x3e2534c3b900f1 0xc6a535c0db0172 0x1982536c0d101a6 0x34c2164a6f8776)) (q (w 0x13a4271873694e3 0x29d605c868a94e7 0x3c00a80190dc9 0x3c00a86f494ef) (w 0x120420d4a799046 0x29f6179831494f7 0x293253fc5251019 0x124427e4a4d81be))) (q (q (w 0x163432a881c9503 0x6bc35e4a838b0e 0xc520d7c28905d2 0x163432946bd85b2) (w 0x195c31a89b0950b 0x8fc2fe4a879192 0x2a2e31b86569513 0x187433e4a8d855a)) (q (w 0x3a407587c8951f 0x7b40f7866c9523 0xc8418e84189527 0x19b42db85ea952b) (w 0x2a6605b80fe952f 0x168254dc28504cd 0x23da54ec6a90dd2 0x161c54e4a9f866a)))) (q (q (q (w 0x2a861a6837c953b 0x7b40f589031525 0x2a8e34486b29207 0x168236bc6a90dad) (w 0x7ac13a4aa58396 0x161c5424aa783da 0x2aa60e38658950b 0x2aae2cc833b11ed)) (q (w 0x29f2545c2a71515 0x259c3294aad827e 0x195a557c5990742 0x13ac3d54ab18572) (w 0x2ad6024854a9567 0x2ade0f781eb1435 0x238a55cc5150a49 0x2a5420d84210676))) (q (q (w 0xf241e685469577 0x2ad60238ab4957b 0x1ada55fc4eb0ced 0x13ac4144ac18d0a) (w 0x2b162e285ec9587 0x1b3a563c5150a45 0xeac54e4ac987c2 0x1b3c05c86849597)) (q (w 0x9943058660959b 0x2a9435886ee959f 0x16243354ad18b0e 0x53c4664ad38b1a) (w 0x18ec3374ad5829a 0xeac2914ad785ba 0x2b6e2e2867895b3 0x10c256ec5151569))))) (q (q (q (q (w 0xa841814adf8816 0x13ec1e3866a95c3 0x71c32a4ae38986 0xb741814ae58b36) (w 0x259e4b3865495cf 0xdfa574c03d0649 0x23ac5724aeb87ce 0xf8c1c548eb8b36)) (q (w 0x6400a86dc95cb 0x72c5544aed801e 0x2bbe2e2867c9553 0x277a578c0d30dcd) (w 0x28524efc2cb0eb2 0x54c5744a15827e 0x29de3d28a7695d3 0x2a1a579c15b0a55))) (q (q (w 0xe9447b4a878542 0x2b0c43d4af58742 0x18c433e4af79052 0x2bee144827095f3) (w 0x148a57ec61d10f5 0x19b257fc5870b16 0xed425a4b018c76 0x172c46f4b03885e)) (q (w 0x2c1e2d68884960b 0xfbc04b4b09859e 0xd7c1ee4b0b8106 0x13a404183ef0b8e) (w 0xe841d28834961b 0x1b34376859e961f 0x1702589c1d11623 0x18d432b4b158df2)))) (q (q (q (w 0x2b9e1538ae6962f 0x1bea58cc2e30609 0x1fb400c800f002a 0x2c761f184fc9637) (w 0xc0a58fc2a11191 0x13e2590c2a705b6 0x181c33e4b238932 0x2c9e205844e964b)) (q (w 0x1062594cad71131 0x236c1384b2b87fe 0x2cb61768a3891b7 0x8ac11082ed144d) (w 0x2cbe19c837a944f 0x1f7a598c5150a4d 0xe943294b33948a 0x8d409f8314966b))) (q (q (w 0x3641a68446966f 0x156410381c09673 0x16b430386430abe 0xd2259dc6650cc2) (w 0x2cf6216842f076a 0x12d259fc00b01a2 0x15d448f4b41872e 0x2d16321865e9687)) (q (w 0x29025a3c3c509f1 0x2c2452f88df0412 0x2d2e17088309693 0x70447385ad0cbd) (w 0x2d3e196837a969b 0xed45a8c00f0691 0x156a5a9c42d085e 0x15d42e286730c0e)))))) (q (q (q (q (q (w 0x19cc303855896ab 0x2d542e2836516af 0xbdc51c4b558aea 0x2d6e24c8ab096b3) (w 0x12f43664b5d8c62 0x12f43674b5f8986 0xf8427d4b618986 0x120e1ff848296c7)) (q (w 0x29e258ec48f1639 0x10b253cc8230032 0x2d6a5b2c40b08a6 0x13ac3e74b5b8c66) (w 0x2da624884f896cf 0x2dae27184e914ed 0x27d44e3820912d1 0xc424e3c13f13ce))) (q (q (w 0xf9427e49f585e6 0x8ac11081c087cb 0x55c0a9825e96db 0x2dc658482ec96df) (w 0xc425b9c60b04c5 0xd342274b7596da 0x157a5bcc0d916ef 0x25ba5bdc44f0c1a)) (q (w 0x2cb2523ca470542 0x271c38b4b7d89d6 0xae41814717900e 0x2e06068832696ff) (w 0x236a5c1c6350ca5 0x12e427d48db85c2 0x164e2c9851a970b 0x2212511ca2304c1)))) (q (q (q (w 0x25342234a6f94de 0x104e2098328929b 0x18aa5c3c6330cd5 0xbd433a4b8984f2) (w 0x8b411189290382 0x24862e589209717 0x2e362d584af10a5 0x2e3e2e682f70ce9)) (q (w 0x17b25c8c07d0121 0x18543134b8b9716 0x2e5621482649727 0xf9c5cbc49909f9) (w 0x2dd25cdc1391733 0x1b241ae49139226 0x2bae0348aea96eb 0x2e761bb83c909f5))) (q (q (w 0x2e725cfc69d02c1 0x18c07e4b9d87c2 0x2e8e06289ce9743 0x2ade16f8ab70609) (w 0xcc45d2c5990a45 0x2ea654a87ac974f 0x26a4113821d0381 0x1a8c0bf4bab8bd2)) (q (w 0x2ebe1db8348975b 0x2ec61bb806306b9 0xdfa5d9c35106ed 0x2af427d4bb19762) (w 0x2eae2e28baa976b 0xcee2cc833b1069 0x85241acb4709f9 0x62c0d04aa39546))))) (q (q (q (q (w 0x2ede42d81a0968f 0xb7c5dcc17b04dd 0x2ef60be82729777 0x1abc355868b149a) (w 0xf1c1e18546977f 0x2eaa5dacbb51783 0x1bc42e14bab8aee 0xc7c18e83769787)) (q (w 0x2640158096978b 0x84e1098306978f 0x5825e4c4e10889 0x3242104bcb839e) (w 0x6242ad433d867a 0x62630a86670ab2 0xd9a5e6c2b30ca9 0x15462a88bcf87ae))) (q (q (w 0x12ce25b83910965 0x1e225bc1391349 0xae04b80990056 0x1e25e8c1351319) (w 0x2640eb8033077a 0x169432e40338126 0x186c2e28a2683af 0x2f5614a810897a7)) (q (w 0x14545ebc5970a45 0xc442ed888497b3 0x176e4cd85cd1466 0xd9a5edc5ad0cc9) (w 0x112c5eec44907aa 0x278c176831297bf 0x2f8e2b5876e97c3 0x14ca4f5c9eb1055)))) (q (q (q (w 0x156a5f2c5a902de 0x14ca1b2c55906ca 0x14642984be78a32 0x102c2254be98ae2) (w 0x2fb60bc89b297d7 0x2fbe06980d10db5 0x26025f8cb710bb5 0x18544e44981866a)) (q (w 0x15c428c836497e7 0x15c43144bf58c2e 0x73c54e4bf78c2e 0x169443189c897f3) (w 0x2fee34c86ce90c7 0x292a5fec35306f9 0xcd42934bff8c2a 0x4fc114830e9803))) (q (q (w 0x301625586649807 0x13e2603c49f1301 0x302e2428c098976 0x2aa615b8aa9060d) (w 0x303623184690835 0x303e0a6814f04dd 0xde4608c0690e19 0xc7418f83df07ee)) (q (w 0x304660880fc9827 0x3056190831f1311 0xc74190849f0831 0xc84065841c982f) (w 0x9dc0fb4c19863a 0xc4c14c81d283ef 0x31420e41d38632 0x307618e83211837))))))) (q (q (q (q (q (q (w 0x307e215803b0859 0x3e2610c1331489 0x30960628c238266 0x1ed2613c2b91379) (w 0x36408b8c250a16 0x2b418d8c1f0f5a 0x11d430c84790892 0xc745214c2988f6)) (q (w 0x30b609984fc9857 0x114c3da8c2b0f59 0x2a52614cc2908aa 0x30c07c4a958922) (w 0x3e2618c133185f 0xf7c1bc4c338276 0x30de20e87ac986b 0x1d8a61ccc150f61))) (q (q (w 0x2a543d64c3b8b02 0x30a66148c38987b 0x19e261fc2b91191 0x22c43dc4c418b9a) (w 0x15942b6805f0ec6 0xc7418f837706f2 0x310e2288c389163 0x30743d68a6d085a)) (q (w 0x352622c47508f6 0x10b421580a90076 0x1ec2623c47508f6 0x50c2854c499312) (w 0x1df460c87ad1886 0x311623a8479188a 0x1984625c2a10899 0x1f3a627c7cb189b)))) (q (q (q (w 0x313c57ec63315fa 0x8e460a87b10bfa 0x11e423e83230642 0x252c1324c5188ea) (w 0x8dc0828ae90932 0x2bf419183210bfa 0x1eb43d88a6d0862 0x11ec23e8a95182a)) (q (w 0x1f2a4a5c47508f2 0x31443be894b1146 0x31143da847508fa 0x1ee42b685229297) (w 0xc8c18e85970b4a 0x11d423e865d188b 0x21d43de4c518f96 0x148c17085670f9e))) (q (q (w 0xc743e187350606 0x165c2d287b90646 0x19741508c5383c6 0x11d423c847d0cc2) (w 0x315e1fb850c98ab 0x1f1a62ccc190ef9 0x1eb2614cc2918a2 0x29c46234c51982e)) (q (w 0x11ec60b87ad1886 0x41418d8c2908ea 0x316e2b58bc4988f 0xc0c26682df10ed) (w 0x13e44648a8b1552 0xe1c60a84990572 0x4d41c487c10e62 0x23e0478690870f))))) (q (q (q (q (w 0x2aa4181830705be 0xae427e81151516 0x311c3da81350932 0x1cc44a587951852) (w 0x4041c180010f82 0x2aa404783068713 0x4d415c84fd022a 0x43e087310932)) (q (w 0x186c57740018706 0x1cd46208b4c811f 0x4a2348c63f0f86 0x186c50548778112) (w 0xc8418f88d69297 0xc841468a8891af 0x8e42fe4a0b8646 0x30a6191832115df))) (q (q (w 0x248a568c1c715a1 0x186c5d5492389aa 0x172c26d86789757 0x64007831a988f) (w 0xec462fc3eb18bb 0x33c45f4c618f86 0x1f3a631c239117f 0xfc462f4c6590ae)) (q (w 0x74e0e9826698bf 0xb244b482191451 0x74e3e1873503a6 0x99412182450211) (w 0x1d8a633c2cb0712 0x1d8a634c31b02d2 0x31b61308c6b84ee 0x31be1658c690162)))) (q (q (q (w 0x319a43bc4dd10ed 0x50c0e94c6798de 0x18c457e41d384ee 0x13e43d884b90cae) (w 0x1ed424c8133182a 0x98415081d318df 0x31a4058876304ee 0x1ed20e9cc670f96)) (q (w 0x90c0844c3d987a 0xe240e98bd504ca 0x2c4635826298cf 0x19e20e9c1d318ce) (w 0x31a62e68c6789be 0x74c05b8a6d186d 0x19e20e9c31d0642 0x197a61bc5cb09da))) (q (q (w 0xa8415f87cb188a 0x17f431880c3118a 0x1df419183210472 0xb3432f41d383a6) (w 0x16ce2d9863f18d7 0x1132638cb6715f9 0x18744f04c738472 0x43e787b518eb)) (q (w 0xa6418182df05c2 0x4c415c8287053a 0x1ec4080800b0212 0x74c3ca8389182a) (w 0x310c63242878f96 0x305c18187ad05c2 0x1ec426c81310572 0x310e05680b3182a)))))) (q (q (q (q (q (w 0xc0c54582df0001 0x1ed409d82b90932 0x404143831b1886 0x63e581d30f2a) (w 0xc0c2948a0b15a1 0xc8c18e8731060a 0x7043dc81e90706 0x306c3d6428782d6)) (q (w 0xe0e18e832108a2 0xa140ad8165050d 0xc0c150826104ca 0x1e5431087c30e6a) (w 0x1f3c5b38690850f 0x1ec414382d905c2 0x1e54098864b182a 0x40e98103050f))) (q (q (w 0x2162081c0b10152 0x1a463be85298472 0x40e0e987950206 0xc7c60f84511891) (w 0x102c61c48598642 0x216618d84ab10b2 0x98413281690509 0x2b4660e87ac9417)) (q (w 0xe0e60a83830f61 0x40c000885915a1 0x21665368a0a8003 0x42414d82950d22) (w 0x1eb43ca86210712 0xc6c00087b51856 0x3a000c1d30206 0xa545208a6f09da)))) (q (q (q (w 0x1cd408481b50376 0xc6c31f86150f86 0x10bc05b8c328207 0x3641af851b068a) (w 0x26bc2748449088a 0x307c2578109001e 0x1ec430c84530816 0x1f3c18d87c311ae)) (q (w 0x2f5433041038206 0x12ac60f860903a7 0xc0a348c31b08ae 0x40c3da48d78562) (w 0x33c20f41038d22 0x1d8a20fc31d0642 0x1df4511869184f6 0x4242498295083e))) (q (q (w 0x282e31f8b8e883f 0xc02511cc190f59 0x107c18d4a6f85c2 0x1f1c3ca81030f5a) (w 0x30e220fc3890002 0x26dc3d84c1b88aa 0x318428749b788aa 0x3fa4dbc9b709ba)) (q (w 0x310e0628c2b80d2 0x26dc09681410e1a 0xa7433084ad001e 0x107c3da8bd50212) (w 0xe243e181030f5a 0x1e5418d80010f8e 0x40c14d81088207 0xfb428741038712))))) (q (q (q (q (w 0x1d8c13e88a08537 0x40c08482950532 0x40e00087c70712 0xa7622483d50895) (w 0x107e30c84530891 0x11544e189ff0a35 0x13a4224844f083e 0x186430986190f86)) (q (w 0x6405880ad0166 0x24243da451b8f86 0x2ea24dbc481095a 0x146c3308481095e) (w 0x318606288408a37 0x98228dc51b1871 0x2a4614877d0d22 0x9e413040b18162))) (q (q (w 0x31962578b648d23 0x2c628d86310161 0x2d9c28dc2e10605 0x2b405984490262) (w 0x1eb263bc6190542 0x115422987b51486 0x31de61c831d18ee 0x28ba63cc1331081)) (q (w 0x13a400c4c7b88ae 0x20e43d6841f18ca 0x1df411c8c150f62 0xa8463b87950596) (w 0x2a405980ad0162 0x1f1c1c487c30206 0xafc22640ad8002 0x10ba059c2390163)))) (q (q (q (w 0x114c5814103876a 0x10b241cc40b16ca 0x8cc0d241038206 0x2c0e581842c98cb) (w 0x1df453688391871 0x1c3241cc7cb0166 0xe2441c4c7792ba 0x30f405680010f8e)) (q (w 0x151a41cc0ad0f96 0x317a61ec7bd0b6e 0x10dc3d84c5f8f86 0x137c5a587ce98fb) (w 0x1d8c13e87950972 0x18bc22a8c7c98ff 0xc8418f8c3b18fe 0x11546244c7d8972))) (q (q (w 0x306c61d862e9893 0x185c2ba862698ff 0x9e461f87949903 0x141c24080b30efa) (w 0x317c63e8c7f1836 0x20e400087c70712 0x189a056c0ad0f96 0xc8418f8c3b1892)) (q (w 0x15ec31343898c2a 0x2b41c487ce9837 0x600087c71072 0x2872056c1410a1d) (w 0x164224438981d6 0xd842234839888a 0x12b400a80eb1893 0x18644578c5898fb))))))))) (q (q (q (q (q (q (q (q (w 0x102c229883898b3 0x2d2c5b34c7f8c32 0x18643134c838972 0x17c11981a0990b) (w 0x1eb462c8762990f 0x3ac2274c59923e 0x186422a86269913 0x30ee61d8c589917)) (q (w 0x2d5262cc3f10a21 0x17140c44b558c2e 0x30ee61d8c388313 0x180c3308259145d) (w 0x12ac313862f0bfe 0x95e12b8532991b 0xd22647c4b90a0d 0x3042648c5a50b56))) (q (q (w 0x9c2608c12d0282 0x38c07e4c9381c6 0x325e2608b4a992b 0x1cd44338a030381) (w 0xd842274a038f86 0x190c23e81089933 0x326e1f3807488fb 0x327623d84750859)) (q (w 0x271c38683e71161 0x1d8c3e1873504ee 0x327e240898e9163 0x327c627863318e1) (w 0x30a460a86310f62 0x22c6458877d0472 0x311423a8bd50cbd 0x18c457e87cb189e)))) (q (q (q (w 0x12e400882391852 0x4a409f8c7695fb 0x42400a8299010e 0x228c2408475095e) (w 0x443e1847d0266 0x271a5eac4b901d6 0x25743b1870d04ee 0x126409987c30e6a)) (q (w 0x2bf43be8bd50f96 0x22c656888b11872 0x22c43ca83870f95 0xe1e61d87c70002) (w 0x1982568c01108f9 0x13a414a8015136e 0x1f0c25c84790212 0xfbc03f49b78022))) (q (q (w 0x51c3b1806b0466 0x6d414c80870252 0xeec084801501d6 0x1f0c330865f08ea) (w 0x197203fc4ef0022 0xa54084847518a6 0x4ec008807f0542 0x1e541c38ad1136e)) (q (w 0x461d87c71162 0x178c18a407f9872 0xa5414c850d0cca 0x19820a3c1090286) (w 0x50c0838a03059a 0x136423e814701d6 0x21c09441478022 0x42400a80eb0532))))) (q (q (q (q (w 0x11d463e8501095a 0x1f0c26c8147010f 0x136404341478022 0x11f40e940878022) (w 0x21e3e180870022 0x1e54043813118a9 0x182441c4087828e 0x21c3d841478bfe)) (q (w 0x1f1c03f87b5182a 0xc0a043c0011876 0xe1e15c81d38262 0x18743e7847d85c2) (w 0x30543d883831072 0x11e63e5847b08f2 0xf7c1358c110a11 0x17f45e2854b0952))) (q (q (w 0x18cc3de856b002a 0x111c3e7861f06c2 0x102c2288a1d1072 0xc8c19087c3063e) (w 0x1ef223dc0eb09b2 0x14241b183df18b6 0x6145084501888e 0x22c62b587bd06c6)) (q (w 0x30543d8847b18a1 0x1fc3da800108f2 0x30ec3e380870f96 0x11d4254801488f3) (w 0x305c28083610f5a 0x1ec407584d9088e 0xc5223dc7c3182a 0x50c23d45018bbe)))) (q (q (q (w 0x21c3e584790f2a 0x1f1c000807f0f6a 0x1fc3da83831876 0x1fe11885ee8003) (w 0x10b2043c2cb03ed 0x30543d8840b1532 0x4b40a0870d00d2 0x5462f41f78f5a)) (q (w 0x11ee609851088f3 0xe0c23d8c1d03ed 0x11ee2be876283ef 0x31d22efc4d70a0d) (w 0x195c16c87cf0c62 0x4b415c83031192 0x12ac3e58c150f62 0x26de0fb84811752))) (q (q (w 0x1e52501c64316d9 0x31724dbc9b70286 0x16945a24a1d802a 0xfac3e1847895a3) (w 0x27c450e44798762 0x143c25c84370f62 0x2ea425184a908f2 0xc843e1831f136e)) (q (w 0x7de0fb84810706 0x143a1c1c7c31439 0x7fc2f5447989ba 0x22de26788b6936f) (w 0x287618e831f06f5 0x2bf6268864508fd 0x2d161e883d30cf1 0x10ac5d4c6090cb9)))))) (q (q (q (q (q (w 0x23825eac3af0766 0x160431748e18472 0x304e17082709823 0x20e2056c4df0159) (w 0x12444824c178822 0x18143118260989f 0x314e13c862898a3 0x1d8c2db82310bd5)) (q (w 0x159c29185470b2e 0x1f1c191831d063e 0x2c3463b4c559876 0x2b445b685ee98b7) (w 0x31543dc847b0b4a 0x13f41ef8c5b0f7a 0x12bc25383830266 0x1ec43e187350902))) (q (q (w 0x1ed460e87ad182a 0x3114332438383ee 0xe0e61d87c70706 0x17bc62ac3d30bcd) (w 0x3176639877c98b7 0x1f2c1c182a10596 0x2d9c59643838f2a 0x18743e187350362)) (q (w 0x25a462e4c5f8f9e 0x1f0c39a82a118be 0x317660a87b10f2a 0x31da62fc1f718dd) (w 0x2cb41158c5d155a 0x4cc24c84f90972 0x1ec43e7861d0f86 0xe0c0fb87b5182a)))) (q (q (q (w 0x1ed262ec7950e6a 0x31b2637c1f70266 0x8dc3ca8c5f0542 0x1df419183210bfa) (w 0xe0c62e86331852 0x17ac11887629853 0x194c2db83df0b2e 0x9a424c8a3709fa)) (q (w 0x31bc61480b701f2 0xc8462e86330bfa 0x7dc3da87950646 0x72c55143838706) (w 0x1a452f87cb0caa 0xb8407e87cf16ce 0xc1c16c82df04d2 0x8fc42c82a10606))) (q (q (w 0x1f0439882370bea 0x30743d6813b05f6 0x30ec0fb87b50706 0xc0c30e8a3a96cf) (w 0x17f431886330f9e 0x4ec19183211906 0x30a60fb87b50706 0x30a43e582c7050d)) (q (w 0x29b417d88590542 0x30743d68b670706 0x2a8a143cc3b0f8e 0x240c42cc7c10e62) (w 0xc0c18281c7054a 0x1ed41c1813b05c2 0x2d243e74aa383ee 0x13e44ae84b91546))))) (q (q (q (q (w 0x1cd4622865d0902 0x1ed41c1813b0f86 0x181461d87c703ee 0xae461447358c16) (w 0x2d9c14387350f96 0x91452942878706 0x453682870636 0x660e87ad0816)) (q (w 0x5ac3dc856d0a4d 0x30ec3e38323063a 0x30f2143c76302b6 0x8cc2f785eb0aee) (w 0x2bac2cb83df0e1a 0x1ee42b68523178a 0x1ed4191831d063e 0x1cd661d87c703ee))) (q (q (w 0x5e40c2854b0f79 0x17c38682330342 0x11ec4588a1d15d6 0xc8c18e831f0e6a) (w 0x7dc3da8c3b0f8e 0x30e43b182870002 0x1df429483828003 0x56c29c40018002)) (q (w 0xa1e2e785e683ef 0x17b21c1c1350605 0xd9c222447b8b96 0x1cd620889368e1b) (w 0x14e2458c4110891 0x7d42e149378b52 0x294e255842a943b 0x198a536c4ab10a5)))) (q (q (q (w 0x135c3394aa38902 0x2c1626d8b0496cf 0x14ca5e2c56b0a8d 0x109c29a4c1d8b52) (w 0x30e615983029853 0x24861c683eb1241 0x1b8a61dc84d04e5 0x1f7400a800f0032)) (q (w 0x11241b18412987b 0x2222209c61f088e 0x2392444c36300fa 0x2eec13982db013e) (w 0x90c12f48e584de 0x8644474c4582d6 0x60c10e81a4911f 0x317e30d855898bb))) (q (q (w 0x31b61d584630715 0x31be2e2861b0ac1 0x31c617282e71131 0x5ca63ac4570c4d) (w 0x14c40ed8c77807a 0x181c641c53318fb 0x32862d288950cba 0x211253ec14314f9)) (q (w 0xbdc55f4ca38286 0x12444b74abf8c7e 0x103c068868e994b 0x23fe05388fe8d1f) (w 0x22de2528411116d 0x278214cc2990211 0x9c2653c6090c06 0x32a6071884d909a))))))) (q (q (q (q (q (q (w 0x19740f182930381 0x1ccc1284cab8cc2 0x18742088bc88e67 0x49614c81249793) (w 0xaf412781cf0cb1 0x9cc025843a8533 0x9143604cad81ce 0x32c60718272995f)) (q (w 0xc0a659c57518a5 0x12044644cb585b2 0x1eee06987ba996f 0x300265cc1351645) (w 0x3e265dc1510296 0x12e421c4cbd8262 0x220e4418438997f 0x292a660c5ab1109))) (q (q (w 0x1c92661c61d09ae 0x16043144cc584f6 0x20ce0718832998f 0x33260a7814d1961) (w 0x1c92665c16f12f9 0x303c170872d04ee 0x303c16c8a5c999b 0x32c439d8ccd0eb6)) (q (w 0x266a658c14f029a 0x333e2e28ccd8c36 0x1d6c52e80e30e75 0x53c0a6827305b2) (w 0x27fc118891299a3 0x1d340a482cb0622 0x334460749139962 0x334e16c8c0e99a3)))) (q (q (q (w 0x5244898a030621 0x334c1658cb10e9a 0x244e6688ad50e5a 0xdda444c06b1111) (w 0x1b2c2044a038752 0x33462ba8c8a9963 0x1c92669c3b7068d 0x331430c86290b02)) (q (w 0x18cc260866a998b 0x335e664873a99ab 0x2e643814cc5998a 0x18245bb854e8e07) (w 0x13ac56d454f8b6e 0x303c16c8cc90e76 0x19da5bbcad50eb6 0x5440a686790a9e))) (q (q (w 0x332439d84eb0c3a 0x9cc06c8c0f05b2 0x2b543ad814f029a 0x153c5bb87468a9f) (w 0x97c4fe8cae8a9f 0x69c0c2818312d2 0x9dc3a68149033e 0x1cfa4fec54f0e5a)) (q (w 0x4b40a1813f0e06 0x1cb44898757061e 0x20403747038a9e 0x31742b0820d00a6) (w 0x1c0c4b481830b92 0x8c42bb89fd02d2 0x303c16c872504ee 0x153c396874d0292))))) (q (q (q (q (w 0x311239fccd70c3e 0x3fa4fec2770586 0x4b40914ad5825e 0x2dc01680ff0d82) (w 0x2814360412380be 0x69c0288797141a 0x27f4447857d033e 0x1cb413b874d0292)) (q (w 0x48a3cbc16b0a9e 0x1e5c01686c1014e 0x1440c58203040a 0x223c2be81a7033e) (w 0x52413b816b13fa 0x1cfc2a7872d0e9a 0x18745be41238e4a 0x32c20a4c74d0292))) (q (q (w 0x18cc46485fd08ca 0xa8416481490eb6 0xf2c13b82310e06 0x15242a582d90e4a) (w 0x2ae42cc8c0f1976 0x52c002814f029a 0x1d5c3a5873102a2 0x1cec2a7872d1226)) (q (w 0x1d1c3a185671992 0x48c66287530e7e 0x278c4e58968800b 0x30c129412397c2) (w 0x14394814b0293 0x124420d4005829e 0x5361a989168297 0x108c5f4414f8982)))) (q (q (q (w 0x153e304843082a3 0x2732360c5cd1465 0xf44288421b8436 0x1c9626089088e07) (w 0x622394c13b060d 0xf4c2eb41898aea 0xd1a396c5e70bde 0xfc42f74731807a)) (q (w 0x1144517473b8b56 0xc8c28b473f8816 0x107e205841e8647 0x288228bc61b13a5) (w 0x159c50d47438ace 0x1d2e2b38adc8e8f 0xd923a6c2351559 0xec45ea43658c2e))) (q (q (w 0x1d5e30a86768ea7 0x22223adc61d157d 0x15dc62e479781d6 0x24262c38c6c9113) (w 0x2ae2382c4a70e09 0x126c19d49138ace 0x24861cc89208677 0x1c5a2d1c5870b45)) (q (w 0x71447547178e8a 0x272e1c68b4091d7 0x15824e9c1331319 0x2cfa2aec55d0c02) (w 0x115c6464561881e 0x288624d8aaa940b 0x3282555c3a315e9 0xe8c5574aad8af6)))))) (q (q (q (q (q (w 0x2ae624d8b0e955f 0x29d255fc61d1691 0x17f253ac0050182 0x394134868d0646) (w 0x10e4418835506a6 0xcdc0028001086e 0xff420c83fd066a 0x2bd60af82528647)) (q (w 0x2c3e2d6822d0bdd 0x290253dca7b0cb9 0x1eac30a8b091416 0x1e9439784b90982) (w 0x27fc3038532967f 0x2d2624089809683 0xdf25bbc3b70cc9 0x16043b04b7d87be))) (q (q (w 0x185c41f87a09733 0x2cfc0718761115e 0x281448f879d0f36 0xd4c4c84a059732) (w 0x18643d0879b167f 0x1e645cc88af0c2e 0x1cc2502c761140a 0x14c42998b99876a)) (q (w 0x10ea5eac5a510c6 0xd4c5f0c40501ba 0x303e22d850a97d3 0x1410a88591581) (w 0xa24145826e90b3 0x7b44b185489583 0x14bc1a4496383de 0xd4c2a3452f807a)))) (q (q (q (w 0x3ea62ec515188b 0x18fc0474c6d81c6 0x2bb64038aec991b 0xb3e2d682cf0cc9) (w 0x132a650c0dd0871 0x2e02657c6ad0dbe 0x10442274b8181a6 0x9041394cb18c3a)) (q (w 0x254c20c4cbb81ca 0x38c61d4cc58936 0x335e2e9867c9993 0x186c2b1859113ad) (w 0x148c0e785a093af 0x142a66cc5f70a4e 0x114452947038e06 0x337617989e099b7))) (q (q (w 0x195a66fc4690811 0x4dc1094ce1856e 0x136407484128427 0x19b2671c0170016) (w 0x131c44c4ce59092 0x13e2673c005098a 0x27a2674c4fb0746 0x1433f49e9800a)) (q (w 0x1e00280068cff 0x238a341c0050d05 0x1434648e3800a 0x1a1600286848d1b) (w 0x1aba345c0050d15 0x1435846af800a 0x1aae00286aa8d63 0x1a9a344c0050d11))))) (q (q (q (q (w 0x143d946a7800a 0x2aee0028aba8f67 0x2262594c0051651 0x145664899800a) (w 0x6be00281ae959b 0x2efa526c0051499 0x144724bbf800a 0x31c60028c7091cb)) (q (w 0x5fa002c0050e65 0x1aba399c68b0d4a 0x1a2c34d4ceb8d16 0x185446f4ced82c6) (w 0x3c00a86fe99df 0xe2a678c7fb0032 0xb9c4774cf38d1a 0xed45bb4cf582f6))) (q (q (w 0x199432084b096ef 0x1b044cd4cf78cbe 0x694017819e8d83 0x255e0aa8956805f) (w 0x33e62098367088d 0x93c128802519d9 0x6c40dd82d099db 0x33f60ae824e99f7)) (q (w 0x187c0c283630abd 0x12fc25d86ce99ff 0x340e0f785c09a03 0x32ca682c32f19e5) (w 0x8e46494cb38c2e 0x341e11887729927 0x34262c785950cbd 0x156a685c053133d)))) (q (q (q (w 0x16c2ac4d0d8ade 0xcd420e4d0f8ab6 0x32261b18c889a23 0xc8e31984c10645) (w 0x19b2689cd09103d 0x32c07d4d1593d2 0x31fc205870c9a2f 0xd4c1bb4d198c32)) (q (w 0x34760a285109a37 0x157268fc61b0ce9 0x4bc07e4d21869a 0x2c52692c0691a47) (w 0xec1a34b158d62 0x34a60ad85329a4f 0x156c2ac8179125d 0x6f44ef8d08925f))) (q (q (w 0x31dc29841bd903e 0x2a419349df8a66 0x38c46d40a98076 0xae46894d2b8982) (w 0x1e9410783070542 0xf146794d139a0e 0x34be09d83049a5b 0x2622698c98304dd)) (q (w 0x34d60718d3394c6 0x102c66d4d3785c2 0x12ac2058c1e99b7 0x34ee16f88989a73) (w 0x149269ec02502c1 0x2d9a69fc1cd03a2 0x2d9e2c885950c3a 0x27aa6a0c13b105d)))))))) (q (q (q (q (q (q (q (w 0x39c4fd49eb86a6 0x1a6435549fb86b6 0x12243294d4382c2 0xb844aa4d458c6a) (w 0x351e302825e92ab 0x341c3d281311a25 0x344e1a98d349a0f 0xd9a6a4c6b10df1)) (q (w 0x56c1274d4b80b6 0x353e31986549a9b 0x31126a8c2b311d1 0x13da6a9c82b0bee) (w 0x32c5244d558982 0x356602b83669aaf 0x16442ca82f31a3d 0x35760658d109ab7))) (q (q (w 0x2e5a684cc4b1a11 0xf7c3fd8d5f8266 0xdf41a987ec9ac3 0x1c741fc806916ce) (w 0x2d9e1ef83990726 0x187425c814d0fd9 0x165417986750cf2 0x356e6ad88110b22)) (q (w 0x341c2f385770ee5 0x6f26b1c58f0b22 0x114422341bd9ac2 0x36407187ed09b2) (w 0x35960338a4c9ac3 0x9c42a28b6106fa 0x16144778a37106e 0x2efa6b3c2390f86)))) (q (q (q (w 0x94467e80c70176 0xb6417283150542 0x33d42fe813f1ace 0x342440f8633174e) (w 0x14540de878d0472 0x1f0c2c2857d100e 0x208c2b283f907be 0x179c40887fb1ab6)) (q (w 0x163c2c885eb0732 0x1e943b983931a0e 0xe4e6b087dc837b 0x15f44038d23066a) (w 0xf7c1be834d06fe 0x17ac1fb871d00d2 0x164468385e70aca 0x1aaa1ccc7730b1e))) (q (q (w 0xe40b943f9949a 0x1e36150825082e7 0x6f66b183990379 0x148a1ccc0db01f1) (w 0x19aa3d2c5271796 0x29225e5c4c30b72 0x142267ac0cb066a 0xe4a684c4d908a2)) (q (w 0xdfc1be8335069a 0x23ac675439381fa 0x28dc1828a590b76 0x2b9c3e1858505c2) (w 0xe4e1c9806700c6 0x2caa2c2c69b02c1 0x348e19a87c38912 0xfa26adc6890dd1))))) (q (q (q (q (w 0xfdc38e46d78dae 0x358609d81370ff6 0xfdc5b383931045 0x20442b28d6107be) (w 0x1dcc2be88070aee 0x164468385e70bd6 0x2e5c3fd43938b1e 0x17ac1ef8d610726)) (q (w 0x6f4683858f0b22 0xdfc1d384fc8727 0x2b6427e482387c6 0x3e25b3c3e30662) (w 0x1a0c35a4d63949a 0x359e10a806700c6 0xd4c3ee8cdb0fd9 0xdfc1be832d066a))) (q (q (w 0xf7c1fb871d00d2 0x13f4240865c8e3b 0x2044403871d0ff6 0x15dc2be83df1ac2) (w 0x1dcc2f385eb0aca 0x16540de8393103e 0x6f6683858f0b22 0x194a1c9c1f50d61)) (q (w 0x1a322c7c63508c6 0x30e206ec0dd01c2 0x12644c745918276 0x114021892c8b2b) (w 0x1a9c350471d81c6 0x1aba3eec17f0ee7 0x4a23f6c2e305ba 0x5e413a405580aa)))) (q (q (q (w 0x201e1fb85ea8ff7 0x27ea1f2c49507c9 0x7e42a4481182fa 0xcd443e481f83e2) (w 0x17ec47e487d91da 0x93429348fd917e 0x24b647689430bee 0x10ea4fdc15b1121)) (q (w 0x341e06e868d06b6 0x1c8a6b0c3cb170d 0x137c62b4d698282 0x35b62448b169ad7) (w 0x28da6b7c59b0ca9 0xbcc6464d7185b2 0x35ce31b8654991b 0x13f26bacc570e15))) (q (q (w 0xb843364d778742 0x16342c487a31af3 0x10ec1b680fa9af7 0x35f607183fd083a) (w 0x35f26bfc54504e9 0x2f343d14d7d818a 0x9526c0c5870b1a 0x4ec27e4d838562)) (q (w 0xabc0ae82549b0b 0x362615b8d6e9b0f 0x186c2e982f71335 0x35ce1538d729b17) (w 0x1994567859715e5 0x1b5e36b837e95e7 0x36362c3893d1039 0x1726c7c5c90ac5)))))) (q (q (q (q (q (w 0xa24337405d80fa 0x146462f407d8c76 0x22a6c8c56f0b8a 0xfac1fb83f1002a) (w 0x22e0de850d0252 0xa36233828d0c79 0x1aaa31ec65b0a6d 0x8fc134826b03f6)) (q (w 0xa4614885fc9b27 0xa8416bc2d7147d 0x1baa6cac5a5112a 0x3940524d978d0a) (w 0x36661d4859e814b 0x186c28c85c51a19 0x366e30385309a1b 0x295a6cec56f0a61))) (q (q (w 0x14646ce40e581ca 0x1e1c3c4885f14af 0xbb60de82ec9b3b 0x219a0e0c1bd0381) (w 0x6f43874867837a 0x24460de89108e1f 0x27b24b4c1bd12d1 0x6f443a49ed837a)) (q (w 0x279e0de89e690eb 0x28ca514c1bd1451 0x6f44734a33837a 0x29060de8a4091cf) (w 0x762007c1bd001d 0x6f411441d9837a 0x560de80148453 0x2afa00cc1bd0031)))) (q (q (q (w 0x6f459d4abf837a 0x289e0de8a269677 0x2d4a5a6c1bd1699 0x6f45964b53837a) (w 0x2d460de8b50965b 0x176a5f8c1bd17e1 0x6f45d545db837a 0x271e0de89c69757)) (q (w 0x2e2a5b6c1bd16d9 0x6f40914b8b837a 0x2dc60de8b708247 0x300a5e9c1bd17a5) (w 0x6f46554c03837a 0x223e0de888e9957 0x1b024abc1bd12ad 0x32343c441bd837a))) (q (q (w 0x2072360c77b0f26 0x34343a44c8d950a 0x367e0aa87450eba 0x1c0231bc6371511) (w 0xb7c3574a89801e 0x368e6388cae9b43 0x19626d2c5f50ca9 0x50462b4da7893e)) (q (w 0x36ae00c86e69b53 0x3c00c80150df9 0x36be2bb8c6e9b5b 0x28a24c9c3fd1325) (w 0x2a226d8c23113c6 0x3072544c019002a 0x54c1314c1d82ce 0x59c49b4db382ae))))) (q (q (q (q (w 0x90c44749378afa 0x2dbc13382610e1e 0x2dc4450470f8596 0x1b6a450c2cb16de) (w 0x29025b8c00f0032 0xbdc6204db5971e 0x4a26dcc8e71b6f 0x353429c4125824a)) (q (w 0x353632b85970bea 0x93a6ddc2b30cb1 0x546d5424f8bea 0xabc3574dab801e) (w 0x32c3c24dbd8546 0x21a450e87429b7f 0x37062d28538943b 0x335a6e1c3550875))) (q (q (w 0x19e266bc61b05ee 0x39c6e14dc58b6e 0x36e66dc886a9b87 0xc5a6e3c2a70605) (w 0x18407e4dc985da 0x87411381c080c3 0x373611883149b97 0x36e2236c63508d9)) (q (w 0xabc67e4dcf89be 0x374631a85fc99fb 0x5fa5b8c01516e1 0x32ec0728dd383e2) (w 0x89611288669bab 0xb34162888f1451 0x376624488d89baf 0x1e1c42f857d0bcd)))) (q (q (q (w 0x341619b8d049bb7 0x377605e80c90d19 0x7346efc1c5060d 0x378e0fc85c09bc3) (w 0x15720eec1dd02ed 0xfac2864de58bb2 0x15f42d28d9a9bcf 0x7340b14d9b83ae)) (q (w 0xe8e1d183769bd3 0x36c26f5cb6d0629 0x25fa6d8c2770286 0x59c4be4ded8af2) (w 0x37be500881292fb 0x25726f8c5c90ab5 0x13746f3495d827a 0x37d62e785ea9be7))) (q (q (w 0x37de473865b043a 0x14ca6fcc0510f91 0x291a6fdc5a50afa 0x12441914a478922) (w 0x37f630a8cc68647 0x1cca6ffcddd0715 0xb844fb4dc39b86 0x380e2ff8cc69c03)) (q (w 0x5ac1318605198d 0x14cc01d8cd29c0b 0x18046634cd38a6a 0x98a702ce0519a6) (w 0x381e300860519a6 0x702704c615115d 0x984133824302ca 0x38366388d149c17))))))) (q (q (q (q (q (q (w 0x383e45185ff0c51 0x5da708cbf31051 0x166c6734e138012 0x1d5e179875699cf) (w 0x26270ac137108d 0x1c220ccc19b0332 0x18fc4f04e1787ee 0x5b41a34e198c2a)) (q (w 0x2d665ac8a409c37 0x381270ec3eb1bed 0x237a702c57f02d6 0x1cda70fc5d10c36) (w 0x37ea710c4d109b6 0x9ec7024e238a32 0x38962d688669c0b 0x37c2713c06906f9))) (q (q (w 0x181c32181c112ae 0x36d625c8db49c53 0x38ae25284ad1511 0x3ea716c2391825) (w 0x38c60708e2f80c6 0x33ca719c5b70ab9 0x180429a4e3586aa 0x34ee16d8d3a9c6f)) (q (w 0x226271cc17904e5 0x107271dc49b0912 0xa84527451f8a3e 0x38f60f881ae949f) (w 0x20ea6adcd5b0b3d 0x4b407c4e3f8542 0x390e2bf86289c83 0x38f2722c5a90bdd)))) (q (q (q (w 0x11643174e3d857a 0x54c0aa819e9c8f 0xd6c1ac8cf29c93 0xd6e1a68e3286b3) (w 0x33ce25284ad0e6d 0x702719c3d30e6d 0xb6c6d04e4b8b5a 0x393610c81d89b43)) (q (w 0xdf2727c02104a9 0x54c6fd4e5187ce 0x89611283129ca7 0x19824c5c0cb1315) (w 0x89418c4e559c7e 0xd1a112c1431bae 0x7fc0ec4dd78012 0x396630389fe9caf))) (q (q (w 0xbb272dc057133d 0x177451345b38b66 0x19d41ed8a4a8bbb 0x147442f4a278c7e) (w 0x2816502877a9497 0x34a62d28d2912b5 0x14e218ec31d1a09 0x16b41764d058af6)) (q (w 0x397e16681769cbb 0x398632f8e250621 0x2dda731ce5d1109 0xf463b8347059a) (w 0x16942b785310a66 0x39742f34c778a32 0x39765e985c5199e 0x39960b88b77068d))))) (q (q (q (q (w 0x692733c2cd10cd 0x33320d1c1a3111e 0x174c2ad488f8ba6 0x388e0b58e22999b) (w 0x14cc29882cb1cc9 0x31de28c85a518ee 0x223a732c24b0505 0x223e51982cd05da)) (q (w 0x37aa450c2771141 0x393418a4e6990ce 0x1af609686bc9c9b 0x39ae4ad8de91075) (w 0x3332736cad116d9 0x333630d81c112ae 0x1e82737c5ab0bdd 0xbec13f4e718ad6))) (q (q (w 0x39d617a81c09ce7 0x39de2d681d50bcd 0x179a4e6c2231399 0x173c2f24e7983fa) (w 0x39e61038e789cf7 0x27fa73ec23d04a5 0x16942ff86011906 0x5e41ad4c838af6)) (q (w 0x29ee2d58a7a86b7 0x148a5ebcbd70bcd 0x1cc2459c4811166 0x181c298853316ee) (w 0x2dde2bd85a513fe 0x2f9a73fc64116e1 0x13742834be78ade 0x3a0e2728b709d03)))) (q (q (q (w 0x3a1632e860713bd 0xb42743c4e51b59 0xdc5344e898526 0x32c62708cb094d3) (w 0xa3269cc4511a71 0x5046b5428d8c9e 0x1c3e13b870e8c9f 0x394a6b5c2791c1d)) (q (w 0xc844714e0f82b2 0x238e2758abe8643 0x2dea55fc4531a31 0x192c6ce4b7b8c3e) (w 0x29612080a49a33 0xd626cecb6f1c15 0x15ec5ea4359863e 0x258e0bd896297ab))) (q (q (w 0x2c02001c0031ba9 0x307c1a44b0185ca 0x10ac1db862f0a5a 0x12ac32e84570c06) (w 0x3172296c9d10bfe 0x10140524c5d8ad2 0xb6425c8ca8814b 0x375631f8ccf1296)) (q (w 0x2f564e4860117a9 0xbdc705c2f51699 0x2a72729c63f0e8a 0x190c7254e8b87c6) (w 0x14e2725c6610cca 0x5ac6fd4e8d868e 0x3a4609b8c2a9d1f 0x18fc6c58e0b199d)))))) (q (q (q (q (q (w 0x382e18e841c9b17 0x3672749c1350a35 0x159c3b74e9591ce 0x15b43b64e978eda) (w 0x257e17e895e9d33 0x37c274dc3af068d 0x31f45f34e9d8bfe 0x6dc6664c7d8a32)) (q (w 0x41c23f4e9f9b96 0x20342b388169d43 0x222e44587f69d47 0x17ba752c56b1005) (w 0x24ee183820f1276 0x1e22753c56b0fed 0x15b43fa4ea98ad6 0x239c53281c09d57))) (q (q (w 0x1d142b3874894cb 0x3a962b68ea49d5b 0x5643ae85c5141d 0x3c1954a0f82aa) (w 0x1982757c0150032 0x57c0024eb18c0e 0x2d3a6c3cd8704aa 0x31f444a4eb3869a)) (q (w 0x2dc275ac56f0b4a 0x1b0275bc4a7095e 0x21aa360c4b90982 0x17242f6488f911e) (w 0xc5410f81d89d73 0x18fc3b2885283b3 0x3aee11083148ecb 0x3af625284ad1879)))) (q (q (q (w 0x395e1898e570631 0x67c01781df02ed 0x129c257873682ef 0x7fe0ff81c09d7f) (w 0x37b242cc06710b1 0x5b449a4ec184fa 0x5646554ec38a32 0xad43574ec58c0e)) (q (w 0xaec3574ec7854a 0xce44534ec98552 0xd22453c15f15ea 0x8446974ecb875e) (w 0x16dc6908d348423 0x38c3fd80e319ca 0xb84690c5770ff7 0x5fc3d187729d9b))) (q (q (w 0x7c403181cd05fa 0x31b407c88c50512 0x8e4448827104e6 0x249c3bd417f81c6) (w 0x2920bfc53b02fe 0x18c03387330216 0x31b407c88c503e2 0x411c8c9304e6)) (q (w 0x2407642fd81c6 0x212c03c81290016 0x20410d809107e6 0x1cac0ec82cd1466) (w 0x1cca005c4ab045e 0x30ec21c8091880a 0xb9c00587850d82 0x4b43848d2105b2))))) (q (q (q (q (w 0x17c031806700d2 0x42198c6d01f2 0x1e040bf82fb01c6 0x2e6be853b05fa) (w 0x12ac0ecc1330f09 0x2c3c980f9111e 0x35f417e87810e56 0x2e0bf80e30a76)) (q (w 0x30ec0bfc35b1105 0xbf43af435b924a 0x30f2005c53b0016 0xb9c04846c187da) (w 0x46548c3b0872 0x377c12a409181c6 0x38c1ad4773855e 0xb145b6435b8982))) (q (q (w 0x34862ba835a911f 0x9cc6efc04b0879 0x342c2ae4ecf81ce 0x379c2f185d90342) (w 0x267a768c5770a1a 0x37946f38ed11c26 0x10c26f2c5770a1a 0x384e304864116a2)) (q (w 0xe7400a80190649 0x10c2768c3450682 0x3c5a880190652 0x38d25a8c39d002a) (w 0x38d61bf837d0662 0xdea769c0f506fd 0x3845d04ed58742 0x1dec766875e9daf)))) (q (q (q (w 0xde2766c00b0186 0x12c4924379865a 0x13040718c3b0122 0x3b6e061800a9db3) (w 0x32a421a8dc304e9 0x10d600080e31a6a 0x38c61d8ddf0121 0x19740eb8de48123)) (q (w 0xb34162864112ae 0x50c6f98e4d1512 0x2443fd84b905b2 0x12ac395853b0866) (w 0x8c439d8d7d0f02 0xd6c3c280c10aee 0x2db451440918aee 0x1d7a6e1c2cd058a))) (q (q (w 0x2c7668edb0122 0x24622b8c808017 0x2b326efc1f10e65 0x13b46774de58786) (w 0x3b362578a889c9b 0x2e3c65584e509da 0x18fc3958ccf1296 0x35f43c08b8f8c36)) (q (w 0x2e76d800b0f26 0x24a766c4a71d99 0x10e2049c0370062 0x3b7e2628edd8806) (w 0x2b22202c4051941 0x2b2667484fb14b6 0x39a2650c68b1d91 0x198433286430b5a)))))))))) (q (q (q (q (q (q (w 0x3b861a48a529cd3 0xc5c18c82031465 0x129c206842a9dc7 0x3b9e06188409dcb) (w 0x19e2774c0e31861 0x3adc272886b1136 0xbcc61b8b8d16e2 0x346e1ef8d1a9137)) (q (w 0x158c775c3d5133d 0x3bb6009815502b2 0x31f62d2856f18f9 0xc42777c17902ed) (w 0x363a778c23104ee 0xb3c7588a650bfe 0x21326c7c2cb1146 0x13946db484d85b2))) (q (q (w 0xb143958a890382 0xbcc61b82cb059a 0xe74450889a9d63 0x3ac443584a71512) (w 0x22861798b8d186e 0x3ac613b816504bd 0x3ac25cacb950a6d 0x3bc473088670c16)) (q (w 0x3986165823104ee 0x22843c9875d0ef2 0xbd617a8c369143 0x1c7a779c45d0859) (w 0xbb40de4ef580d2 0x103430941bd859a 0x3bde0ab8159073a 0x398e30a81bd1cc5)))) (q (q (q (w 0x10c2726c5cb1c99 0x3c00a832901aa 0x16c4768839d0032 0x18fc17b8caa9df3) (w 0x307c5d7842a85ef 0x397c32f4efb8cba 0x5de0bb819f005e 0x169443184230a61)) (q (w 0x180c3118efa9cbf 0x30c61946238bfe 0x366c3208ed09dfb 0x1c9c6da4eff83ae) (w 0x2c2430a863f029a 0x36d46ea876e9b6b 0x375600c80d49b6b 0x3752718ce310009))) (q (q (w 0xfc46eacb51001e 0xc3428887030e0a 0x1c9c6e147038956 0x370c0a18e569b87) (w 0x36526e1c4ab0e4e 0x17aa6cac431016e 0x395e1f58de707b6 0x5ce29b81730861)) (q (w 0xb145198b6d1be9 0x3c0e14a82d09e03 0x1de2782c4d11295 0x3c262558f0790de) (w 0x37ca785c4ed1b6d 0x228c3208b710286 0xe740a18e689e1b 0xb2c4528af29cd3))))) (q (q (q (q (w 0x3c32452c8a30c12 0x12ac1658c050b56 0x1c9c6e7877895e7 0x12ac6e74f0d8956) (w 0x392e5198e4a9e1f 0x20aa788c2a118e5 0xbcc61b4f138806 0x324c35e80f89e2b)) (q (w 0x18fc62646bd81c6 0x210a626c7850472 0x2dc77983fb197e 0x4c4071843301f2) (w 0x1d946268a650b9a 0x1e12626c79d0e82 0x32fe3ce81311dce 0x17b43fb83d11295))) (q (q (w 0x56c0ca81911226 0x2214121859704ca 0x3c2c4738e95169a 0x4c431f80f9016e) (w 0x6462e5874101c6 0x65625384af19e1 0xa1c0e04e959dfe 0x181c321897d1b96)) (q (w 0x212a143c57d0b4a 0x315c04081990e76 0x50c692870907ee 0x392c11880e3044a) (w 0x229c7184ef38956 0xc52718c25502ba 0x9dc12f4f179896 0x3c660a981570596)))) (q (q (q (w 0x1c1442785ab16a1 0xa546db81c0909f 0x21ac20684d115fa 0x2e346ea84ab0eca) (w 0x3c0c23f42958956 0x197433085ad09a6 0x2d462558641081a 0x15dc2db8c5d102d)) (q (w 0x372c6eac73b0bd6 0x16ac1f8865d0c86 0xa544068b5114f2 0x1ccc13942958956) (w 0xcb429185f90a2a 0x30405c871d0862 0x38c07c80fd016e 0x103432e85971e07))) (q (q (w 0x1f3c0f484ab0c82 0x375278dc80d0f7e 0x3c6c53c85ab07e2 0x3c3c40687ab0262) (w 0x12ac1678a65043a 0x16dc62e87a09bab 0x3c3e39d85eb0aee 0xfc432e86431b96)) (q (w 0x12ac5a88a770b56 0x35d25a8c79f0e5e 0x134c781812d025e 0x1904206865d0b2e) (w 0x1cbc53281e90f2a 0x1e7c2b684ab059e 0x16ac1f88f0e9aeb 0x8743cf8d7514ee)))))) (q (q (q (q (q (w 0x2d44167872f14ca 0xb646894b518956 0x136c30d86790f42 0x35d63d58b050b96) (w 0x1d9426d8e890cf1 0x1d96255886b0b96 0x50439180c31d21 0x1d943c984dd1bce)) (q (w 0x1eca3b2c4ab1aea 0x1ab406e8d0708d2 0x170c37886f90de6 0x2fa443483390662) (w 0x205c28a83530a46 0x373c40688210f9e 0x17b42cb85650aee 0x7a410e85cf0bd6))) (q (q (w 0xb3c1f583c114ca 0x47c1b483dc8f67 0x136c33c861b1bce 0x4c3ae8b050b96) (w 0x12ac21987650f66 0x307c770411f87d6 0xa1c77f47658956 0x341e70787b383ae)) (q (w 0x37126bac0c30d79 0x38c69a89c505b2 0x3b8630184309b8b 0x21aa787c0a701a9) (w 0x181c12b4f1b837a 0x75c4318895155a 0x1fda12bc57b0b4a 0x18243b2486386a6)))) (q (q (q (w 0x2ab660286610b56 0x294a381c4ab0e06 0x30143308baf0c12 0x17aa78ec25901a6) (w 0x39cc2964f1f8bae 0x213c1f58e809ce7 0x12ac78e484f8956 0x75c2ff8c749d03)) (q (w 0x294a78ec4ab0af6 0x12ac7688ef91752 0x2ea61ce832894a7 0x11e277cc4b90879) (w 0x136c70f4f2187d6 0x229e06388a69c3f 0x3af4791c2cf14c9 0x3c9639c85c70b92))) (q (q (w 0x8c466385ff02ed 0x37120bbc58104fa 0x30f26e2c0e31df2 0x1c9c44d4f278b56) (w 0x266a795c7611e53 0x148c17b832d1dc2 0x2d124cdc5970cb6 0x214c2f28eb71d12)) (q (w 0x39dc46280b71336 0x214e393824b0542 0x266e61b8f0b1ce9 0x221433085ad1d6e) (w 0x1c9c62e85b710a6 0x14ec5f1863f0a2a 0x18842c18f290eda 0x13b474148538a76))))) (q (q (q (q (w 0x18fc3b7894b1ceb 0x3c4a429c853171a 0x170c37886ad0976 0x5ec09a8bb516ce) (w 0x43b889b318ba 0x39de33385670a2a 0x36b2276c4ed1d0d 0x36dc2538b4d05ea)) (q (w 0x1d243c484ed1b72 0x2e3a17acb8d0c7e 0x252c2e28eed1b16 0x10cc73b82f50c36) (w 0x13946dc44ed8c7e 0x394c61b8aed094e 0x2e3427687450f0e 0x13b6429876b1e56))) (q (q (w 0x20fc415826d106d 0x10cc3bc89a713d6 0x1dba429c5670ed6 0x13b4429824b0016) (w 0x2e3e0fa889890a7 0x1eaa429c8530ed9 0x30407c48a19142 0x38c76c81331ca7)) (q (w 0x88c0154e77829e 0x39dc4504e838362 0x214e3b5885309da 0x2b2441581f51759) (w 0x39c41b86711a62 0x269c46d82e1026a 0x39e21987710ef2 0x125e1f1849709f9)))) (q (q (w 0x13b44298c1501cd 0x226c3bc40e78ed6 0xaa276c7610e4e 0xb641c1482b8106) (w 0x159468d8f00906f 0x3a143b7832d1da2 0xb341658c7d02e6 0x225430386090c82)) (w 0x5ce39385a503ae 0x1d8427684c1193e 0x4ed81ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,161635055099923),(2,2150098844208105591415719610859524),(3,1805979735667294212),(5,139103724535895),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(21,62871669684270893737582734),(23,8560118009301034123397),(25,66800826099900788803485832),(42,67102983902946036691419280),(46,7305658333200229924999),(48,17593662578695),(62,69825297096763),(63,1062977069368484009),(67,1139516820744904864),(69,557140121178959017240054464662),(71,1148555359436914878),(72,136904701649109),(73,7674732831760427630725),(82,47830500802579),(84,7342691439533838475398),(86,1148541614534819985),(88,8389042226),(89,1024053),(110,1842020080779714564),(114,5838979091),(115,76472970814846332650332247),(129,972894631594926228),(143,5132014198391723349312987246608471),(145,9408708773487171616928),(146,8191336241416805433486),(163,1130525566757953671),(164,3557179428),(165,563003285440184340),(166,6912983127),(167,69825901371479),(168,75264340174670879870623957),(176,1315079681447600132),(177,1315106069726666756),(185,76473007690320083238060119),(186,76472970796818191319736488),(187,76473745596100832650404006),(191,574473998380395573308752715798),(196,140204444541154),(197,126455515504774),(200,347130055638496243801489886926648143175745),(202,9335061429123894853728),(204,70427603671345663134802062),(209,70124818818631641123307656),(215,38085074315869460290191404),(219,8781695134059420057773),(222,9408979023550479835298),(224,102266259734690),(233,4362584124),(235,139105000005852),(236,123157382332449),(238,1026919682161090692),(249,3355828239),(251,1062977070777794597),(255,860289795288826018),(264,436884902143975441),(265,35738154803217),(269,7674633757517434462344),(274,9335065917328412975266),(276,869296994543485073),(291,9408947487359112798355),(292,102266662445202),(295,67623992074276),(299,1139547610292125864),(323,9335183030711477412002),(326,1837537925454864445),(328,441397847687389234),(330,344403642885939180672438349225965483180119),(332,563000534513369133),(333,8302034751047723122833),(334,9076770979996205965462),(359,139102986346669),(361,138551351550132),(362,1135012671898640556),(363,626468994951359367653427159060),(374,1148524020670759074),(378,9408979014755728277556),(379,1148557007965905058),(380,76774980764684476340158606),(382,56080931921940),(397,80273342496835),(398,32039855016569794759639046),(400,32039670540121858879045636),(401,572025878663061589),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(413,68726255427661),(414,55531511914501),(415,11953940565911115702276),(419,116561924366468),(420,125358017388676),(421,125358554259588),(428,262474421489161483201370275844),(429,1044962115666583639),(430,12027736550504854511622),(434,9187550532977523703905),(435,126457663250566),(436,126458200121478),(444,108307264618504),(449,53330676531260),(451,8389140542),(452,9408852906269715611783),(453,15053020595190753755202),(455,923326993851793540),(457,15089936610131060293671),(458,932334193106534532),(460,2147647507),(461,986377388634980484),(462,119860593524899),(465,468425493705179204),(498,563003284902903825),(508,32038969451239472898433028),(514,6308945939),(516,14757800630218742456338),(521,69823657410009289765077124),(527,1121518367436087446),(538,3763527638292277379076),(543,10133848102),(547,999917878962077846),(550,4026966066),(566,4612109407376003186714),(572,1013428677374501024),(573,1148545462288638128),(574,8523849793),(577,53332421550148),(587,6510190624),(601,138553499295956),(603,6510329873),(630,626465367583370484997371387968),(640,8818485025670910410912),(651,140204444541112),(653,69823350931488),(655,3726688205987186515988),(660,532533),(662,1139547610023633080),(663,128106796458149),(679,1130524467044843668),(680,131407277514886),(681,67625669918740),(682,3557081110),(686,1071984270166769830),(688,1026939476591943827),(706,1819482839713095684),(711,68726725271643),(712,563003284097843253),(713,15436906723),(714,8389402718),(718,1639378441399468108),(719,1639370194458083372),(720,1639378441399271468),(721,307042076661112988414421516332),(729,9408979014204631015586),(730,1135037413527748780),(735,1648386740300070990),(736,1648378493358686254),(737,1648386740299874350),(747,1144045712428351662),(749,77078356160925530878050466),(750,9408947491206262562978),(751,9408852908468806017232),(785,76473745681688469708644537),(790,1121523864994226360),(795,68726054076475),(796,69825498669118),(798,76473007717346079250292900),(807,140202833838225),(828,140203706269886),(829,1135032458745126981),(831,1751936540138848260),(832,53332018872340),(833,1769950938648330244),(834,1787965337157812228),(835,414377898519330836),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(839,959366236768223379),(840,9187347846801680384148),(844,3252517),(846,3350821),(847,3186983),(849,3252519),(851,1769972931565568044),(852,14352044320389790793794),(853,1783483730447679532),(854,14499618272979467206722),(855,1819512527466643500),(856,1842030525603495980),(862,7121289985944694726676),(864,68010121088617062100770900),(866,3252549),(869,14794766178158820032578),(870,14942340130748496445506),(871,14610298737421724516418),(872,14647120165776485146642),(873,3318097),(874,3318111),(875,17614380552460606341468262458105921544),(876,80273342496875),(877,92368775725188),(878,1026900988382969956),(881,954843394345042004),(882,864771401797632064),(883,1134987379439861884),(890,1143994578694602878),(893,963850593599782998),(894,1035908187637710950),(895,1008886589873487968),(896,810728206269186100),(897,626466576952128180761667248308),(898,139102919524565),(902,609136020754362200886062203014),(903,9408978994412616229012),(907,8412584593506855321616),(910,5838544903),(914,572010485164728385),(916,53330676514864),(918,9372008966515296960686),(920,116561924366501),(921,30830043577577798159613956),(922,1108005919353659542),(923,1117012568181407864),(925,1139538264174731440),(927,1139534415213011092),(929,544992186539229222),(931,544996034964398118),(933,544992186538844167),(934,140200686092433),(936,1071984270032773325),(937,1139529467276435661),(939,1148555360644874433),(941,140204712845487),(946,76472970819351584565772492),(953,292763115857379348),(959,828761848245551251),(966,103907406004244),(971,1040449722765156487),(978,88255422209552704338296836),(983,1035926876180766772),(985,9335083946572275589282),(987,1144039658134085701),(989,7859141737249454235781),(991,1144039658134380649),(993,68725584339012),(994,1026937271394050132),(996,1116972980930379896),(998,1013431976714764495),(1000,1026919679208005684),(1006,32040297616812779986280454),(1014,14905541226988472623148),(1021,1044962115666501694),(1027,1071986468787191953),(1032,57181517570055),(1037,1135032458745421929),(1039,468430992672546863),(1041,468427692728123400),(1045,62871780490838325389951121),(1046,463924093772251215),(1047,46732801212438),(1048,69827377741886),(1049,6308946005),(1050,53332488609824),(1051,105009870544956),(1052,9076798002144061571207),(1053,5704745013),(1054,9408812373322977894598),(1055,56631157776406),(1056,5838733332),(1057,140203706269907),(1058,9408807857626977419424),(1059,2147663889),(1060,8254898198),(1061,1013432525396541492),(1062,105009669398550),(1063,9335079445721628975252),(1064,4161183766),(1066,50583374045204),(1067,9408839395470833500310),(1068,143615855595693014157250076678),(1069,126456656355462),(1070,8707854093673433104436),(1071,1067452076055625780),(1072,1067469668241670228),(1073,1035951066040688711),(1074,1134995625105686592),(1075,106115691282594),(1076,495453140528439366),(1077,140204712886460),(1078,1116981226327769152),(1079,140204712960220),(1080,990884285454975076),(1081,12950091770787864870978),(1082,1148544913472061602),(1083,8301967182757513920662),(1084,65288635762665729982890036),(1085,1148555360443547841),(1086,468429892758446116),(1087,1139538264443338948),(1088,9076811512942943682710),(1089,572017632124526614),(1090,140204713017532),(1091,69827176415297),(1092,1040432680737775752),(1093,8486529217774857560160),(1094,1112492474403037332),(1095,1139516821281841314),(1096,3557064724),(1097,136905774579798),(1098,139103590645948),(1099,139104060145843),(1100,262470492037476332793191841836),(1102,136904298913976),(1103,959370087072440467),(1105,1139548159443738805),(1106,626464158657663493347652468837),(1107,57181383073797),(1108,136903627808952),(1109,139102986543292),(1110,140204444549304),(1111,1121531562716209321),(1112,9076798003793396162710),(1113,76471494534826903252738116),(1114,1139541563179573456),(1115,1139534415481462938),(1116,9335065933273479381197),(1117,46733808001044),(1118,1148557008301629628),(1119,46733606690866),(1120,4362510356),(1121,68727664812085),(1122,4026966036),(1123,1071984268623085677),(1124,69827377725500),(1125,69823350833184),(1126,69823350849574),(1127,572025878327337013),(1128,9076816018191838306482),(1129,68725651243059),(1130,45633759518740),(1131,35738289086496),(1132,274854729019115366590001463342),(1133,69825297129494),(1134,53332622712849),(1135,1148557009711120606),(1136,8389304373),(1137,1148557007630278818),(1138,17614360195767043513140630773060124676),(1139,1139514621721690274),(1140,4026966052),(1141,563007134804353069),(1142,55531511914578),(1143,4161183782),(1144,81919790981188),(1145,70126147164337935236415580),(1146,486445941139333188),(1147,3984965149814021595204),(1148,69823350874150),(1149,9335160511064878760114),(1150,53332018733109),(1151,999887088206897294),(1152,563005485268770869),(1153,8523227183),(1154,563000536660975669),(1155,1148555360443678935),(1156,15053034108739421585474),(1157,1026926273861558336),(1158,1044961022799618244),(1159,563003286044188737),(1160,9298230997419579277484),(1161,544994935452770340),(1162,797205857883824160),(1163,6308945990),(1164,130857454665901),(1165,9194176534),(1166,1044961022799618212),(1167,136904768676053),(1168,9408974512256620175567),(1169,68010194893611054185111712),(1170,69825498636358),(1171,5839003668),(1172,1148555905367113890),(1173,109413085282471),(1174,31435797966661147397955637),(1175,9076870068535266394199),(1176,887277853317234773),(1177,69827377766453),(1178,8560320698775009263749),(1179,125907236135081),(1180,10133700616),(1181,71335183083413068291997728),(1182,69827377856604),(1183,70126147164337935236169813),(1184,68725181521973),(1185,55531511914516),(1186,572010485164728352),(1187,8412580039323250327572),(1188,468429892288561160),(1189,140204511650014),(1190,8191327264457340993574),(1191,1026919676791791668),(1192,10133700628),(1193,563017029805252677),(1194,97315302416416),(1195,1040433780048076967),(1196,55531511914549),(1197,5704687652),(1198,53332488495121),(1199,4538191810746502094868),(1200,7084360464604760604757),(1201,57181517258799),(1202,563009333223923732),(1203,4612172464368527114300),(1204,869298644079460514),(1205,1143993478645817425),(1206,68725651431484),(1207,563000536661000252),(1208,9194176532),(1209,1139538264443338916),(1210,382843355278901268),(1211,46732801359908),(1212,563000534983155732),(1213,11275468809),(1214,9335097462319832473769),(1215,136904768807096),(1216,6778749013),(1217,69825297104947),(1218,2147647493),(1219,436895898602676292),(1220,5839142982),(1221,53332153114677),(1222,53332622876704),(1223,6510329948),(1224,5839167558),(1225,6174728277),(1226,122602056810528),(1227,2147549191),(1228,7121298999747529801873),(1229,140201625485474),(1230,47834460635158),(1231,117661570228358),(1232,29139205685253),(1233,5839044646),(1234,53332622442513),(1235,1144031964371361887),(1236,1148553160883421371),(1237,563017030140862524),(1238,9076811516241478590614),(1239,1108009767241474203),(1240,311992929939422362203222278210),(1241,56631627538470),(1242,130300517253180),(1243,1071986467646464175),(1244,972895731307806868),(1245,8389140528),(1246,69827377668156),(1247,8389320789),(1248,130857454641328),(1249,8523404687681584226503),(1250,4058752127208035762198),(1251,869295895300292753),(1252,136905708314808),(1253,138553499295951),(1254,936844940499099784),(1255,68725181661204),(1256,1121531562246709432),(1257,6510329941),(1258,16711999672),(1259,631419243840446821342454792354),(1260,74357239914028594649227462),(1261,9076811514592278274246),(1262,83015275544584),(1263,71335183677961894102401192),(1264,1148555360443572414),(1265,869295895300382880),(1266,8412580035474758303764),(1267,869298094524874897),(1268,314470321470415540720478142508),(1269,468430992404308006),(1270,869298094524874912),(1271,1013428677844271264),(1272,1013428677844263072),(1273,7121298997547902492832),(1274,1148524020469530800),(1275,131400163344446),(1276,8781505959783715618961),(1277,11073396756),(1278,1031430430090764457),(1279,139105000005820),(1280,56630687973398),(1281,490949539357368390),(1282,1139547607807819828),(1283,1148553160883462334),(1284,1022420481855627428),(1285,140204713099439),(1286,1022418282630906004),(1287,127558852305022),(1288,1040457422433992870),(1289,8191210148874247389329),(1290,7674714826158011121799),(1291,8449437547608159715461),(1292,1071984269764190384),(1293,495453140528439334),(1294,906210194384796718875747663942),(1295,1139536614974324900),(1296,563007134804648013),(1297,14227628085),(1298,468430991934390280),(1299,1148557009710866622),(1300,8301904129064263057570),(1301,56630687997974),(1302,14228299911),(1303,9335065929974743187604),(1304,4612172464368527310884),(1305,1139516821281816738),(1306,9076870068535266418886),(1307,69827377872958),(1308,9408947485158747242658),(1309,1148555360443547711),(1310,1130533264211607716),(1311,9335115476717939490980),(1312,9408947485157673500834),(1313,6510256196),(1314,5704515592),(1315,455616642962511951453515063364),(1316,382843355748802580),(1317,1067479017848799284),(1318,218257487486980),(1319,7121271971551084273725),(1320,2147549189),(1321,626466879183592093268825456820),(1322,34088216174613),(1323,129757876101316),(1324,507923),(1325,69825498669088),(1326,140204712845502),(1327,1148557008100319422),(1328,77078171589914098054824056),(1329,5570543638),(1330,9335043392732535292066),(1331,140204712845505),(1332,13221855373),(1333,262163),(1334,1148557009039925461),(1335,69823350931504),(1336,8117540287063797440645),(1337,1117015317564457080),(1338,222655533981702),(1339,981897982156210240),(1340,1144034165945630846),(1341,9335178513909522513940),(1342,1148541612991152304),(1343,76775201828339497806086180),(1344,563003285440167968),(1345,16912310332),(1346,8389484636),(1347,3833684932140026570734883171827778),(1348,981897982156111924),(1349,68725651284027),(1350,8389361723),(1351,9408965508355497582782),(1352,1117010915222388856),(1353,69827176046639),(1354,68725986992195),(1355,8707800048278948495422),(1356,9999482888),(1357,74960485212607560323203220),(1358,37480722203628425615786028),(1359,486445941139406933),(1360,109408386940936),(1361,1139548160517439581),(1362,1639378441399271473),(1363,3288719382),(1364,563000535318634528),(1365,468429892288651341),(1366,76472970819353783790379196),(1367,563007134804615245),(1368,68727664771137),(1369,1004420927289540672),(1370,468430992672219143),(1371,3837386693622905561120),(1372,68725181653069),(1373,262473817100029646078455365636),(1374,468430992672809039),(1375,9187514498681872752846),(1376,4094124070),(1377,1135029716073300092),(1378,1148545463832150192),(1379,486445941273698372),(1380,119688342092277903646015520),(1381,37480722217145821701881900),(1382,262470492037476332790708486148),(1383,9335043396581295685780),(1384,139103590383803),(1385,8523702366),(1386,1342316552),(1387,69825297129531),(1388,3837377684776262672452),(1389,140203236507838),(1390,468430992873545735),(1391,990910129817288852),(1392,103908211408928),(1393,572024229395554336),(1394,123314344747334449559617602),(1395,572025876515348512),(1396,108312969494662),(1397,57181114761233),(1398,1026940575633997924),(1399,67076786634805),(1400,76170185763930494244798588),(1401,9335065928324133331112),(1402,454892702778163205),(1403,76171551115762211568468092),(1404,9408947493956987895931),(1405,33539064479766),(1406,9408852908469007302810),(1407,58830852235332),(1408,8523726907),(1409,76170591758970140204089492),(1410,1148557009711014095),(1411,140204712624301),(1412,140204712566957),(1413,932341890627543180),(1414,127008023109777),(1415,1139538263033618577),(1416,269902968788186869195566759980),(1417,269902968788186869195566759997),(1418,33551602663459632861003820),(1419,68725651497020),(1420,571992890025566240),(1421,981902380337037398),(1422,53332018831392),(1423,103912372674652),(1424,68723839295520),(1425,68725987065888),(1426,9408947493957323702462),(1427,9076798001594171441302),(1428,21103644601263457654040081686669410348),(1429,50583642480708),(1430,9408947485158948569250),(1431,468429891281420293),(1432,468430992873914404),(1433,1117009263873753096),(1434,563017029805285453),(1435,106115624304785),(1436,999917878961037335),(1437,626472017376638421467923972258),(1438,8412688192243149996164),(1439,6912925781),(1440,9335115478367810846884),(1441,136904701567189),(1442,140201759989950),(1443,574473697957081921931403395206),(1444,14831886421),(1445,69827377741889),(1446,9335178503470605254818),(1447,108308875231240),(1448,42041460313224997640678503376461946944),(1449,68916815471344631917691028),(1450,1148554809681100897),(1451,77078097870501145153880262),(1452,1148553159809269922),(1453,69827377766465),(1454,137997098688577),(1455,122408425186410819356295234),(1456,119688342092277903713206338),(1457,53332622827552),(1458,1121517267924459668),(1459,3837377684776531107872),(1460,563003286044188704),(1461,1004420928095387712),(1462,106115355779234),(1463,103366442524835),(1464,119860593524904),(1465,1130504673687797908),(1466,15053002578593220976646),(1467,1139547610292060348),(1468,9076798001593969074199),(1469,70126220933327874010955926),(1470,114905944997896),(1471,68723839320096),(1472,7859209291242790887558),(1473,68726725247067),(1474,122602056712224),(1475,69827377872990),(1476,1121531561642565813),(1477,77078097870501143609884817),(1478,140204712829133),(1479,2251609936497372893390938084573223),(1480,6493974569610130817159),(1481,140204444549336),(1482,4787215711312250152694669966196900),(1483,68725986951200),(1484,121510263562405),(1485,8389402641),(1486,468427692862636064),(1487,1842000837849948164),(1488,2147663879),(1489,8389304402),(1490,4612154448320548937796),(1491,563007134804754509),(1492,65894242622850078675615876),(1493,77077728904088974469177506),(1495,130307430326404),(1496,98531291680774055686422596),(1497,468430991464718404),(1498,3837386691975785865248),(1499,574473698510493251341944684678),(1500,56629009989679),(1501,56629211316271),(1502,56628204453895),(1503,2150190453584585924434242635448324),(1504,468430992672694351),(1505,1765480330611507246),(1506,544996034964373574),(1507,7674638256168252850309),(1508,1148538315999994054),(1509,572024229798355023),(1510,563017030878896181),(1511,131407076188294),(1512,53332622876737),(1513,1148544911525945506),(1514,1139547610292060344),(1515,71939646349011352927617092),(1516,1067410293204492356),(1517,139102986404013),(1518,609136020532996765652402487430),(1519,74357424381469331744276614),(1520,5839044627),(1521,126455112474729),(1522,1044961022799421613),(1523,129757876101284),(1524,6912925715),(1525,9076770979996407218326),(1526,91816133959767),(1527,959366237707739270),(1528,77078356160925530475372706),(1529,140204444524728),(1530,1121527164602982497),(1531,136904701681848),(1532,37480722203628425615786021),(1533,10810269458237556883522),(1534,468430991934488584),(1535,1148557009912316094),(1536,468429893161099300),(1537,58337681405932864185581713),(1538,1139540463198052540),(1539,8389435477),(1540,436899747497435168),(1541,563003285842878496),(1542,52232909922324),(1543,74961702850860256048349344),(1544,136903694680233),(1545,69823350849558),(1546,712771),(1547,9076798003793396162695),(1548,5704802357),(1549,136905708314840),(1550,1044961022799356073),(1551,990910679573217413),(1552,6510256136),(1553,6509740052),(1554,6510256150),(1555,69827377668161),(1556,70126147164367078200475797),(1557,2147647505),(1558,6510313552),(1559,3557031958),(1560,6509994006),(1561,53330676203540),(1562,114903663280136),(1563,17114456254),(1564,562985691710398496),(1565,51682885287958),(1566,981901280825409620),(1567,69827377725505),(1568,140202632265903),(1569,5704515601),(1570,495453140528414807),(1571,140202833731774),(1572,8191327264457945694343),(1573,12684009522),(1574,5172640921552720308886707641253975),(1575,563003285440045109),(1576,9187591057124946780308),(1577,1121531562716307637),(1578,1062977069435707568),(1579,1013431976714305681),(1580,1013430876934611104),(1581,129757943029936),(1582,60480052568151),(1583,9408911461862038323398),(1584,5839167520),(1585,5704785973),(1586,8560118005452541927560),(1587,140203706294462),(1588,140202833592495),(1589,1139548160517480621),(1590,5838635016),(1591,1148545463832068262),(1592,314468809833471633322033012780),(1593,491573),(1594,1121531562716569813),(1595,76473118420332918764740776),(1596,6510272532),(1597,9335174021313602404500),(1599,1121518367436087431),(1600,16711999704),(1601,9335174033409303806120),(1602,136904768684247),(1603,8560050449808729710601),(1604,9076838537839242788999),(1605,136904768757975),(1606,16912310364),(1607,1013430876934635615),(1608,139104127328388),(1609,5838979125),(1610,5838733320),(1611,572025878663061569),(1612,74357129229057803783684231),(1613,81001608947363808570089476),(1614,986407079945396372),(1615,14831853662),(1616,262463237855265752722788368388),(1617,9408852905718483189922),(1618,563003285440069692),(1619,140202833764542),(1620,6308945982),(1621,9335178522162974015650),(1622,47834259144711),(1623,311992929976338370547801489474),(1624,1148538315932745878),(1625,136904701386933),(1626,105007723020320),(1627,121504558719036),(1628,68725987065921),(1629,5838782483),(1630,4362256404),(1631,1008911881727639639),(1632,140204712763580),(1633,1148557008301646014),(1634,563017029335531597),(1635,136905707946153),(1636,6308945958),(1637,9335097462319832539309),(1638,631419546256495266526410383522),(1639,140204712976574),(1640,136904701649111),(1641,8560320698774942154901),(1642,572025879535558743),(1643,1148555359436914863),(1644,110016824845891427021455428),(1645,1139534415213011140),(1646,1148555360443572417),(1647,14757823148216879308818),(1648,563017029805154349),(1649,1040455223477985427),(1650,69826370846742),(1651,172884213794315999365151217887529065201710),(1652,53332622811168),(1653,262463237744553761983627837444),(1654,247607957346947703477347958790),(1655,1148557009912447198),(1656,1008926177124515936),(1657,9335169517714511872120),(1658,55531041947701),(1659,9335115473968623616188),(1660,549710667369995814319500083332),(1661,105565801316527),(1662,454899300049502253),(1663,8560329705974398263431),(1664,119687567288493311217205314),(1665,1648378493358686257),(1666,1121526064956866724),(1667,1139536614571810985),(1668,8302025743299115614368),(1669,117661570228361),(1670,140203236565158),(1671,9076870068535266394247),(1672,55531042127892),(1673,6912925758),(1674,2576168108166508387948204992708652),(1675,46732801130504),(1676,9334935305786890158132),(1678,8302025743848535761041),(1679,1148555359906750654),(1680,1121523309331882071),(1681,68726255476821),(1682,180241),(1683,116561924366485),(1684,9335097462319831752757),(1685,69825498636353),(1686,2150170653798360943369593620054020),(1687,53330676531248),(1688,69825297104934),(1689,47833453936662),(1690,5839044670),(1691,69824827408449),(1692,1139534415213011077),(1693,262470492037476332793661743148),(1694,1315079681447600149),(1695,468429893160902701),(1696,436895897461628950),(1697,32038674276312695781498884),(1698,68726725238869),(1699,1112492474403037348),(1700,1652879341253935148),(1701,126457663250599),(1702,574473396463276071850569334837),(1703,69827377856572),(1704,68723839246372),(1705,495453140528382039),(1706,572010485164728400),(1707,46733808074805),(1708,126457663250575),(1709,32947139744644019507281964),(1710,55531042127925),(1711,8389402704),(1712,572025878461669447),(1713,1787965338097451012),(1714,218257487486985),(1715,19949084011750378241654793),(1716,1144038011215790096),(1717,9335174025162362724533),(1718,68725584339004),(1719,563017030409093165),(1720,105011884302446),(1721,68726725025851),(1722,869298093987389493),(1723,436899746557763616),(1724,69827176546369),(1725,12885942379),(1726,712789),(1727,499956188252192790),(1728,105561505751093),(1729,35737684967444),(1730,53332488618049),(1731,2150185501824687082370019671310342),(1732,563017030409134125),(1733,1148557008704020642),(1734,138546988802140),(1735,626467483461944375207238353058),(1736,140203236565190),(1737,980481760485000033621063688206),(1738,76473007690320084379140149),(1739,1643850149081956356),(1740,1639370194458026028),(1741,1139536614571671721),(1742,6936804533563708219540),(1743,89618654216292),(1744,1819512527936544812),(1745,2150173131189928839054456693186604),(1746,68726724984883),(1747,68726725189692),(1748,123709958094993),(1749,1135026966690889852),(1750,1035947774888738918),(1751,1148544911861424294),(1752,1013416031178530978),(1753,101167217795220),(1754,9408979025198941798487),(1755,17114579119),(1756,9408979010358152175778),(1757,563009333223759925),(1758,14905446628856040955950),(1759,1008905279020638229),(1760,1139538264443093156),(1761,9335065928324133355688),(1762,1148475086497046598),(1763,562985691710447648),(1764,77076142272404161777909920),(1765,102266461036706),(1766,869299194304995488),(1767,9408979012007419617442),(1768,563003835598651442),(1769,1324114369768120326),(1770,2821354642521613768068614993752597385630916695),(1771,116561924366471),(1772,20771439044079435217917081348699865134),(1773,71937727887663422805671988),(1774,1842018981268070406),(1775,30830043654138991824912388),(1776,35737148104736),(1777,1648378493358686271),(1778,2150158271677700505475193954680836),(1779,1013431976714690720),(1780,1315106070867517444),(1781,7121298999747663904928),(1782,136904701313193),(1783,9150620954450769625110),(1784,9076843046387410395302),(1785,123709823770784),(1786,1062963875161702575),(1787,626464460704714011062895452322),(1788,9150337241971252297848),(1789,1139536614974103716),(1790,140204444156073),(1791,262470492295739762522475110406),(1792,131400163344449),(1793,138005420900521),(1794,1121522215525195945),(1795,74659729681894428019957924),(1796,1148554809747873961),(1797,262470492295757778017409187846),(1798,21103969149531606475260609450996088876),(1799,139103590228131),(1800,9298280535363259711612),(1801,626473528386289443721061171348),(1802,4362256401),(1803,1013424827203485712),(1804,1148557009912340670),(1805,8449563661043385049253),(1806,626465670110148971608518500514),(1807,1148557008704381135),(1808,9408956494009484279928),(1809,1139537714687156393),(1810,1139541010806202530),(1811,57179973926929),(1812,626473529050426283463456137378),(1813,9335065932723052249140),(1814,69823350874134),(1815,1476558855),(1816,2150192940043835400044364089901076),(1817,9150661540731674001528),(1818,144297005587169337887797071298041693143044),(1819,1112516666678870180),(1820,11207589910),(1821,2535563671855448907461402672087084),(1822,311998672742776795077575876647),(1823,12684271669),(1824,10804707348),(1825,1121531562514907305),(1826,1044961021591421101),(1827,9187523506980572004536),(1828,1044936280432255139),(1829,1139531664957227170),(1830,140204713124047),(1831,270245116042616837),(1832,468427692258238472),(1833,2147663877),(1834,1139548159442853941),(1835,8707876633667238756512),(1836,139103590703292),(1837,117661570228367),(1838,9408979015856448610466),(1839,626472924070994128540360417464),(1840,1139516820744904866),(1841,9408979025199747293346),(1842,136351858360373),(1843,1139516821416157346),(1844,626465670073305032404393009340),(1845,1315106072478261252),(1846,9335083931727190958242),(1847,1139538263033880752),(1848,1035933475532513344),(1849,76473745582601028884561985),(1850,140202699489448),(1852,129757942767783),(1853,1062977069368598703),(1854,29139474219027),(1855,1139548708260118696),(1856,626466576952128180761130344597),(1857,7674764365205163090062),(1860,864796144500637868),(1861,307042076550432525621565866028),(1862,71335183677954199131553924),(1863,1139536614974202025),(1864,4362240017),(1865,69825498456124),(1866,76473007708334482619965536),(1867,1035953269896061033),(1868,125355600846953),(1869,116562259910788),(1870,9261310487124505911462),(1871,42373970153603864579779157329649672354),(1872,9224371956933029675195),(1873,9371981942711529709673),(1874,126459139006569),(1875,1035951067718557792),(1876,1035926878462746676),(1877,1026943868463816800),(1878,1035953269560516713),(1879,124809201172684),(1880,7121289988699581685929),(1881,109414628261896),(1882,9335092958719802507432),(1883,1139532216055480488),(1884,1044962121103048879),(1885,869299194305044640),(1886,9335065932723455115348),(1887,9335169515514951745656),(1888,136904701386921),(1889,8560329707623531487365),(1890,1139535515060002990),(1891,1819512527936528430),(1892,1819512527668027438),(1893,125358352932996),(1894,9335047913926496256052),(1895,51682885386247),(1896,1031444175731146949),(1897,468418346275315733),(1898,468418896635412488),(1899,5838733319),(1901,1139537711398051893),(1902,51683154124822),(1903,69825095983126),(1905,76471679362596846855012512),(1906,1139531116745236676),(1907,5838905376),(1908,6510272565),(1909,122609909424262),(1911,586853704731351957705168592935),(1912,869299194305093801),(1913,5132006767123972186814667152875572),(1914,136349106503689),(1915,9224480039474923405475),(1916,122601385541654),(1917,76473782489603825892761810),(1918,53330676457494),(1919,9335083946572275892393),(1920,76473265890690621108625570),(1921,36558090557298225645021984094719164448),(1922,1148555359436939483),(1923,1139536614571442302),(1924,9335083949321054650494),(1926,9335065928323327918206),(1927,98966181159044),(1928,1548341),(1930,17114456257),(1931,7121298993148848414770),(1932,1139516820744904867),(1933,9408979023552291807394),(1934,1139547610292166869),(1935,76775497444674020832575662),(1936,123709555335328),(1937,1139531664151920802),(1938,76473376674747751675109460),(1939,9335119974269716119636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722820,get4 s2722820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae04b81e10055 0x181c16682cb13bd 0x214e2d281d7112a 0x10cc43889a7110d) (w 0x21bc28e864b0c62 0x974218487183ae 0x32d461b489b947e 0xa843bc8eb7026a)) (q (w 0x22143bc48a190e2 0x120439285a51142 0x39e07384ed10e2 0x1daa111c2230381) (w 0xcac31e40e781ce 0x540078ed10032 0x1caa276c4af094e 0x13bc073463d96de))) (q (q (w 0x2286569882090e3 0x31e24efc0811d05 0x38c21c4a3f816e 0x378c3354ad38806) (w 0x12ec24384f896df 0x2a6602f8a98975b 0x67263ec12d062d 0x31744074cb5845e)) (q (w 0x7d45e14d1b8b12 0x346c62e89b30d5a 0x1204150893a9787 0x169431f886f13fe) (w 0xddc011833e9277 0x15f449d4de386fa 0x3a0e1a98dc49cef 0x3a1627d836f0879)))) (q (q (q (w 0x1c3e3d1870f0f15 0x340624b8d011d09 0x7c05c8e858d0a 0x2dc38e870f1d0f) (w 0x38c00080f901fa 0x1c3e4388ee90266 0x3b6638781351dcd 0x58417a89131009)) (q (w 0x1e2c34d8d8b1cee 0x29d42c3874f0356 0x3f400f88711d0e 0x30cc07e871d0002) (w 0x4ec3878ed901c6 0x100c6f241ab8e1e 0x10f421c84fb19d2 0x208474342f59142))) (q (q (w 0x1c7400f82f50982 0x407180f901fa 0x8320d5c1330356 0x15b43cf42f58112) (w 0x1d3e06182fc8e1f 0xece1d983af0a61 0x237a438cd2b0f25 0x18046fb85cb07a2)) (q (w 0x383c43789ff09da 0x13b631f816b1d1e 0x14f661d853d0879 0x37963d085670f3d) (w 0x3c00a832b0a61 0x1d4c1e980191da2 0x8c403f85e70e0a 0x87475c4df78b4a))))) (q (q (q (q (w 0x15ac40b4e879e46 0x1e4c0618d829d1f 0x19fc3e086889d73 0x8f407081630d2e) (w 0x1dcc12a81ed0476 0xc1c181825101f2 0x3fa0b1c2b10186 0x30c0b1823b9c9e)) (q (w 0x370c07341638562 0x8f63b086210506 0x17b405b85cf1c25 0x4b4071850501f2) (w 0x1cec30487650956 0xfac73447c18442 0x1f0418a82090bda 0x228c11086410e76))) (q (q (w 0x3c8c3b084ab0596 0x8f607384ab047a 0x38c6e28e2d0ef1 0x1d7c74b876f06a6) (w 0x34de1a98d368f83 0x3c346e1c2e103a5 0x188414281750542 0x1f0407384ab05f6)) (q (w 0x18842c18727047a 0x12ac0b98760847b 0x2a220b9c0e7047a 0x143476883f11b2a) (w 0x221c10784b91cae 0xb84181812d14de 0x19043188c050542 0x12ac2d2865d0c12)))) (q (q (q (w 0x5cc073823d1e12 0x83c0968e568b07 0x3b441708a6f0606 0x5cc2c18f091136) (w 0x197415086090c82 0x169407384ab180a 0x50c3b04173847a 0x160e53a8ec6847b)) (q (w 0x1af23e0c2f7194d 0x1ed40618e310542 0x1d0473046bd8ff2 0x26cc0fa86bc9137) (w 0x226c3c28515188a 0x222c3fa879d0462 0x35d235ec1ab02e6 0x222e11882391896))) (q (q (w 0x3bca44dc7af1b89 0x3c643954c4b9b62 0x5cc4458c4b194f 0x19a43d546bd8d7a) (w 0x38c69a8dc5107e 0x1e7c6f28c5d06a6 0x298c50046bd8d7a 0x298e08f8dd49117)) (q (w 0x31340ca8191197d 0x1fd417d86211002 0x4c446b41918356 0x312e69b819091af) (w 0x346c5f488a7177d 0x1af460a823919fa 0x313644d8792914f 0x31345318e830eb9)))))) (q (q (q (q (q (w 0x312c17d82db114e 0x1af428a881f02e6 0x47c1258294914f 0xa564538d12823f) (w 0x1d14531811f0f0d 0x1af462582fb052a 0x19c597429582e6 0x1af469b8294914f)) (q (w 0x4c40b142959d4a 0x383c25587b282c7 0x2714136854c8d7b 0x1fc62a8e948f67) (w 0x1e742be85a50462 0x14740b14b2f8356 0x13b43c24163965e 0x20020b1c1ab02c6))) (q (q (w 0x6ac59781631a6e 0x2714334843c82c7 0x58a276c0e31a6a 0x58e0b982950d7a) (w 0x1a0c199806706f5 0xf342658caf0dbe 0x271421e84030b12 0x38c40889890002)) (q (w 0x261214acbe906a6 0x1a84352868314ea 0x4b405b88408667 0x1d3c3c48087114a) (w 0x6ac3fb84ab02e6 0x5ca265c1631006 0x1fdc2658749023e 0x3c0a08fc1ab02c6)))) (q (q (q (w 0x239c09881e90f82 0x21ac2cb811f0f12 0x1d243de881714da 0x200c0d587f70956) (w 0x47e0b184cb0f42 0x30bc17180e11b0d 0x4c446b80c30562 0x47c401880f0f7a)) (q (w 0x47e0b184cb0f42 0x17c1fb81410435 0x4c469280fd0e32 0x38c25587491e46) (w 0x132c3d0811f0f12 0x6ac0b187f702e6 0x58c3fb81730d7a 0x1fdc35e8ea50356))) (q (q (w 0x47e0d5817302c6 0x219c13882371d61 0x8bc4cc416385b2 0x5cc692871482e7) (w 0xb2c13b80e302c6 0x47c3ce80e70016 0x267a0b1c1ab0e82 0x6ae2ac855b00b6)) (q (w 0x58a10dc00b023d 0x10d20c8c0e70322 0x210418280c11206 0x14ec17080e50262) (w 0x58c0c8811f086b 0x64617087fa82c7 0xa846e18f0d02c5 0x12ac310828502ea))))) (q (q (q (q (w 0x5d617d821b02c6 0x86c3b08af302c5 0x2614345417582ea 0xedc331428594ea) (w 0x6fc0dd8f228997 0x2d441f58e868dbf 0x15dc10d84ab0e5e 0x1f060b1811f02ea)) (q (w 0xfac13b8d0b0345 0x283c7438a631b1e 0x1b7c4ab85770866 0x86c167811f02ea) (w 0x1ba408c1630956 0x363c0a2802f00a6 0x9dc04382310346 0x1b7c4ab87c1194e))) (q (q (w 0x12ac08f8577059e 0x5d410d824b02c6 0x1f0678c872e82c7 0x47c2bb81911021) (w 0x27820b1c16302ea 0x1d120bac63f0c36 0x388c10d47458ada 0x39e08f816301ce)) (q (w 0x15bc2d28e791d39 0x47c473851903ae 0x39c10d84ab02c6 0x58c07384ab112a) (w 0x58c07386bd0e4e 0x1d7c774876a81cf 0x58e73185da823f 0x85410dc6890d65)))) (q (q (q (w 0x39cc38187609023 0x39c3ba84570a5a 0x39c3ba411f823e 0x235e6da8778914b) (w 0x22941a9876b124a 0x213a4c2c76f023e 0x229422b852d1d02 0x348408fc985023e)) (q (w 0x2c46b88a50ed6 0x1de2427c11f114a 0x24408f48d785c2 0x19ba048c8a5109e) (w 0x2e4a08fc63b05ca 0x11545c9463b8aea 0x102c2288444909f 0x261619a8afe914b))) (q (q (w 0x2f124f0c5c71469 0x106a51ac58b0b12 0x298e15088d591aa 0x29b626984a30a11) (w 0x156250dc17b1435 0x2db2495c55b1256 0x278c4f68a290586 0x27ce10189f293c7)) (q (w 0x2f62514c7050fbd 0x197440983350ad2 0x22c40eb861f1012 0x35f43f788b7022e) (w 0x129428586411452 0xcd42b48ac69453 0x32143f487e715e7 0x165c64081d70bc2))))))) (q (q (q (q (q (q (w 0x2cbe32084a50cba 0x178464287050fa5 0x1904252865d165e 0x1f642b48bfc965f) (w 0x3204388806910c2 0x35f41ef864b0e0a 0x1904514865d165e 0x129428581410a0e)) (q (w 0xdf41a78e349453 0x1f1407f80b90182 0x1eb40eb80690fae 0x35f407387db0e22) (w 0xf7c252864108c2 0x45c5508446965f 0x1f4c03487c5116e 0x190438281d70e22))) (q (q (w 0x5045148b2f07be 0x1294283850b025a 0x83400981c09543 0x111c30f8d4b06ce) (w 0x1c4a5a8c3971162 0x17645a88bc59886 0x45c08d81190bc6 0x4b45148b2f020e)) (q (w 0x141c28581411542 0x129432e866103c6 0x22dc5e241178c82 0x4b45148b2f022e) (w 0x141c28581411542 0x39c3cd4117894a 0x2de41be411b8f32 0xa8446248b781fa)))) (q (q (q (w 0x19043c180c30cc2 0x4b46074a29894a 0x39c3c08ee71543 0x28a631084a51452) (w 0xa8428d8db70fc5 0x1294330873911ce 0x39c55080e70c82 0x28a4451811b0c42)) (q (w 0x1fca550c641094a 0xa841818db705c2 0x4c4330873d11ce 0x46c5508641094a) (w 0x12943208a291146 0x297c17087e29453 0x198252fc30305b2 0x315a52fca5f0542))) (q (q (w 0x3fc0348711028a 0x1e6445187810186 0x187466e4a5f94be 0x14341fb87109543) (w 0x114452f812d025e 0x45c25286411452 0x55c0ac86129453 0x2cbe1668bda94bf)) (q (w 0x2d463c08d7d0f05 0x1b8a5bcc0690e21 0x2f660738bc59afa 0x5c00680130e7a) (w 0x2ff62698a2897b7 0xbe017806f0349 0x17aa617c335158d 0x31456a4c4387ae))))) (q (q (q (q (w 0x10742cb88f49897 0x23d66ab82a10cca 0x4b4626c97b01fd 0xcb416b4c55828a) (w 0x169433282a11aae 0x2c6c6be8c3c85af 0x329e30e88de98bb 0x32be1e7801506cd)) (q (w 0xa6a65fc3f11511 0x133c08b429b89aa 0x17441af8c5e99bb 0x2aa454586aa8ba3) (w 0x3fc0208aba99fb 0x3432685c33d01f2 0x10aa68dcd9100b6 0x38a2690ced10952))) (q (q (w 0x283449a4d4b8aee 0x12141c54a0d82e2 0x10401183209aeb 0x3e407f84210836) (w 0x10c022854a9b1f 0xc126cac74b01fa 0x10c6754db5954e 0x9d472980fd047e)) (q (w 0x33ae52c8db504e2 0x375630286110889 0x379619383290889 0x1e6a709c5770bdd) (w 0x38a608d8e239afa 0x3042718c2bf04a9 0x30c65e4e3588aa 0x35f407387d49c9f)))) (q (q (q (w 0x9dc4b48d9c9caf 0x5540ac855e9cd3 0x1e0c0738b509ce7 0x3a062c08e489cf3) (w 0x2f9a724c2311c91 0x102c52f4e878b4a 0x100c23184369d2b 0xe8e1d383a2886f)) (q (w 0x132274ec63f1d29 0x135c653487390e6 0x3b661708ce49d63 0x14ca770c6451ded) (w 0x20fa776c15902a6 0x2f045d94ef384da 0x2f0630e8e9c9767 0x287a74ec63f13fd))) (q (q (w 0x226250fc15902a6 0xd5c2a64ef78792 0xcd436e4f0382fa 0x28961968a249e13) (w 0x18242e58367089d 0x3c2e30e86770cf2 0x106a786c3cf06cd 0xb2c31e4f1392da)) (q (w 0x54c48e463d8e56 0xe447704f1982b2 0x12145c14ee1872e 0x3ca626b89ac9707) (w 0x3c34795c14313dd 0xec42854f2d888a 0x3cc6251850a9e5f 0x32d60aa81531969)))))) (q (q (q (q (q (w 0x3cb626b861d1e59 0x3cce30c84550889 0x3cd605e80c90d15 0x10ba79bc451085d) (w 0x11442154f3988a6 0x3cce26b8f329e77 0x20e279ec2f302e5 0x3a7c62f4f3f899e)) (q (w 0x15dc30386450c8e 0x347262fc94b0b8a 0xed42654d1d87ee 0x33c45d44cb8c0e) (w 0x14bc21748bb917e 0x9ec608452f8206 0x3dc4538e84917f 0xd4c2b487cf1042))) (q (q (w 0x1fcc5f4813301c6 0x2004229880d007e 0x271c0174e8588ae 0xb2c10c8911040e) (w 0x9ec3ae85811cd2 0xbc61987aa805f 0x1bd4068824504c2 0x115c400827b1d0a)) (q (w 0x1e4c22987f301c6 0xf9c4e38722805f 0x68a742c27b0eba 0x17c4d181790b02) (w 0x114c3f9835304f6 0x2dc3ae8e690376 0x1e4c3d58e8506fa 0x20342b484571002)))) (q (q (q (w 0x68e22987f306a6 0x1a4391858118c9 0x268c0bc80fd00be 0x38c01781a30276) (w 0x115c400879304f6 0x1f8c22987f306a6 0x68e13d8dec805f 0x22fc0178817104e)) (q (w 0x1e4c0b5816902ca 0x125427e402f904e 0xd7c4f048bf87c6 0xbe017877893c3) (w 0x522486c57b1219 0x393a0a4c23902b6 0x12fc21e4c6581c6 0xc5c0ed88669bdb))) (q (q (w 0x8be09f89e7045e 0x3ce2742c4571821 0x3ac37a4e9f8816 0x5240174f3981d2) (w 0x128c2548cae805f 0x3b420a4c50b0a1e 0x104c225846f07aa 0x111a7a0c61f0816)) (q (w 0x1a121edc3d707b6 0x3d0e0318067013a 0x5ac3c980c31121 0x1de27a2c15b0ef2) (w 0x182c05a4f478466 0x3d2611c8e38816b 0x276630f835f13b1 0x3d2e01e840b1679))))) (q (q (q (q (w 0x3a8e40b8ea31661 0xa027a6c4b90b29 0x46409f81a50d1e 0x17a404a809b0aae) (w 0xdec02f85771e8e 0x4665758723069a 0x48604a81210135 0x4840cb818d0abd)) (q (w 0x1bd408c844f0466 0x1c8c40b861f0f2e 0x149c57585130a2a 0xcb4205862102b6) (w 0x3ce408cc801007a 0xd245d783b9075e 0x20347a584510f7e 0x3a8c406418d807a))) (q (q (w 0xee41d78118832f 0x1efc1a48baf09b2 0x56c3ae81970826 0x109c01e832d101a) (w 0xbc7a28779031a 0x46601e8f390fc6 0xc3a0c6c0b71c61 0xdb407f812d10ce)) (q (w 0x155e3ae817b0a96 0x614225804f0349 0x38c630f857706c6 0x8c43578557102e) (w 0xae419c87ab0d16 0x17e412086570a4e 0xfc3e788210bea 0x3a8e518859b151a)))) (q (q (q (w 0x2efc35c82e914b1 0x149c19c85570d4e 0x145417d87cf1042 0x155e1188e31102e) (w 0xc1c06d82df10b1 0x32f45bf8e9101fe 0x155c3d581310572 0xfc546859b1d46)) (q (w 0x97424086f51462 0x59421580d104b6 0x2dc01c818d0f26 0x4643df840b02b6) (w 0x3d1440687e30ef2 0x464205842f005e 0x12a462c403f8fc6 0x1d747308792831b))) (q (q (w 0x1de405b815b1122 0x1bd406c8c4884b7 0x13e42b080f90972 0x1eac6c181350f26) (w 0x12042578a7904b6 0x10ac40080b70072 0x20a466d8ee5085e 0x464205815b007e)) (q (w 0x168201cc7e31e8a 0x2e1445b403f890a 0x384a12dc36d06d6 0x11845868a790776) (w 0xf8c4d887231e8e 0x13e41ef83e107ce 0x1f3c410848109fa 0x155e400813b0866)))))))) (q (q (q (q (q (q (q (w 0x3a4437a87970e45 0x155c56f80b701a2 0x7440e583068aaf 0xdd423384fc8ac3) (w 0x36c20380fd0bfa 0x101e366868b0482 0x1abc6d08dc70b41 0xce42b084070dda)) (q (w 0x244c5da8d950662 0x205c0cb8515156e 0x4ec75c81690aae 0x20040ad87cf1042) (w 0x1efc406803908a2 0xbc7a287790232 0x119427c44078fc6 0xfc27c446599be))) (q (q (w 0x3f4135854a807f 0x13f42fe837506d6 0x119401f890908d6 0x1a14003868d0d9e) (w 0x2d9c19c8a6b176a 0x14544898d95032e 0x56c3e788210a76 0xe422888010866)) (q (w 0xbc7a287bf101a 0x39a201fc6ed0fc6 0x2dc3c986af03d2 0x9cc07c8239047e) (w 0x3742233c8210eba 0x193427e446588ca 0x1b3c20483e10bfa 0x9a400385a108ca)))) (q (q (q (w 0x374c23380db149a 0x1bb435287cf1042 0x11ae031899688cf 0xdd427e848115bd) (w 0x2e439945578a4e 0x145413981f10c9b 0x3f405b85570bf2 0x11ac3e78e5301f2)) (q (w 0xa8408081128d73 0x1bd40b980750d1e 0x1e4c0b48277092e 0x293412987970d26) (w 0x1a403380f10e46 0x3643d5815b0f9e 0xa3c64d811480eb 0x1a4c17481af09fa))) (q (q (w 0x1afc52681e90902 0x29d40608e690862 0x1f3c410875d0f26 0x772089c0b70f56) (w 0x44a01ac09b006a 0x1d407f88230186 0x11ac2058515102e 0x1efc35c826905b2)) (q (w 0x119a03ac15b101a 0x2d9c19c868b007e 0x36c03a85250a4e 0x10cc0ad87cf0d72) (w 0x101c3d584511002 0x4643df803908d6 0x3d1440687e30ef2 0x364c2324075805e))))) (q (q (q (q (w 0x1ec10b85bf0b42 0x1a541f083e70d9e 0x1ee37986eb0d6e 0x113c3cb8b810f25) (w 0x155c25c87231122 0xdf427d806901e2 0x1494293825b00f6 0x10cc0ad88210eba)) (q (w 0x101c22888010816 0x187c0038a4d01b2 0x2964345803f102e 0x1efc01c846b00ea) (w 0x20343f187790232 0x1e3e7802f1e8a 0x69444882770f25 0xd203dc05f01e2))) (q (q (w 0x4fc117819304ee 0xdf41ef83e70e46 0x8c42af834d00f6 0x144c13781790aee) (w 0x56c3ae80070bf2 0x101c3d584511002 0x1a2c01f88170c3e 0xe4235807514b2)) (q (w 0x3d143f187790f7e 0x33a2003c7cf005e 0x1c1c08385099a 0x10cc3e78a4d0dc2) (w 0x1f8c01c84511002 0x1c0338a50800f 0x17e405b8556800f 0x1c13880f901fa)))) (q (q (q (w 0x1144400815b00ea 0x4643df880d0072 0x1e3f1802f1e8a 0x17e428a864d04e5) (w 0x3e407e80b70aae 0xd623587cf1ca6 0x155c41485f11add 0x5cc150825d0596)) (q (w 0x1c8c448879304ee 0xd4433806901e2 0x1d740e1815b0352 0x1c8c09f8a12807f) (w 0x13f427c83e70972 0x1e4c73484310902 0xfc07f80b70186 0x6a401a80d910ce))) (q (q (w 0x56c3ae80070386 0xe422888010816 0x1de408c87bf101a 0x1eac3f1802f1e8a) (w 0x11444008133080e 0x3bc2003c7e30072 0xd60b2875d10ce 0x170a01cc75d10cd)) (q (w 0xdb4622843d079a 0x1bc440b81970a2a 0x17c38e86831112 0x3e407e8e530172) (w 0x2034071815b0f9e 0xbc00387f303d2 0x86401c827718fa 0x59401a875d12d2)))))) (q (q (q (q (q (w 0xbc0b587bf02d6 0x9cc71e88e8806b 0x38c17d88211926 0x56c07388290472) (w 0x1fcc3f180350f26 0xd63bc802f000e 0x86a01cc6b11211 0x1a4553821505b6)) (q (w 0x4c407e83070606 0x1e4c0b5880d0b36 0x56c410865111d2 0x1de407180e71052) (w 0x17c40b58a7e807f 0x56c47486550f26 0x39c414803f0572 0x5ac3c9403f8ef2))) (q (q (w 0x56c5188dbb101a 0x1ee5f4800280eb 0x18d4424834f1a75 0xae44b686570876) (w 0x5ac406859b0b32 0x1d407187cf1042 0xd43d58779007e 0x1c3f980e71052)) (q (w 0x5ac3df802f0fc6 0xd43d58d510f26 0x1fcc3f180e71052 0x1de40ad802f000e) (w 0x3840308214800f 0x1abc353868b0d6a 0x23ac183830303da 0xd61d0833e805f)))) (q (q (q (w 0x9fc01fc581123d 0x3a1c70d8a5680c3 0x38626788b080eb 0x67a089c4e31da1) (w 0x10b208cc2770462 0x33e20c9c40f01a2 0x2ae427e419789b2 0x15f42f741af8922)) (q (w 0x1dea10bc5a703bb 0x86e15082b90e9a 0x11bc1e883b11511 0x96e2518a88845f) (w 0x9761f983ed1511 0x22a2134c57b123d 0x1cac731806180c2 0x12bc77d43818f22))) (q (q (w 0x2ffc51384e11512 0x114c20582690702 0xe063c8863f0c2a 0x12e400587af122d) (w 0xe043c1879117fe 0xbde39582f68703 0x1e4417b8e4d1d99 0xed468242f78702)) (q (w 0x17c0048bb68703 0x14641da8c21068e 0x1d7c2bf897d0a72 0x21743c08e8903aa) (w 0x1e4417b88850cce 0x13841c08a8887a3 0x18541e88bff144e 0x199c42e82f716a2))))) (q (q (q (q (w 0x185439581bd0f22 0x7021c0c791110a 0x3a2452e43d18412 0x22141c081db1466) (w 0x1e4417b8b510e56 0x6f467d41db9496 0x1cac525888503b6 0x9fa0edc7910c2a)) (q (w 0x18ac42785b30afe 0x76c3c284551986 0xbdc5a886150e56 0x1d6c5a841db8f22) (w 0x32aa1c0c79105ee 0x18fc39583811692 0xbdc0ed87810f0e 0xbdc5a88a5d0f22))) (q (q (w 0x34ac3bd41db8f22 0x76c43842f784fa 0x1e1c5f681768703 0x331c2c086011cbe) (w 0x2d4400587891822 0x1e441c0877b0866 0x24464189c882ef 0x1e442198b5102ee)) (q (w 0x130464f825682ef 0x2d4404881db0f26 0x5dc17b87910866 0x32120bbc1db0f26) (w 0xfc3c142f78b02 0x1a41bf438182ee 0xcb46cd894e87db 0x11964238708880f)))) (q (q (q (w 0xe3425884071485 0x39ba233c78109de 0x119c54444cd87ea 0x217a233c233099a) (w 0x33ec2eb45279302 0x119c1cb8cf70bce 0x14ec2778233099a 0x119c748870888cf)) (q (w 0x160406284930a4e 0x1e040ed879105f6 0x9f466341db8702 0x18640ed877b0703) (w 0x37920edc1770f06 0x104e20980eb01d2 0x290c4c0832d1a31 0x15e448f87810926))) (q (q (w 0x1e0c3c881db0f12 0x2406a417782ee 0x119e7878b3c83b7 0x2a220bbc1770ebd) (w 0x33744f88e2b18b2 0x155e1f58cbe8a4f 0xbda2d9c12d1489 0x5dc3c282f788aa)) (q (w 0x160463a45bf8ebe 0x12ac315c52d0c46 0x1d7c2df8b510c9b 0x5dc3c287910a3a) (w 0x1e4478e8b508b7f 0x16fc3c381770f0a 0x186422a8c1a8d1f 0x16fc3c3868f0d27))))))) (q (q (q (q (q (q (w 0x142a0bbc1770f0a 0xbdc13f45bf89b2 0x1a5613e875e8d1f 0x1544799468f8d1e) (w 0x22722a8c609028e 0xfdc795468f8d1e 0x1ade2c0875e8d4f 0x18bc22b89910f01)) (q (w 0x1a3c3c1827d0f5e 0xf4235bc75f0d6e 0xa4c2f785ed03c6 0x27c40c6825a87a3) (w 0xdea12dc4510b7e 0xcd452145bf86ae 0x1afe09f83168d73 0xd92375c13316d1))) (q (q (w 0x21e21b2c615140e 0x1a543c7475b81b2 0x1a546fe875e8d2b 0x26fc3c047978f1e) (w 0x264c3c0484998ea 0x1a54608875e90b3 0x53c3c146958f1e 0x390c5fb86190f12)) (q (w 0x1e3c13e87970f26 0x268c77785e690bb 0x1e2466a83530b6e 0x5dc229897f0f06) (w 0x9f434a87970f26 0x21743c785810462 0x1a5435c87808d2b 0x251234ac85d0f0e)))) (q (q (q (w 0x1d7a3cbc4990266 0x1a3c3c246958d2a 0x212242ec78f0d2a 0x185c42e87830aea) (w 0x5dc34a87850d6e 0x13ac3c946958f1e 0x8845198e6c8d6f 0x21766908a889093)) (q (w 0x128c07080a70859 0x33fc761870110ba 0x187c28c89d90ebe 0x102c2288ea90fa2) (w 0x11dc309485d8aca 0x2ae05380ab0892 0x11cc7a080af0c25 0x102c055842d085e))) (q (q (w 0x2782055c5190c3e 0x169c52b40af8c3e 0x2bc54484779da2 0x33fc76187010156) (w 0x1cac75485190ebe 0x11fa055c7d10aca 0x3b442718105016a 0x2d620584270846)) (q (w 0x165c31984990ca5 0x34642988791020b 0x2bc2b5856d016a 0x33fc761870101d2) (w 0x3aa428c875f0aca 0x3332055c0ab0fa2 0x2ac3c940b5848e 0x3b0c3808c1d016a))))) (q (q (q (q (w 0x187c28c875f19fe 0x102c3958ea90fa2 0x21743c240ab8aca 0x305c1b340ab8156) (w 0x4d457040b59792 0xf6c2118662848f 0x19b406c82a10c62 0x16dc1708ce50706)) (q (w 0x1c2411983ef0bd2 0x4ec49d879315d6 0x15f419686bd0f0a 0x18c34244278156) (w 0x140c293470180ce 0x76427e452789fe 0x2176277848107be 0x39e442e85270f09))) (q (q (w 0x169403a875e8a4f 0x1e1203acea90fa2 0x149c2594871985a 0x364468d899e8967) (w 0x221675487d110f3 0x4bc03480e301ed 0xfdc38480c51113 0x24263c087830966)) (q (w 0x155c45880d91a49 0xfdc38489090c3e 0x8bc25984ff1d52 0x242625185568967) (w 0xec425a49178966 0x1e4a293c9170a4e 0x149c1cb88851aaa 0x245c3c2848107be)))) (q (q (q (w 0x12ce25980ab0f06 0x1114293c34d1c4d 0x1e046be87830c3e 0x155c38484a308e2) (w 0x8bc1ef84ff07ee 0x36143bd44718966 0x245e1ef8c2c910b 0x11c6238885d0f09)) (q (w 0xc724bfc32f0841 0xdf4200835706a2 0x314034841b0842 0x96c38484610f02) (w 0x1e1428183f70aae 0x12041ef878b10ba 0x11c623887890966 0x3612259c8431079))) (q (q (w 0x21c2281c48107be 0x1e0424083df1212 0x11c623887831afa 0x2ac242cc4a310b1) (w 0x1e3c0bb86330902 0x217623886950ef6 0x155c3c2848110b1 0xf3c25948598f0a)) (q (w 0x18ec78644b387a6 0x12cc5448c171792 0x1e4c30a88590f06 0x8bc3c284ff10ba) (w 0x8be238878f0762 0x1dea27fc13b1501 0x11c411786950a06 0x114c2058444845f)))))) (q (q (q (q (q (w 0x31478944718c32 0x18ee24f82b90a07 0x1e2c06281311b1d 0x217655a8bbc90b3) (w 0x21c627184e91511 0x87c09f80810055 0x172c2738ca68057 0x24261978986843f)) (q (w 0x19ba057c56f015d 0xf2c1bb498796de 0x264626183e10cd6 0x290a4c9c5570a0d) (w 0xf8427b4997929e 0x378429549bf8986 0x27863bd813b0ac2 0x142a03cc1e100f1))) (q (q (w 0x10620f0c50f045e 0x2cb2503c0c90642 0x6f45834a138c3a 0x1dea513c61d1426) (w 0x217c2be84271bee 0x201e11a8806884f 0x1972518c4d703c1 0x1a540304a45975e)) (q (w 0x2d6c3bd40618c42 0xc9a525c6210d2a 0x11c463f841f014e 0x29ae4e58abe94bb) (w 0x2a2253fc57d0bd1 0x7342954aa78952 0x1e442138ecc8a57 0x8cc0ee44278a3a)))) (q (q (q (w 0x1c24213893d0b2e 0x1e3c0558aeb0ebe 0x8bc240832d00c2 0xae43bd41dd8f0a) (w 0x8cc3af4427827e 0xc401b84270136 0xcb457583490e12 0x278454e44279192)) (q (w 0x24c3c4813f158e 0x296c1f18083161a 0x1e447668c2d0266 0x26fc1a48709084e) (w 0x8bc0ee878715d6 0x1e14055877d0902 0x10b419680610f1e 0x8fc5c740938816))) (q (q (w 0x31c451b827104ea 0x10ba0eec98f097a 0x1dea049c40b0126 0x1e4446482b91e56) (w 0x1204117840b145e 0x50428440938126 0x102c049842c884f 0x772049c40b0206)) (q (w 0x40e3c5877d01b2 0x112430f8e0d0f11 0x2b8c52d84b90206 0x232415682c109f2) (w 0x1e143c886330266 0x1df424084a9095e 0x40e1cf840b0f16 0x27a42cf85150c6d))))) (q (q (q (q (w 0x187c51b84090f12 0x1b2c63886ed01b6 0x12f45af81dd0892 0x24f44c781d10972) (w 0x1054219878b0efa 0x102624c88c90816 0x48231bc13315c5 0x33e43af823312e2)) (q (w 0x1c2406a81330022 0xcb41d783b915d6 0x1cac3c2842b183e 0x1843c780ab0816) (w 0x40c1c68093016e 0x35400881968243 0x10ac1c6872b0076 0x102c09081030126))) (q (q (w 0x40c1f88d088077 0xec06c80b71c82 0x308c3c241038126 0x2dc01d80d90206) (w 0x440ed403b8126 0x48652686ce8207 0xf0424b819780ce 0x4cc3c5877d1512)) (q (w 0x24f41d2840883b7 0x13e461687910986 0x76c1cb84811d9a 0x2dc07c80ff01b2) (w 0xec0998a5b0126 0x10ac054847e8813 0x11242ff81db0812 0xec205872b088e)))) (q (q (q (w 0x3e406c80ff14b6 0x24c08180b70266 0x2a22054c03b10e2 0x34220edc4cf09aa) (w 0x1c2412e80830066 0x3ec096812f00be 0x248a12ec0b701f2 0x1a438481410066)) (q (w 0xce1ec83cf00be 0x3fc09688ff0249 0x36422383d90066 0x24c54480b704ba) (w 0xec054878503b6 0x3dc59c837c8067 0xfdc384812f00d2 0xcc251850707be))) (q (q (w 0x2dc030878f0156 0x2a43c281db0126 0x1a470b40338076 0x2d8201dc3df06fe) (w 0x125c07f84fb1aca 0x1e2c3be813301f2 0x18601984510f0a 0x296c07c819701fd)) (q (w 0xf8c3c5877d0266 0x11443c2806107c2 0x71c18240618066 0x4ec1708ceb1d26) (w 0x2a609c88468127 0x1a1407bcb611591 0x3f403180b9092e 0x1e2c3be81331ca6))))))))) (q (q (q (q (q (q (q (q (w 0xcc228878500c2 0x1df45268b60824b 0x3bc07888230f16 0x11443c28061024a) (w 0xcc229878f0156 0x1245a78ade832f 0x13e456484810d0a 0x1e14055878b0efa)) (q (w 0xcc229878f08a2 0x27c05b80c1032e 0x18409280ef01e2 0x4b412d81d88067) (w 0x126478d87908093 0xcc3c9861d0e56 0xf7c29340618902 0x78428381450e12))) (q (q (w 0x187422884d7114a 0x1a5405580330f26 0x4961a28ade8157 0x120405580610f09) (w 0x65e01986b680c3 0x19dc655820911bd 0x29745b241c78c7e 0x76e2058453183e)) (q (w 0x65c24084511325 0x12640e3879084b7 0xcc3c9861d0f0a 0x9763958481032e) (w 0x45c3c88a3b16fd 0x1843bd81310c8a 0x18740cb825d08a2 0x97412d80330f26)))) (q (q (q (w 0x65e2518aa6822f 0x15cc4be40ab8156 0xee41a3425b8a32 0x7540ff425d806e) (w 0x8444841d58526 0x3ea0ffc9a1018e 0x30c3c1429392f6 0x11fe29d8bc28813)) (q (w 0x149e3e580e70f59 0x3a1a35bc2b90f31 0x1764283415382a6 0x1b2e20888fa8bb3) (w 0x3c4a423c64713ad 0x35f43b448718572 0x14c247fc76711f7 0x35f43f749239da2))) (q (q (w 0x1224236497d8fbe 0xf34337446d87fe 0x167c37486a9146e 0x128c2548b709327) (w 0x7b41d288989343 0x2a2c18383030cb2 0xa3c05249d79552 0x4ec07a86bb05d2)) (q (w 0xdbc6e984fd0d46 0x32ec07281f117d2 0x33aa052c4050982 0xb84072c303056a) (w 0x1f6c32585270262 0x3d60718d7d01ce 0x88425c884d0629 0x10cc3108f23181e))))) (q (q (q (q (w 0x35f439c82cb01c6 0x116c23c422181ce 0x18841108ebd07d6 0x39c6be800b0866) (w 0x3c9c32e42218286 0x387c3398ebd09a2 0x3d43f1863f0c36 0x2c79282210f32)) (q (w 0xa6a07ac0e71afa 0x30c56a4221828a 0x295c5cc8e86851f 0xae41c1429b8b4a) (w 0xfec53d839c85d3 0x5640ab8a5f0d96 0x340098d7d0df6 0x87c39c80c5002e))) (q (q (w 0x2f6437d861d1782 0x4c00680170c7e 0x15b42b58d9e82b3 0x5641c3875888f3) (w 0xc0a293c2d90e5e 0x187479446bb81de 0x9c46e9827293c3 0x3cd42008d109477)) (q (w 0x19c34b869b0cfe 0x281c2104a5d80c6 0x340c4818d48940f 0xc040e5865494f7) (w 0xe945014aa7856e 0x2e1a501c3a3127a 0x2ae64188ab183f2 0x2b5625184a90e6d)))) (q (q (q (w 0x652570c4ab1d79 0x34c50641958956 0x2c1e2088f3e941b 0x12ca59cc40b1e6d) (w 0x383c14344b389ce 0x2cf60aa8ee2850f 0x352a4a4c56d1291 0x187c2094b498bfe)) (q (w 0x7560ea83d08827 0x2c521e8c607108d 0xd3c6f648478b12 0x2d3e05d8e7c962b) (w 0x2cea5a8c2df1b69 0x2a1467e4b3b9ce6 0xda6796836896df 0x23d25c7c5671b29))) (q (q (w 0x2a144eb48f58196 0x2e662b5881493af 0xcb420b8d4d1b75 0x255c08c44178566) (w 0x14645f2816b13fa 0x3c1938d9092af 0x29e653c8019002a 0x17a42ad81fd1255)) (q (w 0x2ef63228f04976f 0xa845e1c5971a9d 0x84e15b82129793 0x2b125f6c4df18bd) (w 0x7f42ad4bf797a6 0x7f630d86071252 0xfc453c856d15d9 0x17145de891907d6)))))) (q (q (q (q (q (w 0x29e60d986670aca 0xd1c0048031168d 0x24dc0b385ef07e2 0x2f8c75282270b52) (w 0x262b281b114f2 0x23a253cc56b1b59 0x2bb615e8d4f039e 0xb525a3c2311d31)) (q (w 0x160462942d58362 0x18d4231865697ff 0x303e6be87d688c7 0x37c6ee4c178fce) (w 0xe6260dc0ff01fa 0x19c031868d1bba 0x7142924c1b9836 0x30867118798983b))) (q (q (w 0x27fa145c28b15f5 0x2eda51ec5a5147a 0x5c40b58afb9d36 0x295c5f385190c3e) (w 0x3cbc4f741718ade 0x39c3ec49ef89b2 0x1c043554bb79afa 0x316626a87cc9893)) (q (w 0x232263ec3c91ac1 0x2e1a087c10d021e 0x29e2641c3c7078a 0xf4c77f84af094e) (w 0x15942d2807f0bce 0x29e65f182311d4a 0x1d9a0b9c27702e5 0x153264dc77701ce)))) (q (q (q (w 0xdea0f8c1f103f2 0x3cc201ac37d006a 0x1c042df44d389a6 0x10045d986cf0642) (w 0x38c3f84c9f87fe 0x27545008814994f 0x329c3f887e107fa 0x1ddc71a87771d0a)) (q (w 0x329e17b87769403 0x1e4413e8e4f0f51 0x329c3f880e304f6 0x5da500c7771402) (w 0xa4452c4b899712 0x1a2433f823f0142 0x940e787a50d2e 0x28628a8b31158e))) (q (q (w 0x13b426085451105 0xb64654429181c6 0x2d542e284b906ca 0x1914272867686cb) (w 0x157402b820c9107 0x13f20c3c56f030e 0xc72653ca9f1d16 0x108420d83ff0802)) (q (w 0xe6653a83989957 0x1acc07f80650429 0x3b1c344868b14ea 0x37c06d88cb1206) (w 0x3a4c04982a5056a 0x2b1a032c0010276 0xeac19040938ace 0xa9619a84211a22))))) (q (q (q (q (w 0x14541ab8ba71bfd 0x2dd66ee8b74856b 0x32ee09980c51b1d 0xefe0f283bf0b69) (w 0x32fe2cd8d3f1a9d 0x2b6a661c4c11571 0x86c58b4ccd85e6 0xf8c1f387091362)) (q (w 0x1e4c219877d0f16 0x13f427c83c50066 0x1be2024c0610092 0x287458840618726) (w 0x289a10dc6cd0dee 0xe4e3c9872b09d6 0x12602487910066 0x1ab43808ed506f9))) (q (q (w 0x170e2e186f10de6 0x124458bc1170f01 0x1a3e347878299bf 0x35e2087c10f01f9) (w 0x4b45bf4ce98c66 0xb845a584b903c2 0x5dc22b8b930f26 0x160431086950ef6)) (q (w 0x7846be878083c3 0x88e116822283c3 0x141a0f0c1e10ebd 0x784347422d89b2) (w 0x1a3e79a86ae83c3 0x7843c28a4b02ed 0x1e4c2c08b929497 0x337c0bb4a4b9496)))) (q (q (q (w 0x1d7a66fc1e10f0a 0x15ec5c94a4b9496 0x2e5e09a8b9699d7 0x1dea67bcc1b0715) (w 0x18cc31086951af2 0xd943c94cf982ee 0x1e140bb8783192e 0x188434a877b03c2)) (q (w 0x13ac5aa4cfb8aea 0x1dea5aac1e10f0a 0x337c3108695187e 0x33ec0bb8b550f26) (w 0x145445387a496ab 0x2e941c5869d0ad2 0x14543be878b106a 0x5dc09d8c090ad2))) (q (q (w 0x1e1431086950ef6 0x12fc27c4ba583c2 0x33ee38080fc987f 0xe2c36780dd17d2) (w 0x2e941988339187e 0x4ec3be878b1812 0x1a543bd81e10f0a 0x12fc5b140dd8c42)) (q (w 0x281c03185be8663 0x15a441a833b0f16 0x1a543bd81770276 0x253c0f087850c42) (w 0x292c2298cdf0f02 0xce65aa87890f0e 0x7840bb84990f09 0xce43c187af01ba))))))) (q (q (q (q (q (q (w 0x3763c38b550f12 0x3b4449b8ef91471 0xce63958c371106 0x9fc19c82d91a65) (w 0x38c5f986210d2a 0x78459187848673 0x7843c284c102ee 0x1ebc22c83390f26)) (q (w 0x1e1409d8a4b0866 0x188434a877b03c2 0x27a219cc0dd16aa 0xb8431c8dc7163a) (w 0x1e4c46482b719f2 0x7843c2813b0efa 0x1e2431086950ef6 0x114c3c08cdf16aa))) (q (q (w 0x5dc52583390f06 0x97416981e68b7f 0x16a40b38937044e 0x1cac2758db71482) (w 0x1e0c22980dd0c96 0x188434a8a4b0672 0x3763af85bf02ee 0x1bbc1c5859f1a89)) (q (w 0x1e4c64b878285a7 0x5dc06e86150c32 0x1e1431086950ef6 0x15846a740dd83c2) (w 0x1b3437b898682ef 0xce61fb850883c3 0x26fc464807d108d 0x1b241e1835c8a13)))) (q (q (q (w 0x3c46ee837b06fe 0x29742fb87a481e3 0xd7607f8d1100ce 0x59c1e1c25d03cd) (w 0x21622dfc5a9126e 0x38ac1e080c512fe 0x253c04946958902 0x225433287870b2e)) (q (w 0x1b2606e878f0d2a 0x13f237bc5a914fd 0x126415c885993ae 0x71c10f8ecc926f) (w 0x1ebc452878292ff 0x7bc2a647af869a 0x7be0f8830503d6 0x153624a8b3509ed))) (q (q (w 0x1e024ebc45f088d 0x2ac3c04a4b8926 0x43608684208157 0x1df43678a4d03b9) (w 0xcf43c5898f097a 0x130c25e877d1622 0x1e04248878b131e 0x29fe09981ae83bb)) (q (w 0x236259ac2df0d11 0xa4461d4b5598fa 0x42c23642918a7a 0x13dc1e382e71132) (w 0x153408f8b871062 0x7443be878b09f2 0x18cc4d58491127a 0x6bc1d4810c8217))))) (q (q (q (q (w 0x7443be878b18e2 0x18cc4d58491127a 0x42e08584c3097a 0xcc49e81d103b9) (w 0x1e0453f86330cae 0x329a08fc7850066 0x23b40e785fb14aa 0x1e1c3e8894310fa)) (q (w 0x77606e878f0efa 0x9c42d180ef1639 0x8c46ed43a98bf6 0x72c0e88a6f0ef6) (w 0x11c2db8cab0752 0x17cc13782710cda 0x1d7c3be878b0bf6 0x18e408f81dd0a3a))) (q (q (w 0x1e140198781137e 0x1aa4374859c8753 0x77428e83a91212 0x26fc3c0877d0f16) (w 0x47c3c280330c72 0x27c55a831c83bb 0x5f4120831c8753 0x144c1d4827504e2)) (q (w 0x15f468c85310ad6 0x10643c3885f065a 0x1d7c3c588ed0836 0x1e4406e878f0f02) (w 0xf8c00f83208483 0x1e2200fc37706f6 0x5e41a685451422 0x15ac1cf88d88753)))) (q (q (q (w 0x1e3c3be878b00ea 0xea43c343c781ba 0x32ac1e38a9f003e 0x19b40fa8047063a) (w 0x17cc200826f04e2 0x1e043c582410bf6 0x1e140198639137e 0x7e0ee811f0f22)) (q (w 0x217c2be891700fd 0x11e3af87850f0e 0x21f419e81cf1a85 0xb943c58047153e) (w 0x42c170877b05ce 0x15b4023407f8f0a 0xb84085877b00fe 0xcc3c08785003e))) (q (q (w 0x1e1452580dd0f1e 0x3bcc4f5401f8066 0x1e242bb835a808f 0x1e4441880470ebe) (w 0x7c3c184c11cf2 0x11e06e878f0f0a 0x11c2b2835b1d51 0x1e3c3c2801f0f06)) (q (w 0xd3c21e401f81ba 0x11e3c284bf01c6 0x394c34680a517c1 0x2b9407180fd0e3a) (w 0x302c023877d0f16 0x10cc73c87910f0a 0x1e1409980dd0f1e 0x1e4424c8785185a)))))) (q (q (q (q (q (w 0x3743c784331cf2 0x12ec49b40478f0a 0x29609a893680ff 0x11c3c1801f0725) (w 0x42c37587908217 0x1e0c3c280490f02 0x45c27c411f808e 0x1dec09d8bd10f02)) (q (w 0x11c3c18785023e 0x1874395897e823f 0x47c25c801f0f26 0x118a0eec0470f06) (w 0xf8c4d8811f0572 0xf1400f877d0f16 0x7743c8811f110a 0x1dec0238783022e))) (q (q (w 0x2e3a08bc7810f0a 0x2efc34282d30bf2 0x2aa45458b6f0d62 0x2f66c780bd0192) (w 0xb7c182856b12c5 0x165c5d58789017a 0xf7c1e289b11a8a 0x1cac24881af09fe)) (q (w 0x1e4c3af877d0f16 0x47c25c8047003e 0x1e143bd81170276 0x265a05ec0dd0f1e) (w 0x7c3c9875f1cee 0x45c05e87910f0a 0x7e3c2877b0276 0x6bc54083c51975)))) (q (q (q (w 0x1e043c8849103b2 0x1e2c00f80490216 0x47c02387830f0a 0x8c42bb8ac4803f) (w 0x135c6548782808f 0x39e2024c01f0972 0x7c06e878f1d62 0x42e098835c817b)) (q (w 0x1cac3c88e2b038d 0x187400f84d70b96 0x1ebc31d8780822f 0x187400f84d710d2) (w 0x3743c78ea90ef6 0x1cac520411f8f12 0x76630e801f09ae 0x69c0eec0510315))) (q (q (w 0x89c2be8167033e 0x90408f87868483 0x1d7c06e828103b2 0x45e08b85cd0b6e) (w 0x7c2778ea90529 0x3743c787830f12 0x45e3338117023f 0x2c5a08fc667023d)) (q (w 0x165c3c38653185e 0x17b42f58ea90afa 0x191c3228dcb0aae 0x135c30e86730c62) (w 0x45c05e8791023e 0x3743c7801f0e56 0x17aa05ec7890ebe 0x253c61785970076))))) (q (q (q (q (w 0x38ea08bc01f0f0e 0x16ec2dc893d1ae6 0x18cc51b8597154e 0x14742be8ddb0bce) (w 0x1d7c3be878b022e 0x1e4c3c082e10f12 0x1e3c754877b017a 0x4dc384411f81ba)) (q (w 0x1d7c10782331196 0x348c16941d98ef6 0xcc0ec811e869f 0x34d208fc0bd0f26) (w 0x38c3c88a371afe 0x3743c787831cf2 0xc0c077841c8727 0x3b6433682a10be6))) (q (q (w 0x1e4434a84070d92 0x47c3c085b7146e 0x1e4c17083930066 0x1dec00f8789017a) (w 0x3c42a940bd8ebe 0xb8476c866d01be 0x16dc01d85ec81e3 0x76439d807501e2)) (q (w 0xcc3c08695080e 0x7c3be80f51cf2 0x1d7c05e85770a76 0xee06e878f0ef6) (w 0x17ec06f8c0d1c15 0x232c466827501de 0x29644238a7b03ea 0x376203ac3cd05c2)))) (q (q (q (w 0x1d40d68a8b0936 0x28dc5538831079a 0x1fec3c180330f02 0xb8401d87910c66) (w 0x14ec3bd877d0f16 0xee3af80bd0aee 0x2f401d8bed0f25 0xee00f872b0ebe)) (q (w 0x3743c78ea91135 0x19c1bf40758f12 0x17bc15a83df054a 0x16dc2cb821b1e06) (w 0x45c6178d231766 0x2e9c3be878b129e 0x3aa43c487870a2a 0x248405580dd0f1e))) (q (q (w 0x1cac509822b0386 0xec00f879309ae 0x191455040ab8c96 0x2f600f803b0aae) (w 0x284c1158e450155 0x7c3c984d70e56 0x127c50340ab8076 0x1ebc1a88781129e)) (q (w 0x1e1c28a8ba710d2 0x3aa4781801f0f16 0x3c63c480dd0f1e 0x47e096814508c9) (w 0x10cc2288a310eb6 0x6b620a8793003e 0x7c01d8f15032d 0x136c08f850c83b3)))))))) (q (q (q (q (q (q (w 0x47e00f803b07d6 0x1cac03a8c5f0ebd 0x1a841ac8dd28437 0x2a243418403073e) (w 0x101461d843d0872 0x86c25c84d10092 0x1e2c07e8e530e3a 0x76408f801f0efa)) (q (w 0xec0d6878301c6 0xa0c6e440498f26 0x2a242f580470b5e 0x2f4c5de85c50aae) (w 0x1cac024812d00ea 0x3740ec811f003e 0xec0d6878301c6 0x15f407840478f26))) (q (q (w 0x172c71587910156 0x317c117861d0b6e 0x35f43c184d70e56 0x7c3c0875f0f26) (w 0x1bdc08b4049808e 0x1e241188a130092 0x35f43c184d718be 0x1e043af87930e56)) (q (w 0x8bc00f803b008e 0xec0048a128093 0x1e046be878309ae 0x7c39580dd0f1e) (w 0x1d60a1850c8013 0x135c0048049017a 0x11c3c08d7d0f06 0x2600f803b0f26)))) (q (q (q (w 0x136400f80750075 0x100c5aa4047803e 0x2e1c41f8ab9073e 0x12e44258439087a) (w 0x38c3c881430a1a 0x1e2c02387831cf2 0x2400f803b0efa 0x7a023c0dd0f1e)) (q (w 0x75c4a740499096 0x3743c78a290c82 0x29346924075803e 0x1e2c19783370d9e) (w 0x38c69240ab8efa 0x1e040198783017b 0x1d43c88c7d0156 0x1a4024837f06fa))) (q (q (w 0xfc42ab870908c2 0x7c02383df07ee 0xfc410b40478012 0x1f443af82311096) (w 0x3743c7801f0076 0x34943844047808e 0x38c0a1850d07ee 0x7c01d80470f06)) (q (w 0x1c240348c4a8093 0x11c0a1850d07ee 0xec00480330f02 0x38ba023c049003e) (w 0x1d6655804981be 0x38ac1e080ab818a 0x11c240801f0f16 0x16dc6b840f18f02))))) (q (q (q (q (w 0x165c11885eb062a 0xa844f6893d0506 0x3c43c886330cae 0x7c01d872b0286) (w 0x11c11784810012 0x6642f740f181ba 0x165c14182330106 0x349449e89ed0e12)) (q (w 0x18cc32b82a10286 0x65c3c1879101c6 0x8bc07880330956 0x1cac00480470902) (w 0x2600f803b01ba 0x107200fc2851d8d 0xf646ac40338642 0x346c7758ada8077))) (q (q (w 0x15bc49540479b22 0x37630d85c50a32 0x1992078c9690011 0x8c418a873d1c4a) (w 0x2aea08bc7691e22 0x1a1c0af885101be 0x47e1e080cb0fd6 0x47c3f3828713fd)) (q (w 0x120425284ad18ba 0xc5416c87d3022e 0x45e3b48f110462 0x45c25582ef1c95) (w 0x3c443b48231062a 0x21c3b441178e7a 0x65e4fe8008823f 0x66625284ad1635)))) (q (q (q (w 0x254a0d6c2cb0011 0x102446241d9874e 0xa8439e89690012 0x86e24f8502842f) (w 0x25a4734889f15e1 0x170a117c2770eb2 0x2fa41e686690806 0x34d44e2843d0876)) (q (w 0xd4c07189a302f6 0x1f2c40e88151732 0x36c43ff42a581ce 0x39c3ac88290982) (w 0x2dc4448720856b 0x9dc4b48e691e7a 0x8ba1acc0e70eb2 0x2132117c1850306))) (q (q (w 0x1c841ac8173056a 0x39a405b80f9025e 0x39c3ac80e312d2 0x3040338c6c82e7) (w 0x3324202804b0e66 0x38c29d87cb087a 0xf441ec8e5a86b3 0xbc42e9867d041a)) (q (w 0xd6425c82b50c36 0x5cc0d881e90432 0x39c3ac8433045e 0x3445784173854a) (w 0x8be06d8bbe8433 0x2f92152c82301ed 0x27e215ac5190ade 0x30a413342f18b92)))))) (q (q (q (q (q (w 0x124c3f043599412 0xe9e0738c0e8727 0x29821d4c1f5108d 0x307c37243c789ce) (w 0x35f43f043d18326 0x13ac3ab43d98fe2 0xbbc2d4872c880f 0x1da2185c30b10ce)) (q (w 0x7ea204c767123e 0x7cc2dd817b12c6 0x7fc52641f385ce 0x187427088b083f7) (w 0xe8406f8d2c8833 0x3fc20083ff0046 0x290c4c680f909fa 0x4cc24980c50d02))) (q (q (w 0x106e41a8d0a8743 0x7041798929053d 0xafc24c88d2853f 0x35f43f144398162) (w 0xcb40fb443b8fe6 0x2cdc5e4880683ef 0x11b615f8f1288cb 0x17ba281cb4d0011)) (q (w 0x14f62b785a51092 0x1fc41ec81730eed 0x20c452788c882e7 0x155e5db87e88aa7) (w 0x1f9a2cece570fc9 0xa6c0eb45a3874e 0x95a12dc25b1692 0xebc2f745af8536)))) (q (q (q (w 0x94405d8cec8ba7 0x1a0650087fe8cfb 0x1ac2341cd7d0fc9 0xd7c2ae4687856e) (w 0x35f43f9455d8b8e 0x1a860c18df08d2b 0x1de47608c630f55 0x1a5666886948d93)) (q (w 0x22ba375c9710349 0x243bc85710c2e 0x118c49b45718d92 0x15c44c0880c8d93) (w 0x15c634a88010926 0x9920f1c1e30b69 0x23122dac24501a2 0x4ec48a46958566))) (q (q (w 0x5e448d81a08def 0x8e441486f704e6 0x1bde45780090016 0x1de2384c4bb1db9) (w 0x1bdc3bc472b9d82 0x2004071813b000e 0x1cac3d5861718ea 0x1f8c2ba891f0fe6)) (q (w 0x13ac20945718ae2 0x1cae09f81288def 0x1d9a080c1010229 0x3c5d44115866a) (w 0x1bec4928a0e8e5b 0x1d5e1a683270dfe 0x1d843adc2b90eed 0x1dee15c879a8ebf))))) (q (q (q (w 0x9923bec75f1191 0x19cc421860b0a5e 0x1e0e1e688728f03 0x15c23c2c4c319ed) (w 0x9ec3b5478799d2 0x320422a800913aa 0x1e2e2bc88ae8f13 0x1da23c7c17918dd)) (q (w 0x2430b8d7d0f16 0x68c3b347898f12 0x1daa0d1c0090f12 0x1e2664081a308ae) (w 0x1e7417082a103a5 0x1e2e64081a308ae 0x34c37f8e011a1d 0x1a843c5889f1b3a))) (q (q (w 0x145c2b886330f3a 0x68c22b857504f6 0x1a8630b80091902 0x9823c8c0b71979) (w 0x1a8430787910f16 0x1e2413d85170ae2 0x1f94071879d0012 0x32040d1845708a6)) (w 0x16940a882568a2f 0x1a044ea827b0122 0x114c3f280090a2e 0x54664081a308ae)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,161635055099923),(2,2150098844208105591415719610859524),(3,139649050722388),(4,1474612),(5,139103724535895),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,262463238002875734110423367686),(21,7674764375102714142865),(23,11419163622717449078783037762463095051958756720644),(25,262468980880201815603684622340),(26,97926828761958441661038596),(28,2211045118801780238390740591689772),(29,15436669071),(31,136903627808937),(35,1148544913942167742),(36,163847),(42,67102983902946036691419280),(46,7305658333200229924999),(48,13540410107939457957927),(50,69826102698049),(58,477432143741042708),(60,112162870763652),(61,19730718739),(62,69825297096763),(63,309514329777743953540046921760),(67,1139516820744904864),(69,557140121178959017240054464662),(71,1148555359436914878),(72,1139536064345866327),(73,544994935452770372),(80,17614380569795091068487600269024206854),(82,4612122917074501124161),(84,6509740049),(85,58280290984014),(86,1148541614534819985),(87,127008962699471),(88,8389042226),(89,1024053),(90,631423777459952433327488295118),(94,712721),(110,1148544913941840040),(112,9076811514592278274198),(114,3911007016940120309782),(115,139102516093015),(120,869298643609600052),(122,1139537714418229335),(123,119688342092277902438055968),(128,698108523804098572),(129,12080816263),(130,130300651741281),(133,257522056684557140159210356756),(134,414377899526168609),(135,572025873629356040),(137,8449613206687674122437),(138,116559507660869),(139,76472860089334898465882165),(140,8560158544446459527332),(141,9335016377178527531072),(143,9335016377732310499414),(144,32039854985043497655132164),(145,9408708773487171616928),(146,8449599695888791535749),(163,1130525566757953671),(164,69521536662592225671700640),(165,563003285440184340),(166,6912983127),(167,69825901371479),(168,1121523313693950004),(169,139103724937379),(172,140204712419449),(176,1315079681447600132),(177,77078356174465467019624610),(184,71939794170730649237487797),(185,9298122889584891101305),(186,1148557008704381118),(187,4686035980413802225696),(191,574473998380395573308752715798),(195,71939609694261269792940167),(196,140204444541154),(197,126455515504774),(198,1013428677710028960),(200,1044962115666501697),(201,990910679572979859),(202,1139532216055480416),(203,1031430430090666036),(204,9335065932723589333078),(213,74357719601440902302318798),(214,139101174472756),(215,563003285440143392),(219,8781695134059420057773),(222,9408979023550479835298),(224,102266259734690),(227,9408979023552426246306),(233,4362584124),(234,1044949475578585250),(235,139105000005852),(236,68727664648261),(237,9187478468785342161058),(238,126455515504777),(240,2576168109073645555594934409068610),(241,1135037413527748797),(247,3837386676580475330592),(248,468430990793498671),(249,572014334193319983),(251,1062977070776754213),(253,1787965339506835479),(254,631425288912419899384035377314),(255,3557031941),(264,436884902143975441),(265,68723839180817),(267,963876435814367318),(268,9298118379386046562428),(269,8389304380),(271,140204712845519),(272,8302007728900203356305),(273,102266460979345),(274,9335065917328412975266),(276,869296994543485073),(278,1013430876934693072),(279,2150190453584585924434242635489284),(285,270245116848013317),(286,123706333732928),(288,8486533699387809702057),(291,103910358917182),(292,102266662445202),(295,67623992074276),(299,1139547610292125864),(301,9335092958719265546402),(302,14228693133),(308,136904567349461),(322,1823994135116398598),(323,1139548709803647145),(325,4094124054),(326,1837537925454864445),(327,3556909064),(328,4685936918816468164630),(329,92368640589844),(330,567510734566326359),(332,563000534513369133),(333,1139537714687484116),(334,9076770979996205965462),(335,631407757643117854173751951514),(338,980486898419972113514818174984),(346,127008962420909),(359,139102986346669),(361,8275532635339926829490472726577196),(362,138551351550127),(363,9335083946563684704276),(372,68725986828350),(374,1148524020670759074),(376,8523251542751781896337),(378,8781582528674029494438),(379,136904298913961),(380,76774980764684476340158606),(382,56080931921940),(389,628943666141044532477641040034),(397,80273342496835),(398,32039855016569794759639046),(400,32039670540121858879045636),(401,572025878663061589),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(408,53332153065504),(409,1328598176105644038),(412,8302034753247350358161),(413,68726255427661),(414,55531511914501),(415,11953940565911115702276),(419,116561924366468),(420,125358017388676),(421,125358554259588),(423,8275532635339594788097145954648108),(428,574473397238435683150463410340),(429,1044962115666583639),(430,257522056684557140158337777684),(434,9408961001457938341975),(435,126457663250566),(436,631418941572179507526986375302),(444,108307264618504),(448,136905708019881),(449,53330676531260),(451,8389140542),(452,9408852906269715611783),(453,15053020595190753755202),(455,923326993851793540),(457,1135023662652203101),(458,932334193106534532),(460,1823994135116406790),(461,986377388634980484),(462,119860593524899),(464,58280626528322),(465,57180846399558),(467,1139536058171293783),(468,4095636594410358407207),(473,1044961022799651021),(479,138554371768461),(481,71334445664062866655125668),(483,9408956492909435781240),(488,544758907139085347818329653312),(492,138552828133500),(493,1076479072627450006),(498,563003284902903825),(502,57179973910545),(508,32038969451239472898433028),(514,6308945939),(515,1148555360644817089),(516,1121523861839069268),(521,8523395679932774629508),(523,574473393843658247406673633301),(524,1148538315999994006),(525,32040260898990309553471508),(527,1121518367436087446),(531,8302034753247350751377),(538,127002116546625),(539,51133398310982),(540,8389402677),(541,139652339761278),(543,10133848102),(547,999917878962077846),(550,4026966066),(561,68725852823612),(562,71939388171202796612214909),(563,68916741670855886916214916),(565,262151),(566,563000536660877332),(568,1121518367436087494),(571,8523427206229543993549),(572,89618654371945),(573,1148545462288638128),(574,8523849793),(575,311992023466418580665611681858),(577,53332421550148),(587,6510190624),(601,1148536666665394383),(603,6510329873),(613,1139535514053419196),(614,1139538262832316561),(617,1013430327178862752),(630,572014334193623110),(639,563003285440168001),(640,8818485025670910410912),(641,9335178503470135394356),(644,2576175538225038555907869116842028),(653,69823350931488),(655,3726688205987186515988),(659,1148523470914871417),(660,532533),(661,3984965149812410785837),(662,1139547610023633080),(663,8597155632980245651604),(670,9335092958718997307554),(678,563017030140936269),(679,1130524467044843668),(680,5172635970095348083144870864814295),(681,477900472245833618766617624668),(682,3557081110),(683,1139537163924217958),(686,1044962121573064870),(688,59927746158624),(696,139654688727166),(705,32038969482772916761436166),(706,1819482839713095684),(711,68726725271643),(712,563003284097843253),(713,15436906723),(714,8389402718),(718,1139533865389334624),(719,1639370194458083372),(720,1639378441399271468),(721,1139536064412590180),(727,9335174024613211046056),(729,10805223432),(730,959370086870974611),(735,8449563652245882773673),(736,1648378493358686254),(737,20937592543553154054227870507455594514),(744,9408884439714182652111),(745,1062977069167190192),(747,1144045712428351662),(748,8818611144054810575064),(749,77078356160925530878050466),(750,9408947491206262562978),(751,9408852908468806017232),(785,76473745681688469708644537),(789,76473745596118427521163433),(790,1121523864994226360),(795,69827176439887),(796,69825498669118),(797,8389304385),(798,1139516820946182196),(806,9335174022963675177129),(807,140202833838225),(828,140203706269886),(829,1135032458745126981),(830,30225580730828577084637190),(831,1751936540138848260),(832,138555176222816),(833,123159664394325),(834,1787965337157812228),(835,123617277219031559224901678),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(839,262468980437398880948345544710),(840,9187347846801680384148),(841,136904567431383),(842,68723839246356),(844,3252517),(846,3350821),(847,3186983),(849,3252519),(851,1013428677844148369),(852,14352044320389790793794),(853,1783483730447679532),(854,14499618272979467206722),(855,1819512527466643500),(856,1842030525603495980),(859,954868682508107837),(860,6778789973),(861,292768064666263573),(862,1139536614907355305),(863,869299194036617361),(864,68010121088617062100770900),(866,3252549),(868,309514329777703414546263670816),(869,9335160511064878801074),(870,14942340130748496445506),(871,14610298737421724516418),(872,14647120165776485146642),(873,3318097),(874,3318111),(875,17614380552460606341468262458105921544),(876,80273342496875),(877,92368775725188),(878,1026900988382969956),(879,139102986395829),(881,954843394345042004),(882,864771401797632064),(883,1134987379439861884),(885,70124486732194071538040852),(890,1143994578694602878),(891,9408879927867479441540),(893,963850593599782998),(894,1035908187637710950),(895,1008886589873487968),(896,218257487446025),(897,626466576952128180761667248308),(898,139102919524565),(900,53332421566486),(902,609136020754362200886062203014),(903,1026926276277772352),(907,8412584593506855321616),(910,5838544903),(914,572010485164728385),(916,53330676514864),(917,8191223667918795579534),(918,8043730788922128744582),(920,116561924366501),(921,30830043577577798159613956),(922,1108005919353659542),(923,1117012568181407864),(925,1139538264174731440),(927,1139534415213011092),(929,544992186539229222),(930,125355265302633),(931,544996034964398118),(933,544992186538844167),(934,140200686092433),(935,6845816885),(936,1071984270032773325),(937,1139529467276435661),(939,574474001959604417141375287428),(941,138549739921469),(943,138551351377981),(946,76472970819351584565772492),(953,292763115857379348),(957,963875881762865213),(958,9298023796645569732700),(959,828761848245551251),(960,42374132427736578579893967428821360788),(961,274854728797776962301364633666),(962,2576128492272047056859042637430816),(963,9372067512753649991745),(966,103907406004244),(967,1148545463832068135),(968,9999753238),(971,69827377766487),(978,88255422209552704338296836),(985,4058752127208035762239),(987,1144039658134085701),(989,7859141737249454235781),(991,1144039658134380649),(992,1139510222869782592),(993,68725584339012),(994,1026937271394050132),(996,1116972980930379896),(998,1013431976714764495),(1006,32040297616812779986280454),(1014,14905541226988472623148),(1021,1044962115666501694),(1027,1071986468787331217),(1032,3910970979345934680080),(1037,1135032458745421929),(1039,468430992672546863),(1041,468427692728123400),(1045,62871780490838325389951121),(1046,463924093772251215),(1047,46732801212438),(1048,69827377741886),(1049,6308946005),(1050,53332488609824),(1051,105009870544956),(1052,9076798002144061571207),(1053,5704745013),(1054,9408812373322977894598),(1055,56631157776406),(1056,5838733332),(1057,140203706269907),(1058,9408807857626977419424),(1059,4095636594410358423596),(1060,1139536612759576738),(1063,1148554809748234455),(1064,4161183766),(1065,9335097462319429984424),(1066,50583374045204),(1067,9408839395470833500310),(1068,2535541388632694783153534759567392),(1069,126456656355462),(1070,468430992672440327),(1072,1067469668241670228),(1073,1035951066040688711),(1074,1134995625105686592),(1075,106115691282594),(1076,495453140528439366),(1077,140204712886460),(1078,1116981226327769152),(1079,140204712960220),(1080,563000536660975636),(1081,262472306053458114634320543810),(1082,1148544913472061602),(1083,8301967182757513920662),(1084,1148544913942167758),(1085,1148555360443547841),(1086,468429892758446116),(1087,1139538264443338948),(1088,9076811512942943682710),(1089,140204243116222),(1091,69827176415297),(1093,56630687809558),(1094,1112492474403037332),(1095,1139516821281841314),(1096,3557064724),(1097,136905774579798),(1098,139103590645948),(1099,139104060145843),(1100,262470492037476332793191841836),(1102,136904298913976),(1103,959370087072440467),(1104,17046528094),(1105,1139548159443738805),(1106,9076811516241478590662),(1107,57181383213061),(1108,136903627808952),(1109,139102986543292),(1110,140204444549304),(1111,1121531562716209321),(1113,76471494534826903252738116),(1114,1139541563179573456),(1115,609133602644441471966393925640),(1116,9335065933273479381197),(1117,46733808115765),(1118,1148557008301629628),(1119,68725986926624),(1120,4362510356),(1121,68727664812085),(1122,4026966036),(1123,1071984268623085677),(1124,69827377725500),(1125,69823350833184),(1126,69823350849574),(1127,572025878327337013),(1128,9076816018191838306482),(1130,414377898989232148),(1131,139649251549247),(1132,274854729019115366590001463342),(1133,69825297129494),(1134,53332622712849),(1135,1148557009711120606),(1136,8389304373),(1137,1148557007630278818),(1138,17614360195767043513140630773060124676),(1139,1139514621721690274),(1140,4026966052),(1141,563007134804353069),(1142,55531511914578),(1143,4161183782),(1144,81919790981188),(1145,70126147164337935236415580),(1146,76472675126447619791421493),(1147,3984965149814021595204),(1148,69823350874150),(1149,14362673237),(1150,53332018733109),(1151,14363033768),(1152,563005485268770869),(1153,8523227183),(1154,563000536660975669),(1155,1148555360443678935),(1156,53332018872397),(1157,1026926273861558336),(1158,1121522216464916676),(1159,563003286044188737),(1160,9298230997419579277484),(1161,544994935452770340),(1164,130857454665901),(1166,1044961022799618212),(1167,136904768676053),(1168,9408974512256620175567),(1169,71335183677961896652873934),(1170,69825498636358),(1171,5839003668),(1172,1148555905367113890),(1173,74357719601440902301991080),(1174,31435797966661147397955637),(1175,9076870068535266394199),(1176,887277853317234773),(1177,69827377766453),(1178,8560320698775009263749),(1180,10133700616),(1181,77078356097894921062064160),(1182,69827377856604),(1183,70126147164337935236169813),(1184,68725181521973),(1185,55531511914516),(1186,572010485164728352),(1187,8412580039323250327572),(1188,544991085953859592),(1189,140204511650014),(1190,8191327264457340993574),(1192,10133700628),(1194,97315302416416),(1195,8560329707622189408425),(1196,55531511914549),(1197,5704687652),(1198,53332488495121),(1199,4538191810746502094868),(1200,7084360464604760604757),(1201,57181517258799),(1202,563009333223923732),(1203,4612172464368527114300),(1204,869298644079460514),(1205,1143993478645817425),(1206,68725651431484),(1207,563000536661000252),(1209,1139538264443338916),(1210,382843355278901268),(1211,46732801359908),(1212,563000534983155732),(1213,11275468809),(1214,136353804877944),(1216,6778749013),(1217,69825297104947),(1218,58830852235349),(1219,13503588686185123004494),(1220,5839142982),(1221,53332153114677),(1223,6510329948),(1224,4686022491057880162372),(1225,172884214057994753364200401150315172708396),(1226,122602056810528),(1228,7121298999747529801873),(1229,140201625485474),(1230,47834460635158),(1231,117661570228358),(1232,1013431426489106600),(1233,5839044646),(1234,53332622442513),(1235,1144031964371361887),(1236,1148553160883421371),(1237,563017030140862524),(1238,9076811516241478590614),(1239,1108009767241474203),(1240,311992929939422362203222278210),(1241,56631627538470),(1242,130300517253180),(1243,1071986467646464175),(1244,972895731307806868),(1245,8389140528),(1246,69827377668156),(1247,69825498677327),(1248,130857454641328),(1249,8523404687681584226503),(1250,4058752127208035762198),(1251,869295895300292753),(1252,136905708314808),(1253,138553499295951),(1254,936844940499099784),(1255,68725181661204),(1256,1121531562246709432),(1257,6510329941),(1258,16711999672),(1259,74961665957369359715844246),(1260,8523409190731657134287),(1261,9076811514592278274246),(1262,83015275544584),(1263,936860884424458385),(1264,1148541614467752086),(1265,8301904129064598519968),(1266,8412580035474758303764),(1267,869298094524874897),(1268,314470321470415540720478142508),(1270,869298094524874912),(1271,1013428677844246688),(1272,1013428677844263072),(1273,869295894897680544),(1274,1148524020469530800),(1275,131400163344446),(1277,11073396756),(1279,139105000005820),(1280,138555177050236),(1281,572025879132741702),(1282,1139547607807819828),(1283,32039928803546090068017158),(1284,1022420481855627428),(1285,140204713099439),(1286,8560320691626237665413),(1287,127558852305022),(1289,9408839394919600980130),(1290,7674714826158011121799),(1291,8449437547608159715461),(1292,1071984269764190384),(1293,495453140528439343),(1294,906210194384796718875747663942),(1295,139103590449315),(1296,563007134804648013),(1297,14227628085),(1298,887266308109557768),(1299,9408979010357816729762),(1301,56630687997974),(1302,14228299911),(1303,9335065929974743187604),(1305,1139516821281816738),(1306,66527634972742),(1307,69827377872958),(1308,9408947485158747242658),(1309,1324114368895565830),(1310,1139536612960993444),(1311,10000015447),(1313,6510256196),(1314,9335178526562966872196),(1315,455616642962511951453515063364),(1316,382843355748802580),(1318,218257487486980),(1320,2147549189),(1321,626466879183592093268825456820),(1323,129757876101316),(1324,507923),(1325,69825498669088),(1326,1319610221861552137),(1327,137455463973027),(1329,851230912812589076),(1330,9335043392732535292066),(1331,140204712845505),(1332,13221855373),(1333,623997043918613871498832306389),(1334,8302021240249244057760),(1336,8117540287063797440645),(1337,1117015317564457080),(1338,222655533981702),(1339,981897982156210240),(1340,9335088446322269692009),(1342,1148541612991152304),(1345,16912310332),(1346,8389484636),(1347,3833684932140026570734883171827778),(1349,68725651284027),(1350,8389361723),(1351,9408965508355497582782),(1352,1117010915222388856),(1353,69827176046639),(1354,68725986992195),(1355,8707800048278948495422),(1356,10000343072),(1357,74960485212607560323203220),(1358,37480722203628425615786028),(1359,486445941139406933),(1361,1139548160517439581),(1362,1639378441399271473),(1363,563017027993190445),(1364,563000535318634528),(1365,468429892288651341),(1366,76472970819353783790379196),(1367,563007134804615245),(1368,572025878461538351),(1369,1004420927289540672),(1371,3837386693622905561120),(1374,468430992672809039),(1375,9187514498681872752846),(1376,4094124070),(1377,1135029716073300092),(1378,1148545463832150192),(1379,486445941273698372),(1380,119688342092277903646015520),(1381,37480722217145821701881900),(1382,262470492037476332790708486148),(1383,9335043396581295685780),(1384,139103590383803),(1385,6308978775),(1386,9150598491986426708088),(1387,69825297129531),(1388,3837377684776262672452),(1389,140203236507838),(1390,468430992873545735),(1391,990910129817288852),(1392,1139534415615606868),(1393,572024229395554336),(1394,123314344747334449559617602),(1395,572025876515348512),(1396,108312969494662),(1397,57181114761233),(1398,69827377405997),(1399,67076786634805),(1401,59380540940373),(1402,454892702778163205),(1403,76171551115762211568468092),(1404,9408947493956987895931),(1405,40878588668249656953003796924999204996),(1406,9408852908469007302810),(1407,58830852235332),(1408,8523726907),(1409,76170591758970140204089492),(1410,1148557009711014095),(1411,9076811514592278274183),(1412,140204712566957),(1413,932341890627543180),(1414,127008023109777),(1415,1139538263033618577),(1416,269902968788186869195566759980),(1417,269902968788186869195566759997),(1418,53332153065494),(1420,571992890025566240),(1421,981902380337037398),(1422,53332018831392),(1423,103912372674652),(1424,68723839295520),(1425,68725987065888),(1426,9408947493957323702462),(1427,9076798001594171441302),(1428,21103644601263457654040081686669410348),(1429,50583642480708),(1430,9408947485158948569250),(1431,139102986444973),(1432,468430992873914404),(1433,1117009263873753096),(1434,14352044306644888666156),(1435,106115624304785),(1436,1013428127954141332),(1437,76473634933671682308096188),(1438,9334921797191997907104),(1439,6912925781),(1440,9335115478367810846884),(1441,136904701567189),(1442,140201759989950),(1443,1026926829791813737),(1444,9335183031808640229538),(1445,69827377741889),(1447,3557064723),(1448,35737282281494),(1449,68916815471344631917691028),(1451,77078097870501145153880262),(1452,1148553159809269922),(1453,69827377766465),(1454,137997098688577),(1455,122408425186410819356295234),(1456,119688342092277903713206338),(1457,53332622827552),(1458,1121517267924459668),(1459,3837377684776531107872),(1460,563003286044188704),(1461,1004420928095387712),(1462,106115355779234),(1463,14610384306913283522592),(1464,119860593524904),(1465,1130504673687797908),(1466,252565763055637102945328340998),(1467,1139547610292060348),(1468,116557896908809),(1469,70126220933327874010955926),(1470,114905944997896),(1471,68723839320096),(1472,7859209291242790887558),(1473,68726725288027),(1474,122602056712224),(1475,69827377872990),(1476,9187586552975898673204),(1477,77078097870501143609884817),(1478,140204712829133),(1479,4464575992131244785671),(1480,6493974569610130817159),(1481,140204444549336),(1482,4787215711312250152694669966196900),(1483,68725986951233),(1484,1135033558257049705),(1485,8389402641),(1486,468427692862636064),(1487,1842000837849948164),(1488,2147663879),(1489,8389304402),(1491,563007134804754509),(1494,53332421566496),(1495,130307430326404),(1496,98531291680774055686422596),(1497,468430992672677956),(1498,3837386691975785865248),(1500,56629009989679),(1501,56629211316271),(1502,140203236532443),(1503,2150190453584585924434242635448324),(1504,1148557007630540963),(1505,130300651741244),(1506,954843394345042007),(1507,7674638256168252850309),(1509,572024229798355023),(1510,563017030878896181),(1511,131407076188294),(1512,53332622876737),(1513,1148544911525945506),(1514,1139547610292060344),(1515,71939646349011352927617092),(1516,9334710100518767632471),(1517,139102583545977),(1518,609136020532996765652402487430),(1519,74357424381469331744276614),(1521,126455112474729),(1522,1044961022799421613),(1523,129757876101284),(1524,6912925715),(1525,9076770979996407218326),(1527,959366237707739270),(1528,77078356160925530475372706),(1529,140204444524728),(1530,1121527164602982497),(1531,9408884439712974512290),(1532,37480722203628425615786021),(1533,10810269458237556883522),(1534,1139534415480692820),(1535,1121531560098963625),(1536,468429893161099300),(1537,58337681405932864185581713),(1538,1139540463198052540),(1539,8389435477),(1540,436899747497435168),(1541,563003285842878496),(1542,52232909922324),(1544,136903694680233),(1545,69823350849558),(1546,712771),(1547,125358688600164),(1548,5704802357),(1549,224855832674336),(1550,3984965149814423953453),(1551,990910679573217413),(1552,117661972824128),(1553,6509740052),(1554,6510256150),(1555,69827377668161),(1557,2147647505),(1559,486445941273698389),(1560,6509994006),(1561,53330676203540),(1562,114903663280136),(1564,562985691710398496),(1565,51682885287958),(1566,981901280825409620),(1568,140202632265903),(1569,1062963875161890992),(1570,495453140528414807),(1571,140202833731774),(1572,32038969451239472898392073),(1574,92368640671764),(1575,563003285440045109),(1576,9187591057124946780308),(1577,1121531562716307637),(1578,1013416030306050068),(1579,1013431976714305681),(1580,1013430876934693071),(1581,129757943029936),(1582,981902380739707084),(1584,5839167520),(1585,5704785973),(1586,5839003701),(1587,140203706294462),(1588,140202833592495),(1589,1139548160517480621),(1590,5838635016),(1592,314468809833471633322033012780),(1593,491573),(1594,1121531562716569813),(1595,76473118420332918764740776),(1596,6510272532),(1597,9335174021313602404500),(1598,69827377619015),(1599,1121518367436087431),(1600,16711999704),(1601,69827377635407),(1602,136904768684247),(1603,8560050449808729710601),(1604,9076838537839242788999),(1605,136904768757975),(1606,16912310364),(1607,1013430876934635615),(1608,139104127328388),(1609,5838979125),(1610,5838733320),(1611,572025878663061569),(1612,74357129229057803783684231),(1613,756672915240050772),(1614,986407079945396372),(1615,17614380569794185001388762192549527556),(1616,262463237855265752722788368388),(1617,9408852905718483189922),(1618,563003285440069692),(1621,3911124121526621863942),(1622,47834259144711),(1623,1035947775090065607),(1624,1148538315932745878),(1625,136904701386933),(1626,7121271967702995574920),(1627,121504558719036),(1628,68725987065921),(1630,4362256404),(1631,4686036001857030864941),(1632,140204712763580),(1633,572025878663061551),(1634,563017029335531597),(1635,136905707946153),(1636,6308945958),(1637,9335097462319832539309),(1638,140203236507841),(1639,140204712976574),(1641,8560320698774942154901),(1642,572025879535558743),(1643,1148555359436914863),(1644,110016824845891427021455428),(1645,1139534415213011140),(1646,1139534415481471191),(1648,563017029805154349),(1649,1040455223477985427),(1650,69826370846742),(1651,172884213794315999365151217887529065201710),(1653,140204444524760),(1654,247607957346947703477347958790),(1655,1148557009912447198),(1656,1008926177124515936),(1657,9335169517714511872120),(1658,55531041947701),(1661,1787965338097467410),(1664,980480551227301165146501726217),(1667,1139536614571810985),(1668,8302025743299115614368),(1670,140203236565158),(1672,55531042127892),(1673,6912925758),(1674,2576168108166508387948204992708652),(1675,46732801130504),(1677,140203236565127),(1678,1013430876934512785),(1679,1148555359906750654),(1681,68726255476821),(1682,180241),(1683,116561924366485),(1684,9335097462319831752757),(1685,69825498636353),(1687,53330676531248),(1688,69825297104934),(1689,47833453936662),(1690,5839044670),(1691,69825901289537),(1692,1139534415213011077),(1694,1315079681447600149),(1696,436895897461628950),(1698,68726725238869),(1699,1112492474403037348),(1703,69827377856572),(1704,68723839246372),(1705,495453140528382039),(1707,46733808074805),(1709,32947139744644019507281964),(1710,55531042127925),(1711,8389402704),(1713,1787965338097451012),(1714,218257487486985),(1715,19949084011750378241654793),(1716,1144038011215790096),(1717,9335174025162362724533),(1718,68725584339004),(1722,1010196854899879905402200621122),(1723,436899746557763616),(1724,69827176546369),(1725,12885942379),(1726,712789),(1727,499956188252192790),(1728,105561505751093),(1730,53332488618049),(1731,2150185501824687082370019671310342),(1732,563017030409134125),(1733,1148557008704020642),(1734,138546988802140),(1735,32039928803546090067722260),(1736,140203236565190),(1739,1643850149081956356),(1740,1639370194458026028),(1743,89618654216292),(1744,1819512527936544812),(1745,2150173131189928839054456693186604),(1746,68726724984883),(1747,68726725189692),(1748,123709958094993),(1749,1135026966690889852),(1750,1035947774888738918),(1751,1148544911861424294),(1752,1013416031178530978),(1753,101167217795220),(1755,17114579119),(1756,9408979010358152175778),(1758,14905446628856040955950),(1759,1008905279020638229),(1760,1139538264443093156),(1761,8523358268),(1762,1148475086497046598),(1763,562985691710447648),(1765,102266461036706),(1766,869299194304995488),(1767,9408979012007419617442),(1770,999917878962077875),(1771,116561924366471),(1774,1842018981268070406),(1775,30830043654138991824912388),(1777,97926828761958442332684358),(1778,609133602681357510002217107588),(1779,1013431976714690720),(1780,1315106070867517444),(1781,7121298999747663904928),(1783,9150620954450769625110),(1784,9076843046387410395302),(1785,123709823770784),(1786,1062963875161702575),(1788,9150337241971252297848),(1789,1139536614974103716),(1790,140204444156073),(1793,138005420900521),(1794,1121522215525195945),(1795,74659729681894428019957924),(1796,1148554809747873961),(1800,9298280535363259711612),(1802,4362256401),(1804,1148557009912340670),(1806,626465670110148971608518500514),(1807,1148557008704381135),(1808,9408956494009484279928),(1812,1139528366354800704),(1814,69823350874134),(1817,9150661540731674001528),(1819,1112516666678870180),(1820,11207589910),(1821,2535563671855448907461402672087084),(1823,12684271669),(1827,9187523506980572004536),(1828,1044941228771451043),(1829,1139531664957227170),(1830,140204713124047),(1832,468427692258238472),(1833,2147663877),(1834,1139548159442853941),(1835,1139533859148005463),(1836,139103590703292),(1838,9408979015856448610466),(1839,626472924070994128540360417464),(1840,1139516820744904866),(1842,136351858360373),(1843,1139516821416157346),(1845,1315106072478261252),(1848,1035933475532513344),(1850,140202699489448),(1853,1062977069368598703),(1855,1139548708260118696),(1856,1121497474097553571),(1857,140194712707159),(1859,139103724937380),(1862,71335183677954199131553924),(1863,1144040757646008425),(1864,4362240017),(1865,69825498456124),(1866,1126035161202991267),(1867,1035953269896061033),(1868,125355600846953),(1870,140204712960188),(1871,1121514519011033236),(1872,9224371956933029675195),(1874,126459139006569),(1875,1035951067718557792),(1877,1026943868463816800),(1878,1035953269560516713),(1879,124809201172684),(1881,109414628261896),(1882,9335092958719802507432),(1883,1139532216055480488),(1885,869299194305044640),(1887,9335169515514951745656),(1888,136904701386921),(1890,1139535515060002990),(1891,1819512527936528430),(1892,1819512527668027438),(1893,125358352932996),(1895,51682885386247),(1896,1031444175731146949),(1897,468418346275315733),(1899,5838733319),(1900,69826370871318),(1901,1139537711398051893),(1903,69825095983126),(1904,1148553159608279203),(1907,5838905376),(1908,6510272565),(1910,129757943210147),(1914,136349106503689),(1915,2150170653798176453410861072367660),(1918,53330676457494),(1920,76473265890690621108625570),(1923,1139536614571442302),(1924,8412372896833289756741),(1925,77077507502623843809411206),(1926,126457864577158),(1927,98966181159044),(1928,1548341),(1930,17114456257),(1931,7121298993148848414770),(1932,127558718431395),(1935,76775497444674020832575662),(1936,123709555335328),(1937,1139531664151920802),(1946,1824004582758588422),(1948,1144032512986611838),(1949,8302025743299115630788),(1953,218262923657225),(1956,11207614486),(1958,14966300769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5420d1c48d1131 0x220a8c0091966 0x5439645179966 0xc3808c948d43) (w 0x54409980010a76 0x1dc400086cf0d46 0x38c58a8bad092e 0x1cb63b481510266)) (q (w 0x6242db87870eed 0x1d8428c8bf50b5e 0x6244c0876c8313 0x1d9c0a884930a2e) (w 0x546640872d08a6 0x185c0c4c8af0011 0x1da20a8c1510af2 0x5441258edb1d82))) (q (q (w 0x145c294879a8a2f 0x145e0a8824b1db6 0x145c229825b0b5d 0x14a43cc415382a6) (w 0x15e628b815108a6 0x114c2bc8ec10ecd 0x124c4ac45798a2e 0x5442bc81530eda)) (q (w 0x1154760876b1d82 0xe745a445af8a2e 0x19042d685ab1386 0xa8433086651676) (w 0x8e44a182510902 0x114c22a86170196 0x9fc2ba85790a2e 0x27540a8824b0b5e)))) (q (q (q (w 0x145c294879e8a2f 0x54e0a881530b5e 0x1b3c35585bd0ce1 0x2de407e451796c2) (w 0x16be0a189ee8af3 0x33c20a9c1531901 0x2cc0a845bd89c6 0x10841ba84fc8c2f)) (q (w 0x1f84249872d81fe 0x30c0a981330c2e 0x2c4340478782a2 0x54411c81530f0e) (w 0x54c30b87f08f0f 0x146a3c3c7871686 0x2ec07c47898566 0x1a041b287868f17))) (q (q (w 0x1dda1b2c1530aea 0x15c471687a91d82 0x38c0a9815106ca 0x19e20a8c6170f0e) (w 0x115430a86770aa2 0x9ec004415389ae 0x9ec068877e86cb 0x3a407586e484f7)) (q (w 0x15c65c987788aa3 0x276a2bac2db1669 0x88c5e346178c32 0x1c1c4bd8e508447) (w 0x10442718ea08eff 0x1e4e75b86608f0f 0x1db23d7c8e30011 0x1daa3e8c57b1286))))) (q (q (q (q (w 0x2afc0a98767184a 0x5442758f1505e6 0x21364bd80fc9097 0x1dbc425883f0ed1) (w 0x1f4242fc4b902a2 0x54c3b58491018a 0x185439381630eee 0x185431488a90ece)) (q (w 0x16a42e9890c8fa3 0x191c5968b7116da 0x3c5417988830c0e 0x1854393840709d6) (w 0x314c00489010eda 0x102621984090c2a 0x33042e9c4e116e1 0x1c9c10f81bd144e))) (q (q (w 0x10243bb48858c2a 0x1026427876b110a 0xd4c071899d0ecd 0xb244fa48858ed2) (w 0x9e42ee885f165a 0x38c30a872718a6 0x177477380088bbb 0x17763b4876b0266)) (q (w 0x15ec38180b10eed 0x221463a89d108ae 0x5443b7824b0472 0x1d9a381c5dd0c2a) (w 0x48c4e8812d18c2 0x1c9c381800904f2 0x17762ee87690c2a 0x18243e886250891)))) (q (q (q (w 0x212c06c840705e6 0x18542ee84eb0812 0x19443328776880f 0x30bc15084810b2e) (w 0x32c2b48cf50842 0x177613c80088813 0x1c0e3b384991301 0x126420389a7131d)) (q (w 0x9e446180088fa3 0x1de431987d11152 0xc8c3b447d1880e 0x101c3bc89c90c32) (w 0xc8c381876c8647 0x1d9c470800904f2 0x1d9a191c76b0fa2 0x119c5ef46b98d72))) (q (q (w 0x2d4c75b8103183e 0x114c205861902a2 0xa72381c0910ed2 0x4cc061870312a2) (w 0x114c13c8b890e0a 0x1da430c88a90816 0x14743bb876b0122 0x49a35cc76b0d72)) (q (w 0x2f54104820b061a 0x175c237847516ee 0xec41e98b711d6e 0x169442485ef0bce) (w 0x1ae43b6857b04ae 0x101c0a887270eee 0x307c36d42098646 0x1db419a84088417)))))) (q (q (q (q (q (w 0x1dbc20a88850d26 0x9e4004820902a2 0x6347908b7084f3 0xc3617d823d09a6) (w 0x9e43b3832388ae 0xc8c10442798412 0x82444e88fa8647 0x826191876704f2)) (q (w 0x11c213cced10855 0x52622a81510292 0x139c41e83d711bd 0x6f43c943238c3a) (w 0x1da430e840b0646 0x1dd4393863f01ce 0x13ac3bc41bd8412 0x101e21c877687a7))) (q (q (w 0x2c0c216847310f5 0x13bc203800917de 0x102c30e8839037a 0x1b3a1e9c77907a6) (w 0x32b43428ced0b32 0x17cc31a80bf019a 0xa6432b88c50cb2 0x20b205fc239057e)) (q (w 0xafc05f86570be6 0x3a5c59840bf8932 0xa7c0ad816f0eda 0x2fc004896904ca) (w 0x2c0c2178c9d065a 0x19dc3b786030c0a 0x1dc43b1894b1882 0x6f43bb84ef0e4e)))) (q (q (q (w 0x2fe05b82090eea 0x2fc30486451605 0x6f417984ef016e 0xf4c3b48f4d18f2) (w 0x2fe3bc81bd0eee 0x3363b887630741 0x1d9a0deca670eed 0x117205fc0bf019a)) (q (w 0x1d3214cc20909de 0xf9c50987070592 0x165427e80090972 0x4cc39384990872) (w 0x1de405f8299037a 0x6f624c8776817f 0x143c28884db1341 0x14341a98b7c8533))) (q (q (w 0x3c5456d89a10ede 0xbec11e84df05e6 0x1dac22887690ef2 0x11a14fc0bf12f6) (w 0x3a6468680dd0406 0x26842a7404797c6 0xc41798c471a3e 0x25c0268071005a)) (q (w 0x201c2b783bf0136 0xfdc07385c517ee 0x11c14f8235028a 0x11443b487270ef2) (w 0x8243ba80bf0ed6 0x134741876e809b 0x1dd42288769008e 0x1de405f876b0412))))) (q (q (q (q (w 0x2dc4268850a808f 0x63414c83eb1342 0x1dac023830c809b 0x5f43474047817e) (w 0xb24141409782f6 0xbec11e884514fa 0x135c3938a130456 0x11c3b38d7d0ed2)) (q (w 0x1de405f876b0412 0x124c6bb8d8e808f 0x2fe3b880c51486 0x37618b888f0625) (w 0x2262066c0cd0ed5 0x269c661854d00fa 0x199c3b887630ed2 0x18cc329865703a2))) (q (q (w 0x147c4bb407d808e 0xa6606585f90bee 0x3fc14fc0c11499 0xafe09980690152) (w 0x3045668a4d1741 0x3fc6b280f8861b 0x2bc74c430d861a 0x2f1c038431397c6)) (q (w 0xd841e7813f0132 0x32ba038c2350076 0x4a404c84e307ea 0xd9c0298059027e) (w 0xec3bf823500e2 0x165464d4059869a 0x199c3b489a71afa 0x2b241f0830c87a7)))) (q (q (q (w 0x4cc24b8a5b09f6 0x2643808b7c861b 0xc345b0813f14b2 0x1c416c836700a6) (w 0x4cc1e9849700b2 0x8d401d87710ec6 0x1dd41a680470efe 0x2c4c49e40598412)) (q (w 0x18cc2488a031356 0x1dda038c4c3097a 0x1db42b7807118ee 0x105402387710ec6) (w 0xf8c2788a06861b 0xcd44a4837700c6 0x11c3b884c3061a 0x3442186c2090eea))) (q (q (w 0xf841f18321159a 0x2524241837700c6 0x231a1e9c335114e 0x1ddc5c3893d0b6e) (w 0x124c27b83df0a7a 0xc341e9876d0ade 0x1c9c3b88763046a 0xd3402380590efe)) (q (w 0x248a186c2090eea 0x2c442b7851908c2 0x165c3b887630eda 0x2e1c0fc850887a7) (w 0x31c20fcc4bd0c72 0x101e02387710ec6 0x23640fa8a4d04e9 0x7e43678407146e))))))) (q (q (q (q (q (q (w 0x229c3b187710a76 0x24f446481d107a6 0xc343b389bf1406 0xd7c02c834d008e) (w 0x26fc29d81f900fa 0x24f446481d100b2 0xb2c141407d808e 0x7e61778deb01ba)) (q (w 0xd7c75b8e4b0376 0x1f43bb8c9b0ed2 0x1643bf8727027e 0x1d9c1048775069a) (w 0x4fc0fc4059861a 0x1dfc3938e4b0376 0xd343bb82090902 0x13c40f0407d80b2))) (q (q (w 0x126403e41e187c2 0x5dc3f6405980b2 0x2e04460800880fb 0x23043d24177816e) (w 0x1b6c2f881250eda 0x1bc43bc809d130e 0x2b340e3869d0d1a 0x18c278838b0d5a)) (q (w 0xdec1bb8b9d00ce 0x2b7c216832d0882 0x1c9c3b8876302ee 0xe8c240853b0276) (w 0x187c02c8761069a 0x1ddc243840b06c6 0x124c3b3409d8932 0x126464d409d813a)))) (q (q (q (w 0x1dd404e87691afa 0x238c46b409d82a2 0x1d8c1c186c90eee 0xdea092c13b0e4e) (w 0x2d841968ae91e86 0x238c75b877915be 0x1d8c150875b1536 0x13e41a687270ee2)) (q (w 0x1d9c1b1835f07c6 0x27427e83e1017e 0x1643b0813b02a2 0x14a40048177024a) (w 0x1d9c27c872706c6 0x27427e83e1017e 0x49602c87610276 0x4943b4807f1935))) (q (q (w 0xf8427c8763017e 0x1d8409d809d09fa 0x1fe0a8877500b2 0x87c0e38b8d0ba5) (w 0x326a04ec61d0e4e 0x31439640bf9afa 0x1943bc41258926 0x1c9c3b888e302ef)) (q (w 0x2fc29480090ed2 0x7e602c87610eee 0x1a343618add067d 0x2da4242838b0d52) (w 0x2b746cc428389f2 0x1ac4342858f0dde 0x2a2c5548b6f1132 0x9c04f828309e2))))) (q (q (q (q (w 0x3fc07e882307c2 0x4ec0f7837b06fa 0x2aa453a86ae813f 0x1264031813b1516) (w 0x7e404f813b03de 0x1643b0807f0ede 0xa0e3b18771069a 0x2dba186c49903f1)) (q (w 0xa0c07c830d149a 0x27c033813b03de 0x1d8403f876f03f2 0x1d8c3b8834d00b2) (w 0x1dbc0a8877480ff 0x7e609d8760813f 0xa0e325875f1379 0x25ea186c64b0ebd))) (q (q (w 0x4b407180fd0282 0xe8e1f888b8867f 0xa8416588c50011 0x12b42d580c50cca) (w 0xe2c0968c1a8597 0x120424e848b1bce 0x1d8c06280491956 0xf4e26a83c10ee2)) (q (w 0x101e2e689b70ce9 0x1d9c1048c4f0ec1 0x20d42358a068813 0x189c2bd876d022a) (w 0x4ec24886190ee2 0x110610487610ece 0x348c19e8bfb0f49 0x4542b48515106a)))) (q (q (q (w 0x5443b787710ec6 0x1d9c204813b0922 0x11d61048761073e 0x5bc2cf89310a71) (w 0x13ac5ac448b8386 0x306c377848b09a3 0x4ec24887270ec6 0x1db42bd85a70eda)) (q (w 0x1d9c204800908ea 0x18641cf82090ec2 0x10242758abe8813 0x291a204c38d02a2) (w 0x12f43c24475822a 0x1d8c3b3849109f2 0x8243b0813b0ee2 0x2afc25c8b228917))) (q (q (w 0x5441cf838d0916 0x1d8409d84090ef2 0xa9c68a44098412 0x124431988c9056e) (w 0x10262048776856f 0x28e2245ca3f0ed1 0x74c16c8da10386 0x12fc30a86cd0ebe)) (q (w 0x302c2ca84b9134e 0x1c9c3b887630276 0x10243b482090ec2 0x25e2204c777073e) (w 0x138c5b845098566 0x8241414511853a 0xf6c421829c8a3f 0x186420c8b7109ce)))))) (q (q (q (q (q (w 0x8243b0813b12a2 0x106428f87788833 0x106605b84090eee 0x102c30c8511083d) (w 0x2fbc3c48008883f 0x1d8409d841f01d6 0x25e4004441f8412 0x76c63f848117de)) (q (w 0xc3405b872709d6 0x102420f87790412 0xc363bb84190ece 0xe0c3bc82d91e15) (w 0x5443af8a2d0506 0x8243b0876701b2 0x1ddc245830d08a6 0x1d9c248813b132a))) (q (q (w 0xc3422982090ec2 0x2dc07c87770916 0xa0e10487610276 0x2dc20fcc20903f1) (w 0x1c1c5c584610b96 0x25741ef83e11362 0x110431284ff16d2 0x10cc39387630cce)) (q (w 0x1d9c3b884910c32 0xada186c2090ec2 0x1d8c3bc88d70c72 0x8243b081510ede) (w 0x1db42b28474856f 0xadc1868bf30c52 0x124430c820912c2 0x10240fc8b1d0eee)))) (q (q (q (w 0x138405a42b78ece 0x13a45b840b5872e 0x544535846f061b 0xadc5b2840909de) (w 0x25143bc42838506 0x9161228008856f 0x12e40a8814d0edd 0x106624284f8829b)) (q (w 0x536141814d0ed1 0x18542e58b5d0ce5 0x8243b084f9134e 0x191441b8676883f) (w 0xadc10487610c2a 0x1d7c3b4841f16e2 0xa0c0a681bd03f2 0x53610487770812))) (q (q (w 0x6f640e80e70fb5 0x192c05f8e610015 0x2e6be80e70e72 0x7e61a9856b09d9) (w 0xade09880c30ee5 0xc1c5e681c5049d 0x1b02127c2af0ac2 0x59400442af87e6)) (q (w 0x926125824882cb 0x2212fc25f0011 0x984004426384c6 0xb0e161800884c3) (w 0x22164c2c90011 0x99c004426584ca 0x35612580d484cf 0x22068c0d10011))))) (q (q (q (q (w 0x34c004425984b2 0x9de13b800881a7 0xb420b4c1690011 0x90c00442d18496) (w 0xb1e16380088487 0x220b5c16b0011 0x92c13f416f82de 0xa06125828084ff)) (q (w 0x221f9c8e70011 0x28240044409942e 0x11065848008883f 0x2223acacf0011) (w 0x2fc4004448597de 0x13b64e380088917 0x22288c7170011 0x1a4400441238246))) (q (q (w 0x14f645180088a3f 0x222a7ca710011 0x314400445d38f76 0xb3e16780088c4b) (w 0x36fa347cd470011 0x36e400446918496 0x21e04380088d73 0x22360cdb10011)) (q (w 0x36cc00446f1911a 0x1c5e6b580088e07 0x22396ce070011 0x3814004474d9c12) (w 0x1e1670e80088eff 0x223c4cdcf0011 0x362c00447939996 0x1f465ca80088f77)))) (q (q (q (w 0x223f6ca650011 0x92c52948079cc2 0x1f063e080089047 0x2236fc6df0011) (w 0x2834004482d9e46 0x20f64f18008906f 0x22421c24b1e1d 0x46400441938326)) (q (w 0x211644f80088233 0x22233c24b08cd 0x2ffc004484b92ae 0x21ee5f2800890bf) (w 0x3ad2081c24b0205 0x5c4004424b8496 0x22165b9800882e3 0x22444cc530011))) (q (q (w 0x5cc00443d187a2 0xd661ac800882e7 0x222dac5b50011 0x47c00442198432) (w 0xad615a8008823f 0x22446ca470011 0x9ec00447818f02 0x240c76381d28013)) (q (w 0x9ee09882e11196 0x8e011802112e9 0x223e3ef81510fb1 0x47e0a18117023d) (w 0x30343f3833b1131 0x20c42df81f5079a 0xb6443388ef0cda 0x1cf43f58231062a)))))))) (q (q (q (q (q (q (q (w 0x50c31987d30f62 0xaf415582a10196 0x1f4c08f83d91076 0x10ec1798dcc823f) (w 0x50c41d82a1023e 0x47e39e86c10fa6 0x18cc33687831061 0x47e08f87688557)) (q (w 0xaf66418c7d06f9 0xa3a2dfc2a10435 0x1e0e389828f80d2 0xc5c18c82ef042d) (w 0x1fc244dc2310286 0x8e408b889f8162 0x50c3b4889b04ee 0x226e13e8768822f))) (q (q (w 0x169c2f783af0a71 0x197c2cb8c2e9147 0x2cf409f87828cbf 0x8943f281330dd6) (w 0x8e439e80b10fe2 0x1da42c0889b0462 0x8943b446eb8186 0x1fc23c1c73d1136)) (q (w 0x35f43f448a78166 0x90c30948af911e 0x102c13c46138c8e 0xac078427988a2) (w 0x22c630e8b268057 0x1e62153c2a70d0d 0x1a1e39c82e10d82 0x1b0617d86b703a5)))) (q (q (q (w 0x1f6c68048b985c2 0x1ec38048d38f5a 0x1eb407e88d30d46 0x1ee09987d301c6) (w 0x5fe61d817f0879 0x234e07187fb0cd2 0x1c040ec83551869 0x1aac6d187dd0a1e)) (q (w 0x2bb405d814304e6 0x13143cc823905fa 0xb9c17284b9098e 0x1fec0bf81910d0e) (w 0x116c0fc87d90aee 0x38c03d87d50ece 0x18843e987ad0fb6 0x5d43f1407b8c66))) (q (q (w 0x1e620bac2d905c2 0x223a005c1750016 0x3d63e987d901ea 0x19ca0bac1cb1839) (w 0x131630e864509c2 0xed43058d2704c9 0x6b444a89ff147a 0x1b4437084c889c3)) (q (w 0x11a62fe866f08d2 0x301469c8c9119b5 0x114439784128a1f 0x34e405987a88ce7) (w 0x128c53b46738ce6 0x19cc1e846878952 0x276426c88390d0e 0xf4630f840b08a2))))) (q (q (q (q (w 0x19ce1a685451299 0x27b2343c60504c5 0x98a06ec0dd1cce 0xcd444646d1846e) (w 0x105c65246e18ad2 0x105e24885090566 0x3572284c2a11d25 0xaec1fc48e38642)) (q (w 0x8e412880f90552 0x4b40ff80c3025a 0xc521fcc7b10fd6 0xfe617983f9042e) (w 0xfe413b80f113e9 0x1d1c0bd82310e7a 0x1fa42e685b70f36 0x3a7444f43f98b8a))) (q (q (w 0x70244fc239042e 0x227c13b81970482 0x17142e683f90fce 0x2c6a0cbc79b0e7a) (w 0x2704120cb4509ca 0x9021fcc6790bda 0x273410b424187ea 0x4b418b83150336)) (q (w 0x293437942178462 0xdac1ba8a1d01fa 0x24c4898029176a 0x199c3d8856d0a2a) (w 0x1c4c12085eb0b2e 0x19e425c84fb096e 0xdac2be87e686d7 0x15dc3f48241042e)))) (q (q (q (w 0x12e425b871307f2 0x45c3f282f30cf2 0x1da43cd8231032e 0x58c453885e832f) (w 0x1da444d873d0c2a 0x58e3cd81970fde 0x1b220cbc1431079 0x1dac3af84f9097e)) (q (w 0x169449142178ed2 0x1a82120c4b51d5e 0x14e21b5c40f081a 0x2c921fac5a902de) (w 0x26d429c43f98c02 0x12d673d83f2881b 0x4d43b182170eed 0x1ddc24c876b0ec2))) (q (q (w 0x2e3473a421789de 0x353c2b080388d43 0x1dc43ad81310cae 0xb8c319864b0ec6) (w 0x131c3ad81d305ba 0xc0a01cc0bf0c96 0x193c383407d80fa 0x311c4d08da10426)) (q (w 0xb64142807d0ef2 0x4c415c83031dae 0x1dac20287630ee2 0x1c1a202c0bf0b2a) (w 0xb6423280bd817a 0x11c5c388310b6e 0x16543b584050ec2 0x11dc5b84405817e)))))) (q (q (q (q (q (w 0x11965f18e990626 0x307c21680a71bc9 0x26840708b07099e 0x2f8c18984650c3e) (w 0x29e228840b0e4e 0x3e4149812d0671 0xfc4228850681c3 0x88465e87608627)) (q (w 0x114414980e11342 0x3f40f68c488673 0x2a2c5bf89bb1552 0x10b43b084810262) (w 0x349405c87070442 0x28bc3bb87630ee2 0xce4228840b016e 0xc4c5b8422181b2))) (q (q (w 0x88626c82211342 0x133c07080b70859 0x102c06c82210946 0xf7c21340e188a2) (w 0xcb41bd837712f6 0x14bc2f242218856 0x165c150848504ca 0x1ddc49e88c90166)) (q (w 0x12ac1f583db06c2 0x181411084811342 0x102c2238449069a 0x27843bc80a708a2) (w 0x1eca053c4d901c2 0x17143b78be306a6 0xe43bc86790b6e 0xc0c16c84050972)))) (q (q (q (w 0x1da4073875f0262 0x9d201cc761014e 0x2cdc16c8a370752 0x101405e82c1098e) (w 0x2fc071828b0542 0x11c053876903f2 0x2b4c46c40e18072 0x12e462b80bc8443)) (q (w 0x195c11e84050902 0x2fc02380e10c66 0xe417d80a70ed2 0x1dac3cb80be8073) (w 0x11c10b40a78072 0x1dac0738433014e 0x12f420c40a78072 0x2d7c5588638817b))) (q (q (w 0x1ba43768b110d12 0x2fe328859f137e 0xf72070c4e30619 0x119404183ef00b2) (w 0x38401c876b16e2 0x1a1202cc0a70ed2 0x2964235870114a2 0x26fc5b081d118e2)) (q (w 0x296c24b893d0cae 0x1dc424c81330b2a 0x1dac02386330ec6 0xf1465c42178072) (w 0x195c31a84fd014a 0x1d7c145c499014b 0x1d8c10b87610276 0x85e32580390ed6))))) (q (q (q (q (w 0x4fc3938e6501b9 0xc36310828f0e0e 0x12bc31889f700b1 0xbbc597850308e6) (w 0x2cdc16c82eb10ce 0x1ddc0d680470e4e 0xafc1524059842e 0xc3402c870712f6)) (q (w 0x1ddc3b187711d32 0xe43b58133042e 0x37d40e04059808e 0x3adc27e816f07be) (w 0x181c30584810fa2 0x21244ff8ad1112a 0xe43b587270b4a 0x5be10b8777035a))) (q (q (w 0x5bc10b830d0eed 0xe43b5813300b2 0x27410f8eb680b3 0x85c3bb80a70ed2) (w 0x1dc402c876102ee 0x82a01cc0390ed6 0x13a407580e91d6e 0x114c20584710896)) (q (w 0x16601c87750c32 0xedc32e8631110d 0x3843bc8eb70856 0x1d8425c84eb09d2) (w 0x1dd4229840b0412 0x255404a409d8072 0x3a7c01b8031109a 0x1dac09d877901a6)))) (q (q (q (w 0x22a419186db04fe 0x3c3406c80e90956 0x20e42248abf03b6 0x1c9c02c803b013a) (w 0x102c104876102a2 0xe43ba861908a6 0x54c08e814880b3 0x1de42b884d713c2)) (q (w 0x164141876b08a6 0x1dda04ec0390eea 0x1d7c240809d1192 0x1dd4104872703b6) (w 0x1dac26c80590072 0xe43ba80590506 0xd4c1bc842a80b3 0xf7c1f8897b06d6))) (q (q (w 0x1f3428585070282 0x1643b481510ede 0x27601c877508ae 0x1dd4104875f196e) (w 0x1da2053c64b0072 0x1de40268059067e 0xe43ba8457014e 0x2804255809c809b)) (q (w 0x13601c8775009a 0x33bc0e385cb1d6d 0x1dac0a687270c2a 0x27601c8775009a) (w 0x29e313857b0121 0x1d8402c8d2b0ed1 0x1de401c87750412 0x136026876b013a))))))) (q (q (q (q (q (q (w 0x1de204ec615038d 0x8243b08d2b0d42 0x1643b480390eea 0x96463d40e1809a) (w 0x9fc2ff86030cc2 0x115c29684ab014e 0x1da410480e10ed6 0x16601c877500b2)) (q (w 0x1de4070c8d71061 0x8243b0804d0972 0x1643bb80390eea 0x5343b5804d09be) (w 0xe601c877500b2 0xe43b38e550a79 0x1a4c141876a809b 0x1dc471d877c80b3))) (q (q (w 0xe43b382fb0ec6 0x127c67041498eee 0xb8c3bb86330292 0x16e401c876705ba) (w 0x5263bb8831170e 0x197431888d70cdd 0x52633381490b4a 0x75c16583d31cfd)) (q (w 0x31520a9c0390ece 0xfac286816f818a 0xe447f876709aa 0x1d9c2d9850c82ef) (w 0x28c14941db8072 0xe2c18e85fd1bba 0xcbc1ab853f0642 0x11841bf837d066e)))) (q (q (q (w 0xfc41fb8b7112f6 0x1d9c3b1877107be 0x5144bd40a38072 0x13640edc50d03b6) (w 0x2e1c2dc81770146 0x23fc0a987770c66 0x1dd401c853b17c6 0x28e0a487610412)) (q (w 0x153414481d1017d 0x20c44d58491127a 0x274c3b540bf8c66 0x28e01c87670146) (w 0x1de4437890f0eed 0x1d9c05180470ec2 0x16c45b841498072 0x187426b81c68417))) (q (q (w 0x85e01c872711fe 0xe43b3875f0435 0x11c10b82598eee 0x1dac051877904ff) (w 0x32c74840a38292 0x92c100882c8293 0x15bc1d9873b116a 0x4ec09242018a32)) (q (w 0xd1c100876b024b 0x214c52b8761007a 0x1d9c39385a51d0e 0x28c3b7856f0072) (w 0x1d8405f80468403 0x14743b187711972 0x1da205fc0390ece 0xe43b38d7d09b2))))) (q (q (q (q (w 0x156c22180548507 0x2e1c16c85b70ab2 0x142c28683f71062 0xa0c30f8519008e) (w 0x1dac6be8769015e 0x15bc1008777017e 0x28c3b780390ece 0x38633380e080ab)) (q (w 0x17145de875116e1 0x35f43b480af0ade 0x152141c0390ece 0x1de4070876102de) (w 0x1ddc05f876b0506 0x1d9c051876f0402 0x235c51b40558072 0x1ddc2e280a38ef2))) (q (q (w 0x17143bc40bf8b6e 0x194c57c877881c3 0x165c0b8416f927a 0x24ac101841702de) (w 0x12e43b080bf0ab6 0x124430f851900aa 0x2fe01c87670eee 0x4b42fd843f0251)) (q (w 0x2b0444c81af1212 0x1dc40f482ef040a 0x18cc4d581d10ec6 0x1d9c0238491127a) (w 0x156c49581790072 0xcbc086416f8a32 0x16dc51b8c71035e 0x24f44d581d102de)))) (q (q (q (w 0x11c31984bd0986 0x1dc43bb8491017e 0x187c02a84b90ec6 0x104a05fc0390ece) (w 0x3a1c01e84ef08be 0x54401c85a50a62 0x15425c80bf0a32 0x127c49e40bf8e4e)) (q (w 0x169414187770ef2 0x1dac01c87670b2e 0xf457d410d817e 0xe408685310a66) (w 0x1d9a086c61f0a32 0x1dda0b7c03911c2 0x75a0b7c16f0496 0x85c3bc8d790c62))) (q (q (w 0x19042ea820a82e3 0x6b402687ed0cca 0x1c9c3c981710ec2 0x16dc05f876b0a32) (w 0x1432026c16f021a 0x8f42e480f10a02 0x28dc05182d90ec2 0x15425c87270cce)) (q (w 0x4342db80bf0ed6 0x384026877702de 0xa1413d404d821a 0x1b1c5d840a38262) (w 0x1362b7804c817f 0x115430b8b0706cd 0x95c02c40e18c32 0x436123866280b3)))))) (q (q (q (q (q (w 0x199c46b866d0c62 0xcbc1f1837682df 0x117c03f844482e3 0x17fc27787750072) (w 0x1dd42b584b90c12 0x5bc334810d0ede 0x6b406788d480ff 0x1d8444a84930542)) (q (w 0xe43b3805500fe 0x1fe2d2804d00b2 0x3140988da91899 0x1fc3b581530ec2) (w 0xe43b380550972 0xf24197887280ff 0x25ec230837d06fe 0xf7c1f883f716e2))) (q (q (w 0x1dc412c817703b6 0x10cc02a84b90ec6 0x1dbc02c87750ad6 0x1fc01c8767009a) (w 0x3b4c58e410d89de 0x32ac588832f07c6 0x1c449e835703a2 0x12f426184911356)) (q (w 0x1daa038c6330ad6 0x1fc3bb8071021a 0x1d8c3b880590eea 0x15428e80390ece) (w 0x118a026c04d0ede 0x1d8c3b889b10ebe 0x13fa02cc777008e 0x1543bb805907c6)))) (q (q (q (w 0x13402387610866 0x1de443780390ece 0x1347834055809a 0x16427f877680b3) (w 0xe43b3805507c2 0x15602680470ec2 0x1de402a827f0ed5 0x35f43b3404d809a)) (q (w 0x1343b480558072 0x5441cb80e0809b 0x1a4c630876880b3 0x1d8401c87670262) (w 0x21c43b340718412 0x1fe02684810072 0x356c3b78be3103d 0x165c28e877114ae))) (q (q (w 0xffc196832f1326 0xab44e784210bee 0x11c31986570582 0x1dc44b2807f0ec2) (w 0x134240851d0ec6 0xe43b380710eea 0x1c601c8767018a 0xe43b387710155)) (q (w 0x12b42528b710782 0x13424080710eee 0x13601c8767019a 0x1c601c81250ecd) (w 0x361a03fc8f104c9 0x4ec1c1830703da 0x3361a689488157 0x2e7a05fc6ad017d))))) (q (q (q (q (w 0x10841c58025049a 0x16642cd887d0906 0x24f446489bf1d32 0x1ddc0a684910eea) (w 0x1db408a87630ee2 0x38601c8767009a 0x1a5c1bf80450cfd 0x2a740b08aab02e2)) (q (w 0x14aa022c0250802 0x114476410d83a2 0x120c47b89bf0842 0x26440f080be808b) (w 0x148c54f85f1091e 0x27a05fc483185e 0x1343b68e990ad2 0x32479a8584813f))) (q (q (w 0x3854748874b024b 0x3cc1ff86d6829b 0x1d2c092835d083a 0x3ce28a8bb31662) (w 0x107407d8021193d 0x3ee52e81608043 0x336429e8af51b2d 0x190424e85fb0802)) (q (w 0x26040248d11094a 0xb2c06283d316e2 0x45402a87690ec6 0x1db404f8c070eee) (w 0x49601c8767009a 0x22ec085c0c50215 0x27c092876102a7 0x1343b68763022a)))) (q (q (q (w 0x1daa092c0390ece 0x112038c12500e2 0x21f44a181cf019e 0x27c07080bf0c96) (w 0x1c43b08047022a 0x1dc4092876b0926 0x1db401c87670ec6 0x22aa01cc055009a)) (q (w 0x35f408f4045895a 0x12ac6f94047882a 0x9f401c404d8286 0x1c62408de680ab) (w 0x9bc0bc85770ab9 0x8e4519831505b2 0x8c417d84ef10da 0x1344be80390eaa))) (q (q (w 0x60c17782f4813f 0xe4118809f0baa 0x49c0748108813f 0xb14519808910ee) (w 0x8c426a8397062a 0x13bc436897d0113 0x13401c875505f6 0x379c2408caa817f)) (q (w 0xb64137817d0782 0x21b404f8813017e 0x206411c82fb09de 0x1f7c065897d09aa) (w 0x22743c1409f809a 0x2fe6be803904fa 0x1ce401c827d0449 0x27e026809f017e))))))))) (q (q (q (q (q (q (q (q (w 0x30c2268af51941 0x217400080db0fb6 0x299c3f181f30a2a 0x8e404f856d009a) (w 0x214416c8088817f 0x50c0268739017e 0xd4c6e2843a817f 0x13405f811f03f2)) (q (w 0x22205fc09f0ada 0x15dc5bd40898286 0x23bc428817901b2 0x3d41af808905b2) (w 0x137439c80bf0fb2 0x3992044c039009a 0x21242f780bf8afa 0x192c43083eb01ba))) (q (q (w 0x2240a187d70e72 0x22604f8621009a 0x287a06ec28f0e35 0xc62070c00d068e) (w 0x21242f78f01017e 0x38431083eb0b4a 0x50c04f838d009a 0x2bfc56c88e2809b)) (q (w 0xcd414c815f125a 0x20140388074817f 0x9444488049017e 0x50c26a80cb0472) (w 0x22402383c1009a 0x2d1c2e38a188093 0x13402485651d4a 0x5446d64049813e)))) (q (q (q (w 0x3a04112404d8e6e 0x1fba038c23104fa 0x219c78b40758dd6 0x13bc038875510da) (w 0xe4118823905f6 0x1246be8ae1165e 0x133c39b407180ea 0x226147871e80eb)) (q (w 0x12467984d91b52 0xbdc01c409f80e2 0x1c6038809f01c3 0x12b42d58f110cc9) (w 0x3d65fe8c3c813f 0xcb419a8a3d0db9 0x10840078019002a 0x68208ac481094a))) (q (q (w 0x34009815500de 0xc6418a8e6510ce 0x143462b85e10bc6 0x136408a8b2f0cca) (w 0x256c150815b0286 0x1884024883b0196 0x27c07a804700e2 0x1d92023c0710092)) (q (w 0x114466e88230b5e 0x11c07381170816 0x21a023c04900e2 0x12601c80470286) (w 0x1f8a038c4810841 0x34d416c82e11c32 0x197a043cd7d06a6 0x54431088af0ad2))))) (q (q (q (q (w 0x308404387d31c06 0xd9429688af0092 0x14b460b81510c42 0x1e4423a409f86ca) (w 0x9c42fc852502b6 0x204c1678b4881eb 0x209c17080f50ad2 0x38c3aa87a71012)) (q (w 0x28a07ac66101ce 0x4c408ac46b14b2 0x1e6c3f9811f85c2 0x22f42cb80f50fd6) (w 0x12400084ab180a 0xcd408540f5813e 0x30842b680010fa6 0xabc647410b8092))) (q (q (w 0x1f8c3188641110e 0x1f8a092c86b0cc2 0x11ac05c80a3015a 0x12941578131124e) (w 0x38c70a8711024a 0x116c0858d7d037a 0x3d46108c1712fa 0x1243258001013e)) (q (w 0x50415789cc813f 0x3f42bc8bfd00be 0x1ce409880e307e6 0x35f402480e70236) (w 0x1f8c1b28dfc81eb 0xd94296410b92fa 0x1d543c48826824b 0xb8408584ab024a)))) (q (q (q (w 0x3d46be82a103a6 0x4943d3410b813e 0x35f407a810b0f32 0x1fca07ac09f0092) (w 0xc0c16c82e118d2 0x1cf43cd83f30262 0x27c150804901ea 0x308432687a6813f)) (q (w 0x319431587ee81eb 0x12407a809f0956 0x15a419a88f48217 0x1f4c19a80cb00e2) (w 0x25f40a888af010e 0x12407a810b182e 0x2ecc05f4071813e 0x217419a8cf512b6))) (q (q (w 0x2522043c2390a2a 0x38a2025c0430096 0x8e422680490562 0x2ab2038c09f00e2) (w 0x1c401c409f8956 0x387c570886a817f 0x3d40c887e281eb 0x15cc00583010542)) (q (w 0x1246be811b01ce 0x27fc1438ae08017 0xc0407ac2a1112a 0x35f408d80bf0072) (w 0x16dc633410b8092 0xb6417087b30876 0x155c1a9810b024b 0x46c07380bf0016)))))) (q (q (q (q (q (w 0x2e01c80491afa 0x1ce42b5825b0aad 0x96a085cd7d01ce 0x49e6be80e70e72) (w 0xbfc0938d130aad 0x2fc01c810b0016 0x2e0248d7d0236 0x35f408d80e70249)) (q (w 0x3d418141258092 0x49c2ab8353024a 0x46c01c810b0016 0x2e6be80bf0092) (w 0x1f2207ac61d09a1 0x1b601c806d00d6 0x42e06d80df0cfd 0x155468b80431475))) (q (q (w 0x39ac34b869f0216 0x49624c83928087 0x2d02021c2390085 0x1dfa093c5a50af6) (w 0x1c435e87d318c6 0x1c6024879b0072 0x58605b850904c1 0x125c0338a4d01ed)) (q (w 0x5840b7c0ff01f2 0x62430288930276 0x1f943d887eb06ca 0x58601c858100e2) (w 0x58447481718562 0x14a41b2416182b6 0x6220bbc0391822 0x109429483650d0e)))) (q (q (q (w 0x58401c858102ee 0x67c0c086fa82ef 0x20b43028dcb0ba6 0xd940c480090dbe) (w 0x31cc004c5810e7a 0x76e0bb803902c2 0x76a0f0c51b0fe5 0x5840bb80090562)) (q (w 0x20ec3a640098072 0xe42c08e930fe6 0x1f4c0b880710fca 0x331c3b440098012) (w 0x1e6c44d86610bfe 0x1bac0d641618012 0x586004879b02c2 0x109437581ad0a3d))) (q (q (w 0x331c608860508b2 0x243cd889b00e2 0x1afa004c03902c2 0x341c01c40718452) (w 0xe20b0c4ab017e 0x23543c241718d7a 0xa8439e80c50ed2 0x12ac3e981990902)) (q (w 0x372c39d8b1a82ef 0x190c3b482870afa 0x1cf40bb81d70c82 0x664143876882ef) (w 0x5de0bb89ff112a 0x1f41538a931631 0xf9405e86cd0716 0x1fca03ec633027a))))) (q (q (q (q (w 0x69c01c413d82c6 0xe442586dc8333 0x15942b5856d0dfa 0x76e0d68260834f) (w 0xe20f4c60f04c1 0x5ac01c42018462 0x8265cd872282d7 0x6a105c24504c5)) (q (w 0x26c427c42179736 0x160401c4225963a 0x1744303894a8453 0x13ac666423d89ce) (w 0x2b145a28cf08497 0x19143a08bd31382 0x171430d82f30cea 0x96e2bb803884b3))) (q (q (w 0xd343c7425984b2 0xb6469a827504f7 0x1714071892f07f2 0x13a42de427f8c36) (w 0x18fc30e89068507 0x79e11581e6850f 0x211a115c5ad18d5 0x17d44c18d79079a)) (q (w 0x15b40bb87e68513 0xadc0f680048527 0x3e418380410606 0x1606182b101fe) (w 0xa9623783bb1635 0xab6244849b0555 0x24a157c3850991 0x21fa0ecc59903b2)))) (q (q (q (w 0x13541ce42b78afa 0xf7c1f642bf899e 0x1b9468e85070036 0x194c6a784810572) (w 0xd1c2288eed0b2e 0x18cc192832d057e 0xebc2eb85e48597 0x1bd4165838d0b4e)) (q (w 0x1bf42b583250372 0xc92165c6930f92 0x149c62342cf9e32 0x3b844528ed106d2) (w 0xb3c1a3840b08a2 0x1f24192861d09ae 0x12042ec42cf8d26 0xb2c49e861f0ab6))) (q (q (w 0x25cc37381550dea 0x2ba419585330b2e 0x3c641a38451057e 0x343416742bf864a) (w 0xafe15f832502aa 0xafc165c57d0071 0xb3e22885ae857f 0xc94167847d0e5d)) (q (w 0xd2425485df0dea 0xafc765834b08a2 0x1cbc096851a859f 0x27c024818d0542) (w 0x177c37a82cf0eb2 0xd2476584510952 0x27e19282bf0696 0x175c01c85810bc9))))))) (q (q (q (q (q (q (w 0x63619281b902a2 0xb6425c81430115 0x6443fd817f0dca 0x7e407687490aee) (w 0xe437d81b901c6 0xe441c6818d0f92 0x27c1db83af076a 0x3a0a045c667064a)) (q (w 0xe46d786fd0ad2 0x1bec1c6899f02aa 0x1d741a086dd013e 0x462045c3250116) (w 0x55457480390166 0x12437382cb064a 0xd22076c08b0692 0xae46a7408b8116))) (q (q (w 0x25cc77686e70b2e 0x1cbc574832b0af6 0x636045832501da 0xae41658bc31dd9) (w 0xc943978bd90dce 0xafc0c68754857f 0xc94076809f0df6 0x185463a40ed8116)) (q (w 0x11e46e2418d8af6 0x367c1a9818d0f92 0x22c28e80ed0eba 0x2f1404f86fb064a) (w 0x290a045c09f0df6 0x1b8c04586ff065a 0x1cbc09d8004813f 0x1bfc18d86d90462)))) (q (q (q (w 0x3c7a076c3250116 0x3b41a48ecb071a 0x57c04985970372 0xcb419286fd1662) (w 0x2b5c34440ed8dba 0x168454e86e9097a 0xe941d584fc82bf 0x4ec55b8bb502be)) (q (w 0x73c01c80ed0f82 0x1bf428a80931662 0x1b74196831b0db2 0x1bec04f8bc10dea) (w 0xc943ac808b0dfe 0x8d412d84cc8127 0x18e454988d881db 0x1cbc1708d2f0cda))) (q (q (w 0x26441cf801b01da 0x3a541a4863115d6 0x1b64049853b0c3e 0x2f0437a832d0636) (w 0x22c37f86fb013e 0xc943a283250eb2 0xe4643837a8127 0x157c575834d0036)) (q (w 0x554574832d0656 0x96c04586ff064a 0xc943a286fb0c3e 0x22140998a9881db) (w 0x10e413b8a5f196a 0x1bfc205832515d2 0x118c20c415f8116 0xc1c10a86b50d5a))))) (q (q (q (q (w 0x63609d8ab70572 0xe2c06d80250d19 0x6e605e80fd01fe 0x6e427a84f30aa5) (w 0x66c1bd837f06ae 0x1bd409f809b00be 0x634372815f0c3a 0x73c04f831b0db2)) (q (w 0x3b2c56385991662 0xd241dc85151766 0xcb4575801b0466 0x22c37f86dd0dfa) (w 0x6c11985ef0072 0x165c01c8ecb15d6 0xcb404586ff158e 0x1d1407686dd0dfa))) (q (q (w 0x24e37d83250126 0x27c01fc03f0071 0xc9437d80930eaa 0x2b8c05e8b288127) (w 0x1bd205ec6330982 0xd6c37a40ed9a56 0xd4c3a48daf0aee 0x4fc04d805f06f6)) (q (w 0xe4118832502aa 0x2bac00d83b91d96 0x267c04586ff065a 0x24c2198349071a) (w 0x14545d9847e82bf 0x17c0d085770dfa 0x2f4071870901fa 0x83c0e581ed0b32)))) (q (q (q (w 0xae4174872912ce 0x1b9c0af872f0276 0xcb418d86d901ce 0x1b74192815515d2) (w 0x24c04586ff013e 0x1a400d409f8072 0x2ba402f81a10466 0x1d5401c858102aa)) (q (w 0x1bf205ec325013e 0x27c3aa8151144a 0x27e04980bd064a 0x283c05ec5690df9) (w 0x2f20afc5650dba 0x2f604f86dd02a2 0x2f43e4835b1d59 0x24c04f856502be))) (q (q (w 0x24e04586ff064a 0xe204fc27d1c91 0xa8403f40bd86ca 0x32920c6c96f02bf) (w 0x1bfa0afc49102be 0x19620cdc08b0872 0x14cc39785970572 0xe40aa857d0232)) (q (w 0x2ba4195819b0932 0x22c37f8093064a 0x46609986fe8117 0x22c3ac8dfb0071) (w 0x24c1928ae90656 0x8cc2cb8a968117 0x17dc00d852307ee 0xcd46888e910be6)))))) (q (q (q (q (q (w 0x336c17086e3018a 0x1b740ac86f50e8a 0x1bfa049c08b143e 0x56437a809300ca) (w 0x1b9c39780390db2 0x145c24789428127 0x18e441782a3149a 0x4ec0ff82e1118a)) (q (w 0x8e4129815d0e5e 0xe741688cc082ab 0x3140aa875d043e 0x1b2c0c486ff0dc6) (w 0x18642c082f7123e 0xcac36c80930eaa 0x6fc0ab81b30636 0x1b9c0458a1f0dba))) (q (q (w 0x39341ce40938072 0x55630a8b8d1dc2 0x1bd469580bf0dfd 0x35f43aa873902aa) (w 0x1cbc04986fb17b6 0x24e373808b143e 0x5ba04fc581013d 0x55e09981558186)) (q (w 0x1f040aec31b0db2 0x24c02486ff05f6 0x1bea0c4c0390dce 0x1d746be819b94ce) (w 0x6ce37380930312 0x2f6c3aa809f0071 0x1d740d987391782 0x24e37380930312)))) (q (q (q (w 0xbb430a80550bb5 0x1b9c049863f0456 0x1f24073819a813f 0xe204fc6e7013e) (w 0x1bfc049815d100e 0x1b9c04f86f50092 0x16944fd8536813f 0x3b20aec08b0656)) (q (w 0x902076c5810e9a 0x3b404882570af6 0x27c37284570dfe 0xe541cd80e70e6e) (w 0x2463738093071e 0x1c9405386150de9 0x10ac240819501da 0x1b94194808b0122))) (q (q (w 0x1b9c0738737013e 0x24c1ca839b071e 0x29e06a842e8123 0x29c22b8efd0dfd) (w 0x39c39b809101c6 0xe6c1ca83290116 0x1b943738093071e 0x19437a4091813e)) (q (w 0x29e19386d91162 0x13ec24383e10241 0x125c05384b909f2 0x308c07f80d900ce) (w 0x24c09d831b0db2 0x27c3728cdb0dfe 0x24437d86e70116 0x2d843d786f481ab))))) (q (q (q (q (w 0x29c06c80fd0e02 0x13f41f184f90972 0x1bfc09d831b0db2 0x2e404f86e519b6) (w 0x10c424080910df6 0xca437380d5016e 0xe2053c08b0126 0x356045832b056e)) (q (w 0x3e402082b10155 0x1b6406a86dd01fe 0x336c37f813b0636 0x27c37280910df6) (w 0x22c37380a70186 0x24606c8c308083 0x1bf40ae80870db9 0xc9c048844b0c3e))) (q (q (w 0x1b9c1cd8c5d0652 0x32c0498395071e 0x13bc020845f0dc6 0xadc36e40918c42) (w 0x22c195856d0072 0x1b92048c6e70122 0x24437f804918c6 0x24637380410dc6)) (q (w 0x1a2c4628bbb1b79 0x7fc2358d4101b6 0xbdc37f82390276 0x13418d86d90072) (w 0xe6c62e80910e6e 0x32c0498395071e 0xe204fc0410dc6 0x27c37280a78702)))) (q (q (q (w 0x317404887370c32 0xe541c7839b0082 0x35f40de40918126 0x24e00b8092813f) (w 0xa0a055c6490f0d 0x187405a40d589b2 0x3b631e848a816b 0x88a0aec5c9030d)) (q (w 0x16ec50d4187801a 0x65618f8b748313 0x12d20cdc5671439 0x32401141b38cb6) (w 0x32628a8b8e8047 0xe20dcc2270071 0x15fc01c416582ca 0x6fe2b98038837b))) (q (q (w 0xe20e5c2770071 0x87401c42238466 0x63e0c78038843b 0xe2035c06b0071) (w 0x60401c416982d2 0x60e0c180388303 0xe20c2c1850071 0x5b401c416782ce)) (q (w 0x67e0cf803882db 0xe20cec19d0071 0x68401c41a5834a 0x68606d878a8073) (w 0xe82113c5890b85 0x104371831b0db2 0x296406f80a28457 0x2443d786f505c2)))))))) (q (q (q (q (q (q (w 0x1b6418d80490dca 0xe6c62e822b0dfe 0x24c1c78041072a 0x4c407240a38dce) (w 0x1b9437a82e10146 0x8ac37f80490f5e 0x3174048831b0db2 0x24c1c783950736)) (q (w 0x14d2020c0410dce 0x250a048c2cb02d6 0x124443e8ca5049a 0x15b436e40a3866a) (w 0x283c19385588457 0x96c37a832b0b8a 0x8ce05980408463 0x1bf211ac61b0461))) (q (q (w 0x67a120c151167e 0x5e42f3891103be 0x33540efc9b30b6e 0x1bd469586e50402) (w 0x2f404888ad0dba 0x192c195808b0452 0x54437e82330082 0x8a405e862e849b)) (q (w 0x8cc12686ff08ae 0x9063e482410dc6 0x1b7437f86e10dc5 0x2f40488c8b0c5a) (w 0xcac04580410452 0x1bec0a886fd0466 0x1b8a120c7c90482 0x111c228824d818a)))) (q (q (q (w 0x50c094853b0076 0x95e16c84d90dca 0x1bf430f89ad0499 0x136406c80ff04ae) (w 0x1714785424d81fa 0xb8437a82578cf2 0x3f406c84d9049a 0x2dfc020424d85b2)) (q (w 0xbcc12b4277849a 0x35140e88d6c84af 0x3cd466286af0556 0x16ec33984510dc6) (w 0x10cc36c831b0a96 0x17ec2fc84d909de 0x9bc2fa866d047e 0x6a4169427d8082))) (q (q (w 0x65437c89490b82 0x26b43718ddd198a 0xf3413e86fd0c3e 0x95c37a866d1a62) (w 0x3fc13785f50bf6 0x136413b86e5034e 0xc6c13a80d901be 0x10cc02082330db2)) (q (w 0x1b720cac24d0482 0xd342b786e31292 0x187c2b1855b135a 0x11a20d3c2410656) (w 0x1504048837b1e12 0x69c37e856b0a8a 0x9ac33784d9079a 0x3f42db80d901b6))))) (q (q (q (q (w 0xcac0458633146e 0x13bc21980410466 0x6540bc824d0482 0x28419a86e2834f) (w 0x3f436e80d913c2 0x5f42b5809101fe 0x22c36c831b02f6 0x65412082330656)) (q (w 0x149a050c1a70dea 0x158c33c832705e6 0x135c05086fd0b8a 0xcac0d386f50c3a) (w 0x2860ca81790482 0x1b320bdca931021 0x1abc5d38d2306a2 0x145455b86e310d2))) (q (q (w 0x11442db8aa91516 0x2b42f584810dfa 0x199c30e864f0462 0x8ac36e86d90636) (w 0x50404d83bf0482 0x6c11183f700be 0x244020864b00d2 0x22c19582330142)) (q (w 0x2b9c6c4817a815b 0x2b437a86331196 0x1a402086d90dca 0x8cc05080910dba) (w 0x1e2056c08b0656 0x143418c809b077a 0x8cc05681cb028a 0x6c11183f700be)))) (q (q (q (w 0x1e626c80a100d2 0x10540cb80d70e05 0x8cc0e540a18466 0x7d414440a18142) (w 0x2b61388275047e 0x1e405081310dc9 0x1b94353801a8143 0x1b8c2288131025e)) (q (w 0x46400dc0790142 0xc6409f821680f3 0x72c00d86ff0082 0x2abc54382010466) (w 0xc6c048822b0dba 0x10cc195808b0db2 0x10400d86ff0932 0x13f41e282410466))) (q (q (w 0x10424c807909f2 0x216203cc01b0dfe 0x28627e83c508c6 0x126418d84f90572) (w 0x1bfc372813b0082 0x26c203cc0790036 0x1bea06bcb83127a 0x1bd208cc0791afa)) (q (w 0x15b4120417d846a 0x8040e58316832b 0xb6437f86e50286 0x5f43fd835b0322) (w 0x1e437d823304b6 0x100c55e847e82fb 0x34cc4c4843d0cd2 0x1454622835301c6)))))) (q (w 0x1bf428a831b174e 0x1bec020819502fa 0xf2c110404180f2 0x330c66a89250a9a) (w 0x3cc6330982 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,161635055099923),(2,3911007016939516329988),(3,139649050722388),(4,139104932773974),(5,1139534415145148503),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1013428123457339524),(15,262463238002875734110423367686),(16,144297005627753963531118449434435319414804),(17,46732801024005),(21,62871669760841433385934900),(23,11419163622717449078783037762463095051958756720644),(25,262468980880201815603684622340),(26,97926828761958441661038596),(28,1044931881714614408),(29,15436669071),(31,16711868629),(32,80273342496869),(33,3763586197733159378948),(34,139103322087612),(35,139103321989173),(36,16980385985),(37,544991085953605639),(38,981897982155620454),(42,16711688377),(44,136904298946775),(46,7305658333200229924999),(48,13540410107939457957927),(50,69826102698049),(53,9731907719),(54,1116972981668618360),(56,7121298998648018059409),(58,74961702855361106359713912),(60,38388006936220545789386818),(61,7896161296496068599892),(62,314474552821496182661750202385),(63,56826081301418733940015156),(67,468430992874053685),(68,136349106503733),(69,108311694327940),(71,1148555359436914878),(72,125909249589300),(73,89619191332988),(75,262474421304599456974683562005),(78,9408979025201693687970),(79,68177841971287),(80,309514329777766464941046857760),(81,4612154448320481894453),(82,37782510945674915326951456),(83,16712122561),(84,6509740049),(85,120960977658043),(86,38387490409351740098183190),(87,127008962699471),(88,8389042226),(89,1024053),(90,1148544363515281623),(94,16711622708),(95,139103523578070),(100,544992186538917895),(102,896282853078900744),(104,117107988783156),(105,117107988668468),(106,122609976574048),(107,20771378196849113179449797110888235074),(110,9664553013),(112,16711950551),(114,3911007016940120309782),(115,139102516093015),(118,9408979023550479794228),(120,869298643609600052),(121,90552633044050378262602380754552405437754189763764240),(122,140202162356386),(123,119688342092277902438055968),(125,250089580044518055501608591364),(128,698108523804098572),(129,10000326709),(130,130300651741281),(133,213859440975876),(134,468429891147636781),(135,572025873629356040),(137,8449613206687674122437),(138,4685950412570973683744),(139,123709421002838),(140,80273342496853),(141,9335016377178527531072),(143,69826102444097),(144,32039854985043497655132164),(145,9408708773485896532020),(146,138552692973661),(147,1139547610291863716),(158,117656200593472),(163,1130525566757953671),(164,46733606690833),(165,563003285440184340),(166,20106662774525608744300355048903581713),(167,69825901371479),(168,2040039),(169,3837377677627759280193),(170,4685950429613470949408),(171,572015433302425653),(172,140204712419449),(174,8523427190833897922695),(175,53803250067910460447424564),(176,139103322161365),(177,140202094542912),(178,11611185204),(179,15369347237),(180,11074052148),(181,15369281588),(182,15369281669),(183,4685950429613470777364),(184,139103590686933),(185,9298122889581065871412),(186,468429893160804397),(187,1139536614907363414),(189,38387896255731911054688272),(191,8560329651540451844118),(192,11745419399),(193,15503581351),(194,15503515783),(195,7674683292164526555269),(196,572014334193737775),(197,126455515504774),(198,53803250067907711668355124),(199,12416589991),(200,1044962115666501697),(201,990910679572701236),(203,1013416031379800116),(204,1044936280432214152),(205,110621361619237330831917126),(206,828759099600830600),(207,1044936280432230564),(208,3557031955),(209,2535563671855190644037171483623468),(210,1044936280432230536),(213,74357719601440902302318798),(214,139101174472756),(215,563003285440143392),(217,626467785730337810705343070260),(219,8781695134059420057773),(220,1450157),(222,16712016101),(223,15638257893),(224,102266259734690),(227,9408979023552426246306),(229,12953526324),(233,4362584124),(234,1044949475578585250),(235,139105000005852),(236,4612235524109293625421),(237,9334921797192131969076),(238,126455515504777),(239,5111741693214010275829812816552023),(240,9371909807048072069152),(241,1135037413527748797),(243,8707732500884695056524),(244,1022420481855356980),(247,3837386676580475330592),(248,468430990793498671),(249,572014334193319983),(251,1062977070776754213),(252,69827109380183),(253,1787965339506835479),(254,631425288912419899384035377314),(255,3557031941),(256,1581233),(260,1143993478646046817),(261,828752501322965044),(264,436884902143975441),(265,68723839180817),(268,9298118361792853803060),(269,8389304380),(270,1450159),(271,140204712845519),(273,1450129),(274,20937491109218588311316098979652452384),(275,2555858464184223903071265800699922),(276,2040041),(278,1013430876934693072),(279,2150190453584585924434242635489284),(281,80273342496821),(285,270245116848013317),(286,1148545463832207567),(289,12550823988),(290,12013690932),(291,103910358917182),(292,102266595065909),(293,140203236450497),(295,562985691106353184),(299,9408839394919600799878),(300,1148544913606451296),(301,1908967),(302,14228693133),(303,846777896962129972),(304,846777896961998900),(305,828760198978109492),(306,846774597487591476),(307,846777896022474804),(308,136904567349461),(316,69219305198682468769243342),(317,1148545463831027751),(319,1148545463832264791),(320,136352328261685),(322,1823994135116398598),(323,140204713033943),(325,4612122903879489126432),(326,1837537925454864445),(327,434193),(328,4685936918816468164630),(329,9335065928869056684118),(330,567510734566326359),(332,55531981676597),(333,1139537714687484116),(334,9076770979996205965462),(335,218257487486997),(338,8744761115165628940374),(339,15089999660526313381934),(341,2576175536713659888931101622157374),(342,2576175536713659902441901108248638),(343,12913153249393488019533),(346,127008962355252),(350,572025879132758024),(353,106115557187636),(355,139100906020916),(356,106115557072948),(357,1908965),(361,8275532635339926829490472726577196),(362,138551351550127),(363,9335083946563684704276),(376,8523251542751781896337),(380,76774980764684476340158606),(382,56080931921940),(389,628943666141044532477641040034),(405,124804368744580),(408,53332153065504),(409,1328598176105644038),(413,68726255427661),(414,55531511914501),(419,116561924366468),(420,125358017388676),(423,8275532635339594788097145954648108),(428,574473397238435683150463270964),(435,126457663250566),(437,117112150016204),(449,53330676531260),(451,8389140542),(452,9408852906269715611783),(453,15053020595190753755202),(460,1823994135116406790),(464,58280626528322),(465,1139534415682797773),(467,1139536058171293783),(473,1044961022799651021),(481,71334445664062866655125668),(483,9408956492909435781240),(488,8523409190181766955072),(492,138552828133500),(505,1139514621251829812),(506,1044961020786090036),(508,1148548762098712766),(515,9408965512754483560623),(516,8449437545956878884916),(518,70126147029229946415054908),(521,8523395679932774629508),(523,70126146709437536547643445),(525,32040260898990309553471508),(527,1022420481855488052),(538,127002116546625),(539,51133398310982),(540,8389402677),(541,139652339761278),(544,140204712501300),(547,999917878962077846),(563,68916741670855884969902133),(565,262151),(566,563000536660877332),(572,89618654371945),(573,1148545462288638128),(574,8523849793),(575,311992023466418580665611681858),(577,53332421550148),(587,6510190624),(601,1148536666665394383),(603,6510329873),(610,140203706245335),(613,1139535514053419196),(614,1139538262832316561),(617,1013430327178862752),(624,9335083942172886859828),(630,869295894025084980),(639,563003285440168001),(641,9335178503470135394356),(644,103912372445249),(647,1139534415213011132),(648,8412584593501419110416),(653,69823350931488),(660,532533),(662,1139547610023633080),(679,8117540287063797047348),(680,968379483135443008),(682,3557081110),(683,1139537163924217958),(686,1044962121573064870),(688,59927746158624),(698,1751958533525987372),(705,32038969482772916761436166),(711,68726725271643),(712,563003284097843253),(713,15436906723),(714,8389402718),(718,1139533865389334624),(721,1139536064412590180),(730,959370085729984564),(735,12684599381),(744,9408884439714182652111),(750,136902151184436),(777,9408947487359112798260),(785,76473745681688469708644537),(786,9187591057124946509876),(790,1121523864994226360),(795,69827176439887),(796,69825498669118),(797,8389304385),(807,140202833838225),(828,140203706269886),(829,1135032458745126981),(830,30225580730828577084637190),(832,138555176222816),(833,123159664394325),(834,1787965337157812228),(835,1112490274037334068),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(839,1112492474402897972),(840,1008859098793811989),(841,136904567431383),(842,68723839246356),(844,3252517),(846,3350821),(849,3252519),(852,14352044320389790793794),(853,1783483730447679532),(855,1819512527466643500),(856,1842030525603495980),(859,954868682508107837),(860,9408979010358152020020),(861,292768064666263573),(864,954831846116958270),(866,3252549),(869,9335160511064878801074),(870,14942340130748496445506),(871,14610298737421724516418),(872,828752501322186803),(873,3318097),(874,3318111),(878,1026900988382969956),(888,1112492474402766900),(891,9408879927867479441540),(896,218257487446025),(898,139102919524565),(900,53332421566486),(902,609136020754362200886062203014),(903,1026926276277772352),(907,9335174025162362724404),(910,5838544903),(916,53330676514864),(917,8191223667918795579534),(918,74659729681894428019818548),(920,116561924366501),(921,30830043577577798159613956),(922,1108005919353659542),(923,1117012568181407864),(925,1139538264174731440),(927,1139534415213011092),(929,544992186539229222),(931,544996034964398118),(935,6845816885),(936,1071984270032773325),(937,1139529467276435661),(939,574474001959604417141375287428),(953,292763115857379348),(957,963875881762865213),(960,42374132427736578579893967428821090356),(966,103907406004244),(971,69827377766487),(978,88255422209552704338296836),(983,1148557007630123060),(985,4058752127208035762239),(987,1144039658134085701),(989,1148557008703864884),(991,1144039658134380649),(993,68725584339012),(994,1026937271394050132),(996,1116972980930379896),(1006,32040297616812779986280454),(1021,1044962115666501694),(1032,3910970979345934680080),(1037,1135032458745421929),(1039,468430992672546863),(1045,62871780490838325389951121),(1047,46732801212438),(1049,6308946005),(1050,53332488609824),(1051,8560320691626237272116),(1053,5704745013),(1055,56631157776406),(1056,5838733332),(1057,83023128199221),(1058,959370087072161844),(1063,1148554809748234455),(1064,4161183766),(1066,50583374045204),(1067,9408839395470833500310),(1068,2535541388632694783153534759567392),(1069,126456656355462),(1072,1067469668241670228),(1073,1035951066040688711),(1074,1134995625105686592),(1075,106115691282594),(1076,495453140528439366),(1078,1116981226327769152),(1079,140204712960220),(1081,262472306053458114634320543810),(1082,1148544913472061602),(1084,1148544913942167758),(1085,1044961022799355956),(1086,468429892758446116),(1088,9076811512942943682710),(1089,140204243116222),(1092,1121531562716307508),(1093,56630687809558),(1094,455599717226260582550557196340),(1095,116556286443604),(1096,3557064724),(1098,139103590645948),(1099,139104060145843),(1100,262470492037476332793191841836),(1102,136904298913976),(1104,17046528094),(1105,1044961021390094500),(1106,9076811516241478590662),(1110,140204444549304),(1112,9408839394920943370390),(1113,76471494534826903252738116),(1115,609133602644441471966393925640),(1116,954832948380205121),(1119,68725986926624),(1120,4362510356),(1121,68727664812085),(1122,4026966036),(1123,1071984268623085677),(1124,69827377725500),(1126,69823350849574),(1127,572025878327337013),(1128,9076816018191838306482),(1129,1044962115666698327),(1133,69825297129494),(1134,53332622712849),(1135,1148557009711120606),(1136,8389304373),(1137,262473816841743702751833014276),(1138,17614360195767043513140630773060124676),(1140,4026966052),(1141,563007134804353069),(1143,4161183782),(1145,70126147164337935236415580),(1147,3984965149814021595204),(1148,69823350874150),(1150,53332018733109),(1154,563000536660975669),(1157,1026926273861558336),(1161,544994935452770340),(1164,130857454665901),(1166,1044961022799618212),(1167,136904768676053),(1168,9408974512256620175567),(1171,5839003668),(1172,1148555905367113890),(1177,69827377766453),(1178,8560320698775009263749),(1180,10133700616),(1181,77078356097894921062064160),(1182,69827377856604),(1183,70126147164337935236169813),(1184,68725181521973),(1185,55531511914516),(1187,8412580039323250327572),(1189,140204511650014),(1196,55531511914549),(1197,5704687652),(1198,53332488495121),(1199,4538191810746502094868),(1201,57181517258799),(1205,1143993478645817425),(1206,68725651431484),(1207,563000536661000252),(1209,1139538264443338916),(1211,46732801359908),(1214,136353804877944),(1216,6778749013),(1218,58830852235349),(1220,5839142982),(1221,53332153114677),(1228,7121298999747529801873),(1229,140201625485474),(1233,5839044646),(1234,53332622442513),(1236,1148553160883421371),(1237,563017030140862524),(1239,1108009767241474203),(1240,311992929939422362203222278210),(1244,972895731307806868),(1245,8389140528),(1246,69827377668156),(1248,130857454641328),(1250,4058752127208035762198),(1252,136905708314808),(1253,138553499295951),(1259,74961665957369359715844246),(1260,8523409190731657134287),(1262,83015275544584),(1263,936860884424458385),(1264,1148541614467752086),(1266,8412580035474758303764),(1267,869298094524874897),(1268,314470321470415540720478142508),(1270,869298094524874912),(1271,1013428677844246688),(1272,1013428677844263072),(1273,869295894897680544),(1280,138555177050236),(1282,1139547607807819828),(1283,32039928803546090068017158),(1285,140204713099439),(1289,9408839394919600980130),(1290,7674714826158011121799),(1296,563007134804648013),(1297,14227628085),(1301,56630687997974),(1305,1139516821281816738),(1306,66527634972742),(1307,69827377872958),(1308,9408947485158747242658),(1309,1324114368895565830),(1313,6510256196),(1314,9335178526562966872196),(1316,382843355748802580),(1318,218257487486980),(1323,129757876101316),(1324,507923),(1325,69825498669088),(1329,851230912812589076),(1331,140204712845505),(1332,13221855373),(1334,8302021240249244057760),(1337,1117015317564457080),(1338,222655533981702),(1340,9335088446322269692009),(1342,1148541612991152304),(1345,16912310332),(1346,8389484636),(1349,68725651284027),(1350,8389361723),(1351,9408965508355497582782),(1352,1117010915222388856),(1354,68725986992195),(1361,1139548160517439581),(1362,1639378441399271473),(1363,563017027993190445),(1364,563000535318634528),(1365,468429892288651341),(1369,1004420927289540672),(1371,3837386693622905561120),(1374,468430992672809039),(1377,1135029716073300092),(1378,1148545463832150192),(1381,37480722217145821701881900),(1386,9150598491986426708088),(1391,990910129817288852),(1392,1139534415615606868),(1394,123314344747334449559617602),(1397,57181114761233),(1399,67076786634805),(1401,59380540940373),(1402,454892702778163205),(1403,76171551115762211568468092),(1406,9408852908469007302810),(1408,8523726907),(1410,1148557009711014095),(1413,932341890627543180),(1414,127008023109777),(1415,1139538263033618577),(1418,53332153065494),(1422,53332018831392),(1423,103912372674652),(1424,68723839295520),(1429,50583642480708),(1430,9408947485158948569250),(1431,139102986444973),(1432,468430992873914404),(1433,1117009263873753096),(1435,106115624304785),(1436,1013428127954141332),(1439,6912925781),(1445,69827377741889),(1447,3557064723),(1448,35737282281494),(1449,68916815471344631917691028),(1451,77078097870501145153880262),(1453,69827377766465),(1455,122408425186410819356295234),(1456,119688342092277903713206338),(1457,53332622827552),(1458,1121517267924459668),(1459,3837377684776531107872),(1461,1004420928095387712),(1467,1139547610292060348),(1469,70126220933327874010955926),(1471,68723839320096),(1474,122602056712224),(1475,69827377872990),(1478,140204712829133),(1480,6493974569610130817159),(1483,68725986951233),(1484,1135033558257049705),(1485,8389402641),(1486,468427692862636064),(1489,8389304402),(1491,563007134804754509),(1495,130307430326404),(1497,468430992672677956),(1500,56629009989679),(1501,56629211316271),(1502,140203236532443),(1503,2150190453584585924434242635448324),(1509,572024229798355023),(1511,131407076188294),(1512,53332622876737),(1514,1139547610292060344),(1515,71939646349011352927617092),(1518,609136020532996765652402487430),(1519,74357424381469331744276614),(1523,129757876101284),(1524,6912925715),(1525,9076770979996407218326),(1532,37480722203628425615786021),(1536,468429893161099300),(1537,58337681405932864185581713),(1539,8389435477),(1540,436899747497435168),(1541,563003285842878496),(1545,69823350849558),(1546,712771),(1548,5704802357),(1549,224855832674336),(1551,990910679573217413),(1552,117661972824128),(1555,69827377668161),(1557,2147647505),(1560,6509994006),(1561,53330676203540),(1564,562985691710398496),(1568,140202632265903),(1569,1062963875161890992),(1571,140202833731774),(1575,563003285440045109),(1580,1013430876934693071),(1581,129757943029936),(1585,5704785973),(1586,5839003701),(1590,5838635016),(1592,314468809833471633322033012780),(1593,491573),(1594,1121531562716569813),(1598,69827377619015),(1602,136904768684247),(1604,9076838537839242788999),(1606,16912310364),(1609,5838979125),(1611,572025878663061569),(1612,74357129229057803783684231),(1617,9408852905718483189922),(1621,3911124121526621863942),(1624,1148538315932745878),(1628,68725987065921),(1630,4362256404),(1631,4686036001857030864941),(1632,140204712763580),(1636,6308945958),(1639,140204712976574),(1641,8560320698774942154901),(1642,572025879535558743),(1643,1148555359436914863),(1644,110016824845891427021455428),(1645,1139534415213011140),(1646,1139534415481471191),(1649,1040455223477985427),(1650,69826370846742),(1651,172884213794315999365151217887529065201710),(1653,140204444524760),(1656,1008926177124515936),(1658,55531041947701),(1661,1787965338097467410),(1668,8302025743299115614368),(1670,140203236565158),(1673,6912925758),(1677,140203236565127),(1681,68726255476821),(1682,180241),(1683,116561924366485),(1684,9335097462319831752757),(1685,69825498636353),(1687,53330676531248),(1689,47833453936662),(1690,5839044670),(1691,69825901289537),(1692,1139534415213011077),(1694,1315079681447600149),(1698,68726725238869),(1703,69827377856572),(1704,68723839246372),(1705,495453140528382039),(1707,46733808074805),(1711,8389402704),(1713,1787965338097451012),(1715,19949084011750378241654793),(1716,1144038011215790096),(1722,1010196854899879905402200621122),(1724,69827176546369),(1725,12885942379),(1726,712789),(1727,499956188252192790),(1728,105561505751093),(1730,53332488618049),(1732,563017030409134125),(1734,138546988802140),(1736,140203236565190),(1744,1819512527936544812),(1746,68726724984883),(1747,68726725189692),(1748,123709958094993),(1749,1135026966690889852),(1755,17114579119),(1758,14905446628856040955950),(1760,1139538264443093156),(1761,8523358268),(1762,1148475086497046598),(1763,562985691710447648),(1770,999917878962077875),(1771,116561924366471),(1775,30830043654138991824912388),(1777,97926828761958442332684358),(1780,1315106070867517444),(1783,9150620954450769625110),(1784,9076843046387410395302),(1788,9150337241971252297848),(1800,9298280535363259711612),(1802,4362256401),(1808,9408956494009484279928),(1812,1139528366354800704),(1814,69823350874134),(1817,9150661540731674001528),(1819,1112516666678870180),(1820,11207589910),(1823,12684271669),(1827,9187523506980572004536),(1829,1139531664957227170),(1833,2147663877),(1835,1139533859148005463),(1836,139103590703292),(1838,9408979015856448610466),(1839,626472924070994128540360417464),(1848,1035933475532513344),(1857,140194712707159),(1859,139103724937380),(1862,71335183677954199131553924),(1863,1144040757646008425),(1864,4362240017),(1865,69825498456124),(1870,140204712960188),(1874,126459139006569),(1875,1035951067718557792),(1877,1026943868463816800),(1881,109414628261896),(1885,869299194305044640),(1887,9335169515514951745656),(1890,1139535515060002990),(1891,1819512527936528430),(1892,1819512527668027438),(1893,125358352932996),(1895,51682885386247),(1896,1031444175731146949),(1900,69826370871318),(1903,69825095983126),(1908,6510272565),(1914,136349106503689),(1915,2150170653798176453410861072367660),(1926,126457864577158),(1948,1144032512986611838),(1949,8302025743299115630788),(1956,11207614486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb846bc8d890159 0x10436e40ad8c66 0x22c19582330122 0x1ee03d87e08083) (w 0x22e0dc81670071 0x30c158823b0009 0x20740bec131000b 0xb2c2f441958f96)) (q (w 0x6a60e58310834f 0x85e0dc821d0381 0x316203ac4d500e9 0x13643e9422188aa) (w 0x169c1a085388457 0x8ce2058f3a8463 0x169c10082cb0bdd 0x150c2aa423587e2))) (q (q (w 0x8ee2fb80e31312 0x1e82120c23704c9 0x9643ce424d87a2 0x9de16c808e84d7) (w 0x24d213ecbdd17d5 0x5b60df851902da 0x1f72141c3451371 0x102c13e41f583ea)) (q (w 0x13c0298bea84fb 0xa840ad8126809f 0x1a5412882530ffe 0x9c44840538472) (w 0x1ac5c840278052 0x49e11488ac8053 0x21a45c3881f1ded 0x18cc28a89e90cda)))) (q (q (q (w 0x1e7412587f68513 0xf3c62142b79002 0x1d0416480f4857f 0x6a2167c7ff0166) (w 0x2cc10082d185e6 0x101a167c7ff059e 0x330432e83f30762 0x1e7216ec63f0b56)) (q (w 0x4c04942e38a52 0x22c44eb4093801a 0x2ecc5fc42e986ce 0xbae28a8af31662) (w 0xa1a176c3671961 0x5940cc42f58b8a 0xbde0c080510382 0x22c408480570255))) (q (q (w 0xbcc44180eb0c8e 0x18740088af71586 0x364561825680af 0x36ac22f84b284af) (w 0x96c56284c51382 0xbfe1ec82010b8a 0x604212804f0339 0x90c02086610a06)) (q (w 0x99c12f80d30c16 0x6b40e585b50d1e 0x60c6f8404f8402 0x6400d419d84b6) (w 0x12b4252800f002a 0x25cc39d87308603 0xa5c30382170a62 0x192c049889503ae))))) (q (q (q (q (w 0x2f5a14bc2cb0b4a 0x17240ce821d0a26 0x1243cc430d84b6 0xb5e06582d68623) (w 0xffc5d9810d1595 0x145467a8af30842 0xb5c3cf890b13ca 0x15ac3ca864b0196)) (q (w 0xb5e72c8972821b 0x24c165816b0366 0xafc22243138c96 0x16a40dc85ee857f) (w 0x4dc45b43178596 0x36ac390841100d2 0xfac1ef83f107ee 0x2aac07d837e826f))) (q (q (w 0xcf459581cf05d6 0x202c33d887d11ee 0x5ac29c40fb8f96 0xe2438641cf8596) (w 0x1d0a18dc61d09ae 0x2ecc503804b06ae 0x242c3cf85151442 0x73a025c56b0f46)) (q (w 0x66a18eced10b4e 0x1863a1886900c2 0x7f20cdc56f0ea1 0x7f62e28ac51232) (w 0x229433c83d70635 0xc7e26b840b08a2 0x102190c18100dd 0x3e00c8015001e)))) (q (q (q (w 0x80456289c107d6 0x562e28bbd04b6 0x27bc26989f1001d 0x50e22881430033) (w 0x2f9a00cc4510031 0x1ba191c1670b52 0x6640cf8031030a 0x96c28c816b0122)) (q (w 0x51c5e78444864b 0x187433b86790c12 0xbae24182ea828f 0xbaa193c2cb1275) (w 0x360440e42eb866a 0xcae16e800e8653 0x24c30e821f016a 0xbac2d1432f8c96))) (q (q (w 0x1ec409d8327163a 0x192c47e832f0fd2 0xbae6be862108be 0xe82117c773045d) (w 0xce60008337903a 0x35f460d834f0449 0x2aa40d78a850002 0x124427e84f9078a)) (q (w 0xb2c1fa80f4844b 0xce409d8224867f 0x28e2112c2eb0cce 0xc5c0ea8bd10972) (w 0x3a7410f800f0762 0x11e4752856510de 0xbae05a861d0cce 0x35f4175856b0fd1)))))) (q (q (q (q (q (w 0x3a942b284171732 0x1834669826485d7 0x2d4406c84490c22 0x28416982a10d62) (w 0x2aa427e84b9078a 0x2a1454584f9035e 0x2e6400081310922 0x15b42b2861d065e)) (q (w 0x188422f82eb02d6 0x15ac2ab40a19d4a 0x8dc1b9815e8683 0xb7c18281eb04de) (w 0x13f41e282d30d62 0x2a5427c81af1552 0x4ec2488a851516 0x5ac05083411732))) (q (q (w 0x894752856d05d6 0x292050c62108be 0x2963d684990d6e 0x30220afc1751b41) (w 0x14545b3847f086e 0x199c1938331074e 0xcba112c56b06a6 0x4ec3d687db000a)) (q (w 0x1405287e0800b 0x28409d862108be 0x21642788de2800b 0x89c15386c51aa6) (w 0x302c23f838b0d9e 0xcc43f081ef117e 0x1f4c1a98be9044a 0x1f642b5813b000a)))) (q (q (q (w 0x199c05087db0f5a 0x1e8c1d08798800b 0x2472002c0050f2a 0xf045d98cf10a26) (w 0x25c11b88e48143 0x2aa40c68421003a 0xe7c24d83471516 0x1f0c2358c1b0716)) (q (w 0xcb40508131065a 0x1d04165816b067e 0x35f43f287b50ff2 0x8204bc7d50ad6) (w 0xe2c079869d1a7a 0x30045d9859b029a 0xcec691851515e6 0x1ffc04b87f5066a))) (q (q (w 0x117c05a82e3065e 0x1e742b58d7d0fca 0x1ed43fc87d50fee 0xc02002c621000a) (w 0x25e0e38021960a 0x3a945cc8021052d 0x3a010c61d000a 0x1c82050cc471106)) (q (w 0x1204598864f029a 0xc5c07d880b0cf6 0x70c30e84d7026e 0x1ebc40a809301ea) (w 0x1404980210002 0xfac23d402198c6 0xb2c0b588a3001e 0x16a41e1833e8127))))) (q (q (q (q (w 0x82079c1650372 0x8601082b90436 0x5c00680130035 0x3ee0bb80be8037) (w 0x3ec1ec877b0435 0x860028d7d0042 0x25e30e84d7012d 0x1acc53a8e910429)) (q (w 0x36842ba846b026f 0x1b0409889bb05be 0x25c3f080f50386 0x1eb43ed8739000a) (w 0x3a0c3e940978042 0x843ec856b012e 0x1ebc180810c8043 0x1e64610872f043e))) (q (q (w 0xa84079804a812f 0x238407a821b093e 0x30843d080970f52 0x14010872f0f32) (w 0x860138420800b 0x12e17984eb028d 0x25e002862108be 0x3a32079c01b1945)) (q (w 0xa8453e41478b52 0xb24168414d9076 0x5340028201031b 0x135c00d82011426) (w 0x1f8200dc005012e 0xbec04b83110166 0x3ca00dc01b000a 0x1404b801b0396)))) (q (q (q (w 0xbec6be81628037 0x3712002c01b000a 0x1f643e983530ad6 0xe82002c01b000a) (w 0x7ec07c401b8f46 0x4d405240978002 0x1fa079c799014b 0x14e4299832d0c1e)) (q (w 0x369a0a6c59700ff 0x4c08c41fb8ef6 0x1ffa08cc017001a 0x66210dc001066e) (w 0x25b40a5422580be 0xcb4206414b8922 0x2943ea423792de 0x3cc3f040a58f32))) (q (q (w 0x536150814c81e7 0x2bba08cc1190e71 0x1a34146885707f6 0x68420d80d901be) (w 0x32c333813b1866 0xa3600e86f68343 0x682153c29b10dd 0xa1c19487ff1586)) (q (w 0xa3400080430532 0x171429d86671076 0x464310845f1282 0xc8c49441a1800a) (w 0x9bc16c8ab3151e 0x34340ce81790472 0x186c08c86670a32 0x1ea2146c0050b8a))))))) (q (q (q (q (q (q (w 0x1e7c2b680a305ea 0x140d0879d051a 0xa9476281aa8147 0x88c2f685e707de) (w 0x15b418688dd0e26 0xa9c25c87e7066a 0xf643f28ccf11be 0x96c2e2861b1afa)) (q (w 0x28c3418c4f000a 0x1e744c5879a8343 0x3a051c0a30342 0x181c0fe85d107e2) (w 0x6865de84d71296 0x35f407d894107b1 0x96c05181190342 0x28c0d08c21000a))) (q (q (w 0x28e002811904b6 0x1714262823d001d 0x18c425c894a8357 0xf64248865309ee) (w 0x39741ef85970356 0x96456285e71382 0x46410085c504b6 0x28c00a80a3000a)) (q (w 0x18ec3ce40a3800a 0x14640b5893e8357 0xb74262800e847b 0x90c131428d843e) (w 0x5ac0ce8cd30382 0x96c08c8519056a 0x6fe0df823c854b 0x86a11ec61b16ad)))) (q (q (q (w 0x86e30d85c5051a 0x186c0ce860719ad 0x34bc4948276854f 0x17a410781b9043a) (w 0xf144d88d450b2e 0x13e40d783df0972 0x4333813b09fe 0x1244646825b0b8a)) (q (w 0x17141468433035f 0x46400d821b0c36 0x86e00280010146 0x96c10e81830349) (w 0xa340d587fe834b 0x1430d80a30b8a 0xf620d5c21b0232 0x6ac05181190f76))) (q (q (w 0x35f40d7421b800a 0x86c00281190c96 0x9fa0d7c1ab1842 0x6bc3f288330972) (w 0x6ae00281ab04b6 0x124432c82a105a1 0x3b42f382ff0b2e 0x8042e2825b04b2)) (q (w 0x186c31081ab0396 0x172076c0a3000a 0xd8c0c2806b01d6 0x1ae582832a80bb) (w 0x3434049818f0549 0x7ea049cbbd0c36 0xfc42f285971afa 0xf640498921001e))))) (q (q (q (q (w 0x96c5de81a100d6 0x1430d81190b8a 0x3b400a80ed0146 0xc342406b800a) (w 0x29347a440038d46 0xb6c10786ab033e 0x1644394824f05be 0x56c01282810276)) (q (w 0x1f841598d510d2a 0x18841258799050e 0x1ac3ea87ad0fb6 0x28e002825b0b8a) (w 0x2ec2aa8ecf1bbd 0x38c64984b9018e 0x1f4c11c827f05fa 0x1ac3d6853b0146))) (q (q (w 0x6da051c00504b6 0x26a443a823d042e 0x96c2e2861b09be 0x1405180c7977a) (w 0x68405240a38232 0x1714125828d0fc2 0x1430d80a304b6 0x3ca052c06b0232)) (q (w 0x28c17d87d50f76 0x31c0358119000a 0x9fa076c119000a 0x4b41ef87d5170a) (w 0x8040918ac5002a 0x96c07687990396 0x1405180a50fa6 0x1082002c06b0232)))) (q (q (q (w 0x70200ac25303ee 0x107c669406b8c26 0x29612188d08147 0x3b632b81d10ca5) (w 0x311c33b8645001d 0xfca079c4d70c3a 0x187474e828d0b9a 0x2ef40cd800e8233)) (q (w 0x8bc61941858b8a 0x63e09d82391776 0x22c20cdc0eb1931 0x6ae1a6836f1272) (w 0x3b1a0d7c0691acd 0x129c00741b792c6 0x2e3410f81c703a3 0xae414541f78c3a))) (q (q (w 0x2314151818e83f7 0x7da0c7c13b03fe 0xe0a0acc00502b2 0x7e09d8a59003e) (w 0x3c4d7831d0b25 0xb6409588830212 0xd3401d81ef003e 0x187400880eb089e)) (q (w 0x4ec235881d0816 0x40028b99102a 0xd1419f40eb82b2 0x714489880b0213) (w 0x1bb46d08729154a 0x3940208a750b06 0x36407480f916a2 0x207431080eb05d2)))))) (q (q (q (q (q (w 0x440a849708d6 0x3960ac80050276 0xdc0f281a70691 0xdec02f809514d2) (w 0xfbc04183dd069a 0x85c1968aeb0e42 0x272c4d4821915be 0x3941c685cb0336)) (q (w 0x145cc840b0c3a 0xe201bc52902b2 0xda04ac16b0596 0xde000813b03f6) (w 0x187419f88831da1 0x1a2409b86ae81cb 0xb6c07287f511d6 0x26ec5bf896305b2))) (q (q (w 0x1ffc3fc87f708d6 0x14753800102b2 0xeac0d140e58262 0x18c432a86570ac2) (w 0x258c16c82db151e 0x1fe415c89bb16fe 0x39409885cb0782 0xdc75387f70ffe)) (q (w 0xde0ac85290002 0x5c00680130081 0x4e0ca87a8801b 0x214200bc13503f5) (w 0x1e72072cc3901de 0x1ea2075c00d006e 0x7dc07580370872 0x30c2077c00d000a)))) (q (q (q (w 0x14333805704ae 0xbcc33b86311186 0x3430e800503ee 0x140fb80ef059e) (w 0x7dc0094057801a 0x92c21c800d000a 0x29342aa40ef80ae 0xb7c16d81790d56)) (q (w 0x56c01280e5033e 0xadc1598d51118a 0x70c07787f90ffe 0x26a414082170382) (w 0x171412d824b054e 0x199c31080570a76 0x400281f70c3a 0x172c7684025801a))) (q (q (w 0x1843cf833f034e 0x18d42c780ed0b2e 0x6ac11189b108c2 0x2a3438583df07c2) (w 0x2e6c24b8d5f0b2a 0x1e843d481330932 0x10cc07580370f46 0x1400081f70cce)) (q (w 0x2cb2030c00d004a 0x18740308201031a 0x24a2030c00d004a 0x171404783f9033a) (w 0x904137408f801a 0x3ae1cc828481cb 0x7c15081eb01c9 0x3ac6d08303060a))))) (q (q (q (q (w 0x1ea410c813b08d6 0x141258001103a 0xf8446380d6803f 0x125c6af859507be) (w 0x5c3d181330932 0x32240008433003e 0x5940e182170816 0x171430e89a90382)) (q (w 0x18412d824b054e 0x3400281f7004a 0x35e23580ea803f 0xadc1c381311b42) (w 0x70c00f87f90ffe 0x171415389a90382 0x187433380610a76 0x34000800503ee))) (q (q (w 0x7c01b8e70803f 0xb241ac4037801a 0xdc59681cb0096 0x1402b8ea502d6) (w 0x3400f85650c3a 0xad40c1806a806f 0x12e0068d0d0a32 0x206c38780171d55)) (q (w 0xdc12580250096 0x102c30e8001003e 0x7e006800503ee 0x2784012c11d063d) (w 0x68201bc0190c3a 0xdc02bc00d04b6 0x6402b8024806f 0x1430e801f13c2)))) (q (q (q (w 0x124c3f1401f89d6 0x1c046f48b4e804b 0x130c5b088e30d32 0xca011c0630046) (w 0xce27d83e106ea 0x8c51a89850085 0x12e422388c5069a 0x20bc06c8b1d1832)) (q (w 0x8e06580ff00ce 0x8e01188a10065 0x208401288351955 0x19c0318b1d0046) (w 0x1884061845f01fe 0x552011c4ef003e 0x8c3f187db0f5a 0xfbc0074023803e))) (q (q (w 0x16342c48d78804b 0x19ac4af86708067 0x8e099802280c3 0x59c0f3825d0a71) (w 0x16945cc406b8b52 0x124c06788e1002a 0x2012067c5651d4a 0x41d08a430a42)) (q (w 0x10c092802081cb 0x56c072851d1d0e 0x33c29d80c312ee 0x8601182390002) (w 0x392c47482b10f31 0x1f84743829b02b6 0x187c28c819d1266 0x1f8c3e2856b0fb2)))))))) (q (q (q (q (q (q (q (w 0x3400f80230042 0x56c1658dc08043 0x292412a8809065a 0x19c2011c0cb19ea) (w 0x3a067c4c30b72 0x179c30385cf0766 0x2e341e340e58bde 0x3b6006861d038e)) (q (w 0x69a077c9a50e3d 0xac4749411d8b4a 0x124c3ef80ed104e 0x13ac04e40ed8902) (w 0x3a4c3f1409d801a 0x124c158809d026f 0x32120aac0ed0902 0x40c13e41598452))) (q (q (w 0xfc0aa41039086 0x293467d40ed81da 0x63624c882482ab 0xf0c29c419581da) (w 0x66e0dc85a902ce 0x4945b280b71181 0x3b607681950902 0x34a2089c4e90225)) (q (w 0x40a0cac5190ade 0x102c2298b65183e 0x141a081c61902a2 0x16400783f10456) (w 0x1f5422a84330442 0x3b42408c630206 0x3c1f8822c8207 0x209a02cc22100b2)))) (q (q (q (w 0x316400741a1806e 0x209a0d1c3a319ba 0x127c3ef803708fa 0x1ff426c81a3104a) (w 0xde240810301da 0x1f7c24f80231049 0x1ff4158803708a2 0x68a01bc10301da)) (q (w 0x4e461540ed89b2 0x1e7424887a88207 0x8a402a862e834f 0x1e7424987988357) (w 0x114c30c8037014e 0x69c3cc41c582b2 0x75c2d280e4834f 0x8040eb82cb0c82))) (q (q (w 0x222072c00d1c96 0x345978867166e 0x120411c80c30f1a 0x2260e280370f4e) (w 0x187c644816d0081 0x187c64441c78816 0x1ff4044818c83cb 0x135413c4089838a)) (q (w 0x50c3ef418d899e 0x2240248825093e 0x16201bc0370f4e 0x1204044803708aa) (w 0x16640c816e806f 0x22606181330f8e 0xb2c2d28c5b1d7d 0x209a072c20101ca))))) (q (q (q (q (w 0x2092044c08914ce 0x1ff411c80890162 0x22429487a68113 0x2c639a800e8113) (w 0x219a0e0c00d0381 0x3407841c5801a 0x79e00689ec81e3 0x28ca0f5c00d13cd)) (q (w 0x341f941ef801a 0x7ee00687ae83ef 0x48a10dc00d1659 0x346014123801a) (w 0x8ae00686b88443 0x104a116c00d1c95 0x340ea422f801a 0x8f6006830a83ab))) (q (q (w 0x13b207ac00d01e9 0x340cb4241801a 0x6ce00681b2832f 0x1c2015c00d0055) (w 0x344cd4071801a 0x85e00682168497 0x7f2127c00d067d 0x3402741fd801a)) (q (w 0x94e00682f6809f 0x31a12ac00d0519 0x3408c40c7801a 0x3600681088233) (w 0x1e9a084c0b31049 0x11b212bc0890286 0x1e9c0248825006e 0x95c3ef80cb0112)))) (q (q (q (w 0x34e4233888084af 0x2243ef840b08a2 0x97648287de84b3 0x1144255818d0345) (w 0x63401187de831b 0x11f412b40238112 0x9740d0c0890342 0xac401b8023104a)) (q (w 0x17fc522402384ae 0x96469c8cdb0956 0x2092044c0890fbe 0x26043ef80890342) (w 0x8e01b80231012 0x250a044c4ab01d9 0x2722076c7d50d22 0x32c53141a180aa))) (q (q (w 0x564229879916ee 0x1ea212bc6190342 0x18640d082571266 0x1e7430c81a10f56) (w 0x68630c86930342 0x1e7c22989590f31 0x68430c80a702b2 0x1fd20d0c023006e)) (q (w 0x96622a825781da 0x7760cf81dd0331 0x97611480551159 0x251c137ce3f0335) (w 0x9743cc80cb01ea 0xdc0d08229123e 0xa845bb41a18046 0x205c467851b102a)))))) (q (q (q (q (q (w 0x20ec09b425d82a2 0x33c60d8ae4826f 0x20741708d850c72 0x409d87e11052) (w 0x4dc1508b770566 0x33e01f813b04ba 0x1f54348869300a5 0x14e349803f019e)) (q (w 0x33e01f82b1026d 0x313c06589431015 0x14c12c8158826f 0xdc01180cf007e) (w 0xa8433e40538342 0x8e428e81c30336 0x4ec000846b01ea 0xbb2067c229007e))) (q (q (w 0x1b2c124801101d2 0x16b42f783b10962 0x87c07a81b50372 0x8a42778619013a) (w 0x1642008c1510b26 0x1a5405d868b1b42 0x11ac3ed87e103fe 0x70c07a409d8276)) (q (w 0x440008137013a 0x684029803f019e 0x3d2008c023006e 0x1a4c3ea857b04de) (w 0x213c12b409d807e 0x4404e803f0452 0x460118053006e 0x1e9c0248c310ff9)))) (q (q (q (w 0x443f780e30212 0x17bc3a98e328047 0x8a01bc7050bce 0x8e00887ef18ca) (w 0x3aea01fc32d1c6d 0x14e597822d038a 0x14e204ec3ef1055 0x59c2d4818b1bae)) (q (w 0x51a045c2cb0116 0x243f840bb9146 0x115c49987e4819f 0x58c3cd87f30356) (w 0x4260118011019e 0x440118695019d 0x443e981090186 0x4de0d881dc8213))) (q (q (w 0x42400888e1019d 0x30c42080118046 0x80402a8319025a 0x4260118c730542) (w 0x4243ce814f0f41 0x426011801102a2 0x67c11c80e31c71 0x80402a8127000e)) (q (w 0x51e01180110452 0x440a38ee90f39 0x130414841098212 0x188a0a7c7ab028f) (w 0x31d425585ff03ae 0x42450083110a5a 0x8e05980230452 0x8e0118d7d0021))))) (q (q (q (q (w 0x4260eb860712e5 0x460118c650021 0x27243008e5f0c5d 0x12ec25f847e8047) (w 0x4099816e82b3 0x59e35d825082c7 0x22da0abc00102ad 0x1c20cdc4b70972)) (q (w 0x7ac16282cd038a 0x6862ab881480e3 0x1e8a0d8c4bf044d 0x208440e8d790092) (w 0x1e6a0dac58d0b12 0xc443f041d78092 0x75e0eb87f083d7 0x1c5210fc1570fed))) (q (q (w 0x94587424982ae 0x2cdc02981c5094e 0x96c2668025827e 0x1ffa029c2a10402) (w 0xa3c124805302ae 0xf9c0cd4053918a 0x60c17841398272 0x9403881ef0612)) (q (w 0x9612d8201099a 0x14e10f80c300a5 0x60e38580650e29 0x233407f81330f39) (w 0x67c0cc817900be 0x56c14781830446 0x60e12d82391122 0x87c02982810186)))) (q (q (q (w 0x1fa2029c0110c42 0x66e00887f70042 0x443ea80210fa5 0x1c54010871283df) (w 0x1204597421f8022 0x2cdc3fa81c501da 0x66c0b187ff1d0e 0x3b615081ef0196)) (q (w 0x87c07682810305 0x20ec4ad828f02b6 0x14c0cd81ef0196 0x45a029c0110c42) (w 0x143c00940ed8286 0x3ee07d87f08027 0xb8471682a102cd 0x8e4076824d0026))) (q (q (w 0x1e82009c05301f6 0x20543ec804718c6 0x2dec02f80cc82cf 0x3640bc880b0072) (w 0x71413888ef00d6 0xa840ad831505b2 0x219441d895b09b2 0xbec100804703d6)) (q (w 0x96c11c84ef0022 0x108414c88b28073 0x1ae0f5890b0f3e 0xc0400780ab042d) (w 0x23340bc855d033e 0x8e40228e8700d6 0x2314150803904b6 0x67a022c89102b6))))))) (q (q (q (q (q (q (w 0x1c840bc80ab8446 0x1f843d48149119a 0x8e4448815b008a 0xa04061803904b6) (w 0x3ec00981670072 0x4e02980110c42 0xe640b801f0fd1 0x20a414780250e45)) (q (w 0xbec09e8011003e 0x1eaa022c0110072 0x4400f80cd82fa 0x5240be879a8293) (w 0x843f94045808a 0x11400880051002 0x11c06640458002 0x4407d801f1052))) (q (q (w 0x4e0008013008a 0x1aa022c17d0f41 0x242c0658d570542 0x9406e406b83d6) (w 0xcc3fc87a30042 0x207400f8821036a 0x44009880f0fd6 0x66c53c80448027)) (q (w 0x59a012c7bd0022 0x2e643f48025031a 0x85a012c0111d4a 0x3b2c32e85ef0c86) (w 0x12ac69c818d175e 0x1162b2829319b6 0x114426c8ce3038d 0x4402287f11036)))) (q (q (q (w 0x37614d8296819b 0x11c41d82b10e1d 0x4406e87c50022 0x9c088842081f7) (w 0x15b4021883b03fe 0x1f8406580111446 0x9402980cd01f6 0x1c74340258026)) (q (w 0xf546c840438f7e 0x18fc3f3894b10f2 0x1fc2021c043003e 0x2002029c829003e) (w 0x1054002843b0042 0x442b680530086 0x7c06e87be8043 0x840298293008a))) (q (q (w 0x8ba010c0110072 0xf40f7822d0846 0x1e8c25c819d14ae 0x16947438195036a) (w 0x35e4335861f0a32 0x203c3f5881d100a 0x199c012858d0b12 0x44009856d0042)) (q (w 0x1e6a009c0b30e9e 0x33543fc4021822e 0x7c3cd40258b12 0x1a409c403d8f56) (w 0x1f9400f88008087 0x5e40558722808b 0xb2c11e40ab9c2a 0x9c45268af50fea))))) (q (q (q (q (w 0x1c459b86ab05b2 0x1c5415082bb0552 0x8e4061828f04a2 0x55c3ff879d0002) (w 0x15ac0f986670a76 0x1c600880130472 0x30c2066c2cb05ad 0x1fe4336854904da)) (q (w 0x1c42c685890b16 0x1c600880130ad6 0xb2c18a823d0631 0x21c41d880b0542) (w 0x11c07688650fc2 0x199c008856b0a76 0x1c4009820109de 0x114425581a2808f))) (q (q (w 0x16942408014810f 0x1ac065810d0596 0x8e426c808703d6 0x8402387a90022) (w 0x44009856b00e2 0xb645dc8ec8802b 0xa84345813f062a 0x1f3c11c88c501b6)) (q (w 0x1c8c03180671042 0x4cc08180f901fe 0x7c02488010186 0x14c01e813d0402) (w 0x2cc0088013002a 0xfa41578060802b 0xdfc1bd83510a8a 0x1b5404b8701004e)))) (q (q (q (w 0x63c3558bbf0da6 0x29640e682a31b7a 0x224446288f90002 0x15ac11c81f305c2) (w 0x540088e910066 0x2082013c0c30026 0x5f4023c7eb003e 0x560088015004e)) (q (w 0x543d8801f0f9d 0x1ffa00ac011004e 0x7e400840279cae 0x18e08d87a880c3) (w 0x7c42018abd044d 0x8ec4c4883f138a 0xd4c2b580e31926 0x3054030801117d2))) (q (q (w 0x1b32008c013002a 0x125c52d8b5f16c6 0x135415f4013826a 0x74200ac00f03c6) (w 0x75c3f24061895e 0x1c60f587d480d7 0x25e406801f0fcd 0x7aa04fc09f0fd5)) (q (w 0x16740358d7d01ce 0x2ce00287e280d7 0x1f92061c4951ae9 0x8042f640218042) (w 0x3766be87d48197 0xfac26d81fd1295 0x20c18040ed830a 0x20345f3881681f7)))))) (q (q (q (q (q (w 0x29600880a48207 0x6740488ed10382 0x187c28c82b5015e 0x207403240918022) (w 0x436695806580a6 0x1ecc5f48709044d 0x15ac1a98d3505be 0x1d5a08dc0e3162a)) (q (w 0xb2c0b6804b081e 0x4468d8d910c36 0xf542b7827e8097 0x46c0d088791b22) (w 0x20a403284330f96 0x47c0294065821a 0x682086c81d0f96 0x10cc16581f90ff6))) (q (q (w 0x3a0a09ac10d05c2 0xb2c07681a11732 0x43421980650ffe 0x102032c1351052) (w 0x66402882190416 0xb2c1008837033e 0x1ea400881cb02d6 0xc12032c065026b)) (q (w 0x4c40098e93036e 0x10a4132401385c2 0xd209cc0110cc6 0x1b3c1a686c30e02) (w 0x30405c844f0d52 0x15445d98a5b092e 0x1e7409981630226 0x370c3d18e710f42)))) (q (q (q (w 0x420584150a3a 0x144c3008091031a 0x6b41508345065a 0x25cc303860f0272) (w 0x5ac2d281cf0596 0x16dc08e40358022 0xd341bb854707be 0x3a3c0898f39089e)) (q (w 0x7dc10e80350206 0x144c19683450272 0x73c30086070c1e 0x1694165809112e6) (w 0x7c205816b0a3a 0x1fca01ac0650022 0x7dc71480131416 0x183c2b58139035a))) (q (q (w 0x73c0d086010c0e 0xb2c74389730fca 0x27c0b581610b4a 0x19407380350f62) (w 0x4402740138022 0x13e008816b006b 0x19600982691049 0x181c30782470271)) (q (w 0x169416581cf12e6 0x440b587a705c2 0x441348119104e 0x40e0698282813f) (w 0x13c009809f00c9 0x6343fe404f80ca 0x1940098269009e 0x5ac1658108809f))))) (q (q (q (q (w 0x5c43fe40658022 0x209402787ef1a56 0xb1c10b409f8026 0x16941658e9d006e) (w 0x13c277845d0022 0x1e9c04f8827104a 0x12ac43740378026 0x27c41380370ffa)) (q (w 0x39400987a7104a 0x3842009c013104a 0x4405e86811a56 0x4c02780cf026a) (w 0x6f405e8022806f 0x4e01b80130022 0x8e00880bd1391 0x7740cc81450641))) (q (q (w 0x80400c8837033e 0x72c0b580910596 0x107c29940378022 0x65a027c2a10b2e) (w 0x371c0bd409f8022 0x34bc09d8aa700fa 0x1f6319800105c2 0x1bc1ef813f13bd)) (q (w 0x2baa072c1811abe 0x1a3201fc043007e 0x5bc05c838b0182 0x4cc52d88bf08d6) (w 0x4266bd80130002 0x44e12280d104c5 0x67c0ee81810082 0x4240e58201106e)))) (q (q (q (w 0x426008816b0596 0x14ec00986331796 0x408f879c823b 0x3a409441358ff2) (w 0x80c0378041027e 0x7740cc8181040a 0x72c1008837033e 0xb2c11880d5026a)) (q (w 0x4429d816b023a 0x774072819881ab 0x72c1008837033e 0xb2c118807d0f36) (w 0x3543f587e51796 0x4c319816b0a76 0x18dc084407d8022 0x35600986330122))) (q (q (w 0x1f406a80910fed 0x1fa40828be681ab 0x5ac03e80d50fca 0xf203ec0110026) (w 0x1140098001002e 0xac2da40d580fa 0x6046af804107be 0x72c41b819f03ba)) (q (w 0xfc391822301aa 0x4c205801f0122 0x1f41658231008a 0x4f2015c01102d6) (w 0x4c000802b002e 0x1fca015c07d008a 0x15ac01c80910096 0x1e2015c07d0056))))))))) (q (q (q (q (q (q (q (q (w 0xfe0718001028e 0x80415089990649 0x1e740e28d4f0396 0x2f9c0c883230b2e) (w 0xfc16581f90fee 0x44009816b004a 0xfe0008016804b 0x20fc3d981f10361)) (q (w 0x1e841a98be91116 0x43d5804b1ce2 0xfc07187090866 0x1b4201fc013004a) (w 0x5e46368273016e 0x8040cc819f00be 0x72c071816b0596 0xac01f80798022))) (q (q (w 0x3a9c14a87f6807f 0x9401f88010096 0x102012c02b0866 0x153c53481410052) (w 0x114411987230326 0xa6008840b003e 0xa43f9864f0e25 0x70c1098aa90902)) (q (w 0x349414f8e908053 0x15d435586b3042a 0x7b417082db0052 0x26ec54181d3041e) (w 0x432582b90262 0x3acc59c40298026 0x3fc06c80b7088e 0xae22880691a4a)))) (q (q (q (w 0x27403b855105f1 0x29b40078b0b0106 0x88c1fb814113be 0xaa01fcb6b08a2) (w 0x2dac01f870b025e 0x199c16582311ce2 0xa401e802107a2 0x4401284ef02d6)) (q (w 0xae00881028053 0x940148037022d 0x8fc1aa81f48053 0x34cc55382750b12) (w 0x7e41708d791826 0xa5203bc0e30c66 0x369451d407d8ad6 0x11ac0d783330ac2))) (q (q (w 0x26ec05c80fd16a2 0x449382b90262 0x1dc277807d01c6 0x5740e040778026) (w 0x4444204083842e 0x20c1218265016e 0x353c15085b50082 0x1fec2cb82d9127a)) (q (w 0x1e845f3816d0646 0xb2c0b5801303f2 0x3a0c3d040838022 0x20c3d580ed1ce2) (w 0xa4165807900ee 0x9343cd4025804a 0x1ff45ad80128053 0x1cac0374077804a))))) (q (q (q (q (w 0x94c1028a9114e6 0x20dc0cc81bb05de 0x72c10081dd033e 0x8c401280770f4e) (w 0x44048816b0596 0x4ac0e4810080ef 0xe0c4dd82d91b42 0xec15c84990276)) (q (w 0x36c06f844f050a 0x102c40c800101b2 0x8c41e3861d0122 0x9409d816b0596) (w 0x16d201dc0110026 0x16c3e4818b05aa 0x192c0068a91089e 0xf1c30e80910816))) (q (q (w 0x940b582cb0462 0x36008801305f6 0x17c77a82230129 0xec07e405b8022) (w 0x94006805b0276 0x80409b821a801b 0xf1c00687a70396 0x24403b88270c3a)) (q (w 0x1ff40b582cb0462 0x1e9a006c011004a 0x34009803708fa 0x16d201bc0250fde) (w 0x22943e48f0d03aa 0x209c079861d0712 0x8c40488075006e 0xac205816b0596)))) (q (q (q (w 0x943f7800d08a2 0x16c07e400d8022 0x38c09d89a302f2 0x10cc025881306a6) (w 0x340098c97104e 0x44a006c0250ffa 0x37e40cf40378022 0xb2c10088370332)) (q (w 0x440b581cb006e 0x94006803b8f4e 0x41c43d81c0801b 0xdac39b860115fa) (w 0x311c0508db715aa 0xb6417088271c42 0xb2c11883870022 0x34012816b0026))) (q (q (w 0x36012803b0022 0x96071810f18d9 0x67c41b80510081 0xdc16582010332) (w 0x4a01bc01102d6 0xa74058403b88fa 0x33ac00382311e72 0x186420584150af6)) (q (w 0xec00684530056 0x2f40de862e8057 0x1fca01dc011001a 0x340098ceb08fa) (w 0x49c0f0404b8056 0x4400680bd0276 0x2f40de83590542 0x12c22b87e502d6)))))) (q (q (q (q (q (w 0xae008802b001a 0x9a405e80370f35 0xae0158011001a 0xb8474988631a65) (w 0x25ac5cb404b81c6 0x200416a81dd0446 0x544009864b024e 0xbec01d845706b2)) (q (w 0x3405e81bd02d6 0xac0a8804b0022 0x5ac1ac84570542 0x3405e81bd0076) (w 0x53c3d040138022 0x54405e8037024e 0x3401580e30026 0x115c3ce402b8022))) (q (q (w 0x3405e80370076 0x36009802b0022 0x4e0088aa300fd 0x8dc015c14d1279) (w 0xee15c8236806f 0x26aa01bc011006d 0x14243f1402b8056 0x132c693404b800a)) (q (w 0x73c307804b04ca 0x22e43f0886112e6 0x34002851d0fc6 0x12e00882cb02d6) (w 0x16e02580330741 0x16c03bc8210741 0x400680050096 0x2324027893c8097)))) (q (q (q (w 0x72c27087e10932 0x143f1816b0596 0x343cc8011001a 0x16e0258493009f) (w 0xae00886330055 0xac19c84e10035 0x13c0b582cb00b6 0x4400680010096)) (q (w 0x14000804f00ee 0x23ca00dc04b001a 0x162015c011083e 0xae40a5404b8266) (w 0x209408c87ee809f 0x4400687df1afa 0x1f7c0258827009e 0x5ac270404b801a))) (q (q (w 0x2f7a027c011001a 0x146402f805113ba 0x6640cf872d0c1a 0xb2c10081cb11e6) (w 0x18cc008800d02d6 0x1fbc22f804f104a 0x4cc24984ef1afa 0x1f7c062804b0f4e)) (q (w 0x13e00d8001001a 0x215462083c70fdd 0x14415281dd10b6 0x228c0cc819f0e5a) (w 0x5ac16582010396 0x209c008800d0fbe 0x12c3d38493009e 0x400687df018a))))) (q (q (q (q (w 0x2c7c015401b8036 0x1f8405e8bd48097 0x99a027c011001a 0x186401140598146) (w 0x13c6be80cf00b7 0xa84015404f8036 0x49c5ad87e280ef 0x1e6008800d017a)) (q (w 0x3fa025c6330095 0x3a443918223044a 0x2f4093804b018a 0x124409d857b02d6) (w 0x391a025c01100f2 0x442ee88890c32 0xf9c111870a80f3 0x4cc16a84fd03ba))) (q (q (w 0x49c3d586330056 0x69c0a8816b017a 0x6c2bd80790c96 0x12c008800d09de) (w 0x16200dc01b009e 0x33a015c011001a 0x4412f404b9afa 0x1660088260809f)) (q (w 0xb2203fc0110585 0x4413340838022 0x25600880d08123 0x90a04ec01101a5) (w 0x440d640a18022 0x2c600880f08147 0x1022067c01103ed 0x4422040d18022)))) (q (q (q (w 0x35600881fa81a7 0x48a06cc0110a21 0x4431240db8022 0x3960088a0481bf) (w 0x1bc2074c0110455 0x4438b40ed8022 0x3ce008872c81e3 0x1e92080c0111089)) (q (w 0x440b941038022 0x41e00885b4820b 0x1e02084c0111119 0x44120410f8022) (w 0x44e00884e08223 0x6ca08bc0110c25 0x4434341198022 0x2f600880bc823b))) (q (q (w 0x72a091c01102d5 0x440ed412b8022 0x4de00881e8826b 0x59209cc01102d1) (w 0x440d441458022 0x526008824e828f 0x6fa0a5c0110625 0x4412a414d8022)) (q (w 0x460088092829f 0x4a049c055013d 0x25cc30381d30542 0x16943ea81230596) (w 0x34002880105c2 0x48c08940138036 0x3400d80130f3a 0x126c24488728027))))))) (q (q (q (q (q (q (w 0x48c16583cd006e 0x1fe40008b4b1af2 0x4c3ff86330faa 0x3400288010866) (w 0x1dc32b41138036 0x48c165812b093e 0x44c3ce800d0faa 0x200400987ff0c66)) (q (w 0x1a0c006801b000a 0x4e006801b0faa 0x6c009805b0ff9 0x3400d80dc8027) (w 0x4e00d80130fca 0x19457083eb0295 0x46202dc00d0fc2 0x194066830107d6))) (q (q (w 0x432032c2cb0246 0x1a4c03288250866 0xab401b40778026 0x3445c8a370b12) (w 0x6e170801b0002 0x10cc09182cb00ee 0x2cc24f803a819b 0xee1658123001a)) (q (w 0x2ec45180310115 0x3d40a48db70372 0x135c1658123001a 0x14ec066803b104e) (w 0xc603b80130d26 0x7042d380a50099 0x2bc30f819d17ce 0x48c40985190646)))) (q (q (q (w 0xe424f814c8077 0xec002801b0fc6 0x48c16580770062 0x4c3498433001a) (w 0xce019811e8063 0x309c3ef404d8002 0x2e005817680ef 0x35f409182cb0035)) (q (w 0x10ec00583d900f6 0xc4009800d000a 0x5dc6be805a8017 0x8a00dc00d07b2) (w 0x48c00680bd01e6 0x3403b80238596 0x4c018800b0036 0xff40088dee8037))) (q (q (w 0x1f7c3f7882701c6 0x223a008c00d0046 0x6c00840239afa 0x2e00980310016) (w 0x32c0ee8207033d 0x27a008c12b0402 0x343cc801b8256 0x16e00d87a88063)) (q (w 0x1de51b85890555 0x48c165849f006d 0x2c032805b0062 0x16fc01540378026) (w 0x16c01b803d0256 0x48c219800b0062 0xae00980650596 0x14146ea802d01a1))))) (q (q (q (q (w 0x27cc1fb8f0d00de 0x77403a801100a2 0x8d429d819f0332 0x1e9c01d812b0402) (w 0x2c09182cb0056 0x3082008c0130d26 0x2c008801b001a 0x1a04412400b8026)) (q (w 0x4605987de801b 0x452009c0450ff9 0x55407b402b85c2 0x2e40b184970182) (w 0x4cc3d1802d82c6 0xaa018c001009a 0xc43ce81310ff2 0x274020402b8002))) (q (q (w 0x8040a34031812a 0x5140e240378146 0x24201ac035006e 0x2074016403b8272) (w 0x27401d403d8266 0xd401e403b8082 0xb201ec02b0002 0x1f6c3d680518266)) (q (w 0x161c016403d807a 0x12640998001127a 0x9b451b402d807a 0x1c542db87471a4a) (w 0x674110820d0fee 0x7040e28181010a 0x4dc07680a1028a 0x80409580590122)))) (q (q (q (w 0x1c5201ec00b0fea 0x16609580690222 0x16407f812d03cd 0xf6095803d016e) (w 0x172458082890fed 0x1234250859b0b6e 0xbbc0c08085041a 0xa8405886571a9e)) (q (w 0x1ed41008633007a 0x2c3fa856d0ff2 0xee080803a807b 0xaf43fb805f0349) (w 0xaac1728c710512 0x353c24684a10b36 0xec15080b10cae 0x1ffc319856d007a))) (q (q (w 0x1f543da87f9006a 0xac095802d0fea 0x36341d0402d8016 0xd620a8001024a) (w 0x5142d68897009d 0x28c0958037038a 0xac0168035006f 0x1aac0968d62806b)) (q (w 0x1dc16c82e7061e 0xb0419e83ff0402 0x127c5d18a8d0542 0x1ffc19d80c5137a) (w 0xd43fc87b50fea 0x2c015802d0256 0x142016c02b006e 0xd63f287eb0f62)))))) (q (q (q (q (q (w 0x1b450a402d805a 0x357c1ef83e70e3e 0x13e09581010076 0x2040c38a910251) (w 0xf9c25c871f027e 0x357c27c82ef07be 0x80402780b100fe 0x20943fe84990266)) (q (w 0x13c4c087de809f 0x1ff441288090932 0xac01687ef0016 0xb401b802a805b) (w 0xb62b481088057 0x8a405e86190c51 0xae01a802b009f 0x35f42198d2b00c5))) (q (q (w 0x14669587a6806b 0xac02887970069 0x2f4114862e806b 0x16669587a880a3) (w 0x38c26088db01c9 0xd401580590056 0x1663cb802a806b 0x39c3d44035806a)) (q (w 0x414412405b8f4e 0xd4219803700c7 0x37a02cc0590056 0x8a405180f1084a) (w 0x4d2032c0a70356 0x1b602a80f1084a 0x1814036883f1029 0x54405381ab0452)))) (q (q (q (w 0x142036c0e30982 0xac219806d08b2 0xac3cb803500b2 0x20242d1880a806b) (w 0x34dc3fb40598016 0xac01387fd02a2 0x1943ce406d806a 0x9c3fe87ff00da)) (q (w 0x2b2013c0350056 0xb8476c8d331afe 0xd43ce87f501c6 0x196013800b0056) (w 0x339a036c1f90055 0x1fd44648d4f0942 0xac01a87f90f6a 0xf401d406f8016))) (q (q (w 0x2c04173806f0542 0x96c46987fb02fe 0x194095806d0fee 0x1ff4015802701c6) (w 0x77c4e2403b806a 0x8a4005856906a6 0x9c32580e30402 0x5443fb802b00aa)) (q (w 0x19401d80350fea 0xd401580dd0016 0x1e7c3dc8032804f 0x202c00580270092) (w 0x6c3cf402b8016 0xd423e802a806b 0x2192015c00b004e 0x1c422880190112))))) (q (q (q (q (w 0x306a00cc02709de 0x36a4377870b025e 0x2794240849d19b2 0xcd400080c51302) (w 0x6400d800b09b2 0x66015804d004e 0x13bc03b82e50511 0x18cc0ec8001004e)) (q (w 0x35a01ac515197e 0x12a4684403b8002 0x4bc385803f07ee 0x9c00d8667025a) (w 0x1abc2468a8c807b 0xf43d1803b006a 0xa428a8189197e 0x134013801b0f32))) (q (q (w 0xaa014c0190056 0x15b400c8029180e 0x1ec401940198056 0xa600c879b0032) (w 0x13bc01482fb0041 0x2d4a00cc019004e 0x27640188c1f0946 0x102c26c81e5045e)) (q (w 0x262010c00b08a2 0x88c0a08da901f6 0x38402f8ef507ee 0x1f7c06280ff09b2) (w 0x38426c80870262 0x9c00c84ef001a 0xa407287a68053 0x13bc00c800d0092)))) (q (q (q (w 0x243f74029804e 0x9c277800d0052 0xa623e80098032 0x1e9c0a18c070fbd) (w 0x6401580270052 0xa601380e10012 0x2423e80930f35 0xa401380190fde)) (q (w 0x151421a81a08013 0xb8467282751a6a 0x2423e843301c6 0x32fc3d987dc8033) (w 0x17ec2fb866904e6 0x262421e82e705ca 0x24071802b1a6a 0x166425083ac8053))) (q (q (w 0x50404d86cf00e6 0x1c2c00183f70446 0x3494033836d06de 0x1c740148c7d03f2) (w 0x38c76f802500be 0x30843d1805b0007 0x2421980270032 0x9609580010056)) (q (w 0x4ac01280190e1d 0x18c02d40258016 0x10cc27781eb00d6 0xc01340299afa) (w 0x1e8c3ca802b0012 0x1c3c013809f0032 0x2c00c8027013e 0x9c01280190052)))))))) (q (q (q (q (q (q (w 0x2fc00640038012 0x2c219802709de 0x36004800308fa 0xc006801b0f4d) (w 0x1346104003804e 0x10cc02884570036 0xe01380030012 0x1f2004c33502a5)) (q (w 0xc0058097002e 0x2024406801f00b2 0x36001800b0002 0xe0a00cc0d5104d) (w 0x3ac763872902be 0x145409d8ab70192 0x9600180470ace 0x3b2c7488d691a11))) (q (q (w 0x1cfc69c8cdb016e 0x7c01280450956 0x3a2012c00b0006 0x92c030800f09ca) (w 0x1fcc013cb8d01a6 0x14c0018001004a 0x46c03e40258006 0x3400080250053)) (q (w 0x2400840258006 0x340008567004a 0x6441240258006 0x6600180250fde) (w 0x10cc4be8027104d 0x9441280190006 0xec0af83868033 0x159c02381311376)))) (q (q (q (w 0xc00c800d0a2a 0xae16f8210804b 0x20640618abd01dd 0x84c01586b112ba) (w 0x4ec5908819011a 0xb7c0ba88108057 0xe0c4dd8b210056 0x15a440c85150002)) (q (w 0x9400682b90276 0x54087402b8032 0xf5c1c682171242 0xc430e84d7114a) (w 0x2c228840b0712 0x114408b831b016a 0x192c29d85930816 0xac009861d0032))) (q (q (w 0xc01288270fde 0x42c34b40158016 0x31403380f90206 0x4419a81311666) (w 0x40128569002a 0x56001800d0a2a 0x5400180010051 0xa625f8cb8804b)) (q (w 0xa425d8ba708fd 0xc2b485151972 0x193c6238ad48053 0xa43fe8003104e) (w 0x28ac0088d1305b2 0x540718e150e3e 0x94000800d0032 0x1724067400d8006))))) (q (q (q (q (w 0x3b2c5d781070bd2 0x28ea00ac00b0082 0x3c2fc84610242 0x5400e83430206) (w 0x18456f832d173a 0x1a9412d8b0d0446 0xc424b803b0d36 0x10c235872300ba)) (q (w 0x1efc01080130276 0x187c00880070816 0x208400688170fe6 0x3e0058003101a) (w 0x2640687bf0011 0x3e007800b0006 0x205c01080170025 0x5600187f3001a))) (q (q (w 0xc00a80090021 0xc00788290016 0x2e401740098002 0x249c4dd8b211ca6) (w 0x1efc07181310572 0x35f400880e71052 0x4410880d0012 0x14a004c00b0006)) (q (w 0xc0028017004e 0x3c0638044801f 0x3401c80090002 0x9ec21e400f8006) (w 0x96c13f84b91992 0x40c401801581c6 0x17ec4c4837106da 0x1ccc34d82730bf2)))) (q (q (q (w 0x394c05c871d14ea 0x4c465e80fd16a2 0x3c000800d01c6 0x2572004c00b0012) (w 0xb7c408400f8932 0xae41c18b21060e 0x26a40e081c3001e 0x4ec40c84eb054e)) (q (w 0x186c2e2814f104a 0x209c3f780570026 0xc00680091026 0x70c45f8898801f) (w 0xb6416f84b9011e 0x2c5424c8b7f09f2 0x9c4128b211816 0x204c30d88190002))) (q (q (w 0x240718827001a 0x8c001800f0276 0x3e0068009001e 0x209c00680c71025) (w 0xc004800f0ffa 0xd4c05589a28013 0x8a431687f301c6 0x240a88817017a)) (q (w 0x49c00187e3000e 0x12a006c009017a 0x3e004800d009e 0x205c40687b70059) (w 0x3400480bd02a2 0x49c0058003001e 0x1fca007c009017a 0x205c400889d167e)))))) (q (q (q (w 0x2f4093800302a2 0x24006800f0027 0x3605e81268013 0xdc41481110411) (w 0xc00487ab0256 0x2400d87aa801f 0xc00788010006 0x1e841f18158801f)) (q (w 0x16c00a8d5f0b2a 0x7c09e80010f3e 0x2c0018009001e 0x3f403480d88003) (w 0x7c09e80e30266 0x1c6200bc0030016 0x4ac00a8e830222 0x5c2b680e30152))) (q (q (w 0x7c09e80010256 0x6001800f0012 0xbcc07a8083028d 0x243d3800f0402) (w 0x38c77a80fc802f 0x5c3f7812d027e 0x5e3d3812b01b6 0x4400780090002)) (w 0x18006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16643792980),(1,127),(2,17114497145),(3,139649050722388),(4,65),(5,229),(6,2089209),(7,254),(9,16710893653),(10,17114652759),(11,140204376522816),(13,1843393),(15,17114521721),(24,14295408774),(60,1121523865598197953),(83,16712122561),(94,2039993),(109,140200686059680),(142,135802035404948),(147,17114800312),(149,1581241),(158,117656200593472),(168,2040039),(192,11745419399),(207,1044936280432230564),(238,8560325179282409504932),(256,1581233),(276,2040041),(309,1148544913605656640),(903,1026926276277772352),(1078,1116981226327769152),(1857,140194712707159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722820 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x1c3c74180150f41 0x7c09e800b0012 0x460018009001e 0x9ac2b68e830fed) (w 0x4f400d800b0fea 0xc0078009003e 0x36a005c0010022 0x2c3d3812b10da)) (q (w 0x6000800f0012 0x10540028009002d 0x1eaa000c00f0002 0x2400080bd024e) (w 0x60401840058006 0x80408e81dd033e 0x2f40a88229014e 0x1f8c00380050002))) (q (q (w 0x8a403c40038006 0xc20a80050002 0x2002c001001a 0x4a001c003001a) (w 0xc000800509de 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h12 h14 h15 h20 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722820 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4140,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1159 85),(R u57 Z2074 57),(R u121 Z2936 121)⟩,⟨(R u79 Z334 79),(R (R Z1443 u76 76) u91 91),Z2329,Z3318⟩,⟨Z618,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2474,Z3872⟩,⟨Z968,(R u37 Z1873 37),(R u120 Z2691 120),Z4039⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4160,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u120 Z1217 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3052⟩,⟨(R u1 Z415 1),Z1500,(R u14 Z2349 14),Z3500⟩,⟨(R u79 Z759 79),(R u37 (R u1 Z1677 1) 37),Z2557,Z3916⟩,⟨Z1038,(R u37 Z1906 37),(R Z2777 u56 56),Z4072⟩⟩,⟨⟨(R u1 Z90 1),(R u57 (R u27 Z1251 27) 57),Z2201,(R u121 Z3137 121)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u14 Z1520 14),Z2388,Z3613⟩,⟨(R u79 Z812 79),Z1755,Z2607,Z4000⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1958,(R Z2829 u56 56),Z4091⟩⟩,⟨⟨(R u12 Z146 12),(R Z1337 u122 122),Z2276,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u12 Z521 12),(R u27 Z1560 27),Z2420,Z3753⟩,⟨(R Z904 u20 20),Z1809,Z2645,(R Z4019 u20 20)⟩,⟨(R u85 Z1110 85),(R u36 Z2016 36),(R u120 Z2897 120),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4145,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),Z2086,(R u121 Z2940 121)⟩,⟨(R u79 Z346 79),(R u21 Z1449 21),Z2335,Z3323⟩,⟨(R (R Z669 u69 69) u78 78),Z1633,Z2483,Z3901⟩,⟨(R Z983 u91 91),(R u37 Z1882 37),(R u37 (R u21 Z2716 21) 37),Z4043⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4167,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1222,Z2161,(R (R Z3100 u122 122) u128 128)⟩,⟨(R u65 Z437 65),(R u14 Z1506 14),Z2366,Z3519⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2566 u58 58) u178 178),Z3983⟩,⟨(R u21 Z1044 21),(R u37 Z1911 37),(R u120 Z2792 120),Z4077⟩⟩,⟨⟨(R u1 Z103 1),(R Z1282 u91 91),Z2219,(R u121 Z3150 121)⟩,⟨(R u12 Z474 12),Z1537,(R Z2404 u15 15),Z3651⟩,⟨Z830,(R Z1761 u100 100),(R (R Z2616 u59 59) u179 179),Z4004⟩,⟨(R u21 Z1079 21),(R u37 Z1969 37),(R u120 Z2839 120),Z4098⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u27 Z1353 27),(R u37 Z2287 37),Z3231⟩,⟨(R u79 Z551 79),(R Z1577 u15 15),(R u79 Z2426 79),Z3810⟩,⟨Z923,(R Z1815 u100 100),(R u36 Z2650 36),(R Z4024 u20 20)⟩,⟨Z1129,(R Z2035 u56 56),(R u120 Z2908 120),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4149,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1190,(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨Z400,(R u21 Z1462 21),Z2341,Z3372⟩,⟨(R u14 Z687 14),(R Z1654 u128 128),(R Z2487 u128 128),Z3907⟩,⟨Z1026,(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101),Z4048⟩⟩,⟨⟨(R u65 Z65 65),(R u120 Z1226 120),(R Z2168 u122 122),Z3105⟩,⟨(R u65 Z449 65),(R u14 Z1512 14),(R Z2377 u78 78),Z3525⟩,⟨(R u14 (R u12 Z789 12) 14),(R u36 Z1724 36),(R Z2588 u122 122),Z3989⟩,⟨(R u85 Z1060 85),(R u101 Z1933 101),Z2796,Z4083⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2250,Z3178⟩,⟨Z495,(R Z1547 u78 78),Z2411,Z3666⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1771 36),Z2626,Z4008⟩,⟨(R u21 Z1085 21),(R u101 Z1986 101),Z2849,Z4102⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2307 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z567 12),Z1588,Z2437,Z3820⟩,⟨Z929,(R u36 Z1828 36),Z2675,(R Z4028 u20 20)⟩,⟨(R u21 Z1140 21),(R u120 Z2051 120),(R u57 Z2923 57),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1213,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3028 121)⟩,⟨Z404,(R u85 Z1487 85),(R u14 Z2345 14),Z3491⟩,⟨(R u79 Z752 79),(R Z1658 u128 128),(R u121 Z2516 121),Z3911⟩,⟨Z1033,(R u101 Z1896 101),Z2770,Z4068⟩⟩,⟨⟨(R u65 Z69 65),(R u57 (R u27 Z1239 27) 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u14 Z1516 14),Z2382,Z3608⟩,⟨(R u12 Z795 12),(R u36 Z1728 36),(R Z2593 u122 122),Z3996⟩,⟨(R u85 Z1065 85),(R u101 Z1938 101),Z2823,Z4087⟩⟩,⟨⟨(R u65 Z129 65),Z1326,(R (R Z2271 u76 76) u100 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z512,Z1553,(R u79 Z2415 79),Z3694⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,Z2641,Z4014⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),(R u120 Z2888 120),Z4117⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1433,(R u101 Z2317 101),(R Z3261 u128 128)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1601 u91 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3825⟩,⟨Z936,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2682,(R Z4033 u20 20)⟩,⟨(R u21 Z1144 21),(R Z2059 u100 100),(R u57 Z2927 57),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4141,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1166 85),(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨(R u79 Z335 79),(R (R Z1444 u76 76) u91 91),Z2330,Z3319⟩,⟨(R u79 Z656 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2476,Z3898⟩,⟨Z969,(R u37 Z1874 37),(R Z2697 u100 100),Z4040⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4161,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u120 Z1218 120),Z2154,Z3088⟩,⟨(R u1 Z420 1),Z1501,Z2356,Z3501⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u58 58) u178 178),Z3917⟩,⟨Z1039,(R u37 Z1907 37),Z2778,Z4073⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1268 121),Z2205,(R u121 Z3138 121)⟩,⟨(R u14 (R u12 Z471 12) 14),Z1527,Z2390,Z3632⟩,⟨(R u79 Z813 79),Z1756,Z2610,Z4001⟩,⟨Z1076,(R u37 Z1959 37),(R Z2830 u56 56),Z4092⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R Z1338 u122 122),(R u37 Z2278 37),(R Z3209 u122 122)⟩,⟨(R u27 (R u12 Z522 12) 27),Z1562,(R u79 Z2421 79),Z3755⟩,⟨(R Z906 u20 20),Z1811,Z2646,(R Z4020 u20 20)⟩,⟨(R u85 Z1111 85),(R u36 Z2022 36),(R u120 Z2901 120),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1171 85),(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨(R Z349 u69 69),(R u21 Z1452 21),(R u14 Z2336 14),Z3325⟩,⟨(R u14 Z674 14),Z1637,(R Z2484 u128 128),Z3903⟩,⟨(R Z988 u91 91),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2719 21) 37),Z4044⟩⟩,⟨⟨(R u65 Z62 65),(R u120 Z1223 120),(R Z2164 u122 122),(R (R Z3101 u122 122) u128 128)⟩,⟨(R u65 Z440 65),Z1507,Z2367,Z3521⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2567 u58 58) u178 178),Z3984⟩,⟨(R u21 Z1048 21),(R u37 Z1913 37),(R u120 Z2793 120),Z4078⟩⟩,⟨⟨(R u1 Z104 1),Z1288,Z2220,Z3158⟩,⟨(R u12 Z475 12),Z1539,(R Z2406 u15 15),Z3661⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1762 u100 100),(R (R Z2618 u59 59) u179 179),Z4005⟩,⟨(R u21 Z1080 21),(R u37 Z1970 37),(R u120 Z2840 120),Z4099⟩⟩,⟨⟨Z173,(R u27 Z1355 27),(R u37 Z2290 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z556 79),(R u79 Z1582 79),(R u79 Z2427 79),Z3813⟩,⟨Z924,(R u36 Z1819 36),(R u36 Z2655 36),(R Z4025 u20 20)⟩,⟨(R u21 Z1130 21),(R u120 Z2045 120),(R (R u120 Z2909 120) u128 128),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1196,(R u121 Z2106 121),(R (R u121 Z2945 121) u122 122)⟩,⟨Z401,(R u85 Z1475 85),(R u14 Z2342 14),Z3375⟩,⟨(R (R u14 Z692 14) u142 142),(R Z1655 u128 128),Z2488,Z3908⟩,⟨Z1029,(R u101 Z1892 101),(R u101 (R u85 Z2745 85) 101),Z4049⟩⟩,⟨⟨(R u65 Z66 65),(R u120 Z1227 120),Z2170,(R u57 Z3106 57)⟩,⟨(R u65 Z450 65),Z1513,(R Z2378 u78 78),Z3545⟩,⟨(R u14 (R u12 Z790 12) 14),(R u36 Z1725 36),(R Z2589 u122 122),Z3990⟩,⟨(R u85 Z1061 85),(R u101 Z1934 101),Z2797,Z4084⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2252,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z505,(R Z1549 u78 78),(R u79 Z2412 79),Z3668⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1773 36),Z2630,Z4011⟩,⟨(R u85 Z1103 85),(R u101 Z1987 101),Z2850,Z4114⟩⟩,⟨⟨Z247,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2310 101),(R Z3258 u128 128)⟩,⟨(R u12 Z570 12),(R u79 Z1589 79),Z2444,Z3821⟩,⟨Z930,(R u36 Z1830 36),Z2677,(R Z4029 u20 20)⟩,⟨(R u21 Z1141 21),Z2052,(R u57 Z2924 57),Z4132⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4157,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1214,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨Z405,(R u85 Z1490 85),Z2346,Z3495⟩,⟨(R u79 Z753 79),Z1659,Z2537,Z3912⟩,⟨Z1035,(R u101 Z1898 101),Z2771,Z4069⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1242 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R u12 Z462 12),(R u14 Z1517 14),Z2383,Z3609⟩,⟨(R u12 Z796 12),Z1729,Z2594,Z3997⟩,⟨(R u85 Z1066 85),(R u101 Z1939 101),Z2824,Z4088⟩⟩,⟨⟨(R u65 Z130 65),Z1328,(R (R Z2273 u76 76) u100 100),Z3204⟩,⟨(R u27 (R u12 Z515 12) 27),(R u27 Z1554 27),Z2416,Z3701⟩,⟨Z883,Z1785,Z2642,Z4015⟩,⟨(R u85 Z1107 85),(R u101 Z1998 101),(R u120 Z2889 120),Z4118⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1435,(R u101 Z2320 101),(R Z3262 u128 128)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1606,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u27 Z954 27),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2684 120),Z4035⟩,⟨(R Z1154 u151 151),Z2064,(R u57 Z2928 57),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4142,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨(R u79 Z343 79),(R (R Z1445 u76 76) u91 91),Z2332,Z3321⟩,⟨(R u79 Z657 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2479,Z3899⟩,⟨Z972,(R u37 Z1875 37),Z2700,Z4041⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4165,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1219,Z2156,Z3098⟩,⟨(R Z429 u137 137),(R u14 Z1503 14),Z2358,Z3505⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u58 58) u178 178),(R Z3981 u20 20)⟩,⟨Z1040,(R u37 Z1908 37),(R u120 Z2790 120),Z4074⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1271 121),Z2217,(R u121 Z3143 121)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1530,Z2394,Z3635⟩,⟨Z823,Z1758,Z2613,Z4002⟩,⟨(R u21 Z1077 21),(R u37 Z1960 37),(R u120 Z2837 120),Z4093⟩⟩,⟨⟨(R u12 Z152 12),(R Z1339 u122 122),(R u37 Z2281 37),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u27 Z528 27),(R u27 Z1566 27),(R u79 Z2424 79),Z3756⟩,⟨Z920,(R Z1813 u100 100),Z2647,(R Z4021 u20 20)⟩,⟨(R u85 Z1112 85),Z2026,(R (R u120 Z2906 120) u128 128),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1180,(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨Z353,(R u21 Z1456 21),(R u14 Z2339 14),Z3327⟩,⟨(R u14 Z683 14),Z1644,(R Z2485 u128 128),Z3904⟩,⟨Z1018,(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37),Z4045⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1224 120),(R Z2166 u122 122),(R Z3102 u122 122)⟩,⟨(R u65 Z443 65),(R u14 Z1510 14),Z2369,Z3522⟩,⟨Z777,Z1712,Z2579,Z3987⟩,⟨(R u21 Z1050 21),(R Z1931 u166 166),(R u120 Z2794 120),Z4081⟩⟩,⟨⟨(R u65 Z115 65),Z1305,Z2221,Z3166⟩,⟨(R u14 Z476 14),Z1541,(R Z2408 u15 15),Z3663⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,(R (R Z2619 u59 59) u179 179),Z4006⟩,⟨(R u21 Z1081 21),(R u37 Z1972 37),(R u120 Z2841 120),Z4100⟩⟩,⟨⟨Z179,(R u27 Z1358 27),(R Z2299 u173 173),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z562 u76 76) u91 91),Z1583,(R u79 Z2428 79),Z3816⟩,⟨Z925,(R u36 Z1822 36),(R u36 Z2661 36),(R Z4026 u20 20)⟩,⟨(R u21 Z1131 21),Z2046,(R (R u120 Z2910 120) u128 128),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4152,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1205 u20 20) u56 56),Z2117,(R u121 Z3026 121)⟩,⟨Z402,(R u85 Z1481 85),Z2343,Z3385⟩,⟨(R (R u14 Z695 14) u142 142),(R Z1656 u128 128),(R u57 Z2490 57),Z3909⟩,⟨Z1030,(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101),Z4065⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1228 120),Z2181,(R u57 Z3111 57)⟩,⟨Z455,(R u14 Z1514 14),(R Z2379 u78 78),Z3546⟩,⟨(R u14 Z793 14),(R u36 Z1726 36),(R Z2591 u122 122),Z3991⟩,⟨(R u85 Z1062 85),(R u101 Z1936 101),Z2804,Z4085⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2255,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z506 u76 76) u78 78),(R Z1550 u78 78),Z2413,Z3670⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1774 36),Z2636,Z4012⟩,⟨(R u85 Z1104 85),(R u101 Z1995 101),Z2851,Z4115⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u101 Z2311 101),(R Z3259 u128 128)⟩,⟨(R u12 Z576 12),(R u79 Z1595 79),Z2450,Z3823⟩,⟨Z932,(R u36 Z1831 36),(R u120 Z2678 120),(R Z4031 u20 20)⟩,⟨(R u21 Z1142 21),(R u120 Z2053 120),(R u57 Z2925 57),Z4133⟩⟩⟩,⟨⟨⟨⟨Z35,Z4158,Z35,Z35⟩,(R u120 Z1215 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨Z406,(R u85 Z1493 85),(R u14 Z2347 14),Z3496⟩,⟨(R u79 Z756 79),(R u37 (R u1 Z1666 1) 37),Z2541,Z3913⟩,⟨Z1036,(R u101 (R Z1904 u69 69) 101),(R Z2774 u56 56),Z4070⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3129⟩,⟨(R u12 Z463 12),Z1518,Z2385,Z3610⟩,⟨Z797,Z1732,Z2604,Z3998⟩,⟨(R u85 Z1068 85),(R u101 Z1940 101),Z2826,Z4089⟩⟩,⟨⟨Z139,Z1331,(R (R Z2274 u76 76) u100 100),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u12 Z516 12),Z1557,(R u79 Z2417 79),Z3703⟩,⟨Z901,Z1791,Z2643,Z4016⟩,⟨(R u85 Z1108 85),Z2009,(R u120 Z2892 120),Z4119⟩⟩,⟨⟨(R u79 Z331 79),Z1438,(R u101 Z2322 101),Z3263⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1609,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866⟩,⟨(R u27 Z956 27),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2686 120),Z4036⟩,⟨(R u85 Z1156 85),(R u57 Z2067 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4143,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1168 85),(R u57 Z2083 57),(R u121 Z2939 121)⟩,⟨(R u79 Z344 79),Z1447,(R u14 Z2333 14),Z3322⟩,⟨(R u79 Z660 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2482 u128 128),(R Z3900 u20 20)⟩,⟨Z981,(R u37 Z1878 37),(R u37 (R u21 Z2710 21) 37),Z4042⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4166,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u120 Z1221 120),Z2158,(R (R Z3099 u122 122) u128 128)⟩,⟨(R u65 Z434 65),Z1504,Z2361,Z3517⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u58 58) u178 178),(R Z3982 u20 20)⟩,⟨Z1041,(R u37 Z1910 37),(R u120 Z2791 120),Z4076⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1280 121),Z2218,(R u121 Z3144 121)⟩,⟨(R u12 Z473 12),Z1533,Z2399,Z3644⟩,⟨(R (R Z829 u76 76) u78 78),(R Z1760 u100 100),(R (R Z2615 u59 59) u179 179),Z4003⟩,⟨(R u21 Z1078 21),(R u37 Z1961 37),(R u120 Z2838 120),Z4097⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1340 u122 122),(R u37 Z2284 37),Z3211⟩,⟨(R u27 Z532 27),(R u27 Z1571 27),Z2425,Z3774⟩,⟨Z922,(R Z1814 u100 100),Z2649,(R Z4023 u20 20)⟩,⟨Z1128,(R u36 Z2029 36),(R (R u120 Z2907 120) u128 128),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨Z369,(R u21 Z1461 21),Z2340,Z3328⟩,⟨(R u14 Z684 14),Z1653,(R Z2486 u128 128),Z3905⟩,⟨Z1020,(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101),Z4047⟩⟩,⟨⟨(R u65 Z64 65),Z1225,(R Z2167 u122 122),(R (R Z3104 u122 122) u128 128)⟩,⟨(R u65 Z446 65),Z1511,Z2372,Z3524⟩,⟨(R u14 (R u12 Z788 12) 14),(R u36 Z1723 36),Z2583,Z3988⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),(R u120 Z2795 120),Z4082⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2222,Z3168⟩,⟨(R u14 Z478 14),Z1544,Z2409,Z3665⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1770 36),(R (R Z2620 u59 59) u179 179),Z4007⟩,⟨(R u21 Z1083 21),(R u101 Z1985 101),(R u120 Z2842 120),Z4101⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2304 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z566 12),(R u79 Z1587 79),Z2435,Z3817⟩,⟨Z927,(R u36 Z1825 36),(R u120 Z2674 120),(R Z4027 u20 20)⟩,⟨(R u21 Z1133 21),(R u120 Z2047 120),(R (R u120 Z2911 120) u128 128),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4153,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1208 u20 20) u56 56),Z2135,(R u121 Z3027 121)⟩,⟨Z403,(R u85 Z1482 85),(R u14 Z2344 14),Z3488⟩,⟨(R u79 Z751 79),(R Z1657 u128 128),Z2511,Z3910⟩,⟨Z1031,(R u101 Z1895 101),Z2753,Z4066⟩⟩,⟨⟨(R u65 Z68 65),Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨Z459,Z1515,(R Z2381 u78 78),Z3547⟩,⟨(R u12 Z794 12),(R u36 Z1727 36),(R Z2592 u122 122),Z3992⟩,⟨(R u85 Z1064 85),(R u101 Z1937 101),Z2806,Z4086⟩⟩,⟨⟨(R u65 Z127 65),Z1325,Z2261,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z507 u76 76) u78 78),(R Z1552 u78 78),Z2414,Z3689⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1775 36),Z2639,Z4013⟩,⟨(R u85 Z1105 85),(R u101 Z1996 101),Z2858,Z4116⟩⟩,⟨⟨Z285,Z1431,(R u101 Z2316 101),(R Z3260 u128 128)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u79 Z1599 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3824⟩,⟨Z934,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2680 120),(R Z4032 u20 20)⟩,⟨(R u21 Z1143 21),(R u120 Z2057 120),(R u57 Z2926 57),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4159,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1216,(R (R Z2142 u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R u1 Z408 1),Z1496,(R u14 Z2348 14),Z3498⟩,⟨(R u79 Z758 79),(R u37 (R u1 Z1672 1) 37),Z2551,Z3915⟩,⟨Z1037,Z1905,(R Z2776 u56 56),Z4071⟩⟩,⟨⟨Z88,(R u57 (R u27 Z1248 27) 57),Z2198,(R u121 Z3132 121)⟩,⟨(R u14 Z465 14),(R u14 Z1519 14),Z2387,Z3611⟩,⟨(R u79 Z811 79),Z1737,Z2606,Z3999⟩,⟨(R u85 Z1069 85),(R u101 Z1941 101),(R Z2827 u56 56),Z4090⟩⟩,⟨⟨Z141,(R Z1336 u122 122),(R (R Z2275 u76 76) u100 100),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u27 (R u12 Z520 12) 27),(R u27 Z1558 27),(R u79 Z2418 79),Z3752⟩,⟨Z903,Z1808,Z2644,(R Z4017 u20 20)⟩,⟨(R u85 Z1109 85),Z2011,(R u120 Z2895 120),Z4121⟩⟩,⟨⟨Z333,(R (R Z1441 u76 76) u91 91),Z2325,Z3317⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1614,Z2472,Z3868⟩,⟨(R Z959 u20 20),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2688,Z4037⟩,⟨(R u85 Z1157 85),(R u57 Z2070 57),(R u121 Z2935 121),Z4139⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

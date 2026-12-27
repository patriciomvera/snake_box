import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2644703 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 4026925088) (lf 139104127525053) (lf 1161947396767268868)) (node (lf 12147925125) (lf 14966972559) (lf 117657408552976) (lf 12147925125)) (node (lf 127005875364007) (lf 16980353237) (lf 14362894422) (lf 127005875364007)) (node (lf 132503030833297) (lf 139104396091621) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 13221666949) (lf 56630687883271) (lf 9445881518900173848766) (lf 13221666949)) (node (lf 1532059) (lf 132505178579089) (lf 14362001443) (lf 1532059)) (node (lf 8560118009301034107016) (lf 14967070935) (lf 15302574166) (lf 8560118009301034107016)) (node (lf 34638307581975) (lf 140203907735783) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 9731907719) (lf 1794253) (lf 3162411) (lf 9731907719)) (node (lf 122058542629006) (lf 990910679573102740) (lf 12080971816) (lf 122058542629006)) (node (lf 11611185293) (lf 1153045214430691536) (lf 17047519358) (lf 11611185293)) (node (lf 12819325083) (lf 141303419314385) (lf 12819325083) (lf 12819325083))) (node (node (lf 927837190414786694) (lf 13758931085) (lf 3195245) (lf 927837190414786694)) (node (lf 125905424130181) (lf 14832853147) (lf 1867956) (lf 125905424130181)) (node (lf 16040583343) (lf 9076843046387410583718) (lf 16040583343) (lf 16040583343)) (node (lf 8523341871) (lf 1859763) (lf 8523341871) (lf 8523341871)))) (node (node (node (lf 1597573) (lf 1859779) (lf 1139548160517701820) (lf 1597573)) (node (lf 14295408773) (lf 7583965263) (lf 16912613392) (lf 14295408773)) (node (lf 8486285992611741450374) (lf 53332690001999) (lf 16107724912) (lf 8486285992611741450374)) (node (lf 12550840499) (lf 139104396091565) (lf 12550840499) (lf 12550840499))) (node (node (lf 4764917767) (lf 127008023044231) (lf 141304358904033) (lf 4764917767)) (node (lf 14698373275) (lf 14430150867) (lf 1867811) (lf 14698373275)) (node (lf 1925293) (lf 17114587343) (lf 16913186902) (lf 1925293)) (node (lf 9076653869361651925158) (lf 132507191861423) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 11342585993) (lf 1053962173398220994) (lf 3326251) (lf 11342585993)) (node (lf 1335331) (lf 5839044630) (lf 117659019165736) (lf 1335331)) (node (lf 1433647) (lf 1062977070778040516) (lf 16108052592) (lf 1433647)) (node (lf 12685107381) (lf 8892402629997261095088) (lf 12685107381) (lf 12685107381))) (node (node (lf 936845489248256136) (lf 6375989319) (lf 3309935) (lf 936845489248256136)) (node (lf 6641602578041397330052) (lf 191321265094732) (lf 2064564) (lf 6641602578041397330052)) (node (lf 3288719401) (lf 128108608659625) (lf 3288719401) (lf 3288719401)) (node (lf 17114325179) (lf 17114783927) (lf 17114325179) (lf 17114325179)))) (node (node (node (lf 1597587) (lf 125907840311429) (lf 8523726910) (lf 1597587)) (node (lf 47832446984199) (lf 6510223377) (lf 1474595) (lf 47832446984199)) (node (lf 26391030841352) (lf 123710025195735) (lf 15034122336) (lf 26391030841352)) (node (lf 12550824083) (lf 8855504637150434525356) (lf 12550824083) (lf 12550824083))) (node (node (lf 11208351879) (lf 5369282628) (lf 141304157569248) (lf 11208351879)) (node (lf 103364428988556) (lf 14430134419) (lf 1925155) (lf 103364428988556)) (node (lf 4094042157) (lf 53332622934096) (lf 15772418144) (lf 4094042157)) (node (lf 1107989974220161190) (lf 140203773255855) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 11610988677) (lf 6241755205) (lf 3162443) (lf 11610988677)) (node (lf 1368227) (lf 1108007568553951430) (lf 131952670539816) (lf 1368227)) (node (lf 11879702695) (lf 1062977070777794724) (lf 139654083887216) (lf 11879702695)) (node (lf 139100905971885) (lf 2056439) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 12147925139) (lf 14027448519) (lf 3219847) (lf 12147925139)) (node (lf 56628540153895) (lf 16980353243) (lf 117659958689846) (lf 56628540153895)) (node (lf 3288670225) (lf 131957033582760) (lf 3288670225) (lf 3288670225)) (node (lf 17114325167) (lf 1144050110474928310) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 11074084997) (lf 1630279) (lf 9445881521099734106334) (lf 11074084997)) (node (lf 14497022100) (lf 123709085573265) (lf 1597475) (lf 14497022100)) (node (lf 6789194545579406164104) (lf 15101321431) (lf 16107864176) (lf 6789194545579406164104)) (node (lf 828761849185206420) (lf 69826572574799) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 1122313) (lf 647245) (lf 3326241) (lf 1122313)) (node (lf 14966841499) (lf 990910679573217476) (lf 2064419) (lf 14966841499)) (node (lf 3984766962290204639244) (lf 1013431976714764496) (lf 15436906598) (lf 3984766962290204639244)) (node (lf 12416622761) (lf 62129789829168) (lf 12416622761) (lf 12416622761))) (node (node (lf 11745239183) (lf 14832771277) (lf 3342667) (lf 11745239183)) (node (lf 99517413531813) (lf 123159866687700) (lf 1597620) (lf 99517413531813)) (node (lf 12819226791) (lf 60480052314150) (lf 12819226791) (lf 12819226791)) (node (lf 4228341815) (lf 2056419) (lf 4228341815) (lf 4228341815))) (node (node (lf 117110136283283) (lf 14966972615) (lf 12080775184) (lf 117110136283283)) (node (lf 127005338443943) (lf 139103322218701) (lf 131953610063926) (lf 127005338443943)) (node (lf 97318524493969) (lf 2056427) (lf 97318524493969) (lf 97318524493969)) (node (lf 4094042145) (lf 17114816731) (lf 4094042145) (lf 4094042145))))) (node (node (node (node (lf 1106053) (lf 1614019) (lf 1153060609606910172) (lf 1106053)) (node (lf 14295408773) (lf 16040714383) (lf 15302000656) (lf 14295408773)) (node (lf 127005338427527) (lf 16980353229) (lf 15033983072) (lf 127005338427527)) (node (lf 797232803100295312) (lf 132507057823949) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 13221798021) (lf 127008023109831) (lf 9408965512754617893054) (lf 13221798021)) (node (lf 1794203) (lf 132506252353681) (lf 14362632278) (lf 1794203)) (node (lf 483373) (lf 17114587355) (lf 126458199326806) (lf 483373)) (node (lf 4161200166) (lf 132507192058031) (lf 4161200166) (lf 4161200166))) (node (node (lf 11342520455) (lf 1695939) (lf 3195179) (lf 11342520455)) (node (lf 14899724430) (lf 1761367) (lf 100066832859176) (lf 14899724430)) (node (lf 12684992653) (lf 15504023779) (lf 131956831289446) (lf 12684992653)) (node (lf 9224227824150620029082) (lf 141303419117745) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 792713258540826760) (lf 15906611405) (lf 3309933) (lf 792713258540826760)) (node (lf 99517413499013) (lf 14967070875) (lf 15436513382) (lf 99517413499013)) (node (lf 16040452239) (lf 9076870068535266164902) (lf 16040452239) (lf 16040452239)) (node (lf 69823216705591) (lf 1728691) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 1335431) (lf 1613893) (lf 1153060608667254972) (lf 1335431)) (node (lf 14295670933) (lf 6510223437) (lf 139647641436176) (lf 14295670933)) (node (lf 1384489) (lf 69825498701911) (lf 2064579) (lf 1384489)) (node (lf 12148170899) (lf 132507057627309) (lf 12148170899) (lf 12148170899))) (node (node (lf 9597689991) (lf 963883583311200390) (lf 141304224686305) (lf 9597689991)) (node (lf 12684845197) (lf 14698586323) (lf 1867939) (lf 12684845197)) (node (lf 1532079) (lf 9371954918371161194702) (lf 139652339056726) (lf 1532079)) (node (lf 1107989974287311026) (lf 140203773452495) (lf 1107989974287311026) (lf 1107989974287311026))) (node (node (lf 9731940485) (lf 1679437) (lf 3178813) (lf 9731940485)) (node (lf 303139) (lf 999917878962176198) (lf 123156577386536) (lf 303139)) (node (lf 4228259887) (lf 1062977070778040484) (lf 2064619) (lf 4228259887)) (node (lf 139100906021045) (lf 9445818464107209818288) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 936845489248239752) (lf 5302181903) (lf 3342703) (lf 936845489248239752)) (node (lf 8412490009117514285188) (lf 139103322218715) (lf 17047126142) (lf 8412490009117514285188)) (node (lf 62125695688745) (lf 132506789404841) (lf 62125695688745) (lf 62125695688745)) (node (lf 12819292335) (lf 16577781975) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 873787397950718084) (lf 125908377182341) (lf 8523595838) (lf 873787397950718084)) (node (lf 14564139145) (lf 7583965201) (lf 1474723) (lf 14564139145)) (node (lf 26391030824968) (lf 140202833862875) (lf 1867988) (lf 26391030824968)) (node (lf 103916265447589) (lf 1957999) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 13355835527) (lf 4698177544) (lf 3195139) (lf 13355835527)) (node (lf 120956615032972) (lf 14698569875) (lf 1925283) (lf 120956615032972)) (node (lf 4094009381) (lf 53332622934048) (lf 131956428636256) (lf 4094009381)) (node (lf 101717107974313) (lf 8855513644349823500462) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 918828891648401540) (lf 7315628109) (lf 3195211) (lf 918828891648401540)) (node (lf 1466531) (lf 14564384981) (lf 16912810024) (lf 1466531)) (node (lf 12819243183) (lf 1892455) (lf 17047715966) (lf 12819243183)) (node (lf 16980091061) (lf 2023651) (lf 16980091061) (lf 16980091061))) (node (node (lf 14295408787) (lf 14966989007) (lf 9663963152) (lf 14295408787)) (node (lf 88858040197222780681601030) (lf 123709890928845) (lf 123157516910646) (lf 88858040197222780681601030)) (node (lf 7583703081) (lf 131957033566376) (lf 7583703081) (lf 7583703081)) (node (lf 1144019321196298414) (lf 17114833147) (lf 1144019321196298414) (lf 1144019321196298414)))) (node (node (node (lf 13221568645) (lf 5839118407) (lf 9445881521099734106302) (lf 13221568645)) (node (lf 118759605043336) (lf 132505178595473) (lf 1597603) (lf 118759605043336)) (node (lf 8560118009301034123428) (lf 140202833862863) (lf 2064596) (lf 8560118009301034123428)) (node (lf 846776247694688404) (lf 13503521126143398363182) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 2751537157) (lf 745551) (lf 3211559) (lf 2751537157)) (node (lf 12751945870) (lf 990910679573217428) (lf 2064547) (lf 12751945870)) (node (lf 11879686309) (lf 1153045214564942040) (lf 1925348) (lf 11879686309)) (node (lf 101717040857256) (lf 62129789599792) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 13892722831) (lf 15906513101) (lf 3178845) (lf 13892722831)) (node (lf 125905692598437) (lf 1794139) (lf 1736884) (lf 125905692598437)) (node (lf 11745419407) (lf 9076870068535266394310) (lf 11745419407) (lf 11745419407)) (node (lf 8523341883) (lf 2056403) (lf 8523341883) (lf 8523341883))) (node (node (lf 1220741) (lf 16040714439) (lf 100065222246416) (lf 1220741)) (node (lf 100616656707719) (lf 16980386013) (lf 16912924726) (lf 100616656707719)) (node (lf 132503030849705) (lf 1941613) (lf 132503030849705) (lf 132503030849705)) (node (lf 4161241136) (lf 17114816699) (lf 4161241136) (lf 4161241136))))) (node (node (node (node (lf 1204357) (lf 1630403) (lf 1153060609606910140) (lf 1204357)) (node (lf 14295670933) (lf 1712209) (lf 126453501706256) (lf 14295670933)) (node (lf 127005875298439) (lf 1826911) (lf 1867971) (lf 127005875298439)) (node (lf 1080961229026328744) (lf 132507057823917) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 7231862348606289805445) (lf 118211393151111) (lf 141304359002353) (lf 7231862348606289805445)) (node (lf 12550627475) (lf 1080987069898670284) (lf 15033172003) (lf 12550627475)) (node (lf 1342104577880981538) (lf 14967038159) (lf 15772336214) (lf 1342104577880981538)) (node (lf 3691298838) (lf 140203907735759) (lf 3691298838) (lf 3691298838))) (node (node (lf 9731907717) (lf 1794255) (lf 3244331) (lf 9731907717)) (node (lf 6509830161) (lf 6308945990) (lf 13087604776) (lf 6509830161)) (node (lf 15906349229) (lf 128108474179749) (lf 16913317990) (lf 15906349229)) (node (lf 1548349) (lf 9445818464107210014928) (lf 1548349) (lf 1548349))) (node (node (lf 936828446616682632) (lf 14832738445) (lf 3211631) (lf 936828446616682632)) (node (lf 125906229502117) (lf 9224371956933029675162) (lf 1925300) (lf 125906229502117)) (node (lf 8781505959783715618958) (lf 9076870067985174806694) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 11732696719070832541742) (lf 17114783975) (lf 11732696719070832541742) (lf 11732696719070832541742)))) (node (node (node (lf 1597575) (lf 125908377247941) (lf 2089087) (lf 1597575)) (node (lf 117110136283269) (lf 62128917192781) (lf 11274616867) (lf 117110136283269)) (node (lf 26391030841380) (lf 69825364451415) (lf 17047249022) (lf 26391030841380)) (node (lf 12550856883) (lf 139104127590605) (lf 12550856883) (lf 12550856883))) (node (node (lf 11208302727) (lf 1035941177349128326) (lf 141304291885296) (lf 11208302727)) (node (lf 14832328845) (lf 14295916691) (lf 15435874339) (lf 14832328845)) (node (lf 1053944579064430754) (lf 1843297) (lf 15302656096) (lf 1053944579064430754)) (node (lf 1107986675685277862) (lf 140203773452463) (lf 1107986675685277862) (lf 1107986675685277862))) (node (node (lf 11611021453) (lf 6241787981) (lf 3326271) (lf 11611021453)) (node (lf 319523) (lf 1108007568621101266) (lf 15302197288) (lf 319523)) (node (lf 7449485359) (lf 1044961022799544484) (lf 17047576702) (lf 7449485359)) (node (lf 16980091067) (lf 9445818464106941382832) (lf 16980091067) (lf 16980091067))) (node (node (lf 945853788618653843) (lf 7449862223) (lf 3252619) (lf 945853788618653843)) (node (lf 1368103) (lf 139103053766869) (lf 13087719478) (lf 1368103)) (node (lf 3288703017) (lf 132506789388457) (lf 3288703017) (lf 3288703017)) (node (lf 140200551833775) (lf 16577781943) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 4630585349) (lf 954875284410613892) (lf 69826371108926) (lf 4630585349)) (node (lf 12349243528) (lf 62128917192721) (lf 12214255651) (lf 12349243528)) (node (lf 128104984289445) (lf 15101321435) (lf 15436775526) (lf 128104984289445)) (node (lf 846777897163571364) (lf 69826572574823) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 13356032135) (lf 5369282568) (lf 3350935) (lf 13356032135)) (node (lf 120958896783508) (lf 117112149942421) (lf 16107044899) (lf 120958896783508)) (node (lf 7315234853) (lf 53332622835744) (lf 16913268832) (lf 7315234853)) (node (lf 12416639157) (lf 1974385) (lf 12416639157) (lf 12416639157))) (node (node (lf 9731956871) (lf 6241755149) (lf 3260747) (lf 9731956871)) (node (lf 1859747) (lf 15101272279) (lf 139649252048936) (lf 1859747)) (node (lf 11879702671) (lf 7382818886) (lf 11879702671) (lf 11879702671)) (node (lf 16980091053) (lf 2023635) (lf 16980091053) (lf 16980091053))) (node (node (lf 12147925139) (lf 16040730831) (lf 10939924496) (lf 12147925139)) (node (lf 88859811120685952352403462) (lf 139103322218709) (lf 15302311990) (lf 88859811120685952352403462)) (node (lf 62125695639569) (lf 1941739) (lf 62125695639569) (lf 62125695639569)) (node (lf 4228358177) (lf 16980599003) (lf 4228358177) (lf 4228358177)))) (node (node (node (lf 11074117765) (lf 6912925767) (lf 9445881521099733975230) (lf 11074117765)) (node (lf 14497022088) (lf 132506252353741) (lf 1736739) (lf 14497022088)) (node (lf 8560118005452542083208) (lf 15101321423) (lf 17047388286) (lf 8560118005452542083208)) (node (lf 846777897163456660) (lf 13503584177088541343790) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 2751602697) (lf 181425459019852) (lf 3227943) (lf 2751602697)) (node (lf 14899429518) (lf 972894631594852500) (lf 17046683683) (lf 14899429518)) (node (lf 12685025453) (lf 1153045214564942032) (lf 16107995248) (lf 12685025453)) (node (lf 4228358203) (lf 62129655382064) (lf 4228358203) (lf 4228358203))) (node (node (lf 11745222791) (lf 14832738501) (lf 3277149) (lf 11745222791)) (node (lf 99517145063557) (lf 6376104027) (lf 14362771542) (lf 99517145063557)) (node (lf 16040452263) (lf 9076870068535266394278) (lf 16040452263) (lf 16040452263)) (node (lf 4228309039) (lf 2056371) (lf 4228309039) (lf 4228309039))) (node (node (lf 1482901) (lf 13893165199) (lf 13087408144) (lf 1482901)) (node (lf 127005875314855) (lf 139103053717709) (lf 139650191573046) (lf 127005875314855)) (node (lf 132503030849681) (lf 62129722466349) (lf 132503030849681) (lf 132503030849681)) (node (lf 4161241120) (lf 141304224768189) (lf 4161241120) (lf 4161241120))))) (node (node (node (node (lf 1335429) (lf 1728707) (lf 1153060609606779068) (lf 1335429)) (node (lf 12147925125) (lf 6510223439) (lf 131951059927056) (lf 12147925125)) (node (lf 6715398561535624495238) (lf 53332690034775) (lf 15436636262) (lf 6715398561535624495238)) (node (lf 12282405043) (lf 139104396091597) (lf 12282405043) (lf 12282405043))) (node (node (lf 2617434119) (lf 127007486173319) (lf 141304359002337) (lf 2617434119)) (node (lf 14698111123) (lf 1080978823360118928) (lf 15033720928) (lf 14698111123)) (node (lf 1433773) (lf 17114587351) (lf 131955757547606) (lf 1433773)) (node (lf 855785096552530086) (lf 140203907735727) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 11342520453) (lf 1794243) (lf 3309867) (lf 11342520453)) (node (lf 158336117121040) (lf 6308945942) (lf 14228455464) (lf 158336117121040)) (node (lf 15906218125) (lf 130307497435301) (lf 139653412798566) (lf 15906218125)) (node (lf 173726931304492) (lf 9445818464107210014896) (lf 173726931304492) (lf 173726931304492))) (node (node (lf 936845489248256140) (lf 15906480269) (lf 3285391) (lf 936845489248256140)) (node (lf 125906229436549) (lf 1810525) (lf 16107602032) (lf 125906229436549)) (node (lf 1450033) (lf 132506789404901) (lf 1450033) (lf 1450033)) (node (lf 12819325111) (lf 17114783959) (lf 12819325111) (lf 12819325111)))) (node (node (node (lf 1335443) (lf 117111747289221) (lf 8523726942) (lf 1335443)) (node (lf 47832446984211) (lf 7584096337) (lf 11275624488) (lf 47832446984211)) (node (lf 22542538801160) (lf 69825364418639) (lf 14363033686) (lf 22542538801160)) (node (lf 12282388627) (lf 139104127590573) (lf 12282388627) (lf 12282388627))) (node (node (lf 13355786375) (lf 5436399625) (lf 141304291786976) (lf 13355786375)) (node (lf 14832607373) (lf 14698602707) (lf 15436374118) (lf 14832607373)) (node (lf 1417261) (lf 53332689952801) (lf 126458870415456) (lf 1417261)) (node (lf 1107989974287311014) (lf 131407143362735) (lf 1107989974287311014) (lf 1107989974287311014))) (node (node (lf 13758505101) (lf 7315529805) (lf 3350935) (lf 13758505101)) (node (lf 1351843) (lf 1108007568621101254) (lf 126455112319016) (lf 1351843)) (node (lf 7449600047) (lf 1062975421309026468) (lf 16913399920) (lf 7449600047)) (node (lf 12685058221) (lf 9445818463007429755056) (lf 12685058221) (lf 12685058221))) (node (node (lf 1220755) (lf 4058707078566841466894) (lf 3187075) (lf 1220755)) (node (lf 30239724216359) (lf 14832853205) (lf 14228570166) (lf 30239724216359)) (node (lf 7583703085) (lf 131957033582820) (lf 7583703085) (lf 7583703085)) (node (lf 17114325175) (lf 16577650871) (lf 17114325175) (lf 17114325175)))) (node (node (node (lf 10000343173) (lf 1026932878448541828) (lf 141304358756543) (lf 10000343173)) (node (lf 14496727176) (lf 132506252353743) (lf 12215148598) (lf 14496727176)) (node (lf 128105521160329) (lf 140202833862871) (lf 1925332) (lf 128105521160329)) (node (lf 846777897163571348) (lf 62129856897071) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 891803995215036551) (lf 5369266184) (lf 3211529) (lf 891803995215036551)) (node (lf 120958896734348) (lf 121510599237829) (lf 16107462768) (lf 120958896734348)) (node (lf 7315365933) (lf 53332488618016) (lf 139653010145376) (lf 7315365933)) (node (lf 12416639145) (lf 62129789829200) (lf 12416639145) (lf 12416639145))) (node (node (lf 113809185431687) (lf 14027432133) (lf 3293515) (lf 113809185431687)) (node (lf 1351717) (lf 15101272277) (lf 12215287862) (lf 1351717)) (node (lf 16040468655) (lf 6912786470) (lf 16040468655) (lf 16040468655)) (node (lf 1564735) (lf 2023603) (lf 1564735) (lf 1564735))) (node (node (lf 14295408787) (lf 14027448463) (lf 92368640737296) (lf 14295408787)) (node (lf 96218610196615) (lf 15101305045) (lf 126456051843126) (lf 96218610196615)) (node (lf 7583703057) (lf 1958123) (lf 7583703057) (lf 7583703057)) (node (lf 4228259873) (lf 16980598971) (lf 4228259873) (lf 4228259873)))) (node (node (node (lf 13221601413) (lf 5839052807) (lf 9445881521099197104318) (lf 13221601413)) (node (lf 1269907) (lf 123709085556881) (lf 1736867) (lf 1269907)) (node (lf 8560118009301034123400) (lf 17114603743) (lf 123159664394326) (lf 8560118009301034123400)) (node (lf 1499191) (lf 13503584176538181550126) (lf 1499191) (lf 1499191))) (node (node (lf 9740061023700435124228) (lf 1679555) (lf 3326247) (lf 9740061023700435124228)) (node (lf 14899724442) (lf 990909030104334484) (lf 17046986878) (lf 14899724442)) (node (lf 12684992677) (lf 1153045214564909264) (lf 2064612) (lf 12684992677)) (node (lf 12819341499) (lf 141303419363537) (lf 12819341499) (lf 12819341499))) (node (node (lf 13892968591) (lf 15906480325) (lf 3318163) (lf 13892968591)) (node (lf 125906229469349) (lf 14967087323) (lf 15033860192) (lf 125906229469349)) (node (lf 12819226767) (lf 8781695141208057757862) (lf 12819226767) (lf 12819226767)) (node (lf 8523341879) (lf 1859795) (lf 8523341879) (lf 8523341879))) (node (node (lf 1745045) (lf 16040845519) (lf 14228258832) (lf 1745045)) (node (lf 127004935774343) (lf 14832804045) (lf 1736899) (lf 127004935774343)) (node (lf 132503030833321) (lf 200118431744044) (lf 132503030833321) (lf 132503030833321)) (node (lf 4161142816) (lf 141304224522429) (lf 4161142816) (lf 4161142816))))))
set_option maxRecDepth 65536 in
private def p2644703 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ba2aac21d0589 0x6aa0d3c1a707ae 0x3740ce41af830e 0xc740614557810e) (w 0x984029455982a6 0x1860b180608ab7 0x15761eb83e106b9 0x85a2afc3950821)) (q (w 0xae415d83810042 0x158615583f50806 0x100a2b1c3db0575 0xf9c166456587e6) (w 0x27c03a80b08acf 0xb2c1ea82ce8ad3 0xb3e1e884028597 0x132a2b5c0850575))) (q (q (w 0x101a2b6c4c705ae 0x7c4096456f87e6 0x15ce0f781a68ae3 0x6ae1f481ef0355) (w 0x4b22bac3f30809 0x14ee06c80df0a76 0x2522bbc1df0825 0x99c204457980fa)) (q (w 0xb9c1bd84088af7 0x135c04284ee8afb 0x16061c0840a8aff 0x14722c1c3dd0809) (w 0x14622c2c4eb010a 0x115a2c3c4e7010a 0x49411e844708be 0x1e40c581968b13)))) (q (q (q (w 0x9ae13582c48b17 0x10d609284350891 0x101a224c2a90575 0x1fc26d458d83a6) (w 0x6dc26b458f80fa 0x6d426145918982 0x4b22c8c5910372 0x27c036413b8276)) (q (w 0x165603b818f0b27 0x22c2cbc1d3032d 0x33c068811c8b33 0x111e22381248b37) (w 0xcea2cec31f067d 0x61c2cb42e185c2 0x167e0ef81a28b2f 0x9e42d0c2e30655))) (q (q (w 0x10622d1c0c30176 0x74409645a587e6 0xf8c1ff82be8b4f 0x169a2d4c199033a) (w 0xc2c16241cb8396 0x28c17882e48b4f 0x7340ea812c8b57 0x2f40e081f2839b)) (q (w 0x62c03641f38186 0x79c09f812c8b5b 0x61c0d78199032e 0x9c41c582488b5f) (w 0xe2e10283cd078e 0xcda1e6c3fb0259 0x28405f45b1850a 0x16d621a846a8b67))))) (q (q (q (q (w 0x4b22dbc1870329 0x111409245b981f2 0x73c0e4812c888b 0xb9605182e4839f) (w 0x2da2ddc13f032d 0xe3c1a545bd8096 0xf361bc83cc8b7f 0x16d22e0c3f30835)) (q (w 0x104c0a7839b03b6 0x84c1a645b5881e 0x17160f784228b87 0x13522e3c09f0169) (w 0x16522e4c4c90616 0x7a42114595855a 0x1a402782a48b97 0x11403242a580c6))) (q (q (w 0x173e18082ba8b9b 0x172a2e6c04b0b99 0x5c410043fb87f6 0x174602c80688b97) (w 0x4b22e9c395081d 0xc7c20e45d5875a 0x176601a81ac8baf 0x176e04e80170131)) (q (w 0x8da2eec07d0339 0xd5a2efc03d0526 0x2840e145e1843a 0x5c00c819c8387) (w 0x178e05080b4802f 0x14522f2c3810809 0x149a2f3c519072a 0x54c09d45e9843a)))) (q (q (q (w 0x17ae01783608277 0x6622f6c3e10329 0xf941ae45ef87c2 0x17ce01e82368be3) (w 0x30a2fac1050359 0x39c0cc45f780b2 0x106c0ae81a88bf3 0x6a61f483f303da)) (q (w 0x61c0d781590359 0x7b62dd8198835f 0xee22b3c3170acd 0x56c06145bb872a) (w 0x16ba2fdc1eb034e 0x6a40e545af835e 0xbd415d41a9830e 0x17fe182833a8bfb))) (q (q (w 0xf32300c01b0579 0x180e210841d074e 0x180a0d5c1870355 0xf941d083fb0ae2) (w 0x4b40f4841c8ae3 0xf442104603879a 0x504075441f883e 0xa0c030401d803a)) (q (w 0x50600f855a80c3 0xeca00ec0cf0039 0x81411643b386ee 0x8ae102822a845b) (w 0x85a10ac2030429 0x34408342178406 0x4260688108820f 0x3aa1c8c3750721)))))) (q (q (q (q (q (w 0x33c07440eb819e 0x6ae0da81aa81d3 0x3ca09dc0cf0275 0x33407a40f3819a) (w 0x4a6094838a81eb 0x9aa1c5c2470ac1 0x5542ac426b861e 0x6219800082ab)) (q (w 0x492210c4410249 0x114411e41258886 0x1106229823c8867 0x8f2221c4550479) (w 0x116411e445188ae 0x10862378420847b 0x1182219c46f0865 0x11c4000445388e2))) (q (q (w 0x49623881248003 0x10f2220c4710881 0x119c221443d88da 0x114622f84508887) (w 0x10fa226c44f0899 0x113c21c443f889e 0x90e12180128873 0x4a103c2070025)) (q (w 0x126400942038406 0x8161028012889f 0x4a104c2090025 0x91c009423f847e) (w 0x11562628012848f 0x4a22bc5050025 0x142c009445989fe 0x1186286801288bf)))) (q (q (q (w 0x4a233c5090025 0x13b4009446d8a02 0x11c6283801288df 0x4a24cc5030025) (w 0x11f400944c589b2 0x4600882488027 0x92223ec49b0491 0x3412440098012)) (q (w 0x926259847c801b 0x822064c0c9089d 0x123c22a420981aa 0x11562558456889f) (w 0x117a22bc49f08b1 0x12fc23044598976 0x118625b846688bf 0x11ba233c4a308d9))) (q (q (w 0x12bc238446d892e 0x11c6253849888df 0x4a23ec4930989 0x9041c5401388ea) (w 0x7b400c80ea8717 0xfb41b044758332 0xa741e2449981fa 0x51420343838706)) (q (w 0x87427143c58722 0x139c1ca84e28937 0x12ce06e81988957 0x80a1e2c3c50805) (w 0x1316160856b055a 0x13660a9815f00c5 0x71a276c3f30839 0xef20e3c4210896))))) (q (q (q (q (w 0x70a210c3370afa 0x5cc100444b8312 0x334065810c89ff 0xc8415785aa8a03) (w 0xac4036450387ea 0x141603a809f0316 0x118e228846306fd 0x141e1f3832709d9)) (q (w 0xe42284c3e709d9 0xc9c211426384c6 0xa3c210450b8726 0x14361fb84068843) (w 0xba22acc0550185 0xb74219c43308b6 0x116e180840885bb 0x117a1abc0f106ad))) (q (q (w 0x156e2a68009001a 0xeea2b0c37b076d 0x7c10b457d851e 0x2dc15f82610b57) (w 0xc9416542618116 0x66c1f182608c0b 0x104200ec0b7003a 0x13b2303c14b029a)) (q (w 0x3342cf460983de 0x334065810e8c17 0x183619385528197 0x183e0cd83dd080d) (w 0x80a308c1db0825 0xe8421846138046 0x184a30ac41d0846 0xe242ba4613819e)))) (q (q (q (w 0x974012461783a2 0x15be212856e8c33 0x5a60b4816d088d 0x44004800d08cd) (w 0x22c00e44478a4a 0x14961ec8422803b 0x19a30dc22306c9 0x97410b461d8096)) (q (w 0x1403c82bb057a 0x16940b08602800b 0x1012284c6170a12 0x185e09681cb0712) (w 0xd6a30fc009042d 0x156a310c41907b2 0x14722a6c54d0022 0x33c0ca455b864e))) (q (q (w 0xf740cc462381a6 0x189e0be80668c4b 0x1524008800d08c1 0x18ae03c82bc8c53) (w 0x1592316c2b1040d 0x19a1c3c38705fa 0x106a033c17d00b2 0x85a20dc3a703e2)) (q (w 0xbd4160462f84be 0x18ce1c084028c63 0x17aa2fac3ed0be9 0xb404d45eb805a) (w 0xa3c19a409b835a 0x18de020809c8c6b 0xd16011834501d5 0x18e6105821d0461))))))) (q (q (q (q (q (q (w 0x1aa075c1ed01d5 0x3941a5463b809a 0xd0c1a54385870a 0x18fe14783bc8c7b) (w 0xe6410d826b04dd 0x9be06681a284d7 0x8615c80210575 0x6740cb818b0c25)) (q (w 0xe9c20f4399857e 0x107c0b180c28c27 0x190e16b856a8c83 0x19160dc80df0339) (w 0x191e1f283a10831 0x107a324c347057d 0xca420f464b863e 0x12404a464d874a))) (q (q (w 0x19461d183c88c9f 0xb42329c17103fd 0x1fc2e74655844a 0x195e15482d30b9f) (w 0xb8232cc15500d1 0xab410342e185c6 0xd361a1834c8cb7 0x100a32ec1df03f5)) (q (w 0x95c12d82b907b6 0x5dc14983ba8cbf 0xabe15782cc8cc3 0x1aa331c1730775) (w 0x1602332c2a1009e 0x1094284466783a6 0xea61d483c68a13 0x10241e3c37b0779)))) (q (q (q (w 0x19ae0f781b08cd3 0x1602336c0c50401 0x1094201466f8856 0x1712338c3f30702) (w 0xbd415c45c587d2 0xbd421385648573 0x6b607e81ac8ce7 0x66233ac0850331)) (q (w 0x1c40cc4677830e 0xfa4335467981be 0x6cc06f86768cd7 0x2400884568cf7) (w 0x112a33ec517001a 0xf340e7844b83d2 0x19fe0c0817d025a 0xb2c16682290c59))) (q (q (w 0x1ec22b462d87d6 0x6240ca468180de 0xf941ad419581be 0xe841f283628d07) (w 0x3a601180e88d0b 0x16b2343c3430931 0x175a344c2ad00f2 0x6fc09645d7884e)) (q (w 0x101c20181450d17 0x152400486288d1b 0xaf603982bc8a93 0xb2a314c2d90131) (w 0xda4343468f85aa 0x58c14183b28d0f 0x1a4604380c88767 0x12ca066c0cd0bc1))))) (q (q (q (q (w 0x5cc28044b3811a 0x1a4e18b868e8bc3 0x12e40c385990939 0x1c43484599836a) (w 0x1a5615180688d23 0x32a34bc3e30331 0x1a66246809d0072 0x27402186910131)) (q (w 0x178425a46918d32 0x32234dc42b0d33 0xb7c004800d0022 0xcfc1a0828104ca) (w 0x11cc151869500d6 0x12d401c816702e2 0x12c42f080cb0a02 0x1a440dc848d0d36))) (q (q (w 0x1ac16b849c80d7 0x32607285be80d7 0x9bc2cc81df0929 0x1702065c599092a) (w 0x1282132c3a107ca 0x75c25e8507019a 0x3362cc849504de 0x12b413281d704dd)) (q (w 0x166424a84bd019a 0x1a642cc84950c16 0x1914042849c819b 0x12a4066848d03a6) (w 0xdec0e28408819b 0xcdc1de820105ce 0x9be0bb8295018a 0x1784246807d0c9d)))) (q (q (q (w 0x109425a826f08e6 0x1ac25280cd07e6 0x12d42f0848d0372 0x12f2035c0cd084a) (w 0x852035c06b0196 0xf6c16840cb84be 0x27c2d640cd8846 0x1ac25c425f855a)) (q (w 0xa060dc864e80d7 0xa561ae827b0455 0xe4216fc0430129 0xafa239c267028e) (w 0x5e42e8448d87b6 0xd0224ec049092b 0x93417444a184e6 0x70e0c681c285d3))) (q (q (w 0x8520c1c13d0305 0x1ac24844a58046 0x996212826480d7 0x19e2248c2590cbd) (w 0xbb41c544a98372 0x12b604284c48717 0x1852135c30f04d5 0xf4c1b144b187ca)) (q (w 0x62c254435f86be 0x16156800486c7 0x1422135c28904d5 0xbec333428987ce) (w 0x183c1ed86488953 0x74c18084070816 0x8c31744b58116 0x183c20583db057e)))))) (q (q (q (q (q (w 0xc0404581d30b1a 0x11ce23980b68973 0x109c2d244bd8816 0x97612e84a4898b) (w 0x68a252c3e90c11 0x8741aa41bd837a 0xe240e8840a86ab 0x69604781a48713)) (q (w 0x3ae04280eb0ce9 0x1752280c3ad0845 0xdde1f2836506ee 0x1a2a250c4a10675) (w 0x2cc05a815f0286 0xb2a0a1c0bf017a 0xc342074507805e 0x142621384a4861b))) (q (q (w 0xcca2c6c3df057d 0x16d2126c335049a 0x1ac000459980d6 0x10d603584348003) (w 0x492222c06b0889 0x1ac2c4412580d6 0x5a603581688b13 0x1172035c06b038d)) (q (w 0x12220e3c2e90886 0x10f407942e98522 0x34238443d888a 0x110e29880110012) (w 0x100a166c3ef0599 0x51405b43ef87ba 0x3442dc4147828e 0x141c04b444586be)))) (q (q (q (w 0x18b411682ca88bb 0x16d610d82c48a63 0x6cc2db430f861e 0x5360a6839a8367) (w 0x16e604081b50bf1 0xafa0d6c3ed0359 0xbc115408d811a 0x17861b3835c8bab)) (q (w 0x41c2fcc22b06c9 0x182e07881108c13 0x3a61a580e90691 0x1a3a307c07b0129) (w 0x6d407546158632 0x1fc32740eb830e 0x197e078859e8c93 0x24611080910591))) (q (q (w 0x88604282d70131 0x11aa33cc0f10345 0xc2c31a4435886a 0x1a3e0ef84148d17) (w 0xcda019c0330459 0x8b6145823704a2 0xef231fc1730c7d 0x5cc0fd469182e6)) (q (w 0x1a6e02080968d33 0x26234ec2f70581 0x11d404a469f8372 0x183e023860e88eb) (w 0xde40e9845b0a2d 0x15521bac4e506ea 0xdd42a54379860a 0x139609b83bc86eb))))) (q (q (q (q (w 0x142228bc0c50ca5 0x10ac2544509863e 0x152e0c3866a8953 0x44a329c1df0821) (w 0x7c42e041338266 0x165a2e0c3e5075a 0x13ca2cbc07d036a 0x6d427d46a18356)) (q (w 0x1a960f885f68d47 0xda0f1c1e30825 0xd0c341403780aa 0xdfa353c3670742) (w 0x10fc07a437f84a6 0x86e10d821d047a 0x442354c3f50a99 0x23c16446ab8072))) (q (q (w 0xd0c1d085e0811f 0xf641a445e187ca 0xd0c1b383488d5b 0x4b61ba812c8d5f) (w 0x7322d7c3750b5d 0xdd40e741cd86ea 0x15c61ba8570839f 0x72a09dc3750275)) (q (w 0xdd430141cb86ea 0x6a61ba81a88c07 0x32004c3750011 0xdd4008400d86ea) (w 0xa261ba82888023 0x187a30bc3750c2d 0xdd4346461f86ea 0x19fe1ba867e8d1b)))) (q (q (q (w 0x11120a1c3750285 0x1a8429b437586ea 0x2423e444589be 0x61c0da81968d43) (w 0x68408646b189e6 0x31e06382008d67 0x102413381470721 0x11d2133c0b70ade)) (q (w 0x116223ac1b5030e 0xfcc13346b58022 0x34237426783a6 0x1a82237c0090022) (w 0x113a350c011001a 0x184a35bc0090022 0x1ae60e5861383e2 0xd3235dc1f10259))) (q (q (w 0x3435a434d86d2 0x33c0cc46b58012 0x7c427640d381a6 0x13b60cc81cb07ae) (w 0x107c35ec3b30185 0x180c09683e503d2 0x19060f886408c07 0x1024026804f0721)) (q (w 0x7c42804391816e 0x1c236450187ca 0x14423646bf801e 0x2d4050809f025a) (w 0x107a028c6bf016e 0x1904301446d8726 0x109435c856e8c07 0xd3606f834c8c83)))))))) (q (q (q (q (q (q (q (w 0x4b235cc0fd0765 0x14235fc17b02fe 0x4b2028c497039a 0x2dc05a804d0142) (w 0x1ae421146c1839a 0x7bc21285730186 0x6dc1f983e9094a 0x6ce06f81b28ae7)) (q (w 0x79e0f581e70259 0x6741ee80df0721 0x130235cc1d3032e 0x2ea361c4c30b2e) (w 0x50c0e6841700b2 0x51c2044417816a 0x137c33d852c828f 0x1b1e04f81428d8b))) (q (q (w 0x11c24183630025 0x110a241c0430092 0xb12364c3230652 0x63c0d646cb8936) (w 0x1ade00686b6831f 0x4b21cbc3970775 0x12621ddc1cd0bc6 0x15ea24cc1ad07c2)) (q (w 0x1ae406c805307ba 0x155c0ce80b7032e 0x3dc021811880a7 0x155e00786c68233) (w 0x1422bdc6c509e5 0xcf2028c0f901fe 0x4b22f1c42b052e 0x51a35cc1e70b66)))) (q (q (q (w 0x6c40f581e7039a 0x12620a3c3d907c2 0xe04356449986d6 0xd82356c63306da) (w 0x175408f4295852a 0x36e06d85be8bab 0x112a1d1c3a306b9 0x178a1e6c12d079a)) (q (w 0x10ac319444b863a 0xe041b6834a8bc7 0x17760e985dc8d8b 0x30a363c38f0259) (w 0x16fc09646cd82a6 0x5440e581950bda 0x67208ec11d0242 0x32c1a5419589da))) (q (q (w 0x1f40e7819c8197 0x656069819489db 0x16fe208839306b9 0x47606f859b0239) (w 0x65c0ce81890a75 0xec61d884228a77 0x1b1402380430411 0x37c1b1836d023a)) (q (w 0xeac1f284c48413 0x9ec35f85d4898b 0x6b424c818d0aba 0xe4c1af418d81fa) (w 0x9ee0218454835b 0xece06183b30845 0x16ca102c5d90409 0xa741a0445583d2))))) (q (q (q (q (w 0x6b610c81ac8933 0x4b22aec2850461 0x73420340a98152 0x33c36284b68b37) (w 0x16ce0be85d0819f 0x6b20e1c1c30259 0x7a435d41ad81da 0x17561b3863c8ba3)) (q (w 0x70a2ecc3f70d8d 0x70e204838f03ce 0x17b620183d901d1 0x11ba31ec24f08c5) (w 0x96c1e246bb8646 0x101c2ec840a84b7 0x96c20143c5839a 0x7bc35e85c484b7))) (q (q (w 0x16f603d85bc8b8b 0x17e22ecc22706c1 0x17602f805d02c6 0x16e202fc07f0d01) (w 0x3540674163830e 0xa261938288819f 0x8221e6c1cf0799 0x188c29d42098372)) (q (w 0x16e606985ae8a77 0x14a02ec15b00b9 0xdac0c6405383a6 0x63610f821a82b7) (w 0x51a028c0fd00a1 0xc317414787a6 0xf8c15f83470732 0xc040cb83dd0812)))) (q (q (q (w 0xe0e9808b033a 0x155a10dc4b50971 0x7340e1406f80de 0x51e06a81468387) (w 0x6c210fc1e90c2d 0x1ae21ccc3d107ba 0x99225ac1e70bee 0x10941f985c1043e)) (q (w 0x12e605180be843f 0xec619481f10761 0x7ca2abc045012d 0x72c29d41f38d9a) (w 0x68c0d684148a77 0x8520d6c30b0b4e 0xc5419d421584ae 0x4fc07445f985d6))) (q (q (w 0x105209fc3430baa 0xf841c981b103ae 0x169c10c836106be 0xf3a1b0c30b07da) (w 0xf3e10081670b62 0x14360e5850d0259 0x35425f83a10be1 0xab42c940d581a2)) (q (w 0x128424885488b27 0x14da2a4c5f90682 0x2da2d3c42b084a 0x30a044c04b0112) (w 0x17c618e85b180b6 0x17e617582f90cf9 0x16c061827300d1 0xe34106834e8c47)))))) (q (q (q (q (q (w 0x54e0a9812c8c5f 0x3861a180e10b85 0x170e0e281f90cd1 0x19f203bc0770b8d) (w 0xc042cd45c78532 0xf441ec85be8b37 0x19a60b881128b7f 0x92400680110405)) (q (w 0xafa106c213041a 0x2430f8011040e 0xd8230fc249001a 0x123207ec36b01fa) (w 0x27c22b4361842e 0x123605a80b70096 0xc041fa82ab05c9 0x1a060ef81ac85cb))) (q (q (w 0x2241c8804f06c1 0x166a044c301016e 0x5921b0c3f30b82 0x3e40bc805903e2) (w 0x1a821c8c6c1075a 0x1a34191832905fa 0x109413286470836 0x9961f283f30926)) (q (w 0x85c00f801b00c9 0x106e1808390803f 0xd041bd82850d21 0x9fc19c46b98806) (w 0xdcc1b28285041a 0xe42f5802f046e 0x82c1f68105012e 0x25a082c2d70582)))) (q (q (q (w 0x6dc0c746bd8036 0xf140f58398831f 0xcaa1ccc4bd080e 0x30c1b280a304fe) (w 0x79c02e85a30176 0x51c1cc81d5039a 0x1af423e414787da 0xb5c31885fd055a)) (q (w 0x26c0db810484ff 0xf8c1ef82ab04fe 0xbd41f6858f0bfa 0xa52082c4df05ae) (w 0x81c0688097022e 0x3461ef83d50586 0x45e16b8047012d 0x45c0688043012d))) (q (q (w 0x1fc16b85fd055a 0x262068c1050376 0xb5c068810580fe 0x80c15c40d189be) (w 0x240088249040e 0x12841c5829d001a 0x10ac16b82f50682 0x137a13fc0d1022f)) (q (w 0xae2068c0d1022e 0x34426d4295842e 0x406080814681a3 0x4fe1c08367027d) (w 0x30a0a3c2910909 0x16431180bb0b42 0x7a60f4864c8657 0xe2e1f981f10d19))))) (q (q (q (q (w 0x18cc35683f50419 0xc4e18986468733 0x3ac31880230ce9 0x21416b8187036a) (w 0xbb417e84428047 0x1afc1d4812c81d7 0xe041ec83f701b6 0xe2c20f40db86da)) (q (w 0xf8c259821685fb 0x190c04281b90c62 0xa5210bc2f505ae 0x2ca010c2f50042) (w 0xe62059c2bf0b56 0x81c15c429581b6 0xb5c15585ce8717 0x12ce16b84a08753))) (q (q (w 0xebc081822706c9 0x96c16b859c844f 0x821b2c2f507e6 0xbd412d849107b6) (w 0xebe18d84c48043 0x137a1c4c3890a19 0x86c26044bd8436 0x131619486ba8983)) (q (w 0xbb430b81e908dd 0x138c26286410c26 0x7a61c383f3095e 0x11d2176c04108f9) (w 0xf43344387810a 0x11d610d84e088df 0x9de13b82730185 0x1316338866709d5)))) (q (q (q (w 0xc2c2c0813f0d95 0x11d4180821b098a 0x14360be812c898b 0x133a262c4c50979) (w 0x76426145818aaa 0x5bc14684a50b12 0x52e0a584d109aa 0xc04205837b0c7d)) (q (w 0x131410d84e6851b 0xb9c2b08564894b 0x107c0a58393066e 0x18d41828309060e) (w 0x135410081fd03ae 0x1a2c25281c5098a 0x52e25281c509fe 0x13ac24983610d95))) (q (q (w 0xc042fb83c486c3 0xe4c20f84bf0916 0xd84182832f0cc6 0x5cc0fd81d7018a) (w 0x12aa1b0c21b038a 0x734180857d0202 0xb0c24984d70b1e 0x11d41b0865d081a)) (q (w 0x7140a584c102e6 0x40610d84a5098a 0x404252828d0981 0xdc42f64101897a) (w 0x52e1a985bb06f6 0xa3604281b50b5d 0x1a21a9c0850d61 0x13c020800d0536))))))) (q (q (q (q (q (q (w 0x2dc03b80a3089e 0xd8603f80b50b7a 0x99e180808b04cd 0x116a1e2c0410129) (w 0x117a227c30108e6 0x7c02082bf055a 0x164027804b00d2 0x1fc360817d00ce)) (q (w 0x7e25f848b0602 0x1654195804b05d9 0x1b040f5817d00ce 0x11e424984d70602) (w 0xa8414d861e80cf 0xcd4062848b003e 0x7a176c07f0602 0x2ca23ac2850522))) (q (q (w 0xbb412082ab0146 0x1942059c07f0602 0x165c27042ed82fa 0x1504185857709ea) (w 0x12961968101084a 0x404217826709c1 0xdc2133c4a5065a 0x35c1a783510686)) (q (w 0xef4089820b06f6 0x5d60ba803d0be6 0xddc2e6810308c1 0x49c095805d013e) (w 0xd0c1f286c1082e 0xb142aa82190a86 0xcd41428291090e 0x1fc18084b70586)))) (q (q (q (w 0x1a943604351884a 0xa44252c487077b 0x14042a144ab896e 0x8c4243821d0d82) (w 0x10cc1168251007a 0xc2418384ab066e 0xc0403f8351060a 0xfcc21284d1096e)) (q (w 0xd46133832d0202 0x12ae26a85770d85 0x1fc360836705d9 0xe0425f848b0a8e) (w 0x5b4099820085db 0x8bc25582ed0b32 0xa4414382c50aaa 0xcb4080842f04ce))) (q (q (w 0xcd4142833305ce 0x10422f413386a2 0x5f402c861d00d2 0xa14148848b0d82) (w 0xa6c176445f897e 0xf4118848b043a 0x92c11682510a9a 0x1bc22f83370866)) (q (w 0x1724172830100fe 0xc141858309060e 0xb0c1a8842f0266 0x1be133832d0202) (w 0x140426741338c6a 0x11dc10e807f0d82 0x9443488231091e 0x10cc17383f304a6))))) (q (q (q (q (w 0xc24183828f066e 0xfcc1378133060a 0x40403783b5085e 0x14041dd406f865a) (w 0x74c09f85808267 0x164133817d06c2 0x123c180807f0d82 0x92e03780c508ee)) (q (w 0xa9415f80450cb5 0xc8c0818151041a 0xf9428083770762 0x86410e84cf0686) (w 0x92c21783f3058a 0x1b04093812b00b2 0x123c23b830100fe 0x314133832d0202))) (q (q (w 0x16d4219424b80de 0xcac0ac835e86a3 0xf0c1df83c10d82 0xbb425f848b0a8e) (w 0xcaa1b0c07f084a 0x12140e181e702fa 0x74c09f81bb095e 0x4fe1c0845b03aa)) (q (w 0x9dc06b819b00cd 0x75c0fb81f50272 0x104c2bb8599041a 0xf741fa83fd057e) (w 0x2541b0813f07b6 0x86410e803900fe 0x9541288231046e 0xcc41a8823904a6)))) (q (q (q (w 0x99c03780c50586 0x19e1968101084a 0x5241cd868f0319 0x175425781470d82) (w 0x5a4088811301ae 0x87411782ed0c22 0xa2c14382850702 0x1144162807f08d2)) (q (w 0x31403382870516 0x1094133824b00de 0x1532033c32d0202 0xbb424582a10536) (w 0x13dc2cb849a8223 0x3d408680d70baa 0x7dc1cd846b087e 0x104c207857703c2))) (q (q (w 0xa42aa823b0702 0x155408882c5058e 0x314133806705b6 0x404212824b00de) (w 0x1182014c301065a 0x105c152809f008a 0xddc1d8810302a2 0x17a42a1834307ca)) (q (w 0x4ac02c82c50432 0xc0403f86c1024e 0x10bc25b848707e6 0xcb408082c30052) (w 0xa603780c504ce 0x48c09a86b303c9 0x11ac229844d06fe 0xb1c2aa839f08ca)))))) (q (q (q (q (q (w 0xd440fd823b029e 0x1a4417382530b86 0x5cc147857d0662 0xed4217840d07e6) (w 0x92c014832d0202 0xf041a4402980de 0xe410580690b1a 0x1640be82350462)) (q (w 0x1fc08886c1043a 0x12fc24582e50602 0xc2c18284250702 0x123c1de847680cf) (w 0x129207ac07f0602 0xdc4074410d896e 0xf4c1f281d503a6 0xdec0eb842308b6))) (q (q (w 0x1a442e181fb0726 0x3d408681730cc6 0xfcc182830100fe 0xa41978067085e) (w 0x404133806f018a 0x6d42dc4029865a 0x99406a838880cf 0x1be0f4836b0b82)) (q (w 0x12fc245849d0711 0xa442aa806f09d6 0xb9c19a82850052 0x6e429d40d58666) (w 0x109423a833481d3 0xa1400f40d581aa 0x1ba00fc0c50166 0xa400f83010aaa)))) (q (q (q (w 0x109400f406f81aa 0x1b0200fc0d500de 0x7a037c07f093a 0x15fc14040b38aee) (w 0x51a06ac4d708f6 0x163c32780d501fa 0x164419a82910aaa 0x3f424240f58216)) (q (w 0x42c2c8864f01aa 0x3d4062858f0aaa 0x7e0598029003e 0x12dc273858701d1) (w 0x35603f86c08167 0x12dc037c06f090d 0x7c01486350522 0xccc1738335050a))) (q (q (w 0x121c0db864881d3 0x18d414880f589f2 0x9cc055814281fb 0x1640bc82a500c6) (w 0x1243608089092a 0x314180807f090e 0x13aa044c32d096e 0x11e424d83910aee)) (q (w 0x6e4029410d8926 0xb9c162810d00a7 0x7c044828f0662 0x1fc07480c50052) (w 0x63c3078012803f 0xb7c327847b090a 0xb1410e8591018a 0x7c03f80290216))))) (q (q (q (q (w 0x1554088401381d2 0x19c40e3857705b6 0xa441438013049a 0x1bc19982e7066a) (w 0xa1414882e7019e 0xa419a83330c6a 0xdd42a3401f8026 0xe6410c821d077e)) (q (w 0x4ac24a829b058a 0x1fc02486c1024e 0x33c1b686710916 0x1b2a037c301076a) (w 0x31403781df035a 0x4c014836d0412 0xc04029406f803e 0xda408e408989ce))) (q (q (w 0x13aa074c0490372 0x126c1c883690d02 0xb14029849308f2 0x224147833105ce) (w 0x7c03780c50b1e 0x138a00fc0130052 0x42c2c884d702b6 0x33c10482c30aaa)) (q (w 0x193c242406f876a 0x4c03780288113 0x3f419a406f803e 0x5e40b0832a81fb) (w 0x106c02486c106be 0x13dc23d836900a2 0x222028c07f092e 0x87402881b70d0e)))) (q (q (q (w 0xb9c03f82c50432 0x31407a828f0662 0xb0c00f806f01fa 0x4e0098029065a) (w 0x19ea00fc3010ce1 0x14627c84e70b0e 0x13ac001c1b90005 0xa400184e080df)) (q (w 0xb9c0e283ce8007 0x19c421280898bca 0x824275838107e6 0x18e42d440f586da) (w 0x6e428081950a86 0x139c2c380b301be 0xe4424d40fd87e6 0x8c4029849308f2))) (q (q (w 0xb9c2c7843304a2 0x3d407e826f066e 0xc1c182830b0006 0xfcc01480130612) (w 0x121c241849481fb 0xa3c14884e70166 0x6e42ee40b3850a 0x2cc07e84eb01be)) (q (w 0xc2c014800301ea 0x35423d40038026 0x12bc2cd40b3892e 0x10dc047800081ab) (w 0x184c06a403f807e 0x23e1f984250c8e 0x8c411a8015007d 0x138a00ac21d0122))))))))) (q (q (q (q (q (q (q (q (w 0x14c24984790722 0x163c00a808f0602 0xc14014810b018a 0x1bc0098003065e) (w 0xfe009830b0052 0x15cc23d86a50165 0xc1401480c50602 0x14e01f80030026)) (q (w 0x6dc06286490915 0xc2c014805309fa 0xe01f80030026 0x4e18383090865) (w 0xfcc1c080890ce1 0x13cc32f85a68053 0xc29781010996 0xc26f403f822e))) (q (q (w 0xd142ae83c880a7 0xafc0a8815d0416 0x79c1ff81cb034e 0x7b40cb838107aa) (w 0x21433a8387051a 0x4040c384a7036a 0x14bc029821d0006 0xfe08b803f0006)) (q (w 0x1114029c21d06ad 0x132c217840d0006 0xfc001852f0202 0x2262ff85d280df) (w 0xbd416b80210681 0x1ada010c06f007e 0x19cc1c684b30752 0x22426a408f85ea)))) (q (q (q (w 0xbd426882d7011e 0xb5c17a85488113 0x2ce1f986b8811f 0xd0435c84910d51) (w 0x35616b82f50942 0x198c186812f0c79 0xe54135814b0b76 0x23c0b980b301aa)) (q (w 0x8404482f505ae 0x8610d803f00de 0x1bc01084270a81 0x197c01184f48113) (w 0x138403784cd0112 0x13541ca83548047 0xf7c15c408989a2 0x8c41bd820b0692))) (q (q (w 0xde419c408f8d22 0xbd416b808f050a 0x262047c551043a 0xb5c2738085036a) (w 0x224047865f09f2 0x4dc06340b3884e 0x93c11e84630872 0x16ec330830d0cc6)) (q (w 0x2cc0b9826b072a 0x109c0018089011e 0xfc1b880210046 0x8e29c802180de) (w 0x612044c02109c5 0x10414c806902aa 0x177c256848500ae 0x82c10980c9041a))))) (q (q (q (q (w 0x190c31883df0556 0xdc416b8089010a 0x150c25784cf05ea 0x8c01f806f0042) (w 0x109c12d83408043 0x14b2011c2f507e6 0xe54329403f8006 0x8c29e854100af)) (q (w 0x8e01f82d7022e 0x9ea037c117007d 0x2642ed809d00e6 0x8c16b84f5036e) (w 0x178a011c03f0042 0xed406782f5052a 0xea410686308113 0xbd421382d70966))) (q (q (w 0x834124838a811f 0xea40398083001a 0x109c16b808f0966 0x1ce339838d05ea) (w 0x23e16481a106b1 0x16ea044c42b0111 0x10ec0b7844106fa 0xd6401380f3087a)) (q (w 0xc3410e826b0592 0x9e0f081db072a 0x108c23881570231 0x110c15f83230426) (w 0x2ce0f883b101d6 0xf8c05980570a6d 0x66429d83d707ba 0x14cc2f7862f0af6)))) (q (q (q (w 0x82406f80850372 0x8c25384df06c6 0x1a5a059c0030042 0x13ac2fe80df0372) (w 0x1a7a063c2d70b0a 0x77c2af84e70b0e 0x144013855e819f 0xb5c03980c7019e)) (q (w 0x8c05980890216 0x109c1b240238042 0xc2978547022e 0x45c29740278046) (w 0x1972028c0230006 0x71408f84f702ce 0x65c021809b01ee 0xf541f1820f047e))) (q (q (w 0x85c00286310a76 0x138c04286430372 0x12bc010805106de 0xc29782d705ea) (w 0x19d2013c0270046 0x37c32181b907c6 0xbd4010802709c6 0x8600180230a5e)) (q (w 0x8e22783db04c1 0x9e00180d10041 0xfc010800304fd 0xfcc1f285d680a3) (w 0x74c17a80228113 0x22c0378051007e 0xd1c0cd402380a2 0x72a028c409007f)))))) (q (q (q (q (q (w 0xd4c1f681b5035e 0x11c2037c4a709e6 0x39c2df80770206 0x3241a5845b0776) (w 0x169c1b3838103be 0x8c03784a70686 0x1be00181d30042 0xe341c786c90265)) (q (w 0x1bc21783f308b6 0x40401384a703a6 0xc0400180210046 0x11c2037c0270116) (w 0x6e41b1811d0086 0x1bc1b480e1004e 0xe01080230006 0x72a037c213069d))) (q (q (w 0x125a03bc203044e 0x12fc0b981b50cba 0x1dc24784b701a6 0x8342f18051038a) (w 0xf8c15682ab0426 0x1cc31883d507b6 0xd0c16b80850c86 0x39c037405185ea)) (q (w 0xc028802680df 0x1762028c0210046 0xaac103820d01fe 0x17f431883d5055a) (w 0x34c1b480e10686 0x9c16b81b9010a 0x84011800300a2 0x6c2f584ac8007)))) (q (q (q (w 0x862b583df07aa 0x714011c0c50b95 0xd6c01a8106804f 0xbac19d405186ba) (w 0xe4c1db851880e7 0x100c17e864106f6 0x1cc16b849f09b6 0xbac19e828507ea)) (q (w 0x1a44074856c80ef 0x344201825b06f6 0xed42af82a70a2a 0xbac1fa8241048a) (w 0xa1416a850f065a 0x144a04dc2d70a3a 0x77c04d85190bc6 0xb5c19e80770a3a))) (q (q (w 0x1de1fa82eb00e6 0x6d420385fb0395 0x51405480be8137 0x127c1fa84030d1a) (w 0x11fa054c3f5080e 0x30c2b68059007a 0x2a42fd81eb036e 0x34428a821d046a)) (q (w 0x13bc19e82850136 0xb5424f850f00ee 0xbac19683f505ae 0xc22b407380e6) (w 0x1ce18a807280ef 0x26e1d582230d05 0x102c20483f3085d 0x1a9c01a85e08153))))) (q (q (q (q (w 0x2ce1498174806b 0x136a063c0030a21 0x1752064c4dd0006 0x1dc25d40cf8702) (w 0x3c00580070946 0x115c32b84ba81a3 0x344005800f000e 0x2e1c6834e800f)) (q (w 0x15bc204838d08e5 0xa0c06640d18606 0x33606183e704fa 0x34e22c865708ad) (w 0x2c206ac32705a1 0xb5c34e40e1809a 0x111c03b845881d3 0x91c121823f01a6))) (q (q (w 0x2042334077800e 0x10423340d380e2 0x11c23340eb808a 0xbcc24c40438086) (w 0x3d6156862a81e7 0x3a207ec311055d 0x54401b407f80fe 0x3a602a85a30656)) (q (w 0x1e615680790575 0xca07fc3190a61 0x644036403384fa 0x1a9c01a822a80db) (w 0xc8419286a0806b 0x4ea081c2cb0203 0x41e05e80c30142 0x11f2041c0830c01)))) (q (q (q (w 0x8cc041820b057a 0x40408185070432 0xbfc01c82d30552 0x20c2c784488107) (w 0x163c04b408385a6 0x1692041c2d30106 0xfcc20e868d02c2 0x40e0a0807e8203)) (q (w 0x54a086c1df0a2d 0x4f40a941118382 0x8440054117837e 0x66a005c0e70012) (w 0x17d208cc0e503a2 0x1da08ec187036a 0x19a08ec11d02c6 0x1c408e411f87da))) (q (q (w 0x8341a4411d823e 0x1abc12e80ce823f 0x181c21a41238702 0x3242744127829a) (w 0x4ae17a85f88193 0x33206dc00701b5 0x1c30140cd8652 0x3461f980d08267)) (q (w 0x13c2059c10b0165 0x14209ac52b0cba 0x4de1e4835d02a2 0x4e621483f90625) (w 0x32a004c00900ed 0x32e1a1834d01be 0x4ee17d81d3016d 0x39c06f8215026d))))))) (q (q (q (q (q (q (w 0x1abc2ea834307d6 0xbc07f413786ce 0x185416a85db013a 0x2761518626805f) (w 0x148c07fc0030a29 0x134c00184c6827b 0x3cc17086b4827f 0xb5c21480bf0c9a)) (q (w 0xc8c25c40f3863e 0x51616b851a8283 0x12220a3c0810129 0x51c0228017004e) (w 0xacc2d6401789a6 0x4b435a84590142 0x12ec02c805b00aa 0x9e027804d00fa))) (q (q (w 0x14a432f830f024d 0xed414d86b50642 0x16cc18281e302da 0x154c20a81730a9e) (w 0x75c0f8830503f6 0x2bc02780bb0286 0x1640e284bb0156 0xdc10c82c4815f)) (q (w 0xc1430684590a52 0x2ec061865d013e 0x18c26c816702a2 0x7140e78059015e) (w 0x92057c07d0976 0x95c05b80af0326 0xf7420c402584b2 0x41c08b819b07ae)))) (q (q (q (w 0x9d421881f30186 0x12ec35a829b04e6 0x2c408b80ba820f 0x6ec01281070146) (w 0x67c26984bb012a 0x960328063065a 0x96012807d09d1 0x4b435a80e30c31)) (q (w 0x2dc22c80a10146 0x12ec0e785690162 0x15402d805909d2 0x2c40e784e880c7) (w 0x18c0228459013e 0x18e02a80590976 0xcd419b822d0025 0x4e24482e9018a))) (q (q (w 0x4c020825f08b1 0x10422c40658072 0x3cc2a940b1808a 0x177a071c1d703be) (w 0x6e4269807f0416 0x3940cd407f8a9e 0x7ec2e881c501cb 0x17c419f81d7085a)) (q (w 0x29c1068299063a 0xab40c580f50b5a 0x1fc24480b1000a 0x134c25d854f02e6) (w 0x2140a280970372 0x2c417b8078800b 0x1e60428145012e 0x741f180e50205))))) (q (q (q (q (w 0x71417b82bb016e 0x1e4244817103f6 0x6e426986a301c6 0x14d40028145010a) (w 0x141108534800b 0x8b413482dc800b 0x31419a8235066e 0x97c058848905d2)) (q (w 0x1404280970072 0x960318024803b 0x154c1f883450359 0x66c05685d1057e) (w 0x9c05780bd0186 0x1224012804b009a 0x6d404284bb0a2e 0xb4c29486a30126))) (q (q (w 0x740dc84d3000a 0x182a031c3d707aa 0x4092803b02da 0x10c41da839d08ca) (w 0x6941c9826d083e 0x3c4048808f0aaa 0xf942a28001843a 0x77c0ee81d90aa6)) (q (w 0x14a4196806303ae 0x134c00286a305a6 0x201dc01d0372 0x7740ef81d7065a) (w 0xd9c29f400183b2 0x154c2a783a100a2 0x10c423640518a8a 0xf6402883b50afa)))) (q (q (q (w 0x75c19685450962 0x1822028c1df0aa6 0x153c02a805b0742 0x1440b881730912) (w 0x151425883d900ba 0x77c06185530002 0x134c294832d03ae 0x56413880368003)) (q (w 0x4b435a845900d2 0x704051809f0222 0x13401380bd0186 0x1224012804f0096) (w 0x12ec01d80010a2e 0x1a8c04981b5010a 0x6e4269800505a6 0x9e401b4001803a))) (q (q (w 0xbbc0d186b501da 0x2e434480b508b2 0x4b419480e8806f 0x27c05086b508b2) (w 0x2bc01b80bb05c6 0x13c025804d004e 0x12ec28b8489004a 0x1a8c049832d010a)) (q (w 0x6e4269800505a6 0x92013c001003a 0xf40094025809e 0xc8c35a80250912) (w 0x9c0ef85530652 0x6e404984d30002 0x14a400280850d46 0x252000c01d05a6)))))) (q (q (q (q (q (w 0x21400b801380ca 0x1400082d30a52 0x183c0094017803a 0xb4c2948005010a) (w 0x600b8001003a 0x61c04080710409 0x6000851a800b 0x4e16a82b10acd)) (q (w 0x32200bc1810a19 0x10c200ec4db0106 0x1ec2ab402587e6 0x107c08b83ca804f) (w 0x111c18d83a5052e 0xe042f282eb05f2 0xde1f984a30bc6 0xee1a183670709))) (q (q (w 0x19a025c0030a25 0xa6432c404d87aa 0x18e001851880a3 0x1482032c0c70a3d) (w 0x7c4060404b8096 0x73c070405980b2 0x1d404f8059079a 0xf8c15a803e80b3)) (q (w 0x440068008807f 0x360de806a8013 0x4617883030011 0x72033c3290b61) (w 0x62c00e40718116 0x74c2c780b480f3 0x1ee17d80a3003a 0x13c00e858f0275)))) (q (q (q (w 0x12340208050809f 0xbec24f807d0d82 0x13c33e805b03a6 0xa7c2e3404f803a) (w 0x13e03d804e80a3 0x7202dc0d90039 0x65c00e407b8332 0x1fe0cd801c80fb)) (q (w 0x72040c19d0039 0x1d400e4083810e 0x2160dc801c80eb 0x72043c0dd0039) (w 0x61c00e408b836a 0x24e0c4801c8123 0x72050c1c90039 0x39c00e40a381be))) (q (q (w 0x2b60c9801c814f 0x72057c1d30039 0x16dc00e40b183a2 0x2de2dc801c816b) (w 0x7205cc1cf0039 0x6a400e40bb8356 0x3062f7801c817b 0x72063c5050039)) (q (w 0x191400e40c98512 0x376321801c81b3 0x7206fc5ad0039 0xd8c00e40e18cee) (w 0x39633f801c81c7 0x72073c4a90039 0x23400e40e98436 0x3ce2cb801c811b))))) (q (q (q (q (w 0x7207ac54b0039 0xf3400e4103869a 0x4460d9801c820f 0x7208bc4830039) (w 0x177400e412589da 0x4ee104801c824f 0x720a1c21f0039 0x8400e406f80de)) (q (w 0x5162bc801c8043 0x720a3c58b0039 0x32c00e400b8016 0x46608c801c8197) (w 0x7208ec11d0039 0x400e4137826e 0x526312801c8003 0x720a5c6970039))) (q (q (w 0x34c00e4005800a 0x136026801c81a7 0x7201dc03b0039 0xfc00e405980b2) (w 0x108c012841e803b 0x28403f402587ca 0x22428e403f8126 0x202044c1d703be)) (q (w 0x262049c083010a 0x13416640a180be 0x53e0598526829b 0x164a0a9c0d700f5) (w 0x556038846700f2 0x119c1e2846f0901 0x51c06b80a702af 0x5520a3c0710102)))) (q (q (q (w 0x147c0118481078a 0x1c4053810505ae 0x147a082c147038a 0x5c404c82d70cda) (w 0x55623383c50902 0x1bc04684010a51 0x1ec03c81550426 0x71408280c10296)) (q (w 0x252037c071028e 0x1bc26480e30086 0x163c06c406f80e2 0x29c03c8156811b) (w 0x714040807d01ae 0x1a5416c40c18b1e 0x30404684c881b3 0x10c0a2408d838a))) (q (q (w 0x1e40a9404381c6 0x25401c80eb021e 0x18dc02080d88183 0x3c406080d300aa) (w 0x14ac03380350a46 0x149c0eb81df0902 0x13fc0fe816702e2 0x1324046806f0402)) (q (w 0x163c1e240358086 0x14a409185e28083 0xd9c2f0852b0b7e 0x148c0b981f70a4e) (w 0x35c07680f10226 0x3ac03c807b0182 0x132404a86290072 0x34a06cc06f0086)))))))) (q (q (q (q (q (q (q (w 0xd601a80d90082 0x18420f8429029d 0xc7c0a280c30056 0x7ec09a851f03ae) (w 0xd424081710046 0x67c02184c9011a 0x3b435581448057 0x5c40fd81d7034e)) (q (w 0x57c04e8526806b 0x3b408981a702e6 0x3ac06f80b90156 0x1f406080d70072) (w 0x38404a8629009a 0x120404884a30b1e 0x132401584f1006a 0xae037808d0086))) (q (q (w 0x19201ac16b072d 0xf4c292403985ea 0x132432b84d28083 0x10ac19e4043827e) (w 0x10e02184c6809b 0x18607380b30a31 0x11fa027c003009d 0xc025804f00c2)) (q (w 0x28c04980ca809f 0x2240fd8061838a 0x4aa037c00306d2 0x10ac33785e501b6) (w 0x15d41c78132811b 0x157c28e8427063e 0x2360e2808d0a32 0x10c037813d03f6)))) (q (q (q (w 0x246001804b009e 0x14741c984270c95 0x23e0eb81df011e 0x1bc09e821d0122) (w 0x13c02180030096 0x1a402a805e80df 0x11fc08b864f00a2 0x4ec042851902ee)) (q (w 0x1bc0b3800300e6 0x146025804f0086 0x40c00d80850241 0x4f41b480cb0146) (w 0x109c28c851d0abe 0x59c0fb80510856 0x13c021800300de 0x1840fe401b8096))) (q (q (w 0x14600183690112 0x7f202ac003011d 0x4f410e8055011a 0x13c021801b00a2) (w 0x101a00dc04b0006 0x10a025c40504c6 0x5440d8404f8222 0xf2c1b680170306)) (q (w 0x112c223829d0706 0x104c20781d70726 0xb3c1f783f507ee 0x14ac1c084a30c66) (w 0x13c2028c42b006e 0x13418280510aee 0xfd42258447053a 0xdc29582fb0c66))))) (q (q (q (q (w 0xbec33740378856 0x10a01bc521006e 0xf8403e404d8242 0x156051804280a3) (w 0x17e03a807900f5 0x16cc072863b020d 0x1a6079800080c3 0x1be278800309dd)) (q (w 0x12039c3e701a9 0x1c31640058116 0x3e007805880f3 0x10a02cc17f0085) (w 0xdb4021405b80b6 0x1f61b5804280f7 0x10a044c17b0085 0x124021408d822a))) (q (q (w 0x11e02380428093 0x10a043c0870085 0x3dc021408f836e 0x24e07c80428123) (w 0x10a04ac0fb0085 0x46c0214085810a 0x27608581088087 0x182051c10b06e5)) (q (w 0x560248015050a 0x186161801b00c9 0x4b204ac09500ed 0x1b202cc0590112) (w 0x21c040406d814a 0x19429a40878106 0x4b402d804c80cb 0xe8a016c091005a)))) (q (q (q (w 0x182a048c07d0126 0x53201ec03d02e2 0x47409b4005800a 0xb402140a58702) (w 0x10e19385c4805b 0x10a023c04700ed 0x16c05a404387e6 0x1d603a80b68157)) (q (w 0x2dc07a80830129 0x1d604283e900ea 0x20e04780b10155 0x2f4041804f0095) (w 0x13e05d84ee8097 0x23c00383f30095 0x20e09884e48097 0x75c0fb850b0af9))) (q (q (w 0x492047c3f307ce 0x1240a2409580b6 0x146c1f9826f08fe 0x1262888519010a) (w 0xa2055c0070191 0x22014c42500f6 0x122058c0cd0282 0x11c02640ab8156)) (q (w 0x49401f8089005a 0x21402f807b0b1e 0x2ac28d402d80aa 0xa60148512807f) (w 0xa4062801508fd 0x143c24f807509de 0x1454024803f0a36 0x21401540158a22)))))) (q (q (q (q (q (w 0xbc11280a08053 0x1c16a80850c2a 0x12c277402f802a 0x146c28784270036) (w 0x402017c015005e 0x254083403f8256 0xc7c3098047810a 0x54017849f0852)) (q (w 0x5040338008802b 0xf9c0028692805f 0x1ca002c007062e 0x12e04d822307be) (w 0x1402026c3e50c41 0x17e1f2809107b2 0x1a0c04980b900a1 0x19e03e83a10d0a))) (q (q (w 0xf9421383af007d 0x164094403f862e 0xc7c1fd8571009a 0x4e403e83a107ca) (w 0x163c04c404d8852 0x146a02cc2d9010a 0x540248007007e 0x1740468164807f)) (q (w 0x1404020835d0292 0x163c1d6809303e2 0xc7c04283e5008e 0xfc0248015000e) (w 0xac4036812c807f 0x14403b805b0122 0x163c04280870102 0x2e42ad805e8083)))) (q (q (q (w 0x163c03382290082 0x541f2803f010a 0x13402c840d000e 0x560038015007e) (w 0xfe165821906ad 0xe4c1dc837b0151 0xeac0084041804a 0x7bc012c0250082)) (q (w 0x28c1f181188083 0x24111804b00e6 0x163c28180d1020e 0x186c0084009839a) (w 0x1fc28080b8808f 0x25c1ed83e30032 0x163c22e80770ace 0x4e009831705aa))) (q (q (w 0x12d41d981d50049 0x1a6423f81d70ab6 0xf9c003840d0046 0x14641f981730a22) (w 0x10c28d4019802a 0x8c2ad80408047 0x5cc2068019038a 0x13bc00a85190a36)) (q (w 0x13fc0e284208033 0x6416a80048047 0xfcc011400589de 0x6600a851902e6) (w 0x145407880350019 0x174434c8009025e 0xbc147808f03e2 0x642c780af01a2))))) (q (q (q (q (w 0x14003826f08fe 0x146c1f980150a32 0x4c28a40098a22 0xb5418b8007007e) (w 0x1600a80050012 0xca4007802700ed 0xb6434d848d0022 0x9bc057858f08fe)) (q (w 0x14288851b07e6 0x3628480098a32 0x143c006801b09dd 0x1628d8009000a) (w 0x272004c55900ed 0x108c33583a70062 0x361f383db07c6 0xc9c006803300e5))) (q (q (w 0x3e0228664801b 0x14193800d0185 0x3627781ef002a 0x11fc00b800f0011) (w 0x2fc058809f007a 0x1400381d708aa 0x156c00a8679002a 0x2628a800d081a)) (q (w 0x5402780530a29 0x146a004c0090a1e 0x2400280070286 0x7e41e3840a800b) (w 0x1c0964009838a 0x3e0038020801b 0x1512003c0070059 0x1bc27d4013827a)))) (q (q (q (w 0x5e32a8076802b 0x14a200cc0050a39 0x181200dc065006e 0x195c00040218446) (w 0x25c180800e8047 0x5642d8400f80e2 0x15dc08f800d060a 0x10241fa83f70b7e)) (q (w 0x1abc056800f056e 0xd9c1a1803b019e 0x434240865f0026 0xe0400d801503be) (w 0xc014802b0116 0x14aa006c0230002 0x4001800d003e 0x10bc074400d8046))) (q (q (w 0x116a007c32d081a 0x14ac1f98013815e 0xa3c348837b001e 0x72007c0030a4e) (w 0x158c1608013015e 0x19401c80dd05ae 0xc014800d001e 0x36011800100e2)) (q (w 0x21402a81270001 0x147432f8514801f 0x2941c986528027 0x4e006851d0026) (w 0x4009800d09dd 0x143c0068005001e 0x11c0044013801a 0xa3c1a183eb03fe))))))) (q (q (q (q (w 0xe4c2f381730d32 0x167c208851901da 0x1421781df001a 0x4c000800d065a) (w 0x29c00b4009801e 0x1fc1e883db064a 0x2a42c184050022 0xdec2c780af018e)) (q (w 0x242a8828f0d22 0x341968005085e 0x143c00780130002 0x2600684ef001a) (w 0x77c32f81ad01fd 0x146c32f80ff06ce 0x147400684ef001a 0x240068005000e))) (q (q (w 0xa3c041806a800f 0x68c077865d03c6 0x77c28d806302e6 0x13bc28e830b001a) (w 0x140048007001e 0x39c0004005801a 0x146400680050a22 0x2c03c4007801a)) (q (w 0xb541a1831901fa 0x2616a802107d6 0x2e002800d0a21 0x3400380570a29) (w 0x1e000800b0012 0x1400680610a35 0x34003850e800b 0x13bc0068019000a)))) (w 0x144c002c069001a 0x1429040078046 0xc0004007800e 0x28513000e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2644703 : (runProg 5 (evenMask 217) (s2644703,get4 s2644703 0) p2644703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h33 h36 h44 h52 h53 h58 h59 h60 h64 h75 h76 h78 h79 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2644703 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z3204,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u76 Z499 76),(R u101 Z1999 101),Z3908,(R u76 Z499 76)⟩,⟨Z980,(R u78 Z2374 78),Z4084,Z980⟩,⟨Z1224,Z2790,Z1224,Z1224⟩⟩,⟨⟨(R u65 Z70 65),Z1785,Z3262,(R u65 Z70 65)⟩,⟨(R u79 (R u78 Z647 78) 79),Z2053,Z3997,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1041,(R u79 Z2421 79),(R Z4125 u50 50),Z1041⟩,⟨Z1358,Z2837,Z1358,Z1358⟩⟩,⟨⟨(R u76 Z172 76),(R u101 Z1891 101),Z3517,(R u76 Z172 76)⟩,⟨(R (R u79 Z774 79) u80 80),(R Z2169 u122 122),(R Z4017 u26 26),(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1108 85),(R Z2487 u80 80),(R Z4147 u50 50),(R u85 Z1108 85)⟩,⟨(R u85 Z1487 85),Z2902,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1938 101),Z3811,(R Z349 u69 69)⟩,⟨Z925,(R u101 Z2311 101),(R (R Z4042 u26 26) u50 50),Z925⟩,⟨(R u85 Z1170 85),Z2644,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u32 Z1562 32),(R u121 Z2943 121),(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 (R u65 Z1704 65) 101),(R Z3209 u122 122),(R u65 Z23 65)⟩,⟨(R u78 Z503 78),(R u36 Z2017 36),(R Z3916 u62 62),(R u78 Z503 78)⟩,⟨Z985,Z2387,Z4096,Z985⟩,⟨(R u121 Z1268 121),Z2794,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z103 1),Z1811,Z3298,(R u1 Z103 1)⟩,⟨(R u79 Z660 79),(R u121 Z2093 121),(R Z4001 u50 50),(R u79 Z660 79)⟩,⟨(R u85 Z1064 85),(R u79 Z2428 79),(R Z4131 u62 62),(R u85 Z1064 85)⟩,⟨Z1389,Z2842,Z1389,Z1389⟩⟩,⟨⟨(R u76 Z184 76),(R u101 (R Z1904 u69 69) 101),Z3525,(R u76 Z184 76)⟩,⟨Z830,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z4024,Z830⟩,⟨Z1129,(R Z2588 u122 122),Z4155,Z1129⟩,⟨(R u78 Z1532 78),Z2908,(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩,⟨⟨(R Z404 u80 80),(R u37 Z1969 37),Z3824,(R Z404 u80 80)⟩,⟨Z930,(R (R (R Z2354 u14 14) u42 42) u62 62),(R (R Z4048 u26 26) u62 62),Z930⟩,⟨(R u32 Z1187 32),Z2677,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u79 Z1595 79),(R u121 Z3038 121),(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1757,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u65 Z32 65)⟩,⟨Z532,(R u36 Z2029 36),(R Z3983 u26 26),Z532⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2409,(R Z4115 u42 42),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1280 121),Z2802,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R Z3316 u96 96) u124 124),(R u65 Z126 65)⟩,⟨(R (R u78 Z718 78) u80 80),(R u121 Z2106 121),Z4006,(R (R u78 Z718 78) u80 80)⟩,⟨(R u21 Z1078 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4136,(R u21 Z1078 21)⟩,⟨(R Z1393 u75 75),Z2852,(R Z1393 u75 75),(R Z1393 u75 75)⟩⟩,⟨⟨(R u78 Z290 78),(R u37 Z1910 37),Z3661,(R u78 Z290 78)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2222 u75 75),Z4030,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1156 85),(R Z2593 u122 122),Z4164,(R u85 Z1156 85)⟩,⟨Z1544,(R u121 Z2935 121),Z1544,Z1544⟩⟩,⟨⟨(R u76 Z488 76),(R u101 Z1985 101),Z3868,(R u76 Z488 76)⟩,⟨Z945,(R u78 Z2365 78),Z4055,Z945⟩,⟨(R u32 Z1199 32),(R (R Z2698 u100 100) u124 124),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u79 Z1599 79),(R Z3050 u124 124),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1765,Z3258,(R u65 Z64 65)⟩,⟨(R (R u76 (R Z614 u75 75) 76) u80 80),Z2046,Z3990,(R (R u76 (R Z614 u75 75) 76) u80 80)⟩,⟨Z1036,(R u79 Z2415 79),(R Z4120 u42 42),Z1036⟩,⟨(R Z1338 u122 122),Z2814,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨Z141,(R u37 Z1873 37),Z3475,Z141⟩,⟨(R u79 Z766 79),(R Z2164 u122 122),(R Z4013 u62 62),(R u79 Z766 79)⟩,⟨(R Z1102 u150 150),(R Z2483 u80 80),(R Z4141 u50 50),(R Z1102 u150 150)⟩,⟨(R u76 Z1434 76),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u76 Z1434 76),(R u76 Z1434 76)⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z1933 101),Z3670,(R u79 Z334 79)⟩,⟨Z920,(R (R Z2270 u100 100) u124 124),(R Z4037 u26 26),Z920⟩,⟨(R u85 Z1166 85),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u32 Z1554 32),(R u121 Z2939 121),(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩,⟨⟨Z495,(R u101 Z1995 101),(R Z3901 u26 26),Z495⟩,⟨Z969,Z2369,Z4061,Z969⟩,⟨Z1214,(R u101 (R u85 Z2746 85) 101),Z1214,Z1214⟩,⟨(R u32 Z1620 32),(R u121 Z3143 121),(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 (R u65 Z1692 65) 101),(R Z3205 u122 122),(R u65 Z19 65)⟩,⟨(R u76 Z500 76),(R u101 Z2000 101),(R Z3910 u50 50),(R u76 Z500 76)⟩,⟨Z981,(R u78 Z2375 78),Z4086,Z981⟩,⟨(R Z1229 u96 96),Z2791,(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨(R u65 Z71 65),Z1808,Z3263,(R u65 Z71 65)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2057,Z3998,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u21 Z1046 21),(R u79 Z2424 79),Z4126,(R u21 Z1046 21)⟩,⟨(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2839,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u76 Z175 76),(R u101 Z1894 101),Z3519,(R u76 Z175 76)⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z2170,Z4018,(R (R u79 (R Z775 u75 75) 79) u80 80)⟩,⟨(R u85 Z1110 85),(R u121 Z2516 121),Z4150,(R u85 Z1110 85)⟩,⟨Z1496,Z2905,Z1496,Z1496⟩⟩,⟨⟨(R Z400 u80 80),(R u101 Z1939 101),Z3816,(R Z400 u80 80)⟩,⟨Z926,(R u101 Z2317 101),(R Z4043 u26 26),Z926⟩,⟨(R u85 Z1171 85),Z2645,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1566,(R u121 Z2944 121),Z1566,Z1566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1712,(R Z3210 u122 122),(R u65 Z26 65)⟩,⟨(R u78 Z504 78),(R u36 Z2022 36),Z3917,(R u78 Z504 78)⟩,⟨Z989,Z2388,(R Z4100 u62 62),Z989⟩,⟨(R u121 Z1271 121),Z2795,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1813 u100 100),Z3304,(R u65 Z115 65)⟩,⟨(R u78 Z705 78),(R u121 Z2096 121),(R Z4002 u50 50),(R u78 Z705 78)⟩,⟨(R u85 Z1066 85),Z2429,Z4132,(R u85 Z1066 85)⟩,⟨(R Z1390 u75 75),Z2849,(R Z1390 u75 75),(R Z1390 u75 75)⟩⟩,⟨⟨(R u78 Z284 78),Z1905,Z3598,(R u78 Z284 78)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2218 u75 75),Z4025,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1131 21),(R Z2589 u122 122),(R Z4159 u62 62),(R u21 Z1131 21)⟩,⟨Z1533,Z2909,Z1533,Z1533⟩⟩,⟨⟨(R Z405 u80 80),(R u37 Z1971 37),Z3825,(R Z405 u80 80)⟩,⟨Z932,Z2358,(R Z4049 u26 26),Z932⟩,⟨Z1189,Z2680,Z1189,Z1189⟩,⟨(R u79 Z1596 79),(R u121 Z3039 121),(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1758,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R u65 Z34 65) u69 69)⟩,⟨(R u76 Z611 76),(R u36 Z2030 36),(R Z3984 u26 26),(R u76 Z611 76)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2411,(R (R Z4116 u42 42) u50 50),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1325,Z2806,Z1325,Z1325⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3319,(R u65 Z127 65)⟩,⟨(R (R u78 Z719 78) u80 80),(R u121 Z2109 121),Z4008,(R (R u78 Z719 78) u80 80)⟩,⟨(R u21 Z1081 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4137,(R u21 Z1081 21)⟩,⟨Z1422,Z2855,Z1422,Z1422⟩⟩,⟨⟨(R Z296 u69 69),(R u37 Z1913 37),Z3663,(R Z296 u69 69)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u76 Z2253 76),(R Z4032 u62 62),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1157 85),Z2594,(R Z4167 u62 62),(R u85 Z1157 85)⟩,⟨(R u78 Z1545 78),(R u121 Z2936 121),(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨(R u76 Z489 76),(R u101 Z1986 101),Z3898,(R u76 Z489 76)⟩,⟨Z957,Z2366,Z4056,Z957⟩,⟨(R u32 Z1200 32),(R (R Z2699 u100 100) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z1601 u96 96),(R u121 Z3132 121),(R Z1601 u96 96),(R Z1601 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u36 Z1770 36),Z3259,(R u65 Z65 65)⟩,⟨(R u76 (R Z615 u75 75) 76),Z2047,Z3992,(R u76 (R Z615 u75 75) 76)⟩,⟨Z1037,Z2416,(R (R Z4122 u42 42) u62 62),Z1037⟩,⟨(R Z1339 u122 122),(R Z2829 u53 53),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u36 Z157 36),(R u37 Z1879 37),Z3500,(R u36 Z157 36)⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R Z2166 u122 122),(R Z4014 u62 62),(R (R u79 (R Z771 u75 75) 79) u80 80)⟩,⟨(R u85 Z1103 85),(R Z2484 u80 80),(R Z4143 u50 50),(R u85 Z1103 85)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1934 101),Z3742,(R u79 Z335 79)⟩,⟨Z922,Z2276,(R (R Z4039 u26 26) u42 42),Z922⟩,⟨(R u85 Z1167 85),Z2641,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u32 Z1557 32),(R u121 Z2940 121),(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R u101 Z1996 101),Z3902,(R u78 (R u76 Z496 76) 78)⟩,⟨Z970,(R u78 Z2371 78),(R Z4063 u62 62),Z970⟩,⟨Z1215,Z2753,Z1215,Z1215⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u121 Z3144 121),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 (R u65 Z1698 65) 101),(R Z3206 u122 122),(R u65 Z21 65)⟩,⟨(R u76 Z501 76),Z2011,Z3911,(R u76 Z501 76)⟩,⟨Z982,Z2382,(R Z4088 u50 50),Z982⟩,⟨(R Z1230 u96 96),Z2792,(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨Z87,Z1809,Z3292,Z87⟩,⟨(R u78 Z650 78),(R Z2058 u100 100),Z3999,(R u78 Z650 78)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u79 Z2426 79),Z4128,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩,⟨(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2840,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u76 Z178 76),(R u101 Z1895 101),Z3521,(R u76 Z178 76)⟩,⟨(R u32 Z797 32),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z4021,(R u32 Z797 32)⟩,⟨(R u85 Z1111 85),Z2583,(R Z4152 u62 62),(R u85 Z1111 85)⟩,⟨Z1500,Z2906,Z1500,Z1500⟩⟩,⟨⟨(R Z401 u80 80),(R u101 Z1940 101),Z3820,(R Z401 u80 80)⟩,⟨Z927,Z2325,(R Z4045 u26 26),Z927⟩,⟨Z1180,Z2646,Z1180,Z1180⟩,⟨(R Z1579 u15 15),(R u121 Z3036 121),(R Z1579 u15 15),(R Z1579 u15 15)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1755,Z3211,(R u65 Z27 65)⟩,⟨Z505,Z2025,Z3981,Z505⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2394,Z4102,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1274 121),Z2796,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1814 u100 100),(R (R Z3312 u96 96) u124 124),(R u65 Z117 65)⟩,⟨(R u78 Z706 78),(R u121 Z2100 121),Z4003,(R u78 Z706 78)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2435,(R Z4133 u50 50),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1391 u75 75),Z2850,(R Z1391 u75 75),(R Z1391 u75 75)⟩⟩,⟨⟨(R u78 Z287 78),(R u37 Z1907 37),Z3612,(R u78 Z287 78)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2219 u75 75),(R Z4026 u50 50),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1133 21),(R Z2591 u122 122),Z4161,(R u21 Z1133 21)⟩,⟨(R u78 Z1536 78),Z2910,(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩,⟨⟨(R Z455 u75 75),(R u37 Z1972 37),Z3854,(R Z455 u75 75)⟩,⟨Z936,Z2361,Z4052,Z936⟩,⟨(R u32 Z1193 32),Z2686,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1597,(R u121 Z3040 121),Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1760 u100 100),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z39 1)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u80 80),Z2031,Z3985,(R (R u76 (R Z612 u75 75) 76) u80 80)⟩,⟨Z1028,(R u79 Z2412 79),(R Z4117 u42 42),Z1028⟩,⟨(R Z1336 u122 122),Z2811,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3328,(R u65 Z130 65)⟩,⟨(R (R u78 Z720 78) u80 80),Z2152,Z4009,(R (R u78 Z720 78) u80 80)⟩,⟨(R u21 Z1083 21),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4139 u62 62),(R u21 Z1083 21)⟩,⟨(R u76 Z1423 76),Z2859,(R u76 Z1423 76),(R u76 Z1423 76)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1914 37),Z3666,(R u79 Z331 79)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u76 Z2256 76),Z4033,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1158 85),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u78 Z1546 78),(R u121 Z2937 121),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨(R u78 Z491 78),(R u101 Z1987 101),Z3899,(R u78 Z491 78)⟩,⟨Z962,Z2367,(R Z4057 u50 50),Z962⟩,⟨Z1201,(R u101 (R u85 Z2736 85) 101),Z1201,Z1201⟩,⟨(R u32 Z1609 32),(R u121 Z3137 121),(R u32 Z1609 32),(R u32 Z1609 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u36 Z1773 36),Z3260,(R u65 Z67 65)⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),Z2051,(R Z3995 u42 42),(R (R u76 (R Z616 u75 75) 76) u80 80)⟩,⟨Z1039,(R u79 Z2417 79),(R Z4123 u42 42),Z1039⟩,⟨(R Z1340 u122 122),(R Z2830 u53 53),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R u36 Z160 36),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3501,(R u36 Z160 36)⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R Z2167 u122 122),Z4015,(R (R u79 (R Z772 u75 75) 79) u80 80)⟩,⟨(R u85 Z1104 85),(R Z2485 u80 80),(R Z4144 u50 50),(R u85 Z1104 85)⟩,⟨(R u21 Z1449 21),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u79 Z343 79),(R u101 Z1936 101),Z3746,(R u79 Z343 79)⟩,⟨Z923,(R u37 Z2278 37),(R Z4040 u26 26),Z923⟩,⟨(R u85 Z1168 85),Z2642,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u32 Z1558 32),(R u121 Z2941 121),(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R u101 Z1997 101),Z3905,(R u78 (R u76 Z497 76) 78)⟩,⟨Z971,Z2372,Z4064,Z971⟩,⟨Z1218,Z2769,Z1218,Z1218⟩,⟨(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z3188,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 (R u65 Z1703 65) 101),(R Z3207 u122 122),(R u65 Z22 65)⟩,⟨(R u78 Z502 78),(R u36 Z2016 36),Z3914,(R u78 Z502 78)⟩,⟨Z983,Z2383,Z4090,Z983⟩,⟨(R u121 Z1265 121),Z2793,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z102 1),Z1810,Z3293,(R u1 Z102 1)⟩,⟨(R u79 Z657 79),(R Z2060 u100 100),Z4000,(R u79 Z657 79)⟩,⟨(R u85 Z1060 85),(R u79 Z2427 79),Z4129,(R u85 Z1060 85)⟩,⟨(R Z1388 u75 75),Z2841,(R Z1388 u75 75),(R Z1388 u75 75)⟩⟩,⟨⟨(R u76 Z181 76),(R u101 Z1898 101),Z3524,(R u76 Z181 76)⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R Z4023 u42 42),(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨(R u85 Z1112 85),Z2586,Z4153,(R u85 Z1112 85)⟩,⟨(R (R (R Z1525 u14 14) u26 26) u62 62),Z2907,(R (R (R Z1525 u14 14) u26 26) u62 62),(R (R (R Z1525 u14 14) u26 26) u62 62)⟩⟩,⟨⟨(R Z403 u80 80),(R u101 Z1941 101),Z3823,(R Z403 u80 80)⟩,⟨Z929,Z2329,(R Z4046 u26 26),Z929⟩,⟨Z1182,Z2674,Z1182,Z1182⟩,⟨(R u79 Z1591 79),(R u121 Z3037 121),(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1756,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z31 65)⟩,⟨Z528,(R u36 Z2028 36),Z3982,Z528⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2399,(R Z4114 u42 42),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1277 121),Z2797,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z118 65),(R u36 Z1825 36),(R (R Z3315 u96 96) u124 124),(R u65 Z118 65)⟩,⟨(R u78 Z717 78),(R u121 Z2102 121),Z4004,(R u78 Z717 78)⟩,⟨Z1076,Z2444,Z4134,Z1076⟩,⟨(R Z1392 u75 75),Z2851,(R Z1392 u75 75),(R Z1392 u75 75)⟩⟩,⟨⟨(R u78 Z288 78),(R u37 Z1908 37),Z3613,(R u78 Z288 78)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2221 u75 75),Z4027,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1144 21),(R Z2592 u122 122),(R Z4163 u62 62),(R u21 Z1144 21)⟩,⟨(R u78 Z1543 78),Z2911,(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z1983 u167 167),Z3866,(R u78 (R u76 Z486 76) 78)⟩,⟨Z941,(R u78 Z2362 78),(R Z4054 u42 42),Z941⟩,⟨(R u32 Z1197 32),(R (R Z2694 u100 100) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u79 Z1598 79),(R u121 Z3041 121),(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1761 u100 100),Z3247,(R u65 Z63 65)⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z2045,Z3986,(R (R u76 (R Z613 u75 75) 76) u80 80)⟩,⟨Z1035,Z2414,(R Z4119 u42 42),Z1035⟩,⟨(R Z1337 u122 122),Z2813,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R Z139 u75 75),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3352,(R Z139 u75 75)⟩,⟨(R (R u78 Z723 78) u80 80),Z2154,Z4010,(R (R u78 Z723 78) u80 80)⟩,⟨(R u21 Z1085 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4140,(R u21 Z1085 21)⟩,⟨(R u76 Z1428 76),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u76 Z1428 76),(R u76 Z1428 76)⟩⟩,⟨⟨Z333,(R u101 Z1932 101),Z3668,Z333⟩,⟨Z883,(R u76 Z2262 76),(R Z4034 u26 26),Z883⟩,⟨(R u85 Z1159 85),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1553,(R u121 Z2938 121),Z1553,Z1553⟩⟩,⟨⟨(R u78 Z492 78),(R u101 Z1988 101),Z3900,(R u78 Z492 78)⟩,⟨Z968,(R u78 Z2368 78),Z4058,Z968⟩,⟨(R u32 Z1202 32),(R u101 (R u85 Z2742 85) 101),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u32 Z1614 32),(R u121 Z3138 121),(R u32 Z1614 32),(R u32 Z1614 32)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u36 Z1774 36),Z3261,(R u65 Z68 65)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2052,(R Z3996 u42 42),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1040,(R u79 Z2418 79),Z4124,Z1040⟩,⟨Z1341,(R Z2832 u53 53),Z1341,Z1341⟩⟩,⟨⟨(R Z162 u12 12),(R u101 Z1890 101),Z3506,(R Z162 u12 12)⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R Z2168 u122 122),Z4016,(R (R u79 (R Z773 u75 75) 79) u80 80)⟩,⟨(R u85 Z1107 85),(R Z2486 u80 80),(R (R Z4146 u50 50) u62 62),(R u85 Z1107 85)⟩,⟨(R u85 Z1475 85),Z2893,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u79 Z346 79),(R u101 Z1937 101),Z3756,(R u79 Z346 79)⟩,⟨Z924,(R u101 Z2304 101),(R Z4041 u26 26),Z924⟩,⟨(R u85 Z1169 85),Z2643,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u32 Z1560 32),(R u121 Z2942 121),(R u32 Z1560 32),(R u32 Z1560 32)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R u101 Z1998 101),(R Z3907 u42 42),(R u78 (R u76 Z498 76) 78)⟩,⟨Z972,(R u78 Z2373 78),(R Z4082 u42 42),Z972⟩,⟨Z1221,(R (R (R Z2778 u50 50) u53 53) u62 62),Z1221,Z1221⟩,⟨(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z3200,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2644703 ok2644703)

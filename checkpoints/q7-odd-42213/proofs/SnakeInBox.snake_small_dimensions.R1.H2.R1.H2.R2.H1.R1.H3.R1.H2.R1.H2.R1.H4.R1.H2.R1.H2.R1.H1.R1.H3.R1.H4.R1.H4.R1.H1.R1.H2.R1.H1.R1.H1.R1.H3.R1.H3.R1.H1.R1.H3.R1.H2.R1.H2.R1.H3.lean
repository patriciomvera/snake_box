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
private def s2743594 : Store4 := (node (node (node (node (node (lf 57349) (lf 1482805) (lf 69825364451415) (lf 3227925)) (node (lf 1243022085866012676) (lf 4228259873) (lf 132506789404841) (lf 3260781)) (node (lf 125906229469349) (lf 14027432133) (lf 132507192074417) (lf 139650057355316)) (node (lf 7315267629) (lf 51132995510293) (lf 17114833147) (lf 7315267629))) (node (node (lf 13221568645) (lf 34638307680295) (lf 53332555735073) (lf 3326245)) (node (lf 14564139145) (lf 6778560517) (lf 68726792429645) (lf 98965710602256)) (node (lf 56628540137479) (lf 7449862223) (lf 1007715) (lf 1925315)) (node (lf 7449485359) (lf 5839142982) (lf 141304224653501) (lf 7449485359))) (node (node (lf 9740061023700435124228) (lf 12550824091) (lf 1876069) (lf 3277119)) (node (lf 1564827) (lf 56630687948871) (lf 9298226494919463764140) (lf 1597603)) (node (lf 97318121824421) (lf 53331750412305) (lf 2056419) (lf 16107044950)) (node (lf 62125695688745) (lf 68725987057755) (lf 69826371108926) (lf 62125695688745))) (node (node (lf 113261375783055) (lf 16980091061) (lf 1892455) (lf 3178845)) (node (lf 1859747) (lf 1695949) (lf 140203907735727) (lf 125355600674856)) (node (lf 385069) (lf 132506252353681) (lf 7852433461) (lf 138553901154406)) (node (lf 97318390276241) (lf 139103322218709) (lf 141304157569248) (lf 97318390276241)))) (node (node (node (lf 1597573) (lf 522450545680990244) (lf 12913288357382577635406) (lf 3326235)) (node (lf 1482901) (lf 4161142816) (lf 131957033582760) (lf 3244399)) (node (lf 125905692565637) (lf 15906480325) (lf 141303419314353) (lf 15033172022)) (node (lf 12685025453) (lf 522468140014665748) (lf 17114816699) (lf 12685025453))) (node (node (lf 13221666949) (lf 4161200166) (lf 53332488618016) (lf 3309863)) (node (lf 1532059) (lf 11953940565911115702276) (lf 13429788191944442740780) (lf 9664380944)) (node (lf 127005338443943) (lf 14966989007) (lf 811059) (lf 14227783764)) (node (lf 11879702695) (lf 1794139) (lf 9445872513900345131196) (lf 11879702695))) (node (node (lf 92368641532036) (lf 8389107771) (lf 59930162274341) (lf 3227973)) (node (lf 1826959) (lf 5436399685) (lf 62129856897071) (lf 15302156388)) (node (lf 128105521160359) (lf 53331750395921) (lf 1859763) (lf 126458870415456)) (node (lf 3288703017) (lf 68725987057741) (lf 9445881521099734106302) (lf 3288703017))) (node (node (lf 792713258540826760) (lf 4228341815) (lf 60480052543526) (lf 3342685)) (node (lf 29139809902597) (lf 1695939) (lf 131407143362735) (lf 138549740404776)) (node (lf 1433773) (lf 1080987069898670224) (lf 16443547861) (lf 17047576702)) (node (lf 1080961229026328744) (lf 16980386013) (lf 3227907) (lf 1080961229026328744)))) (node (node (node (lf 2483101701) (lf 101716973740197) (lf 15101321423) (lf 3277089)) (node (lf 14295670933) (lf 1728707) (lf 1925347) (lf 3252619)) (node (lf 1368103) (lf 8707854109071898083468) (lf 8892402629997261095088) (lf 16107044918)) (node (lf 15906218149) (lf 8117540287063797563540) (lf 68727731888189) (lf 15906218149))) (node (node (lf 4764803079) (lf 4094124083) (lf 1153045214564942040) (lf 3244331)) (node (lf 14832607381) (lf 954875284410613892) (lf 139104396091597) (lf 15771762704)) (node (lf 26940786663461) (lf 16040714439) (lf 2056437) (lf 15772319828)) (node (lf 12819226791) (lf 6376087635) (lf 9445872510601273245884) (lf 12819226791))) (node (node (lf 13758505101) (lf 8389107757) (lf 522476937181429796) (lf 3162443)) (node (lf 158336117121040) (lf 5369282628) (lf 69826438291503) (lf 16912769148)) (node (lf 101716705222793) (lf 62128917192721) (lf 958565) (lf 139653010145376)) (node (lf 62125695672337) (lf 12839492372788973043788) (lf 9408965512754617893054) (lf 62125695672337))) (node (node (lf 936845489248256136) (lf 8523341871) (lf 9076870068535266394310) (lf 3318163)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 62129856946225) (lf 116560312827956)) (node (lf 1532079) (lf 6107603027) (lf 17047675110) (lf 1532079)) (node (lf 3959857203) (lf 16980353229) (lf 3326211) (lf 3959857203)))) (node (node (node (lf 4630814725) (lf 9002857885867424759956) (lf 1843297) (lf 3195173)) (node (lf 117110136283269) (lf 6778626117) (lf 62129722662989) (lf 3309947)) (node (lf 30239321546759) (lf 7449747535) (lf 1007733) (lf 1597526)) (node (lf 8707709976289488437388) (lf 9003002018649834291348) (lf 563017031416119356) (lf 8707709976289488437388))) (node (node (lf 2751537159) (lf 4501284810151336230938) (lf 1859683) (lf 3227955)) (node (lf 120958896783508) (lf 6912860231) (lf 139104127590573) (lf 11275624488)) (node (lf 26391030841380) (lf 1712209) (lf 2056439) (lf 15033172054)) (node (lf 16040452239) (lf 14967070875) (lf 69826438225983) (lf 16040452239))) (node (node (lf 918828891648401540) (lf 139100906021045) (lf 8707908163813707907236) (lf 3293515)) (node (lf 811043) (lf 647245) (lf 140203907735783) (lf 13087604776)) (node (lf 8560081976655523119240) (lf 132505178595473) (lf 8389566549) (lf 138553766936676)) (node (lf 7583703057) (lf 139103053766869) (lf 141304224686305) (lf 7583703057))) (node (node (lf 369322658980069395) (lf 17114325179) (lf 9076870068535266164902) (lf 3309923)) (node (lf 99517413531813) (lf 7315529805) (lf 62129789829168) (lf 126455917625396)) (node (lf 1053944579064430754) (lf 14698586323) (lf 8389615675) (lf 1053944579064430754)) (node (lf 3959840787) (lf 69825498701915) (lf 3227913) (lf 3959840787))))) (node (node (node (node (lf 155655) (lf 29140480991253) (lf 69825364418639) (lf 3277077)) (node (lf 1243039678052057092) (lf 4094042145) (lf 132506789388457) (lf 3309933)) (node (lf 125905424130181) (lf 14832771277) (lf 141303419363537) (lf 1597494)) (node (lf 4094009381) (lf 522468140014780484) (lf 16980599003) (lf 4094009381))) (node (node (lf 11074117765) (lf 34088551858214) (lf 53332622934096) (lf 3211559)) (node (lf 118759605043336) (lf 55531042086981) (lf 68726792429613) (lf 9664118800)) (node (lf 88858040197222780681601030) (lf 7449731087) (lf 1007699) (lf 16107724912)) (node (lf 4228243495) (lf 6308945990) (lf 141304224522429) (lf 4228243495))) (node (node (lf 9731907717) (lf 9224227824150620029082) (lf 59930162520133) (lf 3326271)) (node (lf 1826971) (lf 56630687883271) (lf 1957999) (lf 14228414548)) (node (lf 101716168335525) (lf 6510223437) (lf 2056403) (lf 16912449622)) (node (lf 3288719377) (lf 68725718605909) (lf 141304358887615) (lf 3288719377))) (node (node (lf 1187857) (lf 16980091053) (lf 56631493189671) (lf 3244381)) (node (lf 1351717) (lf 1679555) (lf 132507191861423) (lf 126455112319016)) (node (lf 483373) (lf 1080987069898670284) (lf 16980549861) (lf 139653412798566)) (node (lf 132503030833321) (lf 15101305045) (lf 3162371) (lf 132503030833321)))) (node (node (node (lf 13020446852) (lf 522450545680990228) (lf 140202833862875) (lf 3178785)) (node (lf 1745045) (lf 4026925088) (lf 131957033566376) (lf 3285391)) (node (lf 125906229436549) (lf 13758931085) (lf 132506789224625) (lf 15301640246)) (node (lf 15906250925) (lf 117112149942421) (lf 2072701) (lf 15906250925))) (node (node (lf 13221798021) (lf 12416622761) (lf 141302345490649) (lf 3326247)) (node (lf 1794203) (lf 125908377247941) (lf 139104396091621) (lf 123154966773776)) (node (lf 95668787273890) (lf 16040730831) (lf 679987) (lf 123159530176596)) (node (lf 12819243183) (lf 6376104027) (lf 9445872513900345000124) (lf 12819243183))) (node (node (lf 9731940485) (lf 68723570860085) (lf 522476937181675588) (lf 3293509)) (node (lf 1827007) (lf 4765294601) (lf 69826572574799) (lf 15436374118)) (node (lf 128104984289445) (lf 7584096337) (lf 1728691) (lf 15772418144)) (node (lf 62125695672361) (lf 68725718556749) (lf 9445881521099733975230) (lf 62125695672361))) (node (node (lf 936828446616682632) (lf 8523341883) (lf 56631426072614) (lf 3211615)) (node (lf 55528894308389) (lf 1794255) (lf 140203773255855) (lf 139649252048936)) (node (lf 1417379) (lf 1080987069898653840) (lf 16443547829) (lf 138554572243056)) (node (lf 1080961229026328720) (lf 139103053717709) (lf 3252619) (lf 1080961229026328720)))) (node (node (node (lf 4630585349) (lf 103916265447589) (lf 17114603743) (lf 3293473)) (node (lf 12147925125) (lf 1859779) (lf 2056427) (lf 3187075)) (node (lf 30239724216359) (lf 1695823) (lf 9445818464107209818288) (lf 16912449590)) (node (lf 12684992653) (lf 9003002018649834406036) (lf 68727329366109) (lf 12684992653))) (node (node (lf 4765048839) (lf 8254890043) (lf 1153045214564942032) (lf 3260715)) (node (lf 14832607373) (lf 1026932878448541828) (lf 139104396091565) (lf 131951059927056)) (node (lf 22542605918217) (lf 14966972559) (lf 2007267) (lf 131955623329876)) (node (lf 11745419407) (lf 8255168603) (lf 2089087) (lf 11745419407))) (node (node (lf 112711552868493) (lf 68723570810925) (lf 130307497435301) (lf 3195211)) (node (lf 303139) (lf 4698177544) (lf 13503521126143398363182) (lf 17046986878)) (node (lf 128105521225897) (lf 101553901350691461298487312) (lf 958549) (lf 126459138850916)) (node (lf 3288670225) (lf 123709890978005) (lf 141304359002353) (lf 3288670225))) (node (node (lf 936845489248239752) (lf 69823216705591) (lf 9076870068535266394278) (lf 3342687)) (node (lf 88253503491431971867082756) (lf 1679437) (lf 62129856716849) (lf 12080300084)) (node (lf 1925295) (lf 5704933395) (lf 2056315) (lf 1925295)) (node (lf 3557187603) (lf 9298167940976811344076) (lf 3350935) (lf 3557187603)))) (node (node (node (lf 9463472261) (lf 9002839869819446395028) (lf 53332690051153) (lf 3227941)) (node (lf 1515657) (lf 5167947781) (lf 62129722662957) (lf 3342715)) (node (lf 56628540153895) (lf 6375989319) (lf 958563) (lf 15033983072)) (node (lf 1433647) (lf 52232641470535) (lf 563017031415988284) (lf 1433647))) (node (node (lf 1140924421) (lf 12819341499) (lf 6913040483) (lf 3277107)) (node (lf 120958896783500) (lf 5302181895) (lf 139104127393965) (lf 12080930868)) (node (lf 22542538801160) (lf 6510223439) (lf 2023651) (lf 15301640278)) (node (lf 8781505959783715618958) (lf 9224371956933029675162) (lf 69827176546398) (lf 8781505959783715618958))) (node (node (lf 11745239183) (lf 16980091067) (lf 9003056068993060733092) (lf 3342667)) (node (lf 1351843) (lf 745549) (lf 132507192058063) (lf 116559507521576)) (node (lf 8560118005452542083208) (lf 132506252353741) (lf 8389566517) (lf 139653278580836)) (node (lf 97318524493969) (lf 14832853205) (lf 141304291885296) (lf 97318524493969))) (node (node (lf 1220629) (lf 17114325167) (lf 9076870067985174806694) (lf 3342691)) (node (lf 95119098552453) (lf 6241755205) (lf 62129789599792) (lf 15772057652)) (node (lf 1417261) (lf 119860996235458) (lf 8523833435) (lf 1417261)) (node (lf 92484965266054652776169490) (lf 53332690001999) (lf 3293449) (lf 92484965266054652776169490))))) (node (node (node (node (lf 1161947396767268868) (lf 33538661720085) (lf 12913153249393756520526) (lf 3293461)) (node (lf 10182981059645083369476) (lf 4161241136) (lf 131957033582820) (lf 3342701)) (node (lf 99517413499013) (lf 15906513101) (lf 141303419347153) (lf 14227767350)) (node (lf 7315234853) (lf 522468140014780436) (lf 16980598971) (lf 7315234853))) (node (node (lf 13221601413) (lf 4161200178) (lf 53332622934048) (lf 3227943)) (node (lf 155037179535378) (lf 46734412128261) (lf 13429734148748914294828) (lf 13087408144)) (node (lf 88859811084653856798556166) (lf 4058707078566841466894) (lf 1007667) (lf 16913031292)) (node (lf 7449468967) (lf 15101272277) (lf 139104127525053) (lf 7449468967))) (node (node (lf 11342520453) (lf 1548349) (lf 59930162520101) (lf 3350935)) (node (lf 14966546575) (lf 12027736550504854511622) (lf 69826572574823) (lf 1335382)) (node (lf 101716705222823) (lf 7583965261) (lf 2056371) (lf 17046683734)) (node (lf 7583703087) (lf 53332555767885) (lf 141304358756543) (lf 7583703087))) (node (node (lf 44532435656713) (lf 1135011022429913260) (lf 61029808136231) (lf 3277149)) (node (lf 29140078370853) (lf 1794253) (lf 140203773452495) (lf 15771959336)) (node (lf 483375) (lf 1008921229322190992) (lf 16980549845) (lf 16108052592)) (node (lf 132503030833297) (lf 139103322218701) (lf 3187075) (lf 132503030833297)))) (node (node (node (lf 1089541) (lf 522446697188851732) (lf 15101321435) (lf 3211553)) (node (lf 12147925125) (lf 1614019) (lf 1941739) (lf 3309935)) (node (lf 6641602578041397330052) (lf 15906611405) (lf 9445818464107210014928) (lf 15435874358)) (node (lf 12684992677) (lf 121510599237829) (lf 68727732019293) (lf 12684992677))) (node (node (lf 7231862348606289805445) (lf 12416614568) (lf 9445746397716005191888) (lf 3162411)) (node (lf 12684845197) (lf 117111747289221) (lf 132507057823949) (lf 125353990062096)) (node (lf 126455515504802) (lf 14027448463) (lf 549502932790951986) (lf 125358553464916)) (node (lf 11879702671) (lf 6241869907) (lf 9445872513899808129212) (lf 11879702671))) (node (node (lf 112709673787525) (lf 4094074925) (lf 522476937181675556) (lf 3342661)) (node (lf 122058542629006) (lf 5436399625) (lf 69826572574767) (lf 1925283)) (node (lf 101716168319113) (lf 6510223377) (lf 9224480056518695862450) (lf 131956428636256)) (node (lf 3288702993) (lf 12839366271999406669900) (lf 9445881521099197104318) (lf 3288702993))) (node (node (lf 7674638247921714299016) (lf 4228309039) (lf 60480052314150) (lf 3277151)) (node (lf 55528088969221) (lf 1925327) (lf 1974385) (lf 12080037940)) (node (lf 1532077) (lf 1728595) (lf 16443416757) (lf 139654083887216)) (node (lf 1466419) (lf 14832804045) (lf 3260675) (lf 1466419)))) (node (node (node (lf 2483200005) (lf 6936804533563976614036) (lf 17114587355) (lf 3326241)) (node (lf 14295408773) (lf 1613893) (lf 1941613) (lf 3219847)) (node (lf 25841275035655) (lf 5436465223) (lf 9445818464106941382832) (lf 17046683702)) (node (lf 15906349229) (lf 9002984002601856041108) (lf 68726792364093) (lf 15906349229))) (node (node (lf 1122313) (lf 4228341787) (lf 1153045214564909264) (lf 3309867)) (node (lf 103364428988556) (lf 1630279) (lf 132507057627309) (lf 138548129792016)) (node (lf 26940786663433) (lf 16040714383) (lf 2007251) (lf 138552693194836)) (node (lf 16040452263) (lf 14967087323) (lf 69827243663455) (lf 16040452263))) (node (node (lf 11610988677) (lf 11658900734477227950124) (lf 9003074085041039229124) (lf 3244363)) (node (lf 319523) (lf 5369282568) (lf 13503584177088541343790) (lf 98967321215016)) (node (lf 128104984289417) (lf 132506252353743) (lf 958517) (lf 15772450916)) (node (lf 7583703081) (lf 139103322218715) (lf 141304359002337) (lf 7583703081))) (node (node (lf 3422724115) (lf 69823216672815) (lf 8781695141208057757862) (lf 3162467)) (node (lf 88255274378863047984037892) (lf 5436448837) (lf 62129722499121) (lf 123157382692916)) (node (lf 1532067) (lf 6107619411) (lf 8523849851) (lf 1532067)) (node (lf 3959873587) (lf 1826911) (lf 3178761) (lf 3959873587)))) (node (node (node (lf 10000343173) (lf 9002857884217955877012) (lf 53332690051105) (lf 3260709)) (node (lf 1777801) (lf 6778691653) (lf 68727060930637) (lf 10939924496)) (node (lf 56627600613383) (lf 7449731143) (lf 958547) (lf 15302418532)) (node (lf 3288719399) (lf 51682885648454) (lf 563017030879117372) (lf 3288719399))) (node (node (lf 2751537157) (lf 12685107355) (lf 1594330349893869602) (lf 3178813)) (node (lf 120958896734348) (lf 6912925767) (lf 8855504637150434525356) (lf 442403)) (node (lf 26391030841352) (lf 7583965263) (lf 2023635) (lf 15435874390)) (node (lf 1450033) (lf 1810525) (lf 69827176546366) (lf 1450033))) (node (node (lf 13892722831) (lf 12685058221) (lf 9003074083391570215076) (lf 3178833)) (node (lf 1368227) (lf 745551) (lf 132507192058031) (lf 11274993704)) (node (lf 8560118009301034123400) (lf 123709085556881) (lf 7852564565) (lf 15772467302)) (node (lf 132503030849705) (lf 16980353243) (lf 141304291885280) (lf 132503030849705))) (node (node (lf 46732801122323) (lf 4228358193) (lf 132506789404901) (lf 3178861)) (node (lf 125905692598437) (lf 7315497029) (lf 62129655382064) (lf 131953475846196)) (node (lf 3288703013) (lf 1744981) (lf 8523833403) (lf 3288703013)) (node (lf 12550840499) (lf 69825498701911) (lf 3178773) (lf 12550840499))))) (node (node (node (node (lf 1335429) (lf 270245118056103956) (lf 12913288357932669026382) (lf 3326229)) (node (lf 1220741) (lf 4161241120) (lf 128108541542568) (lf 3211631)) (node (lf 125906229502117) (lf 14832738501) (lf 141303419314385) (lf 704566)) (node (lf 7315365933) (lf 522464291522641940) (lf 17114816731) (lf 7315365933))) (node (node (lf 11074183301) (lf 3691397158) (lf 53332622835744) (lf 3260711)) (node (lf 155037179789339) (lf 55531042021381) (lf 13429788193594314162220) (lf 116557896908816)) (node (lf 88859811120685952352403462) (lf 14027448519) (lf 811091) (lf 17047249022)) (node (lf 7449600047) (lf 15034163412) (lf 9445872513900345131228) (lf 7449600047))) (node (node (lf 11342585993) (lf 4094124085) (lf 55531981545509) (lf 3178821)) (node (lf 14966841499) (lf 13826056386) (lf 62129856897103) (lf 15033720928)) (node (lf 128104984289447) (lf 62128917192781) (lf 1859795) (lf 125359358771296)) (node (lf 62125695688721) (lf 68725987057749) (lf 9445881521099734106334) (lf 62125695688721))) (node (node (lf 44533509398537) (lf 1564735) (lf 60480052543558) (lf 3293533)) (node (lf 55528357437477) (lf 1925325) (lf 140203773452463) (lf 131952670539816)) (node (lf 1342104577880981538) (lf 1080978823360118928) (lf 16980549813) (lf 16913358972)) (node (lf 132503030800529) (lf 15101305037) (lf 3195139) (lf 132503030800529)))) (node (node (node (lf 1409359877) (lf 522450545680875540) (lf 140202833862863) (lf 3244321)) (node (lf 14295408773) (lf 1630403) (lf 1958123) (lf 3342703)) (node (lf 8412490009117514285188) (lf 15906480269) (lf 9445818464107210014896) (lf 1925174)) (node (lf 11611185293) (lf 9003002018649834406084) (lf 68727732019261) (lf 11611185293))) (node (node (lf 2617319431) (lf 4228358203) (lf 1013431976714764496) (lf 3195179)) (node (lf 14832607387) (lf 125908377182341) (lf 132507057823917) (lf 126453501706256)) (node (lf 1384489) (lf 14966972615) (lf 2023669) (lf 126458065109076)) (node (lf 16040468655) (lf 8255152219) (lf 9335178535360133824700) (lf 16040468655))) (node (node (lf 11611021453) (lf 8389107765) (lf 522473088689405988) (lf 3211591)) (node (lf 6509830161) (lf 5436383241) (lf 69826438291535) (lf 16107462768)) (node (lf 128105521160357) (lf 7583965201) (lf 1024117) (lf 138553498501216)) (node (lf 7583703085) (lf 12839492374438441861196) (lf 9445881518900173848766) (lf 7583703085))) (node (node (lf 936845489248256140) (lf 8523341879) (lf 135805726957799) (lf 3293535)) (node (lf 55528894341157) (lf 1794243) (lf 62129856946257) (lf 13087703092)) (node (lf 1925293) (lf 5839167571) (lf 17114783975) (lf 139654889193596)) (node (lf 3691421747) (lf 16980353237) (lf 3293443) (lf 3691421747)))) (node (node (node (lf 4630683653) (lf 9002857885867424759972) (lf 17114587343) (lf 3178789)) (node (lf 14295670933) (lf 5704884293) (lf 68727060930661) (lf 3277179)) (node (lf 56628003282983) (lf 6376005711) (lf 9445818463007429755056) (lf 14228676692)) (node (lf 15906218125) (lf 9003002017000365523092) (lf 563017031416119388) (lf 15906218125))) (node (node (lf 1140924423) (lf 8254906427) (lf 1153045214430691536) (lf 3326251)) (node (lf 120956615032972) (lf 5839118407) (lf 139104127590605) (lf 139647641436176)) (node (lf 26940786647049) (lf 8781650092566125265038) (lf 2007219) (lf 139652204838996)) (node (lf 16040583343) (lf 14832853147) (lf 69827243532351) (lf 16040583343))) (node (node (lf 13758472325) (lf 12685107381) (lf 9003074085041039229092) (lf 3260747)) (node (lf 417827) (lf 5369266184) (lf 13503584176538181550126) (lf 11274731560)) (node (lf 6789194545579406164104) (lf 123709085573265) (lf 8389566565) (lf 131956697071716)) (node (lf 62125695639569) (lf 15101305051) (lf 141304358904033) (lf 62125695639569))) (node (node (lf 5570207763) (lf 11732696719070832541742) (lf 9076843046387410583718) (lf 3228003)) (node (lf 88255274414894044026257412) (lf 6241787981) (lf 62129789829200) (lf 125356405981236)) (node (lf 1925307) (lf 5839151123) (lf 8389615707) (lf 1925307)) (node (lf 3691405331) (lf 53332690034775) (lf 3211529) (lf 3691405331)))) (node (node (node (lf 11074084997) (lf 9002857885867424645268) (lf 53332689952801) (lf 3309861)) (node (lf 1777849) (lf 5704818693) (lf 68727060930605) (lf 92368640737296)) (node (lf 56628540203047) (lf 5302181903) (lf 958515) (lf 15436636262)) (node (lf 4228259887) (lf 6308946002) (lf 563013732344234044) (lf 4228259887))) (node (node (lf 2751602697) (lf 12819325083) (lf 15504023779) (lf 3326269)) (node (lf 1269903) (lf 5839052807) (lf 9298240007368015970476) (lf 1335350)) (node (lf 26391030824968) (lf 62128917192783) (lf 2023603) (lf 1925206)) (node (lf 3288719401) (lf 53332555817045) (lf 69827176415294) (lf 3288719401))) (node (node (lf 13892968591) (lf 139100905971885) (lf 9003074085041038983332) (lf 3211601)) (node (lf 1466531) (lf 181425459019852) (lf 140203907735759) (lf 123156577386536)) (node (lf 8560118009301034107016) (lf 132505178579089) (lf 7852564533) (lf 131956831289446)) (node (lf 132503030849681) (lf 123709890928845) (lf 141304291786976) (lf 132503030849681))) (node (node (lf 46732801122309) (lf 4228358177) (lf 128108608659625) (lf 3195245)) (node (lf 99517145063557) (lf 7315628109) (lf 132507192107217) (lf 138550545711156)) (node (lf 4094042157) (lf 51132995624981) (lf 13946306041455445753914) (lf 4094042157)) (node (lf 102266662445218) (lf 69825498701903) (lf 3195157) (lf 102266662445218))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x87a3b8c2bd0739 0x97410ac2150a6e 0x85210fc093020a 0x16fa3b9c09301fe) (w 0xdbc1cf47758aea 0x165c29183828eef 0x1dee29185be8ef3 0x16b23bec30b00b1)) (q (w 0x89a2d6c5b10a62 0x1dfe23585b18a52 0x117a3c0c2bd0745 0x88a22cc4590a66) (w 0x3d40b382750226 0x17942f586170c62 0x117e00285e30bd2 0x16f23c1c1b900c1))) (q (q (w 0xa41594785898a 0x169c1c783930956 0x1e1e1bc85650b06 0x16fc3c4c5250449) (w 0x1e36295839e8f17 0xe461cc85350721 0x169c1ccc5430725 0x7bc112478f8aca)) (q (w 0x15942c085a68f23 0x1e561b783848f27 0x189a3cbc5750b35 0x12ac39646278d16) (w 0x119a3ccc7330e6a 0x2441c9479b8876 0x1e7e27081ba8f3b 0x1a023d0c6950ca5)))) (q (q (q (w 0xe9436f46818d16 0x16042d547a38db6 0x1e9e13d81788f4b 0x16ea3d4c527089d) (w 0x7bc10647ab8aea 0x1ebe29185ba8f5b 0x154c1c447b1873a 0x1ece2ba85bc8713)) (q (w 0x1e723dac5810b51 0x1d540bc47b78ada 0x1ee606d80f90202 0x1e923ddc26f0b7d) (w 0x14fc10c47bd8baa 0x1eb62aa87ac8f7f 0x16ba3e0c011001e 0x12542d747c3861e))) (q (q (w 0x147c10347c5877a 0x2443824207841e 0x12ac2d6420f8dda 0x1f2608882228f8f) (w 0x1cda3e5c5650de1 0x1f2a3e6c7010122 0x24439947cb8ace 0x19c432c47cf8dfa)) (q (w 0x1f460b382df0c6a 0xc7e18f83230f61 0xc8e0b385f30c6d 0x113a31bc36f070d) (w 0x159c2d547b18a52 0x8ac37947d384c2 0x22c37847d58dba 0x15941c947d78112))))) (q (q (q (q (w 0x8ac36b47d987de 0x12c42d647db8dda 0x16043e947dd87e2 0x98410c47df87de) (w 0x1f8e2a583968fc3 0x56a3f2c43b089d 0x16b23f3c0db01ba 0x154c31b47e9892a)) (q (w 0x1fae2bd85be8c6f 0x59a3f6c52b070d 0x104c21a46358c6a 0x1fc61f487d28fdf) (w 0x1fce21d84c508cd 0x2a3fac77b073d 0x2a38cc6c50e32 0x81a38bc7170d86))) (q (q (w 0x9bc11147f781d6 0x1fee04380a28ff3 0x1ff616f87a10d0d 0x38c09c47ff89a6) (w 0x200e14a82d09003 0x20163fc85250f75 0x16042e3480787fa 0x202e34885e89013)) (q (w 0x12fa406c0050c62 0x64622a845b0322 0xe5a407c25f02f1 0x86c10a854b0b46) (w 0x204e1de83969023 0x195212cc259101d 0x202e16f80051016 0x822407c4950b31)))) (q (q (q (w 0x1484226481583de 0x20661fe839c902f 0x115a40dc0cf0851 0x7bc111481d896e) (w 0x96c1318178903f 0x17c62f985f09043 0xe0c2f9c5270895 0x209607581389047)) (q (w 0x165a413c36f0739 0x9bc40f48298aea 0x20b6075844e9057 0x20be38584970e21) (w 0xbc2418c34b0851 0x14542878327096a 0x62c28644b5851e 0x1434260818b8a2a))) (q (q (w 0x20d62c481789067 0x166241bc24f0515 0x13c42cc4839893e 0x20f61a884269077) (w 0x10a241fc29d0705 0x17a400248418672 0x15642cd45e98bd6 0x210e14e86f68bd7)) (q (w 0x1a3a2f5c24f0bd5 0xa7438548458646 0x212617e8596908f 0x59a425c12902f1) (w 0xd34214480d901a 0x213e292820a909b 0x17ae2ac85eb049e 0x88a318c63102cd)))))) (q (q (q (q (q (w 0x148422548518a52 0x195632a82de90a7 0x215612e825702f1 0xe0c42bc5230b35) (w 0x216e14e82d090b3 0xeea42ec5450439 0x161c20a83bb8156 0x21860ea882490bf)) (q (w 0x2f2062c0c500d1 0x7b410e48638096 0x219e25c845690cb 0xe0a434c5250b7d) (w 0x178c002486b878a 0x124c41a45e38bca 0x20d620a85d08bcb 0x116a436c2950705))) (q (q (w 0x16042e448019002 0x134c135884490df 0x21162dd85bf034e 0x89a438c1ef044d) (w 0xabc22d48738a56 0x21de29583a090eb 0x155c43cc4970b2d 0x21f6292859a90f7)) (q (w 0xe4243fc1e500dd 0xff43754881855e 0x9e42e848838dba 0x1c40288362910b) (w 0x10c035488780d2 0x222e1f783929113 0x1662446c0ab0171 0x19aa447c49f04a6)))) (q (q (q (w 0x10243d0c2df0f42 0x224e02588889123 0x221244ac23d04c9 0x6cc03048858b12) (w 0x225e0e9828a80c3 0x83444cc5290899 0x1454182850e9137 0x227e2938466913b)) (q (w 0x17c06648a18742 0x229602d80709147 0x2f2453c4c50b75 0x139c0bc48a9809e) (w 0x22b620985ca9157 0x85a457c43b08d1 0x5b60b681fd021e 0x1f42458c0e30429))) (q (q (w 0x11aa459c4cf09a2 0x7c10d48b58a4e 0x119a45bc08d0146 0x12542d448b98a42) (w 0xdbc42183869177 0x22f61aa84349087 0x11ea45fc4970b31 0x125c22848c1856a)) (q (w 0x231604482149187 0xfc463c34f05ad 0x16ac2a282189193 0xe0c1c383bd00f6) (w 0x10ec15e846a9197 0x233e2a78796919b 0x233a468c8b50741 0xfa42d548d3877a))))) (q (q (q (q (w 0x90e054824291ab 0x85246bc295089d 0x22c200ec01d003e 0x2a405c48b180f6) (w 0xaf445a839c91b3 0x153c2a9873491b7 0x237e0d8812a91bb 0x1d9a470c4ab0b51)) (q (w 0x131439748e38b52 0xaf43a048e58e66 0x23a615e83a091cf 0x1222475c0910729) (w 0x15042e448ed88f6 0x85a477c56f08f6 0x11da478c5330a92 0xa5416b48f38ade))) (q (q (w 0x14cc2a4821a91eb 0x17c62f8800491ef 0xb5a47cc56f08e5 0xd3c27e48fb807e) (w 0x23fe15e846c91fb 0x24062b5810b0435 0x240e13384c30b91 0x1742482c4c509f1)) (q (w 0xd8403949078986 0x242e01180bc9213 0xe4a486c43b08d5 0xfd4218490f87c2) (w 0x244e01083949223 0x173c2e584e10bc9 0x89413385ca922b 0x245248bc5250ae6)))) (q (q (q (w 0x15bc26c88850f4e 0x169c2a0845c8f4f 0x5e413c85ca922b 0x14e42e749198bca) (w 0xa743ac45cd8b9a 0x8c0c7810e8b9f 0xcd619a87829237 0x237a3bec0250ef9)) (q (w 0x36c48d478381ba 0xb1e14782c691bf 0xac21bdc29106f5 0xa3415942b1851a) (w 0x4ae06e812a8567 0x12f2096c0dd0259 0x123425f44bd891a 0x130624684c0897f))) (q (q (w 0x432087c0db021d 0x9040ff410d81b6 0x48e06a812283ff 0x492093c0d5024d) (w 0x35c0fd412581aa 0x3ce06980f283f7 0x3da07ac0d301e9 0x158c40e40f781a6)) (q (w 0x20762b188668483 0x23aa433c56910e9 0x157c41648758ada 0x23ae2b18914905b) (w 0x12d2408c5671021 0x5d40b644b582de 0x5d6177878682db 0x232a18fc403063d))))))) (q (q (q (q (q (q (w 0x34c22f47878ace 0x117e2f7800481a7 0x122f3c5e70009 0x18b40b340058bda) (w 0x17be31781668bdb 0x7ea0b3c63302cd 0x18ec0fd462d8c72 0x18be32882de83f7)) (q (w 0xb7a319c65305bd 0x196416f46398cae 0xb7e32d82de8c77 0x10f2328c6770879) (w 0x19e421e46538cf6 0x10f633a843c8caf 0x15fa32cc6970afd 0x1a642bf465b8d36))) (q (q (w 0x17b634985ec8aff 0x10f2317c6930c5d 0x1a542ff443d8d26 0x186634a86188bff) (w 0x179a33ac6950cfd 0x1a542f745e78d2a 0x18ce34a86328bdf 0x18022fcc6910bf1)) (q (w 0x1a4430d46018d22 0x189634886248c37 0x18b2324c6910c91 0x1a44328462d8d22) (w 0x1876345861c8ca3 0x59a002c68b0009 0x1a2c31c41678d16 0x17ee33885fa8c73)))) (q (q (q (w 0x184a302c6710c09 0x19c432546138ce2 0x199e33886668c97 0x117a337c6710cdd) (w 0x19c431d445f8ce2 0x190e32286428c77 0x1822310c6450c41 0x191431546098c8a)) (q (w 0x181e32286068c57 0x185231fc6450c7d 0x1c8400546158c8a 0xba6174800a8c8b) (w 0x2a148c2910015 0xa3c005428d851a 0xa4e149800a851f 0x2a171c2e30015))) (q (q (w 0x1b6400542ef85de 0x19de38e800a8ce3 0x2a33cc7250015 0x1c8c005467b8e4e) (w 0x1a2e381800a8cff 0x2a348c71f0015 0x1bbc00546938e36 0x2e352800a8d2b)) (q (w 0xbc234bc6c105e1 0x1b3434b40098012 0x1916366864485e3 0xa4a0ffc0df03fd) (w 0x364329429381c2 0x195e06c86568ca7 0x194221ec0d90879 0x1ae433840d981b2))))) (q (q (q (q (w 0x19c636486768ca3 0x19ea33bc6d10cf1 0x1b3c33f46798da6 0x19fe35f868a8cf7) (w 0x1a4a345c6cb0d21 0x1aec34a46918d8e 0x2e34e800a8d27 0x8320bac2e502e9)) (q (w 0x3ac44d46958a52 0x167c24a845c8d2f 0xe541de85470d33 0x114234dc5690722) (w 0x1ec4104469d81d6 0x7c440646a581d6 0x82c07486c183e6 0x157c35246d9840e))) (q (q (w 0x1bbe2ad88be8d4b 0x16aa381c557117d 0x82a38dc4bd032a 0x125c47e471d83de) (w 0x1544396471f83b2 0xaf437c47218aa6 0xddc15f85e88e47 0x1d6a392c39f0746)) (q (w 0x7641444727853a 0x226e07f821a8f63 0x10b238dc71b0b4d 0xe42216c40f06aa) (w 0x155437b48bf851a 0xa5422548cb8aa2 0x3ac2af8208922b 0x247614a83969237)))) (q (q (q (w 0x1bbe37785251235 0x5b40fe8027042d 0x247e46f80bc82db 0x155c22685210b2d) (w 0xdcc1b8880a9243 0x248e1a582d69017 0x113a492c3470851 0x1ec293821501c6)) (q (w 0x249e2ae83890706 0x2032494c7ed0415 0x172a495c117023a 0x18f412a492d8b02) (w 0x5b410c463d8bda 0xfe43f5416d83fa 0xcfc1a382de8fd7 0x24c624c84f6925f))) (q (q (w 0x13f2499c11b115d 0x90a3e2c4290f8a 0x754145493583fa 0x24e61df82de926f) (w 0x24ee31d86830951 0xe0a49ec1f70449 0xef43f4493f877e 0x250e29582249283)) (q (w 0x24924a2c5850b55 0x19841e84925878a 0x25261d589478c5e 0xc2410e802b0565) (w 0x25361f785ae9297 0x1e724a7c11b08d5 0x16aa4a8c56707de 0x4641134953861a)))))) (q (q (q (q (q (w 0x1da4004867892ab 0x256624a84f692af 0x204a4adc04f00d1 0x125c225481380f6) (w 0x257e2ba870292bb 0x258624b83c71241 0x130c4b1c34b09f5 0x259e1e3883092cb)) (q (w 0xaca4b4c07b0725 0x25b6185896b804a 0x15b404b80bd072e 0x25c60fa852c92df) (w 0x25ba4b9c5790b35 0x2f446f821d0a96 0x132408b846892eb 0x67c0d085bc92ef))) (q (q (w 0x18bc33e84a692f3 0x25f6071813a92f7 0x19724bfc01708a1 0x604253465d8c5e) (w 0x219607188649303 0x8a24c1c52908d5 0x88a4c2c19f033a 0x10ec2964987833e)) (q (w 0x262e0bf859e9313 0x263625082a31045 0x165a4c7c24912e5 0x264625082f510a6) (w 0x264e0d0819d115d 0x15444cac43b0899 0xe24151880a932f 0xc842334999870a)))) (q (q (q (w 0x99c111499b8636 0x267e26c8514933b 0x25fa4d0c43b0895 0xbfc228497f81da) (w 0x15142d549a385f6 0xc8c34249a5843a 0x15f42df49a79302 0x112a4d5c26b1353)) (q (w 0x159c4d249ad85fe 0x26be2b68734934b 0x169a4d8c2611349 0x128c22849b3892a) (w 0x109c18c85ba936b 0x5fc2cc49b787fe 0x9ac14349b98946 0x1634222852c9377))) (q (q (w 0x26f64298598888b 0xa324dfc33b05a9 0x205c4dc49c18056 0x5409d49c38946) (w 0x271e0048670938b 0x17824c5c1811315 0x27262e585d109b2 0x4f24d7c567135d)) (q (w 0xcec21349cb8222 0x273e04b8396939b 0x11424e0c0db1381 0xbe441149d181c6) (w 0x1a2426949d385ea 0x275e1ff85be93ab 0x20224ecc57d0b79 0x136423d49db89be))))) (q (q (q (q (w 0x97c25987b493bb 0xd6403749df8ace 0x174c3d249e180ba 0x1de24f1c5670f4b) (w 0x12924f2c2f505f2 0x134a4f3c63b0d06 0x125428b49e98d1e 0x2036128880c93d7)) (q (w 0x166a4f6c3c70849 0x24541cb49ef8aee 0x26ee12489ba922b 0x27c60df81c90c69) (w 0x277a4f9c2710511 0xfbc3a149df8ba6 0x1cfc004871893eb 0x25d24fcc41713ef))) (q (q (w 0x190413b49fb812e 0x27fe2a085d093fb 0xe0a500c9ab0fa1 0x16142d74a0386e2) (w 0x281e15082d2940b 0x10ec499831d08d5 0x12c0374a098236 0xe5418382b29417)) (q (w 0xd640354a0d8726 0x16142d44a0f80ba 0x96425985a89423 0x45409e4a1382f2) (w 0x285600482b2822b 0x285e1c98395060e 0x28662e3854108e1 0x24fa204c3ab0811)))) (q (q (q (w 0x135c27c493f86e2 0x287624b84fc9437 0xd8a50fc3310ba1 0xd242144a21864e) (w 0x288e1a684268693 0x289624985c70ed1 0x289e06f80db042d 0x86a512c48f1449)) (q (w 0xf1c3894a298a8a 0x249c12288589457 0x28b62bb8596924f 0x1e2a517c2510515) (w 0x6d4095478b84de 0x4e2518c47708e2 0x22ea519c0e30236 0x137c41948bb848a))) (q (q (w 0x28de02880bc946b 0x1e4a448c3c11121 0x1ba51cc4b107d6 0x1722037c1df00b6) (w 0x86251dc4e104f6 0x135a51ec09710aa 0xc6c2134a3f8236 0x89a520c33b05a2)) (q (w 0xa2206ac0d501ae 0x128422540d79326 0xaca521c5570532 0x266c2134a458612) (w 0x29263258682948f 0x88a4c6c5571319 0x89a525c26d023e 0xc542334a4d8242)))))))) (q (q (q (q (q (q (q (w 0x291e5238a4f8632 0x249a528c68709a9 0x73414549278aae 0x29560c280f294a7) (w 0xb1a52bc24f0b31 0x22410c4a59865e 0x297624b84f894b7 0x23f252fc5d90b4d)) (q (w 0xdec2a64a6183b2 0x298e1f0839086f7 0x249a532c4ab0b4d 0x125c4de4927853a) (w 0x26f62ab89bc94cf 0x29ae14e8a69892e 0x299a536c29d05a5 0x112a533c55f049e))) (q (q (w 0xd2c2134a6f892a 0x29ce02180a294e3 0x119a53ac35109f9 0x22ba53bc4c70572) (w 0xaf41684a79823e 0x23ba53ec29514f7 0x23dc22d48ef94b2 0x2a06027807294ff)) (q (w 0xe5a541c4b90b5d 0x15b410c4a8586f2 0x2a262618884950f 0x2a2e257810708ad) (w 0x108a546c3c7119d 0x157441f4a8f8696 0x2a4e21f84569523 0xcec54ac60705bd)))) (q (q (q (w 0x16c0d48068952f 0xd2c27e4a998256 0x2a760c2897a9537 0x257218fc31f0649) (w 0x17cc1c343258aae 0x257614e83888be7 0x1092061c0c3016d 0x2a861e08a9f87ee)) (q (w 0x2a8e128898b0515 0xec61d583b10709 0x14b2377c24f0ddd 0xa41c94aa58aea) (w 0x1143fd4aa7871e 0xe5c4e082148ff7 0x20ee41d85bc9383 0x1eda554c4e10b99))) (q (q (w 0xd842194aab874a 0x852557c5d9155b 0x171a558c22b0202 0x25c2559c56f09b2) (w 0x77c0344ab58466 0x2ae60a08472956f 0x2aee26f840f0b99 0x11ea55ec5d70fdd)) (q (w 0x114c1cb4abf89ca 0x2b0e15783969583 0x1732562c4130b99 0x2532563c4df082e) (w 0x16043f8494d8aca 0x243e2b2890e9593 0x1442565c5811475 0x74c1444acd89ba))))) (q (q (q (q (w 0x2b462ba87ba959f 0x112a569c3df0721 0xff45684ad58b1e 0x7bc2ad820a95af) (w 0x38c03d869a95b3 0x82a56dc2090416 0x4441144add80f6 0x1594045888a95bf)) (q (w 0x29962b18a649117 0x10ca570c4c50f65 0x12ac5084ae38826 0x2b960d585129423) (w 0x116a573c197097d 0xf8c1c94ae9887e 0x23862b188e095d7 0x1732576c26f0509))) (q (q (w 0x169a577c3290656 0xc141c78af18a86 0x20e2579c5650602 0x9bc112483984a2) (w 0x13ea57bc1ef15eb 0x12fa57cc1d9069e 0x75427d4afb832a 0x2bfe127820895fb)) (q (w 0xd7c580c05100e5 0x2c1613087c69607 0x2c1e2c0826111c1 0x2c2628b832b0a1d) (w 0x1162565c5d31595 0x138c2874b0b81c6 0x2c36097848689c7 0xe0a587c4df0a29)))) (q (q (q (w 0x33c3d84b11878e 0x16bc24a84fc9627 0x2c5e1338284962b 0x169a58cc3390865) (w 0x158c2c084ab0ba6 0xf842b2838e9637 0xf842ea8792963b 0x2442b6821a963f)) (q (w 0x2c8e1de85ae9643 0x4324edc40f13b5 0xd5451a4b25831e 0x89a51ac5d705c2) (w 0x2438b4b278f1a 0x9e449a4b298e62 0x5e42f28855126b 0x1c5a595c1e503be))) (q (q (w 0x7f410b4b2d810e 0x7742874b2f8202 0x2cc62d6882109ba 0x2cce09481dd02b9) (w 0x11c259ac36f0741 0xb1c23a4b378ade 0xbfc1d582de9673 0x13642b784789677)) (q (w 0x9cc13a87d0967b 0x2d06015810c967f 0x28160bc88211409 0x2d0e03e807f0be1) (w 0x22b25a2c3c710b1 0x150c29e8b478baa 0x2d2e3c682249693 0x169c0ca823b02f1)))))) (q (q (q (q (q (w 0x2433d4b4d8b56 0x17c459d4b4f8eca 0x166c1058599002a 0x6c0ab4b518412) (w 0x1b04105401b8046 0x186c4aa80f48d83 0x2d4e31a863108be 0x167a5aac3b30cb5)) (q (w 0x2d5e1298209030a 0x2d660b4817104c9 0x2d6e11380330741 0x2d7613783fd0fe9) (w 0x23a25afc63b0afd 0xad41d14b6186de 0x15b404c889a96c7 0x2d961fa839e9137))) (q (q (w 0x2c8c1c14b678ba2 0x154c3ca4b2386de 0x2da63d7839e8f2b 0x1af25b5c54b0435) (w 0x15bc43740d581aa 0x9142d746bd89b2 0x13f414583bd092a 0xd440678b6d8852)) (q (w 0xbf41684b6f83b2 0x2dce1fa85cc96e3 0xc241584b758986 0x15d41fe85ba96ef) (w 0x2dee252859896f3 0x2df623a83271671 0xb1a5bfc7fd09a9 0x13da198c4730662)))) (q (q (q (w 0xef44364b818986 0x1fa612287e890db 0x2e0e265840316d1 0x2e1618781970979) (w 0x9145c3c3ef0b55 0x2e2e2a183969713 0x2e225c3c581170d 0x104c2184b8d8aca)) (q (w 0x2e460ed88a4971f 0xca421b4b93808e 0x2e5e17b83d0972b 0x26dc18a85231031) (w 0x2e6617b84fc936f 0x9144a04b9b85fe 0x2e7601582b09283 0x2f41c8856912d9))) (q (q (w 0xbf416b496d8726 0x2b9e1878ae6973f 0x10b235ec5d30d79 0xc0c579442d8bae) (w 0x28462b18a1095e7 0x2cca583c5d3160d 0x15ac5974b338902 0x5d61ec8174965f)) (q (w 0x26e234ec55f0d39 0xf2c4c649b98aae 0x28d61768a34931b 0x22fa494c5611251) (w 0x156442c48bf8122 0x208e2ae88229743 0x28f24e9c55d13a5 0x147442b4a3d8ada))))) (q (q (q (q (w 0x27062b689c090af 0x284a34bc55f0d2d 0x155c4c84a138ace 0x27962ac89e49323) (w 0x11124e1c17d1385 0x15bc4e444458b26 0x27262408b308b27 0xda61b582e106d1)) (q (w 0xdae23a853b08f1 0x274a23ac5550e39 0xbdc4c8447985ee 0x26461e589e48e3b) (w 0x1eb24e1c5571385 0x24e41c149d381d6 0xcec01c880b1686 0x1fc16882d30686))) (q (q (w 0xf1416f493981aa 0x10ec41649e5877e 0x2e8e1f48b049663 0x16b44d285431581) (w 0x25c13083ef0b56 0xe5c0158a449583 0x1f4c4d285ad0a86 0x15941f7809704c2)) (q (w 0x2a444a0869c974b 0x2e1405e4ba78d4a 0x82a5d4c5ad170b 0x46c4384bab8aaa) (w 0x264e4c98138975b 0x8325d7c6530a59 0x17544044bb181e2 0x2ab62eb8aac9767)))) (q (q (q (w 0x1f4a5dac11b044d 0x2e723e9c58307ba 0x8c41114bb7860e 0x21442344bb9845e) (w 0x2eee0d0819f10a3 0x10ec5dec2bd08cd 0xb441b6891c977f 0x1d544e34bc1873a)) (q (w 0x12cc12f85ac938f 0x48e017812284bf 0x296a28dc51b0d29 0x19ac20346958456) (w 0xef42144bc38c66 0xa6424c844a978b 0x89a28ec5270a3a 0x21241c14bc783ee))) (q (q (w 0x5c4064bc98796 0x3541c283830b36 0x2f2e0d284d6901b 0x3542f185fd0101) (w 0x209c18b82d4979b 0x5f407b4bcf856e 0x2f4e30b80f697a3 0xdaa539c08d14e5)) (q (w 0x139c2e84bd589ce 0x205e40b870297af 0x123c4554bd9892e 0x2a455c56f08f6) (w 0x10c25edc6b10012 0xf1c2114b95972a 0x2f7e1f485ae97bb 0x2f861ad83e70865))))))) (q (q (q (q (q (q (w 0x2f8e0ce81a509f5 0x13dc27d81811275 0x2f9e128859a97cb 0x16ea451c27b1145) (w 0x16f25f4c57b0802 0x100c3e84beb8f12 0x225f6c0d50802 0xe5a5f7c35d06ae)) (q (w 0x10925f8c5330a8e 0x21125f9c42705ee 0x354459484581aa 0x1b6606a86d89167) (w 0x178a495c0d51255 0x35400245e381aa 0x179e06a85e6800b 0x17c2405c0d51015))) (q (q (w 0x3542f445f181aa 0x117e06a845e8bd3 0xc8a31ac0d50c69 0x354318432381aa) (w 0x17b606a85ec8c63 0x59a2f7c0d50bdd 0x354392416781aa 0x266606a89988e4b)) (q (w 0x1f42500c0d51401 0x3544f847d181aa 0x18f606a863c93e3 0x2cfa4d3c0d5134d) (w 0x3543604b3f81aa 0x2d4606a8b508d83 0x2d4a5a1c0d51685 0xcec3e840d581aa)))) (q (q (q (w 0x1f4414c844a96a7 0x2fde02386ae97eb 0x2fe622f86290249 0x2e5e5cb86390cc9) (w 0x1a225fdc45f0c69 0x2ffe2698bfd8bd2 0x1dc440c831d057e 0x1cec07586dc9803)) (q (w 0x30161a686b49807 0x301e07a845f0c3d 0x14b44cc83af16bd 0x1d2c004869096bf) (w 0x302e2f882de9813 0xa1c145826913e1 0xcec15b82d0981b 0x304608d88cc981f))) (q (q (w 0x1f42609c0eb0419 0x167c2bc85770942 0x65405e4c158b36 0x3744254c17832e) (w 0xf3260cc36b1097 0x301a60dc62f0cc2 0x301e104820b002a 0x132c2dd831709ed)) (q (w 0x307e15b839c983b 0x2d0c3294c218806 0x27f2611c2bd057e 0x3bc10449fd82ce) (w 0xfdc32a4c258aaa 0x6842694c2787f6 0x30ae08888c09853 0x16a2616c3e90b59))))) (q (q (q (q (w 0x30be24684930ac6 0xb9c22a8b9d08ad 0x11ea5cec491091a 0xff43ba4c318222) (w 0x124c2b285a89867 0x17b43234c35891a 0x30e623e8472986f 0x1244247814b1571)) (q (w 0x30ee163847a9573 0x16a25b0cb610e61 0x30f624684930ace 0x4f261fc11b0445) (w 0x7bc61f4c418236 0x30d661a8766987f 0x86a621c49f0fa1 0x15bc2e44c458112))) (q (q (w 0x312615a836a988f 0xac2625c94d0ecd 0x15ac10a845d0052 0x3136248848d05ce) (w 0x2d0622b8b4108a9 0x313e248848d02de 0x14b2628cb350e61 0xfc09e4c538b6e)) (q (w 0x315e046864498ab 0x316614282450439 0xdbc2a6856d0e61 0x316e248849306da) (w 0xdaa62ec2ed058d 0x31740b9848f0256 0x9141278c3498bb 0x22ac1378768986b)))) (q (q (q (w 0x2f1c0fb8111044a 0x12440bb86cd02de 0x2e9c127876698bf 0xe1c62f8bcd0d4a) (w 0xe414e855106de 0x1c3c284873f007a 0x7a462e847d0eaa 0x2e9e372817302de)) (q (w 0xe1c137807b18b1 0x202c297853f0ed2 0x11e423d88ab0df6 0x38c07680eb062a) (w 0xb4c16b81110232 0x123c5d3813d027e 0x6f424881770d9a 0xa74372870f0aa2))) (q (q (w 0x7a462e847d0eaa 0x1cfa5d3c17302de 0x2e9e5d382b5166a 0x7bc0758c350411) (w 0x1da458b8c46986b 0x6f4247849315da 0x7a462e870f0a12 0x171a62cc17302de)) (q (w 0x124c2b78c470196 0x7a462e8509091e 0x10ca065c17302de 0xff439f4c5f87c6) (w 0xfd462f874b18c3 0x32c3b4826f0eea 0x31641228c3d0ece 0x2e9c3988c350df6)))))) (q (q (q (q (q (w 0x11f43aa85510e1e 0x7a462e85090a16 0x32e0b9816f0dca 0x1cfc45583fd0ed1) (w 0x1b340b78147058e 0x32c24882ed02ee 0x1da41638b368a17 0xbb4247850b18c2)) (q (w 0x2532285c74b0922 0xa743988285048a 0x99c15a85e105a2 0x15bc2e888ab144a) (w 0x123c249816f0b66 0x124424681770d9a 0x11fc3aa8147037a 0x32c24087650696))) (q (q (w 0x15943984ba78e96 0xc8c3b389e50b4e 0x132c26684970936 0x108c4b184fd077a) (w 0x2e9c3b485df1356 0x12043aa87650696 0x6f4246849308fe 0x2e9e285874b0196)) (q (w 0x5cc3aa87b908ad 0x1ee6248848d02ee 0x123c5d382ed1671 0x21a41114c358922) (w 0x9bc61a811118b3 0x142e387850b0ed2 0x91461ac8c50df5 0x4440a28285103e)))) (q (q (q (w 0x174455c847304ce 0x2e9c387850b0ade 0x6f4248848f0926 0x315c10a450b8196) (w 0x17441338285048a 0x6f424784930ade 0x2e9e0658141028a 0x1da462ec26f0451)) (q (w 0x123c59c8111174e 0x2f7a59cc49105da 0x4443b384730a5e 0xa1440f8245049e) (w 0x1244246848f0926 0x15bc2e84ba7837a 0x124c133826f0ed2 0x2e9c37d4c5f891e))) (q (q (w 0x2ce662f850b1672 0x54c55c87911869 0x32c59c8285048a 0x1d9a55ccc5f037a) (w 0x85c37d824f17be 0x2ae40a5852f0a7e 0x2ce40a98285048a 0x32c0de848d0926)) (q (w 0x85e3878c5f0a16 0x142e10b83f50f15 0x85a402c8050ed1 0x142c3b44ab994b2) (w 0x5dc366816f1156 0x2012285c70f0922 0x142c0888147166e 0x32c248848f0e1e))))) (q (q (q (q (w 0x32e55c821707ea 0x238a0a3c24d1849 0x79c3b285df15c2 0x124c3a580cf0d62) (w 0x16cc065875d091a 0x1d9c12786fa842f 0x91410b8bdf0d2a 0x124c1378aed0512)) (q (w 0x14fc29781bd091a 0x142e2908bbc842f 0x1d943c2c4c50f0a 0x32c3ae86b103ce) (w 0x238e15e88a0900b 0x2ae6065875d098a 0x1a5210bc2170e1d 0x235c1cb4b39848a))) (q (q (w 0x8ac44d864491af 0x14fc065875d16c2 0x93c6254b618e7e 0x2e9e2468493048a) (w 0x1964203841d1829 0xe7c29682c10766 0x4842f483770742 0x59c318843b044e)) (q (w 0x3bc07885ef0cd6 0xa14145820904d2 0x7bc5258555037a 0x17a2612c0cb0eba) (w 0x1e541c1801700fa 0x16bc1b783bd16b6 0x2e9c31887670e62 0x914126824f048e)))) (q (q (q (w 0x15542468493184a 0x32c3ae81ef1496 0x1d9c59187309897 0x824122824f174e) (w 0x115c22a80e3052a 0x15540f78c4b0eaa 0x1cfc3878b610df6 0x1234249852f042e)) (q (w 0x21b42d742178922 0x1cc42b1836f08aa 0x9141278ba70ece 0x21b6248848d0926) (w 0x38c10481ef0e1d 0x1df402582b09647 0x2e8403d83bd017a 0x1cc43b382650c6e))) (q (q (w 0x11642b48563052a 0x5bc4368b2308ae 0x124424682e702ee 0x18de39f85550402) (w 0x18ba436c2050711 0xf3c3b2866114ee 0x2c8e3b384190bb2 0x1f444bd84c912c5)) (q (w 0x2d86065875d037a 0x312e15c8a4f05a1 0x10ec591874b16c2 0x16b417f80cb0eba) (w 0xe1c1c48371077a 0x1234227844b040a 0x32c3ae843b0aaa 0x1d9c123824d048a))))))))) (q (q (q (q (q (q (q (q (w 0x2c8e5d38731049e 0x2c8a5b0c26d0fa1 0x1d545d38731053a 0x9bc3874b238c6e) (w 0x318e20985d098c3 0x124c1338c610ed2 0x18c4024c65891e 0x17542ec876903d6)) (q (w 0x93c3b383e90b5a 0x5bc6328285048a 0x31960de848d02e6 0x1c3a633c7910e1d) (w 0x319c6308b23184a 0x18de31b87550e7e 0x56c591c0ff0c89 0xa2c06786b1008e))) (q (q (w 0x104c3a581bd0456 0x85c24784930ba2 0x6f458b86370df6 0x3096576870e962f) (w 0x2c5e0de8b170ed2 0x1ee63aa856b0f71 0x1eec3d984d117d9 0x1d742ba870f04de)) (q (w 0xf0c2034c618196 0xe8440682c1078e 0x48408f852d03ee 0x3ca634c0cb0eba) (w 0x1644411844d054e 0x186c3358c690b1e 0x8a408f86310bde 0x32c3ae85510876)))) (q (q (q (w 0x4bc3b8824904a2 0x1d2a634c0cb0eba 0x17441fa841313da 0x124c634826704fe) (w 0x31843878769091e 0x1cc41288249131a 0x159c2b68c5b0ece 0x56a4f6c6fb0a6e)) (q (w 0x318637d80e30456 0xfd420984270e95 0x9bc13f87690ba2 0x31a6247849304ce) (w 0x1c3c59c81ed0449 0x1cfc3dc8b1713da 0x31ae10b86370df6 0x5460a8801d0c89))) (q (q (w 0x13bc2f78a4f14a1 0x9a41378c69030e 0x5446308c6b089a 0x2ce40f68a4b177a) (w 0x2c5c12289ed0e1e 0x154421d82170e7e 0x1d7431b86fb0f72 0x61c22641518196)) (q (w 0x93419142178306 0x7cc4954637848e 0xe9462847b983e2 0x2c5e2b484569257) (w 0x1c3c295811b0ff1 0x32c3ae873f11d2 0x31860a88c518dca 0x31ae08d89830ff1))))) (q (q (q (q (w 0x924636c2510fa1 0x31c61fe878098df 0x115c39f88cd0ea9 0x31ce248848d0a5e) (w 0x31d638782670451 0x17441fa88db0e7d 0x4e40718c7318ea 0x123c249870f0236)) (q (w 0x32c3ae86e5037a 0x5460a88c610ed2 0x31d2630c2c311a1 0x32c3ae870f0236) (w 0x31d608d88da98e7 0x17341fa873f0e1e 0x32c3ae8c73091e 0xfd43c0873e98e7))) (q (q (w 0x32c3ae848f0b9a 0x108c1fb873e98ef 0x12742ca82490fa2 0x13f42648767030e) (w 0xd2c4b184c7185e 0x1ac40f38765090a 0xa141448245019e 0x1d740de8c7704ce)) (q (w 0x54463986e50196 0x2d42d185e098e7 0x12c04380bf016e 0xb9c1b186451126) (w 0x14240f5841905da 0x5bc0b9815118e6 0x31ce30d86308b47 0x31de2bb83c30b2d)))) (q (q (q (w 0xa14631c26718c5 0x31e610d82450a7e 0x124c1578029189a 0x15ac22e81bd091e) (w 0x852626c491091a 0x6f4247849318f2 0x313415880970ad6 0x1234173856b08ba)) (q (w 0x24ac0514c4d8922 0x31e623a870e9257 0x1cfc15e892b00f6 0x121462686fb049e) (w 0x1d9c0aa814b02a6 0x5bc28485d503d2 0x544065875d02e6 0x31e2626c5a30e96))) (q (q (w 0x2c42d34c79849e 0x31e43b38c2f0ac6 0x24ac03d8c570df6 0x1d7415e848d0926) (w 0x169a058c73f0196 0x54c0584c2f87d2 0x1d2c626815102aa 0x99c56240b18b46)) (q (w 0x260c1114155891e 0x1d7438789838236 0x1cfc15e81550196 0x2c437280cb0eba) (w 0x2c62d1874b189a 0x30d262bc0cb090d 0x6f41428245049e 0x315c0a9814b02aa)))))) (q (q (q (q (q (w 0x168c3a58c4d02a2 0x319437d4c358162 0x9142d48c3d0a5e 0x6f42468493050a) (w 0x1cfc0a88c5702aa 0x2c42d1874b189a 0x201a058cc350ece 0x91457645a38236)) (q (w 0xa141228a5a900f 0x201439f4a5b837a 0x5cc0f5806303d2 0x9bc058876902de) (w 0x7a605887690e1e 0x1bec52d89ed15d9 0x54c241875518ce 0x15c439f8151037a))) (q (q (w 0x1da4387826f0196 0x31720a9c1e90162 0x54c37281e98236 0x1da4065875d0e1e) (w 0x31443b441538162 0x6f461241eb8162 0x2b422b8c0b10ed2 0x924521870f17da)) (q (w 0x91410b85a90ece 0x10ec5df84d10ae2 0x142424187550aa2 0x32c3ae848d0926) (w 0x7ac0a985370e7e 0x546058876902a2 0x1da40a88ab90ec9 0x2342058c73f0162)))) (q (q (q (w 0x1d740588111057a 0x1a3a058c73f0196 0xaf439f40cb8646 0x54e071820882a3) (w 0x26520f5c4c90fa1 0x15d42cc457181d6 0x23461fe8a70900b 0x2b824f6c26f0b81)) (q (w 0x38c1034a5b84de 0x2b861fe84229573 0x12643e84c258696 0x124c6174c358936) (w 0xa741c34c2f891a 0x3146071845c989b 0x108a62bc0270219 0xf1c4934c5d8782))) (q (q (w 0x113c52a844a98cb 0x319e0f8820894ab 0x16ea63cc1f50445 0x280a63dc3ff099e) (w 0xe72501c29d0786 0x31f615e83750802 0x27c263fc5ed0cf9 0x72409f4c8188be)) (q (w 0x19741a94c8381ce 0x3b4153844e8cbb 0x474161890c990b 0xb5c17d8428823b) (w 0x26b4214490d8686 0x2f7a643c3430532 0x1234249856704c2 0x322e27787b29913))))) (q (q (q (q (w 0x22be45781311329 0x17a2646c1f70a59 0x2a6a647c6310232 0x75427e4c9183aa) (w 0x32560ea82849927 0x1d7264bcbe30451 0xeac2cb4c998236 0xf044974c9b8aee)) (q (w 0x166264ec425084e 0x1d7264fc5790496 0xa741924ca18f02 0x73c1424ca38876) (w 0x60427b4ca584a2 0x18e433283ce994f 0xb42655c4031953 0xbec6544cad8532))) (q (q (w 0x32c61e28428995f 0x29a659c1c50fa1 0x17bc31140a7846a 0x32d609281f5046b) (w 0x1d7418d83211141 0x32de1fa8c5f1786 0x12742cb82f709ed 0xc5c18d82d09973)) (q (w 0x8d611a81249977 0x32f6138826b0c69 0x165a65fcc890ecd 0x9245f6849d1732) (w 0x16f42668839050a 0x1cc25ccc54f0aea 0x2fb421883cb074a 0x16642cb8249077a)))) (q (q (q (w 0x13342ed8b9909e2 0x162c2d984ed1072 0xfd42a785750b7a 0x33060d282289733) (w 0x153c661c36f1791 0x4640068bfe998b 0x8a432281f70226 0x16f419081e9044a)) (q (w 0x9bc5688b990aea 0x55a5ccccbf0e1e 0x1914088804501fe 0x2e64372822b0452) (w 0x1cfc387826f0162 0x2ffe14f85f09733 0x2e6437d8af70e1d 0x39465e4b998e96))) (q (q (w 0x74c01f8285027e 0x81c07286d8997f 0x220604a8880998f 0xe4405e80250c89) (w 0x2e72664c3e30116 0x122465187550ad6 0x2e763b287310eba 0x1d74665c2bd1305)) (q (w 0x55420985c70ade 0x556387848f0926 0x22aa666c0450c89 0xad456fcc5f15be) (w 0x175c21583a1173a 0x1b340b786e502aa 0x1cc41b7849102ee 0x32243b3870f074a))))))) (q (q (q (q (q (q (w 0x1d741fa8ade82ab 0x24ac15a81510eee 0x2240aa822b199a 0x5bc1d287310e1e) (w 0x1da424881770d9a 0x10ae29e8aea82ab 0x1e0c114847b1931 0x123c24985d104ce)) (q (w 0x32da3c1c6e50922 0x14944068cc50786 0x8a4113826904da 0x1d7408d82c3178e) (w 0xfd415a87830ade 0x1da41b78777166a 0x1e0e372854f1732 0x30ea406c3e30721))) (q (q (w 0x24ae24882ed091e 0x1d7408d8c630451 0x10ac24784931256 0x1e0c398856d0256) (w 0x1d9c04481730dca 0x1da40aa870f1912 0x28a215c74b1732 0x224215822b199a)) (q (w 0x5565cc874b02aa 0x104c5d9852f185d 0x342215c48f0baa 0xa14143876503b2) (w 0x17442e382670bae 0x1d2c209848f0926 0x1d740a88b348f07 0x17a430787830ade)))) (q (q (q (w 0x11d45ad807d00fe 0x1d9c127870f03de 0x1bec5cc87690856 0x1cc40a8c36f02aa) (w 0x2e3a215c74b074a 0x1d2a3c1c5d507d2 0x3324398415182a2 0x5bc3c1826502a2)) (q (w 0x2e643b4874b02ee 0x54639f842b02aa 0x1da41fe878b0e1d 0x1dec3b8415582a2) (w 0x1d2e29084688857 0x3543b4c11b178d 0x1c9431847838eba 0x2b7e01f82d49257))) (q (q (w 0x313a575c52f08f5 0xb1c2384b998ac6 0x874519875c973b 0x2d9c519c53f0ade) (w 0x9844a6873106de 0x123424784930112 0x1bec2b3870f02aa 0x2f325b3c1d504ce)) (q (w 0x89411481f70232 0x1e541c18c2f802e 0x2534398855306de 0xa1412285af077a) (w 0x123424981d516ce 0x2d9e37d85670e1e 0x1d942e982611879 0x2d9e37d815516ce))))) (q (q (q (q (w 0x1d7461ec3f518e9 0x123c2498c470b9a 0x2a3a627c70f02aa 0x54406380b9077a) (w 0x5542978a32818f 0xfd40634a338e1e 0xa141228a33144a 0x17840ea8c4f04ce)) (q (w 0x5542d984190eca 0x22aa063c1510112 0x1b340b7811116c6 0x2c9c512c49102ee) (w 0x1d725b1c70f02aa 0x1c3c5b18c4f98ea 0x440c28bfa96c7 0x107462081390b3e))) (q (q (w 0x9a42a781510502 0x317c3ae811b04da 0xbe42cf4c6387ea 0x303431d83c90852) (w 0x46c6308bc718c6 0xfec1fb8c5f0eba 0x5443878b6307ea 0xb1c4554b638a9e)) (q (w 0xbb40bb86cd02de 0x5cc09581550922 0x1b943878c4f02df 0x10743c4859a82ef) (w 0xa1c5b387670a9e 0x2d8c0bb81510e1e 0x12463728b670ece 0x2fcc366c3c116a5)))) (q (q (q (w 0x31a42e883f5084a 0x9b413e827f1466 0x554247849304ce 0x9140a880890e1e) (w 0x2a425a9c2510492 0x1cc43aa8b63878e 0x14dc2b6856b18b6 0x4e229bc76702a2)) (q (w 0x1d7408d822310ca 0xa0c519853702de 0x2d4c12280890e1e 0x10a20b7c7670dca) (w 0x1f4429bc3c90686 0xfdc0b78289037e 0x9445a9817707f6 0x54437d84910492))) (q (q (w 0x5be3728b670ece 0x8ac13087730c89 0x21961fb87d08923 0x1bec5b384910dc9) (w 0x12c1b180729467 0x33c35880470c8a 0x106405882ed05ce 0x2c8c62242e782a2)) (q (w 0x99c2e4852f0a7e 0x5542478493050e 0x152c59c42ed8456 0x1cc41de856d12de) (w 0x38c24b89611242 0x91455882150eaa 0x1b9411582e705da 0x1d9c06385e10112)))))) (q (q (q (q (q (w 0x1bec20c87651466 0x120409640c782a2 0x191407f815f02ae 0x33c35882e7808e) (w 0x8ac0a880b102e6 0x2c40b982e685db 0x288c0a840b18456 0xb9e1e4834882e7)) (q (w 0x67c0e682690fa1 0x736387828b050e 0xd260e1826d0511 0x73412482510646) (w 0xfec1fb82e705be 0xbb405886b102e6 0x31c0b784910ece 0x2c637d870f02a2))) (q (q (w 0x24aa063c1a709f5 0x3a4072826904da 0x1c3c0f78209050a 0x8920b7c0b10aaa) (w 0x2e620b9c1ef04fe 0xfd43aa8c5f0912 0x824142816f01d6 0x155410081ef02e6)) (q (w 0x2c437281d50e1e 0x99c5b941cd8eca 0x1784127828502de 0x55420c848f0ece) (w 0x1d940ea81510162 0x109c19f89e482df 0xb7a176c151084a 0x249417683fb07ee)))) (q (q (q (w 0x91c13687310646 0xa2c1448ba7049a 0x1c3c0ea816f039a 0x5443b286e50162) (w 0x736134863082df 0x9a41368c5f0f05 0xa14098881e85db 0x3a407580e505da)) (q (w 0xbb60f785550412 0x174c2e3852f0b51 0x91412787670923 0x5bc0bb83f505da) (w 0x123424784930dca 0x5be058870f02aa 0x5de0aa8a251941 0xbb60e781851535))) (q (q (w 0x5de3878177164d 0x19641bb898901e9 0x18c40b3845f0c36 0x107c27e46458c6a) (w 0x19660e781850516 0x1914358c12118c1 0x17343ae85e10b16 0x99c134826d18be)) (q (w 0x5542d98419091e 0xfdc1fa816f025e 0x1d9432c820b002a 0x15540bb81ef0412) (w 0x8940a8870f0162 0x1916058870f03de 0xf2430d8c1501e9 0x19660a887d10c62))))) (q (q (q (q (w 0x5f45ab841d0515 0x17342e987670cb2 0x123c133826904da 0x5441fa81ef0aaa) (w 0x82400a8645044a 0x1c3c0f781550416 0x5bc09780b10aaa 0x5440bb83f707f6)) (q (w 0x9fc49287d082df 0x7bc112815104da 0x9340a883f707f6 0x5465d38731048e) (w 0x1d9c0a884910ec9 0x124c0b78245049e 0x1c3c0aa848d091e 0x2c60bb83f50162))) (q (q (w 0x5460d181a708d1 0xa1440f81310411 0x146c416415583de 0xe220b7c0eb053a) (w 0x61c27e4177853e 0x123e14e87a8891b 0x124601c803d1901 0x1cfa249c0cf159d)) (q (w 0x1fc2f440b18162 0x18ec07386348c8b 0xc8418b84fa8cb3 0x3c076813e8dcb) (w 0x1c3e00c813e8df7 0x2cd2398c31b0741 0x98446a473f8586 0x2b243b147558bb2)))) (q (q (q (w 0xe0a3aec7490ec2 0x26c23b2c2a3135a 0x14b23b3c5d907d2 0xc743d54783875e) (w 0x2356201839d0f53 0x1364492c56f1011 0x258616e83ce9257 0x27624c4c4131559)) (q (w 0x26b665e84031852 0x30a43b285210b79 0x18ca4d8c68f05be 0x8e434385290eca) (w 0x2944ec857d09a6 0x2964d886090646 0x8e62a983c313dd 0x10a2052c0a51785))) (q (q (w 0x128c2cc49b188f2 0x2896151838293df 0x28ce2f889e505be 0x2a6e08d8bc71815) (w 0x49a567c5531899 0x2c8e09d813f033a 0xf3a59ac0330275 0x17645d14b398cc2)) (q (w 0x1d6c3a8876d16a7 0x2dce2bc8b7a96cf 0xf0c31787d10cfa 0x2e662bc859896f7) (w 0x3dc09e8161024d 0x2ce20b0cb2317a2 0x2dca59cc62f16f6 0x9bc2de4b738492)))))))) (q (q (q (q (q (q (q (w 0x2e9e2bf852c96f7 0x117c311861f02c1 0xa5c16f4c158bce 0xdbc1d0831b0802) (w 0x4ec5e8813c988b 0x2e065c085cc97a3 0x280a626c183027d 0x330c16f4a038aa6)) (q (w 0x313e20084030aea 0x3bc1034c5b8aa6 0x9444f74c5f849a 0x2b262ea8ac893df) (w 0x15bc273827b10dd 0xe1c657838498c7 0x320657e86fc98d3 0x194c30b862b02c1))) (q (q (w 0x16045324c89887a 0x1bdc37e85d51933 0x328637a86ff0e02 0xf0c3e882491671) (w 0x32be1248b989673 0x188c33a8b730bdd 0x75459c82c11646 0x4fc09d819d0392)) (q (w 0x19d617d80130032 0x302a59cc0190275 0x1f425b9c29f056e 0x14b265bc2c1022e) (w 0x4c38742338466 0x269424a89d08e1f 0x3c4e249d18b5a 0x3c00a813e938b)))) (q (q (q (w 0x332619c82d6998b 0x160438485d50fe1 0x9842ec89d0999b 0x27463a8876d16ce) (w 0x9843de89e30e99 0x1daa5b3c56713a2 0x26263a786b51312 0x333e18a831d09ed)) (q (w 0x3346072824d040d 0x3052669c181027d 0x129a60ac017053a 0x3ac34b8207030e) (w 0x1a744a086a499ab 0x13342e049418706 0xb2c15e8b2299af 0x336e13989a899b3))) (q (q (w 0x3ac0f780e501a5 0x15f411785be81a7 0x337664c87108afb 0x2cda66fc715108e) (w 0x338623e84d9087e 0xf3c33082b70c5d 0x18ec32b4ce385f6 0x14b4672c2b7057a)) (q (w 0x339e17d8ce30b22 0xadc672863b174d 0x33ae17f84a899d3 0x33b61e583c30ca9) (w 0x319a677c3e90e8d 0xb2c60a4c678496 0xb644b04c15857a 0xb7c315812692c3))))) (q (q (q (q (w 0x18c2678c2b7057a 0x4e2679c1390226 0x3a43d64cf58226 0x27c46794cf780fe) (w 0x7bc104824d048e 0x33e6099881e99e7 0x1e9a67dc2cb027d 0x1b243ab87530826)) (q (w 0x14b267ec0b10eb6 0x165a67fc223046e 0x8cc1054d018a4a 0x33945b981f319d2) (w 0x2c6c37e423386de 0x340e38086f70dfe 0x34162ea85d30e99 0x10cc35a833915bd))) (q (q (w 0x8ca683c5d7155a 0xec4119c3a1057e 0xdbc1c3838505f6 0x174c3884d098aa6) (w 0x23aa66ec70b19ba 0x12ac3e382451572 0x342e1de8cdc9573 0x2dce14b82bf16e5)) (q (w 0x14b4311820319b1 0x308c15f83b30bce 0x1fc1b783a116e6 0x2dcc1d04d0d80fa) (w 0xfdc688c36f1a1f 0x342c68683829a27 0xafc49c4d0b86de 0x24e61c189e51686)))) (q (q (q (w 0x34242a98d0b0e25 0x160c4ab4d0b8eee 0x10cc52f83551a1b 0x297e1f485d917c2) (w 0x1d441fd8d131271 0x1db42b184ab14be 0x1f4685876f0eb6 0xfd41b785531a12)) (q (w 0x199c4b049398eee 0x129c4bd868307f6 0x1a5c1d88cd11346 0x129e075836f070a) (w 0x25024bdc0311669 0x2cd61b78d05053a 0x17a408e892b0e19 0x174c4a082a3184e))) (q (q (w 0x1c442a983f506de 0x1f403f8553166a 0x154c3bb84a70e26 0x176439389409257) (w 0x25ec1d049418882 0xfec1fb8a3312f7 0x1dbc3b689410ea2 0x129c03f807d1256)) (q (w 0xdbc2a9893901d6 0x32fc1a9492b8eee 0xe44bd82d5040a 0x18cc5a1865f16e6) (w 0x1f41b782df0c76 0xa1c0e980d086a7 0x3941028cbd050a 0xd4e14b83528cbf)))))) (q (q (q (q (q (w 0xd54532858317b5 0x176455784330d5a 0xef43bb83f511f6 0x1c242a9836f0706) (w 0xe0c65482f305ee 0x10042018c6906a6 0xdbc495877707fa 0xd4e38987110aa6)) (q (w 0x17c416f89a31449 0x129c4bd807f00fa 0x1004201835301d6 0x1ddc1b785531256) (w 0x13f420d8ca886a7 0xec466882fb1276 0x1b942a98385070e 0xbf427e44a783aa))) (q (q (w 0x32a249cc2f51257 0xfc35b49419736 0x4342c0813f17de 0x16b42d380e3031a) (w 0xce427e849511d6 0x75405885630866 0x2c92475c70907d2 0x175438a4a338046)) (q (w 0xfd41d488eb0e12 0x23ae14a870b0402 0x101c33589390c65 0x23ae0ea86e511d6) (w 0x24e637283ab1281 0x24e41c188eb0e25 0xb7a475c1d506de 0x24ea495c92f1256)))) (q (q (q (w 0xa2c20f84fd05fa 0x2d0c4bd80e5040a 0x129c0ea86e51256 0x25ea495c3f706de) (w 0x10745a1828b040a 0x154c495838313ca 0xdbc25381d50dca 0x24ec12682849257)) (q (w 0x2bf427e85b905fa 0x25ea4a0c1d50dca 0x18ec30a8b430cbe 0x10044a082f505be) (w 0x24ac49c88eb0706 0x154c0ea86e5094e 0xd4e1a9877706de 0xa9c59d81f30be1))) (q (q (w 0xe141c38697041a 0x129e1b7873101d6 0x268c1d58c27079d 0x17a4334829d0706) (w 0x129c03f807d1686 0x154c1a980eb12f6 0xe821a9c77706de 0xff411948eb99c6)) (q (w 0xe1c1d882fb11d6 0x8ce1b78553070a 0xc5c1348cf905a9 0x19cc203865b0636) (w 0x194c296865f0766 0x2d0c2a98cf3176a 0x178c30585e908be 0x7bc5ad823300fa))))) (q (q (q (q (w 0x2eba32fccf706de 0x89c112811b0b6e 0xd4c32f877691d7 0x24ae26c8c468cbf) (w 0x27944a0c2970705 0x17a432f83fb184e 0x1ddc119807d1686 0x7bc5ad855319ee)) (q (w 0xf3a119c35306de 0xdbc41f89a30756 0x197e5a1866901d6 0xfec61389e51449) (w 0x1f45a185e90cbe 0x2d6c11980eb0f5a 0x154c1a981ef19ee 0x1292119c77706de))) (q (q (w 0x19f41a9c2df0dca 0x1b642f185f1037e 0x7cc10380e919a2 0x27c408a465f8416) (w 0x1cc431d87d10072 0x14940f885990cbe 0xf2c1278cd10416 0xdbc2a983850762)) (q (w 0x188c66c83a0822b 0xdbc101897b0bce 0x33b232fc07d00fe 0xdbc4bd85e90e62) (w 0xe0c41fc07d00fe 0xdbc2a982030cbe 0xbf41a94203822a 0x27c411c8b570b3e)))) (q (q (q (w 0x1a142a9824f131e 0x197e1d9852c86a7 0x1f41d08b731846 0x136461c4a2586de) (w 0x2892592c56f087e 0x80e08a85530406 0xdbc59ac7311785 0x1ddc10182329737)) (q (w 0x2d0c39882de8407 0xe41694baf86de 0x9dc1434c23857e 0x59c309864101a2) (w 0x308c5d746138c6a 0x80c1c183ab0796 0x8cc3bb8553022a 0x20fc548411586de))) (q (q (w 0x454075897b094e 0x8cc3bb836f0aa6 0xf1c67383a0822b 0xe141c383b10416) (w 0x80e1b781ef0aa6 0x33b2253c11b08d9 0x1f42f483811976 0xdbc0f78b5b0406)) (q (w 0xd4c1c1464199ee 0x1f45a1845f0c82 0x33dc11987770406 0xdbc0f78b5b0aa6) (w 0x67c40f4203822a 0x117c31a8113104a 0x82403e824b04a6 0x2d6c10180eb0f5a))))))) (q (q (q (q (q (q (w 0x8cc08a81ef19ee 0x58208ac36f0aa6 0x5861d088e90596 0x24e2101c2fb1785) (w 0x1cc4101423383aa 0x1bd42ec86fc8407 0xec4655820286a7 0xe141c382fb0eee)) (q (w 0xe82101c36f0aa6 0x7545b64641857e 0x20fe38a8cdd0b02 0x106c20e86ed0ace) (w 0xdbc2a98385077a 0x1ddc10183fd0e26 0x18a40b04203822a 0x30541d04b6d8c3e))) (q (q (w 0x2c6427e4c1586de 0x1c2458cc5a7092a 0x333438a4c398b02 0x2db2634c7130dda) (w 0x5c14b86410c76 0x23ec3504b6d86de 0x10cc5578339197f 0xd4c5b68383077a)) (q (w 0x1bd41fa836f0dfa 0x2db449c838286a7 0x154c1a98cd983aa 0x31a4201840106de) (w 0x338e2a0845486a7 0x1c42673c53b08a9 0x1c42679c7090bb2 0x33cc38587091746)))) (q (q (q (w 0xdbc2a98cd906a6 0x1c4c63484030802 0xd4e10181150eee 0x2e8e1fb83fb16d9) (w 0xef420d841d107d 0xff41b78ba30706 0x1c4c2a986ed0ace 0x4543bb820306a6)) (q (w 0x17540ea8b188407 0x1bd43808ca10b02 0x32ac1a9c6f70ac6 0xbec1d883bd07ea) (w 0xdbc2a98385070e 0x15bc2738bb2907f 0x1b3c3af82591633 0x169c0ca8cfd14ca))) (q (q (w 0x2c42b385810b56 0x1d1c532874c9747 0x2e8e2c08d051746 0x12ac634c47d08a9) (w 0x1d8c3b6843f1943 0x2e8e2b38ba30eb6 0x129c5d181d50dc9 0x2f0c1fa831b0642)) (q (w 0x7544d689f09747 0x64009813f0392 0x18ec16f868d0be2 0x24f466cc4030c82) (w 0xa545d1826f03d2 0x7dc629893c9747 0xdbc32b8bff18a7 0x64009813a97ff))))) (q (q (q (q (w 0x2ffa67ccbc70be2 0x20fa5ffccf90236 0xbec1de83b11746 0xdbc2a98385070e) (w 0x341c57e876a907f 0x2f0c18d83170642 0x2e8e3a783f50ede 0xef417d883f1956)) (q (w 0x154c1c283870762 0x33145e6483f86de 0x2c9437e4cab83aa 0x33f637b87010df2) (w 0x1daa683c00f05ad 0xfa41a94d09964a 0x3362685c6f507ea 0x9bc49e81e9052e))) (q (q (w 0x80c1b78d0b0802 0x1bf266cc1150eee 0x130c655836b08fa 0x8a45f581110232) (w 0xe84137893d056a 0xef41a981e90df2 0x154c37b8cd90706 0x80c41f83f506de)) (q (w 0x31421a9c777022a 0x75427e813f092a 0x3144650876c98a3 0x32863b1875b087e) (w 0x34143a689df0f4d 0x1b1c3a4843f18a2 0xb2c6508ac90e8e 0xfd41b782c911d2)))) (q (q (q (w 0x328605882950ace 0x130c294899d0b99 0x267608d84a708d6 0x1ddc1b78ca10741) (w 0x8cc5b34ca186a6 0x154c1c183bd00f6 0x80c650883f06de 0xd4e1a98777022a)) (q (w 0x311411481190be1 0x2d9e00b826f127a 0x1a1c66281c90bdd 0x44c65584d3179a) (w 0x8a45f581f50232 0x7a4622c26f044a 0x20fc201826f127a 0x2f440888b249943))) (q (q (w 0x178c62886170ed6 0x1dbc15f82c90596 0x10fc14a86ff0ad6 0xb2457e4c518eb2) (w 0x2c9423d876b0986 0x10fc6288bc70222 0xad43b787590ade 0x32ae474876098a3)) (q (w 0xdbc1d0836f18a2 0x20fc00b8ca106a6 0x20fe3bb81150406 0xbdc11988fb1311) (w 0xe0c1de83ab1746 0x32841a9876f107e 0x454101836f0aa6 0x10fc63442338eee)))))) (q (q (q (q (q (w 0x5e6058817886a7 0x2152410c0b11041 0x2c40c8483f8162 0x20ce05888328323) (w 0x9623d3c0b10f4d 0x2c448c42598162 0x26058800890ab 0x285a48cc0b11425)) (q (w 0x2c450a49898162 0x28560588a3c9427 0x272250bc0b11699 0x2c459549c98162) (w 0x28160588a04947b 0x3062595c0b117dd 0x2c44254b4d8162 0x212e17b82d08163))) (q (q (w 0x2fbe097858b0465 0x33fa60cc9c51799 0x68426b4c5183ea 0x2f32634c4f709fa) (w 0x344c5f74ca1802e 0xaf42534cd98eee 0x2f1c4e2808099ff 0x9a414b8ce89a17)) (q (w 0x1d449e83a11a27 0x80c2a9836f19b2 0x2fbc1fb83fd0b16 0x14b266cc12f0eee) (w 0x27c42bf82890442 0x3034685857f956a 0x279431d86070cae 0x33641c1841d078a)))) (q (q (q (w 0xfec08a855306de 0x80c5f783fd07ee 0x2ad609787770b16 0x195c606857f19f1) (w 0xf144f2863b0c82 0x2ad41c28387083a 0x162c101855306de 0x1ddc1fb83fd07f6)) (q (w 0xb7a2bfcbef025e 0xe141c383c519f2 0x46c5e38c611832 0x2fbc1fd83f70afe) (w 0x154c1b7858b0406 0x15fe09781150eee 0x2ad6301861d01ed 0x2c425f7c18501ed))) (q (q (w 0x8c40fd4b118aa6 0x185c30e843d0a5a 0xecc64d823917de 0x5c101855316da) (w 0x454398897b0006 0x7ee1b7812f0eee 0xe8429682cb1911 0x154c1b78c1500ea)) (q (w 0xecc00b812f022a 0x4bc08a877716da 0xdbc3bb873103f6 0x1b3c59286ca83f7) (w 0x10f606e86c90da6 0x2042fe87310c5d 0x305600180010c3b 0xc6c6728aa51785))))) (q (q (q (q (w 0x2a965e683a100ea 0x2c8c31187310c65 0x3054552800f002a 0x30665f78138982b) (w 0x2fb42de81cb1851 0x2f340fa8221198a 0x44c3468c530a5a 0x342c31d80d90232)) (q (w 0x15d41e58ced0c0e 0x4542a9836f18b6 0x314e09787770756 0x2f324b8c57912e1) (w 0x318609781150e7e 0x1a4a644c3c70f29 0x19045ff4cd98012 0x10041b78c4f0c76))) (q (q (w 0x154c1e587770806 0xfec08a8b6c97ff 0x2c44097877707ee 0x1da46304b6d86de) (w 0x4fc5f7859e8ed3 0x186c4f882cb04a2 0xfec613863b0fa2 0x167a165c98f07ee)) (q (w 0xbd417e842904fe 0xe84617826d0596 0xf1c588801716da 0x4543bb855306de) (w 0x2ad404042cb825e 0x7ea55ac00312f6 0x154c1b7838311d2 0xeac1658b9a83f7)))) (q (q (q (w 0x7ec588c3cb0eee 0x36432f840683f7 0x44c0b386310cda 0x2ad45e68075178e) (w 0x2f0a32fc3a10636 0x94411c859f05fa 0x1da44c782cb0cbe 0xe0c00b83a10636)) (q (w 0xdbc0fd81150aa6 0x7ee588812f0eee 0x15d466188e91829 0xdbc08a84010596) (w 0x154c097877703f6 0x7a462983828597 0x7ec20182cb16ce 0x7ee3bb855306de))) (q (q (w 0xa2a165c03f01a1 0xec459a465f81a2 0xe141e58c890eee 0x1da61b7855303f6) (w 0x190464486750741 0x154c0fd8385070e 0x18ac0b0467586de 0x19d43b48c4f0c42)) (q (w 0x1ddc1c381150c82 0x4bc1b7855303f6 0x19d6136863482c3 0xec41c38bff1669) (w 0x154c1c283cb1912 0x1ddc0fd816106de 0x2dcc03a8ce882c3 0x30bc13483a107fa)))))))))) (q (q (q (q (w 0xdbc2a983850706 0x454119877707ee 0x7ee09781610406 0x7ea1d8c4d9166d) (w 0x154c1b78383052e 0x1d845f28d0883f7 0x1d64088811b1796 0x1da631d868d0ede)) (q (w 0x342c1c3864119f1 0xf144f286070ed2 0xff41fb81fb0836 0x584101823307f6) (w 0x1ddc2a9836f0afe 0x2d8a0b0c12f022a 0x264a0fdc16106de 0xdbc5484203996e))) (q (q (w 0x1eca2bfc1610467 0x25e409c81a50346 0x10ec59147698aea 0x40078015190a) (w 0x80c31a49938102 0x1634251852d03f2 0x5820fcc43b089a 0x11142254203853a)) (q (w 0x33c20fcc43b03f2 0x2ad609c82850346 0x264a588c3ab1669 0x2c424c9c6010c4a) (w 0x5844c68b1186de 0x2c8e3bb857f03f6 0x16545f689ad1569 0x11443b484a3092e)))) (q (q (w 0xeac201863b0d1a 0x4f416582888ed3 0x9243e889f1034a 0x111465e89bd0b7a) (w 0xe840fc876901ce 0xc101838700ea 0x18ec2ba81fb06de 0xeac0b0898d0806)) (w 0x2c8c62786150afe 0xfcc5530eee 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(4,119860593524869),(5,9664757776),(13,6789194545579405975685),(14,846777897163235461),(48,113260906021007),(55,1085481871150817420),(82,47725257070803648304480044921522610906126377481653878377706520594),(83,155037179830299),(88,1040433780048076967),(97,122610311659660),(98,8228040575630760312968),(99,508950742586228783),(101,201764276387884),(105,2576009637333004807194080471728132),(106,2028384578034299047804910132412420),(107,463926291117498400),(108,218259904036963),(121,10773132750418941878276),(122,10773348923201055662084),(123,10773348927599370608644),(134,810742502202318980),(135,1026915284316102788),(138,756652571858739241),(142,463926292795170823),(145,10846928735012546469897),(146,10847144907794660253702),(147,10847144912193109417990),(149,11678318759),(150,15436464295),(163,55528894382125),(168,56631426015279),(169,743157714217508914),(170,4279923881266553200681),(176,54981420556329),(179,220455974060076),(182,73752887558569537844977832),(183,454910295165706260),(185,33538796068897),(186,9445872508950864920789),(187,50583239294981),(188,102266259734690),(197,9445818464106941382829),(200,623995533130310267332200071364),(230,1783460090746355756),(244,69825901027369),(245,279808000370424894123485380652),(252,4612077878327837532179),(255,12081062043),(257,47834460626985),(259,32988905898004),(263,81919253856308),(266,846777897163456660),(267,522473088689348653),(271,101167217877125),(281,55531511930965),(282,30829748429675369062522886),(284,68725584339004),(288,9335097462319832735908),(289,1126004373065261234),(300,1139514621721690274),(303,9445872508950931742893),(326,13221773444),(327,13355991172),(328,14161297540),(329,1859716),(344,116561924366468),(345,125358017388676),(355,1687751),(367,224306412503116),(369,13758644356),(371,563003284902903825),(372,13892862084),(374,62128916897829),(375,14698168452),(376,119860593524899),(399,38387453479846891496267846),(401,224854020571180),(402,563012082607079492),(408,9076843046387410591910),(410,16040198287),(420,30239724142609),(425,9003096605238333579460),(436,131956429430928),(437,1071984270166769830),(445,75566940623001157042340018),(452,50583239688212),(456,990910679573102740),(460,9261364524272049627284),(472,9408924972660920434886),(477,1126021967399051474),(516,12913288357382778961998),(533,572013783833829438),(534,9408924968811891458255),(542,734156016010969188),(546,37782953708079925550268453),(556,1062977070777794724),(559,222652312633348),(570,32989040254996),(572,55531042119757),(582,508950742452011053),(583,522473087817113636),(584,261235719173980169),(585,53330475032593),(595,495452588557656105),(602,633898146676441616215547707565),(606,1080994217999302828),(607,1135039063399170220),(608,1135037413527748780),(625,77380144848956864486310063),(645,67627347927127),(653,54429382639636),(654,62129185644621),(667,68725986926624),(696,4280131070491999248425),(702,69825297096763),(703,50583374045225),(713,77078319285472674971369662),(721,4685936918815998140457),(726,1153060608667254972),(728,6644228134),(742,1153061708313116862),(743,1135032458745126981),(753,213856219611140),(754,1148555905367113890),(755,216055242866692),(756,218254266122244),(757,563000536660877332),(758,213858904293420),(759,216057927548972),(760,224851335888900),(761,4280131069391414001684),(764,3252489),(765,3318025),(767,3219733),(768,3252501),(770,3318037),(771,3350805),(772,3350811),(777,311989906333457107688207253520),(778,3350817),(780,3219749),(781,3252517),(782,1927051767851142243672904022769668),(784,3350821),(786,3252519),(787,3285287),(789,3350823),(790,14646976032994075500562),(791,213861052039244),(792,217707194990636),(793,216060075294796),(794,222105241501740),(795,224854221955118),(796,220458121805900),(797,222657145061452),(798,4575067281746565644332),(799,3350845),(800,5839142919),(801,3350847),(802,14647097629632178044934),(804,3252549),(805,3318085),(808,11275370536),(809,224307217989731),(810,217709342736460),(811,222108194734179),(812,250091091644622525645348741157),(813,15053110685878018850874),(814,33853465129440271045066768),(815,1297089473267761168),(819,3318109),(823,3318111),(824,15301902436),(826,1819488887966720044),(827,16912515196),(828,17046732926),(829,16107208816),(831,1081398),(832,3285357),(837,15436120166),(840,15033466976),(841,12080676916),(842,1098981675319574697),(843,486444288650321940),(844,4949474988140540958171541778694204),(845,4645206653715735568190285802274876),(846,486444289657053225),(850,454900949786730537),(856,56630687752199),(862,1148557009375518910),(864,287220224957064504800886964228),(870,309514329703929954547395837996),(876,287220224957064504802296365062),(882,62128782958640),(887,563012082606710825),(893,454889953395122181),(897,563017031214735420),(903,37936372719621),(907,14228160596),(908,1081430),(909,633901773896676373164203933900),(910,68726255394893),(911,68727060865041),(912,15302557813),(913,1035926876180766772),(914,218259367059460),(915,1144039658134085701),(920,52232641462351),(927,56630687997959),(933,67627347927078),(938,9335178535360469409973),(942,77379738772830983683883104),(946,4280099542544755081293),(947,9335137992514435580052),(952,56631157776466),(953,846777897163497605),(954,69827377741886),(955,6308946005),(956,4612208495363965493316),(957,69825297276990),(958,108313439240333),(959,56629546901542),(960,6912983127),(961,4280086028997496553522),(962,572019281995948094),(963,5192923313021008769871601545658436),(964,8254898231),(965,8523595831),(966,6308945971),(967,77380587570808037050065044),(968,4161200181),(969,9445881522748330311893),(970,50583374045204),(971,572025879938170940),(972,8744711522236567945300),(973,60480052568134),(974,9003002018649834406069),(975,77077913186856835860447374),(976,192970331111500),(977,977373484559269928),(978,9408979022454189686972),(979,77380661380308377741394082),(980,572025878461669447),(981,69827377872990),(982,30240126828564),(983,69826371108947),(984,62126567981073),(985,69827377872958),(986,9445881522748867313852),(987,990910679573217461),(988,31131795439656287464644612),(989,69827176415287),(990,9408979022453115945148),(991,9113790554088039424148),(992,30240126607365),(993,76473782561661419192287373),(994,5132068673494926788620288161873952),(995,9445872508951536042172),(996,91813382119474),(997,139104663273524),(998,1143996227424780340),(999,1080945831702069300),(1000,3320765255823988736044),(1001,140754468692149),(1002,101710597357608),(1003,9999908916),(1004,1139529467276443796),(1005,101708449873960),(1006,1153060609002676412),(1007,1153061709319676085),(1008,9335151480773329436820),(1009,9003002016999425859732),(1010,522474188402360356),(1011,1044936279962443912),(1012,1153060607592603709),(1013,69825498669118),(1014,522464290582978580),(1015,1153061707440652496),(1016,1153060609606820021),(1017,572019281996062790),(1018,69825297309758),(1019,454896551270359060),(1020,69822679760934),(1021,118759605215365),(1022,201766424133708),(1023,33854018585810625662386222),(1024,604184865318429929673027035174),(1025,13221101638),(1026,572025879938302012),(1027,103912372101168),(1028,9445881522749001547998),(1029,3136320334185749331972),(1030,1013428677709955220),(1031,1067421839351775292),(1032,636377652609971868687901425812),(1033,9002970490152766119957),(1034,522450545815232548),(1035,37783212016548400624795684),(1036,572010484829143110),(1037,53332488618001),(1038,9335097462319832473764),(1039,34088551882790),(1040,139100905914530),(1041,486444291267928132),(1042,454892702644117542),(1043,51682885673030),(1044,572025879938302044),(1045,69822679785510),(1046,454917442998018089),(1047,1080989263283986486),(1048,62128917282848),(1049,633901471333153050184327495884),(1050,9408965512754617868478),(1051,68723033899040),(1052,563017031416160301),(1053,314474553411877580654560903217),(1054,508960090515308561),(1055,103915996954786),(1056,114905475416096),(1057,68915413068365789632299028),(1058,38387896282777701094899756),(1059,125350030385206),(1060,4612235521359776161861),(1061,51132458647620),(1062,53332488224785),(1063,554006529867948052),(1064,495452588020785190),(1065,554006533089566788),(1066,77380661402821424854696098),(1067,68725651431484),(1068,4612208486567402569788),(1069,55531042111558),(1070,9261364506677514371220),(1071,140202498285778),(1072,508962286787174438),(1073,990895282047819909),(1074,240189082819664412155060797484),(1075,8560320698775009263749),(1076,69825297104947),(1077,4280081520999218651204),(1078,3394583752918373408805),(1079,9445881522749001547966),(1080,3691421734),(1081,5570486310),(1082,972894631594852533),(1083,5839044659),(1084,4612235521361185644636),(1085,563017031214735452),(1086,563013731270230067),(1087,8892267487367984693388),(1088,1031445275444158597),(1089,1144006670839177256),(1090,1148553160883421371),(1091,72543814246061062355009672),(1092,936828446616682629),(1093,139102718173394),(1094,120960977436820),(1095,4612235521361185251373),(1096,311998672410875029833604776012),(1097,114358941237381),(1098,1135011022027194523),(1099,32988100558865),(1100,522476937181290532),(1101,7859141737249454235781),(1102,9445818464106941358256),(1103,60480052420678),(1104,60480052453446),(1105,1148539964663128218),(1106,936845491261546632),(1107,572024230469492830),(1108,990895283725566097),(1109,631419243840446821342454792354),(1110,9445881521099733999806),(1111,35062907538965853551075369),(1112,846777897162416149),(1113,38387490413869084560539692),(1114,56630419439654),(1115,9002983986656991133829),(1116,67627347927110),(1117,9445872513900344090685),(1118,9445818456959444779215),(1119,8117540287061851127940),(1120,9076870067985174544455),(1121,4612208498113348403236),(1122,103366442524836),(1123,62126970511368),(1124,62126970707985),(1125,15302295669),(1126,56631627538470),(1127,69827377725500),(1128,572019281593294880),(1129,121504558719036),(1130,572025877991931983),(1131,4949452701291341344350569797271588),(1132,120958897053844),(1133,56631157776422),(1134,16913170549),(1135,125355601207437),(1136,9445872513900143747260),(1137,7382818903),(1138,8855473099851636269140),(1139,131948912369735),(1140,6912925778),(1141,8275537590122398565086339147382825),(1142,609139043659283615057878253734),(1143,77380661366797578926538918),(1144,1022420481855627428),(1145,9408884439714182512806),(1146,13221101576),(1147,1022418282630906004),(1148,9408911461862038323366),(1149,43985028849681),(1150,62129655119889),(1151,60480052453414),(1152,8449437547608159715461),(1153,9445881521099733065791),(1154,572019282331623472),(1155,9408965512753543889007),(1156,8892344050210917417096),(1157,990895283188695173),(1158,53331481591816),(1159,9335065929974743187604),(1160,1153045214430691423),(1161,73752444949314401467441285),(1162,4949452701291341344350570267058274),(1163,9445881518899099295799),(1164,633901773896662832675353378978),(1165,454896551270432809),(1166,9003002017000365129797),(1167,8412706192894945697940),(1168,563009333827960868),(1169,62128917086216),(1170,9445881522748464619742),(1171,6789217039383924539477),(1172,382843355748802580),(1173,9445881521099398504638),(1174,9445881522749001416894),(1175,1837530776884428881),(1176,508967237811044429),(1177,495452590638030889),(1178,1148555356550946997),(1179,62126433837088),(1180,4575301489820795904048),(1181,37480722248671019093557292),(1182,4161200147),(1183,522470889196527684),(1184,522468140014780493),(1185,5570543671),(1186,9445872510600199241915),(1187,4575211414528975290444),(1188,4575220423377497473100),(1189,604186376438680351033762660500),(1190,1139548160517644476),(1191,463924642386993193),(1192,1139529467276443829),(1193,77380587633871627382005948),(1194,30239925542919),(1195,1144034165945630846),(1196,130299712094288),(1197,792728651904958600),(1198,55531511914516),(1199,572025879736918076),(1200,1567320846489067599),(1201,62129789739056),(1202,131399223615536),(1203,563012082338537504),(1204,9003002018649834405909),(1205,125358017388685),(1206,8117540287063797498004),(1207,8412706206641659805877),(1208,4612208489865736052791),(1209,563013731270230075),(1210,604183656060510370532804591764),(1211,508963389318750249),(1212,69827176046639),(1213,391858250309730311),(1214,90712461066248),(1215,4280131069388460826629),(1216,13429788193594314162225),(1217,463909248687333417),(1218,3691388975),(1219,247725470584791078),(1220,604183655986736918782690312340),(1221,563013731270139949),(1222,68726255427661),(1223,68727262117947),(1224,68725181653069),(1225,8052403845267340501515722574438418),(1226,522476937315917860),(1227,59380540940324),(1228,287232617885737251576437850116),(1229,56631426277455),(1230,77380661294669605875671081),(1231,77380661380308928101482672),(1232,522476937315917892),(1233,522473088353935396),(1234,77380587498732848476881044),(1235,307042983687456031321362907180),(1236,69825297104955),(1237,8523595835),(1239,134702322122836),(1240,3726679202636424126496),(1241,9445872513900345000045),(1242,4612208491514063855652),(1243,4685909891720273322016),(1244,563017030409003053),(1245,69827377455136),(1246,563009333827764284),(1247,53331616120840),(1248,66498779337639293068157076),(1249,68726255132717),(1250,22542538678277),(1251,1026940575633997924),(1252,633901773564598946092073427106),(1253,91812442480648),(1254,53332622827552),(1255,9003002017000365523125),(1256,42208120860549129477021778894513766468),(1257,454893802491289620),(1258,14610325770565971460142),(1259,572024229395554366),(1260,69826370846779),(1261,77380661434359820882550991),(1262,77078097884011393944436902),(1263,1148557009375109293),(1264,1085481321462112396),(1265,9408979020803512697013),(1266,1837521980522930254),(1267,33853944789827131569438764),(1268,15053047628335000698926),(1269,9445818460806795624557),(1270,69826371108919),(1271,563017031416061997),(1272,222105241526313),(1273,69822209974304),(1274,121510330073174),(1275,119860593524822),(1276,1148540515157377110),(1277,73752887702699019840430248),(1278,4648863265240792809516),(1279,9408947493957323702462),(1280,38386863166017186210103340),(1281,68726255476821),(1282,76473561164703735578198178),(1283,55530034888709),(1284,463926292258414633),(1285,936845489248256133),(1286,73752887684684622807072900),(1287,1085481319381696648),(1288,9445872508951535780027),(1289,1026940575633998021),(1290,7859141737249454276770),(1291,633901773896676362166604251298),(1292,633902378211985201893505482950),(1293,906210194089666827543604756526),(1294,563012082606932016),(1295,77078245480477032680317118),(1296,1080987069898653895),(1297,53332622442513),(1298,2353007130746649177393034370105365),(1299,1098981675520925859),(1300,9261364504478491115668),(1301,1134960438653132854),(1302,563013732344234075),(1303,68722698330144),(1304,9076843046387410583720),(1305,98967322140813),(1306,77078319244940828349309135),(1307,990904630581035153),(1308,9445881522748665798861),(1309,9445881521099734130863),(1310,9408924944619749523601),(1311,906210194015744717419274641447),(1312,53331616104480),(1313,68726255534157),(1314,130307430326404),(1315,463924644199129120),(1316,2990405),(1317,56628540227631),(1318,56628540227591),(1319,56631426162767),(1320,14462814868921438027822),(1321,32988368994321),(1322,722992045518114597826852093956),(1323,563017031416119349),(1324,1827015),(1325,572025879736934455),(1326,563012083211083824),(1327,628950013518160410181986140286),(1328,7584186385),(1329,9335065929974743072916),(1330,9445872513900143747292),(1331,563012082606833717),(1332,563012082606833724),(1333,563012082606972988),(1334,55531042029576),(1335,1067416890140016708),(1336,62128917299232),(1337,972878686729674885),(1338,508966138030718993),(1339,62129319985231),(1340,495452590638030895),(1341,56630687957060),(1342,108308808261712),(1343,604184865318294815096062640276),(1344,936845491127328904),(1345,76473782561666368001245357),(1346,9003002020299101733012),(1347,7859159753297432559764),(1348,1148553159809392751),(1349,73753367372096930460377261),(1350,572025878663045180),(1351,62128917299292),(1352,55531511914578),(1353,9003074085041173471396),(1354,152288400883788),(1355,1247550429136035916),(1356,756696556351094920),(1357,255042851801764045095341965316),(1358,37480832969667857997201445),(1359,436899747497435168),(1360,563003285842878496),(1361,563013731270107168),(1362,11419275120998093255985069054222707026363991244804),(1363,9003002018649834406021),(1364,9445881516150320775343),(1365,1013430876733325493),(1366,9408924968812025708689),(1367,9335137992517187502225),(1368,1031427680908943508),(1369,9445881521099398504670),(1371,8892118853186917335176),(1372,633901773564567414845756317716),(1373,9445881516150522241214),(1374,1148550411231887568),(1375,77078097838972647616594086),(1376,9445872510600803426485),(1377,73752924596187168735658117),(1378,1153061708313141438),(1379,1153061708514320574),(1380,140204712927413),(1381,1148557009711145135),(1382,72846488539946319787458735),(1383,55531042127892),(1384,69827377741879),(1385,8302007727800557535380),(1386,37783470284472382948671549),(1387,572025878663061559),(1388,562982942461566996),(1389,4645206653715735392532303786188850),(1390,671100120179580978),(1391,43985163067409),(1392,572010485164728400),(1393,1153061707440685264),(1394,77380144857966262831538351),(1395,138554573168781),(1396,9003056070092773687460),(1397,9039976579837755703462),(1398,69823015346224),(1399,1153061706366836926),(1400,9445872510601273245907),(1401,9445872495206566863053),(1402,8523276338),(1403,8523276341),(1404,7584202769),(1405,1135039063399170237),(1406,62129789599785),(1407,563013728652902436),(1408,936861434247258248),(1409,1085480221950484616),(1410,9445872508951536042165),(1411,1148557009375502517),(1412,9445818463007429746864),(1413,1062977070777794597),(1414,128108541542441),(1415,77380661380308926557970608),(1416,38084705520616068967211084),(1417,62128917037073),(1418,626473226745130336672335659056),(1419,8707908163813708046500),(1420,9408979015306290380975),(1421,1148557009375502556),(1422,9335065929974743187652),(1423,1148557009039925461),(1424,959367887847833764),(1425,567522278364586025),(1426,1148550411634647206),(1427,51682885427238),(1428,981901280825409620),(1429,1013429776952729733),(1430,14228299860),(1431,8449455565305607004329),(1432,463926291520200745),(1433,8892371076208741654664),(1434,38084705520614419699744844),(1435,9408911461862038323398),(1436,310770916827136005),(1437,1837528577726980174),(1438,9408924972660920205478),(1439,38386715538020300621275180),(1440,604186074354943536044875022504),(1441,1842018980395655174),(1442,4612208489316181639228),(1443,9408979025753060155582),(1444,1148557008301613246),(1445,51682885484599),(1446,71939646596761015184359593),(1447,1080983771162443888),(1448,20771662175341759998300098717779378182),(1449,1139543212245655733),(1450,15053110685878018891834),(1451,4612208486565254938669),(1452,138551150149807),(1453,391858251249369095),(1454,69825498636343),(1455,94295721558761235432551552061230400021311083922898948),(1456,27203708975712865310138412),(1458,14965989458),(1460,69826371108951),(1461,9002961468658854166676),(1463,9335178535351878426641),(1464,59928753053766),(1465,3320805793169309999122),(1466,1153061705090981983),(1467,130306356584580),(1468,572025879535558743),(1469,69827176546359),(1470,8781695141208057847974),(1471,38085295888482371839295534),(1472,77380661294717437517594704),(1473,69826572378191),(1474,8855504633851362640020),(1475,9445881522748867125436),(1476,9445872513900344942653),(1477,9261364524271848161428),(1478,1153060609606721597),(1479,1153061707440685272),(1480,936844941103079560),(1481,114360954724497),(1482,1153045214430691535),(1483,37480131907821365780660300),(1484,563013732343971899),(1485,38084705520614419699769420),(1486,9076870068535266394318),(1487,59928753053704),(1488,563000536661000252),(1489,5111711951823245056944558981087273),(1490,1153060608130326709),(1491,8194405478246155261184816139681842),(1492,77380587588826833874288788),(1493,32988906012692),(1494,56628540252201),(1495,235235811505279897966051762182),(1496,4280099517803394138117),(1497,9408979023553500029150),(1498,56628540227625),(1499,121510263562405),(1500,33539064520742),(1501,463901001477644326),(1502,60480052543575),(1503,60480052568151),(1504,604181237950323938583386914886),(1505,4649011904371877331020),(1506,121502545084448),(1507,3691298835),(1508,4612235521359306440781),(1509,13503584176538181550119),(1510,234198726703366148),(1511,47834460708872),(1512,88255274414892394825711620),(1513,14315123789751604518916),(1514,9408884439712303276198),(1515,77078245480481981489201327),(1516,4612208498113348337700),(1517,981897982155816976),(1518,563003286044188752),(1519,9335178535360133865660),(1520,1153054010859307213),(1521,62127776063527),(1522,307043285955912527111399260236),(1523,563017031415988269),(1524,69826371084375),(1525,69826370846775),(1526,38386900045993434027507756),(1527,10773389486384832880644),(1528,1022438075987951764),(1529,53332622811168),(1530,2353026939601072323791944402976812),(1531,1035920832222511120),(1532,30829305680793252013326340),(1533,2140029502323630850052),(1534,201761591705604),(1536,21103766337813157110295239067227537412),(1537,1026913079789002789),(1538,1134986279256858705),(1539,2353007120167293719528285115924486),(1540,1008926177124515936),(1541,3320765255821304053764),(1542,1819487238497837088),(1543,53332153065540),(1544,463926292795285545),(1545,4280099517803394310164),(1547,130306893258900),(1548,722989929860829607499663720452),(1549,3542193746401240399948),(1550,572024230469533775),(1551,51682885648463),(1552,69824827506767),(1553,47833319546887),(1554,572019281593335895),(1555,1783478785128718412),(1556,13503521126143398363185),(1557,9076870067985173766183),(1558,1153060608667295932),(1560,9076870067985174806567),(1561,572025878663061566),(1562,34156176249234388490338350),(1563,178674532204588),(1564,42540468506037651653624066730575183920),(1565,9076870067985174872230),(1566,1004359347591372841),(1567,463904850171043881),(1568,463901001410486280),(1569,309519165997544756920166334510),(1570,314467600464826564936581947410),(1571,9445881521099197178046),(1572,1071984270166507591),(1573,56631426146372),(1574,274745968568901640),(1575,123315119636700629517918293),(1576,4280086022948034895910),(1578,26391030841361),(1579,810742502202318997),(1580,572008833883758630),(1581,15053115190025522962517),(1582,563003286044237904),(1583,55528894341140),(1585,1153061709319823535),(1586,6789217039383924580437),(1587,563013729055580196),(1588,110621361583211282659147854),(1589,572013782222954537),(1590,37782252628212985899728942),(1591,4612091385279905505326),(1592,69825901371479),(1593,161082346160172),(1594,463922444504588329),(1595,563013732344225877),(1596,34088820334630),(1597,572024229798355023),(1598,69825901322327),(1599,200664764760108),(1600,8855247863792020127785),(1601,55528357437448),(1602,4280099542544754745349),(1603,4280099542545560346656),(1605,4686036006805369921598),(1606,4501528025423478710291),(1607,143617668984422448746939432964),(1608,62129655521321),(1609,62129655382057),(1610,62126568210473),(1611,508950742519177263),(1612,9445881522748665929948),(1613,563013732344258651),(1614,15053106176229332729888),(1615,563013732343963701),(1616,310776963000320006),(1617,563012082741321813),(1618,68727060545581),(1619,508967236401504301),(1620,4575224926977527496780),(1621,1135033558256771154),(1622,55530706542662),(1623,68727262249019),(1624,436895898468458528),(1625,34155475169369098174210092),(1626,252556392626012362523747344390),(1628,4612235521361185718349),(1629,6375989316),(1630,222109872152620),(1631,6641476428866808873001),(1632,61027056541743),(1633,4612235521359440683085),(1634,26391030702085),(1635,35061062616829162982375430),(1636,14026309640),(1637,463918594536169513),(1638,1148557005347881014),(1639,62129655373895),(1640,29140078370836),(1641,490917101146767368),(1642,901257829432690471489281269780),(1643,572019281391763503),(1644,981897982156111924),(1645,69825297080375),(1646,9408979009251392127030),(1647,633901772789340233607259136054),(1648,1148550411634647238),(1649,9261364533069216522436),(1650,3689794720588882346055),(1651,9113790580479540109508),(1653,13429788191944442880044),(1654,1783494178157273166),(1655,1139536064882180192),(1656,222855504012169952133688647686),(1657,1157564199972110390),(1658,247724370938896420),(1659,382836208453361669),(1661,319793509916024868),(1662,54407786769205916978675764),(1663,495452589698506793),(1664,563013732344234035),(1665,66497561474192870334038068),(1666,1157565308946219104),(1667,43985028685829),(1669,10182850455257231966229),(1670,9372085538152712339582),(1671,3320805793170048196626),(1672,405371800923971602),(1673,11510708198090804806383843355775995370352109084722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743594,get4 s2743594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b42cc82490c59 0x17a44bd84470892 0x7e44c98387054e 0x2c8c20185750caa) (w 0x154c1b7857f0756 0x5844c681150eee 0x2cfc5e141f9825e 0x7ec07389b483f7)) (q (w 0x24f41d0831b053a 0x7e44c6855306de 0x1ddc1d583c702c2 0xdbc0fd80a48597) (w 0x7e44c687770aa6 0x1bec0df873102c2 0x113c4bd843b179a 0x1ddc1d583c7022a))) (q (q (w 0x80c1c382cb025e 0x125c251855306de 0x2962bf859502c2 0x45405280150c39) (w 0x4bc3bb83ab131a 0x80c1c3857f0596 0x2962a9816106de 0xe1c052897f0c39)) (q (w 0x15fc1d582cb0406 0x4543bb855306de 0x2960b0898d025e 0x4743b28c851535) (w 0x154c1b7843b1412 0x305c25e41f982c2 0x2f44f185af061e 0x1c542c082610597)))) (q (q (q (w 0xef437680890ace 0x110408a87130afe 0xff4223c0a502c2 0x25fa30ec12f0eee) (w 0x952316c6fb1302 0x9a42288255830e 0x20416b893d0266 0x342c5e58afd0c5a)) (q (w 0x1a346068203070e 0x18ec303863f0d06 0x106c20e83c513ca 0xfdc30e81f90afe) (w 0x154c1b783fb07fa 0x2940b081150eee 0x294389461d825e 0x1bee004867e8c5b))) (q (q (w 0x1c42223c12f088d 0xe1c649807b0ece 0xa8c23c82ff01c6 0xdbc3848ca91346) (w 0x187405281610aa6 0x1ddc201857f0756 0x32fa3b3c62d088e 0xbfc64986fd155e)) (q (w 0xef465482a308f2 0x100c31687670dea 0x4542bf83ab088e 0x2940b0877707ea) (w 0x19b2223c61d025e 0x101c136826902ce 0x1d940738529044a 0x154c1b78ca91346))))) (q (q (q (q (w 0x111c30e80a502c2 0x2e8a0b3c7770756 0xef41d5816705b2 0x187405287770afe) (w 0x16042b382ca814b 0x2434542cb84c2 0x18b604482ca88f3 0x1d9637a8751077a)) (q (w 0x15bc13d86cb04b1 0x1c6c27f8bb30b9a 0x169c3de8433060a 0x1d9e2c085670baa) (w 0x22457e872713a1 0x154c0b383170642 0x45430e87650ece 0x15fc1de83ab03f2))) (q (q (w 0x5842208447014a 0x59e097877707ea 0xce426184d91901 0x17542b784331766) (w 0x1d940b387010df2 0x15fc1de83ab03f2 0x1ddc1fa8115014a 0x187409781610882)) (q (w 0x31141c340a5888e 0x9bc0f4893d0406 0xdbc22380a50806 0x4bc08a87770aa6) (w 0x45615a83a0814b 0x2d0c0b0c1ef16b5 0x120c2b58a7e82cf 0xdc16a41f98202)))) (q (q (q (w 0x80e1d387fa806f 0x120c07e84af08b1 0x23dc1228698888f 0x12be080856b042a) (w 0x15fe16c82db080d 0x19e230ec0090ca1 0x215234cc21501fe 0x9ec55447279476)) (q (w 0x5e23b3c2590ecb 0x2b2c42a476984f6 0x14fc07c830d097a 0x86410a87b50b56) (w 0x1fee2b385811562 0x158c5d984ff1751 0x16042d585ad0a5e 0x14bc3df497f8866))) (q (q (w 0x59e1b781668f7f 0x260613689850511 0x264e4c78aa30c69 0x1ba436b89ad9302) (w 0x26044c985ce936b 0x154c4da81f9108e 0x4924dac29500f6 0x24f45e3826d11d2)) (q (w 0x180431280810006 0xb24e8c017184e 0x2a6e07f8a7f8096 0x2d5c30d844901e9) (w 0xbf42928c270412 0x1b54127859f0b36 0x67c1434aa98dd2 0x1c4c12789930516)))))) (q (q (q (q (q (w 0x264c37f4aaf8dda 0x154c55781671302 0x107c16f863b0f2a 0xe0c1fb83fb05ea) (w 0x28a4c9c55306de 0xdf43518047074e 0x59c4e84aaf80f6 0x106416f8aaf156b)) (q (w 0xdbc1c183f707f6 0x167a557c0cf0aa6 0x1bb43898acb849e 0x167c13f87889647) (w 0x1bfc5b1ccc3167f 0x154c1b7838305fa 0x330c59f842896cf 0x2cfe4e882f505fa))) (q (q (w 0x80411587db0dd2 0x2db62a9836f0706 0x2d5c10484490949 0x2c8c127859b0a4a) (w 0x1a0c55a87db0e26 0xfdc1fd82df0c76 0xdbc1c1879516da 0x1b5a5d1c553014a)) (q (w 0xe0c05286e9167e 0x2cfe3ca855306de 0x2944da88310e21 0x1e542a9836f0706) (w 0x11c54d867e936b 0x1ec4da80cf0d46 0xdbc1c182950f2a 0x29431d89d10aa6)))) (q (q (q (w 0xdbc1c183f707f6 0x80459f87950aa6 0x1c4c257870a936b 0xe0c17e8b62895f) (w 0x26d254dc55306de 0x154c1b78383052e 0x2cfe2928208936b 0x125c24f859b01ea)) (q (w 0x1c4c5918711049e 0x2aa255acab50dda 0xdbc1c18017155e 0x1f46874aa98aa6) (w 0x2aa417e8b2316ce 0x26d41fb89930852 0x2941b783830f2a 0x2945b649938aa6))) (q (q (w 0x13b455a49b58f2a 0x309c16f8ba30c36 0x5c1fb83fb014a 0x1e542a9836f0706) (w 0xdbc1c18297136a 0x12ba4c9c9930aa6 0x1ec05286d7053a 0xdbc1c182950f2a)) (q (w 0xdbc39844af8aa6 0x17b413682288e63 0x2045e685fd0066 0x118c1918652936b) (w 0x2f1c296826d0886 0xe844da8075127a 0x2f0c1d98c9b17ce 0x263c25784438e62))))) (q (q (q (q (w 0xe0c00b82011326 0x12be3ca855306de 0x23dc22d847f1955 0x1ba42e781010ad6) (w 0xa5403d80a5095e 0x1e542a9836f0706 0x2a6c33789ac895f 0x154c16d82d9080e)) (q (w 0x154c1b7894085b7 0x110c3ed44af895e 0x5c1008993014a 0x12bc3ca836f0706) (w 0xe0c14b8553131e 0x2ba22e7c55306de 0x8ac374494188fe 0x12be2e784af014a))) (q (q (w 0x1c322e7c0090ced 0xc8422c846708fe 0x11245e1870b0636 0x1494290820901c6) (w 0x93c24a859b0472 0x29436b86ed1646 0x12bc1c182951326 0x301a4d6c55306de)) (q (w 0x93c5ab82090892 0x1f40b081ef1596 0x154c1b78383070a 0x264c05289ad0886) (w 0xdbc1c28383002e 0x2c8a221c553131e 0x264c22182fd05b6 0x154c1b784af0706)))) (q (q (q (w 0x301c0be828485b7 0x15fc5cd44438412 0x118c09249ad8ce6 0x118e112822704da) (w 0x26d6123824d0c69 0xecc29684630741 0x117c31489ad0767 0x1f40b3816103de)) (q (w 0x29416d87130dfe 0xe141c180171326 0xb6e1b78553095e 0x2e9a257cb3f0b35) (w 0x24f41d0846304d2 0x118e040800300ea 0xb6c2c580a50dae 0x18ec3ca80170402))) (q (q (w 0x189430083f707f6 0xdbc1c182a3184e 0x1dcc33f49938aa6 0x118a4d6c22b04c2) (w 0xb6c100858b014a 0xfec31d8795002e 0x309c312860107ee 0x154c1b783830546)) (q (w 0xa8e16d8993135a 0x24f411480331941 0x274417e84fd0502 0xe843738831083e) (w 0xe0c10082db160e 0x1bac3ca855306de 0x29436b80a50dc2 0x98455848318546))))))) (q (q (q (q (q (q (w 0x344c49e49938e16 0xe0c1d0858b00ea 0x2dcc1b785530f2a 0x154c1b783830742) (w 0x1ec15188311326 0xa8e16d83f70f2a 0x20c606f80db0435 0x96429f827b1259)) (q (w 0x20c455889938436 0x1b7a4d6c1010ace 0x274605286eb1592 0x26b447b85a108b9) (w 0x8ac2b381011562 0x26b647487528b43 0x96413d88ad0ade 0x16843a385d50ff6))) (q (q (w 0x159c11588310b02 0x11fc47487628b43 0x1d6c08088f708b6 0xdbc4e8822b0b42) (w 0xa5403d856707ea 0xa8c11983850706 0xa8e16d855306de 0x16bc02780510979)) (q (w 0x9ec5eb45a1817a 0x1c33f47fb8ade 0x5e402a867e93a3 0x274405e80b90152) (w 0x2f4025867e93a3 0x154c68883829537 0x1bb403e83f706de 0x2aa62a9836f070a)))) (q (q (q (w 0x1804312816708c5 0xdbc613863b05be 0x2abe1fb83fb0aa6 0x5c2c580a5052e) (w 0xdbc2a983850706 0x2aa616d82a31552 0x76430981f11449 0x158c61c81c5039e)) (q (w 0x9144238cdf1522 0x1c242ea83e912fe 0x1ec1c183f50dda 0xdbc2a982a3070a) (w 0x26b2309caa905b6 0x17544bf88210ff6 0x8cc3a386c919de 0x154c1c2807b07ea))) (q (q (w 0x2aa416d858106de 0x10fc05888aa8467 0x96c13182b50e46 0x1ec1f4897f0742) (w 0x1024d6c5d50d76 0x2943728bcf03b2 0x23a41648c68944b 0x26b437a4ab58742)) (q (w 0xb6c1fa80a50daa 0xdbc2a982a3070a 0x2ad24d6c2331552 0x169c3738495144a) (w 0x1b7c2ea83e91932 0x158c2c080a506de 0x111c6738726956b 0x34143a684ab0906))))) (q (q (q (q (w 0x111e36385630b02 0x154c51283b31785 0x59c339857f014a 0x18a42f185f503de) (w 0x1f41b7816108be 0x2bbc42f8b4e8767 0x12dc0bc827b1692 0x169c12d82630d9e)) (q (w 0xfa44bf84331932 0x341422385630b02 0x178c2fa8ab50766 0x59c0b0807d0d1e) (w 0x2aa43098233135a 0xa5403d82db07ea 0x154c1c28383002e 0x12ac52f423386de))) (q (q (w 0x1d6c2b183b30eda 0x1c0455487511522 0xe0c00b82330e2a 0xfd42a9836f070a) (w 0x118a119c2a305b6 0xa8e3898677001a 0x118c16dc00d0ca1 0x9841658ab10dae)) (q (w 0x2941b782a300f6 0x18ec2a983c7077a 0x181c31583c50756 0xa8e1fd823313ca) (w 0x3340d680610035 0x2b4025827b1146 0x3fc3b9802d107e 0x22433b8007008a)))) (q (q (q (w 0x6ea00dc6e90456 0x16c0fa82690f92 0x1a7c19184c304f6 0x13dc0bc81bd038a) (w 0x2a43e28b6f039e 0x2ac435c86d70dce 0x2e41658495182e 0x98404489e30b5e)) (q (w 0x2d7a030c5670b02 0x1d9c4f141ad84d2 0x18400d43b38ba6 0x27941518387052a) (w 0xef41fa80a506de 0x107420d83c707f6 0x2cd200dc5530466 0xdbc66687130796))) (q (q (w 0x18600d82330756 0x189c1c38d0708c5 0x19ac336866f0bfe 0x101c1e582f705f6) (w 0x2942a9836f1786 0x6c03082330756 0x924143401b8e62 0x15ac080894080c3)) (q (w 0x111e0ec89388547 0x8cc1e583c71621 0x17d6043869288c7 0xa2c27e826904a9) (w 0x1a212ac1d90f62 0x2f405f882103b6 0x24f205fc04b016e 0x1a4a0d6c1f7035a)))))) (q (q (q (q (q (w 0x29436a837d0406 0x10ec0d642038036 0x2acc15386f90bd2 0x160437e8d030ba6) (w 0x154c1b783870dfe 0x17d600d85f4835b 0x174c559873f0df1 0x1a8412a86fd035a)) (q (w 0x1a4c00680bf155e 0x1aec1de83f50136 0x195420e841b0b02 0x279431f83ab078a) (w 0x1bfc05286d507f6 0x17d4101823308c6 0x1a20d6c01b0dea 0x23a437c420380b6))) (q (q (w 0x25fa12ac36f1632 0x210a2fac5d51042 0x17d43de807b0ac6 0x1bfc0d682551042) (w 0xef41fa855308c6 0x1bb400d86bb0466 0x78c0bc401b8036 0x29c03c41ad83ba)) (q (w 0xe1c00c85e9127a 0x5840f78167041a 0x1e6304855306de 0x29e35f882113a1) (w 0x1fec38682c30741 0xdbc3898581014e 0x8bc0d3827682cf 0x7643d8828b09f6)))) (q (q (q (w 0x1ec0b38b4284ab 0x27941e2865500f2 0x6c23183ab07f6 0xb0e1fa8233077a) (w 0x10ec2ffc24716bd 0x2acc0f9870d0416 0x1c4415385d30bd2 0x1c4c2c0838719ba)) (q (w 0x7cc2ff820a8c0f 0xe1c153843b0bd2 0x82c0f882768bff 0x132454d8245050e) (w 0xef41b785ff17ca 0x154c11983ab0caa 0x13c054817884ef 0x17fe41080bd0172))) (q (q (w 0x1afc13b870d0ff6 0x181c12a86a30b02 0xdbc1fa83bd0586 0x107432184630e26) (w 0xf1432a80790836 0x6c2a983fb13ca 0x19fa12ac2330756 0x1e412a8277810e)) (q (w 0xfec4f283c50caa 0x95600d82330756 0xfd412a827702cd 0x195403c8463077a) (w 0x6c1fd89e5078a 0x1c240b3c2330756 0x19cc5a1838684ab 0xeac5e1840705f6))))) (q (q (q (q (w 0x19a403c866284ef 0xeac2a9827712c2 0x95413bc36f02c2 0x6c119846302ce) (w 0x95630b80f482cf 0xf2c0b384191621 0x33ac27b42c38466 0x199419081cf0d02)) (q (w 0xa741e78ca91272 0xeac1de82fb19be 0x2c6438644078e26 0xb4403d82bd0bea) (w 0x10cc19c8407070e 0x1afc16187130baa 0xef41fa855306de 0x101e11981670832))) (q (q (w 0x106411982c304ed 0x6e00d840702ce 0x4042d041678e2a 0x98410c82150a8a) (w 0x22434c42c38ace 0x1e4380822b04c2 0xfec1e289e5184e 0x29437582330756)) (q (w 0x59c00d84630ede 0x16bc187805880f3 0x151407c87550b42 0x1a5455880bd042a) (w 0x8ac13080890ee6 0xef43a884078ace 0x118c3b780790466 0x17d600d80a50dd6)))) (q (q (q (w 0x1e42fa82770e01 0x8cc00d846302ce 0x33c41e401b8eee 0x59e19c8ae280f3) (w 0x8ce02380450015 0x9de20a84171811 0xa5438881f9108d 0x17542eb876a83f3)) (q (w 0x17d6391839c88c7 0x2c43fd85411155 0x9b440f460782f2 0x13ea304c4d71796) (w 0x71414446138992 0x23640bc462784da 0x68c092463f9042 0x198e5e3893d0c87))) (q (q (w 0x3e402c85450f85 0x85405e82190586 0x203a02cc7730ace 0x492161c457048a) (w 0x9bc5f58229034a 0xe8447482bf0dae 0x294627862b06de 0x1b5a335c5530036)) (q (w 0x6c3f081ed15ea 0x29433586e90ace 0x73c49c466b8112 0x316c15284d30706) (w 0x18cc2f385ef0d1e 0xcc09286230c56 0x8a423281a503ea 0xdbc1d08beb044a)))))))) (q (q (q (q (q (q (q (w 0x24f4201840107fa 0x2942a9801b04de 0x29433587db054b 0x17643c344658eee) (w 0x18ae13083e900b2 0x15ac10a88f70585 0x19ae26685bc8587 0x11042cc8b33105d)) (q (w 0x1dcc5528245107e 0x1c3433f800d008a 0x23a415f822b0d7e 0xff420085750742) (w 0x15d4661846506de 0xb0a336c5530036 0x211c386810108fe 0x8ac2a9836f11d2))) (q (q (w 0xdbc2ba866d070e 0xb0e232801b0aa6 0x28c1d3862b0e25 0xdbc1be82d7006a) (w 0x32a417b822b0aa6 0x100c20083fd0702 0x18ae16184650036 0xb242da8be503f1)) (q (w 0x20403a83a10a5a 0x18bc47486570bfa 0x100414b829d0c76 0xb0c232822b0806) (w 0x6c3158383002e 0x1c320fcc55306de 0x23dc22d847f11d2 0xdbc423856b0202)))) (q (q (q (w 0x7e41c382950456 0x224232855306de 0x7e63768777054a 0x7e4152c2a50eed) (w 0x29e09480a683f3 0x12044e484ff06d5 0x1afc67987110866 0x10405384470e12)) (q (w 0xb5c2fb82b50e1a 0x179c1d088e90e26 0x1f403f83cb05ee 0x19041c38baf00f6) (w 0x7e4052855306de 0xff41de840107ea 0x154c1b783830036 0xb260c282088587))) (q (q (w 0x111e2de8c290509 0x1764232c3550865 0x29416186d689ff 0x16640c280f48587) (w 0x154c2ba824f040e 0xe040fc801b014a 0xff4654829d053e 0x100417d82df0c42)) (q (w 0x296161801b0806 0x344214fc9790509 0x7e403e82c30802 0x6e00d80a50f2a) (w 0x29603e807f17f5 0x338a00dc01b0eed 0x299424184ab0ac6 0xb0e0c284fc83f3))))) (q (q (q (q (w 0x834105818301e9 0x6e152801a8b6b 0x248a152c33108ed 0x241a198c00f002e) (w 0x15405a462b87ea 0x19b607e881c8caf 0x24d2339c4dd08e5 0x213234ac1790bca)) (q (w 0x104427f4699819e 0x1c9e182843289ff 0x2992398c2f905a1 0x120c22b473f8bb2) (w 0x98446247558956 0x1dce25c81788ecf 0x2cbc478881d02f1 0x56c0af81a904b2))) (q (q (w 0x1e1e4c982148eef 0x19da3cac85310f1 0x2ddc22b47b1808a 0x22441f82148f87) (w 0x1e1e41887868f8b 0x1dde08087e70eed 0x116c22b802916ed 0x1f260cd81788053)) (q (w 0x8540fe80f902f1 0x1f9e41f87e18432 0x16c03480ad0199 0x47c234480f83b6) (w 0x1274621481d8992 0x210e2ac8382907b 0x13e2429cbe317f1 0xb243cc4fd0632)))) (q (q (q (w 0x13ac2e848c580aa 0x1d54022829291b3 0x1dde08084830eee 0x23c6272856f1765) (w 0x16140bc80b10ce5 0x9c414f49078a82 0x24d6261836a853f 0x24a249cc2bd0fe5)) (q (w 0x9a45b049618032 0x4b60d4812c92ff 0x1f424c9c111044d 0x12924d6c3cb0786) (w 0xd6c21b49d198fe 0x289605580b693c7 0x2fea52fc625184d 0xad449a41218242))) (q (q (w 0x2a6e1a884fa926b 0x2a960f081db02f1 0x17da554cc7301e9 0xce41684aaf8c32) (w 0x9a41368bfa9563 0x29d60ec8a74956b 0x138a33ac2690ce9 0x2b2612d8821035a)) (q (w 0x2b2450881ad1611 0x2fa508c4830956 0x11c35f867f010e 0x2b261a28ca8817f) (w 0x1bea571c28309f9 0x16aa37dc415082e 0x7fc1bd4ae99042 0x36c3aa86ce83ff)))))) (q (q (q (q (q (w 0x34e07480d286f7 0x1d5619783270865 0x1a5a584c34d11f5 0x217234bc2070fd2) (w 0x63408647e991be 0x2c4273847290bb 0x255a46fc56f02f2 0x5e2588c4d909b6)) (q (w 0x77c4524b2384f2 0x160c1ee85ae914b 0x24d60888934965f 0x16fc2dd826b1165) (w 0x1da613c87689667 0x2ada59ac11106d5 0x11f45494ab780b6 0x2d7e1a084269527))) (q (q (w 0x21825b0c45f1369 0x16143b94b638226 0x12dc1f885a68ee7 0x2db620a861c96cf) (w 0x2dce2d385411681 0x82236cc2710db1 0xbe449d4b7781a6 0x2e8e20a84789737)) (q (w 0x16b25d3c3050e35 0x1dce41085ab0ee6 0x16b25d3cba70b4d 0x2ebe41081790976) (w 0x7aa5e7c3e90ee5 0x39410441eb898e 0x218e043886297af 0x30ea5f3c0390279)))) (q (q (q (w 0x2cb20dcc05f0372 0x17544ed4b2d8116 0x228e20b88a293b7 0x20a2560c56b1581) (w 0x3841bd48298a9e 0x2d9e2b18b6686f7 0x2ec24d3c181134d 0x156c4474bb18abe)) (q (w 0x230e2ab88c2911f 0x295a34ac83f0d29 0x156c5654a578ab6 0x1f9e41887e69597) (w 0x1f823bbc22b0eed 0x158c3b947e1944e 0x289e2b18bce8ee7 0x2d5a5a2c5591689))) (q (q (w 0x15645e44b578ab6 0x6ce0d981b89793 0x2eea0dcc54f0b35 0x15742274bbb823e) (w 0x1661308058979f 0x2662331c0030cc5 0xafc67849998aba 0x2d462ad8b5097f7)) (q (w 0xfbc10c854b1381 0x270613080970ace 0xdea560cac11749 0xfa4203437b8ac6) (w 0x1dde2b18776880f 0x285a2b8c55f0ae1 0x246258cc92d1632 0x1b2413d8ba584f2))))) (q (q (q (q (w 0xc9c2384bff8b02 0xd1401e8c0a981b 0x7fe05581fe982b 0xb4a614c5730f75) (w 0xeca60ac2d1182a 0x2e9435e4c2f8826 0x30e62e9858118c6 0x135a4a9c9530f69)) (q (w 0x9ec46c4c3b8196 0x247c4d248d9882e 0x26961ab8432923f 0x247a1dcc3b9016d) (w 0x2f7a48fc26107d2 0x159c5c280bd0fd2 0x247c2ec826107d2 0x103c2058cd88fd3))) (q (q (w 0x73c0e28322923f 0x1f8612c87e097bf 0x206462c89350b81 0x1034218493587fa) (w 0x6345a04c4387aa 0x237a622c43f1526 0x145a46fc1ad096a 0x210614581bd1082)) (q (w 0x1f82627c0890fcd 0x25140bc47e18ace 0x23e24a2c56704b2 0x37407086d309b2) (w 0x314e004829291f3 0x316e2a085330b55 0x301e0b18247180d 0x1a5a630c64b0ce9)))) (q (q (q (w 0x3c4360469781d6 0x1b062af8c5f040e 0x10dc5ca8af3169d 0xbc0934b4f9886) (w 0x9340d185ef0c46 0x7543fb8289048e 0xf641f5861c824f 0x9e01383908fef)) (q (w 0x27ca621ca710dcd 0x174c3a84c5f837e 0x25405e4c7f8bb2 0x3a422f4c818096) (w 0xf541f28b28990b 0x12dc155845c9913 0x5f427e4c998aca 0x6ac0bc4ca1830a))) (q (q (w 0x2a402a87c88357 0x117c05c80bd136a 0x219a3e4c00d012a 0x285a655c43f0206) (w 0x1b0265bc54101c2 0x2b40344cbf936a 0x330e18082b2815b 0x14940f9866b16c1)) (q (w 0x836103820d04fe 0x15bc2ea84131631 0x18440684b198b02 0xa0c58a46118c72) (w 0x7c41054639848a 0x2d861ab8b28962b 0x24d2609c55f1825 0xe8a49ac3fd0ef6))))))) (q (q (q (q (q (q (w 0x17a2666c2270066 0xfbc5744cdd807a 0x13a423d4ae98aca 0x3ac44c820899bf) (w 0x339e0e9813e99c7 0xabc15582f10519 0x284c148839699d3 0x2fc2509c2f10012)) (q (w 0xacc5c54ceb852a 0x1c9418e89d499df 0xaa24eac3a316d2 0x12c38b4cf18c8e) (w 0x69c3bd4cf3817a 0x2da64ea8b69073e 0xfbc2c183790775 0x33e613789348777))) (q (q (w 0x35607580e501a9 0xdd428e82b70ca9 0x1c961cf83a30e4a 0x32042d0805119dd) (w 0x32061f78565017a 0x2ba206ac1ef01a9 0x6ea677c58118c6 0x4a40ed805b04f6)) (q (w 0x5e2681c5ff09ce 0x33ba121c2430976 0xfac66c44bb8d8e 0x28ec50b8415082e) (w 0x1aec2e986bd1566 0x11c2683c56f0b02 0xe5a0a4c47b0292 0x2bc6180830515e2)))) (q (q (q (w 0xafc068834f006d 0x17f430085e30c1e 0xdd41cf40378106 0x2bc2685c4011a13) (w 0x10045b44af18aca 0x178c2fe80829a1f 0x344400a82089a23 0x34561bb839e9a27)) (q (w 0xe8a68bc52b0411 0x34546884d19857e 0x33141fe8d191a37 0x44c40f4d1d83aa) (w 0xfbc6814d1f84ea 0x125419c8c929a43 0xa12691c5a7086e 0x10ba36cccd10db2))) (q (q (w 0x2cac50988890666 0xe441568025055e 0xcce1d2839306f2 0x22260ea81d90d3d) (w 0x2cae33f8af70cf1 0x28c19581490459 0xc0459580210012 0xe841fa82b5085e)) (q (w 0x14f453183e1073e 0x243c1bc854706da 0xa120a4c3a50116 0x7641a782890c72) (w 0x2a9c19985430d42 0x15941378693011e 0x1bf437683a507c2 0x1d420a4c1490e02))))) (q (q (q (q (w 0x68c1914b2b95ee 0x2f1c49e8d1511d6 0x15544e980d306ee 0x1eb423a818303de) (w 0x1c220c1c1ef12aa 0x52437a88eb9656 0xa441468b1c8293 0x5d41ad800905e2)) (q (w 0xe941f08437172a 0x2cae0a481758bb2 0x338a44cc8991235 0x29942d38747092a) (w 0x1a9403d891c9a4b 0x302a693c5650d2e 0xa646878c2112f6 0x81c29581f3002e))) (q (q (w 0x302e075891b0d4a 0x27a2606cc0d0a21 0x344c23a49e98646 0x344e0f785551a1f) (w 0x1bd2475cb2b11d5 0x5260a488eb02ea 0x3442475c2b31639 0x2bdc3824d29998a)) (q (w 0x6c0a487370de2 0x34b62b18a929a57 0x2ea604583ef1751 0x221c29c854119bd) (w 0x16c5788ba71442 0x11c2ff8b9103b6 0x1b5c35186bf0162 0xfbc5d4825b04c6)))) (q (q (q (w 0x159457b80790116 0x2c61fe84190bbe 0x2c60588af70e21 0xd8c51084e906d5) (w 0x11c2ff8b9115e2 0x1a8c35f847f014e 0x1e404583ef0dae 0x1e61fe841915ee)) (q (w 0x1b9c23f8cf90e21 0x10642ef80b100f2 0x5c0178d1080f3 0x1a94103813f03e6) (w 0x1c2c07588611236 0x29e00d81d515ee 0x1d5a058c1ef1235 0x29e23080a71816))) (q (q (w 0x11ea12dc05b0f3d 0x13a606e80e114b2 0x1e7e255847d1889 0xe7c105836d12d1) (w 0x149c1ce49698f1a 0x337e1a686ae988b 0x235e1b6852711ad 0x2b1a56fc34d15bd)) (q (w 0xde42a64d2f84f2 0x34c606f80e105e2 0x34ce2c0827b142d 0x7bc2b888bb1235) (w 0x7e42c18ce88ae3 0x264c23b41f994ca 0x349c2a18d249177 0xa5434e4d258aca)))))) (q (q (q (q (q (w 0x16b42a18495072e 0x34941228d358b56 0x1a5e2b2869700f6 0x15941cb807b1571) (w 0x117462b83969573 0x34962058ab298af 0x113a69bc4170ec9 0x1dc269cc0ed0542)) (q (w 0x130c5df4d3b86ea 0x10ec1bc89149a7b 0x1af456387491812 0x1b1c2b2808b1a66) (w 0x1e4c24a8a390aa2 0x24563a883ef0e8e 0xfae1ec83eb1811 0x138c0bc4d3f83f2))) (q (q (w 0x15042c2866d035a 0x1732271c4830956 0x226c1594d419a66 0x2441158a630a96) (w 0x350e1f083a51556 0xf842b28aa711d5 0xe5c4b580b691d7 0x138e27181f8954f)) (q (w 0x1ec263891d1829 0x255423a84a7178e 0x247615e81ef0236 0x35163b885271779) (w 0x222a6a3c2911639 0x2e52445c3a506f2 0xdb44744d49874a 0x2e9c1d287ee9a97)))) (q (q (q (w 0x1fbe1f085650b02 0x34fa6a6c53d072d 0x23aa508c6c71422 0x15945d38af30a86) (w 0xbc414848eb87c2 0x23c620788f09a7f 0x5e41aa84b30a25 0x34cc13c8c89035a)) (q (w 0x1d945d985cd0a5e 0x25120d6c6c30826 0x12dc594425f84be 0x2b0437a49458b4e) (w 0xa546a6886e9a9f 0x12542d2844b1a66 0xfbc3c945a58aca 0x91423a807b0b4a))) (q (q (w 0x2c8a6a6c6b90aaa 0x1fdc591cac71a6e 0x35343da85ab0966 0x15c435c8bbf0986) (w 0x12ce2c085650876 0x129c46d826716e9 0x1b8415e811b187e 0x266c26a44a78966)) (q (w 0x2efc3b88687022e 0x1d400b85e7119a 0x91448d82070a56 0x2cc44cb84950f6a) (w 0x10ec2d980eb023a 0x271a03ac4ed0dae 0x15c620b84b3882a 0x159425380750e15))))) (q (q (q (q (w 0x1b8c5c4891a80eb 0x13a467744a78aca 0x129c2b78ab309b2 0x15c455944a78b02) (w 0x16040f784a70ea6 0x16045c644a79472 0x27c44bd845e8ae3 0x14ac0f881f3002e)) (q (w 0x3ac48d86a5040e 0x15c414286d70f6b 0x129c38686bd04ce 0x1d4253870b00ea) (w 0x129e56086d480eb 0x15c62e687651749 0x2e8a3fbcc11094d 0x34bc23c4b75882e))) (q (q (w 0xecc3b283d91232 0x160436586f916ea 0x30e468349199472 0x15bc55984d909d2) (w 0x15943fb84e99232 0x10541d947f78b02 0x2ffc56389c707b2 0x28e43fb86c90dee)) (q (w 0x160437d857087b3 0x28e437686bf1a7a 0x1594274807507b2 0xf6438580750b02) (w 0x220c3c0407580ea 0x34d21eccbad0dbe 0x246c03d824507de 0x7bc2b286eb13a6)))) (q (q (q (w 0xc740d289e889d3 0x26ac3bd85c11032 0x13a41fe826f1056 0xf660f783d9028e) (w 0x2112274cc710e29 0x16ac46b85731842 0x91412683ef0116 0xff427685651816)) (q (w 0x1c5436b855501d6 0x1d427683d909d2 0x1b7c1f7869687b3 0x32a1ecc55507b2) (w 0x344c61084d3049a 0x34544aa877b0b82 0x26ac0f78d1f04de 0x1d6c1fe8c710e16))) (q (q (w 0x6c1ec87470dc2 0x3002065c07509da 0x316429081a51a72 0x1eec68a877b0b82) (w 0x1b5438083fd04de 0xf662a884ed1582 0x32c1ec8ac10dd9 0xfc673407580ea)) (q (w 0x32c03a8d4e87b3 0x1d456086f680eb 0x125444c40758196 0x15942d58793048a) (w 0x2e92065c58101d6 0x13a62c08ac71a6e 0x1a1c4998a0909a9 0x17062a888ae8ae3))))))))) (q (q (q (q (q (q (q (q (w 0xeca34bccc51a35 0x12ce36484e90966 0x2dda274c2bd1561 0x7bc4aa8d1504e6) (w 0x25544d480d28fef 0x7bc68a87f70412 0x220c3c086e281a7 0x1dc40998d168fef)) (q (w 0x6f4038482b91b6 0x20ac20f828b00ba 0xb4c35b8339006a 0x1d8c15e8b0905a2) (w 0x1eec33f482b8aaa 0x33a43fb882b07fa 0x1e7c55c8295055e 0x150c58d85650402))) (q (q (w 0x91453285830ae6 0x2c1438047f78f8e 0x1fdc253482b9636 0x1be40f486ec894f) (w 0x20ac3e385650f3e 0xfbc56084a70fee 0x77c0bc44a780ea 0x17403881890fef)) (q (w 0xce401a803f0d56 0x33a415e82d105a6 0x1e7c3a48ab9052a 0x1b7c36385650402) (w 0x160c2c28543094e 0x129c6a7807514ca 0xfbc3e344a787de 0x1c0203ac075094e)))) (q (q (q (w 0x129e3ad86eb1a4e 0x246a2c2c4eb0b99 0x1ed437e47c78f1a 0x1b5a415c1d50eae) (w 0x1c6c179863b0cea 0x73c2c083fb07ee 0x20ac37386eb1886 0x2b04143828b0aca)) (q (w 0x2f0238dc075048a 0x33bc371834b057a 0x1ae437386eb0116 0x32c3b648998aca) (w 0xe5a457c7570dfa 0x1c0246bc5650116 0x14f4437875b19c6 0x13e418484c311ae))) (q (q (w 0x91424a8195097a 0x150c25344bd915e 0x12f42b287930b4e 0x232c415828504ce) (w 0x2e02253cac1048a 0xfd420f84bd892a 0x1bac44c87931a66 0x1c6c25386b90dce)) (q (w 0x1b5a253c0750aca 0x73c1a387d104d2 0x129a38dc19f0dce 0x24e437144a787de) (w 0x1b9c56086d500f2 0x1bf2437c5b30dc2 0x22be3ab87c71582 0x1bb43e380a70ea5))))) (q (q (q (q (w 0x7545768afd098a 0xd2c12283fd115e 0x91443783fd115e 0x29e03a84a71582) (w 0x129e2b28b870ed9 0xfbc2d684951921 0x1d40538ba88f8f 0x46c5e38d10814f)) (q (w 0x11d44e281ef12aa 0xd2c47a486f8236 0x232e2918770915f 0x321410448a7914e) (w 0x19d468a81ef199a 0x21bc38848d78aaa 0x1f7c67786fd0ebe 0x1db437386cf0036))) (q (q (w 0x1c423efc075048a 0x2b0437e855501a6 0x1d437387df07fa 0x25643c940d3848a) (w 0x1c6c2618429077a 0xfd41fd83f70b9a 0xa2c143826714e2 0x34c12280750dd6)) (q (w 0x34c122893711a2 0x34cc1fa84bc8e37 0xd2c37588990f26 0x12f62b283ef0d72) (w 0xff403c88a70dc5 0x2b0436a84bd0b66 0x235c0f78bd680f3 0x1bec2e644bd8aaa)))) (q (q (q (w 0x125425b84f90986 0x1a5c66347df8f26 0x1b4c3b9819b1a32 0xfbc0ea801b0fbe) (w 0xa141338555097a 0x31d437c477383aa 0x1aec1f78cef0fbe 0xa1413387730e02)) (q (w 0xabc33c477383aa 0x169c2a0854318ae 0x12542e683ef04c6 0x107c57e84fd0986) (w 0x99c2b2877307ea 0x2b0412281d5050a 0x346468e86d88ee7 0x6c2aa83fd03aa))) (q (q (w 0x1c6c03c80a70ee6 0x1bb412280d300ea 0x754053877315da 0x1d4122871b00f2) (w 0x1c42053cac101a6 0x16ac1fe85730f76 0xff42b28425077a 0x34e03a80a7094e)) (q (w 0x1acc1f788630cf5 0x1d405380d3019e 0x129e0d389fc81a7 0x29c06987c700f1) (w 0x21bc384407980ea 0x99c2618c470e92 0x2b0437a828509f2 0x91400d8793092a)))))) (q (q (q (q (q (w 0x1d343a881d50b02 0xfbc03c86df00ea 0x12542448b72814f 0x34e2b28461120a) (w 0x349c67185431365 0x34c3a446d98aca 0x155436c87470292 0x91456082630dea)) (q (w 0x1d340ea80a70b66 0x29e03c86df00ea 0x29a36cc1490e91 0x4407b40a787de) (w 0x310431881390c36 0x1d4238dc4c90236 0x1e40538565170e 0x125448286d88ee7))) (q (q (w 0x1d340ea87730b66 0x1d403c82010dbe 0xfbc56085ad0dea 0x19d203ac0a700f2) (w 0x1e61458287039e 0x15ec053c7bb0dad 0x109421389b7172e 0x1bac00d858b17e6)) (q (w 0x106403a85d31106 0x1bac57686d68db3 0x1e4e43186508ee7 0x9143b982810fe9) (w 0xfbc067869f0f26 0x1d42e988830dd6 0x22ba36cc6d90832 0x6a44438bf1006a)))) (q (q (q (w 0x139c5ea88d9166e 0xad415e86e30ade 0x16c04586e70832 0xe5c6a586e28f8f) (w 0xb441fa82950ff6 0x122c1a587c71782 0x1ae404585a11042 0x16045b7869f07de)) (q (w 0x159420c80750bbe 0xb2a2d0c6d90dce 0x251a165c3ef012e 0x7c448d46d99346) (w 0x1f7e133893c8f8f 0x1fd601e82a11245 0x21be1f78b851299 0x226626382c10f35))) (q (q (w 0x19e2457c9b7084d 0x23462ff806f0096 0x1b4c35b83ef0116 0x4fc017869691af) (w 0x1a5e0758cd5104a 0x23d613083ef12e9 0x27c434b87d70dda 0xce446b89ab0f16)) (q (w 0x1094211867d019e 0x162c4a3862f0c76 0x13b42d085650036 0x256620c80750ba6) (w 0x235c1af83591425 0x109c06789758d6e 0x26a604583ef0aca 0x26ce19c834d11ad))))) (q (q (q (q (w 0x1c024accd0912b1 0xbfc597869d04c2 0xa6428284231352 0x174c2b288d70686) (w 0x2112282cbf3019e 0x26de07385210876 0xbfc4d182fb0896 0x112c4db84509563)) (q (w 0x2ac421182f905ea 0x16842a889590a0a 0x141620c807509da 0xb941bc80ab154d) (w 0x22c1f785651352 0x1f5a4d4c33b12b3 0xb6415b8bc10d2e 0x1994333868113e2))) (q (q (w 0x162c21183bd07a2 0x13b42d085650036 0x26a44d582dd05b2 0x141420c80750ba6) (w 0xc643d788188ccb 0x14144d48665062a 0x141620c80750ba6 0x20ac0758cfb0d49)) (q (w 0x21bc16582450dfa 0x251a332c5810116 0x108c00d858b1a12 0x1a7416586fc8d03) (w 0xbfc17d8c930d2f 0x246a340c4230d02 0x1bf4122839d0a56 0x22c316886f0cca)))) (q (q (q (w 0x1a041a5858107de 0x141420c80750bbe 0xbd434b46818b42 0x2f021a3c34705f2) (w 0x19962b286650116 0x1fd41ce83770be1 0x199457e831d1a32 0x108c1de83d10cd2)) (q (w 0xb7416c801b0b16 0x14142ef86810676 0xb762d0841900ea 0x22c1f7856512e9) (w 0x24344a3884c8a0b 0xeec28280cf007e 0xfd400d858b0ba6 0x19961fb83fb07fa))) (q (q (w 0x246c15081f30105 0x91437e86a519aa 0x162c045886f0596 0x26d43e346818b02) (w 0x324c4308be3186a 0xaf440183968d2f 0x69c2e884d70a7a 0x159431c828504ce)) (q (w 0x1f5c1f784c30b02 0x1a040ea8afd0d2e 0x1804214867d0d0e 0x251c31786330c76) (w 0xfd400d858b184e 0x177c1fb83fb07fa 0x106403a82dd0cca 0xa6435246978b42))))))) (q (q (q (q (q (q (w 0x18b437e886f048a 0x18b62c083ef0116 0x1a5c31684991925 0x168416e86650bbe) (w 0x26d2316c41900ea 0x21ba34bc8610346 0xa2412286970fae 0x19f434081d5126e)) (q (w 0x309c317863b0c02 0x16041fb83fb0036 0x1d42d086650bbe 0xb74316841f0832) (w 0x19942ef862d068e 0x168420c807505ba 0xd1e0ef8acc85bb 0x1c2a300c3770741))) (q (q (w 0x18b64a383af0f76 0x6c2c588af084a 0x1d42e9875b07fa 0x108a332c2dd0832) (w 0x19c2316c3fd0c5a 0x18b2340c05b1126 0x1a0419c8bc1056e 0x199406786ad0bfe)) (q (w 0x1b242b2801b0b16 0x1d42e9875b07fa 0xb7404583ef0832 0x2dc02582b28c5b) (w 0x271c1bc80ab072e 0x22c2ff868106b2 0x1b242b280cf0d5a 0x18b41798bf307de)))) (q (q (q (w 0x1d42e9875b07fa 0x21ba316c2dd0832 0x12f438546658116 0x1c2c48e8752897b) (w 0xfdc2e887fb0a7a 0x9ec14284bd07ea 0x258c2ff82450986 0xb2c37b808b0cca)) (q (w 0x16840ea86c907de 0x15943ab8b6f0d5a 0x106403a85df0b02 0x134a16ec2dd0c5a) (w 0xe4225ec5bb034e 0x10fc24445a18116 0x1254071845d08b2 0x23ec27e813f052a))) (q (q (w 0x2752316c1d7007e 0xb5c5e0803d057a 0x1dec29185bb034e 0x19961b68397052a) (w 0x5e2340c5e30c8d 0x125425c84f71512 0x1a5e2c087fb0ade 0x2fcc19d8d09172d)) (q (w 0x6c2c58425084e 0x16c449867a8f5f 0xce41a686b30bfe 0x1fec3af47c78d9e) (w 0xb4435982bd0bfe 0x251c48682fb007e 0xfec1fb87c70852 0xfbc04587af07ea))))) (q (q (q (q (w 0x16042e986e70d9e 0x106403a801b0b16 0x29e05386ea8feb 0x22c2ff847d068d) (w 0x12ac36986b70ec6 0x724626828a868f 0xb340538347108a 0xdd41d7839d0ee2)) (q (w 0x162c1a6833b172e 0x1d42ef82dd0036 0x10941de8bf30832 0x29e3fa84270672) (w 0xce41a688d10d6d 0xd641a343af8da6 0xfc16886b7057a 0xbcc48682fb12ae))) (q (q (w 0x22c1d78429128e 0xfdc44183bb07de 0x29c1fa83fd07f6 0x6c2c587f50bbe) (w 0x29e16e841900ea 0x1fec37147f594e2 0x1a7c15e808b0bfe 0xbec64982d10d72)) (q (w 0x251c1de858105fe 0x6c2c5834b0852 0x1fd41fa83fb07ee 0x13b42ef858116de) (w 0x106403a8565014e 0x1fd63fd863e814f 0x1e7c140842b0dc5 0x1e4c12282610ee6)))) (q (q (q (w 0x106403a85d30dd6 0x1a7c1f7856505ba 0xa423b9c0a7019e 0x33a444383970086) (w 0x22ac46c84150352 0x1b8c21f856f0ff6 0xd2c5e082b5057a 0x1dcc2ef86e70b02)) (q (w 0x17fc0b4817100b6 0x1ae434f83ef0116 0xb7420c80750aca 0x178a3b9c0a7019e) (w 0xb5400983770072 0xadc6078661073a 0x1c521e8c94707a2 0x141c1b58111044e))) (q (q (w 0x19941a387630a06 0xad42e985650a56 0xb441cf808b057a 0x162c21183d105f6) (w 0x1dcc05380cf0036 0x199620c807505ba 0x66c26989ed17f5 0x2a4c3658cdf0bfe)) (q (w 0x27c409e813f01c6 0xaf416683471356 0xcec19c84ab0aca 0x134e045868d0686) (w 0xa546118cdd05a5 0xe741b68377072e 0x18ec32a808b09a6 0x1594332833b0686)))))) (q (q (q (q (q (w 0xb743b980a7019e 0x134e20c80750ba6 0x1adc1af835912ad 0x34242694347868e) (w 0x6a444344d387de 0x15bc455803511b2 0xbec3af82d7087e 0x2f041e882b511ce)) (q (w 0x22c36784190846 0x199602d817102d2 0x1e4e04583ef0f8d 0x17fc3c98d090cc9) (w 0x1acc2c083ef0116 0x162c26985df0d9e 0x106403a85650036 0x1dcc05380cf05ba))) (q (q (w 0xbfc68483d089a7 0x162c1a584231926 0xf463b984d30036 0x1c45f8850708a9) (w 0xb541688035052a 0x17fc15e805b03be 0xeec1f7808b068e 0x174c25586d30d6e)) (q (w 0x134e1fe83f50aca 0x23a4328836d1585 0x1a7c2ff87fb0dc6 0xfbc2c085650d72) (w 0x46c45a46658116 0x1d7c15e871111d2 0x1b3c35985ff0ff6 0x12245a047738b02)))) (q (q (q (w 0x14ec2b7826304c2 0x125413385d1129a 0x324c31c82850986 0x19943b981d515fa) (w 0xfd42b283ef0116 0x107c26985df0b02 0xb7405380cf07a2 0x2ef2053c41900ea)) (q (w 0x47c293837516fe 0x343a08fc8db0ee2 0x914687426383de 0x235c2c082dd8b56) (w 0x6c2aa81ef199a 0xef419c8d150aca 0xf46213834d084a 0x318c68388f904bd))) (q (q (w 0x134e2b289190902 0x1b4c35b8b9304bd 0x47c1e884d30e02 0x13b4053833b069a) (w 0xef4213833917e6 0x8ac3f043d1884a 0x174c4d984268ccb 0x6c16e43d187a2)) (q (w 0x16040f785550aca 0x7bc6668d1507de 0x256419c88d685bb 0x174c16e4773819e) (w 0x47a16ec3d10ee6 0xaf45e083430676 0x1dcc1f787d709a6 0x13b405385650036))))) (q (q (q (q (w 0x1dca16ec2dd07a2 0xb761e882dd0ba6 0xf460458b930bfd 0x162c4a3857b0f75) (w 0x31245e044d38036 0xb722bdc3390a06 0x1af438642dd8f16 0x16ac122828704ce)) (q (w 0x15943c088d70b02 0x109c1a6833905ba 0x1c523b9c425077a 0x1dce16e87730ba6) (w 0xfbc05fc0bf0d45 0x29c3b9879f819e 0xadc1d1477385ba 0x19fc0068b688f8f))) (q (q (w 0xb743b9878109da 0x1bf43e7866485bb 0x22c2ff47738d9e 0xf461e886b29007) (w 0x29c538834d0d9e 0xef4213833905ba 0x29c4388482b884a 0x1a402582e8909b)) (q (w 0x17fc02d81db110e 0xfbc04586b3008e 0x22be20c86cf019e 0x2ea2198c3311a21) (w 0x91431c85810bbe 0xef420c856508ea 0x30a45d348b58846 0x340c5c885df0e02)))) (q (q (q (w 0x1a8439180470bfe 0x8ac02c48d18d76 0xcc445a88d100b3 0x106400d8bc1057e) (w 0xd2c21183bd1a2a 0x29c16e8565115e 0x22d6045882b019e 0xd2c21183bd017d)) (q (w 0x22bc05380cf017f 0x20ac16e80a7116a 0xea408f834685bb 0x162c58d8b9709a6) (w 0xb745388bf30036 0xef4213834d0676 0xef41bd83d1084a 0x10945388339069a))) (q (q (w 0x47e16e80a7084e 0xaf42818b4d0ec5 0xd645e081f9056a 0x5a40b88b910672) (w 0x1adc04580470bfe 0xdec24185651636 0x17d20b4c3ef09da 0x9bc57b89350ef6)) (q (w 0x120c3bb80cf02d2 0x5a608f82dd014e 0x340c5e082bd0ebd 0x1acc1f7808b0f26) (w 0x5c62b2837b0eda 0x160424a85df0b59 0x914141863909fa 0xcc42118475077a)))))))) (q (q (q (q (q (q (w 0x2bdc66681710696 0x10642b2801b03de 0x29c16e81691a2a 0x1620b8c11f019e) (w 0x1c020fcc6fd07de 0x1c8c681847f19f2 0x2f0402c86bb0d42 0x7e41a58423077a)) (q (w 0x5a406781710fae 0x29c2b2801b023e 0x15ec5c8411f85ba 0x11c2ff89c90252) (w 0xfbc2b286a30e1a 0x12ac24187810116 0x1ebc06784ed06f6 0x5a608f82dd014e))) (q (q (w 0x213406780bf0e21 0x2fe053811f02d2 0x284a08fc3ef1635 0x99c03d8ac70776) (w 0x1e94122828708ea 0x5a62b285d31472 0x12045888b35044d 0x10ec1688763056a)) (q (w 0x251c1798c870532 0xff41fb83fb0852 0x1d6c04583bb075e 0x29c00d858b02d2) (w 0x15540f783fd07ea 0x8d20b4c3ef017e 0x1e44113826d04d2 0x149c21d864102e3)))) (q (q (q (w 0xfec0a38947190e 0x10a40f7855507ee 0xb4415e875285bb 0x1ab404582fb1a42) (w 0x1b243ab8b6f128e 0x159400d858b05ba 0xfdc1fd80a7025e 0x10a42c08169017e)) (q (w 0xf461a587928663 0xb72198c1690662 0xcc43b6875b0696 0x4bc00d858b02d2) (w 0x5a605f83fd014e 0x1bda16ec0910cc9 0x130c48c8bbf0966 0x91414382670b9a))) (q (q (w 0x160455985650f4a 0x2942198c5d31472 0x2334259c633034a 0xb7437b44d3977e) (w 0x1d9448c84d30d92 0xcc41de84290686 0x13b42c085d31566 0xcc611589c085bb)) (q (w 0x29c16e85038e02 0xfdc1fd83fd07ea 0x1bf216ec169017e 0x17ec33a457b8662) (w 0x19040e78041044a 0x1474008852909fa 0x251c4868c8705fe 0xfec00d858b0db2))))) (q (q (q (q (w 0x2dbc1a5842907ee 0x4bc2b285510af6 0x29c05f816905ba 0xcc437b42dd8b02) (w 0x5a405382dd0af7 0xff405381690a06 0x9144204169817e 0x174c16ec8e1077a)) (q (w 0x17d625585811636 0x1d8c0888b1106d5 0xb4415a82bd044e 0x10a44a382f305f6) (w 0x19961fe83f707f6 0xeec33283ef075d 0x162c24185f50116 0xff41fa80a70036))) (q (q (w 0xebe0f78169017e 0xb5416880130551 0xaf45e582268ccb 0x19243438be50cca) (w 0xfec1fe8c270c66 0x23ca36cc34b07ee 0x1d7c088843f08fe 0xb4415a82bd044e)) (q (w 0xfdc1fd894705f6 0x17ba3bdc42903de 0x135c3c8868704d2 0xb440e281cf057a) (w 0xbfc17d84f709fa 0x7bc1fd83fd0db2 0x1104214877b0f27 0xebc00d858b07a2)))) (q (q (q (w 0xf4605380bf02d2 0x1db41a587930851 0x6c2c583af07a2 0x5a422080bf07fa) (w 0x1ddc2fa8700875f 0x29f440843d18906 0x8ac3fd87870ebe 0x1bf43e787730202)) (q (w 0x1dee2c085650036 0x1aec3508d030e45 0x251c17d82d100b2 0xef400d858b0fae) (w 0x15943bd8b6f0852 0xff40b483af07a2 0x2fc1fd83f707ea 0x2e423bdc581014e))) (q (q (w 0xd343b986b30466 0x1d9a119c3390696 0x1dec38081010456 0x5a41d783d10466) (w 0x2fc1fe80a70036 0x1d9435f8ae882d3 0x48a119c5810ba6 0x132416a8c8714be)) (q (w 0xaf45df88cd0876 0x1a8a1d7c70d0696 0xef41e8c6bf1006 0xebc3fd834b0852) (w 0x2fc1fa80a7025e 0x16045b7855502d2 0x8cc388870b0aca 0x8ce0b480bf07ea)))))) (q (q (q (w 0x1afc376820f0fc1 0x4bc3ed85d30eca 0x1fec2a883ae841f 0x24441887e10e16) (w 0x1f6c2c085650dda 0x6c1078711025e 0x2fc1fa81690466 0x2fc1fe8715014e)) (q (w 0x120c2fa420f82d2 0x19943248c268467 0x17d616882fb075f 0x160438687fb07a1) (w 0x10a41de85f5057a 0x11042b2801b16de 0x8cc388834b0b02 0x5a410780bf07ea))) (q (q (w 0xff438a420f814e 0x5a605f8169041e 0x83e15e8cad09a5 0x2ba2119c6cb15d1) (w 0x1d94119820f0d92 0xfd427685d31566 0x107c1fb83fb07fa 0xf462c080bf02d2)) (w 0xa6461386010bd1 0xaf435882d10542 0xbeb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(4,119860593524869),(5,9664757776),(13,712789),(14,846777897163235461),(19,8117540287062857785477),(20,73753035317191154599231637),(27,279803466308278482564907417604),(44,9335133486166029181076),(48,68723637968928),(55,1085481871150817420),(58,9445872499604613038167),(60,1819516375891632160),(82,25691813727839492241530886),(83,1139527814988177495),(86,6973661978618510819464),(88,454896551404675113),(95,1139527810223423575),(97,122610311659660),(98,8228040575630760312968),(99,508950742586228783),(101,5192928284427538789818921468207145),(105,23386847568271186673224159401634897503558663200816),(106,143617669242685872977993678852),(107,463926291117498400),(108,218259904036963),(121,10773132750418941878276),(122,10773348923201055662084),(123,10773348927599370608644),(134,810742502202318980),(135,1026915284316102788),(138,13355376722),(142,463926292795170823),(143,1148557009375502549),(144,255033179546521786635035754500),(145,10846928735012546469897),(146,10847144907794660253702),(147,18777414496321719564900671210131718153),(149,11678318759),(150,15436488871),(163,55528894382125),(164,76776124638478873618284631),(168,56631426015279),(169,743157714217508914),(170,4279923881266553200681),(176,391858251249393671),(179,1153061707440685137),(180,1139527810223366176),(182,73752887558569537844977832),(183,454910295165706260),(184,30829637780739423000133638),(185,33538796068897),(186,139104395993301),(187,50583239294981),(188,102266259734690),(193,38386604767472320273260564),(197,9445818464106941382829),(200,623995533130310267332200071364),(213,860289795288826018),(214,5192928284428313665719938787385428),(217,1108012517094187151),(220,68727664771132),(230,1783460090746355756),(244,69825901027369),(245,34156250045217882449068076),(252,76473413487140315180433460),(253,237713202851774116047855476780),(255,75566940623001156639424667),(257,792729751416569992),(259,32988905898004),(262,2576153255906986273197894777487364),(263,311994743623349231121865506894),(266,846777897163456660),(267,522473088689348653),(271,101167217877125),(281,77380587633863929189744742),(282,30829748429675369062522886),(284,68725584339004),(288,9335097462319832735908),(289,5132068671379934140420398895186082),(298,14315123785353289572356),(300,1139514621721690274),(301,77077913186856835860447377),(303,77380587593326032837787810),(305,35061948092074847040061446),(315,1148541065248735328),(326,13221773444),(327,13355991172),(328,14161297540),(329,1859716),(335,69827176136751),(337,1040457421158785193),(338,1108013067185963174),(344,116561924366468),(345,125358017388676),(353,508950741579571237),(355,1687751),(356,4280135550448905371693),(357,1148557008502956213),(365,11274616837),(366,42540427933789897936769167254256099360),(367,224306412503116),(369,13758644356),(371,563003284902903825),(372,13892862084),(374,62128916897829),(375,14698168452),(376,119860593524899),(399,38387453479846891496267846),(401,224854020571180),(402,563012082607079492),(408,139102516584617),(409,73752777022234574898471045),(410,16040198287),(419,42208120912557120893588657097520496656),(420,30239724142609),(425,9003096605238333579460),(436,131956429430928),(437,1071984270166769830),(445,1139536611148849264),(452,50583239688212),(456,990910679573102740),(460,9261364524272049627284),(471,247617327813474943094565208134),(472,9408924972660920434886),(473,77078356138423477673042082),(476,1004423677880729740),(477,139103120875733),(488,77078356138426775737475159),(492,2751758353),(501,9335061429123894853728),(515,139103321890985),(516,12913288357382778961998),(533,572013783833829438),(534,9408924968811891458255),(542,734156016010969188),(545,2353007120772014897266729053995014),(546,37782953708079925550268453),(547,906210496653181138926179958844),(556,1062977070777794724),(559,222652312633348),(561,1157565307067269232),(562,9445818456959444811983),(570,32989040254996),(572,1035947774888738918),(582,508950742452011053),(583,522473087817113636),(584,261235719173980169),(585,53330475032593),(595,4649079440771954163756),(599,4612208486565724725284),(601,38085295888482371839295527),(602,633898146676441616215547707565),(605,77380661434351573404393568),(606,906210496653181138927253831743),(607,1135039063399170220),(608,1135037413527748780),(617,311994743623349231121865490508),(625,5192923332063693573856379245240482),(628,114905878028356),(639,1139543211977179343),(641,9372085517259507744820),(642,628950013407421389048162271248),(645,67627347927127),(653,54429382639636),(654,62129185644621),(667,68725986926624),(696,970583076095590595141503926313),(701,9335079439121404166196),(702,69825297096763),(703,1576329145255452749),(706,9445881505703953678511),(713,77078319285472674971369662),(720,120960776315076),(721,4685936918815998140457),(722,2854842515467842286380899053906022082741575778),(726,1153060608667254972),(728,6644228134),(730,722992045481018437799791198212),(736,4058770141607484596265),(742,1153061708313116862),(743,1135026966690889852),(753,213856219611140),(754,1148555905367113890),(755,216055242866692),(756,218254266122244),(757,563000536660877332),(758,213858904293420),(759,216057927548972),(760,224851335888900),(761,4280131069391414001684),(762,31133566534280987074494519),(764,3252489),(765,3318025),(767,9335043388883439091857),(768,5839044627),(770,3318037),(771,631419243692872868752778404002),(772,110621361574200783258705973),(776,3542180229004751282192),(777,508963388110798895),(778,3350817),(780,3219749),(781,3252517),(782,981897982156013608),(784,3350821),(786,3252519),(787,62126098341920),(789,9408965512751395758175),(790,604187283169807904525403889681),(791,213861052039244),(792,217707194990636),(793,216060075294796),(794,222105241501740),(795,224854221955118),(796,626473226745130295438434869281),(797,222657145061452),(798,4575067281746565644332),(799,9335043388884110295188),(800,5839142919),(801,10847144917140509089798),(802,14647097629632178044934),(804,3252549),(805,3318085),(808,11275370536),(809,224307217989731),(810,217709342736460),(811,846771848037433477),(812,250091091644622525645348741157),(813,15053110685878018850874),(814,33853465129440271045066768),(815,1297089473267761168),(817,1324114369231257619),(818,11953940565911384195142),(819,3318109),(821,572024230469156911),(822,9335097462319832473769),(823,3318111),(824,15301902436),(825,74357830281905344559308966),(826,222105577119788),(827,16912515196),(828,17046732926),(829,16107208816),(831,1081398),(832,178671847522308),(837,15436120166),(840,15033466976),(841,12080676916),(842,1148517422460141730),(843,5172640918228432599900851780067408),(844,6510313489),(845,4645206653715735568190285802274876),(846,486444289657053225),(850,454900949786730537),(856,56630687752199),(862,1148557009375518910),(864,3726512548007116963846),(870,309514329703929954547395837996),(876,20605326094568736482241858568037261362),(882,62128782958640),(887,563012082606710825),(893,140202699489334),(897,563017031214735420),(903,37936372719621),(907,14228160596),(908,1081430),(909,18777597042973815418532074350277132329),(910,68726255394893),(911,68727060865041),(912,15302557813),(913,1035926876180766772),(914,508962289539014660),(915,9445800442560935329997),(920,59928551669828),(927,9335178533710396661980),(933,67627347927078),(938,1153045214430617799),(942,77379738772830983683883104),(946,1153061708514443439),(947,139100570427556),(948,140200551743650),(952,56631157776466),(954,69827377741886),(955,1139543212245295273),(956,4612208495363965493316),(958,108313439240333),(959,56629546901542),(960,6912983127),(961,4280086028997496553522),(962,572019281995948094),(964,8254898231),(965,8523595831),(966,6308945971),(967,77380587570808037050065044),(968,4161200181),(970,37783212016548400625057860),(971,572025879938170940),(972,8744711522236567945300),(973,60480052568134),(974,9003002018649834406069),(975,9335011860932905582625),(976,192970331111500),(977,977373484559269928),(978,9408979022454189686972),(979,77380661380308377741394082),(980,572025878461669447),(981,69827377872990),(982,30240126828564),(984,138549807620220),(985,69827377872958),(986,3726634149045816664105),(987,990910679573217461),(988,31131795439656287464644612),(989,69827176415287),(990,9408979022453115945148),(991,1112492474403037332),(992,30240126607365),(993,604184865318429938479120285828),(994,828761848916770978),(995,6308945999),(996,4462657532085593931245244517597190),(997,139104663273524),(998,1143996227424780340),(1000,3320765255823988736044),(1001,140754468692149),(1002,101710597357608),(1003,9999908916),(1004,1139529467276443796),(1006,1153060609002676412),(1007,12818243603),(1008,76471347307691621823561876),(1009,9003002016999425859732),(1010,522474188402360356),(1011,9002839869819178000532),(1012,9335079445719279796372),(1013,69825498669118),(1014,522464290582978580),(1015,77380661434356521475252437),(1016,1153060609606820021),(1017,572019281996062790),(1018,5172640922157441482122100366131348),(1019,8892168410377017901201),(1020,69822679760934),(1021,1148555359436914863),(1022,201766424133708),(1023,33854018585810625662386222),(1024,604184865318429929673027035174),(1026,572025879938302012),(1027,103912372101168),(1028,9445881522749001547998),(1029,3136320334185749331972),(1030,1013428677709955220),(1031,67102393602636477008846984),(1033,9002970490152766119957),(1034,522450545815232548),(1035,37783212016548400624795684),(1036,572010484829143110),(1037,53332488618001),(1038,508963389318815791),(1039,34088551882790),(1040,139100905914530),(1041,486444291267928132),(1042,454892702644117542),(1043,51682885673030),(1044,69827377856604),(1046,454917442998018089),(1047,1080989263283986486),(1048,1098979476296196244),(1049,633901471333153050184327495884),(1050,9408965512754617868478),(1051,68723033899040),(1052,563017031416160301),(1053,314474553411877580654560903217),(1054,37783101318059662709833774),(1055,103915996954786),(1057,563000536661114948),(1058,38387896282777701094899756),(1059,125350030385206),(1060,4612235521359776161861),(1061,51132458647620),(1063,554006529867948052),(1064,495452588020785190),(1065,279805279438555332391464910852),(1066,77380661402821424854696098),(1067,68725651431484),(1068,4612208486567402569788),(1069,55531042111558),(1070,851279296895164548),(1071,140202498285778),(1072,508962286787174438),(1073,120958896709765),(1074,240189082819664412155060797484),(1075,8560320698775009263749),(1076,69825297104947),(1077,4280081520999218651204),(1078,3394583752918373408805),(1079,76473782543651419266187412),(1080,3691421734),(1081,5570486310),(1082,972894631594852533),(1083,5839044659),(1084,62129655373872),(1085,563017031214735452),(1086,563013731270230067),(1087,8892267487367984693388),(1088,1031445275444158597),(1089,1144006670839177256),(1090,1148553160883421371),(1091,72543814246061062355009672),(1092,92368641335345),(1093,139103322202325),(1094,120960977436820),(1095,563017031214342189),(1096,311998672410875029833604776012),(1097,114358941237381),(1098,1135011022027194523),(1099,32988100558865),(1100,508963389520404559),(1101,7859141737249454235781),(1102,9445818464106941358256),(1103,60480052420678),(1104,60480052453446),(1105,140201625510042),(1106,1085481871150817416),(1107,572019281996005463),(1108,990895283725566097),(1109,631419243840446821342454792354),(1110,9445881521099733999806),(1111,76473413487140312764391457),(1112,846777897162416149),(1113,38387490413869084560539692),(1115,9002983986656991133829),(1116,67627347927110),(1117,74357498236005667500908594),(1118,9445818456959444779215),(1119,8117540287061851127940),(1120,9076870067985174544455),(1121,563012082606833700),(1122,7231902889799566033029),(1123,62126970511368),(1124,62126970707985),(1125,67626878091351),(1126,56631627538470),(1127,69827377725500),(1129,121504558719036),(1130,572025877991931983),(1132,1148555360443424943),(1134,16913170549),(1135,2854842513474000280329566383196065650500247714),(1136,9445872513900143747260),(1137,7382818903),(1138,8855473099851636269140),(1140,6912925778),(1141,633901773527669425848832401617),(1142,609139043659283615057878253734),(1143,77380661366797578926538918),(1144,1148557008704381135),(1146,76473561128671090738266260),(1147,1022418282630906004),(1150,62129655119889),(1151,60480052453414),(1152,8449437547608159715461),(1153,9445881521099733065791),(1154,572019282331623472),(1155,5132071149981424160061994871103650),(1156,8892344050210917417096),(1157,990895283188695173),(1159,9335065929974743187604),(1160,1153045214430691423),(1161,73752444949314401467441285),(1162,633901773564562913446293651552),(1163,9445881518899099295799),(1164,633902378470253128623600746548),(1165,454896551270432809),(1167,9408852910117267865652),(1168,563009333827960868),(1169,62128917086216),(1170,9445881522748464619742),(1171,6789217039383924539477),(1172,382843355748802580),(1173,9445881521099398504638),(1174,9445881522749001416894),(1175,1837530776884428881),(1176,508967237811044429),(1177,495452590638030889),(1178,70126220505421030774784055),(1179,62126433837088),(1180,572019281996062807),(1181,37480722248671019093557292),(1182,4161200147),(1183,522470889196527684),(1184,9003051565391419875492),(1185,5570543671),(1186,42540427933790804372825411950757920852),(1187,4575211414528975290444),(1188,4575220423377497473100),(1189,604186376438680351033762660500),(1190,1139548160517644476),(1191,463924642386993193),(1192,1139529467276443829),(1193,77380661434362020106969276),(1194,30239925542919),(1195,1144034165945630846),(1197,792728651904958600),(1198,55531511914516),(1199,572025879736918076),(1200,3136216737647807332357),(1201,62129789739056),(1202,131399223615536),(1203,563012082338537504),(1204,4949452702198146245398700292014133),(1205,125358017388685),(1206,8117540287063797498004),(1207,8412706206641659805877),(1208,4612208489865736052791),(1209,563013731270230075),(1211,508963389318750249),(1212,69827176046639),(1213,391858250309730311),(1214,90712461066248),(1215,3320765255824324354092),(1216,3691372576),(1217,463909248687333417),(1218,3691388975),(1219,247725470584791078),(1220,604183655986736918782690312340),(1221,563013731270139949),(1222,68726255427661),(1223,68727262117947),(1224,68725181653069),(1225,11207630898),(1226,522476937315917860),(1227,59380540940324),(1228,30528771529027799841030148),(1229,56631426277455),(1230,77380661294669605875671081),(1231,77380661380308928101482672),(1232,522476937315917892),(1233,522473088353935396),(1234,9445746397716005118097),(1235,37480832969660160073408558),(1237,8523595835),(1238,37782363340203724858834988),(1239,134702322122836),(1240,3726679202636424126496),(1242,222105442885678),(1244,563017030409003053),(1245,69827377455136),(1246,563009333827764284),(1247,53331616120840),(1248,139102516609205),(1249,68726255132717),(1250,22542538678277),(1251,1026940575633997924),(1253,91812442480648),(1254,53332622827552),(1255,9003002017000365523125),(1256,33853944789819433645621292),(1257,454893802491289620),(1259,572024229395554366),(1260,69826370846779),(1261,9408979023553701355727),(1262,77078097884011393944436902),(1263,1148557009375109293),(1264,1085481321462112396),(1265,9445818456959310561485),(1266,1837521980522930254),(1267,33853944789827131569438764),(1268,33854018585804027250196524),(1269,9445818460806795624557),(1271,563017031416061997),(1272,222105241526313),(1273,69822209974304),(1274,121510330073174),(1275,119860593524822),(1276,1148540515157377110),(1277,73752887702699019840430248),(1278,4648863265240792809516),(1279,9408947493957323702462),(1280,38386863166017186210103340),(1281,68726255476821),(1282,76473561164703735578198178),(1283,55530034888709),(1284,463926292258414633),(1285,936845489248256133),(1286,73752887684684622807072900),(1287,1085481319381696648),(1288,633901773564567417045921374304),(1290,7859141737249454276770),(1291,633901773896676362166604251298),(1292,633902378211985201893505482950),(1293,906210194089666827543604756526),(1294,563012082606932016),(1295,77078245480477032680317118),(1296,1080987069898653895),(1297,53332622442513),(1298,120960977109132),(1299,9445872502354197463202),(1300,9261364504478491115668),(1301,1134960438653132854),(1302,563013732344234075),(1303,68722698330144),(1304,9076843046387410583720),(1305,98967322140813),(1306,77078319244940828349309135),(1307,990904630581035153),(1308,9445881522748665798861),(1309,9445881521099734130863),(1310,9408924944619749523601),(1311,906210194015744717419274641447),(1312,53331616104480),(1313,68726255534157),(1314,130307430326404),(1315,463924644199129120),(1316,2990405),(1317,56628540227631),(1318,56628540227591),(1319,56631426162767),(1321,32988368994321),(1322,722992045518114597826852093956),(1323,68727664902197),(1324,1827015),(1325,572025879736934455),(1326,563012083211083824),(1327,1328615222764298316),(1328,7584186385),(1329,9335065929974743072916),(1330,9445872513900143747292),(1331,563012082606833717),(1332,563012082606833724),(1333,563012082606972988),(1334,55531042029576),(1335,1067416890140016708),(1336,62128917299232),(1337,972878686729674885),(1338,62129655521297),(1339,62129319985231),(1340,495452590638030895),(1341,56630687957060),(1343,7231862348606625349765),(1344,936845491127328904),(1345,76473782561666368001245357),(1346,9003002020299101733012),(1347,7859159753297432559764),(1349,73753367372096930460377261),(1350,572025878663045180),(1351,62128917299292),(1352,55531511914578),(1353,9003096605238333579428),(1354,152288400883788),(1355,1247550429136035916),(1356,756696556351094920),(1357,508967237542346769),(1358,37480832969667857997201445),(1359,436899747497435168),(1360,563003285842878496),(1361,563013731270107168),(1362,837766848812695697),(1364,30225285519868054475153412),(1365,1013430876733325493),(1366,9408924968812025708689),(1367,2400521),(1369,9445881521099398504670),(1370,2324537475457372700676),(1371,1085463727195652232),(1373,9445881516150522241214),(1374,1148550411231887568),(1375,77078097838972647616594086),(1376,140754468642997),(1378,1153061708313141438),(1379,1153061708514320574),(1380,37480869804610860333277262),(1381,68726725247029),(1383,55531042127892),(1384,69827377741879),(1385,8302007727800557535380),(1386,37783470284472382948671549),(1387,572025878663061559),(1388,562982942461566996),(1389,4645206653715735392532303786188850),(1390,671100120179580978),(1391,53331011903505),(1392,572010485164728400),(1393,508966136889974817),(1394,77380144857966262831538351),(1395,138554573168781),(1396,9445872513898264248482),(1397,9039976579837755703462),(1398,69823015346224),(1399,1153061706366836926),(1400,77380587498746594251612308),(1401,9445872495206566863053),(1402,8523276338),(1403,8523276341),(1404,7584202769),(1405,1135039063399170237),(1406,62129789599785),(1407,563013728652902436),(1408,936861434247258248),(1409,1085480221950484616),(1411,1148557009375502517),(1412,53330877685777),(1413,1062977070777794597),(1414,128108541542441),(1415,77380661380308926557970608),(1417,62128917037073),(1418,522450546083667988),(1419,8707908163813708046500),(1420,77078356151939224693342370),(1421,1148557009375502556),(1422,9335065929974743187652),(1423,1148557009039925461),(1424,959367887847833764),(1425,9445881516149313994914),(1426,1148550411634647206),(1427,51682885427238),(1428,981901280825409620),(1429,628950013038472994024095219799),(1430,1220692),(1432,463926291520200745),(1433,38387896242240906133602348),(1435,9408911461862038323398),(1436,310770916827136005),(1437,1837528577726980174),(1438,9408924972660920205478),(1439,554006529867948068),(1441,1842018980395655174),(1442,563003285440069692),(1443,9408979025753060155582),(1444,1148557008301613246),(1445,51682885484599),(1447,633901773527655912301171220592),(1448,2535603286540910613948541442342918),(1449,1139543212245655733),(1450,15053110685878018891834),(1451,563000534513369133),(1452,138551150149807),(1453,391858251249369095),(1454,69825498636343),(1455,436900846203306001),(1456,68010121088617062100770900),(1457,4169419054460850004009),(1458,14965989458),(1459,1153060609606852813),(1461,9002961468658854166676),(1462,9408843893572164190248),(1463,9335178535351878426641),(1464,59928753053766),(1468,572025879535558743),(1469,69827176546359),(1470,8781695141208057847974),(1471,38085295888482371839295534),(1473,69826572378191),(1474,8855504633851362640020),(1477,9261364524271848161428),(1479,1153061707440685272),(1480,936844941103079560),(1481,114360954724497),(1482,1153045214430691535),(1484,563013732343971899),(1485,37480722248671019294900268),(1486,9076870068535266394318),(1487,59928753053704),(1488,563000536661000252),(1491,633901773896676373164203933905),(1493,32988906012692),(1494,56628540252201),(1495,77380587498742194661343394),(1496,454892702778163205),(1497,9408979023553500029150),(1498,56628540227625),(1499,121510263562405),(1500,33539064520742),(1501,56628540219439),(1502,60480052543575),(1503,60480052568151),(1504,604181237950323938583386914886),(1505,4649011904371877331020),(1506,121502545084448),(1507,3691298835),(1508,563017029335531597),(1509,13503584176538181550119),(1510,234198726703366148),(1511,454917444138991652),(1512,88255274414892394825711620),(1513,14315123789751604518916),(1515,4279914870218672152617),(1516,4612208498113348337700),(1517,981897982155816976),(1518,563003286044188752),(1519,224857711657009),(1520,1153054010859307213),(1521,62127776063527),(1523,26391030841351),(1524,69826371084375),(1525,69826370846775),(1526,38386900045993434027507756),(1527,10773389486384832880644),(1528,1022438075987951764),(1529,53332622811168),(1530,2353026939601072323791944402976812),(1531,1035920832222511120),(1532,30829305680793252013326340),(1534,201761591705604),(1537,1026913079789002789),(1538,1134986279256858705),(1539,287232314436653108474417397766),(1540,1008926177124515936),(1542,4990069521537040652818874308878512),(1543,53332153065540),(1544,463926292795285545),(1545,454892702778335252),(1546,279801652587444636142385905670),(1547,130306893258900),(1548,722989929860829607499663720452),(1549,3542193746401240399948),(1550,572024230469533775),(1551,51682885648463),(1554,572019281593335895),(1555,1783478785128718412),(1557,9076870067985173766183),(1558,1153060608667295932),(1559,77078356138425126940483746),(1560,9076870067985174806567),(1561,572025878663061566),(1563,178674532204588),(1564,9408979020804250837154),(1565,38085258954455229361668140),(1566,1004359347591372841),(1567,463904850171043881),(1568,463901001410486280),(1570,54432134520902),(1571,9445881521099197178046),(1573,56631426146372),(1575,1098979476296286377),(1576,4280086022948034895910),(1577,124809201172684),(1578,26391030841361),(1580,572008833883758630),(1581,1153060608063275196),(1582,563003286044237904),(1583,69822142816288),(1584,178674867822636),(1585,1153061709319823535),(1586,6789217039383924580437),(1587,563013729055580196),(1588,110621361583211282659147854),(1589,572013782222954537),(1590,37782252628212985899728942),(1591,4612091385279905505326),(1593,161082346160172),(1594,463922444504588329),(1595,563013732344225877),(1596,34088820334630),(1597,572024229798355023),(1598,69825901322327),(1599,1157564208629399648),(1600,76473413554718501531451537),(1601,55528357437448),(1603,4280099542545560346656),(1604,9335065932723455115348),(1605,4686036006805369921598),(1606,4501528025423478710291),(1607,143617668984422448746939432964),(1609,62129655382057),(1610,62126568210473),(1611,508950742519177263),(1612,9335083949870810767524),(1613,563013732344258651),(1614,15053106176229332729888),(1615,563013732343963701),(1616,62127776047141),(1617,563012082741321813),(1618,68727060545581),(1619,508967236401504301),(1620,4575224926977527496780),(1621,8560329707623531487365),(1623,68727262249019),(1624,436895898468458528),(1625,34155475169369098174210092),(1626,252556392626012362523747344390),(1627,77380587606840682627981486),(1628,4612235521361185718349),(1629,6375989316),(1630,222109872152620),(1631,14905424104259827433478),(1632,61027056541743),(1633,125358352932996),(1634,26391030702085),(1636,14026309640),(1637,463918594536169513),(1638,423386197420032007),(1639,62129655373895),(1640,29140078370836),(1641,490917101146767368),(1643,572019281391763503),(1644,981897982156111924),(1645,69825297080375),(1648,1148550411634647238),(1650,3689794720588882346055),(1652,1031444175731146949),(1653,1022438075987558469),(1654,1783494178157273166),(1656,14315123807345938309124),(1657,8117522258917231566932),(1658,247724370938896420),(1659,382836208453361669),(1662,54407786769205916978675764),(1663,495452589698506793),(1664,563013732344234035),(1665,631425893117021212385293271185),(1666,1157565308946219104),(1668,6308978775),(1669,8523571287),(1670,9372085538152712339582),(1672,378313914779222020),(1674,6308945939),(1676,6308945927),(1677,3468379745205874638852),(1680,631425893116989687187901677713),(1681,5192923331761572781402765900259369),(1682,77380661420846272550281435),(1684,3099269199706716258310),(1685,9372085527155850346583),(1686,9335137998565105508516),(1688,75566940622994009411387555),(1689,77380661434358719961358498),(1691,1153061708514320559),(1692,522473088689184773),(1693,56631157809239),(1694,131398552559703),(1695,981900731069595780),(1696,633902378470266643821134315682),(1697,76472970819349934694113449),(1698,60480052510807),(1699,76472860098353095253442692),(1700,1153045214430666959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188c26189310c65 0x68c13381250ba2 0xfd415f8227044a 0x17fc13d880e824b) (w 0x1abc1f7808b10de 0x1dce2c086cb17ee 0xa6431d86750f21 0x1dcc2b7812505a2)) (q (w 0x33c0a388af0bea 0xfec1fa80a7025e 0x2fc0b4841f07ee 0x1dee1e881ef0b02) (w 0x16c0ed80ad1145 0x21bc02385ff138e 0x1ab41f7808b0776 0x1d5c36c82f3019e))) (q (q (w 0x7bc1e8877b0d92 0xfd4053801b0b16 0x2b62c08169017e 0x174c559820f1231) (w 0x113a107c58109da 0x14a415082d70022 0x198c15f81250bd2 0xbc43941258c4a)) (q (w 0xa8402083d18c82 0x17e409282d105aa 0x309c24c8c68824b 0x1dcc2b781250d12) (w 0x154410781f90bea 0xfec1fe83f5025e 0x2fc2c0841f07ee 0x5a43eb80cf014e)))) (q (q (q (w 0x2b42bd80ad0036 0x180468840ad814e 0x179a092c2bd0d62 0x1042fb81f98c02) (w 0x15ee15a88ba841f 0x4940208aaf0b69 0x1ac416882d50026 0x8ca2dac1ef057a)) (q (w 0x16042e98ab30eca 0x13ac4c981ba8467 0x11e413d805b03b6 0x22c1dd82f30bfe) (w 0x1b2c35786d907de 0xfd400d858b0ebe 0x1acc03d8d2089d7 0x36c07186970f5a))) (q (q (w 0xb4414a894108aa 0x10fc23f856f0af6 0x33c2da823309d6 0x159400d855503de) (w 0x107c1fa80a7025e 0x2b422080bf02d2 0xb54009820e815b 0x83e15e86b105a2)) (q (w 0x1aec3508d030df1 0x83c11983ef00b2 0x6c05680cf0fae 0x107c1fa80a7025e) (w 0x11ea02cc0bf02d2 0x2e9c19585390a82 0x177c57883631442 0x17fc2828b910252))))) (q (q (q (q (w 0xfbc04583bb008e 0x17d43b180cf0d6e 0x29c20c85650eb6 0x1b4c0b4841f07ea) (w 0x2b605f83fd00b2 0xd8c510832b06d5 0x2e4409485df15e2 0x11c2ff834708fe)) (q (w 0xfbc04583bb0ec6 0x110406785b50d6e 0x106400d8555015a 0x107c1fa80a7025e) (w 0xff402c86d302d2 0x29c02c8503017e 0x29a02cc0bf07fa 0x16602c81690f3e))) (q (q (w 0x29e31d89b500f1 0xa2a056c2ff128d 0xb7458d406780ce 0x31fa05fc5810956) (w 0x1b7c38482bd18d6 0x5a602c874900ea 0x5a2119c5d91581 0xf406a416982ea)) (q (w 0x2f1c09c826d04d2 0xb7608d8c3f1882 0xaf41a3c11b0efd 0x1d2436f80590e12) (w 0x244445343bb80b2 0x140e475843689d7 0xeec0b483e1074a 0x3524445861c8a0b)))) (q (q (q (w 0x16d61f08b1f096e 0xe942da84eb0dd5 0x2d3a275c3e10dce 0x348a2dac3a507c2) (w 0x2bcc68645f98b02 0x15945ca84371a46 0x2e6a312c3a507c2 0x241457e8be902f6)) (q (w 0x18942628b8301a6 0xe942da81d50bf2 0x11041f085650b16 0x5a41dd850509d6) (w 0x1fcc37540d39582 0x10ba275c6e70dc2 0x30443884505874a 0x16d615e84eb0eae))) (q (q (w 0x13ac3ad8c110e29 0xeec06985d5057a 0x24e438545f982d2 0x13ac2da85f903d2) (w 0x34c2ea8169057a 0x131445044eb8776 0xaf437386eb0b6b 0x11542a38b1c8bf3)) (q (w 0x324c1688495052a 0xfd43c046258aca 0xe943128339085e 0x18963b682bd07c2) (w 0x17e431281e90e21 0x61c32f46898baa 0xbe416f893b0c2a 0x241457c8be915fa)))))) (q (q (q (q (q (w 0x1a240ea8b83098a 0x1642c585f90c4a 0x34c27584410baa 0x34e1dd81690912) (w 0x1754065875d0df1 0x32e1f0858b0ec6 0x146c122807b1901 0x1d4c075882d0d4a)) (q (w 0x274c106812689d7 0x13ac14a8a6300f6 0xfc01e80390d5e 0x75441280eb027e) (w 0x1d7c3a985510196 0x16ba093c3a500b2 0x152c57682451296 0x2aac3868a630a86))) (q (q (w 0xe9409386f90122 0x32c0ea83e10aca 0x1b8c3af87530aa2 0x1640b483bb01a6) (w 0x12540b38c928197 0x49e1f08b1f0baa 0x59e14285b912d1 0x16bc2a1808b12d9)) (q (w 0x2bf424a8167048a 0x7542aa83a51926 0x49c3b1856507c2 0x1164011810c824f) (w 0x33a425b831100a6 0x1abc208840d08f2 0x49c19c834f085e 0x32c1f084890df2)))) (q (q (q (w 0xe940b486e30ebe 0x22fa029c3bb01a6 0x14c0488a63055e 0x34c36583e1074a) (w 0x10da029c0cb0776 0x15942c085d5174e 0x34cc5a440cb87c2 0xde442f40d38baa)) (q (w 0x49e49c8710821b 0x9bc0b3c94311d1 0x164106c70902d3 0x31fa1ddc059122a) (w 0xeec384805902d2 0x16942d543bb80b2 0x11e62c085650b4e 0x13ae0ec84f3041d))) (q (q (w 0x1b1c04583ef08f1 0x2efc261855100b2 0x11e602c87470876 0x146e262826f17d5) (w 0x1d3423c85a58ea2 0x1c2223cc0590776 0xb7a23cc47900b2 0x23a419183750a3a)) (q (w 0x91443745ab84d2 0x13ac2d582850bf3 0x1d3440e8899177e 0x7bc0a3808b0876) (w 0xeec09780590e8e 0xdd428e8bc289d7 0x1bd22d5c78111d2 0x177c2c084eb0662))))) (q (q (q (q (w 0x11e438480590776 0x117a1ddc05300b2 0x16aa23cc675149a 0x59c137876d1132) (w 0xe940ba80cb00b2 0x146c3ad44eb8776 0x13ac0ba80cb0eae 0xeea275c3bb074a)) (q (w 0x32c38a451b82ea 0x146c27583bb074a 0xeec093870a8777 0x1cfa093c4eb0a36) (w 0x13b41bd83e109c6 0xeee63f8a1106f7 0x11d410480150249 0x1aaa271c1ef0aaa))) (q (q (w 0x23f431f83391726 0x253424a84b909fa 0xfbc271824504fa 0x16404586c70036) (w 0x13ae2c080590e12 0x1d4427581670e11 0x49c02c83bb0e9a 0x33a453143bb80a6)) (q (w 0x17541d28d491116 0x91427144eb87c2 0xf842b2801b0f7a 0xe94440867889c7) (w 0x351a271c3e109c6 0x222c0478ce905e2 0x17541d284eb1a92 0xbc658f84b707c2)))) (q (q (q (w 0xeec09384e30e2a 0x16413787088777 0xfbc3e4869089c7 0x1ac449e8443048a) (w 0x1b1c220812f03de 0x1c242aa805909c6 0xeec093805300b2 0xdee2ec837a89c7)) (q (w 0x2fb4168829b08bd 0xfd42178339136a 0x7bc52582bd0856 0x934137893d0d62) (w 0x1ac449e8443180e 0x10ae2aa826f03de 0x13ae15e85b50e21 0xe941f0812f0856))) (q (q (w 0x138c1bd83bb0882 0x1a421ddc053024e 0x23641f58397055e 0x15142a585a50aca) (w 0x1c2410d87e10a7e 0x404048822b0e9a 0x159436386f50eee 0x16402981270776)) (q (w 0x4041158b6a87d7 0x15943e68701121e 0x5a4275442b874a 0xeec00d82f10856) (w 0x14c09383eb06f6 0xdee2ea87ee824f 0x1643a4876302ea 0x2bdc38643bb824e))))))) (q (q (q (q (q (q (w 0xeee09383bb07d7 0x350c53182ad05c5 0x14c1dd86f90122 0x1643a483a50d96) (w 0xfac3b143bb824e 0xeec02c874905e2 0x152c59043eb824e 0x1be40808aab0456)) (q (w 0xf8402983bb07d6 0x14e02c81270e92 0x49e437854312dd 0x7bc04585f90411) (w 0x1643a3855101d6 0xeec16586f48777 0x1d463f87510b02 0x16438480590dbe))) (q (q (w 0x16469580528597 0x159447a43bb8b66 0xb2e16583bb0122 0xda1ddc5b31a55) (w 0x1fec07883f51a2a 0x208414584750412 0x1aac43781d9048a 0x12ec6908c7f1a0a)) (q (w 0xb2c363801b03de 0x160437a87470aa2 0x14c02c808b0ea2 0x14c1dd80590e12) (w 0xde165833100b2 0x1640ba837b1655 0xda165c03700a6 0x21ba119c2cb0466)))) (q (q (q (w 0x15bc5a343318a86 0xf84093437b8b02 0x8cc165803704c2 0x34a201bc2cb012e) (w 0x18fa093c1ef12aa 0xfd43fd88211506 0x1b1c00d81271a2a 0x236460441278b02)) (q (w 0x12e405c863f0156 0x91407185af1932 0x159409384750f5a 0x16043638037087e) (w 0xfbc02c80530ade 0x1d468281d50e12 0x1640a486df0dea 0x87205cc08b00a6))) (q (q (w 0x8ce2d7812788a6 0x12ac22b810b0d21 0xdc21f856508fa 0x1fd2165c05900a6) (w 0x253425b84b904ee 0x98416585df0b02 0xdc03a80b90d8e 0x25c1f7805900a6)) (q (w 0x32ac34840758172 0xdc02c807508fe 0x2304169407580a6 0x9de157845c8173) (w 0x14c02c82f10291 0x2bb435f4059806e 0x1ae436786d303aa 0x1cfc1198245051a))))) (q (q (q (q (w 0x298c2a1854b055e 0xe940488aab05e2 0x24020a4c3e10aca 0x9da119c2af0fc6) (w 0x52402c42778216 0x1d20a4c03700ea 0xa44487405980b2 0x244418847f1956)) (q (w 0x1642b283a50456 0x14c01b80750292 0x14e0678a22806f 0x166375826f0dad) (w 0x2f3a03ac3b707e5 0xf1c0dc4149853a 0xbc606788968597 0x44c64743b7848a))) (q (q (w 0x17a46768d108777 0x10341e9842e87d7 0x10ae17e84a487e7 0x114e52783171889) (w 0x1cba25dc3d50861 0x2bf416e84c3124a 0x2eb439742dd83aa 0xb7616e87331566)) (q (w 0x6b43968d3d0e5d 0x1e420d6c73f1566 0x15bc45684e384ce 0xd9c031820f0e5e) (w 0xbac16e87a3035a 0xe94394841905ca 0x10cc19c85830976 0x13dc399406387aa)))) (q (q (q (w 0x35041d984950986 0x18c3e586f10b4e 0x160c25d83a50d86 0x18e1ea84330672) (w 0x59c39787f11a55 0x1064031873704de 0x160c25d83a50e52 0x18e25d83a50e0a)) (q (w 0x1bc40d6c01b0de5 0xdc00d871685bb 0xbae206806285cb 0x26821b3c01b0d85) (w 0x130c47643b3853a 0x6c594440d856a 0x147c68044eb93ee 0x167428c859e8a37))) (q (q (w 0x4361ed810c8a3f 0x1676128824917d9 0x16b42d785810bbd 0x16ae1298bd68b4b) (w 0x147a2dac481120d 0xef412285f9892a 0x8cc47b821508ba 0x8ce2b6810b055e)) (q (w 0x306a30ac3c105bd 0x2b5c20086258806 0x145a31fc01b0eea 0x6c38246898bba) (w 0x18b235fc7070d2f 0x1a14254462d869e 0x1f5c10c44a98646 0x20f236cc201048a)))))) (q (q (q (q (q (w 0x1f423aec5790aee 0xdc39547739486 0x153c57f47778036 0x1bcc01b82dc8ef7) (w 0x1e1e62885ee8eff 0x39c4ca81810271 0x1e7e12782848f27 0x1c623d7c4ab1a59)) (q (w 0x1f2600386d105ca 0xa9607080dd0549 0xe943e5c3e3085d 0x130c1fa86c716fa) (w 0x3743d98775126a 0x19fc137836701c2 0x1b14152856f0da6 0xa9600386cb0f92))) (q (q (w 0x18b421a83570015 0x11f432886cf0bb6 0xe3a1b3c00708fe 0xd9c159838f87c6) (w 0xb84003852f0a7a 0x1f2a170c3a50b66 0xe94170847b064e 0x1dd41fa83fd0d8e)) (q (w 0x6c38b80e101ba 0xb8600382e50da2 0x1aec3eb856d0439 0x36c06f8245049e) (w 0x10f21b3c0070e2e 0x6743e8883d1486 0xa140c0867f0446 0x14842bb85d104ce)))) (q (q (q (w 0x6e428f85250ae6 0xb94368854f131e 0x1b2c00386790ade 0xdd41d5839c8f93) (w 0x1f3e17d884a8f9b 0x19c436789c31965 0x27c435c847f0902 0x19923edc63b000e)) (q (w 0x2f0227ac49709ea 0x108435d87d70ada 0x194436387b5083a 0x10f424085130bae) (w 0x2e6424a84f50cf6 0xa1414381bd0fb6 0xef400d83670e2e 0x1f343e786550c92))) (q (q (w 0x19e42b7847b056a 0x153c06e80e10d96 0x10f600382e50da2 0x13d600382690cfd) (w 0xc4c1d1841d1785 0x10f427a87db0516 0xc9c3e487cd0f9e 0x15bc23d82b5065e)) (q (w 0x1b2c07080dd0cf2 0x1c17286d106ce 0x19fa21ec3130036 0x10f417087b584de) (w 0xb8600382a50d96 0x9bc2cc82ff0c7d 0x1b4c33f8575119e 0xb84163847b0ade))))) (q (q (q (q (w 0x6c368854f06ce 0x38406e86c505ca 0x306a170c0070d96 0x1e84202443d85fe) (w 0x125c23f86c8880b 0x18fe57e84f70d72 0x33a415585871a61 0x75427c849508ba)) (q (w 0x1c23f85690ca2 0x1f6a3d0c0e101b6 0x1c0c27c8b990aee 0xcf43d08671092e) (w 0x1394367863f068a 0x11bc261800709b2 0x1b4c3da87b288df 0x1c5c1b3854f08de))) (q (q (w 0x1b14172801b0da2 0x1c15282e10986 0x75452e42a58d96 0xe441de851e85c3) (w 0x38406d8b1688df 0x28041fe8c1a8c7f 0x2efc25184d1099e 0xbfc24a863f0ce2)) (q (w 0x15d446785990f9a 0x6c38b8367057a 0x1c17286d10a9e 0x4d40ac86b88d97) (w 0x144419c82d5006a 0x37606e80db037a 0x1a3c26a899b0f01 0x37414284f50646)))) (q (q (q (w 0x125424b84a30cf6 0x1b2c00d8367057a 0x23340d284c30876 0x1c17286d1177e) (w 0x13d629188e881bb 0x6c1b380dd0b32 0x1c17286d10a9e 0x2ef4259846a81bb)) (q (w 0x15dc3e78a4f09da 0x147c16884bf0a42 0x125414a82ab0b32 0x1b242b4863f08b6) (w 0x36c0b586cb01ba 0xd9c38b82bd01c2 0xb94368854f0036 0xd2c5e140dd800e))) (q (q (w 0x1a3432384d50cca 0x694190863b0c5e 0x1f3c5de846b073a 0x148429185750aee) (w 0x6c15e85990a3e 0x1c17286d10a9e 0x194408d867e82d7 0x374277867b0906)) (q (w 0x125422e829505a2 0x38406d836702d6 0x6c38b86c90ad2 0xb9436882a5057a) (w 0x141436344b3800e 0xef420d83f50a0b 0x148429381b9073a 0xa54168833908ce)))))))) (q (q (q (q (q (q (q (w 0xd9c0b5849508ba 0x1b242b480e101b6 0xb94368801b0e2e 0x1972233c2bd000e) (w 0xe7401f87cd0836 0x148429386510372 0x12cc33d846b0906 0xbe4229846709de)) (q (w 0x117414a82d105a6 0x1b242b4816b092a 0xd9c15e80e101b6 0xb94368801b0e2e) (w 0x38600382a501ba 0x6e41de841b0a09 0xce400d871706ce 0xfd400382e50da2))) (q (q (w 0x15d42bb84d282d7 0x128c50084d288cf 0x6e42cc816b0f9a 0xd9c15e845308ce) (w 0x69421d8a430036 0x1b442a78bbf119a 0x2c820b5c00705ca 0x37e06d80df0456)) (q (w 0x1b0416880130249 0xbc24380df0d26 0x1214276816b05aa 0xaf406e84610882) (w 0x69400d83670e2e 0xa940708bbf119a 0x37e00382e50da2 0x37c09181f90c45)))) (q (q (q (w 0xb541688013005e 0x69409784ed02d6 0x2efc4668487090a 0xaf406e80e10882) (w 0x11ba009c2a508c2 0x238206ec2950892 0x2a3206fc5810ba6 0x12dc5c240e1849e)) (q (w 0x48e1f887a50b5e 0x1912092c31b0fa1 0x4c38c416b80fa 0xdcc1c24013800e) (w 0xa9613989d883f3 0xd9e14b849d0ef1 0x2bb21c2c3c11459 0x153c2ba826f1076))) (q (q (w 0x11ae3aa82c688cf 0x149c56782051185 0xc9614e832514d6 0x21ea1b3c3cb06cd) (w 0xfec3e8446f8aea 0x684259c3c90782 0x13dc27e8429084e 0x94c0778b3e8a0b)) (q (w 0x273a2afc55f111e 0x6e2311c56d077a 0xe7231fcbab0a4a 0xe42322c3751936) (w 0xf0460483a5165a 0xe941c746c9877a 0xd2c1fb8422871f 0x15a41c78c090d97))))) (q (q (q (q (w 0x15dc364887b138e 0x6c38b8291051a 0xba44fb82e50cee 0xe3e00982ef05c6) (w 0x20f40e08be30271 0x14b423f82310ca2 0xaf41cd8ce50d16 0x117432480e30cca)) (q (w 0xfec61385690322 0x108c4e38495093a 0x13b443d859b0b2e 0x1c5c2a7828d0526) (w 0x27dc17286770036 0x4c17782e305d2 0x1f1a0c8c34b071e 0x68428287d1083a))) (q (q (w 0x125c27b84fd193e 0x2cb41cb85690ce2 0xf243118693111e 0xa341a58191077a) (w 0x6c38b854f0522 0xba44fb82e50cee 0xe3c00982ef05c6 0x30241d285a08323)) (q (w 0x27dc00d87170322 0xa3417782e305d2 0x64460483e30026 0xba44fb801b0e2e) (w 0x64600982ef05c6 0x271c2b4815308b9 0xa4c28f8495092e 0x6c38b854f051a)))) (q (q (q (w 0xb9433b81910a4a 0xbbc17182e913ee 0xb9433b824f0026 0xbbc17182e913ee) (w 0xe9440641538026 0x1b262c78ae28b43 0x66c22e81070d29 0x125424b875d138e)) (q (w 0x108c1fd86c90a3e 0xe94604834b0852 0x54c349856d10ea 0x1c5c148828d0526) (w 0x6442ba86790036 0xba44fb82e50cee 0x54e00982ef05c6 0x307a367c56d139d))) (q (q (w 0x68428287d1083a 0x113427b84fd01de 0x3024338834b0792 0xe441cb83a50ad2) (w 0x148c290838f0a9e 0x19dc0c8858d0af2 0xef4367869305ca 0x27dc00d871702a6)) (q (w 0xa4417782e305d2 0x1a4c56e8013051a 0x54c1de85910d9e 0x153c38b81910a4a) (w 0x27dc17286770036 0xa3417482e30522 0x2cda0a9c01305de 0x15042c3858911be)))))) (q (q (q (q (q (w 0x175c55984d90902 0xb9629183a08323 0x12ea1c7c56d1509 0x132c3d544bb8baa) (w 0x335c31a45058dca 0x19d4144458d997a 0x82c03f80f48b23 0x1d5612381f10412)) (q (w 0x2a1a3bcc08d0e31 0x10c38c47a18122 0x1f1e02287188f6b 0x175c1d283e3171d) (w 0x10ec0a880d68f93 0x1f6e43e891a81af 0x1f861ab835d12ad 0x109c0cf82690965))) (q (q (w 0x12ce14582870852 0x198e3318a5f1a29 0xe0a3f1c3c70edd 0x10a21c1c55d091e) (w 0xac013448f8792 0x1cc1968068804f 0x1fce0ea81388fdf 0x28a3fac1d50f3d)) (q (w 0x200e33c808f003e 0x1dea406c5250e05 0x2f643ad480f83de 0x22c39b48118eda) (w 0xfb41ed8008903b 0x20b61f180269057 0xa2a418c3df13c5 0x135241dc1870302)))) (q (q (q (w 0x68c4fe484197fa 0x21360cf89fc9097 0x200e3a883a51005 0x2132437c01f0cf1) (w 0x14940f882871372 0x93c3bd880f0516 0x3fc08187010eb6 0x1d1401b876f01c6)) (q (w 0x1ada426c6790e6e 0xbc40bc81bd0406 0x8f4122818d0516 0x21f636980b7017a) (w 0x1f4403582e70d6d 0x1f6a02fc19b00be 0x424380875b049e 0x12bc38047db820a))) (q (q (w 0x2a405a824504ae 0xce402f87db02f2 0x10a44ab83f707f6 0xf6c2128aa3131e) (w 0x1b4c43e83bd07da 0xdc3b7854f01c6 0xe94416405f8046 0x1bac33c805f0ea2)) (q (w 0x1d14045886f109a 0x2adc408405f8e6e 0x5e410982330d6e 0x6343a8826505e2) (w 0x2f41d2823d048a 0x38c3698027016e 0x7c045876f0a9e 0xfdc41e42338046))))) (q (q (q (q (w 0x4e42118c9317c6 0x1db403581d50672 0xc4c35b8a0f00ba 0x263c3a88957019e) (w 0xef41f183ed07b6 0x38c00f80230466 0xdc3b7854f0dd6 0x17c39b87450cf2)) (q (w 0x2dc44a80bc80d7 0x8c07f80fb0467 0x8f604580370cf2 0x283c380824f1021) (w 0x1adc01180ff0206 0x1d444ab80cf0cf2 0x8f41f183ed07b6 0xdc3b7854f01c6))) (q (q (w 0x1adc0678802847b 0x1ac11e814d008e 0x17e3a2873700be 0xaa2035c133044d) (w 0xcf4564414d85ea 0xbd61ed8392847b 0x29fa369c52115a9 0x22c2d047db855e)) (q (w 0x28c010828c8b43 0x175c4cf48038b42 0xf1c4c884289023 0xca41818cd8905b) (w 0xaac5694329876a 0xd741ab8cd8909b 0x21f62618ac490df 0x3362445c35919b1)))) (q (q (q (w 0x10ca447c35506b6 0x29bc287489591a6 0x229e0fa83ba912f 0x332456c01908bd) (w 0xd7c66c48af8156 0x72e0e584fc916b 0x1a8245dc0430d25 0x264a468c359019e)) (q (w 0xb1c67048d38a56 0x236e1eb888e91af 0xc0c66c83d305b9 0x10fc575862c91bf) (w 0x13f408884490dee 0xfc09e813f118e 0x239e37e86d503ae 0x15e40e381d10ee5))) (q (q (w 0x21ec27e85210aee 0x32ac17441c7892e 0x11fc379801b0de2 0xce435d81c70dee) (w 0x239c1ab86a10626 0xcac19383570d42 0x1bf41de833911be 0x181a0e3c77f0dfe)) (q (w 0x1a4a0e8caa512b6 0x2a6423d46078096 0x181c2f085c70a82 0x1c042b7888503a2) (w 0x1bd41de86bb184a 0xda445d832d0656 0xc0c0e38a2106c6 0x1bcc3bf86fd0652))))))) (q (q (q (q (q (q (w 0x33620e8c8db038f 0x1bc421483db11a2 0xef419c86f30036 0x74437a81c70606) (w 0x6f438d8afc838f 0x1a4652820f0bea 0xcb4577860704ce 0x1a8408688bb19b2)) (q (w 0x1064211881b0bc2 0x6c37883030672 0x1be44c784ed0de6 0x1bfc2a783bd038e) (w 0x1bd20e3c6ed0efe 0x1bc40e381d187c6 0x222a0e3c6f30036 0x10a406786a1021a))) (q (q (w 0x1bc418183bd0672 0x71c37e86f30036 0xcae1e9888e8653 0x1bf419583290de9) (w 0x1bcc00d86f1038e 0x1c0457081d0838f 0x1bcc00d86f1038e 0x324a0e3c3bd0672)) (q (w 0x192433241d1892e 0xcae08686f08653 0x21aa196c05d19b1 0x12f42df4297852e) (w 0x16ec18e82d086d3 0x10c225ec3ff0676 0x244a21ac435038e 0x15f463645bb811e)))) (q (q (q (w 0x15d42df87ab034e 0x3ee07d802c8afb 0xa222fac3db1449 0x3ec0bc460782fe) (w 0x1a4180805b0d26 0x2dc0548aa500e6 0x201207dc0510d76 0x174c51c46bb8a9e)) (q (w 0x285c0db88088e37 0x124a0dbc5810b96 0x11fc336480584de 0xc2c158466d887e) (w 0x125c2f9481b804a 0xc5422945f3853a 0x8ec0c481aa88a7 0xdd41bb8c148357))) (q (q (w 0x20e429285aa90d7 0x29240a6488b8ab6 0x640c284490856 0xe162ab8384911f) (w 0xcbe163832f143d 0x28c43ac8c110ec1 0xb245dc6e910ce 0x9dc43a8ae70142)) (q (w 0xcbc45d848b055e 0x15142a4854b0422 0xdc2b680910a7e 0x14c03986b48423) (w 0x20fa43ac023003e 0x22ee3688a0b00b6 0x136156804d0621 0x91417888bb0d69))))) (q (q (q (q (w 0xfd43a78875043a 0x174423185070a12 0x121c27684d9188e 0x15b437480990916) (w 0x1cd400d87428623 0x21d600d872a890f 0x1d1445dc01b0e6d 0x236e2b58a8a91a3)) (q (w 0xb20a9c1530cf5 0x6c3a0467b8126 0x1b6c00d86dc91bf 0x1741ab806c91cf) (w 0x23ae342842a80db 0x23b62b48ce908a9 0x1ffa411c29d1045 0x68427883210756))) (q (q (w 0xbfc14285bf0b7a 0x93c3cb857514ae 0xf7c30e44f18a9e 0x93c4de45bf87a6) (w 0x133438e859c91e7 0x7462ba81d10e06 0x167c0cf82f90fa1 0x2a8c4c7828b050e)) (q (w 0xd4c5db87ae8b3f 0x14943fc47af8956 0x89409a8cb491eb 0xb5c3e780310452) (w 0x1ff209ac2f705f6 0x233c2cc844705fe 0x166c1d585750a9e 0x1dd4190854f0aea)))) (q (q (q (w 0x14ac32044478f66 0x149c10b859891f3 0x23ee29184a30aa2 0x2fcc21286cd084d) (w 0x89432182268d9b 0x158c2ea81b68c87 0x4d427e41b787d2 0x167441e83451052)) (q (w 0x133441c84670492 0xc84200826f0a9e 0x27a209ac5750f76 0x111c12482511982) (w 0x1eec190826f026a 0x1bfc37986ed0aea 0xa6c39841358efe 0x18d43e7845f1052))) (q (q (w 0x166214dc4d11166 0x1cc612882850302 0x34543b883750535 0x1ac40b382730b72) (w 0xbe45b84273857a 0xe8a14dc7cf1052 0x69c3d5490197da 0xf8464449058eea)) (q (w 0x12ee20584ba920f 0x9da486c533196d 0x156c64f42778ad6 0x244e2ac8c769223) (w 0x34a48ac3f1175d 0x15741d940d38a6a 0x16ae2ad85aa8767 0x1f6a29cc5390b69)))))) (q (q (q (q (q (w 0x146436945b5812a 0x48e2c081228a33 0xe0a257c55b095d 0x15843aa4383853a) (w 0x18b6097862c8da7 0x1d563a28aed0e0d 0x2b2c25784951615 0x1f6e12782950702)) (q (w 0x24665738c170465 0x6e23bec77d0465 0x12541a9491d84fe 0x175c2c38d24924b) (w 0x17940d484729263 0x2aca0d4c56f0a82 0xd5419b49398826 0x24ee0048152866f))) (q (q (w 0x15ac15181010f85 0xf3441447c3887e 0x19863178661107a 0x25062bb83ab0b35) (w 0x1cec4a1c01b0e59 0x255e1a18cb09297 0x8cc05e818d0059 0x11320c6c3030602)) (q (w 0x261c09c495982fa 0x8c4117822492b7 0x10bc1aa85da845f 0x1cc41dd4231972a) (w 0x7dc0fa85250442 0x6c01b872e92d3 0x1ea24c3c73d12eb 0xc5c3d547a98636)))) (q (q (q (w 0xdc36d49958632 0x69c23646db8dd2 0x534169499f8346 0xe94243414d85aa) (w 0x26ce1f184369353 0x2d524dbc5551029 0x2f141c749b9846e 0xce41af874f0b9e)) (q (w 0x28c03989e11352 0x7540e9876b0d6a 0xcbc45549c3837a 0x1dbc2a28549138f) (w 0x99c3d087bf02da 0x1d84144824516ba 0x4e43a7811b0516 0x1b4454c80a31352))) (q (q (w 0x270c4d7810501c6 0x42c3a1801b0e6a 0x234374802b0046 0x1e864d480a282db) (w 0x1ba40b683d90d69 0x17220b6c6ff01c6 0x15bc2f0848b0352 0x1a43b081df035e)) (q (w 0x1da434a805b1822 0x1ad43a18b5d0ede 0x28c4d4874f019e 0x414011875902da) (w 0x1bfc04686d10216 0x64c034416d8dd2 0x164c45580c90312 0x4441338761065e))))) (q (q (q (q (w 0x7f41138225176a 0x2c8429f81ed0a8a 0x6c5ae87350ede 0x91417886b50e86) (w 0x1b440b688f7042a 0x23410084190dd2 0x741db86b4811b 0x76374808d0086)) (q (w 0x22da046c111178d 0x19dc064c5bb0a96 0x19da0c9c0a302db 0x201c4fd43b78086) (w 0x1f241f188810ede 0x26a42b6822b0e26 0x8ac33b86e903a6 0xcdc29581148b77))) (q (q (w 0x17420882250986 0x1dbc2e7826f17d6 0xccc55e83f307be 0x1d0c2dd86b506c2) (w 0x15b404887130cee 0x11243ac41159352 0x13f409f88c90c5a 0xcde3b5803f069e)) (q (w 0xcdc35a83e30665 0x4543b581d50cee 0x15b4048822b0dd2 0xde41e98aaa822b) (w 0x45608a874e8667 0x15b4048816d0f41 0x45608a874f074a 0x24411587b10145)))) (q (q (q (w 0x15b4048819282db 0x84419789dc8327 0x2a643b0822504ce 0x14fc0f685450a92) (w 0x1d6410e86b51822 0xabc01580251612 0x26c2b68091052a 0x1d0c5ae876f0cee)) (q (w 0x84608a86e90e26 0x1d843b483111461 0x23a4082810b056a 0xdb42a3821d0742) (w 0xe5429e85430a96 0x15b404886d10422 0x1d0c5ae876f0cee 0x64c08a816d0e26))) (q (q (w 0xe44059802c8423 0x173c15a8abe805b 0xdb42a383790742 0x2bc45143118ade) (w 0xf6c2b68989107e 0x30443b083110f6e 0xabc01287591532 0xbc435a802d055a)) (q (w 0x1dbc10882450426 0x26c33b874316ba 0x1ba438980910da2 0x27c0c9811502da) (w 0xb400e8676805b 0x152c367401d822a 0x7433b889b055a 0x173a0b6c02d07da))))))))) (q (q (q (q (q (q (q (q (w 0x14fc2a2810d11b2 0x19dc5ae889b0ede 0x1f9c0b68743022a 0xb42b68091003a) (w 0x14c4514401d8e26 0x24629a8b6a805b 0x1d8200ec01d090d 0x456088811b164a)) (q (w 0x202a0b6c5511341 0xa741c48acf05fe 0x8460e48a2e8327 0xfdc16f892f091d) (w 0x1302109cc9d07f6 0x1aea0cbc197061e 0x2412187c4a3042e 0x18ac27d431187fa))) (q (q (w 0x1f5c5e043378846 0x20c448f843487e7 0x1dfc37f44358bae 0x69c32c844c891f) (w 0x1c0c14285210aee 0x297418c85571732 0x125c649871d03aa 0xb344e5836a8a6b)) (q (w 0xb3c09e45bb856a 0x1f4443d81a50a32 0x122c2dd86451836 0xd2c29a824904a2) (w 0x324c26183190e3a 0x4bc22086f314ba 0x1be424b855709da 0x6b60d681d5091e)))) (q (q (q (w 0x122e24b85c114b9 0xe1437885a10de9 0x122c38e81eb1226 0xa5412482511926) (w 0x6b424b816d0a6a 0x2efc37c41ad891e 0xb5a245c4c309b2 0x26fa14cc2990e3a)) (q (w 0x30c409d448f856e 0x146669c80ed0872 0xe4229ac8770449 0x7943fb45bb855a) (w 0x170629885c683cb 0x23aa2e7c55713dd 0x1294489462b8646 0x1aea32cc68505be))) (q (q (w 0x13c43f46d19076 0x186630c8c188f43 0x281a3d8c3730101 0xad428c47b7807a) (w 0x178228cc7b7007a 0x1f5c05e47b78b02 0x167460d87968f7f 0x1f9e22982de8b3b)) (q (w 0x11b22cfc59f0851 0x267c144819d0342 0x10d61d2843488db 0xf2421182f90b2d) (w 0x201e19186588fef 0x2f42405c26d0bd9 0x186c2f481190072 0x1b2428f48778dda))))) (q (q (q (q (w 0x127c0e546c98b2e 0x199415e84d68397 0x309c31d86490d1a 0x2ee243dc3fb07ee) (w 0x18ec5cc868d147e 0xadc1f9487f8fa2 0x108c1de83c110fe 0x13f427b81a110f6)) (q (w 0x1bdc2b4854f06fa 0x21ee376834b0396 0xf4401e8d150d01 0xadc24783fb0cca) (w 0x28cc42e87be8d03 0x248c21f829508ba 0x1994006803d0e46 0xf0432a864910ee))) (q (q (w 0x1bdc68a8423077a 0x1bb436a834b0d02 0x258c0d382288f7f 0x25c441e81c10226) (w 0x1924332839b19ca 0x1a043df83f7184e 0x153c1be887b092a 0x1bdc2b486d50dda)) (q (w 0x1b24214439b8696 0xd2c1cd83c9093a 0x3384391439b8a9e 0x23ec33a4649856a) (w 0x345422f8b4b073e 0x18041dd46818232 0x15cc23d89ef056a 0x99c13485930a82)))) (q (q (q (w 0x25a434083f5044a 0x15bc28c858b0222 0x27bc3b945198a9e 0x9a413685250a52) (w 0xfec1fb8229044e 0x1be428c8b270a9e 0x1bcc3808c110916 0x122e37686d50dea)) (q (w 0xd1c1d088d319f9 0x1bcc24586f70c92 0x1c0436a86ed09da 0x6b41cd86f28917) (w 0x1b5437a848b0dfa 0x2b5c37941ad85ba 0x1bfc37a86ed035a 0xd6445a41ad8efe))) (q (q (w 0x1bfc56b86ec8737 0x122e37a86f30efe 0x108a28cc3150845 0x1bf4300c33f07f6) (w 0x11c07d46498dea 0x33c08686a119b2 0xf1c21386f10fae 0x1bf4324833f077a)) (q (w 0xc4c2458701035a 0x1bd41fd877f0dfe 0x11c1cd8b0081f7 0x109c06786a103ce) (w 0x1bc4086833b19b2 0x122c38081ad0dea 0xf1c28c433f8626 0x1bfc07d833f104e)))))) (q (q (q (q (q (w 0x3ee37a83fb0efe 0x17c41bb88e90cc5 0xcfc0068692867f 0x3ec1e083c905be) (w 0x1dfc37f81ad025e 0xb5228cc6f50dda 0x106c28c82bf07a2 0xcb228cc6f50dda)) (q (w 0x11c039807100a2 0xd34350832d83ce 0x109c0d686f50672 0x122c380810d0a32) (w 0x1bfc37a83c70de2 0x31bc03c45198efe 0xf041e4863b0c4e 0x1bd437685190dfa))) (q (q (w 0x1e607d877f0dfe 0x6b4097878d0c85 0x1074376863b0c52 0x1bd41e083c900f2) (w 0xaf407d877f0dfe 0x1e420e83a3057e 0xe6c19640798dea 0x122c38081ad021a)) (q (w 0x1e437a86990d42 0x325c41e432d85ba 0x245c0dc859704fe 0xfdc2b7854f131e) (w 0x108c21486f907ea 0x17841a58699041e 0x1c040d6812f0dda 0x1bd43bf86ff0916)))) (q (q (q (w 0xcb437e807901f6 0xb7421a80798de6 0x2dec139813481f7 0x1bfc2a785750e62) (w 0x4d613786f30efe 0x3ee37680fb0e02 0x6b6379801b0655 0x125c37b82af0d25)) (q (w 0x21bc35081d911fa 0x6c3788391035a 0x1dfc37f80790de6 0x1f5c0e380fb0dfa) (w 0x10ba07dc6f30036 0x6c37883e30826 0xe9407d80790de6 0x1e4379801b0de2))) (q (q (w 0x4d437640798e02 0x44c4ad407980f2 0x4d620788bc81f7 0xd542e681ab0a25) (w 0xf944fb840f09be 0x1cfc25588e107aa 0x11920d5c5810d8a 0x1af439e41ad881e)) (q (w 0xf541f289f6838f 0x18e205806285bb 0x27da195c2fb1091 0x16f2196c40b081e) (w 0xe6e137811b11ea 0xe8e21f847d11b5 0x26e21eac8f912a9 0x8de11b85b70646))))) (q (q (q (q (w 0x73221ac0371285 0x1814041893d04da 0x5407a861f0c36 0x11966668d1a839b) (w 0x332245c3db1119 0x279a26fc769082e 0x2f7228cc7d1038a 0xf7c2dd45b78696)) (q (w 0x15b404e80c887bf 0x17c60fb88a68193 0x18a601b801b0e65 0x1e4411381a30241) (w 0x18a43b5412183de 0x187e30f8a548347 0x1cba260c30d0981 0x1ce2321c73d0036))) (q (q (w 0x1ddc39c464990ea 0x1a0621a873a8cc7 0x19b429c87af14c9 0x19b62928a568a73) (w 0xc8a349c01b0e71 0x19b410546a184a2 0x125c2ab88168d93 0x1bb641f80bc8dab)) (q (w 0x1bc61ee83f11651 0x1bce42282b71201 0x2d237ac9910fa1 0xfdc684407580ea) (w 0x125c2ab87948def 0x2441585ba8df3 0x84e19182128b77 0x1c62030c26900c1)))) (q (q (q (w 0x9b461d46fd8096 0x17c411446ff84de 0x46405245f1844a 0x9344128b631826) (w 0x2960ea81ef048e 0x140a10bc21717e9 0x93c0aa450387c2 0xbd61bc82f48e03)) (q (w 0x125c4de80dd0da9 0x5544aa8ab48e47 0x38c40a473f83de 0x1dde53981528ee7) (w 0x109a2a3c5471419 0x9ec066477f9292 0x13c34a479580b6 0x34fa05ac795016a))) (q (q (w 0xe2c09347bf8012 0xf5c49d41278a96 0x914458438b87ce 0x157453585f31186) (w 0x241c12f45f3853a 0x27a212fc4db09ba 0xfdc62e44db8226 0x17c424f851a902f)) (q (w 0x132c41e4827844a 0xf741f8893a9093 0x21761278ad887e3 0x1662437c62f19e1) (w 0xb262ad82530592 0x26f410583810a3d 0x125c40688778ab6 0x1fce08d87f2901b))))))) (q (q (q (q (q (q (w 0x1992405c2691015 0x1e243dc497093a 0x261406346238c46 0x21fe20b8b6c818f) (w 0x1982446c5311715 0xa9465c840304ea 0x153c5f487ab0f66 0x1b4465e42758aea)) (q (w 0x1b6e00d86da8da3 0x189237cc6f90dc1 0x1643ba462585fe 0x295c3cb862500b3) (w 0xccc2ba8079049e 0x175c30e86eb0752 0x1e8c217843106b6 0x1ba42a785bf06fa))) (q (q (w 0x1ffa1d4c6df02ea 0x16437546258f02 0x1ba41d483f50826 0x28a02cc6df02ea) (w 0x25c03c43a9845a 0x1e8e4f0861c8dd3 0x226e2708ae50b91 0x1e2453c3fb1399)) (q (w 0xf0421240898112 0x22d629582c89163 0x1bb245bccaf0fa1 0x1343284097812e) (w 0x17fc0548265032a 0x14435c80b7017a 0x13404a8650809b 0xf7a037c05100de)))) (q (q (q (w 0x13ea047c3a5011e 0x2cfa0cac4cd12f2 0x20ec1458a5702fa 0x2d82132c24d0aaa) (w 0xd2c0e543df86ba 0xb5a376c7d10cc2 0xe8245ec32b068a 0x65416682cf10d6)) (q (w 0xb3601c8b830aea 0x20f437683451925 0xb366858b83059a 0x1e2167c3e30461) (w 0x41403c425d84ba 0x3e607c8078820b 0x1e210dc21b00f1 0x86403c421f843e))) (q (q (w 0x87610e80788433 0x1e210ac21500f1 0x26403c40938126 0x159e2b380788133) (w 0x1e22b6c56d00f1 0x8ac03c456b8ad6 0x3fe07f80788457 0x1e20fec1fd00f1)) (q (w 0x40403c425784ae 0x41e08380788203 0x8b2085c10b00f1 0x98403c422d8402) (w 0x1bb641f807884c3 0x1e212cc25900f1 0x254403c483f91ee 0x22fe45f807890d7))))) (q (q (q (q (w 0x1e2469c9af00f1 0x25bc03c48db93be 0x23ae50a807891c3 0x1e23f8c7f100f1) (w 0x2c1c03c48f79556 0x23ee590807891f3 0x1e2480c20116b1 0x2d4c03c4905947a)) (q (w 0x1f4e3e98078922f 0x1e248fca7300f1 0x2b0403c4927924e 0x250e6328078925f) (w 0x1e2151c2a300f1 0x101c03c46958d2a 0x1f163e28078880f 0x1e23b3c76700f1))) (q (q (w 0x1fa403c49499382 0x254661780788fd3 0x34aa4adcc3900f1 0x9dc03c49698402) (w 0x1b6636c807884ef 0x1e2119c2010465 0xe3c03c46cf8d9e 0x19ee33d8078871f)) (q (w 0x1e23bec2010ef9 0x8040c647c38f86 0x24661008918831b 0x1e2199c33300f1) (w 0xb403c401d803a 0x2460488078805b 0x1e20ffc20103fd 0x313c03c47798ef2)))) (q (q (q (w 0x326064807892df 0x1e21d1c3a300f1 0x2d403c47778eee 0x49e0938078816b) (w 0x1e22f9c5f300f1 0x1e7403c425f84be 0xea610083a88f3b 0x13203cc09700f1)) (q (w 0x804037404d8402 0xa9c3f68bb080df 0x8061af8072812f 0x1012153c1d7027d) (w 0x15d42de87750642 0x1fc4b08206880b 0x44420684588fdb 0x125427d82d50a66))) (q (q (w 0x18b409e829501c6 0x231c15388fd069e 0x4bc27681d7007e 0x4f461582d483af) (w 0x10360438a7e854f 0x25861ed83ed1275 0x12b428b830108b1 0x25c631b8b3a895b)) (q (w 0x22c10585610e51 0x1edc2e6498580f6 0x314a3dbc56f0ba2 0x15324c4c473113a) (w 0x1f422a6c58903fa 0x324c0d383190e3a 0x1a5218cc49705c2 0x8722c4c6ed1152)))))) (q (q (q (q (q (w 0x200a12bc1fd04ae 0x924350471d874a 0x2d43ca86ec8d43 0xeec5f3845e816b) (w 0x127c6398bee8f2b 0xf5c5564803892e 0x156c36443d78816 0x9d65bc82748d93)) (q (w 0x15d43ba873117d9 0x9bc1bd87369153 0x8ac10a437b84ce 0x6044ac49a18126) (w 0x14bc29f821a92b3 0x26be0728cd29353 0x1d02043c08705c5 0x93c4fa49b98c5a))) (q (q (w 0x270617f84a4937f 0x9141278c2d0e85 0x95640582549387 0x272603f8791102a) (w 0x17ac12787db1689 0x2ed438347db878e 0x207a4e5c6dd03da 0x2aa20d3c1a5034e)) (q (w 0x2d5c28f8579092e 0x69c27d49cd8372 0x10c2da41a78382 0x42c38c49cf8216) (w 0x224122821513ab 0x264e4c9815693b3 0x7b438387c7037a 0x4042b580890436)))) (q (q (q (w 0x264e552899293bb 0x25bc20981af0ba1 0x99c088873902ae 0xa143aa8227019e) (w 0x264c35487070516 0xb43e389d90d8a 0x7f40f687071352 0x4042b580890436)) (q (w 0x9744e3496f93ba 0x1b14133826f0e8a 0x4444e5873d03fa 0x85411281ed044e) (w 0x7b441f89a9005a 0x25bc38387790436 0x8a23bcc9d50ad6 0x25be13789e90236))) (q (q (w 0x319c48880eb1381 0xf8c3a7499382c6 0x70430949c1849e 0x271e1f086628c27) (w 0x27fa3dfc3790f7d 0x17e422c453b8a76 0x15f63fb857c8bf3 0x22e24e5c54f0b2d)) (q (w 0x22e628f859b09de 0x131c160889f0739 0x1b44143439d87f6 0xd5c20887ca8da3) (w 0x27562eb8aba913f 0x8c62d984110461 0xd444083a9117d 0x13f424b88c70dc2))))) (q (q (q (q (w 0x168414a842f0672 0x10b437388890116 0xf8c11886eb081e 0xdc35c889f0d3e) (w 0x162118c6dd0db6 0x16611886dd0832 0xe4c53385690dc1 0xc0449d87bf0666)) (q (w 0x16fc0458391052a 0x1b6c02c82310dce 0x91439143018dba 0x33a418586e1017a) (w 0x10bc2ed840b1276 0xdc04585a1086e 0x16437382310b7e 0x16618086dd0db6))) (q (q (w 0x162118c5750de5 0x41c10e4059874a 0x13c1f687a2820f 0x1a5408689050b12) (w 0x14c36f43018d72 0x444593430b80b2 0x9ec270805b0376 0xe4e35c89050602)) (q (w 0xadc32a82db0bd1 0x34641a583f318ba 0x15b41be82f307da 0x1a7c1c986e71a2a) (w 0x2b5c37586e90616 0x16436f86d70db6 0x24ec43f858485b7 0x1784086827b05b6)))) (q (q (q (w 0x1bac185869f0726 0x1ba436b86db15ae 0xb6e01b80590dbe 0xce41d4c8930ca1) (w 0xef44b0842300ba 0x1a7c1c982db0b12 0x1bac37486b90616 0x1b7c36b86db15ae)) (q (w 0xa5437c42db80b2 0x10c082840d0b6a 0x1ba42c483bd0ca2 0x2b5c37586950dce) (w 0x1b7c35c86d70db6 0x9a4109430b80b2 0x84e58980cf04da 0x5ec109830b0d3d))) (q (q (w 0x2b5c37586b90d2a 0x16436f86d70db6 0x238c37142138dce 0x9ec2e684c309ce) (w 0x2b5c37585e10426 0x1b7c36b80370db6 0x84e16d83f500b2 0xcfc367836d0c81)) (q (w 0x1944179800d055a 0xfec17983ed05be 0x12c4f042f387ee 0x1a84529430b920a) (w 0x18416f8323067f 0xc2c34f80cf05ce 0x66c179861d0ca2 0xfdc1fd810d0d72)))))))) (q (q (q (q (q (q (w 0xa240e186a085e7 0x18ec16f8675050e 0x5ec34f80cf05ce 0x84c17986950602) (w 0x1bac16d83fb07ee 0x1ae437486d715ae 0x70e02c86df0db6 0x19d41a086f70c75)) (q (w 0x33c14382e70966 0x33c13286d7049e 0x1b6c0e180590dbe 0xfb41af806e8427) (w 0x1741ac83a880df 0x84c34f806f0c3a 0xea2037c10d0386 0x1e4436b421380ba))) (q (q (w 0x24ec1098aef04ce 0x10c0c642138d3e 0x2404026865100a2 0x84c1f68051017a) (w 0x43404581c30d3e 0xdc02c806f0bc2 0x7640678836809b 0x1b6c03786e7009a)) (q (w 0x1360e180590dbe 0xf0442487f70c49 0x295c127854f0f2e 0xc444d581c30aea) (w 0x1b6c02c86df16f2 0x14ac164823080df 0x21240378c7b11aa 0x1e5c4d58a570782)))) (q (q (q (w 0x15d418887f7049e 0x134375888316f2 0x16436f86db0a9e 0xfe4458404d8386) (w 0x1be1f68a3680b3 0x13e2026c04d0db9 0x9340e78209030a 0x12c04980bc831b)) (q (w 0x84e2ec84328387 0x13da118c3170cb1 0xdcc64642db867a 0xc06303828685e7) (w 0x6764bc819d0e95 0xd0618b8ca70dc9 0x27221afc4d10f65 0x17ac2ac81ef16ae))) (q (q (w 0x7143724373849e 0x1a1419d84a50846 0x185c31085ed0c5e 0x12bc14b8acb01ea) (w 0xb2c29185770af2 0x1fc12785590882 0x14945ab42978bd6 0xa5e12782cb052e)) (q (w 0x1d640d830700e9 0x2b2c5a28449095d 0x8f2183c3c7049e 0x14c020423d8696) (w 0x19542fb8cbb0727 0xea603e816b0bce 0xc74520828309f5 0xd2c16881931252))))) (q (q (q (q (w 0x12642ae893f0752 0xea61a582d10062 0xe0a04bc07f012d 0xb1453643f390da) (w 0x193c52a80010022 0x157416f86330c42 0xb16293814906e2 0xc5616b831514d9)) (q (w 0x239a032c06500cd 0x2bbc219404d809a 0xfe620889a480cf 0x16b2206c2eb1651) (w 0xac21f2c3e50e4e 0x1e5431a42b18216 0xa742d087288823 0x150c3ec442d852a))) (q (q (w 0x1ca4045894d074a 0x15541058193048a 0x12140ac4437892a 0x1d542ec81bd0f8e) (w 0xf841d28b1f0f1e 0x18c4134879087c3 0xf84394816b82d6 0x1ec11382050222)) (q (w 0x125407180f1086e 0x10b40b687e51896 0x118421d8a4b149a 0x101c0f78555028e) (w 0xcc53643e18d02 0x9b43c84437805e 0x21c421b8bf90893 0x10de2aa809700fa)))) (q (q (q (w 0x2c7c252caf70e89 0x27dc47884a48967 0x12ce4c384b30612 0x5c60f7800302e1) (w 0x298c48783790965 0x1ec21b8729074a 0x5d41984379825e 0xfa41d2808b12da)) (q (w 0x1d042c688d08663 0x17642ea8cbb0cce 0xbfc4e18ca9079e 0x149c1b8844b092a) (w 0xcc43948acf0712 0xde41058245048e 0x51c2c58419085a 0x1a0420381ef0aaa))) (q (q (w 0xddc474437987c2 0x24f468843cf88f2 0x1e421f0c6b1079e 0x3c41f0898706f6) (w 0x15540a38475102a 0x10b600d803703de 0x23c40c883e51275 0x25a42ea80630826)) (q (w 0xdc00d86c30832 0x1ef429785c68323 0xf962c085d50826 0x176427f87dd0819) (w 0x130c1f288d111ca 0xfa40c88987177e 0x6c01b842d048a 0x646203868106f2)))))) (q (q (q (q (q (w 0xde647889070f79 0x6441f2c0890fd1 0x30444c3837b0f22 0x644340804d0036) (w 0x268c4d38410880f 0x3ec03e80a5048e 0x2c41f980970d3a 0x7bc601816f028e)) (q (w 0x1042052c29d009a 0xf9207dc26d04d2 0x162c2038729014a 0x2960c886810aa2) (w 0x7540b7c1750e81 0x1d54122833087cb 0xf940ba85030baa 0x13405283a5006e))) (q (q (w 0x97c4c340a58322 0x332c2ec83610a26 0x75414086290f32 0xdc361858b037a) (w 0x1f5c10e41758036 0xa14112824503da 0x3104071898706f6 0x6c01b8175027e)) (q (w 0x2ed41bd8986827f 0x6c01b81ef0f22 0x245c316873282eb 0x1a9a0c8c01b0ac6) (w 0x11040ba8191027e 0xdc00d80a50ac6 0x5d612383ba827f 0x130c23e8cff130d)))) (q (q (q (w 0x17641b085130a2e 0x74c31487990d4e 0x11042c581bd03aa 0x64600d8037014a) (w 0x175420982bd1339 0x9bc1bd88d1130e 0x34212fc01b006e 0xf401c85e90c1e)) (q (w 0x24f4144813f007e 0xe620c819104be 0x25a408089a10f85 0xa141228379027f) (w 0x158c20c847f06f6 0x261a0c8c01b006e 0x1340c8825f82ce 0x2b12198c0a50072))) (q (q (w 0x228446884c30baa 0xcc41bcc26704de 0x2940c88987057a 0xcc601c804d006e) (w 0x18c47889071289 0x13aa031c5630b02 0x206c01082eb00da 0x40415187c30482)) (q (w 0x764353806312d2 0x10fc23f85390e66 0xdc36185630832 0x97c031c1bd0036) (w 0xe402683310502 0x8ac0af406d814a 0x1f0c08082a30042 0x1e144c3847f12d2))))) (q (q (q (q (w 0x17642ea87330e6e 0xcc40de828100da 0xe402680370832 0x4fa010c01b014a) (w 0x18c14385d5048a 0x106423f837b0322 0xde2031c01b006e 0x261c15e8167006e)) (q (w 0xe4026802100c6 0x19741944021814a 0x100c18f40398caa 0x2f32031c995099e) (w 0xb5c168800f0062 0x4fe13784f080db 0x2f20b3ca2b0e09 0x148c4e5407580ea))) (q (q (w 0x6c35441919086 0x17542d3425f8d4e 0x27e42e842a38b02 0x29438342eb906a) (w 0xfd43dd8706863f 0x13fc4fb835b0426 0xfa453285730b06 0x6ae2ec81ab0e8a)) (q (w 0x25e44f94213863e 0x18ec16f86d10d42 0x15d406782e700b2 0x57e0af804c80b3) (w 0x862194cbc9100d 0x132198c5330a92 0x2a0434a41018202 0x8621bcc8a5120a)))) (q (q (w 0x2f0210cc5310a8a 0x1c721bdc403132a 0x56c02643e58116 0x15d43ae8a1a82b7) (w 0x36434781310a5a 0x3543188323178e 0x36607580e903de 0x1aec48882050305)) (w 0x33845498751092a 0x38c15a82bd0e92 0x98c0eb0e8e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,220453289377796),(4,119860593524869),(5,9664757776),(9,163),(13,712789),(14,16912449588),(16,139103321120823),(19,990910679572848773),(20,73753035317191154599231637),(22,1130504672546816052),(27,16980287575),(28,2271877492634384626566694634569744),(38,1376296),(41,6510329873),(44,572025878662987793),(47,139649050722388),(48,68723436609568),(49,4686036001306335371334),(50,44534247596041),(51,77380661308245835767210174),(53,247725470047838217),(54,360325357074817042),(55,959379433189441681),(58,76170591731938095401173132),(60,8117526754821217026100),(67,13758644373),(68,1220660),(70,11207630867),(71,123709353992325),(72,950360687451996212),(73,10000310324),(75,522473087816867845),(76,117107988668468),(82,139103523577911),(83,279801652587471650594130083872),(86,4575283473772683362382),(88,454896551404675113),(90,77077212084469148891095092),(92,74357719596934549868150792),(95,633902378470253129724186075168),(97,122610311659660),(98,8228040575630760312968),(99,508950742586286127),(100,959367884894674996),(101,77078356133923176916386005),(105,9408979012007419863202),(106,143617669242685872977993678852),(107,56631627210784),(108,11419275138693772993169663667099879858069049778213),(110,534854477731978009061391564837),(111,1148557009375502524),(112,572025878663045173),(121,10773132750418941878276),(122,10773348923201055662084),(123,10773348927599370608644),(124,95119098552372),(125,19042611016975491673505796),(127,92919806599220),(128,125905154768936),(130,95118829854772),(131,73752924452052736723288116),(133,125905155432500),(134,17114554581),(135,1026915284316102788),(138,631425591254541697852643811367),(142,463926292795170823),(143,1148557009375502549),(144,31131979925116371073122308),(145,9408979022451773505684),(146,28715308972093318854197292),(147,604186376475645909420677234740),(149,11678318759),(150,15436488871),(152,332155637651778226176150088079745113989157),(154,9445881516150522314959),(159,572025878998343733),(163,55528894382125),(164,55531914567716),(166,11953940565910712549380),(168,56631426015279),(169,1966212),(170,4279923881266553200681),(173,8560118003803140194344),(175,8560118009300698333224),(176,391858251249393671),(179,1135023660840230966),(180,69825901289527),(181,25691703047375049984221190),(182,59380540940356),(183,1139534415077965910),(184,3763383518156265160723),(185,33538796068897),(186,151045309478389147428267900932),(187,50583239294981),(188,102266259734690),(197,9445818464106941382829),(198,4280153592335205548077),(200,563009333223923780),(201,32946955209650384962371588),(202,572024230469304367),(203,138554371768461),(206,572017632728195119),(209,131949717749847),(211,4169324478868675223593),(212,631425288912419899384035377314),(213,1139543212245655638),(214,9445881516150522347727),(217,1108012517094187151),(219,77078356160945324436471970),(220,68727664771132),(225,990895281846394932),(227,9408979020801498726486),(229,563012081197359145),(230,30226244791092284018171925),(232,314474553079813662734797168681),(235,1108011409998159889),(242,1085469776657268881),(244,69825901027369),(245,34156250045217882449068076),(252,522468140014272531),(253,237713202851774116047855476780),(254,12550823988),(255,75566940623001156639219765),(256,8892253978218370007176),(257,792729751416569992),(259,32988905898004),(262,1008876142432354391),(263,3800421136335905292304),(264,68722496970784),(265,139104395993174),(266,846777896022474804),(267,2353026939601072323791944604401710),(268,1130506872912248884),(269,9002839868169239298100),(270,9002857882567748780084),(271,101166680678452),(277,12416524340),(278,12416516149),(279,4094124087),(280,8275532637153315603952261388664876),(281,9298149899635568771125),(282,30829748429675369062522886),(283,4575346525265165926444),(284,68725584339004),(286,558508482442772561),(288,9335097462319832735908),(289,5132068671379934140420398895186082),(298,30225470027841188217004036),(299,1098981124422664244),(300,1139514621251829812),(301,77077913186856835860447377),(302,12684992564),(303,14228258832),(304,16980090932),(305,35061948092074847040061446),(306,68723033874464),(313,38388006958739093010702380),(314,38388006967750140556378167),(315,8707894651364685422644),(326,13221773444),(327,13355991172),(328,14161297540),(329,1859716),(331,69215615295855694734336040),(332,68726255362056),(333,69827377602630),(335,69827176136751),(337,9408979022453854183644),(338,69826370822199),(339,609138438938087785239549386760),(344,8449563661043385016372),(345,125358017388676),(353,508950741579571237),(354,16949705682579025691499415636292304936),(355,1687751),(356,563017027187785773),(357,563017030140862524),(358,314474553079705566995408035849),(359,76776087717974078654161103),(365,62129789829199),(366,1139534415615606870),(367,224306412503116),(368,563012083211083817),(369,13758644356),(370,8255103046),(371,563003284902903825),(372,13892862084),(373,77078245480485828571938902),(374,62128916897829),(375,14698168452),(376,53330340814865),(377,4501528025423680036883),(378,1098998720098902164),(384,4161118240),(387,563005485268770869),(389,77077913263410330930815028),(391,4686036008454100631597),(392,572025878663061551),(394,454910296910757896),(396,309519165702396843493268226089),(399,139103523577942),(401,224854020571180),(402,563012082606972981),(404,20771662165439751099645084773223088172),(405,563017031415865413),(406,1148541615004549206),(407,1148555360443359422),(408,1022420481855356980),(409,123709756710964),(410,16040198287),(411,5172633493306766826251792895574064),(415,15089999627539622133777),(416,508967237408383021),(419,56629546901545),(420,30239724142609),(425,9003096605238333579460),(431,572025879065509935),(435,563013732679721037),(436,110621398517234025747955790),(437,1071984270166769830),(441,37782621626149802273579048),(444,77077913267913930558210100),(445,4949452701289053853514784500736070),(449,55531511914532),(450,563009333828001883),(452,50583239688212),(453,131956496638158),(455,8117553797861739757620),(456,990910679573102740),(457,79792683186276180993032196),(460,9261364524272049627284),(461,572017632728244265),(462,508963389251969103),(465,1085494519158644788),(468,18777556473201942259867721708987293700),(471,247617327813474943094565208134),(472,9408924972660920434886),(473,59380540940373),(475,138548197007484),(476,1004423677880729740),(477,17531453724441157293981700),(487,31133049872302543160573956),(488,47832446869511),(490,47832447131655),(491,1148550411231912081),(492,2751758353),(495,8302016734450324480084),(496,255041945328665684667223154692),(498,123709353820322),(501,37782363308647188701167620),(504,139104328851662),(508,1153045214430617745),(514,38388006891177951707627582),(516,12913288357382778961998),(520,143617669058218433890434039812),(533,13429734148748914237484),(538,139103522553943),(542,4021822604766240997454),(545,2353007120772014897266729053995014),(546,37782953708079925550268453),(547,4686036006255144190012),(548,3691421743),(553,56630687965263),(556,1062977070777794724),(559,222652312633348),(561,1157565307067269232),(562,28412966872745219692077060),(563,572025879736582199),(565,140752589652167),(566,56629546836000),(567,572025879736918108),(570,32989040254996),(579,16913170556),(581,120410818969748),(582,508950742452011053),(583,53332153065480),(584,261235719173980169),(585,53330475032593),(594,139643748540469),(595,4649079440771954163756),(596,37480722248663321169739820),(598,77380144830940816575168676),(599,563000534983155748),(602,633898146676441616215547707565),(605,1148557008301678808),(606,572024229395554372),(607,1135039063399170220),(608,1135037413527888044),(617,311994743623349231121865490508),(621,2271904729128194795390680305049639),(623,9408771817283609903246),(625,12818243637),(628,114905878028356),(629,119860996194508),(634,8255234135),(642,572025879736737840),(645,67627347927127),(652,269901155030468521481365495852),(653,68726725247027),(654,62129185644621),(655,68726725247036),(666,47833453936695),(667,68725986926624),(669,1148548762098712766),(675,73752887734225868176916612),(678,77078097897519442973646900),(687,563012082606710829),(691,16980549684),(693,16443547700),(694,16443416628),(696,970583076095590595141503926313),(701,74357498236005658978082866),(702,2576175541550101068682163080773693),(703,1576329145255452749),(712,1819484489249030176),(713,77078319285472674971369662),(718,172884213936268105976354006391379836108846),(719,309520072249196623919476867104),(720,15101239492),(721,4685936918815998140457),(722,76473561182726933536538812),(725,562979093835259945),(728,6644228134),(730,8449568142649289932933),(731,563012082338611285),(733,8043753310768690528389),(736,9445881518900643741918),(742,1153061708313116862),(743,68727664844845),(753,213856219611140),(754,1148555905367113890),(756,218254266122244),(758,213858904293420),(759,216057927548972),(760,279253416419860484),(761,6788964831207721967668),(762,120410818642060),(764,70126147029229946415054908),(765,3318025),(767,9335043388883439091857),(768,508960090381541455),(770,3318037),(772,110621361574200783258705973),(776,3542180229004751282192),(777,508963388110790697),(778,15053106167432971141196),(780,973053817796476423029286813700),(781,3252517),(783,1000290614318039779404255920132),(784,3350821),(785,959382182504931380),(787,62126098341920),(788,139104327958615),(789,33853944789815585354924076),(790,9003092097782495125521),(793,216060075294796),(794,222105241501740),(795,224854221955118),(796,626473226745130295438434869281),(797,222657145061452),(798,4575067281746565644332),(799,563000534983155732),(801,15436775526),(802,4612208495363898400838),(804,15034122336),(805,3318085),(809,224307217989731),(811,846771848037433477),(812,1010196855121254340687550840876),(813,15053110685878018850874),(815,1297089473267761168),(816,21104030014089462360109902238228889646),(817,16980377696),(818,11953940565911384195142),(821,572024230469156911),(822,68726724927539),(823,3318111),(824,15301902436),(825,74357830281905344559308966),(826,222105577119788),(827,16912515196),(828,17046732926),(829,7231862344207974834228),(831,1081398),(832,16980410468),(836,628949711176002521885207822512),(837,15436120166),(840,15033466976),(841,15033172053),(842,1148513574035144756),(843,14227791926),(844,6510313489),(845,4645206653715735568190285802274876),(848,224858516987950),(850,454900949786730537),(856,56630687752199),(861,69827377856572),(862,1148557009375518910),(863,1736758),(864,3726512548007116963846),(868,563009331076177940),(869,508960090381574231),(870,37782510954677715259981856),(871,990909030104334388),(873,88255274563521079140515880),(874,563012082606768164),(876,9002839868163869876276),(882,62128782958640),(884,14295408692),(886,103915527094324),(887,563012082606710825),(888,1139532215988371540),(889,21103969164386584862844754078277681196),(890,309512213788597724866498904108),(891,6510305367),(893,140202699489334),(894,9731940438),(895,33551454981412405790564396),(896,4612208470072714764329),(897,563017031214735420),(903,37936372719621),(907,14228160596),(908,1081430),(909,1148557009375371469),(911,68727060865041),(912,15302557813),(913,65289853238766847614820412),(914,508962289539014660),(920,563017031415742509),(927,287220225030883006294526148612),(946,1153061708514443439),(947,139100570288180),(948,140200551743650),(952,56631157776466),(953,743157714217525301),(954,69827377741886),(955,1080982670173937716),(956,125906430115892),(957,68723033915428),(958,76170444090417764734468149),(959,307038449625372706996845379616),(960,6912983127),(961,4280086028997496553522),(963,973055933343008884172951748646),(964,8254898231),(965,8523595831),(966,6308945971),(968,4161200181),(969,4280108551390592573478),(971,572025879938170940),(973,60480052568134),(974,9003002018649834405940),(975,68723637919792),(976,1085481871016599694),(978,9408979022454189686972),(979,77380661380308377741394082),(980,69827377619015),(981,69827377872990),(982,30240126828564),(983,76473561187227784720392404),(984,10182985580289221369860),(985,69827377872958),(986,9731907670),(987,77077876509571710413684926),(988,31131795439656287464644612),(989,69827176415287),(991,117112150016204),(992,30240126607365),(994,828757999954968628),(996,140203907621077),(997,1013431976446304464),(998,51133398310982),(999,6241755206),(1000,3320765255823988736044),(1001,140754468692020),(1002,101710597357608),(1003,9999908916),(1005,8560320643241886785589),(1006,1153060609002676412),(1007,12818243603),(1008,9371959419221404950654),(1009,9372080965826292457557),(1010,522474188402360356),(1011,15053007084392475664460),(1013,69825498669118),(1014,46733271146501),(1015,932341889620869256),(1016,1153060609606819892),(1017,508963386433019940),(1018,563012079989465129),(1019,4612235521360111845453),(1020,69822679760934),(1021,1148555359436914863),(1022,201766424133708),(1023,33854018585810625662386222),(1024,604184865318429929673027035174),(1025,309519165997400627436425879556),(1026,572010482681323537),(1028,9445881522749001547998),(1029,213859239911468),(1030,4612194980716322717749),(1031,68723168157732),(1032,77077913376038260135559344),(1033,9002970490152766119957),(1034,522450545815232548),(1035,563003285842878544),(1036,572010484829143110),(1037,14228693133),(1038,139647976980564),(1039,34088551882790),(1040,139100905914530),(1041,59380406648917),(1042,454892702644117542),(1043,37783101241483074338103300),(1044,69827377856604),(1045,121510330744965),(1046,563003285440143392),(1047,1080989263283986486),(1048,9445818456959042101453),(1049,633901471333153050184327495884),(1051,68723033899040),(1052,563017031416160301),(1053,7315234848),(1054,37783101318059662709833774),(1055,1022418281489924148),(1056,311994743918393529315901882372),(1058,38387896282777701094899756),(1059,125350030385206),(1060,314474553079813667132507897902),(1061,4648863265240792793127),(1062,8449622214436684669076),(1063,554006529867948052),(1064,495452588020785190),(1065,279805279438555332391464910852),(1066,77380661402821424854696098),(1067,68725651431484),(1068,4612208486567402569788),(1069,55531042111558),(1070,68723168157716),(1071,140202498285778),(1072,508962286787174438),(1073,120958896709765),(1074,240189082819664412155060797484),(1075,8560320698775009263749),(1076,69825297104947),(1077,1139529467276443700),(1079,30226466282644251840389124),(1080,3691421734),(1081,5570486310),(1082,123159530176599),(1083,37782916814587378608283698),(1084,62129655373872),(1085,97927603583770077453484102),(1086,1153061707440439407),(1088,1031445275444158597),(1090,1148553160883421371),(1091,72543814246061062355009672),(1093,563012079385419817),(1094,1130524467044843668),(1095,4132561611055247695909),(1096,311998672410875029833604776012),(1097,114358941237381),(1098,77379554490082911488811068),(1099,5192893617573409530840947704479812),(1100,508963389520404559),(1101,633902378359595188228338614447),(1102,9445818464106941358256),(1104,60480052453446),(1105,140201625510042),(1106,1085481871150817416),(1107,53332153065504),(1108,314474553190386027039887409198),(1109,631419243840446821342454792354),(1110,1823995784719384582),(1111,122060489080974),(1112,563003286044237856),(1113,38387490413869084560539692),(1114,563017029201076269),(1115,309520072655015979744628162604),(1116,309520072839541974973796630588),(1117,139652204838999),(1118,4612235521361185447944),(1119,8117540287060575813684),(1120,9076870067985174544455),(1121,563012082606833700),(1122,7231902889799566033029),(1124,62126970707985),(1125,67626878091351),(1126,56631627538470),(1127,69827377725500),(1128,17047388286),(1129,134698496589876),(1131,1148550411634647246),(1132,1148555360443424943),(1133,1148557009375043636),(1134,16913170549),(1135,16107044949),(1136,8412706206641659805748),(1140,6912925778),(1141,7859141735599918301236),(1142,71335183677961896652873934),(1143,77380661366797578926538918),(1144,1148557008704381135),(1145,563009333827764277),(1146,69827243204646),(1147,1013430876733325364),(1148,1148557009375502388),(1149,959367887646392372),(1150,62129655119889),(1151,60480052453414),(1153,9445881521099733065791),(1154,9408924942419719495732),(1155,1139534415615606868),(1156,8892344050210917417096),(1157,990895283188695173),(1158,9445872501254350430382),(1160,68726724976693),(1161,68726725238869),(1162,9445872489157440684194),(1164,9298240007367075987509),(1165,454896551270432809),(1166,563017029805137953),(1167,972878684313657396),(1168,563009333827960868),(1169,62128917086216),(1170,9003096602489420021869),(1171,6788964824610048221236),(1173,9445881521099398504638),(1174,9445881522749001416894),(1175,140754468642868),(1176,1148550411634614491),(1177,495452590638030889),(1178,70126220505421030774784055),(1179,62126433837088),(1180,9445881521099398504673),(1181,131956026753228),(1182,4161200147),(1183,522470889196527684),(1184,563013731471810620),(1185,6788964824610383765556),(1187,4575211414528975290444),(1188,139102516609076),(1189,15302557796),(1190,1139548160517644476),(1191,463924642386993193),(1192,77078356138425126940327988),(1193,77380661434362020106969276),(1194,30239925542919),(1195,53332018831392),(1196,522473088689250349),(1197,9408979020804250681396),(1198,55531511914516),(1199,572025879736918076),(1200,131956228137166),(1201,62129789739056),(1202,131399223615536),(1203,563012082338537504),(1204,9372085527150213128245),(1205,125358017388685),(1207,2576143351783131516643354649919529),(1208,32946733884750300218564654),(1209,563013731270230075),(1210,139103656788055),(1211,508963389318750249),(1213,391858250309730311),(1214,90712461066248),(1215,3320765255824324354092),(1216,3691372576),(1217,463909248687333417),(1218,671083627505164338),(1219,16980426854),(1220,42540285934638844825996181465808109734),(1221,563013731270139949),(1222,68726255427661),(1223,68727262117947),(1224,68725181653069),(1225,901258131811768876678404022313),(1227,59380540940324),(1228,30528771529027799841030148),(1229,56631426277455),(1230,77380661294669605875671081),(1231,56629546967087),(1233,522473088353935396),(1236,1112490274037334068),(1237,8523595835),(1238,37782363340203724858834988),(1239,490921499461754888),(1240,3726679202636424126496),(1241,1153045214162231504),(1242,222105442885678),(1243,32989040255012),(1244,9003092097780683186193),(1245,69827377455136),(1246,563009333827764284),(1247,995412621409099829),(1248,9298154425771694202933),(1249,9445795938952179851317),(1250,22542538678277),(1251,139103053717600),(1253,68727664902236),(1254,20771479574223626224264158461368246276),(1255,1031441422388076596),(1256,33853944789819433645621292),(1257,454893802491289620),(1258,1148550411231813822),(1259,572024229395554366),(1261,9408979023553701355727),(1266,1837521980522930254),(1267,33853944789827131569438764),(1268,33854018585804027250196524),(1269,9445818460806795624557),(1272,222105241526313),(1275,119860593524822),(1281,68726255476821),(1282,76473561164703735578198178),(1284,463926292258414633),(1292,633902378211985201893505482950),(1294,563012082606932016),(1299,9445872502354197463202),(1306,77078319244940828349309135),(1307,990904630581035153),(1309,9445881521099734130863),(1312,53331616104480),(1313,68726255534157),(1314,130307430326404),(1315,463924644199129120),(1317,56628540227631),(1318,56628540227591),(1322,722992045518114597826852093956),(1323,68727664902197),(1324,1827015),(1325,572025879736934455),(1328,7584186385),(1332,563012082606833724),(1333,563012082606972988),(1336,62128917299232),(1338,62129655521297),(1339,62129319985231),(1340,495452590638030895),(1341,56630687957060),(1351,62128917299292),(1352,55531511914578),(1353,9003096605238333579428),(1354,152288400883788),(1355,1247550429136035916),(1357,508967237542346769),(1358,37480832969667857997201445),(1359,436899747497435168),(1360,563003285842878496),(1361,563013731270107168),(1367,2400521),(1369,9445881521099398504670),(1378,1153061708313141438),(1379,1153061708514320574),(1381,68726725247029),(1384,69827377741879),(1387,572025878663061559),(1388,562982942461566996),(1389,4645206653715735392532303786188850),(1391,53331011903505),(1392,572010485164728400),(1396,9445872513898264248482),(1398,69823015346224),(1402,8523276338),(1403,8523276341),(1404,7584202769),(1405,1135039063399170237),(1406,62129789599785),(1409,1085480221950484616),(1412,53330877685777),(1414,128108541542441),(1415,77380661380308926557970608),(1417,62128917037073),(1418,522450546083667988),(1420,77078356151939224693342370),(1421,1148557009375502556),(1423,1148557009039925461),(1425,9445881516149313994914),(1426,1148550411634647206),(1430,1220692),(1432,463926291520200745),(1433,38387896242240906133602348),(1435,9408911461862038323398),(1436,310770916827136005),(1438,9408924972660920205478),(1441,1842018980395655174),(1442,563003285440069692),(1448,2535603286540910613948541442342918),(1451,563000534513369133),(1453,391858251249369095),(1454,69825498636343),(1455,436900846203306001),(1458,14965989458),(1459,1153060609606852813),(1463,9335178535351878426641),(1468,572025879535558743),(1469,69827176546359),(1471,38085295888482371839295534),(1473,69826572378191),(1474,8855504633851362640020),(1484,563013732343971899),(1486,9076870068535266394318),(1487,59928753053704),(1488,563000536661000252),(1494,56628540252201),(1497,9408979023553500029150),(1501,56628540219439),(1503,60480052568151),(1504,604181237950323938583386914886),(1505,4649011904371877331020),(1507,3691298835),(1508,563017029335531597),(1509,13503584176538181550119),(1510,234198726703366148),(1512,88255274414892394825711620),(1513,14315123789751604518916),(1517,981897982155816976),(1519,224857711657009),(1520,1153054010859307213),(1526,38386900045993434027507756),(1528,1022438075987951764),(1532,30829305680793252013326340),(1538,1134986279256858705),(1540,1008926177124515936),(1542,4990069521537040652818874308878512),(1543,53332153065540),(1544,463926292795285545),(1547,130306893258900),(1550,572024230469533775),(1555,1783478785128718412),(1557,9076870067985173766183),(1561,572025878663061566),(1563,178674532204588),(1565,38085258954455229361668140),(1566,1004359347591372841),(1568,463901001410486280),(1571,9445881521099197178046),(1573,56631426146372),(1578,26391030841361),(1580,572008833883758630),(1581,1153060608063275196),(1583,69822142816288),(1584,178674867822636),(1585,1153061709319823535),(1587,563013729055580196),(1589,572013782222954537),(1594,463922444504588329),(1596,34088820334630),(1598,69825901322327),(1601,55528357437448),(1603,4280099542545560346656),(1605,4686036006805369921598),(1609,62129655382057),(1610,62126568210473),(1613,563013732344258651),(1616,62127776047141),(1617,563012082741321813),(1618,68727060545581),(1623,68727262249019),(1631,14905424104259827433478),(1633,125358352932996),(1634,26391030702085),(1636,14026309640),(1639,62129655373895),(1640,29140078370836),(1645,69825297080375),(1648,1148550411634647238),(1652,1031444175731146949),(1653,1022438075987558469),(1654,1783494178157273166),(1657,8117522258917231566932),(1658,247724370938896420),(1659,382836208453361669),(1672,378313914779222020),(1674,6308945939),(1676,6308945927),(1677,3468379745205874638852),(1691,1153061708514320559),(1692,522473088689184773),(1693,56631157809239),(1698,60480052510807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4cc09b80fb103d 0xe8209bc647029a 0x3ac3a385690262 0x4c409b414d8e56) (w 0x1d1c1bb85690bc6 0x203c07480eb029a 0x6c39589550b56 0xdfc222413183de)) (q (w 0x53619089e8826f 0x1494434818396f6 0xed418689f6840b 0xf0c1e58404861b) (w 0x105c41580c286ff 0xed648f87188187 0x153c250832b02d9 0xdee15b837a8787))) (q (q (w 0xef413f8c8b1051 0xf2e19c8433112a 0x1afa1f9c58112a5 0x1b4a203c707006e) (w 0x1f443108b43197e 0xc466789e50c76 0xefc1e2892305a2 0x13f40e784f70342)) (q (w 0xfbc37840318696 0xa36009828c839f 0x1c621dfc9411161 0x6b2206c677006e) (w 0x2542dd41ad8bae 0x32604d80c8885b 0x1e7221bc55b18cd 0x158c3d744458ada)))) (q (q (q (w 0x49e2b6812688f3 0x29e2259c24f0db1 0x154418744e189a2 0x25e2b08096861f) (w 0x21220cec1a10339 0x93c36444f1899a 0x25604a80c289f7 0xa7a061c55906cd)) (q (w 0x1c185429f8aea 0x18e1608062800f 0x146206ac0e901a9 0x78402641818302) (w 0x78e0f1804c83c3 0x13207cc0f90099 0x11fc02642c18906 0xd9e240804c8617))) (q (q (w 0x1320f3c1e70099 0x77402641418282 0x76e0ed804c83bb 0x1320a2c1450099) (w 0x11c026414b8296 0x116022804c808f 0x13207fc0ff0099 0x4a4026414f829e)) (q (w 0x3f607e804c8253 0x132081c1030099 0x8ac02641438286 0x55e0ab804c8457) (w 0x1320aec15d0099 0x4bc095404d82b2 0x43e097810e8257 0x1220acc12f0911))))) (q (q (q (q (w 0x4bc1164049825e 0x8b600d8274825f 0x13aa13ac4ed0c59 0x25ba23fc2e905de) (w 0x103423f448183ea 0x1aea206c01305c6 0x116a23fc253135e 0x116a241c56b0202)) (q (w 0x1c62244c2c10ad2 0x13fe0888671119a 0x103440781fd11d5 0x140e06d817901c6) (w 0x103407c880f0cfd 0x4a4281451781c6 0x1032281c5170286 0x40427f4517901e))) (q (q (w 0x38c281868b0a2e 0x140e336877a89ff 0x13fc33f4517892a 0x83c19c837889ff) (w 0x19fc1a38519808e 0x54c15e869917b6 0x36c17482ef05c6 0xd1e127840c81b7)) (q (w 0x344229cc8e90e31 0x3c429c854380ee 0x7bc5268475102a 0xd1c206837d0a9e) (w 0x304428c40f18cfe 0x1c6434c8bdb0cfe 0xa340a980f10c46 0xba417782e30522)))) (q (q (q (w 0x14844e545398d22 0x122422e894f092a 0xa340a9862301b6 0x15a420682910526) (w 0x14e43388719057a 0x93c5a840db8d22 0x31d42908bc707f6 0x1ac415e894f0236)) (q (w 0xd1c3b9455d83de 0x54c06d855d0912 0x10342a78293051a 0x14e433887190d22) (w 0x12bc409820681b7 0x11540718516868f 0x54c2b482c10912 0x11562068293051a))) (q (q (w 0x54c29c83b10d15 0x2b82244c28f0526 0x14bc1cb8719077a 0x2de438c4517851a) (w 0xa4c28b84710986 0x11c6206828f0522 0x19c42618bbf0e31 0x177441945178d16)) (q (w 0x19e404584710a2e 0x10342c581530912 0xb8c1b284550ce2 0x2c1a682e90832) (w 0x19c4078868a8017 0x65c34440f188aa 0x22c238833900e6 0x2c33c81e7008e)))))) (q (q (q (q (q (w 0x54c07883670912 0x106422a86710b16 0x1684348400b881a 0x2e14680130016) (w 0x7cc00b897b1a21 0x246c35282070a56 0xd961be80f181d6 0x1254565881309f5)) (q (w 0x15a41a380e308ba 0x93c14883650ce2 0x1034149828d0026 0x4aa005c7190016) (w 0x124409c41b18362 0x11ec0888bc70276 0x19e4345856f09b2 0x54c2068ad71822))) (q (q (w 0x141c51d413b8526 0x2842a2812b06f2 0x136410a821d08f6 0x1a2c07184890ade) (w 0xa4c0a98c110276 0x1a645ed898f051e 0x2b5c33c86cf077a 0xbbc17482e30cfe)) (q (w 0x1a44206854f0e32 0x4c1488395074a 0xa3400586e90ada 0x19c446b868a8277) (w 0x2b5c33c813b01b6 0xe9434881530cfe 0xa441ca871905d2 0xa34374856d0026)))) (q (q (q (w 0x1a209dc40d0016 0x2cc0ef805b013a 0x1a645ed813b0dda 0x1a441de82e902a6) (w 0xe9417782e30d9e 0x15b40098291072a 0x1a6146800b0dd2 0x36c34583670761)) (q (w 0x54c3cb86790cfe 0xe94147854f0526 0xe5403486cf077a 0x4c374856d0522) (w 0x4ee005828d081a 0x3e427f88ab0d15 0x19e410a81fd01b6 0x19fc5ae82450966))) (q (q (w 0x1a44034822b0276 0xa441478395074a 0x15b437480130e32 0xa4c146837d0016) (w 0xbbc17184eb081a 0x1b2005c01305d2 0x3b403b8081152e 0xe0c501895d1522)) (q (w 0x1a64c683c7053a 0x812036c56908b9 0x89411481f5034a 0xc5c4a0859e8103) (w 0x20206dc4250852 0x15d41378b7b0b9e 0x4ee01086628103 0x8720efc55303f1))))) (q (q (q (q (w 0x79c10041f98ada 0x9ec27387b68403 0x30412e8656840b 0x1a52147c0930ed2) (w 0x24c10f802d11b2 0x106c0ca87d0843f 0x6562ba83c907fe 0xa460f181dd02f1)) (q (w 0xb6a149c3c71595 0x1aec3a242db898e 0x2441cb42e38e86 0x1b65f8806c85d3) (w 0x2812177c01501e9 0x158c25b824101fa 0x1d1c534874c8483 0xabc084869a868f))) (q (q (w 0x1ec42786e88213 0x1c8a1b2c7230e06 0x219a1bcc47500f6 0x40e185843f0206) (w 0x8521cac22b0429 0x56a1cbc09301fe 0x57a096c15f025a 0xbdc5e143b183c6)) (q (w 0x1d3c09f870885ef 0x120a206c20d0cc6 0x10fc1858103051a 0x9bc2338446851b) (w 0x9d426d813c88ab 0x22a222ec03f03a6 0x15d426682cd117a 0x224c34844718a9e)))) (q (q (q (w 0x174238874d06b2 0x1174355806f1812 0x115412282490916 0x2dec3988403051a) (w 0x1034374826f0f76 0x1d242ba872b0ad2 0x1d3c2a78709041a 0xda2146c01b0cc6)) (q (w 0x15d4250849717da 0x1ffa1b4c3230d1e 0x92465784670942 0x15d45bd854f02ca) (w 0x119c14f89e882cb 0x153c2ba873116f6 0x38c1ca445584de 0xda4195845103a2))) (q (q (w 0x15d439888a913d2 0x2020e8c4030a9e 0x91404481d1099a 0x1004201816508aa) (w 0x103413787bb16f6 0x834384828d0e8e 0x596331874f0aea 0x88c0f681f910e9)) (q (w 0x74610a822b0226 0x38c07c81bf19e9 0x1b1c13681d10d2a 0x1c240cd81650ea2) (w 0x66c36380890dda 0x744224870883a3 0x6400b87ac83a3 0xa361258b14841b))))))) (q (q (q (q (q (q (w 0xda61d0831b073d 0x1341cac0450015 0x1c24115880f01c6 0xf82026c6630e9e) (w 0xd9c3a38749028e 0x217400a804d0582 0x1c2411581ef101e 0x13600d86630e9e)) (q (w 0x114c447864509a5 0x55c01a82d505a6 0xf3a206c2bd01c6 0x3fc34842218442) (w 0x203c1ca815708a3 0x1d2421d8a43081a 0x153c16083670e8e 0x1d3c38484ed02ca))) (q (q (w 0x1036026801b0cc6 0x134206839502b9 0x1d1c4668748809b 0x1142206c2c106ce) (w 0x1d3c0af80e3101e 0x8aa228c3950cc6 0x444206845110e2 0x1f12026c709009a)) (q (w 0x1c2408886c710e2 0x17220a0c1450282 0x1a42206c5010a12 0x3bc1f04451808a) (w 0xd9c00d87470e92 0x217400a81ef0582 0x1d443638695101e 0x1340ee81e302ca)))) (q (q (q (w 0x56a22ac6630e9e 0x203c071845508a2 0x5943a887090d2a 0x7740a086630e9e) (w 0x56e02681e30d8e 0x25042bf836903f5 0x5942a78d1506ee 0x19d433786630e9e)) (q (w 0x117c1b7816086d3 0x19d430283690106 0x203c00a824f01de 0xb221b4c6630e9e) (w 0x1d2400d81cd09ea 0xa141b48747164a 0x1c240f7880f0416 0x5040ad822b049e))) (q (q (w 0x153c02681bd03ba 0x198c3a781650ea2 0x1340988708809b 0x180a098c6630e9e) (w 0xf54002c085000a 0x1c240a0cbc7138a 0x5943a88b250222 0x56e098801b009a)) (q (w 0x1d24384811b0281 0x4c400d804d02b6 0x2f1c4e288408283 0x1c2408d89331412) (w 0x13b40e88165023a 0x4760a08747009a 0xf441148c830ce9 0x2142fe86050bc6))))) (q (q (q (q (w 0x14ec4604085978e 0x24f41fa83a104ce 0x4640028d1506ee 0x162b780850222) (w 0x44422784390171 0x3b44e28017001e 0x3c0028708801f 0x4743a4856f09b2)) (q (w 0x4c400d81410e8e 0x153c02681650ea2 0xeea002c6630e9e 0x173c134800f9a72) (w 0x149c1bb8227044a 0x1d3c2a7852b0a46 0x34e422f40858cc6 0x89c11485290cea))) (q (q (w 0x173c08883d5178e 0x1342a0857308f6 0x15bc331874f0a9e 0x2e60b2875109b2) (w 0x14a40fa85cf001d 0x24f411282290f12 0xfd405c859304ce 0x2141d0839f056a)) (q (w 0x153c02681650ea2 0x3e38486630e9e 0x7244f8867518f1 0x92412883ba810b) (w 0x304400787488173 0x197a007c709009a 0x4e401f80f704a2 0x182c30b808517a2)))) (q (q (q (w 0x2f1c1ea85e308be 0x1d2207bc6630e9e 0x47615a82bd19c2 0x11f4088897d08b5) (w 0x3da098cb25087e 0x4c43a4811b1672 0x15b402682d3052a 0x6c395811d0e12)) (q (w 0x5943a8800f0e8e 0x46c5928748823b 0x47401e80f70222 0x1d44384800f0e8e) (w 0x2742007c04d02ca 0x18fc14680eb05fe 0x93c1038cd109f6 0x13b40268005001e))) (q (q (w 0x198c3a781d10a9e 0x17bc30680d0800b 0x24dc44581d1001f 0x1cac2b48275049e) (w 0x143a687470036 0x1c22026c6630e9e 0x1d3c3fa804d04d2 0x136002874d0cc6)) (q (w 0x198c3a7880f0e11 0x185c405879081ef 0x217400a80f581ea 0x198c3a7817d0e12) (w 0x1a4208ec04d01ee 0x8cc47e86ab0096 0xef412a817b093e 0x217403d8015139a)))))) (q (q (q (q (q (w 0x3dc12781d103de 0x143a6879f009a 0x1c24331874f023a 0x8ac12e8214809b) (w 0xe540ab40f78202 0x5e42e481af036a 0x20fc2a680f70ed2 0x8ac04889a9005a)) (q (w 0x5943a886c70202 0x22433180050bc2 0x3de3a3804d0ad6 0x9d435589cf0d21) (w 0x1342b5801b0e56 0x1d1c07b80050e9a 0x3e124800e809b 0x8ac64a80e70631))) (q (q (w 0x38c14a83bd05d2 0x1b541a3851f0aee 0x125c65784410e06 0x39e2b6854f0e9a) (w 0x1ac40b688ad132d 0x24f427c88791876 0x94413f82830c6a 0x3de2a78497195e)) (q (w 0x6c395808901cd 0x198c3a78005009a 0x157c1f0823481cf 0x39c37786c110e2) (w 0x1494291801916b6 0x74438186d5068e 0x125c657801b0882 0x153c002874d009a)))) (q (q (q (w 0xa2200cc6630e9e 0x15140ea82e11206 0x8540fc822b0a7e 0x326c150872481cf) (w 0x230c49082fb079a 0x22433480e701c6 0x91412786a101ee 0x7440b287510032)) (q (w 0x125c00d872b0bc2 0x153c002874d009a 0x1638486630e9e 0x49200cc27106bd) (w 0x16f43cd87ab02a2 0x1362ba843b1166 0x156c25180ef0899 0x964181889a81cf))) (q (q (w 0x160425883f30b4e 0x312c54e40f78ace 0x47621d83b30fca 0x49615e8c3d1339) (w 0x4c61b381290ce5 0x2a0a0c11b10a1 0x74c62040098012 0x10e444b4151807e)) (q (w 0xd9c26e813103ba 0x5b629785c082b7 0x1364408818b0351 0xf4c2058432835f) (w 0x7461aa8008836b 0x158c25c80fd08ad 0x96602787ee81fb 0xf1c18382970e75))))) (q (q (q (q (w 0x1439c42718036 0xa365ef82de84eb 0xe04254824708e9 0x131c16d83410876) (w 0xeac0538a471482 0x255c1a58a710852 0x33ca053c1ef1496 0x123214bc1cf165a)) (q (w 0xf1c1b9417f82fe 0x8f416b42b5860e 0xe241c3801106e2 0x155403f820d0f5a) (w 0xa041618120847b 0x11d43c8807d04d2 0x8f41a58173102a 0x9c439e8741014e))) (q (q (w 0xa2a053c5550036 0x14c530869912e2 0xd2c10780cf03b2 0x1ccc394839d1496) (w 0x9d40f780a70e5e 0x40424240a78d7e 0x1f12090c15702ba 0x4430f417381f2)) (q (w 0x29dc49f89230c76 0xecc14e81490932 0x1d043bc873b0876 0x6c2a9822b0e7a) (w 0x7ae13481ea8293 0xbf414583f7030e 0x14c5308af91626 0x83c53d80cf03b2)))) (q (q (q (w 0x1cbc399834b0e52 0x9d405386bf0292 0x172c2b982ca814f 0x4720a4c26704fe) (w 0xf1c06d411d927e 0x2206dc553049e 0xb0405f41879606 0xa7408e40bf8ba6)) (q (w 0x2fc39e873b12ae 0x6c2a984ed0b16 0x36e06d8486823b 0x2eec3a981010f89) (w 0xc8c0cd826d0512 0xc5c4a1822b0cb2 0x2a8c2148425131e 0x8ac00e83c7105a))) (q (q (w 0x4c276811d01b6 0x36e2a986bf014e 0x99c1ee8ac70011 0x174c39d87911636) (w 0x312c0b58192823b 0x51c21d83b3149a 0x2c0c08e829d012e 0x1aa452581e7008e)) (q (w 0x33c00d80a70e7a 0x47635f81ef01b6 0x8ac1d383b50d51 0x36c067801b023a) (w 0x1afc15a848681b7 0x249c39d411d81b6 0x741e3877902d7 0x6c06d811d0456)))))))) (q (q (q (q (q (q (q (w 0x3de07b800881b7 0xe24122807b00e9 0xf1c14a881b168a 0x4761d6878280eb) (w 0x57a0c9c1ef128e 0xb043e281dd072a 0x19d20afc1010456 0x1a84145828712b2)) (q (w 0x2a11ec2df0c76 0x8f41df8245072e 0x1cb421d80d7148e 0x8ac361853702be) (w 0x134c0c98a9e847b 0x229c21a843b190e 0x162c27685b3017e 0x17414b42718aaa))) (q (q (w 0x229403882979042 0x83c0f380470672 0x101c13880cf0d4e 0x2a7a138c7290d86) (w 0x10ec64384d30f9a 0x2fc4538721086a 0x2fe15e84ed0b66 0xb0e06785190d4d)) (q (w 0x1b0c1388705017e 0x279c45b40bf8e52 0x229c2368aa109a6 0x9c615e82650a6e) (w 0x83c00a841f1a35 0x1c14407885d0d62 0x8f2138c271019e 0x1cd413887050586)))) (q (q (q (w 0x16cc39480bf11ba 0x1cbc36180a709da 0xcb2053c64901b6 0x16042ea81b716ce) (w 0x217c03384ea817f 0x2d9c069827b0826 0x160405283e9144e 0x4c35f84870baa)) (q (w 0x261c3b04067814e 0x131c52683ea81a7 0x1f43c88255031a 0x203c42e8a4b139a) (w 0x190c40686bf03de 0x6c12787ed0e82 0x1fc2033c0670aa6 0x1de206dc5d50b02))) (q (q (w 0x36c243418d8456 0x7aa0dbc067014e 0x298457c8285093e 0x63439d41eb83b2) (w 0x1d043218ca3047b 0x19e033801b036e 0x1ca40dbc0210e09 0x2f0c68a83ea84e3)) (q (w 0x1f3c0f5820f08a6 0x112400a89cd0f9a 0x7bc3588475102a 0x16cc13887350e0a) (w 0x1cbc39482bd0832 0x1cd20f5c7330aaa 0x1ca40f5824f036e 0x21ec24f8c60836f))))) (q (q (q (q (w 0x232a0f5c34f14c2 0x13bc3e685991786 0x7ac10783451172 0xb0e15e88a1098e) (w 0x13cc090811111fd 0x764353820f008e 0x8ac1618285037a 0x1ccc20c85b30e0a)) (q (w 0x9c446e87350e5e 0x19c39480a7036e 0x132432282168243 0x2efc44c843b092e) (w 0x1f5c10a4217857a 0x85c39681010456 0x1cd40908249048a 0x1ca40db827111ba))) (q (q (w 0x29c033872f0e66 0x22bc1eb833480cf 0x175c5f085cd09d6 0x99c090c41313aa) (w 0x29c03386bf0f22 0x85e02e8008836f 0x12b40048355161d 0xb062eb82c10202)) (q (w 0x295444d80111991 0x186c3e289a9005a 0x125467680e30112 0xecc49387e51896) (w 0x1cec243829d0876 0x175c115818d0426 0xb0e2a9801b0d8a 0x190a170c1ab0149)))) (q (q (q (w 0x19c05381b70586 0x4843ef8d10836f 0x93c4078ad9002a 0x1ca435880210e6a) (w 0x8ac0b986948243 0x99c43e88a082e7 0x1d9409081728587 0x1b0c2eb87050826)) (q (w 0x29c03381b70e5e 0x8343e0892280cf 0x4860ec8a9a814f 0x2d5a0dbc11102ad) (w 0x2b2a106c265083a 0x83423242e98942 0x203c00a81ef039a 0x3e41d8420d90ba))) (q (q (w 0x21e437a84fc81f3 0xa542fc43039226 0xc441143179742 0xc141b140318752) (w 0x13c03987ef0332 0x1b9413486fe8333 0xa7401882d6860b 0x218a018c0a70696)) (q (w 0x208438c84e507e2 0x3f43b482050f6e 0x90216bc30b087e 0x24ec5ce824189ce) (w 0xb5c20b841507e2 0x16042b18b6f0d52 0x4c3ed801b090e 0xc2c46f843f0ade)))))) (q (q (q (q (q (w 0xc439d42d780ce 0x1afc16b801b0e82 0x2454004403184ea 0x4de09b8ba085af) (w 0x5ec07a4319937a 0x116440d823301eb 0x261418b83bd1232 0x203c12780e30fda)) (q (w 0x110418580bf090e 0x6c033856f0026 0x2fe01886bf03de 0x1cec0528325090d) (w 0x6c35f8741017e 0x170c12140318062 0x14cc2a48c5b0b5e 0x16042b7847706d6))) (q (q (w 0x11e458d40bf9042 0x211c0b388588487 0xc962c585530e12 0xad43a3829d0631) (w 0x93c0f7880f10ba 0xc344868b9c856b 0x79c28a850f06b2 0xa740ad80530d52)) (q (w 0x202412183f50e76 0x121c39c85d30d7a 0x13642a9856f0036 0x1f6a0adc06706ce) (w 0x19c192824386ce 0x90c15a815b049e 0xc4033815b0d26 0xc5c1de846a82b7)))) (q (q (q (w 0x21da121c5d719c2 0x90c39d829d026e 0x93c407885d01c6 0x7bc00d82e1090e) (w 0xd9c0ad801b0e0e 0x214a018c0670062 0x28a09bc0a70696 0x2bec10a415b872a)) (q (w 0x115c22d80290612 0x10fc18581010ad6 0x125414a81908487 0x4042b5845708b6) (w 0x7f410d4191887e 0x15ac098802902f2 0x4c21f83a30202 0x2abc02042b586ce))) (q (q (w 0xc7424d8af901e6 0x4442d8ccf0576 0x10614e8315067a 0x333c0e287fd09ad) (w 0x169424a84fd09ee 0xb120e2c3bd078a 0x2a441c1851d0082 0x9840e24041853a)) (q (w 0xa7442d893f0082 0x7162b385530696 0x1ce02781e100e5 0x28620c8c30b0321) (w 0x1bb419842bb8ade 0x136459e8b370252 0x4a40ae42c586ce 0x1d020aec36703ba))))) (q (q (q (q (w 0x6c243823d038a 0xc403384610b66 0x1d04020873a838b 0xf1c23081910036) (w 0x1a4c0188067038a 0x4c4ad84868083 0x10603380410062 0x64400d87d502d5)) (q (w 0x1040338031078e 0xb7458c404184ea 0x19c009856711e2 0x5ae020801b0062) (w 0x6441de8029182d 0x115c22d8309097e 0x10fc18581010ad6 0x5ac243803100ce))) (q (q (w 0xc43ea85f28053 0x121c3a080290e76 0x3da014c01b02d6 0xad207bc5d713b6) (w 0x15bc59282c1028a 0x8ec05d41459262 0x13044958197047e 0x62c0d7850d0522)) (q (w 0x28d4004835b113a 0x24c42eb80f7028a 0x4c01484d906ce 0x10401880670ade) (w 0x14c18281208053 0x962018c1d91626 0x202c2fe404183c2 0x20e00a80830f22)))) (q (q (q (w 0xa5c06640bb82e2 0x24ea066c013040a 0x10545ce81cf0482 0x1da42b780cd082e) (w 0x4c185843f01fa 0x158c0ff8b6f0d4e 0x19c2c0856f087e 0x3de014872b0e66)) (q (w 0x332051cb2d0145 0x4c3b481790152 0xb1c05f40a9840a 0xd8c0a78143039e) (w 0x13c03981990fde 0x81441080a903c2 0x207a027c0470026 0x345409b845f0cea))) (q (q (w 0x28c02783f51a32 0x51c01886a7008e 0xe9c05380f70e5a 0x19c230870503de) (w 0xa439587290e66 0x9a441d86fe809f 0x29d409084270dca 0x33c0ec83511626)) (q (w 0x83407780ba80e7 0x1c144078ad9014f 0x1ca40278487049e 0xa4395806708c2) (w 0x78c0888988809f 0x1da420b8415103e 0x174c35e880904ce 0x2a61b384d90ade))))))) (q (q (q (q (q (q (w 0x29e40780a710b9 0x118400980a90e6a 0x1ca4027872b00ce 0x9c4027c0290e0a) (w 0x58411a40a98052 0x1c0c43889110a46 0x2fe12784970abe 0x11640bd881b0465)) (q (w 0x1ec0718919039a 0x544e683bd0e5a 0x93c224873310ba 0xc2c0f787350ef6) (w 0x118422480bf0e5a 0x19c39487350e66 0x2a601480a90e0a 0x7bc3bd80bf04a9))) (q (q (w 0xaec14884b4817f 0x15bc20988850f4e 0x175c498836709b2 0x19c02780a9019b) (w 0x8ac3bb404f8026 0x1ccc1d380730d4e 0x76c0dd40a98e56 0x139c094827b00b6)) (q (w 0x19c23080a881df 0xa60148705009e 0xb40d9814b0375 0x9ec3fd853b08e6) (w 0x5cc04484e70252 0x2bea054c22b0ade 0x104c05440f78612 0xa402780670026)))) (q (q (q (w 0x2a452c82c48053 0x13c014822b0112 0x77a014c01300ce 0x12544e1404f80fa) (w 0x130c13384f9192a 0x17540ea8bb3125a 0x190c5d686be8153 0x69461d40fd8052)) (q (w 0x4864b186e50272 0x21840a3807d02e9 0x7bc4e980b1012e 0x92c2bc82ca812f) (w 0x50e0e08962826f 0x258c26184e30f6d 0x51601481d50e72 0x240288087016d))) (q (q (w 0x51420b841507e2 0x158c0ff8b6f04be 0x101c04b873b087e 0x3f42b780130b02) (w 0x21e014801b0e72 0x99c2b9834b066d 0x75412787f50b36 0x1ce42a983c70ade)) (q (w 0x21c24380290036 0x12dc151408781fa 0x104c05440978ac6 0x2a6014801b0ade) (w 0x1f403f888b0e7d 0x121c12786bf08ea 0x21c07e85530152 0xc0a03fc8df0052))))) (q (q (q (q (w 0x132400880879006 0x7540a087f31882 0x44c11440a9994a 0x108c1908c3b01fb) (w 0x21a0a2c3c715fa 0x24dc31382510492 0x924054408783aa 0x21c3f940a9992a)) (q (w 0x24c485821c8297 0x15ac12e81068127 0x53e00d8706820f 0x98410e81ed044d) (w 0x147a0b0c0890ace 0x263c13f826d1006 0x441e380870152 0x154c3f981d51882))) (q (q (w 0x38c08d8160810f 0x1fc04384870fe6 0xa40a7801b0e72 0x2d2043c01b0e7a) (w 0x16a42e280c18182 0x324c261849505d6 0x1ce4009834b12c6 0x48c2c0802903aa)) (q (w 0x1aa404482610ace 0x15bc2c0856716de 0x6c39c807f010e 0xfd40a481448247) (w 0x16cc1a585b70396 0x259c2a983c7131e 0x118409184870bc2 0x53c39c80870ade)))) (q (q (q (w 0x52a043c0290036 0x7543f98c410022 0x51666281768247 0x48c32982f301f6) (w 0xc0c24b85950b1e 0xa2435082510492 0x53c0ea86270516 0x36c24385530052)) (q (w 0x1842091c07f010e 0x324c43c899100ca 0x9b413f88030472 0x3104054801104d2) (w 0x72a032c1d50fe6 0x18342f78633067a 0x9b439d81d701a2 0x325411c8a6b04d2))) (q (q (w 0xc0a054c0c30036 0x186430640c381fa 0x75c00780d10226 0x125c2ca873b028a) (w 0x9fc12882490186 0x15bc0ea801b0152 0x121c09180650e7a 0x53c20c807f01b6)) (q (w 0x237c014801b010e 0x1b941d580ac80cb 0x1fe1a58a710852 0x1c12043c545020d) (w 0x10c38b40a980ca 0x1fc06786a70146 0x1cac1d3834b1926 0xa4399812f03aa)))))) (q (q (q (q (q (w 0x2eb406c407f80ca 0x150c224826907f6 0x203c3fa80151a36 0x16ac4aa855510ba) (w 0x1cac054807f03de 0xa403287330e52 0x324c17e8c2680ff 0x17a41a58c7514f6)) (q (w 0x1fcc6208bc70022 0x28e0ea811b0d62 0x73c19b84170181 0x4c1a58cf3077a) (w 0x9843eb81d50d4e 0x1c14051872f0ade 0x1cd42c088d316de 0x1ccc394872b00fe))) (q (q (w 0x3452056c0650052 0x9a407d88030242 0xa9c01e85f1018e 0x130c396856f087e) (w 0x72c6498a1d0e5e 0x16cc1a5812512c6 0x1c142c585e10e52 0x1fc39980ad03aa)) (q (w 0x1fe032872b0052 0x2b620a80ab0169 0x1cd4032827100fd 0x1b940fd40b580ca) (w 0x19bc68a857f1282 0x1124134867501aa 0x153c12787f5101e 0x16cc05481ef0b56)))) (q (q (q (w 0x1ca403f80b50832 0x75401480650e66 0x2a601480650e66 0x54424f831d0dfd) (w 0x9a45308af903d6 0xa439980b50e0a 0xbdc1cf40c180ca 0x15dc64988790a3e)) (q (w 0x94441c849f0a46 0x1c3c46440c383aa 0x31c1dd8c54818f 0x3294142893d0492) (w 0x2d40ea87050182 0x30603280290e66 0x224c0e1805d0715 0x24dc1ef82450e2e))) (q (q (w 0x4c3eb80d1015a 0x182c35384190e66 0x30403f80291016 0x30c03287050152) (w 0x1fc05a854f0832 0xa403287330e52 0x3f400740a98b66 0x2a46528289050a)) (q (w 0x10640ea87050182 0x194399807f016a 0x71c24340658052 0x51c03e83ba80ff) (w 0x7bc67b89d3104a 0x2d142d5862a80fb 0x93c0f783070526 0x2d64058bd28153))))) (q (q (q (q (w 0xf1c5a2842b0a3d 0x109411884288183 0x30413f80c3905a 0x9a440583230cfa) (w 0x2d2063c3c704da 0x9b413485ef0ae2 0x1e4c47c873a81a3 0x4e40088bad01a2)) (q (w 0x1fc2438c410236 0x19427685b30036 0x1afc2a9802904ce 0x2a403480c681a3) (w 0x96a063c26904da 0x241409c86950222 0xbc428f86a9030a 0x6c063817b04a2))) (q (q (w 0x2a41e382670026 0x1afc134826d01a2 0x1ce4014806509da 0x1ec41c440c78036) (w 0x11a2068c29d1522 0x1364321811b0b62 0x175c1338ac50986 0x31c0a7802900ca)) (q (w 0x38c044821c818f 0x4dc02783ba81ab 0x2c92027c3c7103e 0x91c03e40d98362) (w 0x1f4c591800880fb 0x1f7439d807d11b6 0x91400985d301be 0x1940638029050a)))) (q (q (q (w 0x5142f8407d8036 0x1f424383c701b7 0x31c01487390e0e 0x1f438340df8036) (w 0xa14128824d003a 0x1f606f801b018e 0x19206fc1ef0b55 0x50432140fb8426)) (q (w 0xa403284c309b2 0x4e40f680d48223 0x2a5206ac11b0446 0xef40a280d11406) (w 0x1cec18981ad131a 0x190c49880d909d6 0x2f842e6816d01aa 0x121c3cf80650bae))) (q (q (w 0x6c142824501f6 0x1f435f80290222 0x1f603e8413018e 0x31e28d8bc913a1) (w 0x19f406082830185 0xf1c4c785ed0646 0x92c4b940c18aa6 0x30418380688187)) (q (w 0x23e2068c1c9037e 0x3560328029175a 0x135434388730f0d 0x1cec50489330876) (w 0x1cf4243811b01aa 0x13b42d981bf0392 0x1afc2a9807d00ca 0x2a206ac01b0052))))))))) (q (q (q (q (q (q (q (q (w 0x33dc09b804f033e 0x13e2a983c71316 0x262c0df80690181 0x1f40278553078e) (w 0x13e014806509da 0x149429581f5018d 0x354027873880d3 0x302027c6bf0036)) (q (w 0x154c1e3898b037e 0x2c413e87908153 0x121c06c894b12b6 0x1f4032801300fe) (w 0x53c00d804f08c2 0x344014404f8052 0x13c03e806509da 0x27aa027c01b0e72))) (q (q (w 0x1fe22083b3161a 0x19400d82e1090d 0x89a060c6bf009e 0x46c21983bd00d2) (w 0x6f4276807f0826 0x7240df80c10bae 0x1f40e9825f06c2 0x1afc321802900ca)) (q (w 0xd418a4069809e 0x24244c6829d0fa2 0x65c39d8913195e 0x2044289847d092a) (w 0x6f42a9806909b2 0x6fc060858b0bae 0x97c1b0801b0392 0x13c03e802903a6)))) (q (q (q (w 0x1a6382804f80ca 0x1cbc03285d30249 0x13c394802900d2 0x37c041885c80fb) (w 0x3438b407f901e 0x21604285908183 0x84404280c108bd 0xa4358811b178e)) (q (w 0x10c0c34085809e 0x30638b8007800e 0x1a9c4828089015a 0x1cd403f8085019e) (w 0x2f1c032801300fa 0x1cac034872f0236 0x1f602787290052 0x9e420a841705ad))) (q (q (w 0x174c35e880918c6 0x1fe26c856f0026 0x1cb439f808d1649 0x93c06f80eb01d2) (w 0x155403f8735101e 0x1a403e804f00ca 0x13c394407f8052 0x18ec1fd8b5e810b)) (q (w 0x124c17386750dee 0x2414060408d8422 0x2b60448013015a 0x1a9a046c0cf0119) (w 0x1cd404680ad815a 0x4c03f808512b6 0x13c395802900ca 0xa203ec06900fa))))) (q (q (q (q (w 0x2c8c483407f975a 0x4c03f88db12a2 0x13c39a80650bae 0x1fc49c872e80ff) (w 0x175c02787350b02 0x1fe034806500fa 0x104c4ce82bd0e51 0x19403e85d7009e)) (q (w 0x4f2042c0690052 0xfc14280ed0172 0x99c05681d307b2 0x1c0449e85d7158a) (w 0x2b1413380d90e5a 0x153c042872f09b2 0xa4027806900fe 0xa6032807d0bae))) (q (q (w 0x99c14089650b99 0x1963258664809f 0x1c4c41788f30e15 0x1f63bf842880d3) (w 0x80203fc07b09f5 0x2ec42e408580a2 0x4c42f240ad901e 0x4c26c85930a76)) (q (w 0x58c4f389108173 0x31e0458a368183 0x1c2068c02f05a5 0x22038cb03042e) (w 0x2c0c03880d586b2 0x129c3fa40ed83ce 0xedc03840fb95fa 0x246c4e840718156)))) (q (q (q (w 0x13340a140ab8b56 0x192c15484bc8223 0x246c34180e913ce 0x24441258993086e) (w 0xf242ba816303e2 0x6844f440e98782 0x48e18584568243 0x22092c4b70011)) (q (w 0x21209bc35706ba 0x76c1014085808e 0x1dac1e387328283 0x5263f187368287) (w 0x52e1f683db0011 0x1bb20a7c01302f1 0x4c42a41518026 0x58e00988ea82c3))) (q (q (w 0x1a520b5c0131209 0x4c3e2416d8026 0x5de0098ae882eb 0x1da20bcc0130bfd) (w 0x4c0d4417b8026 0x61e00981e4830b 0x1e20c5c01309bd 0x4c45f40798026)) (q (w 0x65e00983e48323 0x5ca0afc01302bd 0x4c0d741738026 0x67e009821e8333) (w 0x3320d0c013051d 0x67409e40138026 0x14c41cc40cd822e 0x10fc2b48122822f)))))) (q (q (q (q (q (w 0x1e5c21e85988247 0x2584063419d8aea 0x8cc0c480c4818f 0x22c1f680c7016e) (w 0x11c076405180a2 0x31620b8160816f 0x25fa063c41b075d 0x134a076c2250dee)) (q (w 0x1b2a0b0c3f707f6 0xadc33241898782 0x234401b876e834b 0x94c25186ba8353) (w 0x6be1ad81d0835b 0x1bca0d8c4070e25 0x39a0d9c57517da 0x24f413140e78876))) (q (q (w 0x203c00a82270442 0x6c0f786b110ba 0x31a0ddc24f0aaa 0x1e0447488570f9e) (w 0x147a0e0c01b057a 0xd0c1e482d105fa 0x15d445a88188387 0x18c63e819c838b)) (q (w 0x67612785550036 0xaf40f782e50591 0x155407480c2838f 0x9ac17f81b281d3) (w 0x111c35d88cf053e 0xc4407486348393 0x3343e840e98036 0xa6c01c80c1007e)))) (q (q (q (w 0x3ac21b804c8183 0xa6c31d80e90182 0xaf400d8c7d00c6 0x199432287e6809b) (w 0xaf42aa801b13a2 0x192060c3230c9a 0x264c4f3868308a6 0x30c48887cf0f9a)) (q (w 0x19615e85550036 0x11fc0e2803f0071 0x18c14d804d01ce 0xe615e801b18fa) (w 0x1360df899f0509 0x1a3c2cd84d50a15 0x30419182d90f9e 0xe415e855500ca))) (q (q (w 0x246c15087b88073 0xe601c8b31119a 0x1964db82ef08e9 0x20a2060c02911a1) (w 0x1dd43f584f1032a 0xa439b40cd8f66 0x3a61e4861481cf 0xef4071849500d9)) (q (w 0x155406184371222 0x125c03f872280db 0x155456d407f849e 0x9d410987428187) (w 0x6660cc8ab2832b 0x2e7404785330a8d 0x136451a83a50012 0x1d1401489310ade))))) (q (q (q (q (w 0x1c1c23a807b027e 0x162c39e8367049e 0x9d43a081950e82 0x15d424b8a56811f) (w 0x71418f8742838b 0x1fa0e6c73b04ea 0x32c3a141cf874a 0xe9439d84ed039e)) (q (w 0x9d40e687450052 0x103c0cc408f811e 0x1d1446b85d706aa 0x6541858707027e) (w 0x32e047873d0e82 0x12fa0cccaf70e0d 0x38c00a812301ea 0x11d403d884d102a))) (q (q (w 0x11042aa858b049e 0x12ec09240f5874a 0x3d43a18b1f11e2 0x1d1401483a50e0e) (w 0x13b4047873d0332 0x722047c2750196 0x23c127870b035a 0x1afc04780370e26)) (q (w 0x25a424340cb95ee 0x1aea092c13f01eb 0x1c4c276824f105e 0x32c57b808f006e) (w 0x16cc0e280f4827f 0x32c09f872d011e 0x22065c08f0036 0x24c42eb8a351062)))) (q (q (q (w 0x39c1d283670e2a 0xafc06840f58e22 0x5c400a80dd17f2 0x1124438881500f6) (w 0x4fe0a3824f10ba 0xe94009875b0352 0xdc2aa80f503de 0x1400d80cb01ce)) (q (w 0xcc0684013811e 0x5c400a80dd17f2 0x11244388147102a 0x1daa068c47500f6) (w 0x7bc0098757027e 0xe9401b855501ea 0x1400d80cb01ce 0x1fc3854013811e))) (q (q (w 0x2fc221407f8362 0xb4465082bf02e2 0xe4421782950672 0x5420989cd077a) (w 0x112440a875b00f6 0xe94127837910ba 0x6c073855503de 0x18ea03dc08f000a)) (q (w 0x2d6c16a8375067a 0x19bc2bf8033005e 0x9b433a8725046a 0x1e44438800d04d2) (w 0x1ec3ac81470016 0xe94009807f03de 0x6c06580e7006e 0x2a009c08f000a))))))) (q (q (q (q (q (q (w 0x4e009802f8206 0x1cda019c1030cfd 0x4c35f8029024a 0x1c34009c08f0036) (w 0x1ec0f780d080f7 0x190c1d285550ea6 0x4c069824f000a 0xabc005407b811e)) (q (w 0x1ec38681ef0186 0x190c1d280d3049e 0x4e04780050026 0x171c18980510df5) (w 0x15cc14684c3008e 0x13f427b82fb0d46 0x6243818b991596 0x1784034834b0e3e))) (q (q (w 0xdc20c8711105e 0x15540d8824f0e16 0x2e7460b8c0c80a3 0x6f4133853b0172) (w 0x20dc14383bd07ea 0x1a8c067869900a6 0x14426c8367016e 0xcc01b8419021a)) (q (w 0x6c4045824f0ade 0x1c5423080130e0e 0x6b40e281c880a3 0x14438581b1049e) (w 0xce38384610066 0x82a028c0a70025 0x7bc0a382090176 0x10406240698aaa)))) (q (q (q (w 0x11c077806f0012 0x17843b580310d6a 0x15bc23080130832 0xc608680330116) (w 0x321c3e784390af5 0x33c34c88a700fa 0xd9c05b86b5180a 0x1a4122810d0062)) (q (w 0x1dbc3ac856f028e 0x155401b802f00a2 0x7bc1be84610026 0x1a401940318066) (w 0x1692020c46106fa 0xfbc3a287a5170a 0x159402082450116 0x1cec0a380ad0e86))) (q (q (w 0x4c20c8031005e 0xcc0f7837d08c2 0xbc57b8032805f 0x82400a8464805f) (w 0xc62aa81ef0416 0x2342019c10d016d 0x106017802915ee 0xbc02080e10e09)) (q (w 0xbc06084610026 0xba2017c0410362 0xfdc191863b01d2 0xc4134867507f6) (w 0x8340a3824f0f22 0xdf402881ef1496 0xa2c0be80648083 0xb7c30d8637136e))))) (q (q (q (q (w 0x107c1a18161184e 0xfec0f78a4b0696 0x10ec0c9405187ee 0xb4434c82fb018e) (w 0x15541fd8051041e 0xd0c5bf4051857a 0xdd410784530696 0x1443b88d4500a6)) (q (w 0xbc02080d31496 0x6ea020c1ef06fa 0x54a028c013038e 0x2f41c887c9004a) (w 0x1961d282451382 0xf3c65083390f95 0x543c882c308c6 0x104c032820b136e))) (q (q (w 0x1443b7808b057a 0x4c01b81ef0aaa 0x1060208275074a 0xcec4cd839305a9) (w 0x14b42bb87d10572 0xc03b843b1486 0x18d404182550bf6 0x203c00a81ef1496)) (q (w 0x15543c8826910ba 0x14601987408007 0x33c21086a91942 0x203c0018b5704ca) (w 0x1cf43a281ef06fa 0x10a2001c02f0082 0xb6c31c8a710812 0x19bc3a084950696)))) (q (q (q (w 0x26fc4da87a50b5e 0x15940f78a4b048a 0x1aa2032c7450b02 0x4740298a8f00a2) (w 0x10ec296865b046e 0x9a412a80770646 0x1d141be87910106 0x82c40a80151496)) (q (w 0x1d0c03281ef0aaa 0x104017873d0006 0xcc17687408007 0x5f414580cf0d52) (w 0x1d14001824d102a 0x2a001c5550082 0x73c3be873b0212 0x4342178741026e))) (q (q (w 0x15542d083e30f92 0x104c127858b074a 0xcb421840158e8a 0x271c05285d5012e) (w 0x1ce41d287450e86 0x144045801480a3 0xe02080030e72 0x58200ac02f0e19)) (q (w 0xaf43c082e50e06 0x704127843b1486 0x1060018015049e 0xd9438a87c90e21) (w 0x1462aa83a5049e 0x1c2c2d082af0cfd 0xc020827500a2 0x1c1a020c0030362)))))) (q (q (q (q (q (w 0x1f42001c0410006 0x70403184a318fa 0x93c00a8a571356 0xff418887f715ae) (w 0x5600185750aaa 0xc00a819d0025 0x34c0b481b08027 0x4e001802f0026)) (q (w 0xe00981990005 0x22ec009caf70d7d 0x56017800300ce 0x3842ba837f0371) (w 0x19c3a2826f049e 0x540018729005e 0x1292020c0150e0e 0xbc0018067002a))) (q (q (w 0x1d82001c0410362 0x21c200ac003175a 0xbe0d88003022a 0x1e840c380710315) (w 0x105c1ac805d110a 0x91435a806f0012 0x1d6407580b107b2 0x15bc045810d005e)) (q (w 0xc0d8801509b2 0x6c457b876f0ed6 0x5dc69b8008802b 0x174c38d8581021a) (w 0xdc3a28741005f 0x560d88af7002a 0x12c13380950f6d 0x130c35a800b0f22)))) (q (q (q (w 0x2eb44b180d300e6 0x13b457b84190ede 0x1822020c00303aa 0x12a4343811b05b2) (w 0x20c13485ef178e 0x2c440a815501ca 0x12542d2824508ea 0xd2c4b18c93034e)) (q (w 0x754020856507de 0x106457b801509da 0xc2aa81b106fa 0x1060cb8274802b) (w 0x56001812f002a 0x38c3da85b50e31 0x2c440a86a90e76 0xc2aa824f05e2))) (q (q (w 0x2b2c17c8b9e80a3 0x21c407480ed0266 0x9a4018832307f6 0x1c04127877b04da) (w 0xc2aa81ef01be 0xc61be801500a2 0xf04278878d0155 0x233c35d87f704d6)) (q (w 0x15d46198b7907fa 0x93c00185550622 0x18e433800a80a3 0xe2032c47d087e) (w 0x19438682bd009a 0x1c1c00180e301ca 0xe63888015049e 0x5c6628c0f0301))))) (q (q (q (q (w 0xf241e0897b1a22 0x12bc103852b03e6 0xe428184370412 0x54127837d0e16) (w 0x5e00185550e0e 0x1bea01cc0f10005 0x3ec027806d0556 0x222c49b834b0bc2)) (q (w 0x1c2c00b84ed0fea 0x22c02887150072 0x10640188707049e 0x54001858b06fa) (w 0xc0978040802b 0x4c4684003802a 0x1d02001c0030052 0x1bc0044013832a))) (q (q (w 0x6d400440158916 0x5e2eb81351062 0xc65df8c7d1165 0xe621f82770e31) (w 0x12ac0d881e901a6 0xc00e8037031a 0x10408f87448083 0x106001801d006e)) (q (w 0x10642d985df125d 0x9844a6404d8006 0x1d142c0804f8006 0xd2c6498495009a) (w 0x49a026c0370e82 0xe44001804f04c2 0x271c47b83a5022e 0x634020804d04ea)))) (q (q (q (w 0xc00e86e9006e 0x21ac2a581f88083 0x14600186e904c2 0x1ba41f78117009d) (w 0xc0c6404f8006 0x19e001815e80cb 0x194034cad70081 0xc115819680db)) (q (w 0x1b4038c27500df 0xd64449871880db 0x111c122801500ba 0x9bc37484ed03d2) (w 0x92464a405d8006 0x1cc402e8741019a 0x9bc2a784930d52 0x1de020806d0aea))) (q (q (w 0x243ba83f5059d 0x1ce41d28333109a 0x16cc020858b04de 0x1de00180770dd2) (w 0x4e40f680e303f1 0x4844f481130ff2 0x111c39882450492 0x9bc2ba87b303d2)) (q (w 0x13b403dc0030a9e 0x213419980090626 0xc02083a50dd2 0x92441e84fc80fb) (w 0x7541448aed0796 0x1ec1fa8401099a 0x1f42ed87750f66 0x2418985b30b16)))))))) (q (q (q (q (q (w 0xe94374884d0666 0x9bc020806902ca 0x22040c840698006 0x1f600183a507c6) (w 0x1a6036806900ed 0x892036c4c50459 0x1de200866103ea 0x22f435d822f0599)) (q (w 0x15d43ba8077093a 0x8b42668b830a9e 0x48c07b845a80ef 0x1042c5856b0616) (w 0x1b3a03fc0030202 0x43446c8ce90296 0x2444d4876d02e6 0x1ba40808067005a))) (q (q (w 0x21ba041c0030456 0x83c0e182d50076 0xd2c15e839d14f6 0x76c46c88868077) (w 0x1abc0b9804700b6 0x62401d876300e6 0x26a41be84410106 0x9d4122818d005a)) (q (w 0x104033807f00de 0x1ba4080883f042a 0xee03480030456 0x4340b580070e31) (w 0x16e00187450d52 0xf64128870f0169 0x124c1788b0903a6 0xc020844100b6)))) (q (q (q (w 0xe9400b874480b7 0xc199800906aa 0x16c39c83a5109a 0x31e200bc0030dd2) (w 0x31040088803016a 0x75408d87f30c26 0xe439e405b8006 0x72c649849500b6)) (q (w 0x1d0402084410696 0x104201cc003002e 0x7d40fb883912ee 0x4403585250a52) (w 0x7542a787f31882 0x9dc0c840118e82 0x10fc530849507c6 0x1f2a035c003074a))) (q (q (w 0xcb403586a9026e 0x2134008873d0e8a 0xe439c83a50666 0x10437480170e82) (w 0x1c00540118006 0x1e001810d02d6 0x2234273827b188d 0x54674814b02a2)) (q (w 0x5ea00bc003021a 0x13943db85c7010e 0x5e2b78017082e 0x1a3c31986a10385) (w 0x260c13684d50d0e 0xaf447f83fb07ee 0x1aba01cc11b18ea 0x1ae3b1808d000e))))) (q (q (q (q (w 0x10fc1be805f00c5 0x1a84074406388fa 0x144424a85990b2e 0x4ac2b981850336) (w 0x13641898327065e 0x338459280d90ade 0xc23e83a311ae 0x153c01c806b00c6)) (q (w 0x18e27680410022 0x23b2037c0a30071 0x1ce674814b17e2 0x2f2c11181ed020d) (w 0x1734346867502f6 0x1cc18984170c76 0x324c2618495093a 0x62408689630396))) (q (q (w 0x1d7c3b181d50696 0x1ce001804102b2 0x1ba43b680170d65 0x19d42f840178006) (w 0x303c491863b007a 0xadc1de8bc0807b 0x1c3c43783fb0c02 0x72c649849d007a)) (q (w 0x5c0ea834b0312 0x1104046806f00e6 0x1784374837d0ad6 0x4403184190b16) (w 0xc02080690076 0x5c03e8004802f 0x46034803b0022 0x5e29a8c2b0451)))) (q (q (q (w 0x1a640298537018d 0x21ec1248c368077 0x7ac14284c9093e 0xd3c0ec8af914c2) (w 0xebc290832a8083 0xaf463a8a7b129e 0x192c0d240638696 0x324c33a86ff093a)) (q (w 0x1a613481cb15fa 0x317c4dd818315a1 0xc4e7406f8aea 0x1fe41e8c9280e7) (w 0x1cc1de86990d45 0x9d4005809f1102 0x2cc36740118022 0xabc33d82150122))) (w 0x44005810b0192 0x4603e80030dd2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,15033172055),(3,140203907522705),(4,14631420108),(5,132),(7,37782473912564182933577744),(8,1876181),(9,68177237901398),(10,959379982945255569),(11,74357719596934544566501431),(12,69827377815599),(13,712789),(14,16912449588),(16,139103321120823),(19,990910679572848773),(20,2089172),(22,1130504672546816052),(23,140204713058517),(24,38387195256955056685531180),(25,1148550410425999400),(27,16980287575),(28,311998672964313383041000464425),(29,309515236545895644105569206289),(30,2292152472784301138788310485139497),(32,37783101291034765873831953),(34,9195003944),(35,9731907624),(36,79174032195625),(38,1139542661415051305),(39,139104060375253),(40,139102718173348),(41,6510329873),(44,572025878662987793),(45,2535581007852366363117309684711465),(46,596751479585575578758625550377),(47,139649050722388),(48,68723436609568),(49,20771540473458916516027893766638985257),(50,15368634408),(51,16175112232),(52,20771479598994517522699648343919222825),(53,40047658854629973066459992406303891497),(54,4686036006804967317559),(55,314474553042879616898541363232),(56,14294974504),(58,76170591731938091172896853),(59,2576175538829280059744803344539689),(60,990909027687956532),(61,527407191676933744640024567849),(63,309519165296523446121721610281),(64,4686036006255144509495),(66,132504909652008),(68,1220660),(70,4612122915423689973777),(73,9003002003254322176052),(74,1148540514821308549),(76,117107988668468),(82,139103523577911),(84,37783064384042967404781609),(91,132505782067240),(96,1736830),(102,38388006967742992052863020),(106,1085487370991141009),(107,56631627210784),(109,27808430076882418330337321),(115,14228111444),(116,1837537373954220110),(118,29319661210446139016757292),(119,1148544910317723688),(121,10773132750418941878276),(124,72846340749789057327202344),(126,34088551833641),(127,90718635196456),(128,125905154768936),(130,95118829854772),(134,17114554581),(135,1026915284114505769),(136,572019281592967209),(139,1130524467246309524),(144,33854018585804027250221100),(148,127005338427432),(149,11678310441),(150,8560325179281603887144),(152,9076883578784056729640),(157,139094664077367),(160,788209658779205672),(161,9298239993615932465245),(162,414377898183827461),(164,9372081013107238641757),(165,14832804046),(166,33854018585813373099032620),(167,12483674284),(168,12685000756),(171,6789194543930004275240),(173,118759605043240),(174,8892371076208741384232),(175,132506519502888),(176,311994743623349234970693132364),(177,959367887646474292),(179,1135023660840230966),(182,140199410892852),(183,1139534415077965910),(185,140199409909800),(186,101166748041268),(188,1139531663681945745),(189,17114325164),(191,62127776178221),(195,132503634845841),(196,563012082338586711),(202,132499473432662),(203,15101239480),(207,77078097730863163929305140),(208,140200551424052),(209,131949717749847),(213,1139543212245655638),(215,132506252427473),(216,1015862),(217,2576175538527269965765632250462252),(219,6789194542828612812839),(228,38388006963242142882299948),(229,563012081197359145),(244,69825901027369),(252,7859159749997756579892),(254,12550823988),(257,792729751416569992),(258,9408920468511067455663),(263,3800421136335905292304),(264,68722496970784),(265,139104395993174),(268,1130506872912248884),(269,9002839868169239298100),(270,9002857882567748780084),(277,12415565864),(278,4686036006805437079607),(279,4094124087),(282,30829748429675369062522886),(289,623994323872435739228702670888),(299,1098981124422664244),(304,16980090932),(313,38388006958739093010702380),(314,1835104),(326,4169369527510876241969),(332,68726255362056),(338,69826370822199),(339,609138438938087785239549386760),(344,8449563661043385016372),(345,125358017388676),(369,1144052851065667644),(371,563003284902903825),(376,53330340814865),(378,1098998720098902164),(384,4161118240),(391,572025878931587117),(392,572025878663061551),(404,20771662165439751099645084773223088172),(405,563017031415865413),(409,123709756710964),(415,15089999627539622133777),(420,30239724142609),(425,9003096605238333579460),(435,132506789404712),(445,604181237950323956727878967375),(450,563009333828001883),(455,8117553797861739757620),(456,990910679573102740),(458,1122344),(459,846777893941313576),(461,572017632728244265),(476,1004423677880729740),(481,563017030543646797),(485,633893310382394418246206496801),(508,1153045214430617745),(514,38388006891177951707627582),(515,2072630),(518,77078245480487479785537713),(534,981903480318443653),(546,990910679573217332),(547,4686036006255144190012),(563,572025879736582199),(567,572025879736918108),(572,9335137995816192155860),(576,2576143351783131503130356744552489),(579,16913170556),(581,120410818969748),(583,53332153065480),(585,53330475032593),(617,311994743623349231121865490508),(624,572013784303329327),(628,114905878028356),(642,572025879736737840),(667,68725986926624),(669,1148548762098712766),(693,16443547700),(694,16443416628),(702,2576175541550101068682163080773693),(713,77078319285472674971369662),(718,172884213936268105976354006391379836108846),(720,15101239492),(721,4685936918815998140457),(731,563012082338611285),(743,68727664844845),(758,213858904293420),(762,120410818642060),(768,508960090381541455),(788,139104327958615),(798,4575067281746565644332),(801,15436775526),(821,572024230469156911),(828,17046732926),(829,7231862344207974834228),(832,16980410468),(843,14227791926),(844,6510313489),(861,69827377856572),(863,1736758),(870,37782510954677715259981856),(871,990909030104334388),(884,14295408692),(894,9731940438),(895,33551454981412405790564396),(903,37936372719621),(908,1081430),(911,68727060865041),(913,65289853238766847614820412),(920,563017031415742509),(947,139100570288180),(954,69827377741886),(965,8523595831),(980,69827377619015),(985,69827377872958),(989,69827176415287),(991,117112150016204),(996,140203907621077),(1000,3320765255823988736044),(1002,101710597357608),(1008,9371959419221404950654),(1013,69825498669118),(1015,932341889620869256),(1019,4612235521360111845453),(1020,69822679760934),(1021,1148555359436914863),(1023,33854018585810625662386222),(1024,604184865318429929673027035174),(1026,572010482681323537),(1035,563003285842878544),(1037,14228693133),(1038,139647976980564),(1043,37783101241483074338103300),(1044,69827377856604),(1047,1080989263283986486),(1055,1022418281489924148),(1058,38387896282777701094899756),(1061,4648863265240792793127),(1073,120958896709765),(1074,240189082819664412155060797484),(1079,30226466282644251840389124),(1094,1130524467044843668),(1096,311998672410875029833604776012),(1100,508963389520404559),(1105,140201625510042),(1106,1085481871150817416),(1107,53332153065504),(1117,139652204838999),(1122,7231902889799566033029),(1127,69827377725500),(1128,17047388286),(1132,1148555360443424943),(1134,16913170549),(1135,16107044949),(1136,8412706206641659805748),(1143,77380661366797578926538918),(1146,69827243204646),(1149,959367887646392372),(1150,62129655119889),(1166,563017029805137953),(1167,972878684313657396),(1170,9003096602489420021869),(1175,140754468642868),(1178,70126220505421030774784055),(1185,6788964824610383765556),(1188,139102516609076),(1199,572025879736918076),(1201,62129789739056),(1205,125358017388685),(1210,139103656788055),(1216,3691372576),(1222,68726255427661),(1223,68727262117947),(1228,30528771529027799841030148),(1233,522473088353935396),(1236,1112490274037334068),(1237,8523595835),(1238,37782363340203724858834988),(1240,3726679202636424126496),(1241,1153045214162231504),(1244,9003092097780683186193),(1259,572024229395554366),(1268,33854018585804027250196524),(1281,68726255476821),(1294,563012082606932016),(1307,990904630581035153),(1313,68726255534157),(1314,130307430326404),(1315,463924644199129120),(1325,572025879736934455),(1353,9003096605238333579428),(1361,563013731270107168),(1387,572025878663061559),(1391,53331011903505),(1398,69823015346224),(1402,8523276338),(1412,53330877685777),(1433,38387896242240906133602348),(1458,14965989458),(1510,234198726703366148),(1526,38386900045993434027507756),(1544,463926292795285545),(1550,572024230469533775),(1580,572008833883758630),(1583,69822142816288),(1589,572013782222954537),(1598,69825901322327),(1601,55528357437448),(1609,62129655382057),(1610,62126568210473),(1618,68727060545581),(1623,68727262249019),(1633,125358352932996),(1645,69825297080375),(1653,1022438075987558469),(1693,56631157809239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1ce00183e30889 0x4b203ec0030455 0x72041c00b008a 0xc03e81010ece) (w 0x59c2338142810f 0x2292045c58b119e 0x2240bc8a3701aa 0x20a2047c00304c2)) (q (w 0x7403a83c7124a 0xc20c80110ad6 0xd4c40d80bc80eb 0x1d4255847904c2) (w 0x1d140f4873d0112 0x15ac38387290052 0x1d600180650022 0x1ccc0a180a901b5))) (q (q (w 0x22c3988249019a 0x74220826f0aea 0x22e001801111ba 0x72c02d86ff104d) (w 0x16dc0a283211926 0x7544b1898f0696 0x22c39b876d0292 0xa4220801d11ba)) (q (w 0x18f202dc0030022 0xd2c088817f045e 0x9bc64a80030b16 0x19402d80c10e82) (w 0x16e38380750022 0x9bc0f4893512e9 0x121c2d1897508fa 0x4435f801115ae)))) (q (q (q (w 0x4401480671176 0x2b5c35f407580b6 0xa445d8011010e 0x5fc31e40878022) (w 0x44c5768cdb0696 0x121c31481d518b2 0xff40088ad704de 0x21c34b88bb0006)) (q (w 0x44014805b00ea 0xc48f800a80b7 0x39c0f4815e80eb 0x84a043c0030022) (w 0x22e001801d0042 0x2f4089881b1001 0x924128812113d2 0x111c3ba8321048a))) (q (q (w 0x39c137856b0f66 0x1ccc397847d087e 0x24600180890022 0x125454982b106a5) (w 0x2441de83e71052 0x39c02d872b0ad6 0xc00887330e5e 0x1cac04380670116)) (q (w 0x21e02d80110e66 0x86a045c0030209 0xc10e40918006 0x28e00186e8812f) (w 0x3ca04cc0030131 0xc2b640a78006 0x2ae001856a8153 0x982056c00303f9))))) (q (q (q (q (w 0xc3ea40b18006 0x2d600181508167 0x238205cc003107d 0xc31e40bb8006) (w 0x30e0018162817f 0x2f32062c00311f5 0xc49740c78006 0x32e00189428193)) (q (w 0x5d2068c00302d9 0xc36740d38006 0x366001838e81ab 0xb206dc0030cf5) (w 0xc00e402d8006 0x3760018444803b 0xcca06fc0031291 0xc03c40e18006))) (q (q (w 0x226001808880f3 0x26a2072c00304ad 0xc10c40eb8006 0x3ce00180fe81e3) (w 0x5ca07ac003072d 0xc07c40f78006 0x3ee00181f881f3 0x68207fc003033d)) (q (w 0xc12141018006 0xe00180928207 0x21c02d801b0329 0x24e043801b0e82) (w 0x133c3fc87310901 0x15d4137839b09a2 0x46c2ac802911a2 0x21c04980670022)))) (q (q (q (w 0x14ac0fa832880cf 0x1fe400c87a90e62 0x15d408d8c6b04de 0x6c03241058ab2) (w 0x4143b64107810e 0x41c00884410052 0x19e043809300ce 0x6aa049c05b04e9)) (q (w 0x532082c01d0036 0x1dd43d9824904a2 0x66c0954107888e 0x1ecc2618473020e) (w 0x4e407180968213 0x111c0df8113048a 0x14fc044826f020e 0x10fc23e826f0212))) (q (q (w 0x6c032873d11a2 0x41400880ab0052 0x19e04380670126 0x226008807d0205) (w 0x19e043806711bd 0x19e03380110d7d 0x19aa043c0ad029d 0x25e137811311ea)) (q (w 0x121c03680890c85 0x13b402d80110276 0x2a032c06500ce 0x2ac4dc86a910c6) (w 0x91424383e909da 0x9bc0328067192a 0x3a036c0110126 0x25c64a806d194a)))))) (q (q (q (q (q (w 0x9bc0ea89b90512 0x194276805b0156 0x16e43dd400f80ce 0x121c2ba822d00ee) (w 0x16c008801b0276 0x3e007806700ca 0x30202dc0290e89 0x4435f8011001e)) (q (w 0xe440138a44801f 0xfbc0518051009e 0x2840474011801e 0x2c400883ef0916) (w 0x2014354805d003a 0x4605187410166 0xf6c2fa896b01b1 0x16435480b7010a))) (q (q (w 0x37c3a1857513ae 0x9e00780a304de 0x1aa406f805d0e85 0x1d040088027100a) (w 0x4639c87070e52 0x2a404c80f30121 0x329465780cc804f 0x72027c551092e)) (q (w 0x9bc39d804f0192 0x177c3838729001e 0x1ce400885b309da 0x13e3ff82a48023) (w 0x7a413780fd020d 0x280c4c6840480a3 0x1761e289b080b3 0x1f405880f50e31)))) (q (q (q (w 0x194065848680cb 0x3c03e873b06fa 0x7a402740658e72 0xc0402e81d5017e) (w 0x1fac143828918be 0x13e007873b04de 0x7dc08c80c71331 0x2c57a8229001a)) (q (w 0xffc027841d04de 0x1ce4032873b0f16 0x142006c00f0022 0x19400683c708de) (w 0x3c39c80110e76 0x21c061400d8e0e 0x461b3815d01f2 0x2b5c006404f872a))) (q (q (w 0x196007870a80bb 0x9ac18787f70061 0x15d41fe843b0eea 0xdc00e40318a9e) (w 0x1e2c2034067801a 0x341fe8067090e 0xc42e781b280cf 0xc444d587f70e16)) (q (w 0x341fe854f15ae 0xc6033800f0aea 0x1b600786810eb1 0x15f202ec05d00cd) (w 0xff460e895f070a 0x19424b85570aea 0x19c018800d00ba 0x1cea002c00d000a))))) (q (q (q (q (w 0x1f40ad400d801e 0xc60518005074a 0x9bc03d84030ee9 0x6c39680310146) (w 0x1c2c007806d001a 0x12043fc405d801e 0x1ecc190811b09c2 0x15d42e7826f0eea)) (q (w 0x7b407d406580ba 0x4e43fc80e30146 0x41c14182450226 0x173c032806f088e) (w 0x5bc00e85750062 0x19602e800504de 0x1c1a009c4190025 0x4c002406580ca))) (q (q (w 0x1420c80588027 0x1afc137872900ba 0x202009c01300ca 0x15d439887b304e6) (w 0x15441378021003a 0x1afc009800500ba 0x8603e8005032e 0x1661d280a302b5)) (q (w 0x6463e859d1665 0x6c2a884190786 0x15d42e78013000a 0x29400e401980ba) (w 0x6c4032c00f000a 0x10bc0018cc280cf 0x21140e483f5048a 0x1cc1bd854b0032)))) (q (q (q (w 0x15d42e785a107c6 0x141d280a900ba 0x19c00780130146 0x4c02886be8027) (w 0x43a009c02100ce 0x2f400180fb031e 0x152c00780a30152 0x19438340038176)) (q (w 0x1ca41d284308033 0x92412883bd135a 0x20a426684cb07ea 0x125c3d9877505c6) (w 0x176c002826f0e76 0x4c27680190b16 0x66383800f0b66 0x862f68617014d))) (q (q (w 0x6400d80310e59 0x8d43fc4031801e 0x112c01085290002 0x13345f6832b1346) (w 0x1ecc3ba824904a2 0x6424b88290d76 0x4c52d854f0aea 0x6018826f00ce)) (q (w 0xa2412483cb00fd 0x13341fa8401192a 0x7543d987750a0a 0x64002826f0002) (w 0x162c00984ed0bb6 0x52000c5b300ce 0x28c38f86a307f2 0x20a435d83bd048a))))))) (q (q (q (q (q (q (w 0x4385882f0d7e 0x4c27685db000a 0x3c2d980670b16 0x1ab4067803a8003) (w 0x1f243a382bd0066 0x1d6c036802906fa 0x16000800f0e76 0xd2c15e8041041d)) (q (w 0x143ab81970e8e 0x1b4014837d00fa 0x4007873b0eb6 0x37a002c00f0e16) (w 0x30400e801380fa 0x291c44840198002 0x4067869900a6 0x11c37e81408043))) (q (q (w 0x1d1407b80210d52 0x1400c843b1486 0x16402d40218002 0x403e80210e72) (w 0xc602b80da8043 0xf04074833f0fa1 0x109455188648077 0x35c52382e70076)) (q (w 0x33c2ab843b00c2 0x134c0b08d3a8083 0x104107833b0696 0x1c4000843b1486) (w 0x8400d80e70032 0x1a8a020c001000a 0x1c440b0803300a6 0xa32019c0010e2a)))) (q (q (q (w 0x22640c48a1d195e 0x290c019834b092e 0x155c21d819704ea 0x8400d80e70032) (w 0x4020807d000a 0x6602c8274800b 0x37408b853d0ba1 0x43a240218146)) (q (w 0xd2c0de8a1c8067 0x4a4022876d02ae 0x9d406986790262 0x3ac05c876f032e) (w 0x39c02f881d006e 0x1f43ad80050ec6 0xcc00d800f0002 0x6c00980288037))) (q (q (w 0x1c7c00887408027 0x3bc38c86a9008a 0x1f4009874301ee 0xa4002873b0e7a) (w 0x89a008c00f0036 0x7b4242840d036e 0x9c041802d01d6 0x2c13d804501e6)) (q (w 0x3c051807d01ee 0xa403e804e8027 0x4a44778204804f 0x178407b827b09ce) (w 0xdc20c8013004e 0x6400d80290022 0x4e00d802900fa 0x6603083490075))))) (q (q (q (q (w 0x1c44077871f0d45 0x1c2c386802701ee 0xdc00e80050026 0x3c00d80290022) (w 0x4600080e6800b 0x26c02587ef0859 0x2a417a80750016 0x260443286cc8027)) (q (w 0x229c03082110a6e 0x2d400a401b800a 0x34c0258202802b 0x4c04f8679013a) (w 0x23435b80e5030e 0x2a43a28037003a 0x1400087150ea2 0x4e000805f103a))) (q (q (w 0x33c173831b0031 0x1aa456f869900a6 0x1c1c017801d000e 0xee42c94019800a) (w 0x3542c382b3004a 0x28c0a580090f7e 0x10c0054009801e 0xef467582a6804b)) (q (w 0x1a641a681d31612 0x2472013c005007e 0x842b98017077a 0x10b420b85930a76) (w 0x43401b800b0202 0xab401840178ade 0x2404f80fe8043 0xe3403c40098ade)))) (q (q (q (w 0x9ec0bd8055118a 0x28c00580210012 0x7413a801b002e 0x2542e84009806e) (w 0x8c01580a3111a 0x3c2010c08b02f6 0x236445180af013e 0x22c06880210296)) (q (w 0x15bc05180090016 0x7413a801b002e 0x7b40764009806e 0x7c024400b818a) (w 0x123c14c8c830016 0x5c00480350142 0x136401386ad0036 0x9d400e806b0ade))) (q (q (w 0x3c00280a3006e 0x7401c80070002 0x4c13a8019006e 0x212a005c001000a) (w 0x124c641813d0492 0x1a8c01f81d305e2 0x74005870b000e 0x4c13a8019006e)) (q (w 0x1e00780050002 0xe002800f0005 0x1e000800701cd 0x2e27284e70029) (w 0x1acc00580250011 0x68c01c808d0ebe 0x1ccc3a080a30eda 0x400280070e9a)))))) (q (q (q (q (w 0x2d92003c0070e22 0xf8c039842f06da 0xcc07081af074a 0x2600080070e6e) (w 0x1c00487c90021 0x45c3fd80b48013 0x2e20983e30006 0x28c1d28c110ebe)) (q (w 0x43ab876d0e82 0x1ccc388800f000a 0x132003c0070012 0x1413a800709da) (w 0x28740064009803a 0x1413a834b03aa 0x1654300886e8023 0x1a401e8c950e1e))) (q (q (w 0x13f43858063093a 0x153c40b81cb143a 0x14003834b03aa 0x9d40048011001e) (w 0x2600080e7000e 0x7400780a50361 0x9141f180028023 0xe05183a50e46)) (q (w 0x240738011001a 0x26ca006c001000e 0xe9447e86b70fc2 0x1d6c2ed849701c2) (w 0x442c581d509da 0x4003800901ce 0x1d4a002c00f000a 0x2c217829509d2)))) (q (w 0xe9405183e30b42 0x24073800f0826 0x160008005001a 0x1c00280030021) (w 0xdf400080e70012 0x10182 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h33 h36 h44 h52 h53 h59 h60 h64 h75 h76 h78 h79 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743594 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1288,Z2394,Z3415⟩,⟨(R (R Z480 u12 12) u14 14),(R u32 Z1614 32),Z2680,Z3814⟩,⟨Z924,(R u101 Z1932 101),Z2892,Z4049⟩,⟨(R u21 Z1080 21),Z2135,(R u121 Z3132 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1352,Z2450,Z3496⟩,⟨(R u76 Z611 76),(R u36 Z1728 36),Z2770,Z3901⟩,⟨Z956,(R u37 Z1972 37),(R u57 Z2923 57),Z4094⟩,⟨(R u21 Z1133 21),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3199,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z162 u12 12),(R u85 Z1490 85),Z2541,Z3610⟩,⟨(R u79 (R u75 Z762 75) 79),Z1782,Z2804,Z3992⟩,⟨Z1016,Z2020,(R u121 Z2939 121),(R Z4129 u107 107)⟩,⟨Z1189,Z2332,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1189⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u78 Z1545 78),Z2594,Z3742⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),Z2841,Z4026⟩,⟨(R u21 Z1044 21),Z2057,(R u57 Z2956 57),Z4152⟩,⟨Z1220,Z2367,(R (R Z3316 u96 96) u124 124),Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1310 u28 28) u154 154),(R Z2408 u15 15),Z3449⟩,⟨(R u78 (R u76 Z497 76) 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2698 u100 100) u124 124),Z3821⟩,⟨Z928,(R u101 Z1937 101),Z2903,(R Z4056 u91 91)⟩,⟨(R u85 Z1104 85),(R (R Z2143 u44 44) u170 170),(R u121 Z3144 121),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3505⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1737 u33 33),(R Z2778 u53 53),(R Z3908 u107 107)⟩,⟨Z969,(R u101 Z1986 101),(R u57 Z2927 57),(R Z4114 u107 107)⟩,⟨(R u85 Z1156 85),Z2276,Z3206,(R u85 Z1156 85)⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R u32 Z1504 32),Z2560,Z3635⟩,⟨(R u79 (R u75 Z768 75) 79),(R u36 Z1819 36),Z2813,Z4002⟩,⟨Z1024,Z2026,(R u121 Z2943 121),Z4134⟩,⟨(R u32 Z1193 32),Z2343,Z3259,(R u32 Z1193 32)⟩⟩,⟨⟨(R Z400 u80 80),(R u32 Z1554 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3749⟩,⟨Z897,(R u101 Z1894 101),Z2851,Z4032⟩,⟨(R u85 Z1060 85),(R Z2062 u100 100),(R u121 Z2980 121),Z4161⟩,⟨(R Z1230 u96 96),(R u78 Z2371 78),Z3321,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1316,(R u79 Z2417 79),Z3472⟩,⟨(R u76 Z501 76),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z3854⟩,⟨Z936,Z1957,Z2908,(R Z4061 u91 91)⟩,⟨(R u85 Z1109 85),Z2165,Z3168,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1452 21),(R Z2484 u80 80),Z3521⟩,⟨(R u78 Z716 78),(R Z1760 u100 100),Z2793,Z3913⟩,⟨Z990,(R u101 Z1996 101),(R u121 Z2931 121),Z4119⟩,⟨(R u85 Z1166 85),(R u37 Z2287 37),Z3210,(R u85 Z1166 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u32 Z1515 32),(R (R Z2567 u52 52) u178 178),Z3661⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2824,Z4014⟩,⟨Z1032,Z2031,(R u60 (R u57 Z2948 57) 60),Z4140⟩,⟨Z1198,(R Z2354 u14 14),Z3263,Z1198⟩⟩,⟨⟨(R Z404 u80 80),(R u32 Z1562 32),Z2641,Z3756⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),Z2863,Z4039⟩,⟨(R u85 Z1066 85),(R u57 Z2070 57),(R (R (R Z3050 u91 91) u107 107) u124 124),(R u85 Z1066 85)⟩,⟨(R u57 Z1242 57),(R u78 Z2375 78),Z3327,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1337,Z2435,Z3489⟩,⟨Z505,(R u36 Z1724 36),Z2765,Z3871⟩,⟨Z944,(R u37 Z1961 37),(R u57 Z2915 57),(R Z4084 u107 107)⟩,⟨Z1128,Z2169,(R (R Z3180 u64 64) u190 190),Z1128⟩⟩,⟨⟨(R u36 Z151 36),(R Z1470 u157 157),Z2488,Z3557⟩,⟨(R (R u78 Z720 78) u80 80),(R u36 Z1771 36),Z2797,Z3982⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2011,(R u121 Z2935 121),(R Z4124 u107 107)⟩,⟨(R u85 Z1171 85),(R u101 Z2317 101),Z3231,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1533,Z2590,Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),Z2837,Z4021⟩,⟨Z1038,Z2047,(R u57 Z2952 57),Z4146⟩,⟨(R u32 Z1202 32),Z2361,Z3304,(R u32 Z1202 32)⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),(R u79 Z1595 79),Z2645,Z3773⟩,⟨Z920,(R u37 Z1908 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4043⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2096 121),(R u57 Z3112 57),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u57 Z1254 57),Z2385,Z3353,(R u57 Z1254 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1296,Z2399,Z3417⟩,⟨(R (R Z481 u12 12) u14 14),(R u32 Z1620 32),Z2686,Z3816⟩,⟨Z925,(R u101 Z1933 101),Z2893,(R Z4052 u91 91)⟩,⟨(R u21 Z1081 21),(R (R Z2138 u44 44) u170 170),(R u121 Z3137 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩,⟨(R (R u76 Z617 76) u80 80),Z1729,Z2771,(R Z3902 u91 91)⟩,⟨Z957,(R u37 Z1974 37),(R u57 Z2924 57),Z4096⟩,⟨(R u21 Z1140 21),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3200,(R u21 Z1140 21)⟩⟩,⟨⟨(R u76 Z178 76),Z1496,Z2547,Z3612⟩,⟨(R u79 (R u75 Z763 75) 79),Z1785,Z2806,Z3996⟩,⟨Z1017,(R u36 Z2022 36),(R u121 Z2940 121),(R Z4131 u107 107)⟩,⟨(R u32 Z1190 32),Z2335,Z3246,(R u32 Z1190 32)⟩⟩,⟨⟨Z353,(R u78 Z1546 78),Z2610,Z3745⟩,⟨Z883,(R u101 Z1890 101),Z2842,Z4027⟩,⟨(R u21 Z1046 21),(R Z2058 u100 100),(R u121 Z2977 121),Z4153⟩,⟨Z1221,(R u78 Z2368 78),Z3317,Z1221⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R Z1311 u28 28) u154 154),Z2411,Z3469⟩,⟨(R u78 (R u76 Z498 76) 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2699 u100 100) u124 124),Z3823⟩,⟨Z929,(R u101 Z1938 101),Z2904,(R Z4057 u91 91)⟩,⟨(R u85 Z1106 85),Z2152,Z3158,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u76 Z1434 76),Z2467,Z3506⟩,⟨(R u79 (R u78 Z648 78) 79),Z1755,Z2790,Z3909⟩,⟨(R (R Z983 u67 67) u91 91),(R u101 Z1987 101),(R u57 Z2928 57),Z4115⟩,⟨(R u85 Z1157 85),(R u37 Z2278 37),Z3207,(R u85 Z1157 85)⟩⟩,⟨⟨(R u78 Z284 78),Z1507,(R (R Z2562 u52 52) u178 178),Z3639⟩,⟨(R u79 (R u75 Z769 75) 79),(R u36 Z1822 36),Z2814,Z4004⟩,⟨Z1028,(R u36 Z2028 36),(R u121 Z2944 121),Z4136⟩,⟨Z1195,Z2346,Z3260,Z1195⟩⟩,⟨⟨(R Z401 u80 80),(R u32 Z1557 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3752⟩,⟨Z898,(R u101 Z1895 101),Z2852,Z4033⟩,⟨(R u85 Z1061 85),(R Z2063 u100 100),(R u121 Z2981 121),Z4163⟩,⟨(R Z1232 u96 96),Z2372,Z3322,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1325,(R u79 Z2418 79),Z3473⟩,⟨(R u78 Z502 78),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z3866⟩,⟨Z941,Z1958,Z2909,(R Z4063 u91 91)⟩,⟨(R u85 Z1110 85),Z2166,Z3175,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1456 21),(R Z2485 u80 80),Z3522⟩,⟨(R u78 Z717 78),(R Z1761 u100 100),Z2794,Z3914⟩,⟨Z992,(R u101 Z1999 101),(R u121 Z2932 121),Z4120⟩,⟨(R u85 Z1167 85),(R u37 Z2290 37),Z3211,(R u85 Z1167 85)⟩⟩,⟨⟨Z289,Z1518,Z2586,Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2829 u53 53),Z4016⟩,⟨Z1033,Z2035,(R u60 (R u57 Z2949 57) 60),Z4141⟩,⟨(R u32 Z1199 32),Z2356,Z3292,(R u32 Z1199 32)⟩⟩,⟨⟨(R Z405 u80 80),Z1566,Z2642,Z3757⟩,⟨Z904,Z1905,Z2869,(R Z4040 u107 107)⟩,⟨(R u85 Z1068 85),(R u57 Z2074 57),Z3105,(R u85 Z1068 85)⟩,⟨(R u57 Z1245 57),Z2376,Z3328,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1338,Z2437,Z3491⟩,⟨(R u76 (R u75 Z599 75) 76),(R u36 Z1725 36),Z2766,Z3872⟩,⟨Z945,(R u37 Z1969 37),(R u57 Z2916 57),Z4086⟩,⟨Z1129,Z2181,(R (R Z3181 u64 64) u190 190),Z1129⟩⟩,⟨⟨(R u36 Z154 36),(R u85 Z1475 85),(R u57 Z2490 57),Z3559⟩,⟨(R (R u78 Z721 78) u80 80),(R u36 Z1772 36),Z2799,Z3984⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2016 36),(R u121 Z2936 121),(R Z4125 u107 107)⟩,⟨Z1180,Z2325,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1180⟩⟩,⟨⟨(R u79 Z334 79),(R u78 Z1536 78),Z2591,Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1875 37),Z2838,Z4023⟩,⟨Z1039,Z2051,(R u57 Z2953 57),Z4147⟩,⟨Z1214,(R u78 Z2362 78),(R (R Z3312 u96 96) u124 124),Z1214⟩⟩,⟨⟨Z459,(R u79 Z1599 79),Z2646,Z3774⟩,⟨Z921,(R u37 Z1910 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4045⟩,⟨Z1076,(R (R Z2112 u73 73) u107 107),(R u57 Z3117 57),Z1076⟩,⟨Z1256,Z2387,Z3357,Z1256⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1305,(R Z2404 u15 15),Z3418⟩,⟨(R Z483 u12 12),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2694 u100 100) u124 124),Z3817⟩,⟨Z926,(R u101 Z1934 101),Z2899,(R Z4054 u91 91)⟩,⟨(R u21 Z1083 21),(R (R Z2140 u44 44) u170 170),(R u121 Z3138 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3501⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1730,(R Z2776 u53 53),Z3905⟩,⟨Z959,(R Z1983 u167 167),(R u57 Z2925 57),Z4100⟩,⟨(R u21 Z1142 21),(R u76 Z2262 76),Z3204,(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z181 76),Z1500,Z2548,Z3613⟩,⟨(R u79 Z765 79),(R Z1791 u33 33),Z2811,(R Z3998 u107 107)⟩,⟨Z1020,(R u36 Z2023 36),(R u121 Z2941 121),(R Z4132 u107 107)⟩,⟨(R u32 Z1191 32),Z2340,Z3247,(R u32 Z1191 32)⟩⟩,⟨⟨Z371,(R Z1548 u96 96),Z2613,Z3746⟩,⟨Z894,(R u101 Z1891 101),Z2849,Z4029⟩,⟨(R u21 Z1050 21),(R Z2059 u100 100),(R u121 Z2978 121),Z4155⟩,⟨Z1224,Z2369,Z3318,Z1224⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1312 u28 28) u154 154),(R u79 Z2412 79),Z3470⟩,⟨(R u76 Z499 76),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3824⟩,⟨Z930,(R u101 Z1939 101),Z2906,(R Z4058 u91 91)⟩,⟨(R u85 Z1107 85),Z2154,Z3166,(R u85 Z1107 85)⟩⟩,⟨⟨Z87,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2482,Z3517⟩,⟨(R u78 Z705 78),Z1756,Z2791,Z3910⟩,⟨(R (R Z988 u67 67) u91 91),(R u101 Z1988 101),(R (R (R u57 Z2929 57) u59 59) u185 185),Z4116⟩,⟨(R u85 Z1158 85),(R u37 Z2281 37),Z3208,(R u85 Z1158 85)⟩⟩,⟨⟨Z286,(R u32 Z1511 32),(R (R Z2563 u52 52) u178 178),Z3641⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1825 36),Z2815,Z4008⟩,⟨Z1029,(R u36 Z2029 36),(R u121 Z2945 121),Z4137⟩,⟨(R u32 Z1196 32),(R Z2351 u14 14),Z3261,(R u32 Z1196 32)⟩⟩,⟨⟨Z402,(R u32 Z1558 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3754⟩,⟨Z899,(R u101 Z1896 101),Z2859,(R Z4034 u91 91)⟩,⟨(R u85 Z1062 85),Z2064,(R u121 Z2982 121),Z4164⟩,⟨Z1235,(R u78 Z2373 78),Z3323,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1335,(R u79 Z2424 79),Z3475⟩,⟨(R u78 Z503 78),Z1712,Z2753,Z3868⟩,⟨Z942,(R u37 Z1959 37),Z2910,(R Z4064 u91 91)⟩,⟨(R u85 Z1111 85),Z2167,Z3178,(R u85 Z1111 85)⟩⟩,⟨⟨Z141,(R u21 Z1461 21),(R Z2486 u80 80),Z3524⟩,⟨(R (R u78 Z718 78) u80 80),Z1765,Z2795,Z3916⟩,⟨Z995,(R u101 Z2000 101),(R u121 Z2933 121),Z4122⟩,⟨(R u85 Z1168 85),(R u101 Z2304 101),Z3225,(R u85 Z1168 85)⟩⟩,⟨⟨(R u78 Z290 78),(R Z1525 u14 14),Z2588,Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z2830 u53 53),Z4017⟩,⟨Z1034,Z2045,(R u60 (R u57 Z2950 57) 60),Z4143⟩,⟨(R u32 Z1200 32),Z2358,Z3293,(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z414 1),Z1571,Z2643,Z3765⟩,⟨Z906,(R u37 Z1906 37),Z2875,Z4041⟩,⟨(R u85 Z1069 85),(R u57 Z2076 57),(R u57 Z3106 57),(R u85 Z1069 85)⟩,⟨(R u57 Z1248 57),Z2382,Z3351,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1339,Z2439,Z3493⟩,⟨(R u76 (R u75 Z600 75) 76),(R u36 Z1726 36),Z2767,Z3899⟩,⟨Z946,(R u37 Z1970 37),(R u57 Z2917 57),Z4088⟩,⟨(R u21 Z1130 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3182 u64 64) u190 190),(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1481 85),(R (R Z2511 u33 33) u53 53),Z3598⟩,⟨(R (R u78 Z723 78) u80 80),(R u36 Z1773 36),Z2802,(R Z3985 u91 91)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2017 36),(R u121 Z2937 121),(R Z4126 u107 107)⟩,⟨Z1182,Z2329,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1182⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1543 78),Z2592,Z3689⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),Z2839,(R Z4024 u107 107)⟩,⟨Z1040,Z2052,(R u57 Z2954 57),Z4149⟩,⟨Z1215,(R u78 Z2365 78),(R (R Z3313 u96 96) u124 124),Z1215⟩⟩,⟨⟨Z469,(R u32 Z1608 32),Z2674,Z3810⟩,⟨Z922,(R u37 Z1911 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4046⟩,⟨(R u21 Z1077 21),Z2117,(R u57 Z3118 57),(R u21 Z1077 21)⟩,⟨(R u121 Z1268 121),Z2388,Z3412,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1309 u28 28) u154 154),(R Z2406 u15 15),Z3420⟩,⟨(R u78 (R u76 Z496 76) 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2697 u100 100) u124 124),Z3820⟩,⟨Z927,(R u101 Z1936 101),Z2902,(R (R Z4055 u91 91) u107 107)⟩,⟨(R u21 Z1085 21),(R (R Z2141 u44 44) u170 170),(R u121 Z3143 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3503⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1732,(R Z2777 u53 53),Z3907⟩,⟨Z962,(R u101 Z1985 101),(R u57 Z2926 57),Z4102⟩,⟨(R u21 Z1144 21),(R (R (R Z2270 u100 100) u107 107) u124 124),Z3205,(R u21 Z1144 21)⟩⟩,⟨⟨(R u76 Z184 76),(R u32 Z1501 32),Z2551,Z3632⟩,⟨(R u79 Z766 79),(R (R (R Z1813 u67 67) u100 100) u107 107),Z2812,Z4000⟩,⟨Z1022,Z2025,(R u121 Z2942 121),Z4133⟩,⟨Z1192,Z2341,Z3258,Z1192⟩⟩,⟨⟨Z372,Z1553,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3747⟩,⟨Z896,(R u101 Z1892 101),Z2850,Z4030⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R Z2060 u100 100),(R u121 Z2979 121),Z4159⟩,⟨Z1227,(R u78 Z2370 78),Z3319,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1314 u28 28) u154 154),Z2416,Z3471⟩,⟨(R u76 Z500 76),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3825⟩,⟨Z932,(R u101 Z1941 101),Z2907,(R Z4060 u91 91)⟩,⟨(R u85 Z1108 85),Z2164,Z3167,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1449 21),(R Z2483 u80 80),Z3519⟩,⟨(R u78 Z707 78),Z1758,Z2792,Z3911⟩,⟨Z989,(R u101 Z1995 101),(R u121 Z2930 121),Z4117⟩,⟨(R u85 Z1159 85),(R u37 Z2284 37),Z3209,(R u85 Z1159 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u32 Z1513 32),(R (R Z2565 u52 52) u178 178),Z3644⟩,⟨(R u32 Z797 32),(R u36 Z1831 36),Z2823,Z4010⟩,⟨Z1030,(R u36 Z2030 36),(R u60 (R u57 Z2947 57) 60),Z4139⟩,⟨(R u32 Z1197 32),(R Z2353 u14 14),Z3262,(R u32 Z1197 32)⟩⟩,⟨⟨(R Z403 u80 80),(R u32 Z1560 32),Z2625,Z3755⟩,⟨Z901,(R u101 Z1898 101),Z2862,Z4037⟩,⟨(R u85 Z1064 85),(R u57 Z2067 57),(R u121 Z3036 121),Z4167⟩,⟨(R u57 Z1239 57),(R u78 Z2374 78),Z3325,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1336,(R u79 Z2428 79),Z3488⟩,⟨(R u78 Z504 78),(R u36 Z1723 36),Z2764,Z3870⟩,⟨Z943,(R u37 Z1960 37),Z2911,Z4082⟩,⟨(R u85 Z1112 85),Z2168,(R (R Z3179 u64 64) u190 190),(R u85 Z1112 85)⟩⟩,⟨⟨(R u36 Z148 36),(R u21 Z1462 21),(R Z2487 u80 80),Z3525⟩,⟨(R (R u78 Z719 78) u80 80),(R u36 Z1770 36),Z2796,Z3917⟩,⟨Z1001,Z2009,(R u121 Z2934 121),Z4123⟩,⟨(R u85 Z1170 85),(R u101 Z2311 101),Z3227,(R u85 Z1170 85)⟩⟩,⟨⟨(R u78 Z291 78),(R u78 Z1532 78),Z2589,Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z2832 u53 53),(R Z4018 u91 91)⟩,⟨Z1036,Z2046,(R u57 Z2951 57),Z4144⟩,⟨Z1201,(R u78 Z2359 78),Z3298,Z1201⟩⟩,⟨⟨(R u1 Z415 1),(R Z1579 u15 15),Z2644,Z3769⟩,⟨Z908,(R u37 Z1907 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4042⟩,⟨(R u85 Z1073 85),(R u57 Z2080 57),(R u57 Z3111 57),(R u85 Z1073 85)⟩,⟨(R u57 Z1251 57),Z2383,Z3352,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1340,Z2444,Z3495⟩,⟨(R u76 (R u75 Z601 75) 76),(R u36 Z1727 36),Z2768,Z3900⟩,⟨Z954,(R u37 Z1971 37),(R u57 Z2918 57),Z4090⟩,⟨(R u21 Z1131 21),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R (R Z3184 u64 64) u190 190),(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1487 85),(R u121 Z2516 121),Z3604⟩,⟨(R u79 (R u75 Z761 75) 79),(R u36 Z1774 36),Z2803,(R Z3986 u91 91)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2019,(R u121 Z2938 121),(R Z4128 u107 107)⟩,⟨(R u32 Z1187 32),Z2330,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 Z346 79),Z1544,Z2593,Z3690⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2840,Z4025⟩,⟨Z1041,Z2053,(R u57 Z2955 57),Z4150⟩,⟨Z1218,Z2366,(R (R Z3315 u96 96) u124 124),Z1218⟩⟩,⟨⟨Z479,(R u32 Z1609 32),Z2677,Z3811⟩,⟨Z923,(R u37 Z1913 37),Z2888,Z4048⟩,⟨(R u21 Z1078 21),Z2124,(R Z3129 u53 53),(R u21 Z1078 21)⟩,⟨(R (R Z1282 u73 73) u91 91),Z2390,Z3413,(R (R Z1282 u73 73) u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

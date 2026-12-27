import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2752866 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716168335525) (lf 1761367) (lf 2105593)) (node (lf 79791760533807327459983364) (lf 136351858458776) (lf 9298167940976811278492) (lf 3293521)) (node (lf 83417800140907063963435012) (lf 118211393167559) (lf 131407277777063) (lf 126454307012636)) (node (lf 981886983818403986) (lf 1695823) (lf 1007715) (lf 1925187))) (node (node (lf 1597587) (lf 1925307) (lf 6241869907) (lf 3178761)) (node (lf 6198790635083801870468) (lf 8389042205) (lf 14967070935) (lf 3285391)) (node (lf 117108525670533) (lf 44535120437257) (lf 15638241449) (lf 15033720928)) (node (lf 6308413454) (lf 53331750412361) (lf 1728691) (lf 117661971955796))) (node (node (lf 13221666949) (lf 16040452239) (lf 68725718605909) (lf 3309863)) (node (lf 5435957257) (lf 46734143692805) (lf 1153045214564941984) (lf 125353990062096)) (node (lf 5838659603) (lf 647245) (lf 2056427) (lf 123156577386536)) (node (lf 29139809902597) (lf 14027432081) (lf 2056315) (lf 126458870415456))) (node (node (lf 13355835527) (lf 101716973625493) (lf 139103053766869) (lf 3227973)) (node (lf 7748434236364146507923) (lf 125908377182341) (lf 55531914428452) (lf 126454038577176)) (node (lf 101715094462601) (lf 1053962173398220994) (lf 1958119) (lf 15772057652)) (node (lf 2751782919) (lf 14698569875) (lf 1153060609606910172) (lf 16912449643)))) (node (node (node (lf 286727) (lf 1044936279962468488) (lf 47834259308566) (lf 141304224751841)) (node (lf 110511187370119) (lf 1007675) (lf 53332690034775) (lf 3293533)) (node (lf 99516071190675) (lf 118210990497927) (lf 9076843046387410583718) (lf 138548935098396)) (node (lf 414347110381682700) (lf 6375989319) (lf 811059) (lf 16644595832))) (node (node (lf 2483101701) (lf 15906218125) (lf 6376087579) (lf 3178773)) (node (lf 112710479126669) (lf 565315) (lf 53332690051153) (lf 3219847)) (node (lf 7822122132367603810436) (lf 43985364615176) (lf 16712016073) (lf 15436374118)) (node (lf 123705863905425) (lf 53331750363153) (lf 16712130775) (lf 14227955796))) (node (node (lf 1543577607) (lf 335889) (lf 53332555767837) (lf 3244331)) (node (lf 936836693155233928) (lf 97926090784102505085681668) (lf 1859683) (lf 138548129792016)) (node (lf 118207768879251) (lf 745551) (lf 1639378441399517260) (lf 15771959336)) (node (lf 10773132748219717271556) (lf 15101206673) (lf 16980599003) (lf 138553498501216))) (node (node (lf 1122313) (lf 99517749035156) (lf 139103322218709) (lf 3211591)) (node (lf 46730922074131) (lf 8412670172895966150788) (lf 1062977070778040516) (lf 138548666662936)) (node (lf 828750302635278484) (lf 7315529805) (lf 1958063) (lf 13423370312)) (node (lf 6912532487) (lf 46734814781461) (lf 140754468831452) (lf 6912532487)))) (node (node (node (lf 1106053) (lf 876603) (lf 1108007568553951430) (lf 3187075)) (node (lf 110510650499205) (lf 16845856923) (lf 6510338127) (lf 3178861)) (node (lf 117110136283283) (lf 127008023044231) (lf 128108608659657) (lf 1335363)) (node (lf 121506840682645) (lf 14966989007) (lf 2023651) (lf 117661166649416))) (node (node (lf 4630814725) (lf 385039) (lf 14967070875) (lf 3293461)) (node (lf 918828892453707908) (lf 1614019) (lf 6510313552) (lf 92368640737296)) (node (lf 47830433718291) (lf 114912455614601) (lf 1925227) (lf 16912449571)) (node (lf 319523) (lf 14027448521) (lf 2039929) (lf 123159664394326))) (node (node (lf 2617434119) (lf 483379) (lf 68725718556749) (lf 3178801)) (node (lf 3422724115) (lf 125907840344261) (lf 8634112179769926238370) (lf 98966247473176)) (node (lf 1253401) (lf 1695949) (lf 16980484301) (lf 13087703092)) (node (lf 99517145063557) (lf 6107603027) (lf 16846119099) (lf 136354743648356))) (node (node (lf 22541666164741) (lf 409622) (lf 139103322218653) (lf 3162443)) (node (lf 29139004497941) (lf 56630687899719) (lf 1062977070777794724) (lf 98966515908636)) (node (lf 1269787) (lf 14027432133) (lf 16040960233) (lf 14362894422)) (node (lf 783718705347707014) (lf 46734747664404) (lf 1153058960071049406) (lf 783718705347707014)))) (node (node (node (lf 1204359) (lf 1433763) (lf 1108007568553853078) (lf 3260675)) (node (lf 92919001391241) (lf 8389091381) (lf 15101321435) (lf 3342701)) (node (lf 99516071190661) (lf 1646665) (lf 15638257833) (lf 14227767331)) (node (lf 990879889489035404) (lf 13893165199) (lf 2056403) (lf 13422649416))) (node (node (lf 13221568645) (lf 12819226791) (lf 1810525) (lf 3227941)) (node (lf 113809185431687) (lf 1613893) (lf 123709890896033) (lf 109960827043856)) (node (lf 1677910023) (lf 8560226109437932765320) (lf 1007723) (lf 13087604776)) (node (lf 1368227) (lf 14027432137) (lf 1153058410315186360) (lf 15772336214))) (node (node (lf 11208302727) (lf 12550824083) (lf 105181121517887267174711324) (lf 3326269)) (node (lf 10403111059) (lf 125907571875973) (lf 55531981545509) (lf 116558433779736)) (node (lf 1677885448) (lf 1695939) (lf 139104127590573) (lf 123157382692916)) (node (lf 6641602578041397330052) (lf 14698586323) (lf 8389501021) (lf 136354877866086))) (node (node (lf 40133852274697) (lf 136901614280873) (lf 139103053652125) (lf 3293515)) (node (lf 46732801155093) (lf 56630687883271) (lf 495452590436827174) (lf 116558702215196)) (node (lf 120409073885339) (lf 15906480325) (lf 130857723298000) (lf 15302418532)) (node (lf 22542605918217) (lf 120960574963860) (lf 1126035162746568894) (lf 22542605918217))))) (node (node (node (node (lf 286725) (lf 128105521160357) (lf 52232641372183) (lf 17249018081)) (node (lf 79791760605864921497911300) (lf 136351858360472) (lf 9298154428528259072156) (lf 3342673)) (node (lf 83418980840614172431630340) (lf 127007486189767) (lf 128108608413863) (lf 10469859356)) (node (lf 119859250946194) (lf 5436465223) (lf 1007699) (lf 1597547))) (node (node (lf 873787397950718084) (lf 1053944579064430754) (lf 8255152219) (lf 3326217)) (node (lf 7379454313395251101828) (lf 1423205655862738972) (lf 14967038159) (lf 3342703)) (node (lf 117110136348821) (lf 43985364631620) (lf 136904835899593) (lf 15301640227)) (node (lf 88521223381137) (lf 53331750412305) (lf 1126035161941164210) (lf 123159530176596))) (node (node (lf 13221798021) (lf 385065) (lf 51133398294557) (lf 3326247)) (node (lf 7674566190327676371080) (lf 55530236715013) (lf 9445746397716005126304) (lf 126453501706256)) (node (lf 188423) (lf 630851) (lf 1941613) (lf 125355600674856)) (node (lf 55528894308389) (lf 15101206729) (lf 8389615707) (lf 15033262176))) (node (node (lf 11208417415) (lf 101167217918116) (lf 121510733455517) (lf 3293509)) (node (lf 1220629) (lf 7822338331541218279556) (lf 59380406452260) (lf 10201423896)) (node (lf 101715631349897) (lf 1679437) (lf 16040911055) (lf 136351522422836)) (node (lf 6912548903) (lf 1744981) (lf 140754468946156) (lf 16913358972)))) (node (node (node (lf 548871) (lf 1044936279962452104) (lf 51682885550102) (lf 17249050849)) (node (lf 110512261111943) (lf 12819325107) (lf 6510338139) (lf 3318163)) (node (lf 117108257235091) (lf 127007083520135) (lf 9076870068535266164902) (lf 11275624488)) (node (lf 88521223397517) (lf 7449731143) (lf 679987) (lf 16912449603))) (node (node (lf 4630585349) (lf 129753983254668) (lf 14967087323) (lf 3195157)) (node (lf 112710479093893) (lf 581699) (lf 53332622934096) (lf 83572547584016)) (node (lf 1237015) (lf 114912455614661) (lf 16712016041) (lf 1335403)) (node (lf 88521156264080) (lf 12396576851988690042896) (lf 2023655) (lf 15772319828))) (node (node (lf 2617319431) (lf 167128854757392) (lf 68725987057741) (lf 3260715)) (node (lf 936836693155217544) (lf 97926681079912863791333380) (lf 6913040483) (lf 85772107743256)) (node (lf 118207768879239) (lf 876623) (lf 16980484325) (lf 136350717116456)) (node (lf 10773348921001831055364) (lf 8265082710607389065360) (lf 16980598971) (lf 126459138850916))) (node (node (lf 13745036271623) (lf 101167217803412) (lf 123709890928797) (lf 3227975)) (node (lf 46731190509587) (lf 1630279) (lf 1062977070778040484) (lf 10469269532)) (node (lf 828746454143238280) (lf 6241755205) (lf 16040714415) (lf 14227767363)) (node (lf 88859811084653856798556166) (lf 51132995510293) (lf 17248805055) (lf 88859811084653856798556166)))) (node (node (node (lf 1204357) (lf 1342130966965370914) (lf 999917328870719638) (lf 3195139)) (node (lf 92919001325701) (lf 483381) (lf 6376087639) (lf 3195245)) (node (lf 86321931657349) (lf 7896134315035445444742) (lf 128108608659625) (lf 1597603)) (node (lf 720662262378037388) (lf 16040730831) (lf 2023635) (lf 123158724870216))) (node (node (lf 9463472261) (lf 909359) (lf 14698569883) (lf 3326229)) (node (lf 1171471) (lf 1630403) (lf 123710025212065) (lf 98965710602256)) (node (lf 1677910023) (lf 128106595131529) (lf 893035) (lf 16912769148)) (node (lf 417827) (lf 15101206735) (lf 136905775456441) (lf 125358687682646))) (node (node (lf 4764917767) (lf 417811) (lf 51132995575837) (lf 3211569)) (node (lf 5570207763) (lf 112713432342661) (lf 1876069) (lf 10201096216)) (node (lf 1677901844) (lf 1679555) (lf 16980484269) (lf 109963242962996)) (node (lf 125906229469349) (lf 5704933395) (lf 2072701) (lf 138553766936676))) (node (node (lf 40133852209157) (lf 3355754518) (lf 139103053717709) (lf 3195211)) (node (lf 46731190542357) (lf 47833655336967) (lf 1892455) (lf 10469531676)) (node (lf 10404369013426366930962) (lf 14832771277) (lf 16040927441) (lf 15033172035)) (node (lf 8486285992611741450374) (lf 414377900465750036) (lf 1153058960070918334) (lf 8486285992611741450374)))) (node (node (node (lf 1335431) (lf 1532079) (lf 9076798001593970114710) (lf 3293443)) (node (lf 110511187435657) (lf 434205) (lf 123710025162959) (lf 3162479)) (node (lf 117108257235077) (lf 44535120453701) (lf 128108608430249) (lf 14228414548)) (node (lf 1745010702) (lf 16040845519) (lf 2056371) (lf 15772221512))) (node (node (lf 11074117765) (lf 11745419407) (lf 53332555817045) (lf 3309861)) (node (lf 113261375774854) (lf 46734412161093) (lf 141302345474209) (lf 116557896908816)) (node (lf 47830433718279) (lf 1044945627757707400) (lf 1941739) (lf 109962437656616)) (node (lf 1466531) (lf 114912724066449) (lf 140754200477880) (lf 136353804124246))) (node (node (lf 13355786375) (lf 1482805) (lf 123709890978005) (lf 3350935)) (node (lf 12013723795) (lf 125908377247941) (lf 59930162274341) (lf 117657945423896)) (node (lf 88520954929301) (lf 1794255) (lf 9298226494919463764140) (lf 125356405981236)) (node (lf 8412490009117514285188) (lf 14295916691) (lf 68727664902236) (lf 138553901154406))) (node (node (lf 40134926016521) (lf 136901614280857) (lf 9298167940976811344076) (lf 3342667)) (node (lf 46731190509573) (lf 98530627489893313900199942) (lf 56631426072614) (lf 117658213859356)) (node (lf 102265051635858) (lf 13758931085) (lf 140753462198480) (lf 15435874371)) (node (lf 2751782921) (lf 117112082825364) (lf 17249050873) (lf 2751782921))))) (node (node (node (node (lf 548869) (lf 1044928033423917192) (lf 51682885648454) (lf 2105569)) (node (lf 84122371432583) (lf 1531963) (lf 9298167940976408625308) (lf 3244381)) (node (lf 83418980840616371454885892) (lf 113812943986823) (lf 9076870068535266394310) (lf 15771861020)) (node (lf 1286173) (lf 6376005711) (lf 1007667) (lf 1925315))) (node (node (lf 1089541) (lf 11611185293) (lf 6376087635) (lf 3293453)) (node (lf 1207006482650996740) (lf 12819316910) (lf 1008928926708973774) (lf 3252619)) (node (lf 117110136283269) (lf 40136872591368) (lf 136904835899561) (lf 15302156388)) (node (lf 123705863938201) (lf 53331750395977) (lf 2040055) (lf 125358553464916))) (node (node (lf 1105927) (lf 3154452497) (lf 53332555767885) (lf 3162411)) (node (lf 936828446616682632) (lf 55531042086981) (lf 1153045214564843680) (lf 15771762704)) (node (lf 712727) (lf 876621) (lf 68726792429645) (lf 126455112319016)) (node (lf 55528088969221) (lf 123709085524113) (lf 8389615675) (lf 15772418144))) (node (node (lf 13355901063) (lf 101167217918100) (lf 139103053766813) (lf 3342661)) (node (lf 15944596496403) (lf 8412634141899923931268) (lf 130307766132933) (lf 15771828248)) (node (lf 6789122479188201341064) (lf 5436448837) (lf 16040911023) (lf 138550545711156)) (node (lf 56627600613383) (lf 51132995625029) (lf 140754468946140) (lf 138555109113976)))) (node (node (node (lf 548883) (lf 483375) (lf 122609976533143) (lf 17249018081)) (node (lf 84122371432581) (lf 12819325083) (lf 53332690001999) (lf 3228003)) (node (lf 99516339626131) (lf 127008023109831) (lf 9076870067985174806694) (lf 12080930868)) (node (lf 121506840682651) (lf 7449862223) (lf 67076786634802) (lf 16913031292))) (node (node (lf 2483200005) (lf 1433647) (lf 16846135515) (lf 3227925)) (node (lf 112711552966797) (lf 680003) (lf 6510329948) (lf 85771570872336)) (node (lf 1677910035) (lf 128106595147973) (lf 15638012073) (lf 1925283)) (node (lf 123156108116112) (lf 12396644407632502292496) (lf 2023639) (lf 136353669906516))) (node (node (lf 4764803079) (lf 1466419) (lf 53332555702301) (lf 3309867)) (node (lf 1204243) (lf 97926681115943859833552900) (lf 106993846205060452603936802) (lf 10939990040)) (node (lf 83573018345606) (lf 745539) (lf 15906676941) (lf 138549740404776)) (node (lf 10773348927598900822020) (lf 1728595) (lf 2056411) (lf 15301697636))) (node (node (lf 22541666164743) (lf 3422871575) (lf 139103322218701) (lf 3293511)) (node (lf 46732801122323) (lf 47834058006599) (lf 1044961022799544484) (lf 10940022812)) (node (lf 828750302635278472) (lf 7315497029) (lf 16040911055) (lf 14228676692)) (node (lf 127005338443943) (lf 50583239802948) (lf 16040845503) (lf 127005338443943)))) (node (node (node (lf 1335429) (lf 1433773) (lf 1108007568553951382) (lf 3227907)) (node (lf 110511187370117) (lf 483357) (lf 6376054863) (lf 3244397)) (node (lf 99516339658901) (lf 8486430125394151096454) (lf 16712016103) (lf 13422362659)) (node (lf 990879889489084564) (lf 14966972615) (lf 2023603) (lf 125357748158536))) (node (node (lf 10000343173) (lf 3154436111) (lf 16846119067) (lf 3293467)) (node (lf 1140973575) (lf 1728707) (lf 141302345490593) (lf 9664225296)) (node (lf 204823) (lf 1044949476249747652) (lf 909419) (lf 98967321215016)) (node (lf 811043) (lf 14027448465) (lf 141303956185273) (lf 126458199326806))) (node (node (lf 4765048839) (lf 12550840499) (lf 68725718556701) (lf 3244337)) (node (lf 10134659219) (lf 125908377215173) (lf 59930162520133) (lf 13087473688)) (node (lf 13745371906056) (lf 1794253) (lf 15906480301) (lf 116560312827956)) (node (lf 125906229502117) (lf 5839151123) (lf 68727732019293) (lf 15435915366))) (node (node (lf 40134925950981) (lf 311318) (lf 121510330736797) (lf 3244363)) (node (lf 29138736029701) (lf 56629748359175) (lf 60480052543558) (lf 13087506460)) (node (lf 102814874558611) (lf 15906513101) (lf 1153052362330144976) (lf 15033983072)) (node (lf 1384489) (lf 50583239688212) (lf 1153058959534047422) (lf 1384489)))) (node (node (node (lf 1597575) (lf 1925295) (lf 1794139) (lf 3326211)) (node (lf 110512261177481) (lf 1024053) (lf 15101321431) (lf 3211631)) (node (lf 117110136316053) (lf 40136939708425) (lf 16712016101) (lf 14362001443)) (node (lf 6308446230) (lf 14966972559) (lf 1859795) (lf 136352864600136))) (node (node (lf 13221601413) (lf 16040452263) (lf 68725987057755) (lf 3326245)) (node (lf 1140973577) (lf 55530505183301) (lf 1153045214564942032) (lf 117657408552976)) (node (lf 5838675991) (lf 1044949476249747592) (lf 1958123) (lf 116559507521576)) (node (lf 1859747) (lf 15101206733) (lf 136905708339384) (lf 138552827412566))) (node (node (lf 10134610055) (lf 3557072917) (lf 139103322218715) (lf 3178821)) (node (lf 12013756563) (lf 117111747289221) (lf 59380406698052) (lf 123155503644696)) (node (lf 84122774184073) (lf 1925327) (lf 1957999) (lf 126455917625396)) (node (lf 1368103) (lf 14698602707) (lf 139105067180253) (lf 16643981419))) (node (node (lf 40134926082057) (lf 136901614182553) (lf 8265136760400524181660) (lf 3178833)) (node (lf 46732801187861) (lf 98531217785703672605851654) (lf 60480052314150) (lf 123155772080156)) (node (lf 119857237680274) (lf 15906611405) (lf 140753462165712) (lf 15436636262)) (node (lf 2751766537) (lf 990909030104334484) (lf 2105597) (lf 2751766537))))) (node (node (node (node (lf 155655) (lf 8560118005452542083208) (lf 51682885648406) (lf 17249050873)) (node (lf 92919001325703) (lf 483379) (lf 1826911) (lf 3277149)) (node (lf 86321931657363) (lf 127008023060679) (lf 9076870068535266394278) (lf 136349911810076)) (node (lf 6241361941) (lf 7449747535) (lf 811091) (lf 16643981379))) (node (node (lf 1409359877) (lf 15906218149) (lf 8255168603) (lf 3211535)) (node (lf 86321394720901) (lf 1597507) (lf 1843297) (lf 3187075)) (node (lf 6641530511650192507012) (lf 43985364631560) (lf 128108474212521) (lf 15435874339)) (node (lf 123705863938193) (lf 53331750395921) (lf 16712130791) (lf 126458065109076))) (node (node (lf 1006706695) (lf 385041) (lf 68725987057749) (lf 3195179)) (node (lf 936836693155233932) (lf 55531042021381) (lf 1153045214430625952) (lf 136349106503696)) (node (lf 5838659591) (lf 647235) (lf 1639370194860933196) (lf 11275165736)) (node (lf 55528894275589) (lf 14027399313) (lf 2072827) (lf 136354475212896))) (node (node (lf 13356032135) (lf 828761849185206420) (lf 123709890928845) (lf 3162439)) (node (lf 29138736029715) (lf 8412670170696942895236) (lf 128108474179749) (lf 136349643374616)) (node (lf 720660063086346376) (lf 6241787981) (lf 1958095) (lf 13422362691)) (node (lf 6912598055) (lf 51132995624981) (lf 139105000063196) (lf 6912598055)))) (node (node (node (lf 9518817198302440767492) (lf 876591) (lf 135804653068439) (lf 3162371)) (node (lf 92918464454789) (lf 12550824091) (lf 6510338135) (lf 3309923)) (node (lf 117108525670547) (lf 118211393151111) (lf 15638257893) (lf 548899)) (node (lf 121506572230797) (lf 14027448519) (lf 2056439) (lf 116561655005256))) (node (node (lf 4630683653) (lf 385063) (lf 14832853147) (lf 3277077)) (node (lf 918828891648401540) (lf 811075) (lf 6510329936) (lf 10939924496)) (node (lf 1677910035) (lf 110514274869385) (lf 9150634525732254580904) (lf 16644333688)) (node (lf 303139) (lf 123709085573321) (lf 16577781975) (lf 138552693194836))) (node (node (lf 1543626759) (lf 434227) (lf 68725987057693) (lf 3326251)) (node (lf 1543675923) (lf 117111747322053) (lf 15504023779) (lf 92369177608216)) (node (lf 117657878806662) (lf 12175328519692063703106) (lf 15906676909) (lf 12080144436)) (node (lf 99517413531813) (lf 5839167571) (lf 2056379) (lf 15772450916))) (node (node (lf 40133852209159) (lf 409638) (lf 123709890863261) (lf 3342663)) (node (lf 15944596496389) (lf 56630151028807) (lf 1062975421309026468) (lf 92369446043676)) (node (lf 828750302635262088) (lf 7315628109) (lf 16040911023) (lf 14362001475)) (node (lf 127004935774343) (lf 50583239802900) (lf 1153058960071049438) (lf 127004935774343)))) (node (node (node (lf 1597573) (lf 1532077) (lf 1108003719927611542) (lf 3252619)) (node (lf 110512261111941) (lf 1024059) (lf 123710025195735) (lf 3309933)) (node (lf 117108525703317) (lf 8486466157489704943750) (lf 15638257865) (lf 13423108168)) (node (lf 990878240020267148) (lf 16040714439) (lf 2056419) (lf 126457259802696))) (node (node (lf 11074084997) (lf 7449468967) (lf 9224371956933029675162) (lf 3178789)) (node (lf 9961593105863934074886) (lf 1859779) (lf 141302345474257) (lf 13087408144)) (node (lf 5838675991) (lf 936859236700815496) (lf 876643) (lf 11274838056)) (node (lf 1351843) (lf 123709085556937) (lf 140754200477928) (lf 14362173526))) (node (node (lf 10134560903) (lf 12148170899) (lf 105181121531399715726917660) (lf 3277117)) (node (lf 10403094675) (lf 117111478853765) (lf 59930162520101) (lf 109961363914776)) (node (lf 1677901832) (lf 1925325) (lf 139104127590605) (lf 117659824472116)) (node (lf 125906229436549) (lf 14430150867) (lf 8389615709) (lf 15772467302))) (node (node (lf 22541666230281) (lf 101716973658265) (lf 139103053717661) (lf 3260747)) (node (lf 46730922074117) (lf 56630687948871) (lf 60480052543526) (lf 109961632350236)) (node (lf 120407060603027) (lf 14832738501) (lf 140753462198504) (lf 15301640259)) (node (lf 2751782949) (lf 120960574963908) (lf 1153056760510791870) (lf 2751782949)))) (node (node (node (lf 1335443) (lf 1532067) (lf 6376104027) (lf 3350935)) (node (lf 110512261243017) (lf 1024029) (lf 15101321423) (lf 3244399)) (node (lf 99516339626117) (lf 44535120453641) (lf 15638241481) (lf 14362632278)) (node (lf 6308446222) (lf 1712209) (lf 1859763) (lf 138551887888456))) (node (node (lf 11074183301) (lf 16040583343) (lf 53332555816989) (lf 3211559)) (node (lf 5435957263) (lf 55531042054213) (lf 1013431976714698912) (lf 123154966773776)) (node (lf 188435) (lf 1044949476249731208) (lf 1925347) (lf 117659019165736)) (node (lf 1351717) (lf 123709085556881) (lf 140754200363192) (lf 125359358771296))) (node (node (lf 11208351879) (lf 29140413874196) (lf 123709890977949) (lf 3195205)) (node (lf 14161240211) (lf 125907840311429) (lf 59380406698020) (lf 125354526933016)) (node (lf 101715631349911) (lf 1794243) (lf 1648378493627121710) (lf 12080472116)) (node (lf 3154452519) (lf 14430134419) (lf 141304224653533) (lf 16644923512))) (node (node (lf 79790579942186610048679940) (lf 101716906541208) (lf 9298167940976811344028) (lf 3211601)) (node (lf 46732801122309) (lf 98531217821735768159698950) (lf 131407277777095) (lf 125354795368476)) (node (lf 119859250954395) (lf 15906480269) (lf 140753327947984) (lf 876611)) (node (lf 22542538801160) (lf 120960574849172) (lf 17249050849) (lf 22542538801160))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9aa3f3c0f902a5 0x1fae08f87e983a2 0xfb23f6c3cf080d 0x2ba3f7c5db0b06) (w 0x123c20547f186f6 0x16b425184108fe7 0x13ec2c482728feb 0x1fe6178840a8fef)) (q (w 0x17ba3fdc13d02a5 0xb923fec5930b32 0xfdc1fc854b0082 0x1ffe1ec85c90bc2) (w 0x101a400c07902ad 0x16641fc48038b16 0x9c2403c5e1100b 0x202e0a28809849e))) (q (q (w 0xfba406c5c70bc1 0x16b420a480f879e 0x204e0a284089023 0x104e20985930831) (w 0xfea20cc49b0602 0x1fca40ac12505ae 0x17ec40647f3826e 0x206626584f4902f)) (q (w 0x203240dc11d07f1 0xf0c25e481d8a96 0x20862e385e4903f 0x208e13b827b0e95) (w 0x1382412c5fb0b6d 0x152c27448278b0e 0x20ae29384e89053 0xfda416c307082d)))) (q (q (q (w 0x9f43b1482f859e 0x178a411c8230e6a 0x1f3c11148318b8e 0x20ce0db81cf03a6) (w 0x127441ac3090825 0x20e62ff8820906f 0x1be241dc5290b7d 0xffa41ec6f1023a)) (q (w 0xf0c263483f859e 0x210e127825e9083 0x21163b1811d0f59 0xd3c326868b0cf1) (w 0x16a42dd48478426 0x212e12b82649093 0xc24011484d8222 0x84c30f864e909f))) (q (q (w 0x21461eb83f88c9f 0x214e39f82770ead 0x20f408a81170ea9 0x215623b83f8907b) (w 0x215e19d83710679 0x1e2639787890045 0x11e442cc5510bd1 0x11d408783fe90b7)) (q (w 0x17ec2dc485d859e 0x9e42dc485f8b4a 0x213e159884e90c3 0x17a225ac4b50bc9) (w 0xf3c1f848638a86 0x219e24b883490cb 0x12f2434c5c9086d 0x162c1f8486b88da))))) (q (q (q (q (w 0x1936326821290db 0x20e2437c5a50b75 0x11c42f2487188d2 0x10ac1bb836090e7) (w 0x21d626284c7072a 0x5de1f08177086d 0x5ba43bc5530afd 0x10b42d14879822a)) (q (w 0x21f623a883e90f7 0xcfa43fc09b02cd 0x1b2a440c39f00d2 0x9ec3aa4883853e) (w 0xb5427648858db2 0x17462e885a2910f 0xb3c444c3b9067d 0x223630085b69117))) (q (q (w 0x17ba281c5030b4e 0x1a9430a488f8b8e 0x224e00786491123 0x19d244ac2eb0645) (w 0x22461a7800f1122 0x19d2018c03103fd 0x162413748978d4a 0x226e127826e9133)) (q (w 0x138211dc23b0175 0x187c30e489d8386 0x187e12b80e08c3b 0x227e1f6858709b9) (w 0x7c2450c5430bb5 0x229603388a38372 0x168a425c10d1095 0x111c25648a78b92)))) (q (q (q (w 0x88a455c4871153 0x4dc0ab48ad8b9e 0xc9a458c07d115f 0x4ac0ab48b380fa) (w 0x22de15f83ec916b 0x12c245cc0f30de1 0x185400748bb873e 0xafc1fa46158c2e)) (q (w 0x22f603e81588c2f 0x1fba45fc07d0649 0x13ac27685430572 0x176c2c282729183) (w 0x231609582749187 0x1d6a463c3dd0ba1 0x1a8a464c753057e 0x150c2bc48cb8c9e))) (q (q (w 0x233e0958152919b 0x992468c36d0bb5 0x3e442148d381c6 0x224e449821291ab) (w 0x84a46bc3a90961 0x160c2ed46498c92 0x16142ed48d987de 0x23762c084dc91b7)) (q (w 0x9a233ac675069d 0x23862f288df8b36 0x562471c2170549 0x152c27548e580d2) (w 0x23a607c825e91cf 0x22e2475c1350fcd 0x1e435848b981f2 0x4d413a48ed80fa)))))) (q (q (q (q (q (w 0x23c607983f491df 0x3a479c44507d9 0xfba307c6110c1e 0x23d638486118892) (w 0x12b247bc13d0811 0xf3c47b48f98892 0x22b62a088ac91f7 0x55a47ec4870959)) (q (w 0x38c0a948ff8272 0x240e2e385f09203 0x9ca482c3cf0811 0x162c1394907849e) (w 0xb8427649098812 0x24362c584089217 0x2422487c0f502b1 0x121c4084909827a))) (q (q (w 0x244e03e81569223 0x56248ac2e107fd 0x264064491781e2 0x246e1eb84149233) (w 0x16f248ec09f02dd 0x51420545bd84f6 0x13b41bc84ea8817 0x24861c784be923f)) (q (w 0xfea491c0f30ff5 0x162426f492587ae 0x1154407492784be 0x15f41ba85769253) (w 0x24b61e183369257 0x1042497c49b0821 0x105a498c3dd092e 0x14042bf493387be)))) (q (q (q (w 0xae427745018af6 0x197e354865e926b 0x76c13149378cfe 0x1e6a10bc21704aa) (w 0x150c2f149398a52 0x24f61d984c49277 0x24fe1d9849b0989 0x25060b6803502d1)) (q (w 0x9924a1c11504d5 0x38c2f289458b36 0x251e1f683f10872 0x7c611c806303e1) (w 0x10224a4c54b0bc5 0x4741fd494b85e2 0x253e2cf8266929b 0x25324a8c5af0a19))) (q (q (w 0xdfc058495387ae 0x187630e800e86ff 0x104a4aac5ab0a0d 0x12742094957892e) (w 0x256e26584f692b3 0x53a4aec49d1021 0x5ba0a7c0130022 0x132c27d495f8976)) (q (w 0xfe24b1c2f112c3 0x133c282496588d2 0x25a601c83fa92cf 0x17dc2f985691159) (w 0x1f6c14f870092d7 0x25be14f86f692db 0x225c33049718f3e 0x25ce1658897869e))))) (q (q (q (q (w 0x17d62fa858f0bed 0x17de3cf82bf0fa5 0x25d601d822503b5 0x8ea3f8c03d0fe1) (w 0x6e40f8405f80be 0x8ee0db897483e3 0xc5218bc2b3062d 0xadc26843158566)) (q (w 0xc4e159831289a3 0xb8a174c2b105d1 0xac417242e38562 0xb9e15882e685cb) (w 0x156a0f9c1b903e5 0x6dc0ed455b8a76 0x7660db81d883b7 0x20ea4bac5a90b6d))) (q (q (w 0x14cc2a449778c1a 0x151e29985468a93 0xb320f5c1b103d5 0xaa416542cd8552) (w 0xbee15582fa8597 0xbf217fc2ab05fd 0x6bc0e442fd8556 0x157e29a855e8393)) (q (w 0x1332164c2a90591 0x6bc0e544cd8a6e 0x7360d781cc8397 0x21d24bcc14504e9) (w 0x87c10b48758562 0x1ffe1af87fe842f 0x3a30dc61b001d 0x186400746138c26)))) (q (q (q (w 0x18663228212801f 0x84a322c6470425 0x19c41a742138c96 0x192e339834e8c8f) (w 0xd3a338c677069d 0x19ec1a746738cf2 0x19de34684cc869f 0x199a266c68f0999)) (q (w 0x1a9c34d46678d4e 0x186635386188cf3 0x18aa323c6a70c8d 0x1aa4349462b8d52) (w 0x184e35486128cf7 0x192a322c6a90c89 0x1a94316464b8d52 0x18e635286388c5b))) (q (q (w 0x19aa330c6a50cc1 0x1a9433b466b8d4a 0x3e350800e8cef 0x19c2109c6a10425) (w 0x1a2c31246718d42 0x18c634586308c4b 0x198a31ac68b0c69 0x1a2c33646638d16)) (q (w 0x1a0634586808cdb 0x186a344c68b0d11 0x1a2c339461b8d16 0x18f632d863c8ce7) (w 0x188a321c65b0c85 0x196c31946238cb6 0x196632d86588c67 0x8a32dc7850045))))))) (q (q (q (q (q (q (w 0xad4011435986b2 0xac61588022856b 0x8a345c7830045 0xacc01142a7854e) (w 0xade15b80228567 0x8a1a9c3530045 0x1ce4011435f86be 0x1a3e3bc80228d1b)) (q (w 0x8a349c7690045 0x1e34011469b8eda 0x1a963b880228d43 0x8a353c77d0045) (w 0x1dd401146a98daa 0x1ce63a880228dab 0x8a35bc6b70045 0x841b040238dea))) (q (q (w 0x1bd638983608043 0xd8200bc01706c1 0x1cb437a401d803a 0x196e396865a86c3) (w 0x1a2a268c1bd09a1 0x1c44153468b8e56 0xade0de82b6854f 0x19da266c1b50999)) (q (w 0x1c2c3464677836a 0x1a3e392868e8d1b 0x1a6a349c7170d25 0x1ccc350469b8e36) (w 0x1a9638f86a48d43 0x1aa2353c7290d4d 0x1c8436a46a98d9a 0x1bd638687388dab)))) (q (q (q (w 0x8a357c6af0d6d 0xd543ff40238dda 0x1c4e0e189268d6f 0x1cb600e80170569) (w 0x1ce61ed87fd0ace 0x138a3a8c54309dd 0x127c39647698386 0xf6429d85510e72)) (q (w 0x11a41fc880707b6 0xf6c16b82b48e5b 0x1ce623483f907fe 0x1db614d829d0e11) (w 0x1dc628f82d5067d 0x843c447758786 0x1de63ef8017003a 0x9aa3bec14504e1))) (q (q (w 0xef42ba478383a6 0x127c00e47858a9a 0x95c133478d8932 0xcf23ffc1d30fbf) (w 0x211a493c3c30a5a 0x137c270853306da 0x1d4c178875c92f7 0x17cc11f82a492fb)) (q (w 0x19ca4bfc5c7111e 0x1bc24c0c4950926 0x261614e8983853e 0x261e24f83b30979) (w 0x12b24c4c3db0561 0xae41fe498b8872 0x263e1268270931b 0x9544c8c03f04c5))))) (q (q (q (q (w 0xf444484217842e 0x1124478499387a6 0x2656079815891e3 0x161c13581bf09c1) (w 0x265e1fa83ed01c6 0x76a4ccc5c70be5 0x98c132803f044e 0x266e2f485e50b36)) (q (w 0x85e12a821704c9 0x105a4cec12f0c29 0x7ec13a499f8b32 0x78c4ad49a182aa) (w 0x269624584ac9347 0x1432449c2511125 0x4e430e49a7860e 0x5640ab80f701d2))) (q (q (w 0x4bc07481529353 0x1c4036861c9357 0x9c24d4c9ab1352 0x26be09789ad84a6) (w 0xfb24d8c0e307e1 0x16b44cc49b38876 0x26de21c8862936b 0x54a4dcc43b1349)) (q (w 0x12843bc412d825a 0x26f62c582709377 0x9a24dfc13502a5 0x172c2f249c1837e) (w 0xa8c10986569387 0x195e007862e8427 0xb224e2c37b0161 0x271e26e84df038a)))) (q (q (q (w 0x132c4e4c1e309f5 0x44409282a69397 0x273e09183f8939b 0x1fd24e8c37d0bc9) (w 0x11cc41749d38602 0x275e09283f893ab 0x32a4ecc0e50c35 0x4ac20a49db814e)) (q (w 0x1f415f832893bb 0x27860f0827293bf 0x9c407b81e11125 0x26864d789a104ea) (w 0x278e05380910195 0x23fa4f2c43907dd 0x137c39149e780da 0x26724f4c1af036a))) (q (q (w 0x2774139499d8272 0x27761eb81b10366 0x12c24f5c13504e1 0x38c1fc49ed888e) (w 0x27c629c85da93df 0x17e24f9c2510b19 0x38c1fd49f58b5a 0xab415483ec93ef)) (q (w 0x6c4028860e93f3 0x3a426d815703fe 0xfbc1f6807701ee 0x191c34083d10756) (w 0xe142a486910d2e 0x27e425884ad06d2 0x4cc44849fb8a66 0x27f607181589123)))))) (q (q (q (q (q (w 0xeaa341c9a90d05 0x9aa341c6830492 0x1440ff49a98506 0x15224ffc06d02ae) (w 0xda4500c6470d22 0xf4445b4a038a66 0xe144fc8a0313f6 0x1a0a4fdc4b1095a)) (q (w 0x12c42568385058a 0x227c15f89f913d2 0x1c40ff468393f6 0x28062998a0093f7) (w 0x1942501c1bf03fd 0xbc2714a058c32 0x2826323867c940f 0xabc4e34a0b8756))) (q (q (w 0xeac33f865f0c96 0x16240fb826e941b 0x1042507c4dd09c6 0x1992508c5af060e) (w 0xaa401782c90c3a 0x283429b89c69427 0x19fc32f867b0a92 0x17f44474a0d8756)) (q (w 0x9ca50bc561142b 0x56250cc15703f6 0x1c42718a1b805e 0x4bc09c8613038a) (w 0x27a44e385891432 0xd3432f867b0a92 0x28361d58a0d0cfe 0x287615582a9117d)))) (q (q (q (w 0x26d250fc53709bd 0xda450749b58bfa 0x55a507ca0d06ca 0x288e03e8a21826a) (w 0xe143418249141e 0x13ea341c4b1095a 0x8bc13a4a0f8b12 0x289e0e281fe944b)) (q (w 0x7fa4f8c53313e1 0x227a514c1b1035e 0x211a515c545058a 0x12c41c289f11372) (w 0x15e2516c29713f2 0x13e439385610a2e 0x199c33c82fb0abe 0x1f41d587150cfa))) (q (q (w 0x6d44f48a290a86 0x90c51681b10012 0x28ac2588385073e 0x268c17f40098492) (w 0x13e600082c3117e 0x15141b288dd0bb5 0xa7c27c81048cf3 0x1f40ac8157019e)) (q (w 0x1a0435183ab0abe 0x193432786310cda 0x12c433c838513e2 0x24dc1d544f9852e) (w 0x28a4270807d0592 0x13e400181af036a 0x19e41c2825b0486 0x195c08240038962))))) (q (q (q (q (w 0x2412480028caf 0x13ea001c4ad0d06 0x8bc4ad467d80a6 0x3dc0ac46838466) (w 0x132c26f48dd80e2 0xfd41628992926f 0x13d2514c9f907de 0xb221c6c389071a)) (q (w 0x195c332815900fa 0x1c450d4a2d8c3a 0x55c067861c9437 0x28be0fe81c502b2) (w 0x195233ec0510cf9 0x15842be46558c2a 0x28ce26584dc9463 0x27ea503c1c5140d))) (q (q (w 0x1a4434c860f145e 0x28be1b78a0093f7 0xdbc2714a3589be 0x39422c4a3786d6) (w 0x18543438a3981d2 0x137251dc6750ce2 0x1a624e3c9c707d6 0x28f629985490c9e)) (q (w 0x28fe21d843f0209 0x1872520c3eb1425 0x107c1a78a3b025a 0x29161b784dc9487) (w 0xd3c222844d0cad 0x1874007862f147e 0x55c0ac812f0272 0x19843428458801f)))) (q (q (q (w 0xfac52082c901ca 0x1f452084e081cb 0x55c0a9858904a6 0x18be51b89ff1432) (w 0x145c342c3070a09 0x132c33e4a418ac2 0x192c29b89c6948f 0x197c33d8a3f0a92)) (q (w 0x18ae1d5867f0c56 0x28d24e3c3d707f9 0x28dc20f8a430a6e 0xb242a484e2946b) (w 0x3a433f865f0cf6 0x28d4257862b0756 0x1f40a98a3713fe 0x28e2315c15700e2))) (q (q (w 0x152434b89fb0d12 0x18ac1a480e509c6 0x54c03e807103f6 0x39651b89ff02ae) (w 0x562315c1fd1441 0xa540fd8a2d07d6 0x162429b864d04de 0x1a642a484e309be)) (q (w 0x28dc121861d0c36 0x12bc45f8a0c8cbf 0x11641a4841f05fe 0x1a4434b86670d12) (w 0x138c0f180ef0a92 0x237450d81ff02b2 0x394097865f00e2 0x96c31589ff146e)))))))) (q (q (q (q (q (q (q (w 0x218a072c2490006 0x1cc44f483498bfa 0x1e2c1a484dc88b3 0x116407282a9055e) (w 0x287a072c0030872 0x4e432b43498a66 0xf5c4e74459819e 0x197e3b586f30c57)) (q (w 0x199e1eb81231319 0x6d438c86eb09c2 0x135c2c641af835e 0x11640ac41b58baa) (w 0x96c0fe81c502ae 0x111c227865f035e 0x33c32b44d78872 0x19ee02182b08bab))) (q (q (w 0x2262344c5d909c5 0x28b40ac84e103f6 0x1a22375c12f0baa 0x27fc31786eb1436) (w 0x197c0d7844b04b6 0x135c21c8447089e 0x54a001c00301ca 0x76a072c3d713de)) (q (w 0x4d407244d78aa6 0x9a232fc4390c5f 0xf9c2c646eb81c6 0x7ec0f18159099a) (w 0x1934128826f0512 0x26ac4f3861b0486 0x1f3432f87a511ba 0x133600187770e46)))) (q (q (q (w 0x7fa32fc91b0f49 0x26360f18731805a 0x16bc03887cb02b2 0x4ac097865f0c36) (w 0x197e4f387770e46 0x55c12980710c35 0x1f34326865f1432 0x197e4f387770e46)) (q (w 0x197c12881351431 0x4d44d0465f8486 0x90c25684870cbe 0x197e3bb87230f9a) (w 0x5c010801d0d1d 0x27a62a385da9343 0xe00184cd0cbd 0x1792266c5610bf1))) (q (q (w 0x142a32fc5c70bfa 0xff24f7c5ad0ac2 0x19ea4fdc3d70246 0xda444f467b836e) (w 0x17042fc49ff86ca 0x14cc29b84dc941b 0xfec1bb84809433 0x287e2b3888e9437)) (q (w 0xaca516c5531061 0xda43f74a358042 0x1a5c2a3436986ca 0x289c30947ef8ce6) (w 0xbfc286866903ba 0x184e17584f30ac2 0x132c27081bf1351 0x14c1c186130f6a))))) (q (q (q (q (w 0x164c2ce83250652 0x7d41ff83f90572 0x33c071876f0e3a 0x264c00783ec8c27) (w 0xe841d2832500a6 0x55c46e89df057e 0x184c3d0400f80fa 0x1f40ab8159001e)) (q (w 0x1c7412d81510f22 0xc3d987b70ede 0x197414b86188c27 0x1c40fe84e30592) (w 0x281c22c4a278486 0x150c513815702b2 0x96c28b85610af2 0xc643db876f0e3a))) (q (q (w 0x92435e83c707c6 0x284c0e284e088b3 0x56433e80cf0baa 0x225a513c4cb02ae) (w 0x25844ad82c90716 0x1c40fe81fb09c2 0x11643da84cb144e 0x1edc3b7871d04b6)) (q (w 0x112c21e83e30632 0x197c3de4071889e 0x157a038c07108b3 0xbec335869f0486) (w 0x78c4d189610716 0x1a7e2d587b513ce 0x12b4124824309f1 0x1c432f87bd09f3)))) (q (q (q (w 0x1c61f1871d04b6 0x1eca44bc2430c99 0x1c6309800300e2 0x1162309c44708b1) (w 0x1ecc30984ad0012 0x1c600180710f42 0xf8c38e825b09f1 0x3bc245889088b3)) (q (w 0xe940ab8159019e 0x1dbc38e879100fa 0x1ed227cc3850f6e 0x223c2ae85611346) (w 0xc6427c46138bfa 0x11dc37d86130d3e 0x121c25884590f7a 0x1ecc0388439095a))) (q (q (w 0x17f451644598006 0x1a7c30987bc89f3 0x11643d0800f0012 0x1edc3b7871d04b6) (w 0x1c421c84ad090e 0x1a92004c0030f66 0x1ee40108017003a 0x1c60678104801f)) (q (w 0x141222cc297108d 0xc1c2b0841b0b3a 0x1f419446138a2e 0x7c42cb85f88d3f) (w 0x15844f786130a0a 0x1b1a38ec3070b5e 0xb3c19b4891878e 0x128402b87790772)))))) (q (q (q (q (q (w 0x16b44e98411082e 0x106a513c30907ae 0xf441f64a2d87ae 0x11e423287789473) (w 0x290e31380b6947f 0x1382524c2c30649 0x145c38e4a4b8996 0x268c1c584fa8e3b)) (q (w 0x2842526c1e30996 0x19bc17d4a1187ae 0x145c183833c949f 0xec41dc877894a3) (w 0xfec1bb82e494a7 0x4c0888a5587f2 0x29662e585e294af 0x9d252dc3850959))) (q (q (w 0x18044ba4a5d83c6 0x88c2a985e294bf 0x26ac46e861494c3 0x18042dd4a6393ce) (w 0x299e4c583f694cb 0xddc534c01705c9 0x26ca535c3f907f6 0x94413749b387a2)) (q (w 0x11141d284b094db 0x29c62fd883094df 0x17ba1d3c3a70961 0x6dc1314a738a82) (w 0x14f45394a758376 0x6460c8812894e7 0x4ac53bc2eb0835 0x48c092802294f3)))) (q (q (q (w 0xc041848a3494f7 0x29f608882b2946b 0xcfa53fc3d71029 0xba419d4a8185a6) (w 0x44453d4a8390ae 0xacc231836094f7 0x8f44514a858046 0x12ba11ec5090a0a)) (q (w 0x118c0104a87890e 0x1342544c7010fae 0xe419a44d18a7e 0xba419a4a8b867a) (w 0x2a3e08883fa951b 0xaca4c8c99104c9 0xf5c184832d151e 0x2744538432d94fe))) (q (q (w 0x29c602b833693a3 0x15f2548c5290b6d 0x2a40cc4a938ace 0x1544239880c952b) (w 0xc5118790952f 0x2a660f188ee8007 0x24446c5a51119 0xe00180090a52)) (q (w 0x178c4c884d704c5 0x12ba004c58f0b2a 0x2a6e1d083230712 0xc840ac807102ad) (w 0xcb420840718586 0x1bac0a9432d87ae 0x184e2d686130256 0x116454ec1351449))))) (q (q (q (q (w 0x1c9c54fc48b08b3 0x12b425883850ef6 0x6cc139472793e2 0x116622c81350362) (w 0x12c41c28aa18916 0x157a551c9f1095a 0x13ec27a81e71196 0x132c55182ab0e1e)) (q (w 0x12b41c282970e4e 0x232e258867913e2 0x2a8e15e854509b9 0xe1433c89f11541) (w 0x1daa552c4b1095a 0x14644654aa793f2 0x1c9a465c1510506 0x15e42ae856109ea))) (q (q (w 0xaa415784dd0a86 0x19e41cf8aa50556 0x2a7a393c8cb0962 0x12c425683a50742) (w 0x1f3439187770f2a 0x8d405b47278e4e 0x6840ab8275008e 0x1f543258627026a)) (q (w 0x1c426e40478ef6 0x111c33a862d0bb2 0x232e21e844b089e 0x1ea450c86670e05) (w 0x2a9628c80468ccf 0x138c19280730391 0x14142ec807105d6 0x19d4264862d0c72)))) (q (q (q (w 0x112c22784471196 0x233426e4071887a 0x158403882a9055e 0xde41724071873e) (w 0x2a940388046919b 0x10f422585ad04b6 0x10e4223844f0cce 0x1372023c3a90952)) (q (w 0x132c46582a90bb2 0x113c333825b008e 0x195a023c439088e 0x54c4d7807300de) (w 0xc8a038c13502ae 0x11c03882ab0552 0x113c0d7800304b6 0x12ba023c439088e))) (q (q (w 0x11c038c3a10922 0x6be1778322808f 0x1c9c0a880470505 0xbbe1c684ae808f) (w 0x26bc02580270cad 0x4d40ab815304ea 0x11c38a8767071b 0x1c9c227844704b6)) (q (w 0x1c8c3bb838c808f 0x1c9c223844f008e 0x194542404784b6 0x11d44e984111512) (w 0xf5c53f8a111236 0x2a82333c1850b5a 0x27c43338715954e 0x12c433c84ad090e))))))) (q (q (q (q (q (q (w 0x199c31587148ccf 0x12c433c84ad13e2 0x1a8c2af84f48ccf 0x2774208864f05d6) (w 0x15417d471587ae 0x1a8c2af84f512b6 0x16340d9864f0cde 0x2a9c22c85c3084a)) (q (w 0xc6426586830e2a 0x1166243829713e2 0x1414100859f0c25 0x16b4183856113de) (w 0x199c3e546138a5a 0x199e25684870c26 0x28d222cc67908b1 0x18ac208847508c6))) (q (q (w 0x1a5a38ac3d714fe 0x198e2a382cb0cc6 0x1c543d28369153d 0x1c943e787230eee) (w 0x27c42d6866708b2 0x199e25684870962 0x116438ac29f0dfd 0x12c42d6866712da)) (q (w 0x116625684870c26 0x256c3278055149d 0x184e265868309ea 0x5441418459008d) (w 0x116652d84b0808f 0x9ba333ca050495 0x7a4139472383ce 0x192430d899d0e4f)))) (q (q (q (w 0x116402348cb8c9a 0x13d40f482fa808f 0xe1c1c184f492db 0xe32177c2ef070f) (w 0xe3612d876b0e32 0xfe438cc1351201 0x113c317838c93bb 0x11e0238439088e)) (q (w 0x13721c6c29f0ddd 0x234a317c2a9055e 0x4d44f58153049a 0xaa4191876691a7) (w 0xafc4cb49ef8556 0x293e2b08578940b 0x1042023c04711a5 0xf341f748d38942))) (q (q (w 0x158428b850494b7 0x29062d68a40950b 0x2a2616380f707e9 0x169428285030a0d) (w 0x13fc1cb83148a07 0x2a7e06c818289ff 0x11fe242835508fd 0x12ba242c2d503b5)) (q (w 0xcc0584aa18752 0x992019c0c70192 0x2cc06440c7822a 0x21be301886e954b) (w 0x1782259c4b30969 0x11a41ff44b58c16 0x2aae15f83249553 0x16fa556c05b0629))))) (q (q (q (q (w 0x22415a4aaf8c02 0x2ace24784ac9563 0x5ba55ac1450fd9 0x121255bc16900ae) (w 0x253c276448585ae 0x183c32e82ca929f 0x153c0ea84ea9573 0x2af624784ae9577)) (q (w 0xd3a55fc4cf09d5 0x16e2560c3a10c66 0x105a561c6010a3a 0x4343464ac587ae) (w 0x72431c8674958f 0x2b2e1eb83f69593 0xfda566c2bf09c1 0x11a42f44acf85aa))) (q (q (w 0x2b4e1e1857e95a3 0x12b2563c11f158d 0x224a56ac43d0912 0x9d413889af03ce) (w 0x2b5e1e184c49127 0x109620f842507dd 0x6c60d881b304dd 0x69c0ab80790d69)) (q (w 0x193431a81728367 0x55c35a80bd0336 0x2b66379870f034e 0x2b6e15682ab11ed) (w 0xab456ec0f907e1 0x133c2d14adf8552 0x2b8e095880895c3 0x2b961fb804107f1)))) (q (q (q (w 0x1302573c0f302a5 0xa7c3794ae98c1a 0x2bb622389f895d7 0x9ac13282570cf5) (w 0x2bc6078815295df 0x2bce15482ab0649 0xa9a57acadb0edd 0x272439b4af781ae)) (q (w 0xaac28a852b0ef6 0xaac4094af9855e 0x2bee3b78813855a 0x2bda57ec45513f1) (w 0xb5c1ff4af78236 0x17f42f04aff8242 0x152c26e87769603 0xabc1548b038a86))) (q (q (w 0xaa45818b00960b 0x10bc21a8b03855e 0x182c2f24b078f16 0xfe2584c42f086a) (w 0x10bc2198b0b95ee 0x2c3e1e484c2961b 0xf0c4f74b118c16 0x2f45214b13873e)) (q (w 0x28940ab819b0c8a 0x1dfc3878347052e 0x12fa05ec1350016 0x2bf437981a51626) (w 0x2c343b5842f0862 0x2bf60b880bc9487 0x2c1c5218b158da6 0x2bf458686d29487)))))) (q (q (q (q (q (w 0x290c3b98aed0ed6 0xc0c2824a43960e 0x171c5814b078ada 0x29408181889607) (w 0x225c12486250c62 0x34002877f0e1e 0x95c0c040a58686 0x1cdc13b826504aa)) (q (w 0xa6c14a874f014a 0x2c0c21c84770de6 0x2bdc1f1815102e2 0x40e13b8782814b) (w 0x6262d585610bdd 0x19140c582950de5 0x26431380c50192 0xe7c05f86b5016e))) (q (q (w 0x1dfc3878347095e 0x67c11880b30016 0xa244f940b382e2 0x2dc3138645017f) (w 0x8c405987370492 0x1c3c1568347033e 0x5c4157800b0efe 0xb741708a688167)) (q (w 0x17e44a988150ace 0xa9c148828d0e9e 0x1e2c06c8a9f053a 0x1e041eb80a51022) (w 0x197c3c540a58b5a 0x1dac5538aed0872 0x1dcc0598487014a 0xabc15680be814b)))) (q (q (q (w 0x296052876e816f 0xab4064c24f0b19 0x204c052418b855e 0xf5c58540a59486) (w 0xa2624d89208463 0x5f400b80ab0331 0xc92055c781054e 0xa2405542dd80d2)) (q (w 0x12744ae841101b2 0x12cc20a46258b5a 0xa7c14880d90f16 0x694379817f02fa) (w 0x5f20bfc5ad0c4a 0xecc25f44b3834a 0xf7c25980ab0936 0xaa415689b102fe))) (q (q (w 0x1a12055c2310ed6 0x18bc3bb417f8b5e 0xab415584088463 0xaa415582dc8c4b) (w 0x2940558afa85bb 0x127c2fa40ab9486 0xa9a317c5670c4f 0xecc342c021002e)) (q (w 0x248621c89f88f07 0x11a42358aeb0f15 0x2ac585c9210ed6 0x16bc20b40a5814a) (w 0x2c3611381d88157 0x20b258bc09f02d5 0xaac4e4482d8b5e 0xef43c14b19855e))))) (q (q (q (q (w 0x2c6e16a83fa8f07 0x2a3258ec4770bcd 0x4841534a8d9516 0x29458a4b1f81ae) (w 0xaa42704b218f16 0x6fc0e98777055e 0x99413482831647 0x29406e80d70b62)) (q (w 0x2c9612789ea81bb 0x1b4c06e8b278e9e 0x74414140dd814a 0x1782594c26504d2) (w 0x197a595c4390aa2 0xf8c5538b2d8872 0x2ca64e68b28965f 0xa3c594829b0e9d))) (q (q (w 0x16c452181850302 0x3741538b2f0ed6 0x2c0a052cb21014a 0x1dac05286f308ee) (w 0x1792052cb21165e 0x171c0be80dd88ee 0x181c3c3428f8bf6 0x172c0c14b03814a)) (q (w 0x10e45218b030bca 0x1e1c147876b13f2 0x105a147ca43014a 0x1052581c415072a) (w 0x12b43b94b218b52 0x1e0458180209663 0x2cce2d480d901be 0x2a9a59ac5fb0bc9)))) (q (q (q (w 0x2ccc59a843908e6 0x2cd6294888c9667 0xa3c2e38b3315f5 0xa3e05287871486) (w 0x2142599c37707f5 0xfe259bc3d71436 0x286c1fc4b339666 0x2ce627087769437)) (q (w 0x1d3c4e68b3715e9 0x5f259bc78b053a 0x1b4c57b8a1b01be 0xf5c57d4af7966e) (w 0x1cdc44e874e966f 0x1ddc0b7827d04f6 0xfec0c682e10072 0xabc1548b3707f2))) (q (q (w 0xa9c58f80a50f0e 0x12c41cf80ca966f 0x6340c788d70d6a 0x1d9c1fc84390072) (w 0x2bdc58f83fb05ae 0x1dcc1538a43051e 0x63e14e874e831b 0x2cee3bd8b190e6d)) (q (w 0x6341eb88f70edd 0x2cdc36982ad0556 0x636521828f15ee 0x2c8259bc30d0fe9) (w 0x204c3b78b3d8946 0x37c06c8b330042 0x1e0457b8b1f031a 0xa3c05287871486))))))))) (q (q (q (q (q (q (q (q (w 0x37e576877281b3 0xa3c3c580d90ed6 0x6360f1889a81b3 0x17ca147c7810f05) (w 0x1dba3c1c291051a 0x202c3b74a43880a 0x14542db4af7893a 0x119c1ff45a78b4e)) (q (w 0x180c2d285b6963f 0x169457c85b6967f 0x2943c380d90c06 0x10440328414814b) (w 0x2d06187841281b3 0x2d0e00c847102f9 0x3625a2c39f13dd 0x2ce25a3c5a907ae))) (q (q (w 0x1a41024b3983a6 0x2d2e2d488249693 0x2d362d4860d0b6d 0x105a57ccaf91119) (w 0x6942604b4f80c6 0x2d4e56d86d296a3 0xb925aac439154d 0x725abc54b0aa2)) (q (w 0x131c2188391077a 0xb542744b598982 0x2d760f1897896b7 0xfe421789d30039) (w 0x2d7e1eb87811666 0x66c12882350425 0x1dfc38788ef13d6 0x1dac5768ae715be)))) (q (q (q (w 0x1dbc052817116be 0x1b4c0a980e31026 0x28941288666846b 0x1d9c50e807904e2) (w 0x1dfc3878157046a 0xf5c4ea42358da6 0x172c21a818093ab 0x1b4c09a82348303)) (q (w 0xf5c08b8854846b 0xab44d8816696bf 0x121c05949b18552 0x2ce0a583d71022) (w 0x1dac57685fd0f15 0x204c3b782350166 0xec419f4235814a 0x2d8e2cc85e496c3))) (q (q (w 0x27e421c8b050bd1 0x2cc3b58aed0f16 0x2ce57d8235014a 0x1dba5b2cadb0005) (w 0x12b421c8adb1596 0x99410182689597 0x1b4c05e878a95b7 0x60a059c1710166)) (q (w 0x2f600c85cb086a 0x642f2842f02f9 0x29411a80b3017a 0x3745aa85e4886b) (w 0x8d405280bd086a 0x6042f240b38166 0x29400c85ff08d2 0x20e205ec0b30ee6))))) (q (q (q (q (w 0x2f43b9876b1242 0x121c26040bd8166 0x11c415682ab080a 0x2cc3b980bd034a) (w 0x2d4c05987730bfe 0x376218817c817b 0x5f20c0c5570461 0x1dca0becb090032)) (q (w 0x166406c42318c16 0x8c443942358b1e 0x2f43b7817d046a 0x5f605280b30ee6) (w 0x5f424381350339 0x2d620bec1710da6 0x150c0c042318c16 0x7423882910bce))) (q (q (w 0x10c424d80dd0306 0x8c20c0c0190f02 0x643c084b31686 0x10cc2d680d88463) (w 0x1dbc0be81810462 0x2cc3b980a5017a 0x2bec0a58810817b 0x1e2c58a84310866)) (q (w 0x37408a874e82fb 0xc240b3841315ee 0x2bec04480190296 0x1e2c57e86d30966) (w 0x1dcc05e817d0032 0x1dba06ec0a50166 0x606095814b0c4a 0x1dac08e81171309)))) (q (q (q (w 0x60416e81671362 0xa4623583f88463 0x1b4c00c84b30461 0x5f406e876715fa) (w 0x1dcc05280bd0f16 0xb4419b40a58166 0x4d40d940b3876e 0x3760e98266817b)) (q (w 0x20720bec1a515d5 0x5f43c581b38c16 0xf6c02d82b485bb 0x2b3c4438037066a) (w 0x1d9c1e1877505aa 0x1ad2218c711143a 0x3cc37981a70492 0x10c43b5813502a6))) (q (q (w 0x69c3f881968863 0x54c07180f30de6 0x1bca219c0a5026a 0x221c3b3829f017a) (w 0x153c27684330ed6 0x74c275854b0f16 0xb7436984310e6e 0x10c630284c6817b)) (q (w 0x10c2147c01d051d 0xb541ff44339626 0x2f42194435823a 0xf0c16e84c6817b) (w 0x2d1421844b38c0a 0x2b6216ec4b305ba 0x1ad409a8247016e 0xfc407986f3034e)))))) (q (q (q (q (q (w 0xaa4006877f055a 0x1b4c219800d869a 0x27743b540b785ba 0x167416e86d3016e) (w 0x6a421840b7817a 0x1ec1cf86d30d6a 0x1d9c57989ef00fa 0x143c2908b3a817b)) (q (w 0x28c205bc0b705bb 0x2c643bd834d8c0a 0xf7c07044b38e6e 0x153e0a4810904ae) (w 0x155e20c88670039 0x15e23f8c49d0979 0x137427a85430aba 0x1dec58c87370a5a))) (q (q (w 0xaac409876f14a2 0x219e1e182af0552 0x2734490c3db07f1 0x26c4006876a9363) (w 0x22c006c6d3054e 0xe41e18431013e 0x12cc05b877710ce 0x2dc3bb88670666)) (q (w 0x145c1a643338786 0xf0c39b8b190ef6 0x22c04b800c8967 0x12cc296833f013e) (w 0x361e184310666 0x152403c817d0da5 0x18f43408699075a 0x129c1a183470c76)))) (q (q (q (w 0x5f405e81c882fb 0x27bc192839f0862 0x343b384e109ba 0x1415580b70eee) (w 0x3612d82af0552 0x296205bc01d0d09 0x1e0414740bd8a96 0x2c2c006417d8766)) (q (w 0x2de3c080b6801b 0x155a147c14b1681 0x2240a583090166 0xcce1ed8b1a8167) (w 0x21a2259c4cf09d9 0x11bc2184557892e 0x6942194685877a 0xfc421c80fd0de6))) (q (q (w 0xab456f86d3154e 0x343b5874f0552 0x6944f586d28867 0x121c24b8a4290cf) (w 0xaac0c585c1086e 0x5f41ec80a5055a 0x219c342846b0862 0x10cc006874f049e)) (q (w 0x12642e6843682fb 0x5f414d86f28317 0xcda006c00d0e9e 0xc1c285417d812a) (w 0xf7406c44318b5e 0x1a161ef882c8867 0x32a416c12b04e1 0x37a1e0c3c10152))))) (q (q (q (q (w 0x171c4a440df801a 0x2bb4597878a90cf 0x15f24d8c00d0ee6 0x1c3c33349dd8762) (w 0x93459446678efe 0x1dac57c815113d6 0x157c3094a319362 0x1a7403c877703d6)) (q (w 0x1cdc33381d30c7e 0x55c0fd82690c8a 0x27ac4778251144a 0xa9c12b80e10256) (w 0x1c3c1a389cd1462 0x1004052800b0efe 0xd1e4d8876b07ae 0x2d9450e8b1b0ecd))) (q (q (w 0x343b98b230e6e 0x184e4d8876b07ae 0x1d9c24283090675 0x2d9450e82dd03aa) (w 0x1dcc4d8876b0e6e 0x1a459c8347001a 0x6fc30980e302b2 0x10da242c2af0552)) (q (w 0x2dc21c8487046a 0xe7c1d884b1095e 0x14b40458857067a 0x343b980a50612) (w 0x174c023461387ae 0x72431e86990a92 0x143bb84dd09c2 0x1dcc1a182af0552)))) (q (q (q (w 0x100412d8af9001a 0x13ec3bd470f83ea 0x1a410281dd03de 0x1d9c38782dd15e6) (w 0x1dac15782ab0c26 0x184e24283471362 0x2b2c2c8848701b1 0xb743b382d5110e)) (q (w 0x184c39b8b65143a 0xf5c0068773090a 0x2bd41a389b10ed6 0x22042584347964e) (w 0xb5419a448582b2 0x184e18083b10a3e 0x210c16e81bf09e1 0x254c1fd874f01c6))) (q (q (w 0x1c3e1eb83470da6 0x6043bdc8fd0825 0xa6c3a7854f06b2 0x343b980a50e22) (w 0x15e20c0c3470da6 0xb740c08397071e 0x10e42a5870f05c2 0x118405b84770de6)) (q (w 0x17f42ba418188e6 0x1fd41cb838f160a 0x14b428b8b3a85bb 0x1c3e0fa852e8de7) (w 0x2bcc1d4830d00fe 0x1bcc3b389ef0fea 0x13742a486990c46 0xf5c0c0877705ba))))))) (q (q (q (q (q (q (w 0xabc154800b000a 0x2be400687730686 0x118405b85d3068e 0xa9a002cafb08e6) (w 0x1e2a005c14b0292 0x2cc203fc005053a 0x8c415340b7801a 0x47458d82e10ece)) (q (w 0x254c052854f07ae 0x59a0c0c3470da6 0x2c17282a70112 0x1cdc0fc82748463) (w 0x4ac13b84e115e6 0xe43b3816702de 0x6043bb823114fe 0x2942a782af0552))) (q (q (w 0x4741eb8b3312a6 0x2baa118c3470da6 0xb761a386d30346 0x20540058835054d) (w 0xb7435a83a90ece 0xf5c2a782310962 0x1b4c0068773014a 0x2bec05b8487068e)) (q (w 0x10e403f874f0017 0x1042002c0050f16 0xfb43b5407f862a 0xaa41568439000a) (w 0xb740c08afa800b 0xaa419183a90d6a 0x1b4c21a87670556 0x343b98005068e)))) (q (q (q (w 0x29622383ec801b 0x176406f800b0ed5 0x1ddc15782a909ba 0x1e2c06f876b001a) (w 0xfc2005c78b031e 0x1432f400d84ba 0x47442840058016 0x2de1ee84148017)) (q (w 0x13a206fc59d09d1 0x6062ce84ed161a 0xcca0c7c3c3067d 0x152c58042318216) (w 0x8dc2af42dd8b8e 0xd1e2fd85ba8687 0xcfa311c6010b71 0x11a41fb46b5813e))) (q (q (w 0x1bce2ff880c8da7 0x10e42f3476788d2 0x74c08482668eef 0x20d624e85ee901b) (w 0xcda42bc49f143d 0xecc54940918122 0x9ca4d8c6051103 0x8434d49cd9006)) (q (w 0x27be3d5801d002e 0x287608481190d35 0x142a50fc5ab0a09 0x28c62b0850b8b56) (w 0x290e07680ff0c39 0x5c00e80210d51 0xf742ab4a518dca 0xedc00e455788ba))))) (q (q (q (q (w 0x200c1384a59875e 0x234a553c13d1527 0x20ba469c5ad07ba 0x154204482f88ce) (w 0x22f2565c14704e6 0x133c5204ad981c6 0x2bae03b815895bf 0x8f2579c5511061)) (q (w 0x16841334af58b5e 0x2be609e87ec95ef 0x2c6a57dc1f50505 0x16ac4814afd87ae) (w 0xe7c25749038ac2 0x2c1613d88489603 0xb8a311c52b0c45 0x180c2dc4b0986f2))) (q (q (w 0x9ec2dd4b0b8b4a 0x27762b389dc961b 0x7fa281c5610a05 0x2d8c4b24b1380d2) (w 0xe442634b1588d2 0x140e28a85029633 0xb8a342c1490d09 0xf242624b238086)) (q (w 0xf5c4b24b278352 0xabe15786769653 0x240a33bc3d71641 0x47450e49038bfa) (w 0xd1e2d28346943b 0x2cf24c3c605130d 0x17f44334b2187ae 0x203613b880c965f)))) (q (q (q (w 0x28aa35bc4610d6d 0x171c4e84a2b88a2 0x1cb6302872c93a3 0x2b0a266c5ab0999) (w 0x95c4064ac38b4a 0x295e1ed8a56901b 0x27fa4e8c5fb13a1 0xd9c33c49ff86ce)) (q (w 0xda622883688cf3 0x2a0e19d80411505 0x2cc63a5809d0d8d 0x642499c0d51265) (w 0xd3a0c8c0110032 0x227259cc43b088a 0x3bc4ec489d8996 0x20142f240ef8362))) (q (q (w 0x1da2402c4770246 0x97a4dbc8b7136e 0x6c455c49d9838e 0x2cee2ff888e9573) (w 0x9ca587c605161d 0x4c0c14b3d83c6 0x60e11d81db032e 0x65e2e484650bc9)) (q (w 0x99211dc3790bd1 0x9ec08e85bb0b2a 0x2c8e1bb8b228b77 0x2d061ea81310811) (w 0x19525a1c1d30415 0x19560d8824b0cce 0x8cc333c89909ed 0x10c27382e49133)))))) (q (q (q (q (q (w 0x2d1617884f489cf 0x4f40aa4b538996 0x26863e789a096ab 0x2c9a5acc5530bd1) (w 0x9dc0634b63893a 0x2d960988406818f 0x2d9e1ff82b90645 0xfe453ec12514f9)) (q (w 0x16b41ee841a96d3 0x504129827296d7 0x114446883ec96db 0x183c314810091a3) (w 0x4240b446298362 0x4f44e64b6f8292 0x2dc608e8264939b 0x13725b9c2e507f9))) (q (q (w 0x1aba5bac5870a92 0x1b1400e80170042 0x2c6658c84c096ef 0x18a25bcc5fb111d) (w 0x2dee09e8141028e 0x2df62d6849d0835 0x2dfe1de846f0985 0x1ffe08887ff14ad)) (q (w 0x2e0602b805b0825 0xbf2048c2d70121 0x3dc30e8b838cde 0x26ac0ab8153009a) (w 0x4dc1e788f70362 0x27964f284be970b 0x2e1e25783670959 0x183a4bdc1b112f5)))) (q (q (q (w 0x6c44c9460f8362 0x18760d8861c9327 0x186a30ac1b10c29 0x6c4326461b8362) (w 0x193e0d8864e8c9b 0x1862324c1b10c91 0x6c432246198362 0x28a60d88a288c8b)) (q (w 0x225a423c1b1108d 0x6c410948978362 0x298e0d88a628427 0x195a51dc1b11475) (w 0x6c42ea46578362 0x284e0d88a128bab 0x267251ec1b11479 0x6c4465499d8362))) (q (q (w 0x224e0d888929197 0x12920d8c1b11485 0xe8442344a58856 0x186c32081ea9487) (w 0x674027819e8c83 0x67630d864c809f 0x2e263d981c30e7d 0x2e2e3cf83a90d91)) (q (w 0x20c310c60f0c41 0x2de62d28b788107 0x8400b801d0da9 0xee42ba4b8d8f8a) (w 0x18741a74b8f8aa2 0x8ee1bb823a9723 0xcda5c9c1c304bd 0x2b9401a8b9586e6))))) (q (q (q (q (w 0x59a5cbc2cf1666 0x18a25ccc14b1702 0x122433a4b9b819e 0xdd425f4b9d891a) (w 0xaec5c84b9f86fa 0xb5c08d83fe9743 0x93c09e82709747 0x2e9e0ee850c974b)) (q (w 0x210a5d4c05b0625 0x143c2834bab81c6 0x2bbc2d0894c975b 0x2ebe08e8ab704ca) (w 0x2ec628380670a09 0x2ece33a866b05f9 0x38c08a89290e09 0x14fc29d8b5a9253))) (q (q (w 0x24d60df893496b7 0x16b42438ab50f71 0x14f42a085f10bea 0x27360f189cc976b) (w 0x2e0a5dbc0030ec1 0x162c47b4b838c3a 0xbac4844bb984e6 0x1ee4283850503ba)) (q (w 0x5fe29e853f02fe 0x2eee29d85410bc1 0x1f3a5dec0631145 0x35c1594bbf857e) (w 0x41c15940d78082 0x41e0d181670226 0x6d25e0c3851721 0x20cc27541b581a2)))) (q (q (q (w 0x14ec110821d0f9e 0x26f447b48338a7e 0xf5c3694bc3827a 0x11a41eb8ae4978b) (w 0x52c0a4865a978f 0x2f2e12e83f49793 0x100e4b0840304e9 0x14f42a085ad1069)) (q (w 0x2f36149864e906b 0x2025e7c09b0679 0x11042ed40818c42 0x78c13746218b86) (w 0x78c507826e97a3 0x78c20189cc941f 0x105c55681668807 0x2ab60338b4e939b))) (q (q (w 0x1c125a7c5e70fc5 0x14f42bb4bd388e2 0x1eaa5eac6010a76 0x48c5b34bd78016) (w 0x14ac3a44b678f36 0xbc44e54bd997aa 0x24e45ec87b917b7 0x14743e785150fae)) (q (w 0x13825ecc84917aa 0x2f625eec1c50586 0x68c43c4bd98c02 0xe7c5438a7290f3) (w 0x16d42d9853b0af6 0x16ce5ea853d17b2 0x1f1441a88af0f71 0x1d2449c807d0b66)))))))) (q (q (q (q (q (q (q (w 0x2f545ec85b50a56 0x9ec0c687608b67 0x1d243eb85b30dca 0x2f545ec852b0a2a) (w 0x16d603083148b67 0x1ee249cc2bf07e1 0x1e441a832705e2 0xd741ab86c50796)) (q (w 0x28121e5c79b073e 0x7242704a87888e 0x16cc02387b897ab 0xbc45b340478ba6) (w 0x20cc269804716cf 0x1d8422787050632 0x111c3d58439053a 0x1752419c6e50962))) (q (q (w 0xca45ecc2f5005e 0x1f4459815702b2 0x113c14e88330e92 0x15e41cf84b1088e) (w 0x1b943c0853b0a7a 0x1a7456a864a9067 0x258c5a982370abe 0x132c55182ef008e)) (q (w 0x1e0429885210f9e 0x113c5ec40478ec2 0x12c44598329088e 0x4125a9c07d0f02) (w 0x113c33a862d131a 0x1e04298843d088e 0x170c34c89e8931b 0xa5c12188470c9e)))) (q (q (q (w 0xe843c08531131a 0x5640678b53074a 0x14bc03e84d302ae 0x20cc14e80470e92) (w 0x16cc372831909e6 0x16ce0ee88ee808f 0x14fc29e85190a0e 0xbac45948338b56)) (q (w 0x14f42bc8a1f073e 0xa4c6c53f0a76 0x2d4e14e8761115e 0x1d2403e898d0a1e) (w 0x1b9402387d71066 0x20ce31d81c8808f 0xafc4c6c4411471 0x1a4630c86909473))) (q (q (w 0xeb25ecc61b112d 0x18143e24a099412 0x1d82023c04717bf 0x7225f0c62b053a) (w 0xb2430e84e101ce 0x55c0a9802700d6 0x19845f087b9027a 0x19cc1a786750c76)) (q (w 0x2d6c3e784cb05de 0x112c22787ab0e0a 0x12c421c843d088e 0xb263cd87810a62) (w 0xb243eb85ab02fd 0xf0c1e387c50d8a 0x7d42968579073e 0x5fe3cd853b0a7a))))) (q (q (q (q (w 0x1c145f08abd0f71 0x10e4223844f0f56 0xa745db42c98962 0x282c21e84ad0912) (w 0x19e41778b5300ee 0x15e428f87cf0996 0x14c429e82c9073e 0x19863cd87810a76)) (q (w 0x15e43dc839f1579 0x19843eb85171482 0x1e6c29f853b0a7a 0x13820bfc17f0e92) (w 0x2582270c1c5058e 0x2f7a0f2c1e505f2 0x11e372804702fe 0x1e6c1e182c90f89))) (q (q (w 0x14ec29e857b073e 0xb2612486c482ff 0x14f42bd86618792 0xe2433a46798a76) (w 0x12c4257843d0896 0xbc30a86790f8a 0x55c0ac8053019e 0x5fc459807d0652)) (q (w 0x15ec1cf87810a62 0xf2a0bfc53b0a7a 0x14643eb852d0792 0x15dc2bd817f0e92) (w 0x1ee21e5c53b0a7a 0xa742d6876116ce 0x121c3d5870514e6 0x12bc21c8447089e)))) (q (q (q (w 0x1f5c1e587c50962 0x1d2429685190f36 0x15dc2bd839f02fe 0x1b9429d853d008e) (w 0x5fe2fe87e2808f 0x19843a443cb808e 0x14ec29e83cb0af6 0x12c421c85e08cc3)) (q (w 0xe7c33086798f8a 0x14f42a083cb0af6 0xf2e02387e30a76 0x198651d812d0c29) (w 0xe9415e8a450961 0x1cc0378660857b 0x1eac5e287b88cc3 0xc9c15c82bf05e2))) (q (q (w 0xf2436280790652 0x1f5c3e78679073e 0x1464290839f0f36 0x5fc2bb857b0a5a) (w 0x150402387e30796 0x11e372853b0a7a 0x18520bfc3c5097d 0x1f5a1e2c64903c2)) (q (w 0x107c2ed43cb83c6 0x4ec30e46798b86 0x11a45dd41318262 0x1340258bb88dcb) (w 0x15430e4781827a 0x7ac322863e9167 0x29ce1e788d08c7f 0x2af62878bbf0649)))))) (q (q (q (q (q (w 0x11c08e89290f55 0x2be05781989253 0x24525a9c03907fd 0xf2428041218242) (w 0x7cc12486c50c0a 0x1d2429d821d00b2 0x7ce1528bb480b3 0xca41cf86050af5)) (q (w 0x196c40687cf057e 0x14f403480870126 0x1eaa280c0470a76 0x8742ff86e503e6) (w 0x26c16441f38442 0x24d43e742c9808e 0xbc44b181ff064a 0x2ea428687d703c6))) (q (q (w 0xd7429e82c90f36 0x1a4200853f0a76 0x78c4e081fe8593 0xb242ca85ab0fae) (w 0x1f8c494806900b2 0x1c1202cc74903e6 0x11c0d282c9853e 0x11c02c81668d8b)) (q (w 0x7cc3f186c51252 0x9d428683ca80b3 0x14f42a085f903e2 0x7c609587490a7e) (w 0x7c42d58a5d0fad 0x1fb4482848705d6 0xc4a0f8c12b0e92 0x143428380650a2e)))) (q (q (q (w 0x19629f835d0a7a 0x10040328b5d0fad 0xfe423582c880cb 0x1eac5de80650b26) (w 0x8743a4805903e2 0x1f140f987e31252 0x14043ff87aa80b3 0x2474049879b0cb6)) (q (w 0x16413b8ab702de 0x7cc3f189290d8a 0x17a202cc7c5008e 0x17fc29d829b17a6) (w 0x19414e87e280cb 0x16602c87c50ec2 0x1643dc86051069 0x160427b40598f8a))) (q (q (w 0x7c60f0862880cb 0x123c0f9c1451525 0xd7622583a68593 0x2af21d3c2c900b1) (w 0x16bc286850705d6 0x14f40ee81e30fae 0xf2e1d387b90a7e 0x4543d588f90e09)) (q (w 0x140602c8047023a 0x78c3eb85af134d 0x14fe29f853d03ba 0x12b412184470425) (w 0x1d2402c853111f2 0x14c421c8bd68a63 0x11c29f8a6d095a 0x14fe3b0874900b2))))) (q (q (q (q (w 0xf2e3a481fb0795 0xf2e1e58a6d0a61 0xf2c3d5898b0015 0x1ee4023853f0f36) (w 0xf2e3b08059074e 0x265c5438439169d 0xb944a987ab057e 0x14ec1ab85410f36)) (q (w 0xe9c3dc8059008e 0x2f2458b43578f9e 0x40c13581d106ae 0x9dc1d387b90a02) (w 0x11e02387610796 0x14ec2a087770959 0x11c02c829d0fc6 0x22dc15f8826808f))) (q (q (w 0x14f42a089f480b3 0x11c24383a70f72 0x11e110821d054a 0x185210ec1dd1135) (w 0x17fc4cc422181fe 0xe9e305887286af 0xf2e1628a4507d9 0x256c4b0838b0abd)) (q (w 0x182c23888e08a03 0x108e211858c8a63 0x115e338868708ad 0x1b609d806d02ad) (w 0x27fc50c841f1475 0x277c15f88b705e6 0x4ee1c480f7079e 0x19bc1a78a3905f9)))) (q (q (q (w 0x14f623888388a77 0x2e4229dc61d0a75 0x78c4d18b6d0a6a 0x7e41a4864a8a7f) (w 0x2e0c17e8b6d0cd2 0xafc16387810a7e 0xfc45aa842506d6 0x23dc1c4881307de)) (q (w 0x7e609e87ed079e 0x4ec4ff8a190a75 0xe245c189df057e 0x100c4f380e901ee) (w 0xf3c47b881303f2 0x224a09dc13d0fda 0xf3c47b881305f2 0x1d1c3fd80f7027a))) (q (q (w 0x14f43a641f98276 0x2ce41a787411456 0x18745c188b7083e 0xf3c47b83891026) (w 0x3a407b813d0fda 0x1d1c3fd80f30dde 0x2e1209dc1f90276 0xe240fc813b05e6)) (q (w 0x204c09e88f70fda 0x4c459c413b879e 0xf3c1f7848d02a6 0x100e02a81fe83f3) (w 0x279c03e8a991705 0x147c19d453b915e 0x3a407b853a8a7b 0x10241c486250ff6))))))) (q (q (q (q (q (q (w 0x14ee57c83cf027a 0xfc40fc802b02b1 0x14f439d41f9879e 0xae44578069063a) (w 0x1024175813b0e86 0x4ee29d83cf026e 0xd3c30e804d02ad 0x10241c487470e6e)) (q (w 0x20e43a6453d883e 0x10e429e84510a83 0x3dc3a0813b07da 0x4dc3f687fb01d2) (w 0x12c209dc53b079e 0x2ce41f6853d86ca 0x55c026861d069e 0x1d1c39b813b0912))) (q (q (w 0xe243fd80e901ee 0x4dc3f683cf0812 0x1814260413b8a76 0x24dc0fb895a8a77) (w 0x196e1e183348c4b 0x1d6a338c0890d41 0x211a0d9c7650366 0x1b162208687852e)) (q (w 0x1b9616082ed1721 0x3ec22184531721 0x1c1601387308887 0x1cc61768a090651) (w 0x1d2629c85370b19 0x19223b0c5171461 0x147c19a4245848a 0x133c50f47778786)))) (q (q (q (w 0x13ba3cdc50f0ac2 0xa743f047ab8a96 0x1f160d288408f73 0x1f3e22884410ce9) (w 0x1f5e3df84710dfd 0x914117808103fd 0x20600286150c92 0x70607f81c11085)) (q (w 0x1f6a122c295112d 0xbcc37247e38ec2 0x11c43e248138576 0x100e0268402904f) (w 0x1024028804903fd 0xdb42a344038806 0x133c2b08bac906b 0x78c27e48738b56))) (q (q (w 0x24a626086dc922b 0x2eca49ac60b0eb1 0x10240f182530dca 0x51424a89790efa) (w 0x21cc3e646e5879e 0x78c372895b8faa 0x10944bc81dd03c2 0xf3c1f783f106d6)) (q (w 0x270628784e8934f 0x269a4d6c1411359 0x21cc3ae49f5800a 0x204c5c14abd8eb6) (w 0x2cb41f64b4f805e 0x7840f1895b169e 0x144bc89ad03ba 0x27d41e781450812))))) (q (q (q (q (w 0x1f6a4adc493092a 0x27d60ee81e310e6 0x256e4ad87d312f2 0xbf22acc55903b1) (w 0x256c55a4b4f83c6 0x270626789c092b7 0x21d2111c0470445 0x11c00b4875808e)) (q (w 0x76023801c802f 0x1e32010c0470041 0x11c530478d808e 0x29ae0238a6a94c3) (w 0x28d2534c04714d1 0x11c0594a35808e 0x11e0238a588167 0xd3a52cc5d312b5))) (q (q (w 0xbc002861d0a7a 0x1f542d58a1696b7 0x2d9e4f887e0942f 0x1ca217ec2fd0811) (w 0x2e160dc872510e6 0x1bd22e2c5c513e5 0x7845ad49f3802e 0xa7c5bd89ad04ea)) (q (w 0x111c0528b67005e 0x2ad41e7848d0912 0x29652c80051016 0x29663398297112d) (w 0x2e6c5d4c4090712 0x4ec002880b079e 0x11440fa8ab5083e 0x25e44d681f0975b)))) (q (q (q (w 0x202c1e783ed005e 0xa7c0fa813b000a 0x2ed60f0897883e3 0x2eb60f8829f175a) (w 0x175c32482af0b19 0xe24204826d052e 0x1c1412181e30d8a 0xf3c0f88451175a)) (q (w 0x2ba0f8c005156a 0x75c0d28b7f161e 0x9a4302870303aa 0x27c4126843908aa) (w 0x1d7c3a487cd0f86 0x4ec1e781f10dc6 0x7d455a84871016 0x144d380a501c6))) (q (q (w 0x18a2052c95b156a 0x1354201858d01a2 0x14213867909b6 0xe243398896815f) (w 0x34600280cf0812 0x7c60808631112d 0xa5c16380af01a2 0x4ec1e7880f07da)) (q (w 0x294515880b156a 0x181449440af83ea 0x2be14f80ae81a3 0x20620182970101) (w 0x17145ec81471751 0xb1c15f808109b2 0x28ac09d8005079e 0x7d455a841f014a)))))) (q (q (q (q (q (w 0x2ba040c0af135a 0xa5c0f842af8bb2 0x2041f882af140e 0xf3c0578455135a) (w 0x2940fa880b0276 0xf0c0d289e48103 0x11543cc87c30e06 0x27c415f83eb088e)) (q (w 0xf3c04086e31432 0x7d455a84870276 0x14fc17e4081814a 0x1852003c0070282) (w 0x2e743358007176a 0x14fa003c48d0912 0x29340f283cb09c2 0x29400283cf0996))) (q (q (w 0xb1c1628006815f 0x2ad41e788b707da 0x1a0f2c0a5000a 0x2ad41e782c7057e) (w 0x79422280a5000a 0x7c62a48a06800f 0x7c4157c9ad0201 0x18cc34b800707e2)) (q (w 0x11242228b390ce6 0xf3c246848903ca 0x4ec002880b156a 0x1e0fa8081014a) (w 0x140578bb51765 0xf3c1f682c5116e 0x2be55a8389014a 0x5c0f2c0210d41)))) (q (q (q (w 0x11e1db83af008e 0x115c1e585890ef9 0x2040528005079e 0x1e55a841f000e) (w 0x5c010801d0d4d 0x124c057840883e3 0x2be55a83cf028a 0x114c22186e507e1)) (q (w 0x25e400389ad03c2 0x107c00283cf092a 0x285a003cab5015e 0x29455a84871346) (w 0x20400387e10a6a 0x1c09d86ce800f 0x2962cb85ee8103 0xc8a057c5191461))) (q (q (w 0x63a09dc389070a 0x27ca17ec09f0a5a 0x100e01083b7803a 0x109e0dd81b704cd) (w 0x110e00b80210d19 0x13562ca825512fd 0x51c51244db84ca 0x102229fc9ad0c2a)) (q (w 0x4c40ab861d009a 0x253a098c3cf01d2 0x1f4c3cf81d30a4e 0x4c41b2834e8a93) (w 0xfb401789f90962 0x1ba22e2c80f079e 0x4c44d68101053e 0x4c6002834f0c66))))) (q (q (q (q (w 0x96c1f6802f092a 0x2e0a2ebc80f079e 0x1e0418e86799126 0x55c1e7840907da) (w 0x175e24985d68d8b 0x1e7c023852d0671 0xae40ab8069063a 0xc7647b82eb027a)) (q (w 0x26b4314805504e9 0x1b9614f8b7b0812 0x25e44d688b30811 0x1254249834f028a) (w 0xfb401780051127 0x1df2459c80f079e 0x1524494ca730b0a 0xaec16282b901c6))) (q (q (w 0x1d322a4c3cf07da 0x1c45985491252 0x5443724549901e 0x96c00285d70dcb) (w 0x203c1e783ed005e 0x144c25945d79252 0x4c420e831c9167 0x1f241f6802f04b6)) (q (w 0x23dc1c4880f091e 0x1c3a682770dd2 0x4c61e785d70a92 0x149c276859f04d1) (w 0xaec3e9879f03a6 0x175c3a68131058a 0x203c07183ed0572 0x792098c007079e)))) (q (q (q (w 0x1b120f2c017003a 0x1b4424a80e9027a 0xf3c1f783ed005e 0xbc002829d0dca) (w 0x4c41e783ef07da 0x1526149864c863b 0x4c418e880b0ec9 0xc7604f89268263)) (q (w 0xfb4162802f1125 0x175e00283cf07de 0x171624684890b89 0xae4290854b09e1) (w 0xf3c36f81d307da 0x2062eb80810262 0x17f432f88670fad 0xfbc07985c50262))) (q (q (w 0x2062eb8081079e 0x2d6c5658251108d 0x96c15780eb0a7e 0x1224246880f005e) (w 0xfb41628b9d0c5a 0x2040a88005079e 0x14fe1798408855f 0x2d6c1b2814712e6)) (q (w 0x25ca2e2c0eb0962 0x10244d688130a7a 0xbc002825b16f6 0x171440783cf07da) (w 0x203c1f6802f055e 0x141e7848d0912 0x171c2ff8948855f 0x1c3a087430913)))))))))) (q (q (q (w 0x1efc2ff84da891b 0x121c24682770206 0xabc2eb83ef01c6 0x2060408131079e) (w 0x22e436580fd0da1 0xabe14d86fe8263 0xf3c3ad82c51125 0xfb401780051016)) (q (w 0xb161e7808107de 0xaec17587770ea5 0x140a288930812 0xfbc1f6802f0572) (w 0x123c3ac82c5079e 0x51c29f40818102 0x2064058080858b 0x28ea246c09902dd))) (w 0x14fe07b81570f02 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(2,67),(3,5839167529),(4,77380587620352028849905832),(5,990910129817165977),(6,382851052867067941),(7,981902380337037398),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(24,310770916827136005),(25,62871669666249897889898638),(35,9298172442926567202940),(39,6308446215),(44,454914145604149284),(47,13825794191),(50,67627347927078),(54,47831507476487),(56,6510207049),(63,609136020754357694537387278470),(64,477433793478320213),(65,178283314408939000453610389508),(72,7859249834636969386117),(82,1153056760510832862),(85,1040449725517054102),(87,127006881947814),(89,8449622213886123122823),(91,1108007568822427798),(94,140754468774075),(95,6577340475),(99,815249400431616153),(100,67076786634805),(104,68010268698571507271204888),(107,7342691439533838475398),(108,1108007568553951367),(110,8449437547608159887508),(111,1062977070777917636),(114,990910129815887894),(119,14942159953224739758086),(129,1031423831812808852),(131,492749102924242514252317917318),(144,1031445275242373253),(150,1677885459),(152,810733705034899477),(157,52232104517700),(167,14362534021),(187,9224371956933029240979),(190,7674750867053080682629),(191,8302034753246343725201),(192,70126147096801536703266948),(193,4624934149143186556485144841265300),(196,140754267463902),(197,1013430877135978650),(198,6912647209),(199,1044958822098567304),(200,8154415732221512163463),(203,140754468692125),(206,32038969451239471153463300),(215,463914747386470468),(216,15089819494550180372486),(217,8302025724051688554548),(218,309517956776590750106926620691),(224,46732801286149),(228,1315079681179164676),(229,1315106069458231300),(230,1315106070263537668),(236,810742502202318980),(237,1026915284316102788),(242,1135026966690889852),(245,10847144907794660253702),(248,1035947774888738918),(249,770135),(252,262472608284899506942170570772),(265,4575269943729797316636),(267,1026923531727184040),(270,1368117),(272,119989023840511190087385094),(273,102266259734690),(280,1031441426146336915),(282,138003609215111),(285,140754468577477),(286,74357498236005667501834374),(290,222108462686237),(324,8302025743298712887456),(327,999917328669024391),(328,1013427028240867476),(339,80273342496835),(343,125354795368501),(344,887298196832829572),(345,896305396087570564),(346,950348591616016516),(347,124804368744580),(350,454917444944371785),(354,47834259333127),(356,794711),(357,11953940561512800755716),(358,11953940565911115702276),(366,16980418780),(369,954875284611965060),(370,1026932878649892996),(371,1026937276696404100),(372,1026937276964839556),(375,56631426293839),(381,12027664488512367419398),(382,1013420430231675033),(383,12027736550504854511622),(393,963883583378350214),(394,1035941177416278150),(395,1035945575865442438),(398,1013420430365892761),(406,609136927448722407158200049826),(409,1031441426146295955),(417,201218077605927),(419,16980582584),(420,7181475876),(422,127558852813008),(423,15053020595190753755202),(425,923326993851793540),(427,1139545960756265150),(428,932334193106534532),(430,68725986926609),(431,986377388634980484),(432,119860593524899),(436,68725181653069),(447,1067447680156934276),(451,56631426162767),(454,92369446740008),(467,139104999973021),(475,8043708269822869651508),(480,923325895078453384),(482,262463237744553760335769780228),(485,454917444139106381),(513,981897982156111924),(517,6308945990),(521,122060220711062),(524,1013428127551529110),(529,441403896880578610),(530,52232909922324),(531,101167217795220),(536,8781695141207319584934),(537,1108007568822427783),(538,8449599694788474871961),(545,8043708269822064246824),(555,2515281263158786803703400460992540),(556,6510313551),(575,1135030266232471708),(578,70125114011524982825492500),(580,16980418785),(582,6789163015433339699345),(594,1008928926910300366),(601,1044962122512498852),(602,1139548160517742812),(614,137454457438398),(616,15436906723),(618,1153060607727411379),(619,9335119979764321132676),(621,9445872498503155359892),(624,454917444138770437),(627,1049450876786745509),(636,2072749),(639,1076488417469587590),(640,1648374095244804134),(641,16711999714),(645,1071984270166769830),(664,9335065910730000933012),(669,123709958095008),(670,53332488593477),(671,1382790497486574195974958063940025869809139733),(672,1013430873712721960),(675,200118431940684),(676,222108462784558),(679,968373436022988947),(683,1139534415481462938),(684,76473302878739515617616004),(685,1135037413527748780),(687,201218077605934),(723,17181909223),(729,1368089),(730,1035941177416278159),(733,1153058408100176025),(734,1121531562716209305),(744,9076816018191502762162),(746,207993875794555024665588318212),(762,140753462083774),(763,9298185943824139460677),(775,1751936540138848260),(776,436895898602283028),(777,1031442526463713481),(778,1787965337157812228),(779,454914145604149268),(780,213862125617198),(781,1823994134176776196),(782,1842008532686258180),(783,7748447747163028619411),(784,68726725238869),(785,136905707946153),(786,495455339551694889),(787,1153052361591742654),(788,163423802254450952530827460612),(789,990910129817165981),(791,140752589545662),(792,3318037),(793,3350805),(794,3318043),(796,3252517),(798,3350821),(799,32040297616812779717844998),(800,252559716987521837668862312452),(801,3350823),(802,216061148872750),(803,14352044320389790793794),(804,217710416314414),(805,14499618272979467206722),(806,222108462825518),(807,224857241894958),(810,17531121665020786085249028),(811,207993875794555023565875363844),(812,3350845),(813,1044958822098583748),(815,2072796),(816,540389003854550648213962006998985543458825),(817,4021840609817693560836),(819,7382818854),(821,3252551),(822,3318087),(824,76169742915970285777748092),(825,14942340130748496445506),(826,14610298737421724516418),(827,1121518367436087446),(828,17613853150384046671744250503820787716),(829,108312969494662),(830,56631425687559),(832,3318097),(833,6913040431),(834,1040449724912705683),(835,37782842978067640652152878),(836,563005485000196132),(837,80273342496875),(838,756685010740740136),(839,1026900988382969956),(840,200667986083886),(841,900800198816596040),(845,954843394345042004),(847,360328106927792153),(848,1134987379439861884),(850,963850593599782998),(851,1035908187637710950),(852,684627416702812184),(855,657604719426961424),(858,8560226109437798326425),(859,1153060607526346952),(873,1139534415078768836),(874,1008886589873487968),(885,99517749035029),(889,139104060448988),(890,810728206269186100),(898,22542538678277),(903,9150634525732254580777),(905,486444288650321940),(906,125354795573348),(908,1220633),(910,1040453574143320232),(913,6912622639),(915,56628204453895),(918,1139534415078375572),(920,144295676136059616366715790664555431067656),(924,76472860084835697019748486),(932,7181320242),(936,1031448572636463213),(944,127007083511974),(947,139104060448981),(948,486444289657053225),(950,16912711733),(952,1031441426616492168),(954,1031448024021803144),(956,1117012568181407864),(957,968382781602930780),(958,712754),(960,47830433603591),(961,1153056759436763291),(962,9445804950009323200717),(964,1116972980930379896),(966,123710025072775),(973,15504023750),(981,1139536614974324900),(988,16912310325),(994,9445746396615218012313),(999,119688268305299409180672066),(1007,828761848245551251),(1009,9298064345537507721318),(1011,46732801155094),(1012,828761848581095557),(1013,828761848581169285),(1014,51682885672982),(1015,32947139744651717431099458),(1016,1153045214430683344),(1017,53332152991769),(1018,118211594543302),(1019,56629546762262),(1020,463922444504735766),(1021,5838675988),(1022,140753462083795),(1023,7859213796492960931987),(1024,40133852315665),(1025,51682885394454),(1026,1153060607123431581),(1027,9445872506202152935572),(1028,434198),(1029,712757),(1030,1031423831812808851),(1031,50583374045204),(1032,122060220809366),(1033,2150158273491421285300415744196626),(1034,959382182841196677),(1035,139104932954332),(1036,60480052568134),(1037,990909030104211609),(1038,140754468774108),(1039,1153045214564942025),(1040,17181941980),(1041,833250051756556328),(1042,139104933036264),(1043,9445872500153563455641),(1044,1139538264443338948),(1045,8707894651363880632489),(1046,1237042),(1047,1013427028241260745),(1048,17181941996),(1049,1819482839444660228),(1050,200118431940677),(1051,1013428127148458119),(1052,16980386012),(1053,140754200109240),(1054,689132662241525788),(1055,990909029768831124),(1056,1153045214430568608),(1057,3557064724),(1058,9150274193224595308596),(1059,32039854985043497655418926),(1060,140754200223928),(1061,101167217746067),(1062,117110337872019),(1063,7933005284632488460420),(1064,120960709206164),(1065,7896039713597162946600),(1066,1139527817807241364),(1067,1153060609338384591),(1068,140754468700365),(1069,140754468577437),(1070,959379434061930643),(1071,139104932921528),(1072,9445854497302006636713),(1073,140754468700269),(1074,47834460618772),(1075,17181941989),(1076,9335052421375286984858),(1077,9445872500154973159629),(1078,46733808001044),(1079,16711950520),(1080,16980386005),(1081,15504023718),(1082,9445746390018014355616),(1083,1153060608398721197),(1084,6789217056979600679048),(1085,9076816019291618558130),(1086,959379434061930644),(1087,7416311777694326096017),(1088,140753059455183),(1089,85772108537880),(1090,9187433413538822389784),(1091,8560320698775009566884),(1092,1044947826982289544),(1093,1044952225297277064),(1094,2040040),(1095,1153060609338491102),(1096,1117007620042850320),(1097,32040039493019930603307012),(1098,109406776270916),(1099,222108462825513),(1100,6912598054),(1101,434214),(1102,463926291520200745),(1103,486444291267928132),(1104,130300517498972),(1105,95668787273862),(1106,109413085282471),(1107,9335160511064878760114),(1108,68725987065941),(1109,122603935899733),(1110,138000387637410),(1111,5838675976),(1112,47833655091225),(1113,1040457421158686884),(1114,10133643272),(1115,454914145604223049),(1117,14026547292),(1118,40134926082068),(1119,328801260268757017),(1120,70126147164337935236169813),(1121,563009333223538710),(1122,1237030),(1123,9076816018191838306482),(1124,8412616116498780954676),(1125,2150190453584585924434241360379908),(1126,1067478469435760772),(1127,10133643284),(1128,563017029335531597),(1129,14698602694),(1130,46732801245209),(1131,53332488560657),(1132,563009333223923732),(1133,68726725247027),(1134,46731995848709),(1135,138000857333908),(1136,9445872497403442266260),(1137,12819218605),(1138,9194119188),(1139,1139538264443338916),(1140,382835108740366361),(1141,5704687641),(1142,756683907134595081),(1143,311321),(1144,436895897662758937),(1145,436895898602676292),(1146,76168082578372321199407124),(1148,53332622876701),(1149,47834460635161),(1150,14966071388),(1151,1677787143),(1152,9999425558),(1153,16980435134),(1154,47834460635158),(1155,3557081110),(1156,47833453740057),(1157,8560320698775009263749),(1158,47833453846550),(1159,29138735923205),(1160,118211594076255),(1161,40134926082070),(1162,60480052314153),(1163,29139004497928),(1164,7674606730971398152334),(1165,1108007568553975958),(1166,7416419872882147139732),(1167,1044961022799618212),(1168,120960574455955),(1169,47834460299289),(1170,118211795779732),(1171,1013420430365892744),(1173,140753462165709),(1174,1013420430366113928),(1175,9076811512392852299974),(1176,1108009218089869510),(1177,1108003719121903763),(1178,1157564204535513140),(1179,59380540940324),(1180,454910297112125460),(1181,140754468946029),(1182,1153045214564835488),(1183,1153045214095073440),(1184,828750302635278469),(1185,828761848245624985),(1186,138001058799764),(1187,77380587336599407157723204),(1188,140754468946149),(1189,463918595878494230),(1190,959382182505652377),(1192,8781690634858913120422),(1193,968391031027835033),(1194,1071984270166999206),(1195,1013430327111630998),(1196,123709488152726),(1198,123709488251030),(1199,77681785940469776760602760),(1200,56631627399206),(1201,463926292795432998),(1202,1139534415078768788),(1203,9076870068535266418886),(1204,959382179284066437),(1205,9445840973306166345890),(1206,807170154874578020768418431015),(1207,109961632784456),(1208,138551888150600),(1209,2150183033198643116711202311913476),(1210,140754200363223),(1211,136904298799288),(1212,712742),(1213,250093509938992624270833991716),(1214,8486403092793753395252),(1215,1153060609338359994),(1216,14942340133497879494722),(1217,98966516506676),(1218,12080873597),(1219,15101296847),(1220,7859263343234412232836),(1221,14831853662),(1222,68725584339012),(1223,1466390),(1224,101167217918085),(1225,262468981064678267941168398340),(1226,46731190542344),(1227,6789217026189180969028),(1228,1153060609338359998),(1229,77380587534779237883355304),(1230,1787965337627713540),(1231,1130538760830238870),(1232,1026940575633997924),(1233,60480052568105),(1234,6510313563),(1236,9150400304462475493524),(1237,5704458259),(1238,712723),(1239,204819),(1240,15571099855),(1241,53332421550148),(1242,139103120842942),(1243,5192923286723219292046818753814569),(1244,6510305365),(1245,9150589481488167305336),(1246,679958),(1247,204820),(1248,129757876101316),(1249,140754468700347),(1250,887303695062114436),(1251,990910129817288852),(1252,56631426072617),(1253,56631627399209),(1254,40878426356972696075192227474720342164),(1255,990909030104211613),(1256,16980582605),(1257,118211594543305),(1258,1139528917520589001),(1259,990909030104211589),(1260,454892702778163205),(1261,7674566196924947431557),(1262,140753059307721),(1263,3726625152843020312601),(1264,27490542338055),(1265,7674750846159742443653),(1267,2751668231),(1268,13429792702690895822924),(1269,409625),(1270,68725986992208),(1271,981901280825409620),(1272,8389484636),(1273,65894058146388948185825332),(1274,1135033008500580391),(1275,117112082825237),(1277,8117535783463230546077),(1278,9999425544),(1279,55531042119757),(1280,4575283472122610548802),(1281,90712461066248),(1282,6789217026189180969033),(1284,262472305868950137102397882384),(1285,262470492148165809933201719312),(1286,1108016365116571771),(1287,6912786473),(1288,1040453574143418569),(1289,25390246441303524251942918),(1290,139104731644126),(1292,7181475908),(1293,76170591758968490734878868),(1294,815235655193903188),(1295,1071984270166999238),(1296,204808),(1297,4899282969),(1298,385046),(1299,9150553451591300604024),(1300,262473817100029646078455365636),(1301,68726255427661),(1302,9076798001594171441302),(1303,4575283473772683313218),(1304,127558852591782),(1305,59380540940356),(1306,65894390187793823386845316),(1307,55531578957860),(1308,563005484866117705),(1310,558506282278404142),(1311,9335169515514481582200),(1312,127008761372873),(1313,2150175605558518084894544728899630),(1314,454917444675936324),(1315,56631627014151),(1316,454903699236519941),(1317,56631627382820),(1318,56631627472937),(1319,129757943226576),(1320,981897982155882520),(1321,1117012568382709880),(1322,8412674679794329354372),(1323,1026937826452086931),(1324,37782842978067640652152873),(1325,116004651442196),(1326,6912548886),(1327,16712007895),(1328,9445872513896452309154),(1329,1787975785739788313),(1330,16712122552),(1331,959382182504964190),(1332,8412697195593711812805),(1333,68916815457832183499653268),(1334,483366),(1335,53332018831433),(1336,7674750867053080666247),(1338,12349513891),(1339,9076798001593969721415),(1340,9076798001593969074199),(1341,959366236432547868),(1342,7859209291242790887558),(1343,968391031363379333),(1344,8560226111637156855941),(1345,70126110207819738898407560),(1346,1108012517094400198),(1347,55617265986633110162939977),(1348,454914145603756037),(1349,1044949476249747589),(1350,70126110207823587592184006),(1351,959382182505652371),(1352,140754200477897),(1353,6308945942),(1354,8117490718327281189009),(1355,140754468643021),(1356,6912548889),(1357,53331616145476),(1358,385049),(1359,119859250946199),(1360,53332622778385),(1361,563005485335814217),(1362,936836693155184655),(1363,6308945945),(1364,1139534415078654100),(1365,454910296508121096),(1366,1108003719927357575),(1367,16712007864),(1368,63778253305456582278062212),(1369,6510313559),(1370,6308946005),(1371,828750302635262087),(1372,247610980104290664207699984388),(1373,1044961022799421613),(1374,810739199237718068),(1375,1062977070912282788),(1376,685850821877394178768682688578),(1377,16711983288),(1378,1108003720128938134),(1379,6678478045741919027240),(1380,2150158270771006118238528630726660),(1382,454917444139032612),(1383,1031445275242807497),(1384,1153060608667295957),(1385,1153051262550024393),(1386,68725987041367),(1387,1153045214564786336),(1388,81918515552281),(1389,1049438230926401684),(1390,382851052867067929),(1391,127008962699465),(1392,9224480049372071608498),(1393,1237045),(1394,120960574963845),(1395,46731190542358),(1396,1121520017173348512),(1397,22541666254865),(1398,68725986992195),(1399,887310293809660038),(1400,29139004497942),(1401,17181941965),(1402,70126220951342272520454278),(1403,950360688592978068),(1404,51682885672985),(1405,136351858229289),(1406,1031442526463664276),(1407,990909029500035205),(1408,14026547294),(1409,1108003719927685270),(1410,1153058408234393753),(1411,9076843046387410657481),(1412,1067469673342738564),(1413,136904768757944),(1414,1153058410314768537),(1415,1013431976714305681),(1416,9335065933273747423377),(1417,75319298277412),(1418,1153060607929000084),(1419,7416419872881677353108),(1420,1153045214430617760),(1421,1031441426750709908),(1422,1139548160517644445),(1423,1013427027905642644),(1424,1121514519011123350),(1425,995412079304810661),(1426,434201),(1427,1153045214564393105),(1428,1139534415213011092),(1429,1153060609606656093),(1430,2072669),(1431,2072805),(1432,9150490359409638965264),(1433,117112082899092),(1434,2040009),(1435,127008023134415),(1436,123314344747336099095494722),(1437,1139545961628704990),(1438,56628204609558),(1439,16712007905),(1440,47833453633555),(1441,8560320675683117637768),(1442,495452590436966473),(1443,1121518367436087431),(1444,1044928033423917065),(1445,139104932921559),(1446,136904768757975),(1447,98530332314965985013850118),(1448,9445746397716004708505),(1449,990909025943101573),(1450,47830433693704),(1451,1139541011276013700),(1452,140754468700333),(1454,6912925737),(1455,1139528917520195737),(1456,1044948926493917320),(1457,1153045214094631057),(1458,423386199231766547),(1459,16912310364),(1460,66498779337645340180627590),(1461,999919528229519510),(1462,5838782483),(1463,7932928713543084351635),(1464,959367887847833753),(1465,564567156693471053444235296900),(1466,13429788187545255379012),(1467,981897982155816976),(1468,139104932970718),(1470,1013428127752831126),(1471,9445746397714998100125),(1472,122060220211335),(1473,252563344724350999821138575364),(1474,10939580516),(1475,6510329933),(1476,8412679160296561352741),(1477,9298059812248247607377),(1478,1008926177124515936),(1479,9445872507302469804233),(1480,262470492037476332790507159556),(1481,454892702778335252),(1482,8154384229017440518280),(1483,7859258844035449143429),(1484,8191322730618124664967),(1485,163423802254450953630540414980),(1487,1067476821644779680),(1488,17614096571487847391846150224063021060),(1489,990909029500002437),(1490,5838905369),(1491,9076870067985174806567),(1493,9999654948),(1495,959367887847686297),(1496,9076870068535266394247),(1497,2150187984958800258232302042628102),(1504,2150170653798360943369593620054020),(1505,5839044633),(1506,1139534415213011140),(1507,1139534415213011077),(1509,414377899526103077),(1510,224857241853998),(1511,8560226109437932413073),(1512,6912622633),(1514,88255311515560969450618884),(1516,32038969451236722374393860),(1517,463926292795433001),(1518,454917443333464069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752866,get4 s2752866 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752866 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ac07b87810c39 0x17160a287fb02ae 0x69c35582470d0d 0x171436e80d1000a) (w 0x12541a78439090e 0x20420f8451000a 0x3442e286ca81a3 0x107c2288495069e)) (q (w 0x19e2068c0050102 0x55c364878100f2 0x14ec09e88fb034e 0xdac1f880f701d2) (w 0x1c2447d838908ae 0xf3c06886e90f92 0x20420f8439090e 0x248c37440d1800a))) (q (q (w 0x34604080d108aa 0x123c0688b2d0101 0x2604123864c81a3 0x197c3e445d788a2) (w 0x1afc3be82510bae 0x1afa316c4390346 0x1df412885d7091a 0x454316865f0f92)) (q (w 0x9dc00284390dfa 0x81a246c0070e82 0x1efc04f81d30a4e 0xfc440982c70f26) (w 0x26b420481dd01f6 0x123422989791126 0xf3c3a08277028a 0x123c040841f000e)))) (q (q (q (w 0x1ac2103c0d1000a 0x1df412885d7161e 0x6940038439090e 0x123622a80070dde) (w 0x6a435682970bad 0x22ca316c455034a 0x9c398467983a6 0x114420f82c110ca)) (q (w 0x1ae2362c9050102 0x9442eb86c5161e 0x45448e877d1126 0x123413b8145079e) (w 0x10e4228862d091e 0x140688207090e 0x5fc37b448d8102 0x9442eb86ad0d8a))) (q (q (w 0x18b4246877d1126 0xf3c22a8451028a 0x123c0408439090e 0x5fe10380d1000a) (w 0x20421c80070a81 0x10e432f8708891b 0x2ecc0f388468a83 0x94407d83f11026)) (q (w 0x26b4449840900aa 0x114e22989790efa 0x107c1e781a50a82 0x140a284950102) (w 0xca408187948a83 0x38c01383cb123a 0x102402a85890c52 0x25e43be89ad07e2))))) (q (q (q (q (w 0xf3c22b836706d6 0x9dc0a28151000a 0x514246854108a6 0x34424a820702fe) (w 0x20420f83cf000a 0x17141a740d1891e 0xe24040841f08a2 0x14fc0fc417f91f6)) (q (w 0xe2409e841f088a 0xf2c0d941f991f6 0x3cc22b89eb0b12 0x107c21c83cf0ff6) (w 0x7e43ac88fb0712 0x2043a786d102fe 0x69429d417f81a2 0x111c22a87590de2))) (q (q (w 0x3440408439090e 0x123c3ac408182fe 0xbac18e41b381a2 0x5140c4840912fa) (w 0x171c0038735079e 0x121c04087650bfe 0x202c06881b302fe 0x34609b8af08103)) (q (w 0x31e063859b074d 0xcea0bfc3970bdd 0x157440c41b38a5a 0x81e2fe8b5883f3) (w 0x5c010801d0045 0x2060408ab486cf 0x137a10ec21d0ec1 0xe7c194436b837e)))) (q (q (q (w 0xf2e117826e874f 0xf0c229c52d0af9 0x12363e783ec88af 0x14fe0d281a90d59) (w 0x2e82221c01d0885 0x3dc30e45418582 0x74c25945c581d2 0x72e0e5825e8967)) (q (w 0x1f5415f86790f99 0x1d1c29b8535168a 0x97e15c80070102 0xfc43e680e301b9) (w 0xdac55c40dd9432 0xdae071802f04ce 0x1fec3e182fd0dc5 0xd14299836b091e))) (q (q (w 0x1e6415c82530efe 0x163412680dd04be 0x1c3a385370a72 0xbf6040875f079e) (w 0x51c204805512f1 0x1f3217ec3cf05fa 0xd160df81d30692 0x9dc37186eb0ff5)) (q (w 0xf3c29c858d049a 0x1d7c17e83450a6e 0xbf604080070e8e 0x146c16384b30f99) (w 0x97c3ea87991706 0x101406e84f70572 0x51c2c6824d04da 0x14e41e787ed0282)))))) (q (q (q (q (q (w 0x1dfc29b85350696 0xbf457c86e304ee 0x1c04087470ebe 0xf3c29c80c8800f) (w 0x1e04080070a6e 0x2082040c48f1151 0x159428340c98bf6 0x50609e880081bb)) (q (w 0x127c24c846f0ef1 0x152c29084ea84bf 0xbf62958b0a84db 0x1a821a2c5a50c45) (w 0x217a1a4c093010e 0x104584434b8a56 0x165413384ed09d6 0x17ec43040418b22))) (q (q (w 0x73c111436b8b4a 0x1016132826b04aa 0x12ce22f846f0041 0x225228dc04b0105) (w 0x16ac59d4539873e 0x127c3bc45658ada 0x133c136458d8932 0x11f6215847c8baf)) (q (w 0xede22f84b3076d 0x187622e846d0805 0xc5a316c06f02a9 0x19e619d833f071e) (w 0x211a356c59109d9 0xfc235cc4510882 0x1a442a344d989b2 0x1b164a587d88d23)))) (q (q (q (w 0xbf2372c3bd098d 0xbdc5c842fd84fa 0x11b43bc42f785f2 0x9f41a542f988ba) (w 0x169413e86228697 0x145428e87ca8c47 0x132c0e184de8e63 0x17c41cd89988eef)) (q (w 0x157448a45f18b8e 0x150615485408eff 0x142a389c8630e25 0x25dc3a947d78ac6) (w 0x158c2be47ed8eb2 0x13a42ac84ec9027 0xb640eb84ec8ab3 0x175e0e985d690bf))) (q (q (w 0x8400b801d0d25 0x1f5e18187d690c3 0x88a409c3b11025 0x92436348658aa6) (w 0x181c2c789489127 0x218e43184dc912b 0xafc56e48b38872 0x23de2878abe9173)) (q (w 0x271247dc61b0a91 0x12845b54905807a 0x1f5e28b87d6922b 0x2d8a42bc5ff10ad) (w 0x182c41349238c0a 0x24a63068ad6904f 0x264a4a7c517160d 0x14314495b855a))))) (q (q (q (q (w 0x26061548ab88c53 0x2e0a4c9c0051735 0x29d420249998556 0xaa61548972880b) (w 0x2262155c2ab05ed 0x9dc26d42f783ce 0x9942d083f889b7 0x26da44cc12308ee)) (q (w 0x14544464973857e 0x26de13d886e934f 0x169a4e2c07d16a9 0x172c43249e58bf6) (w 0x15f2432c5e50bd2 0x5622b5c3b10ad6 0x165c2f3407980f2 0x20a628f882893f3))) (q (q (w 0x1df2503c0890679 0x3cc3764a17849a 0xa942f84a3b8d9a 0x29ce2ae89a28be3) (w 0x60a55ac08d02cd 0x17a447085cb044e 0x3cc3774183832e 0x3f438045cb8d9e)) (q (w 0x11c40c185e481fb 0x169441241838c16 0x1e3401089f2904b 0xb8a3c6c49f0932) (w 0x88a195c32b06e2 0x15844aa48e19386 0xada4aac1b9037a 0x270e00e8021002e)))) (q (q (q (w 0x110a4f9c60b0b6d 0xffa55cc46108e6 0xb844858abf807e 0x1bb423b869a9217) (w 0x2b2e00f80150036 0x2b7622e846d13dd 0x14462678511110d 0x2be623084730ef1)) (q (w 0x2c1e23484710df1 0x1932584c5970bc9 0xdc41724b0b852a 0x7401082b0968b) (w 0x2d5617082db06c2 0x29a401082b507f9 0x29a61b0801d002e 0x101a5adc8b10f39))) (q (q (w 0x121c5534b63879a 0x1184239840296d7 0x2e0e226884696f7 0x2e46085811b0da9) (w 0x1b4a0a3c14713c1 0x841b082b50562 0x1adc1de801d002e 0x11a442084c71632)) (q (w 0xb9436949e18c16 0x147c06f8b1a9737 0x9a206fc54b05aa 0x164c2ca881503b6) (w 0x11841ec83f6973b 0x2cf61278b3c9743 0x6f41b083d90b45 0x23341fe4ba98376))))))) (q (q (q (q (q (q (w 0x238e10a88e2975b 0xfda5d9c56716f1 0x17862f08ae5119a 0x178249dc93b0eed) (w 0x252a2f0c58f0b26 0x27943704bb58b16 0x2a4436b81450ff2 0x27962d28b0d091e)) (q (w 0x140e0de85030e51 0x150c1fe82b90ed1 0x38c56885e50b32 0xfda389c4690e26) (w 0x207c35b4bb78b32 0x6225dcc4690932 0x1c4c2214bbb8932 0x11a44c349a19342))) (q (q (w 0x15445dc89a1177b 0x6a44f049a195a2 0x2efe23482dc9773 0x6240f9c48703e5) (w 0x2f262e38bdb0f82 0x4745ce81f3111d 0x13e42b38bc90f26 0x11845c687410f7e)) (q (w 0x223a27cca970cbe 0x1b74141800916d6 0x11845c6856709f2 0x2592004ca970cbe) (w 0x47439644f99202 0x1cb44c38ba896d7 0x164c2cc837908d2 0x47440d8aa9100e)))) (q (q (q (w 0x4445d64bc988d2 0x62c40f817b0026 0x2ef452883d90932 0xa0c10b8a970ece) (w 0x85e23488051792 0xa0c48084270e59 0x2daa213c13d02a2 0x202c3ac49018e5e)) (q (w 0x2a4c24387fc975b 0x2a4c24384da97a7 0x136e5d6811d028a 0x54c0718bd307f1) (w 0x2d644708569027a 0x1d625e9c6dd0e42 0x8b458540d181a2 0xe440c44bd78f86))) (q (q (w 0x80c49b857d0f82 0x9542a18269037e 0x2f5c2028a611062 0x38c0ab878101de) (w 0x4f42e3877302a6 0x2e32101c5670e42 0x29a2202c46108e6 0x1e0635b88070aa2)) (q (w 0x1fea49bc3bd0979 0x4445b94a6181c6 0xf640c5817b0026 0x38c3fd86a896e7) (w 0x29a400e8021023a 0x201454b8b73002e 0x11a45ac88e10436 0x86c2b484568437))))) (q (q (q (q (w 0x86e2348b5911c2 0x23862348ae51735 0x29a60f182f11211 0x23825b9c0d5024d) (w 0x166436948e18b32 0x49456885e5119a 0xe41ce80c48da7 0x233448284bd0356)) (q (w 0x201c55483b31632 0x1b4a3c0c4690f02 0x2d643c046d388d2 0x2d661b082b48f03) (w 0x1df22b2c49f0ac9 0x1d625cdc145176a 0x113425840098012 0x202c004444d874a))) (q (q (w 0x204a004c2c90b62 0x2c042bd48138a2e 0x2643380089603 0x1c325dacbb70bc9) (w 0x17f40044bb794ea 0x2f5e1788bc28013 0x2f7e29382d50671 0x2f861ba837109d1)) (q (w 0x1f043a0818d0eb1 0x268630589a097c7 0x1d743ad8bdb0ea5 0x1c4c36f4be58e6a) (w 0x2f925f3c60b0d9e 0x26861648be31342 0x1b7a5e4c60b1791 0x1b5c36786e117b6)))) (q (q (q (w 0x242d88bc9084e 0x2d8c27c4bc99342 0x13e6234881f090e 0x1cd45b1c29b0ddd) (w 0x202c5ae875c97cb 0x13e2413c82717ca 0x1b4227cc60b027a 0x2f8c41384f917ce)) (q (w 0xa0c4cd48278592 0x24234860b16d6 0x2dae2d88bc9104e 0xcf4366816316e1) (w 0x1c5c1e1884109f2 0x1c3427d8bdb05d6 0x182c26581e30e26 0x1c2c392872908d2))) (q (q (w 0xb245b581bb0e42 0x182c2d8821682c7 0x14bc41385b1084e 0x2efc00485b102c6) (w 0xbc445f41638012 0x154408d82e4842f 0x109e5688b15176a 0x2c2a27cc11b0301)) (q (w 0x16c19a452f81de 0xb2426d4827867e 0xb240b186dd0bfa 0x182c234842689b7) (w 0xbac243840a884f 0x182c213831d103e 0xc7626d816308d2 0x1b443058bbd0435)))))) (q (q (q (q (q (w 0x58c18e86cd1016 0x494354421b89b6 0x1bf410180d0863b 0x17f45e98477080a) (w 0x34616487bf02a2 0x80e1d883b9002d 0x58c10d887101a1 0x86e017832482c7)) (q (w 0x58a205c3d516c9 0x19c1894163965e 0x2eb2213c5050a0e 0x93413244db8592) (w 0x2b4608e82770efa 0x2456880d10db9 0x34643882c909b6 0x34400485d709b5))) (q (q (w 0x260688bbf02c6 0x1f443a58bdb0fb1 0x1d02068c0090f3a 0x29a43c941638592) (w 0x92c30c865089b7 0x182c38987d08baf 0x2416487c68ca3 0x16ec4f286dc8e27)) (q (w 0x58a4f2c9a10e26 0x27962fe89e514d2 0x1f642dd88af0dc1 0x16ec370807d0012) (w 0x26843a280090fb2 0x27943ec860713ca 0xb243c949e58012 0x1b4c3c049e593ca)))) (q (q (q (w 0x268440280d10b76 0x279430589e508d2 0x1c4c068c6070b4e 0x240432887628b4f) (w 0x1d2a328c0090e96 0x34432886e716b6 0x11ea2d3c5a70012 0x12742084651885e)) (q (w 0x1c4e0d384c28da7 0x80a3c0c1c31599 0xf5c208490191a6 0x14dc29a84f69343) (w 0x279615f8a188a6f 0xac22b1c56312cd 0x77c1e249679516 0x2b4630687c8878b))) (q (q (w 0x13e61ff84f907ed 0x1ebc3e987750f3d 0x22942824b0b8f92 0xafc51948a58a0e) (w 0x5ee10f817a962b 0x2d6e22e85c90bc9 0x2d960ab8a79064d 0x2dae0dd81bd0b45)) (q (w 0x1d5a0bdc01f02f5 0x1a6a5d6c755000e 0x2efe0048bbd800e 0x7c00a801b0e3e) (w 0x2f4e18084109793 0x2f4a5f1c3970af5 0x1c4f74bd38936 0x167420849ef801e))))) (q (q (q (q (w 0x2cee2d68b3a97cb 0x2f9e1c7801d0629 0x267a369c5ad0da5 0x440a6499f8b1e) (w 0x15b41868a1e97d3 0x55c013815297d7 0x2fbe14b864897db 0xd5e2d6849d06ad)) (q (w 0x54c0ac80491451 0x19c4394bf19512 0xac4ad4bf38f36 0x5641fa83ef0092) (w 0x13427d4bf582a6 0x2fde52381570096 0x6725fcc2471415 0x2fb40ab82510096))) (q (q (w 0x26bc512827104ea 0x16542d08410833b 0xacc15a841097f7 0x1a6c4fd802297fb) (w 0x27ee21c8447089e 0x2ffe00380090f45 0x1e063c085871271 0xc1c0dc81bd0a11)) (q (w 0x100a284c71f0b5e 0x259a600c4a30942 0x16bc3428335155a 0x245d64967860e) (w 0x117c1b04aad8eae 0x301653686449807 0x1912603c2fb0cd2 0x19f434e827304a2)))) (q (q (q (w 0x301e0038c070abe 0x25460de81b912a1 0x1bd2604c6011075 0xd1c53a8733053a) (w 0xd1e00f801b002a 0x5413d889b0de9 0x140c0f1801f0036 0x7c1a3827d0d1a)) (q (w 0x1b34397801b002a 0x140e2a588f6868f 0x300a53ac3d716d5 0x20f41344c0388de) (w 0x6ec14e829f0e1a 0x30363998c0b836e 0x5400f801b177e 0x304638f8c0f800e))) (q (q (w 0x303453ac5c714e9 0x6c00f80150d36 0x2cee24e8b3a981b 0x62442d84a106c1) (w 0x254418685c70bfa 0x694601853a9827 0x1ccc4548721093a 0x14ee4a8830d1826)) (q (w 0x1ccc59d88f90e41 0x7c29d8023053e 0x285229dc01b002a 0x4541344c138b5e) (w 0xa7c376829d0e1a 0x304c39981b70376 0x16bc606853b090e 0x1ca42b087291822)))))))) (q (q (q (q (q (q (q (w 0x2ea62e68ba88a77 0xd1a284c5170a11 0x6ba606c6cd181e 0x16b453a41af870e) (w 0x303e14d802294eb 0x302c3998c1196be 0x6c00f80150d36 0x304e28f88869817)) (q (w 0x5400f8c0b0d49 0x28741344c0b8036 0x6dc0dd8c0b0e1a 0x6ec1344c0b8036) (w 0x1c8260ac70d036e 0x86415283570c22 0xa7c39986a5043e 0x6c00a801f1816))) (q (q (w 0x16b42e38b6b079a 0x8c14f87330d4a 0x38c00d8015003e 0x303460a870d022a) (w 0x128c1b04c158d9a 0x6dc3d54c178942 0x17f442d47ab837a 0xa7414d87330dda)) (q (w 0x2dc1b04c19982a 0x2d6a60dcc170b5a 0x307e1b08c1d8c16 0x126c1448ae30825) (w 0xa2623881a5183e 0xfbc110c0ed0441 0x4ac0f48811079a 0x2ce460b88091136)))) (q (q (q (w 0x193c32487110702 0x1bb414487210e46 0x302c14e87330536 0xa4c395824f0a76) (w 0xd1c60686a51832 0x5400f8c150d9a 0x4ac60d42898036 0x1a9460c8c151012)) (q (w 0x6c00a801f181a 0xf4c1f742898512 0x6f40db8c12868f 0x1b361c783148a77) (w 0x1bb63868a7b04d1 0x247e0de81b7123d 0x2ea61ad83551751 0x1c32605c0f90f01))) (q (q (w 0x303607180f904d2 0x13da609c1b70376 0x11ac1ff44f792da 0x246e24e891a92db) (w 0x6ec14e829f0dd9 0x18aa376c1b70036 0x116c1b04c1588d6 0x161c4594c1788ce)) (q (w 0x30662d484109167 0x306e07480f70c35 0xff260cc49d1831 0xff621c844f14f6) (w 0x36253dc49b01b1 0x46c1fd4c1f892e 0x308e22a8a049843 0x195a612c0cf04e1))))) (q (q (q (q (w 0x309e00289ad174a 0x139e59984e707f5 0x112e1d2844b0961 0x158a614c48f154d) (w 0x10c55f4563861a 0x2c6c16a8180957f 0x30b628e85be9857 0x131422d846717cd)) (q (w 0xe842584be78982 0xe5c1cd8412985f 0x30ce03e8b649863 0x30d623a8463002d) (w 0x24ba54fca9f0325 0x2c5a497c5af061a 0x119c3724b1784ee 0x23fe03788fe986f))) (q (q (w 0xf12547c3db151d 0x210c07380f50532 0x912073c24f04e6 0x28944234c3981de) (w 0x12b41c283aa9877 0x8944824c3d8962 0xb361b282cc844b 0x218a482c60d1859)) (q (w 0x2da431c3f10b0e 0xb5c6104c2d892e 0x30fe23183f89843 0xfe24b6c11712d9) (w 0x2d2a620c3db0222 0xe44c44c438a52 0x25b455b816f07f2 0x27a24c4c1a508d6)))) (q (q (q (w 0xe8433a8a390b86 0x12c434a8447074a 0x12c22e1ca63088e 0x1b4234ac44706d2) (w 0x52420b49e982b2 0xd441ad848094c7 0x28d41808016956f 0xe441b98402946b)) (q (w 0x20f41fc4c458856 0x20f61f18439089e 0x2cfa58fc2db163d 0xe3c2094c478a3a) (w 0x126c58c84bd02be 0x24f624f893c9633 0x14a43ae897d1395 0x1cd4623875b0a2a))) (q (q (w 0x12743ab8b3f05fa 0x311e0a486f492fb 0x2c9c35982490e69 0x311a4bec97d05fa) (w 0x18344be4c478296 0x296052850c92fb 0x11845bc84a30805 0x274441885e50ae2)) (q (w 0x1d942fd89750b8e 0x25d6295827e8ae3 0x209459a852b01a1 0x3462b887570eca) (w 0x15c63b285fb10cd 0x14742db40d181a2 0x25d459f48258b4a 0x27464e88c0090cf)))))) (q (q (q (q (q (w 0x11946008bb30805 0x4c44df4bb388f2 0x17ec2e385e51766 0x2eb41a586d10eaa) (w 0x1d725d9c76501a2 0x274428a8b7914e6 0x15c43ad85a50b6e 0x2eb42fd8bb30e6a)) (q (w 0x100a068c0d10eca 0x181c548457188ca 0x2d2e2958b4a93a3 0x15c25d9c011024d) (w 0x100a2b8c86508f2 0x2d6c49f861d0dca 0xecc1de84029893 0x178429589f29897))) (q (q (w 0x31360d384c68bc3 0x24fc5bf83b70981 0x219e4be8866876f 0x301a5bfc2f50649) (w 0x9640704c4f85ee 0x36e06d85a281c3 0x270212cc5af0ac5 0x31465aa85638a9a)) (q (w 0xc52629cc011021 0x185262ac8d30866 0x22ea62bc07300de 0x31663ac88bb8872) (w 0x2ab425b84b91891 0x2fcc1894c4998b2 0xf141394c5b8f36 0x260a62ec58b07a6)))) (q (q (q (w 0x12dc25c8c45076e 0x31243b288bb0eb2 0x260e3fe87f4876f 0x1d5462c845b1895) (w 0xede1db8757000e 0x117c3aa8131101d 0x12e4494480f88b6 0x12e61db8763188a)) (q (w 0x1d644be8439101d 0x1d6462583b70ec6 0xe4c1c78982901f 0xc6427f8b3e8727) (w 0x24a425c87529253 0x10b421988d30bde 0x203c3ab83930806 0x31143ac84b70b4a))) (q (q (w 0x22ec1db876306e6 0x10ce1648756885b 0x11ec25bc5a91341 0x12e61b9835b071e) (w 0x12d235ac52d0d69 0x19f439344b588d2 0xbe01782a88cfb 0x13d2154ca350825)) (q (w 0xf342c3841105d6 0xf5c4ea8c5289eb 0x174c0688763155a 0x203e04a8ab08e4f) (w 0x12f245dc5ad1429 0x1d6449a83c30c3a 0x23e442d86f09253 0x300439387590eaa))))) (q (q (q (q (w 0x121c20685fd093a 0x174c0688763155a 0x20642ae88ba881b 0x1d6c183875d05d6) (w 0x1d8c556840d165e 0x114a206c5d301a2 0x12744944453878e 0x2ab43ac85ad10ae)) (q (w 0x1c9e2e980d10ec6 0x1a4407813113d1 0x100c1ef8377066e 0x103438688d30822) (w 0x1d8c1db8aad0b5a 0x2dec3aa85d301a2 0x4c62fe85c70bca 0x8fc098870d0ae1))) (q (q (w 0x1d8c55689b51176 0x4c62fe85d301a2 0x154425684390bd1 0x17f409884871802) (w 0x174c0688763155a 0x159c45d41318e4e 0x3443b18aad0262 0x1d8c55684a30ba6)) (q (w 0x4c609885d301a2 0xede2b384a31175 0x734160802d07e1 0xaee15d88f2839b) (w 0x12f212cc50f04b1 0x187424e8c1d1896 0x174c0688763155a 0x26cc500440d8bfa)))) (q (q (q (w 0x12c41c283a5113e 0x2dec3aa88c9095a 0x10343ac865f0872 0x1d6c09887530e9e) (w 0x13417f45718ba6 0x12aa30ec3230652 0x23c4ed44ab8742 0x131421684c08e4f)) (q (w 0x3dc4ad83ec9193 0x2ae18880aa91e7 0x24a6045830517bd 0xf5c18485ad082d) (w 0xcdc21683f6926b 0x16b406c8c01059e 0x1d4c184893500ae 0x11ac4c2493587ae))) (q (q (w 0x46c4b449db8eca 0x311c0ae8b5292d3 0x5745e389da82bb 0x276e1eb895d188e) (w 0x10e435988d70ea5 0x311c0ae808d012a 0xf5c47e881082bb 0x21440ae88fd8872)) (q (w 0x2540aec6f50216 0x2a8249ac753126a 0x2145c086b3090e 0x25a40ae4935926a) (w 0x1d620aec3d7126a 0x6620aec15d13b6 0x29c0d180cb085a 0x5ca053c11b130a))))))) (q (q (q (q (q (q (w 0x2d40d0819b0852 0x91c32686350c36 0x26140c280a70d66 0x1d3c138825104a6) (w 0x211a053c0250ebe 0x57405340b58916 0x2dea053cc470256 0x29c3b28ae5076e)) (q (w 0x1912053cc4707ae 0x1d7c2af869d052e 0x8dc2b8876505de 0x2c0c265881912c2) (w 0x105c175895d0eb2 0x134c1eb80a70b5a 0x113c2b8876482e7 0x1acc08386f1095a))) (q (q (w 0xc1c18887531542 0x1c3426981730eba 0x16b4581841702ba 0x2044243895d0eb2) (w 0x299a0aec0a707ae 0x2c0c0ae875b16aa 0x121c4ae87590b5a 0x29c1eb88110942)) (q (w 0x576114855a814f 0x2d1c33b80d50565 0x645d94173896e 0xfdc06b84368333) (w 0x1d7c3a7819c81af 0x1b4409a80a70da2 0x17f454b419b814e 0x8de0d384be8343)))) (q (q (q (w 0x1d8c446897514c9 0xb8a214c5ad014e 0x210a216c03d06f6 0x3d648780f50052) (w 0x3c636d80f10df5 0x1742227c3e110f5 0xa7c37c43e187c2 0x18d61ee88a68ba3)) (q (w 0xb7e0eb82df09dd 0x1b6a2f3c4730bcd 0x21ee36c8677800e 0x1cf4453c0070e7d) (w 0x20d634c8834921f 0x1eea49acb5509d1 0x6624edc7ad000e 0xf641fd83f708c6))) (q (q (w 0x227e15f889e93d3 0x285622d84670885 0xcea18ec1110639 0x299615982b10a2e) (w 0x152c4e08b230a05 0xb162c582c48a07 0x29d4533c6ed0e65 0x299e5df8a66952f)) (q (w 0x5400f8a970e3e 0xc044c14a978036 0x127425e8c030ace 0x2fd2558c6050786) (w 0x27b434a83850dd6 0x2ac439084471152 0x1c3401180070d4a 0x6ec00f829d053e))))) (q (q (q (q (w 0x1cac0db801b002a 0x1bae54b871b0512 0x6dc2a5851f09d5 0x2cac1f74b23837a) (w 0x2dac31a83cd06c2 0x1c35281bd0376 0x2cae00f80150036 0x17f435285ad076e)) (q (w 0x2d4e00385c71826 0x2a5c38d86eb0e66 0xa2400d8015003e 0x1c6c6098b2a8dd7) (w 0x1a942d68a75076e 0x7c2e38bbf0bfa 0x1c2a54bc01b002a 0xafc28c82eb117e))) (q (q (w 0x2e144aa856112a2 0xd0c40c47298e52 0xeb4194434392c2 0xfd41e9844718ae) (w 0xbd42e280791272 0x192c33f869d0686 0x132c0d78675069e 0xbd615f8a2b1472)) (q (w 0x8c21c83c90e25 0x1e414f83f50d5e 0xfd42238721093a 0x303400d8015003e) (w 0x23621a1c1b70376 0x6f60de81b70ea2 0x1c8424e81a7161d 0x8c0de8439088e)))) (q (q (q (w 0x304c03c829f0d5e 0x6c00a801f0572 0x1cac39482f50e4a 0x8cc27a41bd8e22) (w 0x26cc34a83ed0d0e 0x17ac39084471536 0x1ca40de83430c0a 0x2a5c399872b0e22)) (q (w 0x1c6a0dec5ad0e2e 0x1ccc0de82f58dda 0x1c17a41bd952e 0x2a5c39981bd0e3e) (w 0x309a0dec2890dd6 0x1fec13a8bed00aa 0x246a17ac13d1786 0x10f452143438b5a))) (q (q (w 0xeb65c384ad095e 0x24e227aca770649 0x18ec3078c1b07a6 0x17ae03780730c6e) (w 0x1bd233fc8f307e9 0x119c3bc46eb87be 0x4f413a471188b6 0x1c962348adc8e27)) (q (w 0x16f2202c4690809 0x47418e45bd8b52 0x1ca61ee8c1e863b 0xe4a395c3df14c5) (w 0x128c4c143938946 0x12e61c884b88ea3 0x2fe2479c1b912cd 0x2c0c4e6491b841e)))))) (q (q (q (q (q (w 0x246e48d884692a3 0x31724b3c9f117dd 0x3e443142ad855a 0x260e1e1834c90c7) (w 0xfb41f789f1005d 0x27361688562805f 0x290e30285cd1775 0x1e92528c9dd14a1)) (q (w 0x29de3d98a63800e 0x5640ab81390b89 0x19d41a7866115bb 0x1986222843b088e) (w 0x2c3e0a4814b0da9 0x2d42143c28704e1 0x26dc3a94b2b88be 0x16b424e80d8936f))) (q (q (w 0x116c233886096a3 0x2486087892096d7 0x14140eb832b0af1 0x270447b84cf0b5e) (w 0x14745a6432b8a1e 0x1fec60d889691ef 0x243d34b7b80da 0x2439e4bb3800e)) (q (w 0xb341924bbb8e9a 0x2c3406842cd864e 0x2fbe2948b4c97bf 0x96c59f897510dd) (w 0xa6c384497582a2 0xe4c0f28b2b17f3 0x180c26084c506e6 0x2fe2600c6e9093a)))) (q (q (q (w 0x30063748c01034a 0x17bc46fc4e711bd 0x2d1c19684ff14fa 0x16a439983d7096e) (w 0x2cfc068849d0c06 0x303645e879e865b 0x21bc13c874d17de 0x1c240798c1f81a2)) (q (w 0x88a613c32d0f5e 0x17cc3c1823f11c6 0xf742e6818b0bde 0xe4c2d4873303ca) (w 0x8fe301849d097a 0x180c622c49d126d 0x9a40c8823f1893 0x44068827903b6))) (q (q (w 0x1ba40a688e312ea 0xf7c0af85f3104a 0x30645fd886f0b32 0x180c2d484b70826) (w 0x3cc3844191893a 0x12f43a6846f181a 0x2d1c3d785730a56 0x16a42f78b3f09fe)) (q (w 0x6460c88603093a 0x16a43748c0117bd 0x14a456945738c06 0x64402384bd06fa) (w 0xd542b9849d0c06 0x15cc4ba8c26808f 0x25740a68c490966 0xd440238599046a))))) (q (q (q (q (w 0x11e2b98151093a 0x21bc13c82490e99 0x1b242b9897501a2 0x7941c984c5034e) (w 0x64624e860308be 0x15cc24189750659 0x25d460f42358322 0x8d422d87af01e6)) (q (w 0x8fc2b981910e12 0x13041b984c48323 0x12740c88047046b 0x315c5bf40478c06) (w 0xf4c0d7867512b6 0x14ac59f419187a2 0x202c5ef423f8e9a 0xd562a08324865b))) (q (q (w 0x11c3de85a50659 0x15ce1de81e4865b 0xcb62538ad10659 0x2cd43ed8a690f3d) (w 0x8fc02387bd134e 0x2a32023c32d0dd2 0x63a11fc33506ee 0x78c3fb432d90ea)) (q (w 0x18dc4d7860e8fef 0x132c525802d17aa 0xf6422d8ace904b 0x1fa608c87e890eb) (w 0x6242f78a730fb5 0x18144a285ad093a 0x1d3413581d70fa6 0x46400387bd0fd2)))) (q (q (q (w 0x46408486a08fd3 0x90612080c492eb 0x23d6071811511e9 0x1a8204ac0950ce1) (w 0x2f3a338c08d010a 0x5243504a8d860e 0x116c40d4ad18296 0x181425e4b4787b2)) (q (w 0xdc40a28a93090e 0x2c3de811d07fe 0x13942ad4b7f88ce 0x238c1fd857b0afa) (w 0x127c2b385f50ffa 0x79408e83b30c0a 0x13963e48b4716fe 0x24740b787ff0691))) (q (q (w 0xa1a3ffc11d04ee 0x122c42388110256 0x12b454d83a5090e 0xf5c21c82b90962) (w 0x1ef4121800b12a6 0x1d343c587e10592 0x24763cf84e50ffe 0x2dfe124887f0d91)) (q (w 0xb243de8a7f15a2 0x4743ff874d123a 0x23f400547ff89ca 0x23f627282c90f7a) (w 0x1ef44a9814b15dd 0x57c272811d0592 0x2f42272c7ff11fa 0x1c741f687db0b16))))))))) (q (q (q (q (q (q (q (q (w 0x121c2488a0b06ca 0x1f844dc84b1095a 0x1e7c00387bd0f16 0x1c223ffc74d0492) (w 0x1b24224809b10f2 0x1e7c3a682490ffe 0x2c5a43cc4e50f5e 0x1ef408a87eb15a2)) (q (w 0x1fae27287af000e 0x27fc2968b430fa5 0x23e425884911236 0x1fac3848449052a) (w 0x1ebc3c587e11372 0x21e43cf809f09ca 0x50c52581ea8fd7 0x8341438a6d037e))) (q (q (w 0x196408a82a304d6 0x112459c87090c86 0x1f4c2fb89971536 0x1ebc12d878b0fc2) (w 0x7ae18c81f509ca 0x1141fa84910a81 0x1a841e9844911f2 0x45408c88f50e12)) (q (w 0x7ac406810301c6 0x13943d787e11372 0x138c54d8a2e83d7 0x1e2c3e985f700b2) (w 0x2fcc3ed420d8632 0x95c13786a103c6 0x8340eb8265049a 0x1d344dc826b037e)))) (q (q (q (w 0x13943d787eb03d6 0x11342488672841b 0x1c241e8824511f2 0x1d34106811511ea) (w 0x1e2c3f087eb03d6 0x6520f5c4e50f5e 0x10e45c581150346 0x23e425684af0e12)) (q (w 0x84a0cac4e50f5e 0x614106ca25050e 0xa8e095825b0fc2 0x9d413882530789) (w 0x1e2c3f0874d052a 0x1fa40f587c88bef 0xa8c38485f704ee 0x1ef40958ad1004a))) (q (q (w 0xa8e27287af000e 0x1f240f5c27703d5 0x1f7c1a445f78fd2 0x2b421a4c27702d6) (w 0x1c3de83490bee 0xd2613b84e50f5e 0xf7c0f5895d0f91 0xd240e88ad10d42)) (q (w 0x13943d780070f7a 0x52c043816a8693 0x1ebc00387bd0692 0x2d421a4c27709ca) (w 0x38c00387bd14b6 0xd2408c81090d42 0x7ac3e484e50f5e 0x79430289368bef))))) (q (q (q (q (w 0x256424e8c2d061e 0x1f242fb84390b5a 0x1c3de8ad103d6 0x42435084e50f5e) (w 0x15020f5c3490232 0xfd41f783d107a6 0xf3448888f88693 0x1ef408a88f50e12)) (q (w 0x17de27287af000e 0x3ec19083c503fd 0x10944d981cd01d6 0x19cc44f863907a2) (w 0xe841218a3d0c92 0x12c45378245052a 0x1e2c3f088f90892 0x29b40288992839b))) (q (q (w 0x90c1608213050e 0xc8625483ed07de 0x150430a80750651 0x124409f81430cea) (w 0x1f84190820d0916 0x1d340e681510f16 0x1ebc0f582bb04b6 0x2a940cf432189ca)) (q (w 0x6542578171073e 0x7ac3a682490d92 0x150403a84f4832b 0xc84248895b079a) (w 0x29bc09f8143090e 0x1f8410689b9032a 0xc6400387bd0b5a 0x1ebc0f5874d039a)))) (q (q (q (w 0x15020cfc25b09ca 0xc944dc83a1009e 0x5c41758487064e 0xf7c30f872b1022) (w 0x67c0348671019a 0x1f8412486c90bee 0x1d3400387bd0b5a 0x13e27287af03d6)) (q (w 0x2a84364808d0329 0x1c3de8ad10632 0x23627287af009e 0x23424584910ce9) (w 0x162c12986150576 0x9d4138802503c2 0x1f84027812b15a2 0x1d3400387bd0f16))) (q (q (w 0x1f2427287af03d6 0xa8c2fb8b7e809f 0x1d343e4804f0f3e 0xf7c4ae404f83d6) (w 0x25d40b3408d8292 0x13c0468095106e 0x13943d780070f7a 0x9445ec40958546)) (q (w 0x9d413881e104a6 0x30c430285ee819b 0xa8c4ae8599093a 0x1c3de804f0b5a) (w 0x1f4a0b8c4e50f5e 0x19c40518aab05be 0x7ac0b38b9900d2 0x167404a879f011a)))))) (q (q (q (q (q (w 0x2e7c4ac82eb12ba 0xa8c616817103ca 0x1c3de849d0b5a 0x28e02784e50f5e) (w 0xae40b6826109dd 0x24e41f8805b0fa6 0x1e7c05180e312ea 0x16741e68959012a)) (q (w 0x5c40f28b9f12ba 0x12742d682a3185a 0x13943d780070f7a 0x1fa4568404f809e) (w 0x13943d780070f7a 0x1ff43bf87da812b 0x166417586050312 0x1d3424e895d12b2))) (q (q (w 0x1ebc00387bd03d6 0x7343ff40a389ca 0x1b240d187090892 0x13c3a6825b0492) (w 0x5c60f584e50f5e 0x28c027815f0129 0x256a027c1710f92 0xafc1fa893906de)) (q (w 0x55c02985c4812b 0xe0c1a78a0915d6 0x22fc5158a3913be 0x1edc3b7807d057e) (w 0x134c60587570006 0x3cc0c186fa8147 0x28c3de88bd01c6 0x1d5c00187b103ea)))) (q (q (q (w 0x22da051c4d31816 0x5c655184510b0e 0x23220cac19b0ea9 0x67e3028c370f1a) (w 0x6520e6c605103d 0x219c42441e5888e 0x13245d381fe83d7 0x9c20ffcbdd038a)) (q (w 0x14ac446420d921a 0x25f445886d08547 0x1fb215dc2a30e6a 0x25f415184a704fe) (w 0xe5c2be42bb8576 0x1d5c30681ea85bf 0x306c32641eb8576 0x1d640f280d08577))) (q (q (w 0x5cc52a41e583d6 0x794256417387ae 0xc8624381eb0eb2 0x104c184809b020d) (w 0x1bd41dc8a80820f 0xf7c4078309146a 0x1c3420a8413016e 0x10a42e1875488a3)) (q (w 0x16c4068874f0ebe 0x2cd43a982a30e6a 0x2972068c1eb0eb2 0xf3445b44298256) (w 0x29c3aa8429082a 0x1d6c3ae80d10da2 0x7942d4851d0a2a 0x1d4c19082a30e6a))))) (q (q (q (q (w 0xd6c23d40d1966a 0x34444641e586a2 0xc8618d84b081a3 0x16740c08037110d) (w 0x12a628e888c8853 0x7ac272c2c90eb1 0x20d2068c0d10eae 0x151c31041eb8c9e)) (q (w 0x1852277c699069e 0x161c5ea406b80d6 0x56449c80730bd6 0x145603a8a4889eb) (w 0x145403a82eb03fd 0x1274455875883ff 0xbac0fc857c8a2b 0x19d462b8adc83f3))) (q (q (w 0x15c22a0c9ab069e 0x22a43b283b705ba 0x176a2e1c4ad0872 0x151c117823300ca) (w 0x1a5c14b88470d06 0x1c42a040658ce6 0x2ad22a0c9b914de 0x8cc27e45478226)) (q (w 0x2fb41554233845e 0x123c3f981370816 0x197411986188557 0x1a544c082cb00a6) (w 0x1d5414b875f019e 0xfbc1f6870504ea 0x8ce0f18755088e 0x161c1398a7909f5)))) (q (q (q (w 0x313a165c58b079a 0x268c52689610996 0x1d740f182cb0466 0x16b43af87530e3a) (w 0x2eb43aa87350a2a 0xc8622383208467 0x160439181eb0bb5 0xfb419084fb0b12)) (q (w 0x1d7c0f182cb116e 0x7ae3aa8447052e 0x17e42e088a11381 0x143c26788a50472) (w 0xfb43ad8abd0572 0x1d742b08755116e 0xc861e2826e8597 0x14e42bc44fb8582))) (q (q (w 0x13f62b0850f0f36 0x13f43ad81ff0641 0xf4c2ed854309f6 0x1584165858b0b06) (w 0x145411981eb0eba 0x2eb43a7875f0b5a 0x1cd43aa8447052e 0x17f44a4857083d7)) (q (w 0x1d940ffc5c7076e 0x7ae3ac8bad03d6 0xbe2ed8583005d 0x1d640f5819b0865) (w 0x1d542e187588337 0x7ae2728757014e 0x4c43a983a10cc1 0x12b425788a90eca))))))) (q (q (q (q (q (q (w 0x1b440ca874f0ebe 0x13943ab875903d6 0x7ae54e88468263 0x65627281950ead) (w 0x27b41c289b903d5 0x1d3c3af82970d2a 0x1d640ca86d10262 0x13940ff8756832b)) (q (w 0x6560ca876503d7 0x4ac4d98a250d0d 0x14b435a84510572 0x16b40cd874f0ebe) (w 0xe141cf8695090e 0x7ac3b284470962 0x1d5c0ca80a70eaa 0x7fe098875909ca))) (q (q (w 0xe6405c86eb0835 0x311c09884870b5a 0x2e60ca84e50eae 0x211c030822d0175) (w 0x2e4201841d122a 0x1c9c0658c470152 0x1acc04c81a31232 0xe140ff87530752)) (q (w 0xa5c34a84b1073e 0x1bc40f58765088e 0x66c3ac874f0ebe 0x65405387550262) (w 0xdfa030c4e50eae 0xa7c3b240a78452 0x67c030c06103d6 0x1d5c24e88c88153)))) (q (q (q (w 0x18140548755000e 0xedc20640a980c2 0x6944c28765155a 0x18406887630152) (w 0x2a609a819c80c3 0x184368874f0ebe 0xd2409c862c80c3 0x2ee23582368173)) (q (w 0x28d2068c3990b69 0x23e437d413186c2 0x77c13741958f62 0x1174236800e8337) (w 0x126424f800e833f 0x7fe05187a083d7 0x72114c12f1195 0x51a119c72914f6))) (q (q (w 0x182c4354147858a 0xb160048a62846f 0x2aa165c4a31375 0x251403040ab8296) (w 0x1ef400387ae8643 0x111c5448a2886ff 0x12840bb884e8807 0x70c07341778b9a)) (q (w 0x10361b6866281cf 0x106e2d684a1016d 0x47420ec467107d 0x114618283348867) (w 0xac1b281391781 0x12c40ac83d307a2 0x184447888f902a6 0x12c2272c44901e6))))) (q (q (q (q (w 0x11645f844fb870a 0x13f6577892488b3 0xe0c02682ab1331 0x2b543f984af170e) (w 0xaae5f68157091e 0x1c7a28ac37d0ab5 0x1be229cc71b000e 0x156a2b8c6fb000e)) (q (w 0x30b41b04581842a 0x1ed400387a68b07 0x170e02786e88b6b 0x1ec22e2cbb30f69) (w 0xb143d945f797fe 0xf861f08020858b 0x1f22308c0f915d5 0xc343a84047808e))) (q (q (w 0xefc26346198ada 0x187e23885e8877f 0x18213fc25b04fd 0x117c00b40038006) (w 0xf0c196462d88de 0x16062c08578865b 0xa321cc3515c9 0x19440c94659853a)) (q (w 0x19462388c4c8327 0xad232ec29d00c1 0x19860b38547010a 0x2fa2321c64314a9) (w 0x1406640138026 0x15b62b68626819b 0x18227ec4fd00c1 0xf6461f4627932e)))) (q (q (q (w 0x1c2d387a48cc7 0x1cec15f873c8ce3 0x1ace23b86fa8d33 0x12ce31684b30565) (w 0x2d62316c8a90e79 0xe343a646b5802e 0x49455f8af68da3 0xa7c37d46eb93ae)) (q (w 0x17bc3fe88de8de3 0x18543e788b68deb 0x3a419282ed05e6 0x7fc3d942ed81ee) (w 0xbce0d383be83ff 0x27121dfc8a90e99 0x292176c07d05da 0x1ad2052c2eb090e))) (q (q (w 0xf861f086b5803a 0x2bc2382c2930c7d 0x774518470d826a 0x145647185148e4f) (w 0x120a13cc27900c1 0xd4425e84c5034a 0x2cfc3a0473586b6 0x1d4e2d489308e9f)) (q (w 0xfe2179c46f05e5 0x17262e4846101ae 0x12da3aac8ed02ad 0x18225bc9a717ce) (w 0x2ebc03047578b76 0x1fd41cb888e8eb3 0x19d23adc5ad0946 0x26ac2488a0b00d6)))))) (q (q (q (q (q (w 0x22a44f685411372 0x15ec2e088a080d7 0x2fb403545c18bde 0x1ae09a81570d2a) (w 0x1823aec11710f9 0x4dc15543fd87fa 0x264403041378816 0x131c24f8a148557)) (q (w 0x1264260440b898a 0x102c1d98a150886 0x4d4400440b986e 0x79c0f482ba8983) (w 0x112429e8bf483d3 0x1d1c37785cb11e2 0x145c21842bb8d9e 0x161c26c88e88863))) (q (q (w 0x2eea263c0f90b12 0x123c09b44d9800e 0x31428e815c826f 0x13e20aec57d0af6) (w 0x145c4c144f985aa 0x2e5c499868c8a7b 0x2e523afc3d71666 0xb3c3af83f700ae)) (q (w 0x274c2d68443158a 0x1b3a3afc8d307ae 0x30540304763937e 0xe3408a865c8ecb) (w 0x18232ec0e30ec6 0x180c58641238246 0x110c23686e48ec7 0x2f5c3a246e5927e)))) (q (q (q (w 0x202c411477f934e 0x8da3c6c86f0b62 0x12741db8443077a 0x30bc47f867e846f) (w 0x16dc28e87430d32 0x1cec22385a90e8e 0xa740308b050d9e 0x19fe300873d166a)) (q (w 0x1b3c3a387370a81 0x1cec14e8061160a 0x1f3e300873d166a 0x1f3c1eb865d1665) (w 0xb2439f47cf8e9a 0x1823e7c7cf0fbf 0x19743a64115822a 0x1fae3fd873e8fd3))) (q (q (w 0x1fb65378b350e75 0x1cf43f6867f0e99 0x106c06d868c8cff 0x134422183090b9a) (w 0x2bf44e982d70ebe 0x128462a40db87ae 0x12a40b942d786b6 0x18040ae41738e16)) (q (w 0x4ac25384b90eaa 0x5cc01c8399072e 0x2c8425183d70fea 0x1cec42882d70886) (w 0x16a433f892501b6 0xe64d387cf0fd2 0xa7403086010b75 0x19fc3a680390d9e))))) (q (q (q (q (w 0x36e12b80608073 0x208c40d85a104c9 0x1f7a0aec0610b62 0x15443b341738072) (w 0x1faa12bc73d0da2 0xe6630284bd093a 0x12e63f080090f51 0x16ee10282610411)) (q (w 0x1820e7c1cf00c1 0x98c030427b84f6 0x99e133806084c7 0x182132c26500c1) (w 0x9a4030411d823a 0x9ae135806084d3 0x182093c25b024d 0x434030411f823e))) (q (q (w 0x4260848060821b 0x182088c11100c1 0x49403041198232 0x9861308060824b) (w 0x18213bc27700c1 0x95403041d183a2 0x74e0e9806084ab 0x1820eac1d500c1)) (q (w 0x96c14041d783ae 0x76612d81d88503 0x18233fc81b00c1 0x254c0304755929a) (w 0x1f3e4a380608ebf 0x1823efc9a900c1 0x205403047e994ae 0x1fb64cd80608fd7)))) (q (q (q (w 0x182315c62b00c1 0x2b1c0304435886a 0x40e08180608fe7 0x1822a7c54f00c1) (w 0x287403047ff960a 0x60612d8180901b 0x18240aca7f00c1 0x2da4030400b8016)) (q (w 0x20d65b780609037 0x18241bca0500c1 0x29f40304805900a 0x21465438060907f) (w 0x182298c53100c1 0x31c03044d589aa 0x219e4a18060818f 0x182020c04100c1))) (q (q (w 0x2264030436b86d6 0x60e0c1806090d7 0x1822acc25b0ab1 0x217c030484b9096) (w 0x21e65ce806090bf 0x182443cadb00c1 0x96c5b9489993f6 0x16f62de80609143)) (q (w 0x182464cb7100c1 0x2a3c03048cb9882 0x2136426806091bf 0x27a2478cabb00c1) (w 0xc7403048f584b6 0x66612d8198863b 0x18247ecb4700c1 0x13c030432b8656)))))))) (q (q (q (q (q (q (q (w 0x10a612d8428809f 0x182486cc2300c1 0x96c61545c38b86 0x10ce21980609223) (w 0x18248acb0d00c1 0x1bd403046eb8dd6 0x24664e780608deb 0x18212dc25b09f1)) (q (w 0x16ec03044f98ec6 0xb1c43689d880c3 0xfc42c588e8858f 0x1e9a015c02b0052) (w 0x5522ddc7ad134e 0xdc42784763933a 0x1ed21b8c54d0afe 0x168a2bfc5bb000e))) (q (q (w 0x9a22e7c5cf04aa 0x16b4516486d84aa 0x247614b864e91d3 0xbe423483b713b5) (w 0x24c61eb89d285f3 0x2b12417c3d7105d 0x35c010493394e2 0x49c20c8413003e)) (q (w 0xf5c2c78ae51142 0x89413140d7905e 0x249c02e8283018a 0xc245c085950826) (w 0x105a02ec3c30466 0x8cc0a68c2d0262 0x125c21b413197a6 0xac420c817b06c2)))) (q (q (q (w 0x536098858f029a 0xc2420c89570039 0x12fc02e81aa82f7 0xf5c1fb882f0786) (w 0x49c0a6817b081e 0x4c42d48ae507ee 0x2da02ec82f07ae 0x1064010849701ae)) (q (w 0x20bc00c88cb01aa 0x52c0bd401980ba 0x42c14483f70562 0x20bc1eb81511746) (w 0x43c2d6813080bb 0x20bc1eb805d0032 0x8200cc3d707f2 0x64233845b1262))) (q (q (w 0x5c15986d280bb 0x174498801d182e 0xf5c00c845b08ce 0x11742368a348033) (w 0x1e3c5ed867080bb 0x9ec3d08977120a 0xbf439e860b0ffe 0x35e59a878e81ab)) (q (w 0x1eb417e873d17b6 0x225428e89f28217 0x205c42b87248263 0x42c2a187a10b52) (w 0x1cf409887a50eee 0x1eb406a87ad05fa 0x46413b826a81ab 0x4c652587a48217))))) (q (q (q (q (w 0x16b42e684a10bdd 0x2f1c5ab8bc4829b 0x1ffa0bdc0190ece 0x165413342258c1a) (w 0x55407182668467 0x104c5fd812b167a 0x7840a18272881f 0xafc34480588287)) (q (w 0x2c0c0af8a9e83c3 0x9ac134886d0b2a 0x2954535803d0086 0x48c33183d70ebe) (w 0x153428f84e8886f 0x89c0ec44bf85a2 0x1ab427483fb007e 0x1ef201fc5910b26))) (q (q (w 0x163e14e829b0d66 0x12b41d2848b0ce5 0x80c19f45918962 0x8cc48a42038a3e) (w 0x187c3de423384f6 0x187e14d829d0df6 0x1cfc30687770a86 0xbf43d989a70f6a)) (q (w 0x9ec43746718f76 0x1ed2338c7bb0ce2 0x241413d89a7031a 0xbf43dd86710e7e) (w 0x164c27346718f76 0x21443d944e78466 0x188e31187ba8d13 0x1e42356c3db14a9)))) (q (q (q (w 0x1eca359c7bb166a 0x1b4e446851d1276 0x1cfc4d387b517be 0x1ef42fd85c70c46) (w 0x205e3dd85a50f76 0x2b0c35986890f41 0x78c44d827b0eae 0x188c39f89a70f6a)) (q (w 0x1eec30086710f62 0x17ec3694623902e 0x1a264d387b50b8e 0x992359c6011229) (w 0x2140b546d3822a 0x92413886bd0256 0x75c12680db0d4a 0x40c13582650e7e))) (q (q (w 0x1bc459787bc8207 0x5ba081c103022a 0x256c45c4757822a 0x20be08b8b1a902f) (w 0x8c429d880f0ee1 0x22561b984808ee3 0x1ad212dc51f04b5 0x1dc4450c3730762)) (q (w 0x2e0a45cc23107b2 0x22e412d443f887e 0xdd41c786b484b7 0xb54293882b0676) (w 0x14ec40783d90b3a 0x96e12d87710462 0x1dc412d88a10869 0xaca12dc23107b2)))))) (q (q (q (q (q (w 0xdd619f83350112 0x2c2c21ac2a10df9 0x22400e84610962 0x20bc1f1831909a6) (w 0x2b3c1b9839f0872 0x147c1ba83b10786 0x1d5429d82311842 0x1562044c2d504b6)) (q (w 0xadc19d8481013e 0xf0c04482b306be 0x308428f837506e6 0x96c3aa882f159e) (w 0x22616a853b0462 0x12044e1854b1269 0x12c40ac86dc8463 0xe7c034808904b7))) (q (q (w 0xf6458d80e30786 0xdcc1e183b10462 0x147c16a833b066a 0x2eac58d43738872) (w 0x27340df848107b2 0x2455b83170a22 0xdd625383730802 0xb544ea8ba10461)) (q (w 0x1ba2288c6130a3e 0x38c14e8511090a 0x147c04482d515fa 0x1b6a293c4a70872) (w 0xdd429380f1090a 0x10e428f808905aa 0xdd623485f681e3 0x3c41ba84350f91)))) (q (q (q (w 0xccc07188e48a4f 0x149c3ba853b0566 0x10a458d433386e6 0xd616a8097006a) (w 0xd4199829d0dd1 0x2241ba85270eea 0x1f22199c0f10a3e 0x6437e85110542)) (q (w 0x1c1a078c0f10666 0x2cd4199c7e50542 0xdd607880190a22 0x15e2199c0f10665) (w 0x152c57c8a53072e 0x147c16a83331742 0x2a42078c0f106e6 0xb54151860d007e))) (q (q (w 0x181c2ba403f8a3e 0xe5c01f8ab70a96 0x269c33c83170662 0xb541b9837501e2) (w 0x1dd4240403f8a3e 0x24442ce808b097e 0x66447a8b1b01be 0x22416a803f0022)) (q (w 0x242c093403f8a3e 0xfdc1ff859d07b6 0x147c04482d5007e 0x22c5b0801c807f) (w 0xf640c082b5097e 0xfdc09089210b3a 0xfc28f82d50a76 0xad41d8892881bf))))) (q (q (q (q (w 0x14ec1ed86b50302 0x1142078c51f05aa 0x1b52090c01d0762 0x38c08786a9090a) (w 0x10e404480f11636 0x11d4231812108d6 0xb5428f803f01be 0x3c401a820281e3)) (q (w 0xb5401f80df08c6 0x217c1ac40358a3e 0x198c2ce86b50242 0x14ec091887d1636) (w 0xb5401a88df0a3e 0xfdc1e18230807f 0xd4c1ac82b5066a 0x237c28f853b0566))) (q (q (w 0xfe01f82d5006a 0x37e09083b9104d 0x3c642f859d0fd5 0x3c416a80df007d) (w 0x1b7201fc51f006a 0x2bac3a040df8962 0xe7c06f84b10d7e 0x2c6c07188750112)) (q (w 0xd7c41383c70872 0x237c29d851f01e2 0xf6416a803507ee 0x16c0338061007e) (w 0x237c29d80f106be 0xd401f83d91636 0x96a030c2d50a3e 0x18419d8069073e)))) (q (q (q (w 0x2c6c07188750112 0x209c1ec83f70872 0x14ec078803f06be 0xb5428f803511be) (w 0xf6c1ec86b4806b 0x1f0c3b980a8807f 0x1aa2033c6dd00c3 0x1f6206fc06902b2)) (q (w 0x3c60ee81e310e6 0x43e377829f09b1 0xd0c0ad872d0da1 0x48638586050816) (w 0x4841eb81170521 0x285409580e48243 0x259414f874c81cb 0x1ac20adc3d701c6))) (q (q (w 0x56c37780bb1002 0x1cec09581530766 0x39409086cf0032 0xd0c09086cf093a) (w 0x396302862e8177 0x2ec39f80090da1 0x48423589868243 0x1b3c0a086b08243)) (q (w 0x1cec08781a5034e 0x181420580bb0e7e 0x1b3c08b82568177 0x110c20e80e30732) (w 0x2ec1e181cd0932 0x2ee0908a1507c6 0x58a087c1d504d1 0x1fac21b40bb8176))))))) (q (q (q (q (q (w 0x52c0a4868d05c2 0x2ec39f875f07ae 0x4842d68b028243 0x47459986630886) (w 0xa7405d873f07ae 0x1b3a090c5d30da2 0x1d1c39b81210152 0x197c1db8ab88243)) (q (w 0x1d3405d873f0283 0x197437a40bb8242 0x12dc27f815f04fe 0x306443786030686) (w 0xf5c3a78b51093a 0x1d0400c874d0b52 0x2ec3a581410072 0x48608e815c8073))) (q (q (w 0xf2417888ed064d 0x207c25e873b073e 0x1cfc4d387450c1a 0x50605d874b0072) (w 0x1b3c09081a516c5 0x2ba405d874b0282 0x13e2090c0bb0e96 0x2ec3a585a5053a)) (q (w 0x56e3bf873a8283 0x180c0a086cf1522 0x484234874d0b4a 0xe439f80bb0e96) (w 0x20842b38ab88243 0x1d040b98b790bf6 0x48605d874b0242 0x27442db851d0b4d)))) (q (q (q (w 0xe6c2ba41418c0e 0x152c40e8ab90722 0x1d2c30381210a3a 0x2cd42d3415d8176) (w 0x1d2c01c873f02ba 0x1e3439f415d8176 0x5740b987410072 0x56a0b1c0bb0e96)) (q (w 0x1264221865d083a 0x48401c873f093e 0x5740b987410e9a 0x58c36780bb0e96) (w 0x1cf416e83be8073 0x261c22140bb8072 0x13cc40f85ad05ae 0x1d043028c45093a))) (q (q (w 0x1cf205dc0bb0243 0x229a0adc039000e 0x2ee01c873d0176 0x18b20aec7470151) (w 0x1e1422141638072 0x143c2b08a430c0a 0x1cf4003873f04b2 0x58c3a041818072)) (q (w 0x1d1416e81810e9a 0xe448740bb8176 0x75650685da8333 0xa740ea85430655) (w 0x158428388a50472 0x16bc26780bb090e 0xe439e874d088e 0x6043a041d585ba))))) (q (q (q (q (w 0x1bba0c0c50f03aa 0x1ca418a41d59096 0x13aa101c5a90ea6 0x5cc3a742318cf6) (w 0x28d20b9c0c90a46 0xdc19d833f17c2 0xb641ee859d09da 0x1b3a12bc70b0a3e)) (q (w 0x104c095814b033a 0xf7c12b82b50612 0x121c39b870b0e8e 0x2b9c0ea419d8176) (w 0x524367828311d6 0x16c409580390e7a 0x3e40eb87de83ab 0x1b3c2d8815301c6))) (q (q (w 0x1a3409580390e7a 0x67406c881103aa 0x95e2d680bb090e 0x75c12dc98f04d1) (w 0x1a3409581131012 0x16b406c881103aa 0x67412b80bb090e 0xa4612682688227)) (q (w 0xa6c0eb811904b5 0x1a3412b81130dde 0x4ac2d680d903aa 0x2ec243819d1022) (w 0x44c0b9874a8227 0xaec22484fa8227 0x5ce01c873d0dde 0x1cdc3a3848b00c9)))) (q (w 0xe439e874d088e 0x7561d289ec833b 0x1d1405d874d033a 0x1cf4089873b0302) (w 0x2ec24882dd0072 0x229c0c087450242 0x80a05dc0390e7a 0x89c9a706b6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412152194057900466201),(2,67),(3,712789),(4,139102516093015),(5,990910129816936500),(6,382851052867067941),(7,981902380337037398),(9,10201784453),(11,119860593524869),(12,123709488275657),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(21,3136185197056112009221),(23,2535568625731484541778777489375304),(24,310770916827136005),(25,62871669666249897889898638),(26,15369674953),(28,14295564328),(31,117112150016204),(32,611612505554079163135789662260),(35,138555176222816),(39,138548733771828),(44,454914145604149284),(46,76472860120872193237770402),(47,13825794191),(48,15033171993),(50,309517050156008516231054852162),(51,15033630816),(53,4612163453319907917849),(54,47831507476487),(56,6510207049),(60,40133852299281),(63,609136020754357694537387278470),(64,68725987008597),(65,178283314408939000453610389508),(68,125908377215129),(70,123709487784083),(72,7859249834636969386117),(74,2211045120614873819911350741155844),(81,64681257979041852273532953),(82,77380329325404248328626247),(83,130302598029444),(84,7114080281),(85,1040449725516685447),(87,127006881947814),(89,8449622213886123122823),(90,262472608284858969597722181678),(91,1108007568822427798),(92,32039928803546089866338324),(93,125908846706728),(94,140754468774075),(95,6577340475),(99,9335065904132461371444),(100,16980582620),(102,58276867915780),(104,126457260597391),(106,76472860080305706294370388),(107,136903425425480),(108,1108007568553951367),(109,12013690932),(110,9076843046387410395302),(111,5608467799278839955476),(112,7748474768760792842387),(114,15101190334),(115,309517050082104426002456453142),(119,14942159953224739758086),(120,1117018609722662951),(122,3556974597),(126,8486204891529061244949),(129,8449572657244570042420),(131,549710364621833915466157047953),(132,84122639949876),(133,761198507247837236),(134,86321663205428),(135,1031422182813761588),(136,117107988783156),(137,1121520016971981000),(138,86321931657268),(140,84122639835188),(142,117108257234996),(143,86321663090740),(145,117108525670452),(146,117107988668468),(147,5756068780064155664437),(150,1677885459),(152,8412670117363044614180),(155,4612163453320042184729),(157,52232104517700),(160,9335174032858474152023),(161,3355779079),(163,47833655091207),(166,140753462059223),(167,14362534021),(173,11275001896),(174,92363406245913),(177,756673463385309224),(184,563005484463398985),(185,6198808653877673189416),(187,544759813907196506535418372228),(189,139103322169557),(190,7674750867053080682629),(191,9445859000900963131591),(193,76472970819325192528101428),(196,140754267463902),(197,1013430877135978650),(198,6912647209),(199,1044958822098567304),(200,144296839372810255352891677163454158020612),(201,5111721884058794669215672335237260),(202,8265105201110352314453),(203,140754468692125),(204,14362673192),(205,3355828265),(207,9335065932723589333078),(208,16980287693),(215,463924642991120452),(216,15089819494550180372486),(217,905332389907341448),(218,309517956776590750106926620691),(222,12819128441),(224,46732801286149),(228,1315079681179164676),(229,88255274419400942389723140),(230,123709958095049),(231,95119098552372),(232,92919806599220),(233,125905424130100),(234,563003285440143433),(235,125905155432500),(236,774711505958502453),(237,1026915284316102788),(240,563005484463366180),(242,1135030266232471759),(244,262474421304599456974347902997),(245,1013432526067826774),(248,1035947774888738918),(249,1826903),(252,9445777915215405178981),(255,68916667879307815548166169),(259,16980345005),(262,5839044630),(265,4575269943729797316636),(267,3800421132488487018521),(269,328801257114370053),(270,127007083511861),(272,14647097636781151133702),(273,102266259734690),(274,1121520016703037492),(276,2150190453584585924434241360420868),(280,71335183677961895243038854),(281,9445854452216728027188),(282,1153045214564819104),(283,9335065931074388688936),(285,140754468577477),(286,74357498236005667501834374),(287,70126110248358183530209478),(288,8818480512172658098312),(290,222108462686237),(298,12550823988),(300,127008962699471),(303,9150598493086474805368),(304,101715899752500),(305,101167016476724),(306,101167016345652),(307,828760198978109492),(308,97867541938228),(309,101166076821556),(310,1139536614974103716),(315,101716168220724),(316,136901614182452),(317,136901614051380),(319,101716101103669),(320,136351858229301),(323,483350),(324,1335320),(327,999917328669024391),(328,90169886015539),(339,80273342496835),(340,67103426737414140121596054),(341,101167016222772),(342,32039670540110861414088708),(343,125354795368501),(344,887298196832829572),(345,896305396087570564),(346,950348591616016516),(347,124804368744580),(350,454917444944371785),(354,1139536064412590180),(355,454910295165534213),(356,794711),(357,1117015317564457080),(358,97926681115942210632744964),(363,1108011966868938952),(366,16980418780),(367,1153049061916008647),(369,954875284611965060),(370,1026932878649892996),(371,1026937276696404100),(372,1026937276964839556),(374,170158797780152179095356909785056599679001),(375,56631426293839),(377,1153045213423575185),(378,47834393182233),(379,843823),(380,1139547060267884664),(381,12027664488512367419398),(382,136904298537113),(383,12027736550504854511622),(393,963883583378350214),(398,959348643239198744),(400,138001058529332),(405,71939794170730649237487668),(406,77379812758006898846072968),(417,123709488275606),(418,16711614633),(419,50583239294995),(420,32039928803546089866297350),(421,139104932405401),(422,127558852813008),(423,15053020595190753755202),(425,923326993851793540),(426,2150158272886700121075516044279814),(427,139103322169534),(428,932334193106534532),(430,68725986926609),(431,986377388634980484),(432,119860593524899),(435,981897982155915292),(436,68725181653069),(437,1139547610493034548),(440,1153049063325278372),(447,138552828133500),(451,56631426162767),(454,92369446740008),(457,140751918473423),(467,114903864606728),(470,309517049934656585199140683822),(475,16980304079),(480,923325895078453384),(482,32038969451236723783778308),(485,409647),(496,609134811680946110720869097650),(510,527425932572828993108897931316),(513,2535563674273743300080222297292806),(514,1139532216055480416),(518,490947339797176324),(519,4503227306076180759024732161122312),(521,122060220711062),(524,1013428127551529110),(525,14698602646),(526,1013427027905683604),(529,441403896880578610),(530,52232909922324),(531,609138438975003871660595593416),(534,116561655931021),(536,1071983719337238694),(537,8301994212603360124980),(538,1008892086827352117),(543,262472608211071987804788867101),(545,981897982156013608),(549,68725986926665),(550,53331481927709),(551,9076816019291618295955),(553,1153052359980818577),(555,1153052361591693481),(556,32040260898990309553414164),(574,8265145769249046364316),(575,1135030266232471708),(580,16980418785),(582,980486293956976729561779175490),(594,1008928926910300366),(596,2040037),(597,436900847076106313),(601,68010231742054406217244806),(602,1139548160517742805),(604,558512881428783188),(608,4899151889),(611,454917993894682649),(614,137454457438398),(616,15436906723),(618,1153060607727394868),(619,9335119979764321132676),(621,67707225059972261620293657),(624,454917444138770437),(626,3911146639523953483801),(627,5192913427334158251225778343804980),(631,1010196854899893411803036221506),(634,2048733841840902489892577561747476),(635,98531513046213137300832328),(636,1121531562246217780),(638,7933059319580740075572),(640,1648374095244804134),(641,9335092958719869878472),(644,127007083225174),(645,1071984270166769830),(650,1135037413527888063),(653,178283314409033577145766584324),(663,32038969397186930246066182),(664,9335065901383682261044),(667,7181492262),(668,14363033763),(669,125908377215139),(670,15503990985),(671,1013398437112283152),(672,3911146639524423548953),(675,5903665252851260727429),(676,222108462784558),(679,968358592548855860),(683,1139534415481462938),(685,1135037413527748780),(687,201218077605934),(689,127008962617540),(690,139103724904655),(693,1153049061848850607),(694,1153048513301045438),(696,117661972529180),(697,9298172442926567243900),(703,1035945576267448422),(704,76171108330861195588894895),(705,74357239909520046816518294),(710,1117016417612955768),(711,995413179687944245),(712,122407650382624576988848194),(723,9335079439123485098071),(729,1368089),(730,126458200227942),(733,116556286443604),(734,1121523864993734708),(736,77380329325399303345119324),(737,138546787024920),(738,1139537163924217958),(740,626464763342024317485643481222),(741,6198808653876867432469),(743,1108009767241474100),(744,116558702551124),(746,207993875794555024665588318212),(747,477413449425813520),(752,5192923331458751030688749700317353),(755,1139548160517644493),(757,88557542911920581306949641),(760,9445872511698838438062),(762,140753462083774),(763,1139533865389334624),(775,1751936540138848260),(776,382835108136296465),(778,1787965337157812228),(779,454914145604149268),(780,140752992264399),(781,1823994134176776196),(782,98531217821736868141146180),(783,9445795938960769990709),(784,68726725238869),(785,117658012811350),(786,495455339551694889),(787,6788856733270719103028),(788,15717068780756244143063044),(789,990910129816969268),(792,3318037),(793,3350805),(794,9335160511064878801074),(796,3252517),(798,3350821),(799,32040297616812779717844998),(800,252559716987521837668862312452),(801,68916630976878448095764628),(802,216061148872750),(803,14352044320389790793794),(804,217710416314414),(805,14499618272979467206722),(806,222108462825518),(807,224857241894958),(808,9445872500154033217681),(810,17531121665020786085249028),(811,207993875794555023565875363844),(812,8412278300897062494233),(813,1044958822098583748),(815,2072796),(816,4279989567306056674019465418129553),(817,120410818715796),(819,7382818854),(821,3252551),(822,3318087),(824,1013427574171172950),(825,14942340130748496445506),(826,14610298737421724516418),(827,117657945415704),(829,108312969494662),(830,56631425908743),(831,990909030103982132),(832,3318097),(833,6913040431),(834,1040449724912705683),(835,37782842978067640652152878),(836,9335174015257764339753),(837,80273342496875),(838,756685010740740136),(839,1026900988382969956),(840,4021867644609865662510),(841,900800198816596040),(842,68725986992205),(844,7822320299544079278120),(845,954843394345042004),(847,360328106927792153),(848,1134987379439861884),(850,963850593599782998),(851,1035908187637710950),(852,684627416702812184),(854,8412674674293281546372),(855,657604719426961424),(857,136905707692084),(858,981900731069595794),(859,1153060607526346952),(860,309517049787042102961597005870),(866,74961886858860704769318934),(870,1035942826683719814),(872,138549740666920),(873,828760198508388404),(874,1008886589873487968),(882,633901772974222062140492349480),(885,990909028358987828),(886,14295523453),(888,117658214178902),(889,139104060448988),(898,32040297594294781580992518),(902,3557007385),(903,9150634525732254580777),(904,9150598491986426708088),(905,5838782489),(906,125354795573348),(908,1220633),(910,1040453574143320232),(913,6912622639),(914,1139534415615606868),(915,127558852591655),(917,1108003719121936531),(918,1139534415078375572),(920,136904834859108),(922,633901470742785171235125452953),(924,76472860084835697019748486),(932,7181320242),(936,1153052360920654022),(938,959382182505422900),(939,6789122481387425824820),(940,959367886438342708),(941,1153060607257886927),(942,959379434061930649),(943,968391031027605556),(944,127007083511974),(945,14647012045846028025860),(946,1013428127953821748),(947,139104060448981),(948,486444289657053225),(950,16912711733),(955,486445391383273513),(956,1117012568181407864),(957,968382781602930780),(958,712754),(960,3726625148993387438100),(961,1153056759436763291),(962,9445804950009323200717),(964,1116972980930379896),(973,15504023750),(981,139103590449315),(988,16912310325),(994,9445746396615218012313),(999,77380587336546630398148660),(1003,127007486189734),(1009,9298064345537507721318),(1011,46732801155094),(1012,1026937826451808308),(1013,959382182840803380),(1014,77380587534779237883248692),(1015,32947139744651717431099458),(1016,1153045214430683344),(1017,6198813155830515793960),(1018,118211594543302),(1019,56629546786838),(1020,463922444504735766),(1021,5838675988),(1022,140753462083795),(1023,1153058408234164276),(1025,51682885394454),(1026,1153060607123234868),(1027,9445872506202152935572),(1028,434198),(1029,712757),(1030,689132665597231156),(1032,122060220809366),(1033,140752992198857),(1034,968391031362986036),(1035,17614319677993487670919285338238140420),(1036,60480052568134),(1037,66498779337645338905329716),(1038,140754468774108),(1039,1153045214564942025),(1040,17181941980),(1041,833250051756556328),(1042,2089338273618231838357694670086150),(1044,1139536614974365892),(1046,1237042),(1048,17181941996),(1049,1819482839444660228),(1050,7932928701997742448692),(1051,6788856733270719143988),(1052,16980386012),(1053,140754200109240),(1054,64383048216109430539526196),(1055,7859209280796557885492),(1056,1153045214430568608),(1057,3557064724),(1058,9150274193224595308596),(1059,32039854985043497655418926),(1060,140754200223928),(1061,101165607051316),(1062,117110337593396),(1063,7933005284632488460420),(1064,55615199843208263807606836),(1065,7896039713597162946600),(1066,1139527817807241364),(1067,139104731537615),(1068,140754468700365),(1069,140754468577437),(1070,959379434061930643),(1072,981897982156275784),(1073,633901772789227628772026916889),(1074,1153060607593136290),(1075,828752501926993972),(1076,9335052421375286984858),(1077,1139527816062410804),(1078,102815344263220),(1080,16980386005),(1081,15504023718),(1083,1153060608398721197),(1084,611611296037914183157771567156),(1085,117661972496408),(1086,959379434061930644),(1087,7416311777694326096017),(1088,140753059455183),(1089,85772108537880),(1090,9187433413538822389784),(1091,1049436581054808116),(1092,1044947826982289544),(1093,1044952225297277064),(1094,2040040),(1095,1153060609338491102),(1096,1117007620042850320),(1097,136349106503721),(1098,9298167940976811319452),(1099,222108462825513),(1100,4361203381411245748106015319760948),(1101,434214),(1102,463926291520200745),(1103,486444291267928137),(1105,95668787273862),(1108,68725987065941),(1109,122603935899733),(1110,138000387637410),(1111,5838675976),(1112,47833655091225),(1113,9445872431976594169924),(1114,10133643272),(1115,454914145604223049),(1117,139104194642135),(1118,40134926082068),(1119,328801260268757017),(1120,70126147164337935236169813),(1121,563009333223538710),(1122,1237030),(1123,9076816018191838306482),(1124,959367887646302260),(1125,120960574447668),(1126,1067478469435760772),(1127,10133643284),(1128,563017029335531597),(1129,14698602694),(1130,46732801245209),(1131,53332488560657),(1132,563009333223923732),(1133,68726725247027),(1134,46731995848709),(1135,117111142899764),(1136,76473819383094721889534152),(1137,1564845),(1139,1139538264443338916),(1140,999917329072046230),(1141,5704687641),(1143,311321),(1144,1044961022799355956),(1145,574474001627545014367587459225),(1147,136904567431383),(1148,53332622876701),(1149,32038969428721473016610820),(1150,1013430326977044532),(1151,4899151879),(1152,968388832340263045),(1153,16980435134),(1154,136904567431352),(1155,3557081110),(1156,47833453740057),(1158,55615199843201665932361757),(1159,117661972627496),(1161,40134926082070),(1162,1153058410314539060),(1163,29139004497928),(1164,990909030104014900),(1165,262470492148165809933201719354),(1166,224858517356590),(1167,127558718431395),(1169,123709487784081),(1170,118211795779732),(1173,140753462165709),(1174,1013420430366113928),(1175,1040455223410835663),(1176,118211795869897),(1177,609131486950461216205479379079),(1180,454910297112125460),(1182,140752589545632),(1183,1153045214095073440),(1184,828750302635278469),(1188,140754468946149),(1189,463918595878494230),(1191,1108012517094449353),(1192,4990042279903893536822650238845076),(1194,15571148963),(1198,123709488251030),(1199,77681785940469776760602760),(1200,56631627399206),(1201,463926292795432998),(1202,1139534415078768788),(1203,217711691661358),(1204,959382179619610757),(1205,9445840973306166345890),(1206,1013427027301343385),(1207,109961632784456),(1208,138551888150600),(1209,633901768398830479986183807017),(1211,136904298799288),(1212,712742),(1213,250093509938992624270833991716),(1215,1153060609338359994),(1219,15101296847),(1220,68009936495049693761577108),(1221,14831853662),(1222,68725584339012),(1226,46731190542344),(1230,1787965337627713540),(1231,138003139313814),(1232,1108007568553976006),(1233,60480052568105),(1234,6510313563),(1235,2040039),(1237,5704458259),(1238,712723),(1239,204819),(1240,15571099855),(1241,53332421550148),(1242,139103120842942),(1243,9187491968584946090036),(1244,6510305365),(1246,679958),(1247,204820),(1249,124809201172684),(1251,990910129817288852),(1252,56631426072617),(1253,56631627399209),(1256,139104933036233),(1258,1139528917520589001),(1261,136353804877944),(1262,140753059307721),(1264,139103322153120),(1265,7674750846159742443653),(1266,58830650777673),(1267,2751668231),(1269,409625),(1270,68725986992208),(1271,981902380739707084),(1272,8389484636),(1273,1139547611433074913),(1274,1135033008500580391),(1275,117112082825237),(1276,139104060465372),(1278,9999425544),(1279,55531042119757),(1280,4575283472122610548802),(1281,90712461066248),(1283,8560226109437932413063),(1284,262472305868950137102397882384),(1285,262470492148165809933201719312),(1287,6912786473),(1288,1040453574143418569),(1289,25390246441303524251942918),(1291,1466455),(1292,7181475908),(1293,76170591758968490734878868),(1295,1071984270166999238),(1296,204808),(1297,4899282969),(1298,385046),(1299,9150553451591300604024),(1301,68726255427661),(1303,4575283473772683313218),(1305,59380540940356),(1306,8043748802220925706402),(1307,55531578957860),(1308,563005484866117705),(1309,734172511369601045),(1310,558506282278404142),(1311,9335169515514481582200),(1312,127008761372873),(1313,15503991003),(1314,454917444675936324),(1315,56631627014151),(1317,56631627382820),(1318,56631627472937),(1319,129757943226576),(1320,77379812726483350856073240),(1321,1117012568382709880),(1322,8412674679794329354372),(1324,37782842978067640652152873),(1327,16712007895),(1328,9999933465),(1330,69822882403525879189782660),(1331,64381314190646254601445463),(1332,463918595274252313),(1333,68916815457832183499653268),(1334,483366),(1335,53332018831433),(1337,131398552559657),(1338,139102651064483),(1339,125358688600164),(1345,70126110207819738898407560),(1346,1108012517094400198),(1349,1044949476249747589),(1350,70126220901798828529885329),(1353,6308945942),(1354,8117490718327281189009),(1355,139099160649753),(1356,6912548889),(1357,53331616145476),(1360,53332622778385),(1361,563005485335814217),(1363,6308945945),(1364,1139534415078654100),(1365,454910296508121096),(1367,16712007864),(1368,1013428127148564637),(1369,6510313559),(1376,685850821877394178768682688578),(1378,1108003720128938134),(1380,2150158270771006118238528630726660),(1381,1139532212699037724),(1382,454917444139032612),(1385,1153051262550024393),(1387,1153045214564786336),(1388,81918515552281),(1391,127008962699465),(1392,9224480049372071608498),(1393,1237045),(1398,68725986992195),(1401,17181941965),(1402,70126220951342272520454278),(1404,9335169515514951745656),(1405,136351858229289),(1407,990909029500035205),(1408,1153052362329038942),(1409,1108003719927685270),(1411,1139534415614607388),(1412,140754468757724),(1415,8265109703064537825376),(1416,9335065933273747423377),(1417,75319298277412),(1418,486445391383535689),(1420,77379554481079565893968025),(1422,1139548160517644445),(1423,1031448024021835924),(1424,1121514519011123350),(1425,139103590490275),(1426,434201),(1427,1153045214564393105),(1428,1139534415213011092),(1429,9445746397715937599641),(1430,2072669),(1431,2072805),(1432,9150490359409638965264),(1433,117112082899092),(1434,2040009),(1435,127008023134415),(1437,139104194666711),(1438,56628405936150),(1439,16712007905),(1440,47833453633555),(1442,1026935627428962436),(1444,1044928033423917065),(1445,139104932782249),(1446,136904768757975),(1447,98530332314965985013850118),(1448,123709488251015),(1449,76470572386792546348212249),(1450,1031444175731146949),(1453,140754468741339),(1454,6912925737),(1455,1139528917520195737),(1458,609133602644441458771784572936),(1459,16912310364),(1461,8302030245798761529416),(1462,5838782483),(1466,13429788187545255379012),(1467,981897982155816976),(1469,32039744336098754694553625),(1470,1013428127752831126),(1474,10939580516),(1475,6510329933),(1476,8412679160296561352741),(1478,1008926177124515936),(1479,9445872507302469804233),(1480,8265100695865148883040),(1481,454892702778335252),(1484,8191322730618124664967),(1485,6912925769),(1489,990909029500002437),(1490,5838905369),(1492,135254628802723),(1496,9076870068535266394247),(1498,1153060607593455812),(1499,12349366324),(1500,1139534415078301841),(1502,954843394345042007),(1503,9334710100518767632471),(1505,5839044633),(1506,1139534415213011140),(1508,139102583545977),(1509,414377899526103077),(1510,224857241853998),(1514,88255311515560969450618884),(1515,56630687899673),(1517,463926292795433001),(1518,454917443333464069),(1521,1153051260939264199),(1522,1108010317802823878),(1525,1044962122311327951),(1526,1677901829),(1527,136904298913993),(1529,15504023687),(1530,32039928803546090067664916),(1531,463926293533237255),(1532,138548935098421),(1533,122060220711091),(1534,74357129229031411410845828),(1537,1013431426018992285),(1538,216061148774438),(1539,18445188631978964725271969302768369702),(1540,16711753912),(1543,702641815212294197),(1544,626462647500208811833696485429),(1545,89615902122005),(1547,1013431426489106595),(1549,14942245541958624911366),(1550,16980386011),(1554,3355615251),(1556,6510272537),(1560,131406069620886),(1561,609133602644441458771784704025),(1562,995412629462950021),(1563,1153045213960839328),(1564,32038969374668932109213702),(1565,32039854985043497655418902),(1566,12396648917279309365264),(1569,139104932782281),(1575,2251609940427119717440425940279334),(1576,8523427206229543993549),(1581,1040457422366949576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752866 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1c36785cb0171 0x110c1c080390e7a 0xe343a6846d08ba 0x48605d84390e76) (w 0x1a342d0815f0555 0x2343ad8c31127e 0x126c1478b3b0bfe 0x1174221829b0242)) (q (w 0x1cfc1c6874d08da 0xe439e86ef000e 0x75c13441218176 0x110c302893e8303) (w 0x69405d846f08be 0x486090815b0e7e 0x576367873702b9 0x38c3f980450691))) (q (q (w 0x67601c873d0e8e 0x2022090c12102b9 0x1a32028c89b00a2 0x109c5d8842f0a9e) (w 0x13b42b0847b03ae 0x174c0f2850f0ac6 0x1b3c09080390176 0x64a0f2c4cf053a)) (q (w 0x64e23f842d06ee 0x64c0f285af0331 0x235c35881a3022a 0x1d0421c873b053a) (w 0x48405d85d308fe 0x1920c9c6cf0072 0x7540f2c48b0922 0x10e439e87370e8e)))) (q (q (q (w 0x64c3a2803902c6 0x4843a0873b0176 0x1d0439b87470a82 0xe439e873b0242) (w 0x484597874c8243 0xfd41b28bf48243 0x2ec597847e82c7 0x1a320c9c039094e)) (q (w 0x1cac5fd828f0302 0x11e42d68a350886 0xe4385890f08ca 0x60608a81210176) (w 0x1a5424587ef005d 0x121c1c281810e9a 0x10e426987370e8e 0x64c09083190176))) (q (q (w 0x10e425680390e7a 0x30428d402f8176 0x3a407b8a2111de 0x1b3c256838502c6) (w 0x10e439b8747005e 0x1cf409083190176 0x2ec21c84b10072 0x104c23c8a34805f)) (q (w 0xa74571874d0836 0x64c09080bb0e16 0x12b42438199005e 0x110a017c0bb0872) (w 0x1d0405d846f08be 0xb640be40c1805e 0xebc20c81490d1a 0x117402e844302fb))))) (q (q (q (q (w 0x2cc05d870b08da 0x1cfc017874102ba 0x176368812102b6 0x117c0608a3502f9) (w 0x574059805d08de 0xbc3a0815b0e7e 0xbe38580bb0242 0x16744e183b911e5)) (q (w 0x234c3b08a410946 0x17628b83070e3a 0x110a059c1e51151 0x157c27b40bb90b6) (w 0x192c334869d0183 0x27fc1d182471372 0x1743a284cb0962 0xe439e87370e8e))) (q (q (w 0xc64200802f0e86 0xe1c4dc8a0a8243 0x1cdc3a384b113fe 0x1d1426580390e7a) (w 0x1740aec02f0e86 0x2ea02ec3190242 0x79205dc3b70bfa 0x1c743a2815d06ba)) (q (w 0xc6422388a9090e 0x1d1c39b80390e7a 0x15a410382228243 0x12840a6886902f2) (w 0x2ec0aec46507ba 0x1c2c090874d0bfa 0x28d42b387508177 0x11bc22f84430243)))) (q (q (q (w 0xf0c24e8605097a 0x2ee38580bb0e82 0x60a0bcc0e304d1 0xe439e80e301f2) (w 0x3fc163417d805e 0x216c232844281ff 0x6061db85fd0cbe 0x18dc323813b0955)) (q (w 0xfd402c802d0392 0x1d34223829d1456 0x1cdc3a389b30302 0x1cec01787430d32) (w 0x4ee01c873d0176 0x1b920c0cbcb00b1 0x64e36781a516b6 0x1cec39e836f0301))) (q (q (w 0x1d0c01c80bb0d32 0x6c449c41d5805e 0x13430e85870cde 0xc8c1948b1509ba) (w 0x1cf439b81d513fe 0x2ec34c873b0802 0xd0401787430072 0x110c58c82828363)) (q (w 0x182c23881970fda 0x1cf44d38a2b0e9a 0x1d0401787430072 0x14c20eac3630276) (w 0x1d340ce8059037e 0x1cf4519854506de 0xe405d86990e76 0x4ec3a0802f0e86)))))) (q (q (q (q (q (w 0x6c40ea87450682 0x3dc60d8832833b 0x292c52384f50363 0x554014819083ab) (w 0x18e4246415587e2 0x5f40e481910e9a 0x1d1c0ea815501ee 0x67409d87410e6e)) (q (w 0x292c39d84cb035e 0xe405d86990e7a 0xfc20aac02f0e86 0x55407c80ff0322) (w 0x1cec39e87370e8e 0x132c0ce80390d32 0x55605d802f0e86 0xfc414e83d11401))) (q (q (w 0x17641fa417d84ba 0xd3c31e8bd5005a 0x454298874d131a 0x6fc0aa86cf02fa) (w 0x132c5198a4b035e 0x1cec39e87370e8e 0xbc3a180390d32 0x67405d813b0e82)) (q (w 0xa417f8aaa82ab 0x18f43348bd50002 0x2b341e8834f0c96 0xe0c555417d8b0e) (w 0x12c13941918652 0x72431b860f0092 0x2b340be81910052 0x1d1c2c5858707a6)))) (q (q (q (w 0x1cec200873d0e6e 0xbc3a180390d32 0xa605d8155033a 0x17ac31881b50201) (w 0x1cdc26e8bd50c76 0xb434c83ed030a 0x1d040df85310e9a 0x1d0c49c80e30276)) (q (w 0x1cec01c873d005e 0x309408040498176 0x72431d85eb0c62 0x61439b80490b12) (w 0x1d0c0148939005a 0x1cec01c873d005e 0x64456440498176 0x14c43a6898d0092))) (q (q (w 0x1cdc3a381bf005a 0x67409d87410d32 0x1d0c014893901c6 0x1cec01c873d005e) (w 0x7843a640498176 0x12427185430de6 0x1cf401483ed0872 0x1d0c01c86990e76)) (q (w 0x2ec09d8741005e 0x64a024c29d0053 0x1d34305847110c6 0x1a6439e80290092) (w 0x1d0401787430072 0xa60cc80bb0276 0x2d6c11b40498da2 0x1260ad873f0092))))) (q (q (q (q (w 0x173c463846d07c1 0x15844bf882109a2 0x16b442b8b3b09aa 0x3cc27a40bb893a) (w 0x26cc14f8a008277 0x227c25883a1074a 0x1d0c39b873b0d32 0xe439e8449005e)) (q (w 0x5ca017c0290dde 0x56c39f88f900ba 0x1bbc01c873d0892 0x1243a0802f0052) (w 0xbc2fe86d0805f 0x11b442c40298052 0x1e743fc87ba805f 0x286452288168073))) (q (q (w 0xafc26381c70302 0x354534887a8093 0x176003878f0b76 0x3563cc89e50f99) (w 0x5564a484d70bc5 0xfd405c82bf0dbd 0x56e13c83448173 0x9ac06d81d1177d)) (q (w 0x1c13b880d04ca 0x289414a863e82e7 0x1140a28b9b12f2 0x22cc3e7404582e6) (w 0x1120b9c2bf0c4e 0x15c40b987a10f52 0x276c43d8277018e 0x1160ad81f514ee)))) (q (q (q (w 0x19fc36d80090dcd 0x11423485e50b32 0x16244f5404582b6 0x11c42f4854309ba) (w 0x1e8415f813b0ae2 0x289429740c7800a 0x20e458387fb11fe 0x31c00384b9027a)) (q (w 0x1144388a7713b6 0x7d42e9800502b6 0x18242f040458c16 0x1de2063c4690632) (w 0x1adc23481a1130e 0x31e06383190c16 0x2e9409dc8eb0f41 0x31c4ed82fd10f6))) (q (q (w 0x6bc02440c7808a 0x132c33e82bf11aa 0x150c3b34049849e 0x12602487a11466) (w 0x1edc00289af11f5 0x19f439180490586 0x1bea024c24f0996 0xafc3d0896d0536)) (q (w 0x166442a415b8572 0x1bec3d08117163a 0x150c3db829b012a 0x292c0d781c704ba) (w 0x12436d815b1466 0x11412784cb0cfa 0x2aaa024c0c7058a 0x1902025c04b00aa))))))) (q (q (q (q (q (q (w 0x3b444d804b045e 0x3a025c00501fe 0x171425a83790aca 0x2aa44b2859907b2) (w 0x7d4071804b0f42 0x1560d289e08097 0x13742a1860b0c3d 0x1543d089390b0e)) (q (w 0x56c025829b0df6 0x31c16280450db6 0x11412789eb0092 0x116022824f0efa) (w 0x2ed42f2823b11c1 0x169c3dd860908d2 0x269c534857e8093 0x1244ed887b03fe))) (q (q (w 0x12602280290632 0x12433885a700b9 0x12602280290632 0x12e00385650e49) (w 0x2c4202ac1150305 0x92435d81a903e6 0xb145ed85c50096 0x1c02480450052)) (q (w 0xa4c51b8a3c8097 0x2e240c087690336 0x17615f8029049e 0x7f415680531555) (w 0x91402c88b70c36 0x3ac0028295030e 0xa416287b701f6 0x642029c049008a)))) (q (q (q (w 0x1374517809583fa 0xfd42c383d1159a 0x15437d80531272 0x12c3d082bf00ba) (w 0xa416285d3000a 0x1af2025c049008a 0x12c00482491772 0x12e02480450052)) (q (w 0x12c0148a230db5 0x22c443d4053808a 0xa402580530b4e 0x169a022c319008a) (w 0x314025c0990136 0x12943dd83b5073a 0x68c0d4847d0596 0x135408e826880a7))) (q (q (w 0x169a02ac9db0536 0x17bc26a888710f2 0x2442d3405d823a 0xe54058803b0216) (w 0x159c2be805d00a6 0x276c1da84770f76 0x17742ef829b076e 0x1c1c2a9854b06fa)) (q (w 0x14e1db89db08ee 0xe74058803b00a9 0x12c02980330196 0x152c1be85df076a) (w 0x11dc38387bb0aa6 0x59a019c3b713b6 0x169a01bc11b006e 0x9a408585a10fd6))))) (q (q (q (q (w 0x6b40a7829b006e 0x276c08d87070f76 0xa6c50b8268806f 0x76c13b87588077) (w 0xdc14d811d0076 0x11dc3838033035a 0x152c1db87bb13b6 0x18d2019c2f90aa6)) (q (w 0x6244bf84d10516 0x276c23e89b50b5a 0xcc51f8af90ef2 0xdf42ee85df05f2) (w 0x1c42c840338a96 0xeb403880b4806f 0x18a2025caa30077 0xca41918027009a))) (q (q (w 0x13622388d8804f 0x1e42029c6110005 0x16c428e85290092 0x1542d289f280ab) (w 0x1b6c597800280ab 0x1543d885b10c46 0x14ac1b540558d12 0x24602a802900bb)) (q (w 0x4ec048858f0191 0xdac2d886230db6 0x15602a80290a56 0x1140f581cd0f21) (w 0x24623482dd0342 0xecc30585670ae9 0x19bc27b40b18a5a 0x115c32785c50aba)))) (q (q (q (w 0xe043db82471026 0x21dc11182850632 0x182c296856b0766 0x31e02a87bb0e3e) (w 0x114c04e83970671 0x137415c80c70d7a 0x12243d983b30c16 0x27605885430a5a)) (q (w 0x27426585650b89 0x1543dd84890f66 0x12240228790813b 0x3c2a886f28163) (w 0xa2063cc1d033e 0x2c9c35e8249013a 0x2c430580c7093e 0x2c61058028813b))) (q (q (w 0xa2063c59f04c9 0x168413240cb83a6 0x42406d826681d7 0x42e2848a6481f7) (w 0x46e0a4814b0f11 0x5ac02d80eb082d 0x17f40aa405b8296 0x4ee0a5877a81d7)) (q (w 0x12b4248848b14b1 0x4ec187877906c6 0x166413480eb009e 0x106c00887dd000a) (w 0x16b402d882304ee 0xcc41840eb8296 0xce02785fd0cbe 0x2042075c5a101d5)))))) (q (q (q (q (q (w 0x52c01980eb1156 0xb2c40840eb8c46 0x224a09dc3d71666 0x208c24e8b990352) (w 0xca02dc5ad00b6 0x16c3e380eb088e 0x188c0a5813b0f5a 0x16e04380288067)) (q (w 0x42a043c1171311 0x6ca075c4010d0a 0x1f02085c2b10566 0x4ee17582f10f36) (w 0x2f0c13a82eb0e4d 0x7744bc414f827a 0x29041838be482ab 0xf9c0c0415b8b56))) (q (q (w 0xa44b982bf0f02 0x27542e48a3482e7 0x3a0c0c30907ae 0x1ed2007c42b06fa) (w 0x28c3c84183934e 0x1af400386ba8147 0xbe305802e830b 0x11140c3c293108d)) (q (w 0x27c08541938876 0x66e28b8af48333 0x150c095899f0bc5 0x7c40f18777120e) (w 0xadc0b988610336 0xd641598bbf0d4a 0xa4347835306be 0x93c0718b9282e7)))) (q (q (q (w 0xad40b9869b07f6 0x5ce014868f0562 0x268c4e48a4d189d 0x1a2c0b9875f0d36) (w 0xac401481e30632 0x1a3c2658c430f12 0xadc159819b03e2 0x17f41a9835f06b2)) (q (w 0x1a6c4fb815882e7 0x1abc36a807700a6 0x284a029c3c70786 0x4bc09c836d01f2) (w 0x1ddc59e889d1086 0xd9a03bc0030386 0x182c328869b132a 0x1a40508b8d0032))) (q (q (w 0x1dc35a8053066e 0x100418c86a90d1e 0x304c0ac40538052 0x4be4ea83530d36) (w 0x126c0948bfb04c9 0x284097865100a6 0x64141892d00d2 0x6343058b5b0786)) (q (w 0xc6462180770daa 0xa434786a70802 0xbac50740538d52 0xa435380530143) (w 0x16bc183823c80a7 0x2d4c34d41298a2e 0x1dc15886d50032 0x1004014868f00a6))))) (q (q (q (q (w 0x4a435386a90632 0x8c44144053856e 0xadc029854b0a3e 0x125c24d836080a7) (w 0x1dc141840e80ef 0x54433d802905b6 0xa4489869280ef 0xa0c5db4129827a)) (q (w 0x14ec34780e7025f 0xa9c34585b10a72 0x4f40a882b10052 0x1cba073c6a50252) (w 0x4a40738139966a 0x160a073c2b10d4a 0x12740e641298832 0x66e00c82e906ee))) (q (q (w 0x2ac40948a3b119d 0xb4414481510b5a 0xac400c869b0336 0x66e48f82b08253) (w 0x2ea45aa81bd01c9 0xac42d6819b05c6 0x66e47b87890252 0xae445f82eb00ed)) (q (w 0x1484014807d0d4e 0xac40cd850f0512 0x1de094869311ee 0x1e41f883d11411) (w 0x1a7c19283831826 0x1dc34d82e306c6 0x1484014828900fa 0xae4153868b0336)))) (q (q (q (w 0x4a434984a70562 0x1e630287f080ef 0xb9c1728b4508ce 0x12203bc12900ee) (w 0x2f5c35340498012 0x6e414480e7015e 0x12435083510626 0x1dc35282cf0d26)) (q (w 0x1a9a024c2b105b6 0x6f43c440af842e 0xac460b8b3501ca 0x261c24c836081cf) (w 0x12415880e7039a 0x2e12024c04905ca 0x134c29d869317ae 0x1a9415882890092))) (q (q (w 0x1dc3528bbd00ee 0x1de44e80028093 0x2fdc50081b10805 0x2802073c4cb05de) (w 0x3e41fa844705de 0x292c519807701ce 0xa2435384cb1366 0xae4153868b0a12)) (q (w 0xd8c34782e70562 0x1a6c02486d505d2 0x1a9453a8077977a 0xac2073c2b10e66) (w 0x39c03b81298dda 0x66e14482b081cf 0x1a2c00481370d41 0x1b5403b831901ce)))))))) (q (q (q (q (q (q (q (w 0xac409c819b0092 0xae44d380ae826f 0x4ba057c19b01ce 0x2bc0fa8151053a) (w 0x4dc34985a70d42 0x39c03b82b103ea 0x299c15840af8336 0x2d2203bc0e700ee)) (q (w 0xa429581b90cf6 0xac403b872f015e 0x66c45780e680ef 0xa74350407780ee) (w 0x19ec03b851d11ce 0x78c01440af856e 0xa245db82791212 0x147452f86a505e2))) (q (q (w 0x14ec34989a70d4e 0x2be05780770562 0x247c0578b3505c5 0x2be03b82b10a3a) (w 0x39e223817907e9 0x39c1fa80f90511 0x22f2073c1bb088e 0xa2434980291826)) (q (w 0xadc3998b2304da 0x1a6c15880770cf6 0x19ec15c869b01ce 0x12615880490daa) (w 0x29d45e440778252 0xac402480770e66 0x271a024c0af0f12 0x1f448b8acb15b2)))) (q (q (q (w 0x2f1436a800307c6 0x1243d582890802 0x1dc029871680ef 0x1de014828902a2) (w 0x1a945e481390b4d 0x1de03b80490f56 0x304c34988bd0511 0x1c35280530512)) (q (w 0x1a8401480770d36 0xa2203bc28902a2 0x1cba057c6a1152e 0x1dc35080af1696) (w 0x2ea42f8836080ef 0x87c10c85a50342 0x1c397871b0c0e 0x1a8403b86a51792))) (q (q (w 0x2be60886a080ef 0xd2c073c5a50281 0x2bc35280090ef2 0x1dc1a9835f06b2) (w 0xad402487550d42 0x17407340af80ee 0xd4c35080090ef2 0x17603b835906be)) (q (w 0xfec1fb8477024d 0x1dc15a804900ba 0x1dea02ec0af0d42 0x38c21c81530256) (w 0x1aa4159892507ee 0x1b5403b82b5015e 0x1a943508049178a 0x6640b9405d80ba))))) (q (q (q (q (w 0xd4c1af805d13de 0x1a84414807706b2 0x42a057c2b70092 0x1aa434d80f901be) (w 0xd7c02e89ef00a6 0x1a8403b835906a6 0x14b40144053815e 0xd64029886081bf)) (q (w 0x14e03b835f06a6 0x32073cb2f0d41 0x280434b84e316ea 0x26cc5378a9b0ce6) (w 0x39c347800d857e 0x17434d82a70d16 0x12745fe405380a6 0xd7c4f785ad0217))) (q (q (w 0x17403b835906a6 0x227a029c0530daa 0x1c45378a01165a 0x1a6c34786a1054e) (w 0x12e2093c6d500ba 0x7c03b4129800e 0x4be24e81ea80ef 0x314209bc1a30a8d)) (q (w 0x16b416b413986a2 0x5ce60184b28283 0x22620bcc5330d21 0x14cc3f741998092) (w 0x6760d186608337 0xaa05dc5ff0175 0x132c5fb402b81ee 0x6c613e8028833f)))) (q (q (q (w 0xa20d9c52b0051 0x149401441b5839e 0x6ee29080288373 0xa20dec5130051) (w 0x26401441c38a32 0x27e04f80288133 0xa2049c0930051 0x22c014408f811e)) (q (w 0x71e0e880288117 0xa20e4c1ed0051 0x25c01441cf83de 0x7461008028812f) (w 0xa20e9c2770051 0x82401441d584f2 0xa6102802883d7 0x76a0f6c1f51145))) (q (q (w 0x7d40ec41db83ea 0x7be0fa827e83b3 0xd641af80bb13dd 0x14c02e807706a6) (w 0x26cc09340538d42 0x1a3c02e869b057e 0x14c5c680af0d26 0x1dc1a9835906be)) (q (w 0x28cc51783f480a7 0x9344f540af904a 0xadc2d685c70b46 0xd641af89ef056a) (w 0x1a8403b835300ba 0x14e07380530d52 0x14c2d688ab17f9 0xd4c2d6810b171a)))))) (q (q (q (q (q (w 0x17634d835906be 0x1a9a03bc43d1349 0x39e0dd850f031a 0x39c3af88ef0d51) (w 0x143c353805d03c6 0x13b202ec0490376 0x79425640e78196 0x1a9c25883a50217)) (q (w 0xacc153868b0f36 0x1042093c0530332 0x1b5420085ad025e 0xd4c15a82b3024e) (w 0x13b411381d8824f 0x12415b812709d2 0x2b8c20b412780ba 0xadc02480e70b5a))) (q (q (w 0xacc15a805d024e 0x2ce34a80b2824f 0x2e34223879b0d4e 0x1a4c01a865b0d36) (w 0x124153868b024e 0xd7c1a982b300a6 0xcea02ec05d06b2 0x27f44924127813e)) (q (w 0x14c02489ed0d36 0xcec19a8069073e 0x196c5c681270d52 0xacc024869301be) (w 0x49e1ac835f06a6 0x74c41b843900f1 0x7660a882888333 0x14a0f8c5ab1509)))) (q (q (q (w 0x22ac20841f3853a 0x14c00386a50b5a 0x1d520fac2b3056a 0x1240fa869b053a) (w 0x1a920fac2b500a6 0x7cc1fe875f1566 0x7fe02982b50092 0x7fc36a896d181d)) (q (w 0x7b20ffc1d90092 0xad41fd42018472 0x7fc08e81510512 0x6ec07341ff8092) (w 0x27bc41b812681cf 0xd7c1a981ff0d36 0x74c0a8828906b2 0x12415b80e70d1e))) (q (q (w 0x66403483a68407 0x69409382bf02de 0x1b5401189ef022a 0x1a3c101844708aa) (w 0xadc02481d301ce 0xd4c02981ff0d36 0x544144835906be 0x9244918b768047)) (q (w 0xa241ac835f06a6 0x7fc5de86a502a2 0x2b0401340238046 0x714069829f0202) (w 0x16451c8617116e 0x14e5158447057e 0xa2401181f50da9 0x2aba011c1f302a2))))) (q (q (q (q (w 0x1aca069c1b10366 0x6dc27641018b4a 0x25541598504824f 0x16ac0e182b70ac2) (w 0x6c614b8b7a8333 0x7cc0d981d5155d 0x29a459a8692836f 0x1a9c01186a9036e)) (q (w 0x1e220e2c789134e 0x147409341b7836e 0x1e2415b804900ba 0x1aa2024c1c50d4a) (w 0x1f40ab8023026a 0xc36a8bef0d26 0x71435281b70092 0x7cc01186a90f12))) (q (q (w 0x1a2c15380a88093 0x259a02ec0230d52 0x49e0cf86830c2a 0x141428681ed0385) (w 0x6de0c485610b2e 0x7163ee89a70fa9 0xd4439782a90f39 0x37c19e41f586b6)) (q (w 0x5c02441ff813e 0x2b5c0898021003a 0x18342d88235127e 0x1ba400486d88093) (w 0x80e02d805c8227 0x2e32102c0090f1d 0x237c36a420791a6 0x30d457f4209902a)))) (q (q (q (w 0x85e3318b8c8417 0x5da10cc12310fa 0x24c410588d308c6 0x3860ba80e082ef) (w 0xc1c09587f70f81 0x87e469841b05d6 0x9aa113c29d03a5 0xa740e98231838e)) (q (w 0xbac58787c1141e 0xf5c3fa8b03166e 0x2d7c3e481170b5a 0x85c3d186dd0f62) (w 0x2ccc3d186dd022e 0x1b743d8811707ae 0x128c20942178f46 0x106c3908a35171a))) (q (q (w 0x10145c883f8846f 0x8ee1eb8b370156 0x8ee11d829f0f91 0xf5c50d821f0281) (w 0x87c1db8404843f 0x47437e800b0476 0xc2c0e7850a843f 0x17c1bd80c4839f)) (q (w 0xd4406f81eb067e 0x8dc0b681ad0776 0x225419b405f813e 0x2e344ea82cf07ee) (w 0x31649883d711a6 0x286c18384d1089d 0x20fc01a840501b6 0x314184881b109e))))))) (q (q (q (q (q (q (w 0xf5c2d687210fd6 0xcbc10340c59262 0x2b12103c931059e 0x81c104830900ae) (w 0x222202bc5ad018a 0x1d7a062c2d10a3e 0x4fc47d420785c2 0x47427385be8413)) (q (w 0x8c211bc27b122a 0xf7c42742318232 0x7be0f781b28477 0x1fa406d80cb04cd) (w 0x24c0b7423d83a6 0x269c5ed87c084af 0x96e59a879301a6 0x96e12d84a90f7d))) (q (q (w 0x101a12ec29104dd 0x1f22133c4090712 0x1f1c20085f7044e 0x2e6c3e0422784b6) (w 0x9b606f81c30f26 0x2e4402e829d0479 0x7ac02d809f0126 0x1c3d1822704da)) (q (w 0x96c3e385f70f92 0x1f220aac1550802 0x2f743c94227853a 0x9440ee83c50ec2) (w 0x26b413882750b12 0x1dcc4de840905d6 0x225a12dc1550f86 0x51412d426d94da)))) (q (q (q (w 0x96e0aa8b5d0f82 0x1f0c3b9861b04d9 0x1efc0448793028e 0x51e5b680070f46) (w 0x143c0ee8a0309d9 0x51a138c873099e 0x9c43e081e30062 0x4ec0aa83250572)) (q (w 0x1c3d180890f26 0x1f02018c25b0f7e 0x51c0ee81e310e6 0x2243c9803100ea) (w 0x1c3d1825b0f7e 0x23c058403182aa 0x23e1c78be280eb 0x25fc31a80bd09a1))) (q (q (w 0x2e34250818909aa 0x16b41db85c715e6 0x1f0205ec7c90bee 0x17dc2508189031a) (w 0x216c37e413b8b8e 0x2f409d8b8d0536 0x2f63e485f7076e 0x1bf40ae885b1719)) (q (w 0x1f242fb83b70e42 0x2cbc268413b8536 0x5562b4814c828f 0x132c58a81af1401) (w 0x9c600185c284b7 0x73e06f8561039d 0x15f213bc1b50161 0x37213cc5670726))))) (q (q (q (q (w 0x199a06ec1c30392 0x8402e427d83c6 0x117400bc017003a 0x261c2b9401d88da) (w 0x1cd2010c14100f2 0x32c278427f8766 0x2d4403f42838376 0x2c203fc5ad093a)) (q (w 0xb4c24180b702be 0xc24427818f0cf6 0x127406f81ff013e 0x69404683c30b5a) (w 0x2d542a68282811b 0x57e2878784816f 0x26842fa839700fd 0x2df2142c49d07ae))) (q (q (w 0xbac2ae812b0ffa 0x78c507827d04ea 0x1264261428b893a 0xecc00b428f88b6) (w 0x14340318b7c8523 0x15843fe85ab036e 0x18e24e81890b2e 0x5c1de85550af5)) (q (w 0x7ca031c063061a 0x6de00f80150036 0x72a0f9c499002d 0xc43d841cb8b12) (w 0x1e7c2a085c28547 0x8a43f342a78f16 0x3d6391829301ea 0x168a114c0050151)))) (q (q (q (w 0x12841ee84d5028e 0xedc2fe8af3002e 0x96a0a3c5ad0b8e 0x7943cb425b9366) (w 0xa4c038884683cb 0xb7406a889b045e 0x2a8446b841f0872 0x5a154ca6f000a)) (q (w 0x57404c81a30782 0x35400686ff0d82 0x17f42e9800503b2 0xa6c59782a9076e) (w 0x57442d80168133 0xedc04c86f702bb 0x26614d85fd03b2 0x2643c8800d0f65))) (q (q (w 0x3542e98007000a 0xafc12d4099965e 0x1e443d98a6f03b3 0x2cbc04c81470f6a) (w 0x26600380050ba6 0xbbc16083eb0395 0x18e401b81931536 0x1c8c14985490c92)) (q (w 0x1f843cf87db001a 0x36002824f053a 0x1c043e580cb10cd 0x14277864f05ee) (w 0x21440f2419383a6 0x27c41c2829f0326 0x1a5425884ad052e 0x340e9804f088e)))))) (q (q (q (q (q (w 0xa0a04cc0050132 0x1eca0c9c5430572 0x2bcc00b41cb906e 0x7962fe83b70282) (w 0x2cbc53781d90589 0x7943da87910ede 0x1f6a0ecc0070ba6 0x1414e86e901ea)) (q (w 0x76400640f5849e 0x7963f082a6801b 0x263431081930dbd 0x27c437080651472) (w 0x27c4002806b088e 0x12c425683850d2a 0x49c2064193888e 0x263431080e901ee))) (q (q (w 0x1b5c0328bf501d3 0x12b41c281930f2e 0x27c400286950962 0xb456440f7888e) (w 0x3407b81e4805b 0x108a006c09903b2 0x26612781870842 0xc6c1498a3d1465)) (q (w 0x121c45d855d1032 0xaf404c84b1095a 0x2cbc3d284cb05de 0x1c8c2e9876b0f52) (w 0x1e9c3c78147049e 0x24c02e4099801a 0x74c43340f78162 0x12a0c3c0cb024f)))) (q (q (q (w 0x132c025c683052e 0x17440c387a50327 0x1ebc14e876b0f52 0x343c787a70132) (w 0x76616487a08133 0x8a204cc00d0132 0x2640f2c6d90f52 0x17f409d400d801a)) (q (w 0x1bf204cc29d0f92 0x1a1a09dc187053e 0x28e42658683035e 0x4ec3df82bf1456) (w 0x51c02787c30ee6 0x1f0400387b10132 0x343d1879300ce 0x1ba43868708801b))) (q (q (w 0x40e0e981028133 0x61e41088570039 0xedc2a9801d0bd1 0xa342ab425b8c0a) (w 0x96c2b480170446 0xd5c59d83b7005e 0x9fc2378016805f 0x127430281410042)) (q (w 0x8447586e88043 0x340db802f0eda 0xbe24480448043 0x1c010879106fe) (w 0x8d400b4021801a 0x18140a0827f034a 0xa740104235893a 0xedc00e881c8043))))) (q (q (q (q (w 0x170a05dc6050176 0x2ec12dc7e10452 0x1bfa05dc021001a 0x39c14f8971106e) (w 0xef403c843906ee 0x9fc03f80170b3a 0x18140a081d3046a 0x174c006849d0042)) (q (w 0x2b411540e78176 0x6d42e680170aaa 0x1814072896b0be6 0xa92056c5ad093a) (w 0x5340c585690f06 0x127430283dd08be 0x220400b418b8b5a 0x18140dd80cb06e2))) (q (q (w 0x176401680b88457 0x132c58a81e1035e 0x1b7c15f8a2b1472 0x8aa016c6e3000a) (w 0xb4056c0ad0316 0x34370829f0d96 0xb607380bb0042 0x83c039806f0ca9)) (q (w 0x140548a210982 0xb414b806f935e 0x8a436b402d8176 0x39c01680738f32) (w 0x5400d805c805b 0x1f541144015803e 0x7e00a802c8037 0x292c2b881bf10cd)))) (q (q (q (w 0x1ecc1bf82bf121a 0x1c0e98103013a 0xb411486da805b 0x7c2da87910f6e) (w 0x7e00680070042 0x862d68605030d 0x843d782350ba1 0xb411486d8805b)) (q (w 0x3600f87a9001a 0x1e9c0068b9b0f41 0x572006c01f0f1e 0x210a00fc5fd076e) (w 0xa4c0df86490442 0x226c02881dd0052 0x27c14e87db0e46 0x7c3dc824f000a))) (q (q (w 0x186a016c0df036e 0xabc09f854901fe 0x1c24597880900a2 0x1c043818723053a) (w 0xb412780050536 0x91c324402d801a 0x26ac099899d0106 0x54c14980050056)) (q (w 0x3d2015c0f902b2 0x6dc37186cb003e 0x1a405840838536 0x3e446a8159037e) (w 0x16c414080df0106 0x72016c02d001a 0x234262401d876e 0x181440f801d0786))))))))) (q (q (q (q (q (q (q (q (w 0x7c37c401d893a 0x6dc14e829b0f5e 0x1a8c060402d805a 0x15245e6866d0107) (w 0x1ecc265868305de 0xc6414e837f165e 0x1ec43db87b5001a 0x15c2046c02d000e)) (q (w 0xac36d40b9834a 0xcb415080b88057 0x27c04e81ff06fe 0xac06f83c3000e) (w 0x1edc00683190c0a 0xae016808d000e 0xb4015880b0f41 0xb626a86348057))) (q (q (w 0x23651783e51465 0x52405881c700b9 0x19205cc1d30296 0xe141b4816301d2) (w 0x1b72032c4b11152 0x51c12d40bb8452 0x2bc1f484588183 0x84c05f83d1011a)) (q (w 0x67c341800509ca 0x66a046c4cb05de 0x12c40268385084a 0x5ac0718695095a) (w 0x1404f81d30172 0x14059404d888e 0x1b842e9844716ce 0x2d9c11480df009a)))) (q (q (q (w 0x2042026c5d3088e 0x2e411884130476 0x20a057c09f03a6 0x1a0c4b3864f0cd6) (w 0xe1405786e10996 0xc6425684b1090e 0xa5c2e98b67000e 0x13406f8289088e)) (q (w 0x174c2238b670452 0x45402f404d8182 0x27c0e980b902d6 0x1343e180bb01be) (w 0x25ea026c02b001a 0x7ac0df81dd14da 0x1c3b789b90162 0x74c3d8868305de))) (q (q (w 0x1c08187b30996 0xac04f80070f6a 0x17e006804d01be 0xdfc597808d0f65) (w 0x192041c0070f6e 0x17c36d8083088e 0x1ed43db876f0f62 0xac0068319009a)) (q (w 0xac0a3404d800e 0xa7c05686ca80bf 0x220a032c5c3002a 0x26c411f830902e6) (w 0xf0c06f85c300ca 0x7424e8605103e 0x34015805f002a 0x117c0908016803b))))) (q (q (q (q (w 0x181440f801508de 0xf344ae4065893a 0x3cc0a983ef0256 0x27c405440838e12) (w 0x10e403280050106 0x17c00e8605103e 0x76026800d093a 0xcf202fc1a50ead)) (q (w 0x37c1e1860503f2 0x1c04f81030f66 0x1c3db82288107 0x743da80830db6) (w 0xac0068007009a 0x13605486d8803b 0x71c0a581490045 0x74c08a812702d6))) (q (q (w 0x3401581e5013e 0x51c3d785d1003a 0x1eba041c01d0056 0x7643d1408d8ba2) (w 0x4c2041c083003a 0xae405881bf0196 0x743d38083031e 0x74c006809f01be)) (q (w 0x3600e81e50056 0x1ec200ec4a1002d 0x144382402b800e 0x1b72028c89b045e) (w 0x140c16e40838546 0x5344958016815b 0x142057c3b70bfa 0x158427980af0fc2)))) (q (q (q (w 0x14614e800d0386 0x27c479890101d5 0x158421881cf0386 0x2be520859d060e) (w 0xed40078b09084d 0x2a8435e857d0aee 0x1e442fe888f090e 0x16ac003837f0f62)) (q (w 0x3e00681c30ac2 0x197a059c051053a 0xc0c2b8801708ca 0x17f45c7821d0536) (w 0x340e1856106fe 0x2ce02880b3053a 0xd345f583bd002d 0x181424e81890b2e))) (q (q (w 0xa741bf40b99486 0x2e40038791005e 0x340e180b30a7a 0x88c2b78bb08167) (w 0x31c12a81b50332 0x1b4c42588670462 0x2ee0e985ab022a 0x2fe26780cb1181)) (q (w 0x17f4579814d002d 0x6f405f40c1876e 0x39e05486dc817f 0x3a62b080c104b5) (w 0x1fbc32688db0795 0x26e401b80710d2a 0x111c14b80050f2a 0x124448d84b0806f)))))) (q (q (q (q (q (w 0x3ce45480eb9372 0x1401b8a2b10a2 0x2fc0e98447052e 0x1584060844716ce) (w 0xa7c1d08026806f 0x22dc30b83d302fa 0x1b5c36f82bf02e2 0x140354027888e)) (q (w 0x9a035c44716ce 0x1420084f3006e 0x3042238b67017e 0x1407940278ac2) (w 0x2bc36f8a2b088e 0xa5c03580270632 0x158406080bf16ce 0x3405980e9088e))) (q (q (w 0x77447786dc804f 0x1f24439813b006f 0x3405985610182 0x15840638a1e81d3) (w 0x7240f540f38386 0x5d42a740f58386 0x219c11181c70332 0x2aac034827701ea)) (q (w 0x45407982eb0622 0x70c0e9890d0dfa 0x39c2b080c10f92 0x143c980e90f7e) (w 0x5400680b30f86 0x2bc01b40e9804e 0x158401380e90862 0x65c5284027801a)))) (q (q (q (w 0x121c0ca82290176 0x17f40078af30312 0x1c1bf87b70b8e 0x70c01380b3002a) (w 0x72c3c8400f801a 0xdc42986da806f 0x2fc2e9800700d6 0x3ac2564037888e)) (q (w 0x2d9c00287b31456 0xc6422382970ba6 0x2cc05f8037000e 0x3c223800d004e) (w 0x24aa007c0270056 0x290c4d880170c0a 0x34013c5610386 0xa743d7400f801e))) (q (q (w 0x1443be87a08057 0x88a01bc00f049e 0x3741ef814901c2 0x9ac0638199036a) (w 0xc4408a81d30462 0xdc0e9811501e6 0x13400a800d0b56 0x1ebc2e8876b0f52)) (q (w 0x3c00685610182 0x3c3d181d9006f 0x27bc1de834c801f 0x70c0078a431362) (w 0x104a006c00d006e 0x3b41a3400f8142 0x13611486e8806f 0x2022028c1a31529))))) (q (q (q (q (w 0x50c44d81df0412 0x2314007406b849e 0x28624e800f83c6 0x2be14f800f0e01) (w 0x7ec09f82ff06a9 0x94453682870286 0x29bc33a88470cd6 0x2ce4dc80710486)) (q (w 0x9b44f38c1b1179 0x112c01d40bb83c6 0xedc579801c817f 0x258200ec5fd136a) (w 0x268c52684cb180e 0x33c13940e983c6 0x2843ed40eb84a6 0xa6401b83c481db))) (q (q (w 0x111c5b380051136 0x2fcc10040378ba6 0x17f43e440f390e6 0x2b43cf40bd817a) (w 0x23440bc40ad95be 0xe8427740f591b6 0x1a0434a84b1187a 0x111c14b864d0c9e)) (q (w 0x17b401640f995da 0x7457980c1002e 0xc2e185fd076e 0x14e0298c3c805b) (w 0x1aa07fc18d0019 0x140e080ff0faa 0x306c09640ff801a 0x9b2081c0050c36)))) (q (q (q (w 0x237408189f50fc2 0x3fc59785c313ce 0x1403540ff801a 0x40e006806b8382) (w 0x14d43e686250fa9 0xb400681030a66 0x342d680ff09a2 0x301434e402d800e)) (q (w 0x1ecc52689a30abe 0x1edc1bf81e3165e 0x90c05e802d0f6a 0xda016c007001a) (w 0x196402940378382 0x3e434084d31456 0x9241218297112e 0x174c5b38007000a))) (q (q (w 0xde0068037088e 0x16142c5825101e9 0x9bc1c582510d72 0x1f0c002827d141e) (w 0x19ca029c2f703c6 0x28ac52680e91472 0x78c17b826d00a6 0xb401b87c30f82)) (q (w 0x2ca016c00d000a 0x3cc05689030fc2 0x1c01684f3001a 0x15445804053800a) (w 0x22ec0a68487002e 0x2b62b085fd076e 0x2b43f0806b04e1 0x34003802d00a6))))))) (q (q (q (q (q (q (w 0x121c4c585e480a7 0xdfc2e385fd0312 0x3405e802d00a6 0x1a1a01bc03700a7) (w 0xafc02c8a39012a 0x14a02cca2b0486 0x1284266406b853a 0xcac2a680170b9a)) (q (w 0x2562b0825901e6 0x7f413681910ce5 0x1dcc0f082bf03ee 0x2ce2208a2b0f86) (w 0x7f41f587630c91 0x150c26f84dd052e 0x2a342bc84e10dba 0x145c52083c70992))) (q (q (w 0x1dcc2b080b30f26 0x92435f82430f86 0x1ec403580950f7e 0x340168053000e) (w 0x267446140b3806e 0x15e427086dd0a86 0xf1c0ee84c9151a 0x1e4c28b84311482)) (q (w 0x2cc14b80590c92 0x1afc03580950f7e 0x1f0c3d882490486 0x1c02980370ee6) (w 0xb60168561001a 0x3401680ed0042 0x1b24491804c806f 0x14f459d850f01aa)))) (q (q (q (w 0x92401b85610172 0x16d201bc02d001a 0x29dc3c8853d01d2 0x1edc1bf8489005e) (w 0xb40038243006e 0x290c031402f801a 0xde10a86050ac2 0x34491800f0d85)) (q (w 0xa2c370400f893a 0x78c29b80ba80a7 0x1814029801b000a 0xb40068249001e) (w 0x16605086e080a7 0x18e00287990151 0x924007805300b2 0x1c02007c00d005a))) (q (q (w 0xa7c00780650142 0x3e006802d005e 0x2bec13182ab03b5 0x115414e84c30a7e) (w 0xef42bd85c106fa 0x8e4286830d002e 0x143c2cb859b115a 0x290c0c480370bea)) (q (w 0x16c400785610172 0x9240178605002a 0xb424e85ad001a 0x1314179812e801f) (w 0x181400386f1034e 0x9240c283c9005e 0x3e007802d001a 0xb645d855d04f9))))) (q (q (q (q (w 0x1e3c017c243017d 0x1aec0958251020e 0x54124827504de 0x1ebc0f1876b0f52) (w 0x3c006802d011a 0xb447786d8805b 0xb600681e3001e 0x3041d5803b0f5d)) (q (w 0x1a042ae838b04a2 0x283c13784af170e 0x924121826d04fa 0x1dac3d4802d090e) (w 0x1e8c00681e3001e 0x1e8c0ec800f0f4e 0x2b4015402d801e 0x764016800f0f46))) (q (q (w 0xba015c00f0f46 0x56c3c7802f852e 0x3043d7876b0f52 0x1e8c01685610f42) (w 0x1aea01bc00f001a 0x92400b843900a2 0x121c25184a1095a 0xc36c8115006e)) (q (w 0x1e84060808d012a 0xb42b0800f0f46 0x1e8c164802b001a 0xa2c3d0402b801e) (w 0x181400781e312f2 0x832016c00d0056 0x5140ee8803014a 0x248c3d089790efa)))) (q (q (q (w 0x8a412486d90d76 0x3401586050f52 0xb43d385610b56 0x57c00b400d801e) (w 0x3e2b086051486 0x11cc1fb83790bcd 0xc7c45a88e88057 0x118400b402d85d6)) (q (w 0x6841db865f006f 0x16b4571841480a7 0x13f202cc00d07ae 0x16b408e81d301b2) (w 0xbdc05f406b87ae 0x14c2e186e3052e 0x1ac36b86e1001a 0x236006800500b2))) (q (q (w 0x1f2403582170869 0xf8c029808d0dba 0x132035c401001a 0x2363dc8151053a) (w 0xa2050c0530019 0x86a014c0cb0376 0x5645b285d5005a 0xf5c2d683e302ae)) (q (w 0x1bc3cc40a5801a 0x1ac037c2290422 0x213c42e8a3480d7 0x54498820b02ee) (w 0x36c2278a1a815b 0x213c41f80ad1036 0x205406c841109a2 0xf5c2d680b3806a)))))) (q (q (q (q (q (w 0x164035801500a6 0x6b40b7406b801a 0x19ec331809300ea 0x2ccc11e80170046) (w 0x1d7c08e81d3166e 0x8e0e183d70156 0x21b457081c714a9 0x8b4456822304aa)) (q (w 0x28441eb85ad123a 0x97203ac0150246 0xec03a822f036a 0x1dc2258123069e) (w 0xa7c14b86cb00e2 0x284401186e30dae 0x96c002806f001a 0x1640358a1100a6))) (q (q (w 0x1f0c073403b801a 0x16400280230076 0x8e006806b1422 0x9e404781bb0a29) (w 0xf5c03f8285130e 0x16b44d0801900a6 0x70c05c403b8c0a 0x34011803b00d7)) (q (w 0x279c61c80a48047 0x1f84011807d117a 0x16400680530b86 0x14c3cf403b800a) (w 0x9c201dc00d0076 0xec20880350302 0x341eb85ad0802 0xee00a80590046)))) (q (q (q (w 0xf5c41e89f1005d 0x8c01d8059001a 0x14c371802e80a7 0x14e01180050076) (w 0xb3408286330cc9 0x294067802d0002 0xa7c45e8c331226 0x341eb83e30b5a)) (q (w 0xc269807d000a 0x16402980230802 0x9406640018076 0x364095814900ba) (w 0x341eb85ad082a 0x403980230f32 0x16b450880b28003 0x174c000801507ae))) (q (q (w 0x602c800d0076 0x1fdc00b8b370f81 0x87c17584630256 0x2c08e84151666) (w 0x8c1eb85ad1342 0x19c000800d00b2 0x1d9405740018002 0x116c5998017125e)) (q (w 0x2d4441f83f90046 0xf5c00085ad1342 0x2ca42e18015001a 0xbac49282b9117e) (w 0x16b44d08b51107e 0x8c000805907ae 0x1e5a012c015001a 0xfe45b5892f0fee))))) (q (q (q (q (w 0x943cf829d107e 0xf5c5a880190046 0x268417583430256 0x34000817b0b5a) (w 0x171c0154001802a 0x45c0284023801a 0x1b2421c86e9004b 0x1f2455084ad0eda)) (q (w 0x121c00683d70046 0x128c2508017093a 0x1f8402640238002 0x128400b81a10057) (w 0x401181510946 0x2d544e34023801a 0xee0d08016805b 0x8e01180a104b5))) (q (q (w 0x4745994051853a 0x70c527405387ae 0x1640c986e080b3 0x11d41cf89c706f2) (w 0xa7c36584af0246 0x121c00286e30dbe 0x14405b80530046 0x425184a1002e)) (q (w 0xc640374023801a 0x14c24e80670046 0x128c250801700a2 0x5a011c00d0002) (w 0x12b421c8bf9004a 0x121c3748aa10d92 0x128c25080170342 0x9614e800d0002)))) (q (q (q (w 0x1b8c028c005005d 0x942e180530046 0x128c25080170342 0x234012c00d0002) (w 0x128c25080170342 0xa02cc00d0002 0x1640718439005a 0x100401288bd095a)) (q (w 0x12842518487001a 0x1bf2012c0230002 0xa7414d87c916be 0x128c250801700a6) (w 0x424e8025001a 0x424e80250dba 0x1b5a011c0231446 0x1e7a012c6e913aa))) (q (q (w 0x222a016cb5f0eba 0x1e7a02cc0df013e 0x27543b640678342 0x128400b802d00ce) (w 0x3401180010946 0xa74012402d853a 0x128c25080170046 0x96016800d0002)) (q (w 0xc7442788951265 0x2ccc46f83f70246 0x1b5c40a89d5059e 0xf5c2d6802500a6) (w 0x128400b849d001a 0x5401180010946 0x5c14e8066804b 0x400684a30942)))))))) (q (q (q (q (q (q (w 0xa7404c402d8046 0x54c0958417015a 0x12b421c83ff01c6 0x54424383d70b5a) (w 0xb416789d5004a 0x425184a1002e 0x18c012402d801a 0x24cc02e40258046)) (q (w 0x237c0918895109e 0x27541678b3307ee 0x16b40168025102a 0x5c24e800d07ae) (w 0x5400084a30942 0x1e4c4ea8226804b 0x128400b800d0046 0x424e80250946))) (q (q (w 0xb410c8056805b 0x128c01180250f26 0x60068001093a 0x5a011c9f911cd) (w 0x6e42dc402588f2 0x96409c8778805b 0x1f9400a801e80af 0x21fa00fc707053a)) (q (w 0x290c0a040678346 0x261c1e183bd002e 0x1b34061406f80f2 0x24c08d407381a2) (w 0x11d4231801680eb 0xedc57c865e80ef 0x23623b865e80f3 0x88a00fc29b003d)))) (q (q (q (w 0x54396408f802a 0x26600a87388127 0x672050c01510c9 0x5404340a5802a) (w 0x5600a884e810f 0x23ca055c4a303e9 0x1d84469859d14a6 0xf7c05240ad83e2)) (q (w 0xc040ff40a592a2 0x106c3bc40af8762 0x2cdc32140ab8156 0x145c18380ac8167) (w 0x2de15c8328815b 0x2c8201dc3b70075 0xf5c52a8a6b0026 0x212205cc9a70282))) (q (q (w 0x7c3008a5f03de 0x2f614e87da8177 0x297c01d81b3031a 0x32201dc9a70282) (w 0x3f405e83b7004a 0x1e5c3d387cb0f02 0x12a401d89a70282 0x634069402581a6)) (q (w 0x7c05d8b35004a 0x9623581cc803f 0x276a01dc0070f59 0x163459340bb88d2) (w 0x2f60d48605186e 0x6943e2825f15ad 0x30e31186da817f 0x17202ac0550f79))))) (q (q (q (q (w 0x223204bc0970116 0x202c06140c98366 0x30a00fc01f164a 0x1ab402e40cd8592) (w 0x1b5c01a86de819f 0x34e003811281a3 0x1ed206ac001003d 0x43db40d98002)) (q (w 0x3a600087bc81cf 0xa42076c0010f61 0x163c32f40f5877a 0x3f600086da81f3) (w 0x15b201bc473006d 0x3fe3028c5b01e6 0x8a2081c0010f65 0x41e200810581ce))) (q (q (w 0x1e42089c1290f6d 0x43c84117840a 0x49e00086fa8243 0x11ac012898703e5) (w 0x2743de4025883a 0xecc1a6409d8546 0x4b60de800f801e 0x3543be80f90f79)) (q (w 0x7c006829d049e 0x216042805c803f 0x24f461b828f002d 0x6a41e480d58c0a) (w 0x7c597804e81f3 0x4be3038236809f 0x4ba098c01f0f3a 0x13c015412f803e)))) (q (q (q (w 0x13e26980d08057 0x1f92015cb2f0055 0x75401640d1965e 0x74c135402d803e) (w 0x4ce00f811d0196 0x22409080e700a1 0x14fc06a40518056 0x5c1d9829f0113)) (q (w 0x2c7c124801f11fa 0xac08e805101da 0x4cc1648051803e 0xa7c12480888273) (w 0x5c1d9802b0113 0x7c47e811d163e 0x4cc02881390062 0xb2c08d881080a3))) (q (q (w 0x30c1eb8053040e 0xb241514139803e 0x2f4363413b8802 0x3fc3ec40bd8492) (w 0x4e405e813a827f 0x1b72028c13300a2 0x1b9c00086db0592 0x2e6c370413380a2)) (q (w 0x1b6c02781bb001e 0x14437381330002 0x1b841788a0e8273 0x13c18c86db01fe) (w 0x1b9c00081390266 0x39c114804f80a2 0x3fe14f82f480a3 0x13a099c135009d)))))) (q (q (w 0x1a401441398b66 0x4cc0ab4069803e 0x1a6027813900d2 0x2db45a08267169d) (w 0x14335861507aa 0xd43cc4133827a 0x1b403e81330c92 0x55c512829717da)) (q (w 0x13c028802b027a 0x2a64034402b80d2 0x12842fc4051809e 0x15c2b080f30b9a) (w 0x1a402887d90b5e 0x13c458802b0f76 0xac01a879d00d2 0x2b8952))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761401),(1,8412152194057900466201),(2,67),(3,712789),(4,139102516093015),(5,990910129816936500),(6,1736825),(7,127558852845793),(9,10201784453),(10,968384434159108228),(11,14631420108),(12,123709488275657),(13,15435874329),(14,16980304062),(15,53),(16,16980386007),(17,9335115478367811109028),(18,1013427027636887700),(19,15503990824),(20,1031415583260180520),(21,1876181),(22,1153058410315161640),(23,4612163453319102611497),(24,123155570753623),(25,74959046186400533894053940),(27,139103053717710),(28,74961296923356459604623382),(29,136353669906519),(31,117112150016204),(32,611612505554079163135789662260),(34,1139536065151549513),(35,138555176222816),(36,1121520017173307552),(37,309517050156049053027022741570),(38,138548666663018),(41,968391031631585332),(42,136903559970902),(44,959379434061897768),(45,84121834545192),(46,9798992004),(47,8301863581822665949236),(48,15033171993),(49,13422362649),(50,123709488177309),(51,7416298266895443984529),(53,127008694263848),(54,47831507476487),(55,15101296855),(56,6510207049),(57,569512871704780454913102643334),(58,74961333605192469249458216),(59,121510330744989),(60,1139547059596730488),(63,8486515702034146640072),(64,68725987008597),(65,123159664394264),(66,689131017068421252),(67,1013427026496037017),(68,8301994214249406111785),(69,110510113611816),(70,16980287645),(71,12483674284),(72,1139534415145902166),(73,139103322153108),(74,8523427204580208181289),(75,110510717607976),(76,9335065928324669931654),(78,963854441219096662),(79,110511187370024),(80,140754468700334),(81,64684910501922991736430617),(82,40878426356969672063349077488035856529),(83,130302598029444),(84,7114080281),(85,9150553446640075604040),(86,9150625510284850307192),(87,968387732828266536),(88,1044936279626678312),(89,571997214854623054744234729620),(90,262472608284858969597722181678),(91,108307264643080),(92,75264044954699308977029268),(93,9335169517714511937656),(94,9150598487584352960553),(95,77380403053817254733095032),(96,16980492503),(97,117655797940248),(98,125907840344200),(99,124806918996020),(100,2039848),(101,125905154768936),(102,117655798030360),(103,8412674674293281439876),(104,136354810790008),(105,684615321202122776),(106,123709354016928),(107,136903425425480),(108,126451958202454),(109,12013690932),(110,1108012517094187048),(111,15638011944),(112,7748474770410060284051),(114,15101190334),(115,8121049174),(116,138546787590230),(117,2550308883),(118,123153423269974),(119,14942159953224739758086),(120,1117018609722662951),(122,15101280465),(123,70124486678142078575231016),(124,123709353566353),(125,828752501658509364),(126,83571004588056),(127,68725315895321),(128,16711360564),(129,125352446558294),(130,8120877081),(131,14429397017),(132,84122639949876),(133,37782843036624882242256962),(134,86321663205428),(135,1031422182813761588),(136,117107988783156),(137,117656066662507),(138,86321931657268),(139,9335016381576574042184),(140,84122639835188),(141,9150553418602596302968),(142,117108257234996),(143,86321663090740),(144,109959283654728),(145,117108525670452),(146,117107988668468),(147,85770027843612),(148,68177841971287),(150,127008962781224),(151,1139547609218220185),(152,9335011877979094450248),(153,119989097654502485888385028),(155,707149264204210309),(157,15033638999),(159,614087478790720267318989733929),(160,126458535796936),(167,127558851682329),(170,140752186957999),(189,139103322169557),(191,9445859000900963131591),(193,136903559790678),(194,117661972430864),(216,37782842964560689389445145),(218,95118829191208),(221,15638241320),(225,15638257704),(226,8053940326),(227,90718635196456),(230,123709958095049),(231,127007082995752),(232,101716034101288),(233,101715093651496),(234,136901613223976),(235,125905155432500),(237,1026915284114505769),(244,262474421304599456974347902997),(245,1044936279760896040),(246,95668719894569),(255,936859236700463144),(257,689131016531509288),(274,1121520016703037492),(276,868377),(277,1031448024356126760),(280,828746453001601064),(281,9445854452216728027188),(288,8818480512172658098312),(290,222108462686237),(299,6789122479188067000360),(302,90169886015526),(304,101715899752500),(306,101167016345652),(308,97867541938228),(309,101166076821556),(310,222108462686246),(317,136901614051380),(319,77380550627781392973029529),(354,1139536064412590180),(356,794711),(367,1153049061916008647),(374,170158797780152179095356909785056599679001),(377,1153045213423575185),(381,12027664488512367419398),(398,959348643239198744),(400,138001058529332),(417,123709488275606),(430,68725986926609),(447,138552828133500),(475,16980304079),(526,1013427027905683604),(536,1071983719337238694),(537,8301994212603360124980),(543,262472608211071987804788867101),(550,53331481927709),(551,9076816019291618295955),(580,16980418785),(596,2040037),(608,4899151889),(616,15436906723),(618,1153060607727394868),(621,67707225059972261620293657),(636,1121531562246217780),(640,1648374095244804134),(670,15503990985),(672,3911146639524423548953),(685,1135037413527748780),(696,117661972529180),(704,76171108330861195588894895),(710,1117016417612955768),(729,1368089),(733,116556286443604),(734,1121523864993734708),(737,138546787024920),(747,477413449425813520),(780,140752992264399),(789,990910129816969268),(794,9335160511064878801074),(801,68916630976878448095764628),(802,216061148872750),(804,217710416314414),(811,207993875794555023565875363844),(815,2072796),(817,120410818715796),(822,3318087),(827,117657945415704),(831,990909030103982132),(833,6913040431),(860,309517049787042102961597005870),(866,74961886858860704769318934),(885,990909028358987828),(888,117658214178902),(903,9150634525732254580777),(904,9150598491986426708088),(905,5838782489),(906,125354795573348),(908,1220633),(920,136904834859108),(932,7181320242),(942,959379434061930649),(943,968391031027605556),(958,712754),(1003,127007486189734),(1009,9298064345537507721318),(1012,1026937826451808308),(1013,959382182840803380),(1018,118211594543302),(1021,5838675988),(1022,140753462083795),(1023,1153058408234164276),(1026,1153060607123234868),(1027,9445872506202152935572),(1034,968391031362986036),(1046,1237042),(1050,7932928701997742448692),(1053,140754200109240),(1056,1153045214430568608),(1058,9150274193224595308596),(1062,117110337593396),(1064,55615199843208263807606836),(1077,1139527816062410804),(1078,102815344263220),(1089,85772108537880),(1090,9187433413538822389784),(1096,1117007620042850320),(1097,136349106503721),(1112,47833655091225),(1122,1237030),(1124,959367887646302260),(1125,120960574447668),(1126,1067478469435760772),(1131,53332488560657),(1137,1564845),(1143,311321),(1144,1044961022799355956),(1147,136904567431383),(1150,1013430326977044532),(1154,136904567431352),(1164,990909030104014900),(1165,262470492148165809933201719354),(1169,123709487784081),(1170,118211795779732),(1176,118211795869897),(1184,828750302635278469),(1189,463918595878494230),(1191,1108012517094449353),(1199,77681785940469776760602760),(1201,463926292795432998),(1204,959382179619610757),(1207,109961632784456),(1208,138551888150600),(1211,136904298799288),(1212,712742),(1226,46731190542344),(1232,1108007568553976006),(1235,2040039),(1240,15571099855),(1243,9187491968584946090036),(1244,6510305365),(1247,204820),(1253,56631627399209),(1256,139104933036233),(1261,136353804877944),(1262,140753059307721),(1265,7674750846159742443653),(1267,2751668231),(1270,68725986992208),(1283,8560226109437932413063),(1293,76170591758968490734878868),(1297,4899282969),(1298,385046),(1299,9150553451591300604024),(1301,68726255427661),(1312,127008761372873),(1313,15503991003),(1315,56631627014151),(1318,56631627472937),(1322,8412674679794329354372),(1328,9999933465),(1332,463918595274252313),(1337,131398552559657),(1345,70126110207819738898407560),(1349,1044949476249747589),(1353,6308945942),(1356,6912548889),(1361,563005485335814217),(1363,6308945945),(1364,1139534415078654100),(1385,1153051262550024393),(1401,17181941965),(1404,9335169515514951745656),(1405,136351858229289),(1417,75319298277412),(1429,9445746397715937599641),(1431,2072805),(1432,9150490359409638965264),(1434,2040009),(1435,127008023134415),(1439,16712007905),(1440,47833453633555),(1446,136904768757975),(1448,123709488251015),(1454,6912925737),(1485,6912925769),(1489,990909029500002437),(1496,9076870068535266394247),(1517,463926292795433001),(1526,1677901829),(1540,16711753912),(1556,6510272537),(1564,32038969374668932109213702),(1565,32039854985043497655418902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752866 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xd600f846b1231 0x1e5a027c1e30e25 0x3437340519162 0x7c01581d300af) (w 0x3dc02d80b080d3 0x3437380fb00b7 0x32c01581bb00d2 0xc640554069803e)) (q (w 0x924448833e8157 0x147c08d816105b2 0x31404d889281e7 0xac00680f30156) (w 0x7c08a825c8137 0x31614f87068157 0x3ce015800d0156 0x46c06281a30149))) (q (q (w 0x1b1c07981d704c2 0x1f640f1809b0492 0x16b459785c3012a 0x7c034802b001a) (w 0x296015800c8137 0x75c08d8b1302c9 0x45405581a3037e 0x31400f82490d8e)) (q (w 0x170c04a87d903c6 0xac034809b014a 0x1eea034cb2f003e 0xac0348095801a) (w 0x43a034c02b00ae 0x26e00f88f10b3e 0x1a401580a50075 0x1f942a580228077)))) (q (q (q (w 0xac3d68439088e 0x8e00f81bb0196 0xe144dc82971235 0x1f741ae84ad13da) (w 0x8e011802b0f5a 0x8c59885b30051 0x1eb42a0801f0f3a 0x8e06887dd0056)) (q (w 0x8c014c0f111dd 0x12a405280050076 0x269c54c87b48047 0x15600380548077) (w 0x7c01588851209 0x2ae00687ac80d3 0x8c01587a300d2 0x34600f826480d3))) (q (q (w 0x9aa079c01f04d1 0x7c091410f803e 0x42600f81088247 0x462088c01f0221) (w 0x7c0924119803e 0x36e00f80da824b 0x211209cc01f0cfd 0x7c4424143803e)) (q (w 0x53600f875e828f 0x1fa20abc01f0641 0x7c3f54159803e 0x57600f865682b7) (w 0x18aa001c01f0005 0x7c3ff415f803e 0x58e00f881482c3 0x20d2005c01f0015))))) (q (q (q (q (w 0x7c4024165803e 0x5ce00f885082e3 0x1020bac01f09a9 0x7c2de4041803e) (w 0x5e600f88c882ef 0x21320bec01f1195 0x7c18e4181803e 0x62600f89b6830f)) (q (w 0x10ca0c5c01f0b85 0x7c435418d803e 0x64600f88fc831f 0x13e2086c01f0219) (w 0x7c13d4193803e 0x45600f8114832b 0x1baa08ec01f0239 0x7c08f4197803e))) (q (q (w 0x66600f8232823f 0x8920cdc01f10d9 0x7c0ea419d803e 0x32e00f80ca833f) (w 0x31a0d0c01f03a5 0x7c0e340c7803e 0xce00f80328353 0x4020d7c01f0369)) (q (w 0x7c07d4101803e 0x6ce00f822a81f7 0x17a0dac01f0461 0x7c029405f803e) (w 0x14e2d28192803f 0x32c0d080fb00b5 0x2d3402b405b8376 0xac0dd80230dba)))) (q (q (q (w 0x1a402d867700b6 0x3ee07687c680b7 0x3b43e3851d02ed 0x5de01180830062) (w 0x4540b381370109 0x344918892810b 0x241209bc02b033a 0x181405f4167832a)) (q (w 0x345ae80c2817f 0x16c0bb81370056 0xac47b805680b7 0x19dc011805b0dba) (w 0x3ea02bc06900b6 0x1f0436e8031134e 0x3a02dc0570046 0x59c3ec800f8a1e))) (q (q (w 0x1a6052805b00ae 0x15c034800f0dc1 0x2a64064400f80b6 0x1f1c4d387c1001e) (w 0x6ca011c023014a 0x26c0cd808f02aa 0x1c6430281bb0196 0x17202bc023001e)) (q (w 0x41c007405b823e 0x8c47b80570052 0x12241bf4029801e 0x67c4bb40578056) (w 0x67c020802c80d3 0x6ec065802b0c1a 0x7a435c83ee805b 0x2a9c1e7849503ce)))))) (q (q (q (q (q (w 0x10609e8275052e 0x1f743dd812d0fb2 0x15c01580690f5a 0xf3c09686c480af) (w 0x1eb43dd879d027a 0xae0158057005a 0xac3dd80f10e25 0x4fa016c51f167e)) (q (w 0x15e3dd879d14d2 0x269c01d804f00a1 0x294015802d00ae 0x8c00780050052) (w 0x1b5c0c4879c801f 0xa602387e48047 0x1eea015c05513b5 0x1d40b4402d8306))) (q (q (w 0x68408a81a500be 0x1b7401880fa8077 0x11e006802a8063 0x2952027c09703d5) (w 0x4741eb80af036a 0x146007800b00ee 0x17202bc94f002d 0x14202fc111024a)) (q (w 0x5454140518342 0x27c0b581090232 0x3da00ac00f01be 0x52c0a4811b0352) (w 0x1a60d0801501be 0x17403ac1a9021d 0x1d204bc181030e 0x17203ac05d024a)))) (q (q (q (w 0x60403a409b8352 0x16e086805a80eb 0x2960f188c50829 0x172057ca990f81) (w 0x4e40be803f060a 0xfe02c8ba303fe 0x76a02cc2df002d 0x281c0f680f3042a)) (q (w 0x1f5c18183b10197 0x16541fc815b006e 0x15a078c00f0b26 0xffc2ce83d9059e) (w 0x2a2c06540578272 0xc0c4a783b10b3e 0x3c402b80370fae 0x65441d4037801e))) (q (q (w 0x3c36f87950c0e 0x32e09786d680af 0x2952069c0d30dcd 0xb143e940f18b42) (w 0x4ca07bc00f0fa2 0x41e09e89e717da 0xc2405881490135 0x7fc06f809f002a)) (q (w 0x560d080190786 0x1b6a04dc17b0121 0x2504101409d813a 0x46c0b540b182da) (w 0x26602f80988213 0x65c46683c3007d 0x182c05d8aa9100e 0x436007811d0342))))) (q (q (q (q (w 0x22c0d580a70481 0x2104569857d0022 0x1e741e180df0132 0x276c02280a102e2) (w 0x46007860b0176 0x7fa022cbdb0dc1 0x257c01f405980b2 0x1641e1811d013e)) (q (w 0x37c1e18191031a 0x46c08c825680b3 0x1b9a04cc1650162 0x1c52050c19f0342) (w 0x3416487bf010e 0x3dc00781a10206 0x1b7c00787d10002 0x1f3405440a7801e))) (q (q (w 0x29e00280a7001e 0x2a60d080fd0141 0x10fa027c0df009d 0x13c09088d700e2) (w 0x1a74125850103ba 0x60434186450ca6 0x140738127052a 0x1e603c80c2809f)) (q (w 0x1e4027809b01d9 0x13e05380a9031e 0xf1c4ee8af9007d 0x37c04f816f035a) (w 0x17f4018848f0072 0x50c0868145031e 0x100406980090342 0xfe1f1818b009e)))) (q (q (q (w 0x5e4126882d02d5 0x22c00086db023a 0x3c2027c0a900ea 0x3c0d08179036a) (w 0x5c0ba863480eb 0x17f41db8af30bda 0x762d680c1003a 0x3c045c4f309a2)) (q (w 0x62c01f80ab008e 0x24094804c807f 0xfc0068151020a 0x1eec04587e4808f) (w 0x1f1a026c047001e 0x10040a88c290022 0x11c3f2804d007e 0x111c515810a8023))) (q (q (w 0x44002804f0156 0x48201fc0a701ce 0x132c002803f0096 0xfe05380e70022) (w 0x21c023c29f024d 0x3f401f80ed001a 0x42201fc0a90022 0x27c034811d02c6)) (q (w 0xfc3dd86e70152 0x2c0a084808097 0x2aa026c01f00a2 0x12c3ce804d02e6) (w 0x442e984f3094e 0x1eec37380a9014e 0x12ec0bf404b807e 0x2c4d08157002e))))))) (q (q (q (q (q (q (w 0x12742d6811d003e 0x34407183f28017 0x9fc03f85a1079a 0x2ac15f84550c0a) (w 0x543ce81410016 0xec24e87070132 0x1b9c3dd804b01f6 0x174c27980a9007e)) (q (w 0x8a4005c0a70022 0x1dc0af401581ce 0x286c06d844e803f 0xee02f805d07f2) (w 0xf5c498801f144e 0x16b42e9801902c6 0x7a4477403f8f76 0x1f7400289bf052e))) (q (q (w 0x2c00a803f0156 0x3c27984d10022 0x130434185d6807f 0x1e743ee8011052e) (w 0x54005803f014e 0xb2401280308017 0x5600380ab0246 0xb2401840258016)) (q (w 0x1b5c0d08087007f 0x2c00380ab004a 0x162012c00b1736 0x12e14f86cb0342) (w 0xc40258b9b12dd 0x2ac00880250592 0x3fa012c00b000e 0x2c0088025000e)))) (q (q (q (w 0x51424780388017 0x31c5d840118802 0x2a40e18561012e 0x436d811d0b56) (w 0x9600580d9001a 0x54164804b0061 0x9400680090316 0x3408e8074802b)) (q (w 0x2a8c61d4039802a 0x162412884950926 0x62c0a2877d1526 0x3437186df0012) (w 0xe436b804b801e 0x5600a8025000a 0x70c0a74025820a 0x54012800b0036))) (q (q (w 0xf7c070808e802b 0x46c02e81af01ba 0xcc0da810f018e 0x45405087bb0b56) (w 0x31400587d90dce 0x1f642b080c10fca 0x6e00a87bb0016 0x175a00fc931003d)) (q (w 0x130409a8297144a 0x3043f280150fba 0x1eec00f879d0ac2 0x6c00580150fb2) (w 0x158406087e5018a 0x2c00a87d90f76 0x3440e880f2804b 0x73c218859f00b6))))) (q (q (q (q (w 0x1e72019c5611482 0x1f7400280330a82 0x3ec012801b0b76 0x1eec00587d900d6) (w 0x3043f280c5002a 0x1eec00587d90ac2 0x1f6200dc2c9002a 0x6c3e3800b004e)) (q (w 0x3da005c0c9002a 0x62c02b87d10002 0x403c4015801e 0x291c17d401b8802) (w 0x272c526866d04ea 0x2c0f187b704da 0x62c00d81e312f2 0x145c01b40258016))) (q (q (w 0x1ed43c88027823a 0x1f62019c00b0db6 0x240698131004e 0x62c00d80250066) (w 0x32a00ac00b002a 0x540c585a513a2 0x1e3c0a38c08802b 0x7c3ce401b8156)) (q (w 0x19c35e401f8002 0x78c13a82490256 0x7b2012c00b0f22 0x1f5c1818a070b02) (w 0x159c01280d90a2e 0x198c3ae80170762 0x48c2e987bb0f22 0xb24005800f003e)))) (q (q (q (w 0xb2436d40258036 0x7e00d801f004a 0x289c0b184d10075 0x1eec05683d70b5a) (w 0x6c2e980470f3a 0x3f43734025801e 0x5400f803f004a 0x1b5a00ac0310036)) (q (w 0x5600a8b350202 0x6440d280f501a9 0x129c378809c803f 0x15ea012c001002a) (w 0x3942b388e30ab6 0x63400b83c30c0a 0x24013c00f0322 0x9600a801f004a))) (q (q (w 0x7c012811712e1 0x9a00fc001002a 0x7c011811d0126 0x1684068401f802a) (w 0x2c091803515f6 0x1b6c0698883004b 0x7c36b8b350032 0x192200ac01b002a)) (q (w 0x4f414b8a25020e 0x1f8c007800b0006 0x1d2417581dd03c6 0x94c1ea8b4101d6) (w 0x54c0368bed02ba 0x3c0058003027a 0xa7c3f082448037 0x54c00d806d01de)))))) (q (q (q (q (q (w 0x3c0058003027a 0x540018009000a 0x54030800f0016 0x2c00780028037) (w 0x9e00a801f8592 0x6c0138b350f8d 0x6c01387928037 0x1bec14f80e88037)) (q (w 0x9e00c87bb0122 0x44c3848c390ff5 0x1b407f800b000a 0x9401380190012) (w 0x660058b3502a2 0x159c06885950bdd 0x55c2c681cd0e22 0x298459a8605083a))) (q (q (w 0x2bec01280270032 0x6c00a8151166a 0x18c00a40198016 0x35c05540158032) (w 0x90c0054015802a 0x113405a84ac8033 0x197c37d8439052a 0x1c400c818b011a)) (q (w 0x43db8005005e 0x16c401882c90016 0x2dc0a64019802a 0x2c1d4807b0186) (w 0x1b1c18c87d90022 0x2ca008c1010062 0x4409d80c307ae 0x4600781230632)))) (q (q (q (w 0x2c00882490d55 0x1fd459b80728023 0x190c4b4803d0296 0x5340ac808514aa) (w 0x68c09d80c307ae 0x3c00881230632 0x1b9c05c80cc8023 0xc6409180110dba)) (q (w 0xa7c0c54011801e 0x1c1c16480790037 0x9600881010062 0x258c061801d0035) (w 0x269c26886e103c6 0x9436f86cb0dce 0x64007800b0022 0x288c0054011802a))) (q (q (w 0x4600a80110033 0x6e05581010db1 0x3c0058a690005 0x1e8c00685bb0036) (w 0x1af2008c0150022 0x407e80f90492 0x66438740018016 0x18644d880430026)) (q (w 0x17c0678017124a 0x1bc5a8846708b6 0x406183d70686 0x6007800b0c0a) (w 0x4e05580530db1 0x2c0c880f50111 0x5c002804a802f 0xc6400080090316))))) (q (q (q (q (w 0x2c02980bc8013 0x1b9c4d38044802f 0x400480170dbe 0x4400a83190026) (w 0x52000c00f0016 0x3ea000c0010032 0x26005800f0006 0x46a008c3e30001)) (q (w 0x19c0d183c713c6 0x2c08a82490d8e 0x1e74373829f0e0e 0x2b4268801d0fca) (w 0x3c00686e70f3a 0x4400687bb0022 0x2600080070012 0x1f94009c02f0015))) (q (q (w 0x1f74268801d002b 0x44007800d0f0e 0x15840608014802f 0x343c387dd002e) (w 0x4400687bb0022 0x44004800d0f8e 0x312003c001000e 0x129c010802900ca)) (q (w 0x1e740038011001a 0x15c2004c011001a 0xac05f8015853e 0x5e0088001001a) (w 0x1f74020853d0fb1 0x4006879d0f0e 0x1e7400b86e70022 0x44006802b012a)))) (q (q (q (w 0x163426240178002 0x4400681a705e6 0x1c00480168037 0x2cac07a84c48013) (w 0x643734017834a 0x181424e8009002e 0x5e008800d000e 0x4400680210fc9)) (q (w 0x3400b80c48033 0x5e00880070032 0x1814124801b0309 0x252c3ec8a4301ea) (w 0x3404a83cf028a 0x24000800b0022 0xac00a8007002e 0x44000800d002e))) (q (q (w 0x2654c800a800f 0x2c3c980030dad 0x4c0c5400d801e 0x3400286dd0dc6) (w 0xc057400d8802 0x18040b089a7001a 0x3c0058401166a 0x1c4d384d1003a)) (q (w 0x1ff40524003801e 0x2a64398400d8016 0x2c00780530dbe 0x1274539800c8023) (w 0x924361400d8016 0x1f44ca8701034e 0x44d386e10f2e 0x16a4008800d0016)))))))) (q (q (q (w 0x2cd40248b3f00a6 0x1c0018603093a 0x1b7c0d887b28007 0x1c00180550f9a) (w 0x3600780010016 0x20a008cb35000d 0x1542d880c30102 0x4e00080070006)) (q (w 0x34051801f09b5 0x44001801302a2 0x36000800b000a 0x343e082c90059) (w 0x1c00185b1134e 0x1ecc59a80a2801b 0x1c00185b10186 0x4e00780010016))) (q (q (w 0x1b7c5348b350f29 0x1c4d387cb00a6 0x2c0078013001a 0x565ed800a801f) (w 0x16c400880090045 0x4c0078015001a 0xafc1764009800e 0x1400183cf00aa)) (q (w 0x1b842d881c5001e 0x269c004800d00a6 0x40058013000e 0x400887968003) (w 0x389a70012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h27 h28 h32 h44 h52 h56 h58 h59 h63 h64 h79 h91 h108 h120 h122 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u30 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64) u160 160)
  have u22 := (R u30 (R u24 (R u21 Z1078 21) 24) 30)
  have u88 := (R u24 Z1182 24)
  have u94 := (R u30 Z1500 30)
  have good : Claims4 f s2752866 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1017,Z2170,(R u127 (R u120 Z3295 120) 127)⟩,⟨Z163,(R (R Z1443 u91 91) u96 96),Z2379,Z3694⟩,⟨Z480,Z1796,Z2627,Z3954⟩,⟨(R Z669 u69 69),Z1958,(R u57 Z2923 57),Z4092⟩⟩,⟨⟨(R u65 Z32 65),(R u85 Z1073 85),(R u37 Z2281 37),Z3351⟩,⟨Z188,(R u30 Z1519 30),(R u127 Z2420 127),Z3823⟩,⟨Z503,Z1831,(R u120 Z2686 120),Z4000⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u143 143),Z2016,(R u121 Z2944 121),Z4114⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1171 85),Z2335,Z3505⟩,⟨(R u24 Z372 24),Z1727,(R Z2484 u108 108),Z3910⟩,⟨(R u27 Z528 27),(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101),Z4025⟩,⟨Z897,(R u120 Z2053 120),Z3105,Z4134⟩⟩,⟨⟨(R u65 Z127 65),Z1328,Z2361,Z3635⟩,⟨Z455,Z1758,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3933⟩,⟨Z599,(R u101 (R Z1904 u69 69) 101),(R u127 (R u120 Z2837 120) 127),Z4045⟩,⟨(R u27 Z944 27),(R u121 Z2109 121),(R Z3205 u122 122),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R Z1040 u88 88),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3302⟩,⟨Z176,(R u30 (R u21 Z1456 21) 30),Z2383,Z3747⟩,⟨Z488,Z1800,Z2644,Z3959⟩,⟨(R (R Z693 u16 16) u142 142),(R u37 Z1969 37),(R u57 Z2927 57),Z4098⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1112 85),(R u37 Z2291 37),Z3412⟩,⟨Z288,(R u37 (R u1 Z1666 1) 37),Z2437,Z3868⟩,⟨Z507,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u120 Z2690 120),Z4004⟩,⟨Z821,Z2029,(R u121 Z3028 121),Z4118⟩⟩,⟨⟨(R u1 Z90 1),(R u32 (R u24 Z1199 24) 32),Z2342,Z3521⟩,⟨(R Z404 u88 88),Z1734,Z2488,Z3916⟩,⟨Z542,(R u37 Z1879 37),(R (R Z2777 u22 22) u56 56),Z4029⟩,⟨(R Z904 u22 22),(R u120 Z2057 120),(R u121 Z3137 121),Z4139⟩⟩,⟨⟨Z141,(R (R Z1339 u94 94) u122 122),Z2367,Z3644⟩,⟨Z463,Z1763,(R Z2588 u122 122),Z3938⟩,⟨(R Z614 u108 108),(R u37 Z1908 37),(R u127 (R u120 Z2841 120) 127),Z4080⟩,⟨(R u27 Z956 27),Z2126,(R (R Z3210 u94 94) u122 122),(R u27 Z956 27)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1057 21),(R Z2217 u108 108),Z3318⟩,⟨Z180,(R u85 Z1493 85),(R u15 Z2391 15),Z3810⟩,⟨Z495,Z1811,Z2676,Z3991⟩,⟨Z710,(R u101 Z1986 101),(R u121 Z2936 121),Z4104⟩⟩,⟨⟨(R u1 Z45 1),(R u24 (R u21 Z1132 21) 24),(R u101 Z2317 101),Z3418⟩,⟨(R Z298 u69 69),(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3900⟩,⟨Z516,Z1851,Z2700,Z4013⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 Z2043 120),Z3052,Z4124⟩⟩,⟨⟨(R u1 Z102 1),(R u57 (R u27 Z1248 27) 57),Z2346,Z3545⟩,⟨(R u1 Z414 1),Z1750,Z2537,Z3923⟩,⟨Z565,(R u101 Z1889 101),(R u120 Z2793 120),Z4037⟩,⟨Z923,(R u57 Z2070 57),(R u121 Z3150 121),Z4145⟩⟩,⟨⟨Z155,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2371,Z3661⟩,⟨Z471,Z1773,(R Z2593 u122 122),Z3944⟩,⟨Z618,(R u101 Z1932 101),(R u120 Z2886 120),Z4084⟩,⟨(R Z983 u91 91),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u127 Z3259 127),(R Z983 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1065 85),(R Z2221 u108 108),Z3323⟩,⟨Z184,(R u30 Z1507 30),(R u127 Z2411 127),Z3817⟩,⟨Z499,Z1818,(R u120 Z2680 120),Z3995⟩,⟨(R Z723 u94 94),(R u101 Z1997 101),(R u121 Z2940 121),Z4108⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1166 85),Z2329,Z3491⟩,⟨Z333,Z1712,Z2476,Z3906⟩,⟨(R u27 Z520 27),Z1867,(R u37 (R u21 Z2720 21) 37),Z4021⟩,⟨(R u85 (R u65 Z868 65) 85),(R u120 Z2049 120),(R Z3100 u122 122),Z4128⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1280 121),Z2354,Z3604⟩,⟨(R u65 Z443 65),Z1754,Z2551,Z3929⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u101 Z1894 101),Z2797,Z4041⟩,⟨Z930,(R u121 Z2096 121),(R u30 Z3178 30),Z4151⟩⟩,⟨⟨Z159,Z1435,Z2375,Z3668⟩,⟨Z475,Z1785,(R (R Z2617 u52 52) u179 179),Z3950⟩,⟨Z654,(R u101 Z1937 101),(R u120 (R Z2908 u88 88) 120),Z4088⟩,⟨Z992,(R (R Z2166 u108 108) u122 122),(R u127 Z3263 127),Z992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1030,Z2188,(R u127 Z3296 127)⟩,⟨Z164,(R (R Z1445 u91 91) u96 96),Z2380,Z3696⟩,⟨Z483,Z1797,Z2630,Z3955⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1959 37),(R u57 Z2924 57),Z4093⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 (R Z1075 u69 69) 85),(R u37 Z2284 37),Z3359⟩,⟨Z190,(R u30 (R Z1525 u22 22) 30),(R u127 Z2425 127),Z3825⟩,⟨Z504,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2687,Z4001⟩,⟨Z814,Z2020,(R (R u121 Z2945 121) u122 122),Z4115⟩⟩,⟨⟨(R u65 Z71 65),(R u32 (R u24 Z1187 24) 32),Z2336,Z3506⟩,⟨Z401,Z1728,Z2485,Z3911⟩,⟨(R u27 (R u15 Z529 15) 27),(R u37 Z1874 37),Z2753,Z4026⟩,⟨Z898,(R u120 Z2054 120),(R u57 Z3111 57),Z4135⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1336 u94 94) u122 122),Z2362,Z3639⟩,⟨Z459,Z1760,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3934⟩,⟨Z608,Z1905,(R u120 Z2838 120),Z4047⟩,⟨(R u27 Z945 27),Z2117,(R (R Z3206 u94 94) u122 122),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R Z1041 u88 88),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3304 120)⟩,⟨Z177,(R u85 Z1484 85),(R u15 Z2386 15),Z3756⟩,⟨Z489,Z1801,Z2645,Z3982⟩,⟨Z699,(R u37 Z1970 37),(R u57 Z2928 57),Z4099⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1128 u88 88) u94 94),(R u101 Z2304 101),Z3413⟩,⟨Z291,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3895⟩,⟨Z512,Z1845,(R u120 Z2691 120),Z4007⟩,⟨(R (R Z824 u79 79) u96 96),(R Z2034 u56 56),(R u127 (R u121 Z3036 121) 127),Z4119⟩⟩,⟨⟨(R u1 Z91 1),(R (R u24 (R Z1205 u22 22) 24) u56 56),Z2343,Z3522⟩,⟨(R Z405 u88 88),Z1735,(R u57 Z2490 57),Z3918⟩,⟨Z547,(R u37 Z1880 37),(R u120 Z2790 120),Z4031⟩,⟨(R Z906 u22 22),Z2059,(R u121 Z3138 121),Z4141⟩⟩,⟨⟨Z146,(R (R Z1340 u94 94) u122 122),Z2368,Z3645⟩,⟨Z466,Z1765,(R Z2589 u122 122),Z3941⟩,⟨(R Z615 u108 108),(R u37 Z1910 37),(R u120 Z2842 120),Z4081⟩,⟨Z959,Z2135,(R u127 Z3247 127),Z959⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u21 (R Z1059 u5 5) 21) u22 22),(R Z2218 u108 108),Z3319⟩,⟨Z181,(R u32 (R u30 Z1501 30) 32),(R u15 Z2395 15),Z3811⟩,⟨Z496,Z1813,Z2677,Z3992⟩,⟨(R Z718 u94 94),(R u101 Z1987 101),(R u121 Z2937 121),Z4105⟩⟩,⟨⟨(R u65 Z62 65),(R u24 (R u21 Z1133 21) 24),(R u101 Z2320 101),Z3420⟩,⟨Z300,(R u101 (R u65 Z1698 65) 101),Z2465,Z3901⟩,⟨(R u15 Z517 15),Z1860,(R u37 (R u21 Z2710 21) 37),Z4014⟩,⟨(R u21 (R u1 Z847 1) 21),(R u120 Z2045 120),Z3087,Z4125⟩⟩,⟨⟨(R u1 Z103 1),(R u57 (R u27 Z1251 27) 57),Z2347,Z3546⟩,⟨(R u1 Z415 1),Z1751,Z2541,Z3926⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u101 Z1890 101),(R u120 Z2794 120),Z4038⟩,⟨Z924,(R u57 Z2074 57),Z3158,Z4146⟩⟩,⟨⟨Z156,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2372,Z3663⟩,⟨Z472,Z1774,Z2594,Z3947⟩,⟨(R Z643 u5 5),(R u101 Z1933 101),(R u120 Z2891 120),Z4085⟩,⟨Z985,(R (R Z2142 u58 58) u170 170),(R u127 Z3260 127),Z985⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1066 85),Z2222,Z3325⟩,⟨Z185,(R u32 (R u30 Z1512 30) 32),Z2413,Z3818⟩,⟨Z500,Z1819,Z2683,Z3996⟩,⟨(R (R (R (R u15 Z745 15) u16 16) u31 31) u143 143),(R u101 Z1998 101),(R u121 Z2941 121),Z4109⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1167 85),Z2330,Z3495⟩,⟨(R (R Z352 u69 69) u79 79),Z1723,Z2477,Z3907⟩,⟨Z521,(R Z1868 u108 108),(R u101 (R u85 Z2736 85) 101),Z4022⟩,⟨(R u85 (R u65 Z873 65) 85),Z2050,(R (R Z3101 u108 108) u122 122),Z4130⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2356,Z3613⟩,⟨(R u65 Z446 65),Z1755,Z2560,Z3930⟩,⟨Z592,(R u101 Z1895 101),Z2804,Z4042⟩,⟨Z932,(R u121 Z2100 121),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4152⟩⟩,⟨⟨Z160,Z1436,Z2376,Z3670⟩,⟨Z477,Z1787,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3951⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1938 101),(R u120 (R Z2909 u88 88) 120),Z4089⟩,⟨(R u24 Z995 24),(R (R Z2167 u108 108) u122 122),(R u127 Z3291 127),(R u24 Z995 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1038 u88 88),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 (R u120 Z3298 120) 127)⟩,⟨Z172,Z1447,Z2381,Z3745⟩,⟨Z484,Z1798,Z2641,Z3956⟩,⟨Z671,(R u37 Z1960 37),(R u57 Z2925 57),Z4094⟩⟩,⟨⟨Z35,(R u85 Z1108 85),(R u37 Z2287 37),Z3378⟩,⟨(R (R Z270 u5 5) u22 22),(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z2430 u79 79),Z3854⟩,⟨Z505,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2688,Z4002⟩,⟨Z816,Z2022,(R u127 (R u121 Z3026 121) 127),Z4116⟩⟩,⟨⟨Z88,(R u24 Z1188 24),Z2340,Z3517⟩,⟨(R Z402 u88 88),Z1729,(R Z2486 u108 108),Z3913⟩,⟨(R u27 (R u15 Z531 15) 27),(R u37 Z1876 37),Z2770,Z4027⟩,⟨Z899,Z2055,(R u57 Z3112 57),Z4136⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1337 u94 94) u122 122),Z2365,Z3641⟩,⟨Z460,Z1761,Z2579,Z3935⟩,⟨Z612,(R u37 Z1906 37),(R u120 Z2839 120),Z4048⟩,⟨Z946,Z2122,(R (R Z3207 u94 94) u122 122),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1050 21),Z2214,(R u120 Z3307 120)⟩,⟨Z178,(R u85 Z1487 85),Z2387,Z3769⟩,⟨Z491,Z1808,Z2646,Z3984⟩,⟨Z701,(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4100⟩⟩,⟨⟨(R u1 Z43 1),Z1129,(R u101 Z2310 101),Z3415⟩,⟨Z293,(R u37 (R u1 Z1677 1) 37),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3896⟩,⟨(R u15 Z513 15),Z1847,(R u120 Z2692 120),Z4008⟩,⟨(R (R Z827 u79 79) u96 96),(R Z2035 u56 56),(R u127 (R u121 Z3037 121) 127),Z4121⟩⟩,⟨⟨(R u1 Z92 1),Z1235,Z2344,Z3524⟩,⟨Z406,Z1737,Z2511,Z3921⟩,⟨(R (R Z559 u79 79) u91 91),(R u37 Z1882 37),(R u120 Z2791 120),Z4032⟩,⟨(R Z908 u22 22),Z2064,(R u127 (R u121 Z3143 121) 127),Z4142⟩⟩,⟨⟨Z149,(R u27 Z1355 27),Z2369,Z3649⟩,⟨Z469,Z1770,(R Z2591 u122 122),Z3942⟩,⟨(R Z616 u108 108),(R u37 Z1911 37),(R u127 Z2849 127),Z4082⟩,⟨Z969,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u127 Z3257 127),Z969⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1060 85),(R Z2219 u108 108),Z3321⟩,⟨Z182,(R u32 (R u30 Z1503 30) 32),(R u15 Z2400 15),Z3813⟩,⟨Z497,Z1814,(R u120 Z2678 120),Z3993⟩,⟨(R Z720 u94 94),(R u101 Z1995 101),(R u121 Z2938 121),Z4106⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1141 21),(R u101 Z2322 101),Z3447⟩,⟨(R u15 Z305 15),(R u101 (R u65 Z1703 65) 101),Z2471,Z3904⟩,⟨(R u27 (R u15 Z518 15) 27),(R Z1865 u108 108),(R u37 (R u21 Z2716 21) 37),Z4017⟩,⟨(R u21 (R u1 Z849 1) 21),(R u120 Z2047 120),Z3096,Z4126⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1268 121),Z2348,Z3547⟩,⟨(R u65 Z434 65),Z1752,Z2547,Z3927⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1891 101),(R u120 Z2795 120),Z4039⟩,⟨Z927,(R u57 Z2080 57),Z3166,Z4148⟩⟩,⟨⟨Z157,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2373,Z3665⟩,⟨Z473,Z1775,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3948⟩,⟨Z650,(R u101 Z1934 101),(R u120 Z2906 120),Z4086⟩,⟨Z989,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u127 Z3261 127),Z989⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1068 85),Z2276,Z3327⟩,⟨Z186,(R u32 (R u30 Z1513 30) 32),(R u127 Z2414 127),Z3820⟩,⟨Z501,Z1822,(R u120 Z2684 120),Z3997⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u143 143),(R u101 Z1999 101),(R u121 Z2942 121),Z4111⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1168 85),Z2332,Z3496⟩,⟨(R u24 Z359 24),Z1724,(R Z2482 u108 108),Z3908⟩,⟨(R u27 Z522 27),(R Z1869 u108 108),(R u101 (R u85 Z2742 85) 101),Z4023⟩,⟨(R u85 (R u65 Z875 65) 85),(R u120 Z2051 120),(R (R Z3102 u108 108) u122 122),Z4131⟩⟩,⟨⟨(R u65 Z125 65),(R u30 Z1305 30),Z2358,Z3632⟩,⟨(R u65 Z449 65),Z1756,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3931⟩,⟨Z593,(R u101 Z1896 101),Z2806,Z4043⟩,⟨Z936,(R u121 Z2102 121),Z3192,Z4156⟩⟩,⟨⟨Z161,Z1440,Z2377,Z3689⟩,⟨Z478,Z1788,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3952⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 Z1939 101),(R u120 (R Z2910 u88 88) 120),Z4090⟩,⟨(R u24 Z1001 24),(R Z2168 u122 122),(R u127 (R u120 Z3292 120) 127),(R u24 Z1001 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1039,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z3301 120)⟩,⟨Z175,(R u30 (R u21 Z1452 21) 30),Z2382,Z3746⟩,⟨Z486,Z1799,Z2642,Z3958⟩,⟨(R u30 Z690 30),(R u37 Z1961 37),(R u57 Z2926 57),Z4097⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1109 85),(R u37 Z2290 37),Z3384⟩,⟨Z284,Z1659,Z2435,Z3866⟩,⟨Z506,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2689,Z4003⟩,⟨Z818,Z2026,(R u121 Z3027 121),Z4117⟩⟩,⟨⟨(R u1 Z89 1),(R u32 (R u24 Z1190 24) 32),Z2341,Z3519⟩,⟨(R Z403 u88 88),Z1732,(R Z2487 u108 108),Z3915⟩,⟨(R u27 Z532 27),(R u37 Z1878 37),(R (R Z2776 u22 22) u56 56),Z4028⟩,⟨Z903,(R u120 Z2056 120),(R u127 (R u121 Z3132 121) 127),Z4138⟩⟩,⟨⟨(R u65 Z130 65),(R Z1338 u122 122),Z2366,Z3642⟩,⟨Z462,Z1762,Z2583,Z3937⟩,⟨(R Z613 u108 108),(R u37 Z1907 37),(R u127 (R u120 Z2840 120) 127),Z4079⟩,⟨(R u27 Z954 27),Z2124,(R (R Z3209 u94 94) u122 122),(R u27 Z954 27)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1052 21),Z2215,Z3317⟩,⟨Z179,(R u85 Z1490 85),(R u15 Z2389 15),Z3773⟩,⟨Z492,Z1809,(R u120 Z2674 120),Z3989⟩,⟨Z706,(R u101 Z1985 101),(R u121 Z2935 121),Z4103⟩⟩,⟨⟨(R u1 Z44 1),(R u24 (R u21 Z1130 21) 24),(R u101 Z2311 101),Z3417⟩,⟨(R Z296 u69 69),(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3899⟩,⟨(R u27 Z515 27),Z1848,Z2697,Z4012⟩,⟨(R u21 (R u1 Z836 1) 21),Z2042,(R u121 Z3039 121),Z4122⟩⟩,⟨⟨(R u1 Z99 1),(R u57 (R u27 Z1239 27) 57),Z2345,Z3525⟩,⟨(R u1 Z408 1),Z1749,(R u121 Z2516 121),Z3922⟩,⟨(R (R Z564 u79 79) u91 91),(R u37 (R Z1888 u5 5) 37),(R u120 Z2792 120),Z4036⟩,⟨Z920,(R u57 Z2067 57),(R u127 (R u121 Z3144 121) 127),Z4143⟩⟩,⟨⟨Z150,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2370,Z3651⟩,⟨Z470,Z1771,(R Z2592 u122 122),Z3943⟩,⟨(R Z617 u108 108),(R u37 Z1913 37),(R u127 Z2850 127),Z4083⟩,⟨Z972,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u127 Z3258 127),Z972⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1062 85),(R Z2220 u108 108),Z3322⟩,⟨Z183,(R u32 (R u30 Z1504 30) 32),Z2409,Z3816⟩,⟨Z498,Z1817,(R u120 Z2679 120),Z3994⟩,⟨(R Z722 u94 94),(R u101 Z1996 101),(R u121 Z2939 121),Z4107⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1142 21),Z2325,Z3488⟩,⟨(R Z323 u5 5),(R u101 (R u65 Z1704 65) 101),Z2475,Z3905⟩,⟨(R u15 Z519 15),(R Z1866 u108 108),(R u37 (R u21 Z2719 21) 37),Z4020⟩,⟨(R u85 (R u65 Z862 65) 85),Z2048,(R (R Z3099 u108 108) u122 122),Z4127⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),Z2353,Z3602⟩,⟨(R u65 Z437 65),Z1753,Z2548,Z3928⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u101 Z1892 101),Z2796,Z4040⟩,⟨Z929,(R u121 Z2093 121),(R u30 Z3168 30),Z4149⟩⟩,⟨⟨Z158,Z1434,Z2374,Z3666⟩,⟨Z474,Z1782,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3949⟩,⟨Z651,(R u101 Z1936 101),(R u120 (R Z2907 u88 88) 120),Z4087⟩,⟨(R u24 Z990 24),(R (R Z2164 u108 108) u122 122),(R u127 Z3262 127),(R u24 Z990 24)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1069 85),(R u37 Z2278 37),Z3328⟩,⟨Z187,(R u32 (R u30 Z1516 30) 32),(R u127 Z2416 127),Z3821⟩,⟨Z502,Z1825,(R u120 Z2685 120),Z3998⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u143 143),Z2011,(R u121 Z2943 121),Z4112⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1170 85),Z2333,Z3500⟩,⟨(R u24 Z363 24),Z1726,(R Z2483 u108 108),Z3909⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z1870 u108 108),(R u101 (R u85 Z2745 85) 101),Z4024⟩,⟨Z883,Z2052,(R (R Z3104 u108 108) u122 122),Z4133⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2359,Z3633⟩,⟨(R u65 Z450 65),Z1757,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3932⟩,⟨Z597,(R u101 Z1898 101),(R (R Z2830 u56 56) u63 63),Z4044⟩,⟨(R u27 Z941 27),(R u121 Z2106 121),Z3198,Z4157⟩⟩,⟨⟨Z162,(R (R Z1441 u91 91) u96 96),Z2378,Z3690⟩,⟨Z479,Z1791,Z2626,Z3953⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1941 101),(R u120 (R Z2911 u88 88) 120),Z4091⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R Z2169 u108 108) u122 122),(R u127 Z3293 127),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

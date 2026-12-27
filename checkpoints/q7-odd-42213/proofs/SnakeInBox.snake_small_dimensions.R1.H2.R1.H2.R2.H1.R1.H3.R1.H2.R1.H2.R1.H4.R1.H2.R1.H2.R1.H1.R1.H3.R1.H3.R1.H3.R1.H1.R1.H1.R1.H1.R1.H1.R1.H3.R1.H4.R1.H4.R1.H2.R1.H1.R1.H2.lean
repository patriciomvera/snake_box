import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2508504 : Store4 := (node (node (node (node (node (lf 57349) (lf 12148170899) (lf 68725718605909) (lf 3162407)) (node (lf 6493974569610265067656) (lf 139100905971869) (lf 57731139018789) (lf 139647641436176)) (node (lf 14966595739) (lf 1035945575395639430) (lf 1957999) (lf 117659958689846)) (node (lf 15637815465) (lf 15101206673) (lf 16577781975) (lf 16913358972))) (node (node (lf 4630585349) (lf 34088551858214) (lf 53332690001999) (lf 3244351)) (node (lf 117108525670533) (lf 17114325179) (lf 495453140528414790) (lf 1376291)) (node (lf 6509830173) (lf 1925325) (lf 16040960177) (lf 15302418532)) (node (lf 12685025453) (lf 50583239802948) (lf 17114816731) (lf 12685025453))) (node (node (lf 10134560903) (lf 1531963) (lf 17114603743) (lf 3178845)) (node (lf 12282159239) (lf 1630403) (lf 8121032805) (lf 16912769148)) (node (lf 811043) (lf 13758931085) (lf 67076786634802) (lf 136353669906516)) (node (lf 11879702695) (lf 51682885550102) (lf 139105000063164) (lf 11879702695))) (node (node (lf 86321394720901) (lf 68723570810909) (lf 53332622835744) (lf 3187075)) (node (lf 14698373275) (lf 1026932878448541828) (lf 1958123) (lf 100067638165556)) (node (lf 8412490009117514285188) (lf 14966972615) (lf 9224480056518695862450) (lf 138553498501216)) (node (lf 97318390276241) (lf 136354476007638) (lf 3187075) (lf 97318390276241)))) (node (node (node (lf 1106053) (lf 6863008549520194945170) (lf 53332555767837) (lf 3326247)) (node (lf 7674638256168252850312) (lf 69823216672815) (lf 468429893160960036) (lf 100066027552796)) (node (lf 12819062927) (lf 5436383241) (lf 13503584176538449985582) (lf 12214689846)) (node (lf 10994736881380318609442) (lf 6107603027) (lf 16712130793) (lf 139654620758136))) (node (node (lf 10000375941) (lf 12282388647) (lf 69825364418639) (lf 3350935)) (node (lf 954862087049461892) (lf 1564861) (lf 131407277777095) (lf 12214255651)) (node (lf 10805813393) (lf 1794243) (lf 130857723298000) (lf 16643981379)) (node (lf 15906349229) (lf 119311307415701) (lf 2072701) (lf 15906349229))) (node (node (lf 11208417415) (lf 4228341811) (lf 140202699579599) (lf 3318163)) (node (lf 2214780937) (lf 5704884293) (lf 16712016103) (lf 1376323)) (node (lf 1859747) (lf 5436465223) (lf 2007251) (lf 125358687682646)) (node (lf 16040452263) (lf 135804250415255) (lf 69826438225983) (lf 16040452263))) (node (node (lf 918828891648401540) (lf 12685107381) (lf 123709958062240) (lf 11275468816)) (node (lf 51131384602653) (lf 6912860231) (lf 68726792429645) (lf 117659824472116)) (node (lf 10846928735012479320070) (lf 8781650092566125265038) (lf 16980549861) (lf 15772450916)) (node (lf 11879686289) (lf 6241869907) (lf 3260675) (lf 11879686289)))) (node (node (node (lf 1204359) (lf 4026966066) (lf 68725718556749) (lf 3260715)) (node (lf 369322658980085779) (lf 17114325179) (lf 9003074085041039229092) (lf 117658213859356)) (node (lf 855771900466610318) (lf 57179973926920) (lf 17114718415) (lf 139650191573046)) (node (lf 1433763) (lf 6107586579) (lf 8523849851) (lf 1433763))) (node (node (lf 13221666949) (lf 12282405033) (lf 123710025195735) (lf 3195211)) (node (lf 3691175943) (lf 1548449) (lf 9076870068535266394278) (lf 14228414548)) (node (lf 15100813457) (lf 6241787981) (lf 130857454665904) (lf 17046683715)) (node (lf 4228259887) (lf 9002984002601856041108) (lf 68727664902236) (lf 4228259887))) (node (node (lf 1122313) (lf 12550824091) (lf 9371954918371161194702) (lf 3244397)) (node (lf 2147663880) (lf 6778560517) (lf 16712016041) (lf 15033761888)) (node (lf 55528894275589) (lf 7449731143) (lf 2023635) (lf 136353804124246)) (node (lf 8781505959783715618958) (lf 9076770979996205891734) (lf 69826371108926) (lf 8781505959783715618958))) (node (node (lf 96216999387271) (lf 139100906021021) (lf 1859683) (lf 13087408144)) (node (lf 720662262378037388) (lf 56630687948871) (lf 15906676941) (lf 12080472116)) (node (lf 100616656707719) (lf 5436448785) (lf 16443547829) (lf 15435915366)) (node (lf 1450129) (lf 4501428942933745877018) (lf 3350935) (lf 1450129)))) (node (node (node (lf 1597587) (lf 12685058197) (lf 105181121531399715726917660) (lf 3277117)) (node (lf 12013756563) (lf 1564847) (lf 9003074085041038983332) (lf 10469859356)) (node (lf 999903581619536014) (lf 12175328519692063703106) (lf 140203773452463) (lf 14362894422)) (node (lf 4094009381) (lf 14295916691) (lf 8523833403) (lf 4094009381))) (node (node (lf 2617319431) (lf 1482921) (lf 140202833862871) (lf 3342667)) (node (lf 10256777044238822162438) (lf 581699) (lf 1908841) (lf 15436374118)) (node (lf 15100813469) (lf 7315628109) (lf 1007667) (lf 125358553464916)) (node (lf 7449468967) (lf 52232641372183) (lf 139105067180221) (lf 7449468967))) (node (node (lf 92918464454791) (lf 33539064504349) (lf 53332689952801) (lf 3244399)) (node (lf 12550643867) (lf 125908377247941) (lf 909419) (lf 1925288)) (node (lf 125906229469349) (lf 4058707078566841466894) (lf 2056371) (lf 126458870415456)) (node (lf 11879702673) (lf 136903762043093) (lf 1148555359906676926) (lf 11879702673))) (node (node (lf 13892706439) (lf 12684992669) (lf 8634112179769926238370) (lf 9664552976)) (node (lf 846764701413179532) (lf 118211393151111) (lf 15906480301) (lf 139650057355316)) (node (lf 127005338427527) (lf 14027448465) (lf 16712130775) (lf 139653412798566)) (node (lf 3557187603) (lf 1126021967331868826) (lf 3293473) (lf 3557187603))))) (node (node (node (node (lf 155653) (lf 12550856883) (lf 51133398294557) (lf 3211559)) (node (lf 7674566190327676371080) (lf 139100905906333) (lf 59930162274341) (lf 10940022812)) (node (lf 12819112087) (lf 5436399685) (lf 69826438291535) (lf 123157516910646)) (node (lf 15637749897) (lf 1008921229322190992) (lf 16577781943) (lf 17046683755))) (node (node (lf 4630814725) (lf 34088551858198) (lf 69825498701911) (lf 3277119)) (node (lf 117110136348821) (lf 12819292335) (lf 495453140528414758) (lf 1376419)) (node (lf 53328528777233) (lf 1695939) (lf 16040730801) (lf 15436636262)) (node (lf 15906250925) (lf 6174711890) (lf 17114816699) (lf 15906250925))) (node (node (lf 13355786375) (lf 4228358203) (lf 140202699612375) (lf 3277149)) (node (lf 14429642887) (lf 1728707) (lf 15638257893) (lf 17046986878)) (node (lf 1351843) (lf 15906480269) (lf 2023669) (lf 138552693194836)) (node (lf 12819243183) (lf 122610110881991) (lf 1139548161054703804) (lf 12819243183))) (node (node (lf 95117487743109) (lf 68723570745373) (lf 53332488618016) (lf 3219847)) (node (lf 981886983818403986) (lf 1026937276495052932) (lf 1925347) (lf 12080144436)) (node (lf 1368103) (lf 16040714439) (lf 16980582645) (lf 139653010145376)) (node (lf 11879686313) (lf 136354476007636) (lf 3195139) (lf 11879686313)))) (node (node (node (lf 1204357) (lf 1482805) (lf 68725987057741) (lf 3162411)) (node (lf 7674638256168252833928) (lf 1432179320012849198) (lf 486445941139210276) (lf 10469531676)) (node (lf 14966546575) (lf 57179973926980) (lf 17114718439) (lf 15772074038)) (node (lf 1433773) (lf 5704933395) (lf 16712016089) (lf 139654889193596))) (node (node (lf 11074117765) (lf 12819292327) (lf 12913153249393756520526) (lf 3293509)) (node (lf 1237015) (lf 1564849) (lf 128108608413863) (lf 12215148598)) (node (lf 1319069) (lf 1053962173398220994) (lf 130857723297968) (lf 16644595832)) (node (lf 15906218125) (lf 1098997070630109380) (lf 68727732019293) (lf 15906218125))) (node (node (lf 13355901063) (lf 12819341499) (lf 14967038159) (lf 3228003)) (node (lf 2147663880) (lf 6778626117) (lf 15638257833) (lf 1597608)) (node (lf 1351717) (lf 6376005711) (lf 2007219) (lf 126458199326806)) (node (lf 12819226767) (lf 9076798002144061571270) (lf 69827176546398) (lf 12819226767))) (node (node (lf 918828892453707908) (lf 12685107357) (lf 123709957996704) (lf 98965710602256)) (node (lf 103914386186381) (lf 6912925767) (lf 13429720636300764741676) (lf 123157382692916)) (node (lf 10847144907794593103878) (lf 1712209) (lf 16980549845) (lf 136354743648356)) (node (lf 11879653521) (lf 8255152219) (lf 3293443) (lf 11879653521)))) (node (node (node (lf 1335431) (lf 3557179428) (lf 51132995575837) (lf 3309867)) (node (lf 10134659219) (lf 12819292335) (lf 8707908163813707907236) (lf 123155772080156)) (node (lf 999887088542466190) (lf 57179973910536) (lf 17114718383) (lf 14227767363)) (node (lf 1532079) (lf 102157552558725185994768402) (lf 8389615707) (lf 1532079))) (node (node (lf 13221798021) (lf 16711606453) (lf 140202833862875) (lf 3244363)) (node (lf 5838659591) (lf 104466222547104) (lf 8781695141208057757862) (lf 14362632278)) (node (lf 1843361) (lf 7315529805) (lf 129757943038128) (lf 17047249022)) (node (lf 7449485359) (lf 1098995421161226388) (lf 68727664902204) (lf 7449485359))) (node (node (lf 73735) (lf 16845856923) (lf 1843297) (lf 3309933)) (node (lf 262152) (lf 55531042086981) (lf 1117020816129425576) (lf 15302197348)) (node (lf 10773132750418740527108) (lf 5302181903) (lf 2023603) (lf 138552827412566)) (node (lf 1450033) (lf 9076798002144061472918) (lf 1148555360443678942) (lf 1450033))) (node (node (lf 11745239183) (lf 12685058221) (lf 6913040483) (lf 116557896908816)) (node (lf 846764701413228692) (lf 56630687883271) (lf 15906676909) (lf 15772057652)) (node (lf 127005875314855) (lf 6510223377) (lf 16443416757) (lf 15772467302)) (node (lf 1466419) (lf 16846151899) (lf 3277079) (lf 1466419)))) (node (node (node (lf 873787397950718084) (lf 9002857884217955877012) (lf 105181121517887267174711324) (lf 3326269)) (node (lf 7748434236364146507923) (lf 17114325167) (lf 1892455) (lf 136349911810076)) (node (lf 999903581216882830) (lf 1695949) (lf 131407143362735) (lf 15033172035)) (node (lf 7315234853) (lf 14698602707) (lf 17114833147) (lf 7315234853))) (node (node (lf 2617434119) (lf 2039989) (lf 15101321431) (lf 3227987)) (node (lf 12282159251) (lf 680003) (lf 66527500755045) (lf 1335403)) (node (lf 15100813457) (lf 14027432133) (lf 811091) (lf 126458065109076)) (node (lf 4228243471) (lf 51682885648454) (lf 139105000128748) (lf 4228243471))) (node (node (lf 92918464454789) (lf 68723570860085) (lf 53332555735073) (lf 3285391)) (node (lf 14698127515) (lf 117111747289221) (lf 876643) (lf 16644374648)) (node (lf 125905424130181) (lf 14027448519) (lf 1859795) (lf 15033262176)) (node (lf 1450159) (lf 136904298930391) (lf 1148553160883421374) (lf 1450159))) (node (node (lf 927837190414786694) (lf 16980091053) (lf 1876069) (lf 15771762704)) (node (lf 10805797015) (lf 127008023044231) (lf 139104127590605) (lf 12214362166)) (node (lf 6715398561535624495238) (lf 15101206733) (lf 17114783975) (lf 16643981419)) (node (lf 3959873587) (lf 53332555817045) (lf 3178789) (lf 3959873587))))) (node (node (node (node (lf 548871) (lf 12282388627) (lf 53332555767885) (lf 3227943)) (node (lf 7674638247921714299016) (lf 1564735) (lf 486445941139456068) (lf 11275567132)) (node (lf 14966595727) (lf 4765294601) (lf 69826438291503) (lf 125356540198966)) (node (lf 8560081976655523119240) (lf 1728595) (lf 16577650871) (lf 17047576702))) (node (node (lf 9463472261) (lf 30239925518358) (lf 69825498701903) (lf 3309887)) (node (lf 117110136283269) (lf 17114325175) (lf 468430992672604198) (lf 12080021539)) (node (lf 6509830161) (lf 1794255) (lf 15906709713) (lf 1925187)) (node (lf 12684992677) (lf 5704925252) (lf 16846119099) (lf 12684992677))) (node (node (lf 11208351879) (lf 4094124083) (lf 14967070935) (lf 3211615)) (node (lf 14429905047) (lf 1859779) (lf 136904835916005) (lf 12080971828)) (node (lf 1368227) (lf 1062963875027648652) (lf 2056437) (lf 139652204838996)) (node (lf 12819226791) (lf 122610110881943) (lf 139104597409980) (lf 12819226791))) (node (node (lf 95118293082253) (lf 11658617006051033448476) (lf 123709958062288) (lf 85771570872336)) (node (lf 1286173) (lf 1630279) (lf 2056427) (lf 13087703092)) (node (lf 56628540203047) (lf 13893165199) (lf 16712114405) (lf 126459138850916)) (node (lf 11879686289) (lf 1794139) (lf 3227907) (lf 11879686289)))) (node (node (node (lf 1335429) (lf 33538661834789) (lf 53332555702301) (lf 3195179)) (node (lf 1204243) (lf 1432213954964701230) (lf 130307497435301) (lf 13087506460)) (node (lf 12819030159) (lf 43985163288584) (lf 16040911055) (lf 136351656640566)) (node (lf 1532077) (lf 6107619411) (lf 1121531563521933528) (lf 1532077))) (node (node (lf 13221601413) (lf 9076653868811560468630) (lf 12913288357932669026382) (lf 3211591)) (node (lf 3691175955) (lf 1564833) (lf 131407143297191) (lf 1335363)) (node (lf 15100813469) (lf 1679437) (lf 1071986469257216176) (lf 16912449603)) (node (lf 8707709976289488437388) (lf 972894631594852500) (lf 68727731888189) (lf 8707709976289488437388))) (node (node (lf 13356032135) (lf 16845873339) (lf 17114587351) (lf 3342691)) (node (lf 262166) (lf 6778691653) (lf 16712016101) (lf 14228455508)) (node (lf 29140078338053) (lf 7449747535) (lf 2056439) (lf 14362173526)) (node (lf 16040583343) (lf 8191327264458147414166) (lf 69827176546366) (lf 16040583343))) (node (node (lf 1171471) (lf 16980091067) (lf 1013431976446263456) (lf 100065222246416)) (node (lf 103914654638229) (lf 5839052807) (lf 13429788191944845393964) (lf 125356405981236)) (node (lf 96218610196615) (lf 6510223439) (lf 16980549813) (lf 138553766936676)) (node (lf 1450153) (lf 6376087635) (lf 3318163) (lf 1450153)))) (node (node (node (lf 1597575) (lf 4026966052) (lf 68725718556701) (lf 3326251)) (node (lf 10403094675) (lf 1564855) (lf 9003056068993060733092) (lf 125354795368476)) (node (lf 999903581619568790) (lf 647235) (lf 16040714415) (lf 14228676692)) (node (lf 1053944579064430754) (lf 14430150867) (lf 8389615675) (lf 1053944579064430754))) (node (node (lf 1105927) (lf 1499305) (lf 15101321435) (lf 3260747)) (node (lf 5838921751) (lf 1597507) (lf 9076843046387410583718) (lf 15033720928)) (node (lf 10805813393) (lf 6241755205) (lf 1007715) (lf 117661971955796)) (node (lf 4228243495) (lf 1098997070629994644) (lf 68727664771132) (lf 4228243495))) (node (node (lf 73733) (lf 9224227824150620029082) (lf 53332690051153) (lf 3342701)) (node (lf 1270064576834273307) (lf 55531042021381) (lf 1925227) (lf 15436415078)) (node (lf 10773348923200854310916) (lf 7449862223) (lf 2056419) (lf 139652339056726)) (node (lf 11879702697) (lf 9076798001593970114710) (lf 1148555360443678910) (lf 11879702697))) (node (node (lf 13892722831) (lf 12685058205) (lf 106993846205060452603936802) (lf 117657408552976)) (node (lf 846764701413228684) (lf 98531217821735768159698950) (lf 16980484301) (lf 136351522422836)) (node (lf 127004935774343) (lf 15101206735) (lf 17114800375) (lf 136354877866086)) (node (lf 3691421747) (lf 14967070875) (lf 3293463) (lf 3691421747)))) (node (node (node (lf 1089541) (lf 1499191) (lf 1826911) (lf 3162431)) (node (lf 99516339626131) (lf 2089151) (lf 61029808365639) (lf 138548935098396)) (node (lf 1318945) (lf 1679555) (lf 9372022478413690945710) (lf 15033983072)) (node (lf 7315365933) (lf 14430134419) (lf 16980599003) (lf 7315365933))) (node (node (lf 4764917767) (lf 2039977) (lf 140202833862863) (lf 3277139)) (node (lf 14429642899) (lf 811075) (lf 7047274597) (lf 1925283)) (node (lf 303139) (lf 15906513101) (lf 811059) (lf 14227955796)) (node (lf 7449600047) (lf 51682885648406) (lf 1139548161054703804) (lf 7449600047))) (node (node (lf 79174032212100) (lf 33538661785629) (lf 53332622934096) (lf 3342703)) (node (lf 120409073885339) (lf 125908377182341) (lf 1007723) (lf 16912810108)) (node (lf 125906229502117) (lf 14966989007) (lf 1859763) (lf 15772418144)) (node (lf 11879702673) (lf 136904298930389) (lf 9408965512754617893054) (lf 11879702673))) (node (node (lf 1187857) (lf 16980091037) (lf 59930162520101) (lf 136349106503696)) (node (lf 10805797007) (lf 963883583311200390) (lf 139104127590573) (lf 13087719478)) (node (lf 11342766245) (lf 123709085556881) (lf 17114783959) (lf 16644923512)) (node (lf 3691405331) (lf 68725987057755) (lf 3227941) (lf 3691405331))))) (node (node (node (node (lf 9518817198302440767492) (lf 12550824083) (lf 68725987057749) (lf 3309863)) (node (lf 7674638256168252850316) (lf 69823216705591) (lf 486445941139456036) (lf 98966515908636)) (node (lf 10403111055) (lf 5436399625) (lf 13503516619794991923246) (lf 126456051843126)) (node (lf 483375) (lf 5839167571) (lf 2039929) (lf 138555109113976))) (node (node (lf 13221568645) (lf 34088551759894) (lf 69825364451415) (lf 3326271)) (node (lf 810733704834072708) (lf 17114325167) (lf 495453140528185382) (lf 12080930868)) (node (lf 1297089471455658000) (lf 1925327) (lf 15906513073) (lf 1597547)) (node (lf 11611185293) (lf 6174711876) (lf 9372081034554964132026) (lf 11611185293))) (node (node (lf 13355835527) (lf 8254890043) (lf 17114587355) (lf 3293535)) (node (lf 963870385950048390) (lf 1613893) (lf 128108608659625) (lf 12215189558)) (node (lf 1466531) (lf 1695823) (lf 2007267) (lf 123159664394326)) (node (lf 11745419407) (lf 119311441649815) (lf 2089087) (lf 11745419407))) (node (node (lf 112710479126669) (lf 11658900734477227884572) (lf 1013431976446263456) (lf 10939924496)) (node (lf 33537319477275) (lf 5839118407) (lf 1941613) (lf 116560312827956)) (node (lf 56628540137479) (lf 16040714383) (lf 16712114389) (lf 15301697636)) (node (lf 1450157) (lf 6376104027) (lf 3252619) (lf 1450157)))) (node (node (node (lf 1597573) (lf 32988906012708) (lf 68725987057693) (lf 3244331)) (node (lf 3422740499) (lf 1564859) (lf 9003074085041039229124) (lf 116558702215196)) (node (lf 14966841495) (lf 57179302821896) (lf 16040911023) (lf 138550679928886)) (node (lf 1925293) (lf 5839151123) (lf 2056315) (lf 1925293))) (node (node (lf 11074183301) (lf 1499317) (lf 12913288357382577635406) (lf 3162443)) (node (lf 5838659603) (lf 1548465) (lf 9076870068535266394310) (lf 1597603)) (node (lf 1319057) (lf 5436448837) (lf 130857723101360) (lf 16913031292)) (node (lf 1433647) (lf 1098997070630109332) (lf 68726792364093) (lf 1433647))) (node (node (lf 7305658333200028598407) (lf 12819325083) (lf 17114587343) (lf 3178861)) (node (lf 180232) (lf 5704818693) (lf 15638241449) (lf 14362673238)) (node (lf 55528894341157) (lf 6375989319) (lf 2023651) (lf 15772336214)) (node (lf 16040452239) (lf 9076798002144061571222) (lf 69827176415294) (lf 16040452239))) (node (node (lf 9731956871) (lf 139100906021045) (lf 123709555343520) (lf 9664225296)) (node (lf 6936696433977169445004) (lf 6912794631) (lf 16980484325) (lf 126455917625396)) (node (lf 127005338443943) (lf 6510223437) (lf 16443547861) (lf 139653278580836)) (node (lf 11879653521) (lf 6376087579) (lf 3326211) (lf 11879653521)))) (node (node (node (lf 1335443) (lf 12685058213) (lf 105180088500219139439820828) (lf 3178813)) (node (lf 12013707411) (lf 17114325175) (lf 9003074083391570215076) (lf 126454307012636)) (node (lf 999903581619568782) (lf 745551) (lf 140203773452495) (lf 14362001475)) (node (lf 1417261) (lf 14698586323) (lf 8523833435) (lf 1417261))) (node (node (lf 1543577607) (lf 2039991) (lf 123710025162959) (lf 3293515)) (node (lf 47832446984211) (lf 565315) (lf 9076870068535266164902) (lf 15302156388)) (node (lf 123705863938193) (lf 7315497029) (lf 1007699) (lf 123159530176596)) (node (lf 3154436111) (lf 1761367) (lf 68726725247036) (lf 3154436111))) (node (node (lf 139273) (lf 1548349) (lf 53332690051105) (lf 3211631)) (node (lf 10537361555) (lf 97926681115943859833552900) (lf 893035) (lf 1376363)) (node (lf 125905692598437) (lf 7449731087) (lf 2056403) (lf 125359358771296)) (node (lf 97318524493969) (lf 123709622509781) (lf 1148555360443547838) (lf 97318524493969))) (node (node (lf 11745222791) (lf 16980091061) (lf 15504023779) (lf 123154966773776)) (node (lf 846763051944411276) (lf 127008023109831) (lf 16980484269) (lf 138550545711156)) (node (lf 127005875364007) (lf 123709085573265) (lf 16712130791) (lf 138553901154406)) (node (lf 3959857203) (lf 16846119067) (lf 3195163) (lf 3959857203)))) (node (node (node (lf 2483101701) (lf 34638307581975) (lf 69825498701915) (lf 3211583)) (node (lf 117108525670547) (lf 12819325111) (lf 61029808136231) (lf 139648446742556)) (node (lf 2214830097) (lf 1794253) (lf 16040960209) (lf 15301640259)) (node (lf 11879686309) (lf 1744981) (lf 16980598971) (lf 11879686309))) (node (node (lf 4765048839) (lf 136351657132200) (lf 15101321423) (lf 3342675)) (node (lf 118209782145171) (lf 1614019) (lf 8121032807) (lf 16644333688)) (node (lf 319523) (lf 15906480325) (lf 679987) (lf 15772319828)) (node (lf 4058562945784431820814) (lf 47834259308566) (lf 139105000128700) (lf 4058562945784431820814))) (node (node (lf 92368171745412) (lf 68723570810925) (lf 53332622934048) (lf 3252619)) (node (lf 14698111123) (lf 954875284410613892) (lf 1941739) (lf 17047027838)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 1728691) (lf 136354475212896)) (node (lf 11879686313) (lf 136354006221012) (lf 3162371) (lf 11879686313))) (node (node (lf 2951695242168969052168) (lf 139100905971885) (lf 55531981545509) (lf 138548129792016)) (node (lf 12819112091) (lf 1035941177349128326) (lf 9298226494919463764140) (lf 116560447045686)) (node (lf 11342749833) (lf 14027432081) (lf 17114783927) (lf 16912449643)) (node (lf 12282405043) (lf 53332555816989) (lf 3309861) (lf 12282405043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x173a3c6c2eb0775 0xe1c1de478f8b22 0x16c429b83a08f23 0xa4414d81948f27) (w 0xa6e29b85ce8523 0x17062e285450b81 0x12622e2c1f50421 0x552249c4930a8e)) (q (w 0x1c2ef85e10bf6 0x73e0e7807a8933 0x151e2a9855d0961 0xb823cac0b50199) (w 0xeac1d784ef0062 0xe5c2b5859d0b76 0x1e6602b80d08f2f 0xcaa3cdc5390445))) (q (q (w 0xef23cec43f086a 0x15241d6479f8a7e 0x155c1d743ad876a 0x88a1dac56b0b76) (w 0x166c2dd47a183ea 0xe1c1d147a38ad6 0xf342a883d28f4b 0x1bdc27786ec879b)) (q (w 0x1d0c277873887a7 0x1e9e09987608aa3 0x1ea614782990329 0x16fa3d5c4730941) (w 0x4cc3af47ad8b36 0x1ec628981d08f5f 0x16323d9c6630c61 0x159c2c647b58ac6)))) (q (q (q (w 0x1ee614e85d68f6f 0x12223ddc53b0775 0x13bc24747bd8a76 0x1f062c885ca8f7f) (w 0x172a3e1c43b079d 0x1f1e1dd87c58a6e 0x17323e4c3870749 0x166c2de47cb8b22)) (q (w 0x17de33185f68f9b 0x84a3e7c1df0329 0x6dc11047d183ea 0x13bc2e041b78376) (w 0x17b62f685f48377 0x17d62b6856b0dcd 0xc6430986490c6d 0x144c0ca47d38312))) (q (q (w 0x1f56136827b09c2 0xd4e1a983570f8d 0xd5e2b682770b7d 0x18560c485f10c29) (w 0x16fa3e3c53d0911 0x6523ebc2810ada 0x15ac1d747d98b3e 0x1afc395801a8fb7)) (q (w 0x1f7627a85c08e57 0x26a3efc0d70035 0x139c2e047e181ae 0x1f962cb85ce8fc7) (w 0xe923f3c59d07f1 0x184c0c447e98a7e 0x1fae2a585ba8c27 0x1fb620782610b69))))) (q (q (q (q (w 0x11423f7c5910b69 0x464088836107ea 0x114629f821087eb 0x141c18c87b30cad) (w 0x1fce0fa82208fe3 0x17923fac59b0ba5 0x1c30787f78cbe 0x9bc13f81948ff3)) (q (w 0x1c3fb863284df 0x7d410747f78632 0x1ff621183ba8ff7 0x8823ffc0db07f1) (w 0xa0c0ca48018a7a 0x17c42f7427184e2 0x17c629d84848bdf 0x139c2d848038742))) (q (q (w 0x80c2b048058b22 0x20261cd85a5100f 0xe8a405c5910b61 0xa143f9480d8812) (w 0x204616082fc901f 0x8f4363481386c2 0x205e11e86ce902b 0xcaa40cc2570565)) (q (w 0x14c4295835b09f2 0x8f40bd481b8582 0xf0c2a2858c903b 0x16321e1c5db0baa) (w 0x207240fc56707b2 0x5141e181c50456 0xa742ed43c3809a 0xb041e182fd06c2)))) (q (q (q (w 0x4a404442fd809a 0x12ac25682fc8787 0x168c0ca42fd8aee 0x108c05a83c08957) (w 0x20760fa8224895b 0xe9a410c23d0d99 0xdac2314823859a 0x209e2038822904b)) (q (w 0x17962f385e5000d 0x123a2f3c2570b89 0x8f436f48298aca 0xe8a17ec2fd1057) (w 0xaca416c2130a7e 0x13fa417c1c50382 0x20c62958531067a 0x1bb2419c0d90229))) (q (q (w 0x139c2964835859a 0x20e61668704906f 0x65241dc3370b61 0x36407a483d82de) (w 0x1fe63fc8188907f 0x1b12420c407074d 0xdcc2314843847a 0x168c1038560908b)) (q (w 0x183e3078188840f 0x211e1d185370b61 0x652319c6330631 0x111c3ff426984d2) (w 0x14406948498b42 0x213611e86dc9097 0x95204cc0990411 0x15c334425581b2)))))) (q (q (q (q (q (w 0x1242428c0d3109f 0x14e42e7485389fa 0x215e20283a090ab 0x177e2f085df000d) (w 0x117a2f0c0d70229 0x48422f48598812 0x217605a83be90b7 0x1e9242fc2970ba9)) (q (w 0x2ac1e04861880e 0x21961c3885c90c7 0x1182255c4e50955 0x166c2ea48678612) (w 0x8ce11986c690d3 0x2042435c2dd0929 0x35c079486d809a 0x21c6032808690df))) (q (q (w 0x844439c5390b69 0x21de207846290eb 0x3e407980610fbd 0x98410847df8752) (w 0x46243dc1f510f3 0xb741d6487d852a 0x1b3c21186de90ff 0x1f8604f87e09103)) (q (w 0xf3a441c0db01e5 0x9442b04885872a 0x1ecc322425384a6 0x10be21787b38632) (w 0x118a443c1c700f5 0x9cc1344889880e 0x125419f849084d3 0x223620a87a49117)))) (q (q (q (w 0x223e298833d0a55 0x22461df853b0941 0x12d2449c0730111 0x22562bb84c508ee) (w 0x3e244bc4370795 0x9e40ca48998272 0x11042eb489b84d6 0x140c28287d2913b)) (q (w 0x228629d84a4913f 0x1e72451c4770961 0x11b23cec6e50de6 0x1cc0e848a58876) (w 0x22a617583c0914f 0x3ca442c3d71109 0x13bc2de48ab81b2 0x22b617583be8b7b))) (q (q (w 0x11ba457c0270929 0x17bc00348b1867a 0x22ce2bd84b08bdf 0x22245ac0730231) (w 0x139c29748b780de 0x22ee23984a29173 0xbac45ec4730949 0x230625585d4917f)) (q (w 0x230e13d826d0329 0x12aa462c477095d 0x231e2ed85d70a26 0x23262dd8555092d) (w 0x12ac0ca82a10bad 0x17642a685da8543 0xac0d381608957 0x73e1b381ce82c3))))) (q (q (q (q (w 0x582022c045110d 0x51c10441618286 0xd9e27285a68413 0xbfa28ec4e10a39) (w 0xb1423c42ff8582 0xb7e15f82de88f3 0xb8a170c2bf05c1 0x5140bd42e3857e)) (q (w 0xc06160830082f7 0x57a27fc4df09fd 0x15e440f415f8286 0x26612880988b4f) (w 0x13aa128c4d709d9 0x4fc0b444eb89ae 0x4fe09f816a82d3 0xb5a0b5c2bb0725))) (q (q (w 0xae417a42d7856e 0x54e09e815285eb 0x141a1c9c4d90a11 0x136c23a44ed89b2) (w 0x55609e815488eb 0x21aa283c56910a5 0x12f445f45098ade 0x176e2b488c88bb3)) (q (w 0x1e5a40dc18f1035 0x10a41a947978652 0x207e26c889e86a7 0x12623efc2bf0fbd) (w 0x17ac0034499827a 0x178e2f180068bd7 0x622003c5e9000d 0x18340c445e98c16)))) (q (q (q (w 0x62630881888c17 0xc62306c62f0631 0x18d418c46118c62 0x18c631b83188c5f) (w 0x5aa18cc6390631 0x18f40b546358c76 0x5ae31f816a8c6f 0x11d231cc64b08e9)) (q (w 0x198430e44758c9a 0x180633086008c3b 0x18322f4c6610bd1 0x198c2f1460d8cc2) (w 0x182e331860a8bc7 0x17f2308c6630c21 0x197c30245fd8cbe 0x18d632f86348c0b))) (q (q (w 0x1a31cc65f0c71 0x196c0c440078cb6 0x18be32d862e8313 0x18aa2fcc6490bf1) (w 0x1924323462b8c92 0x17ae32485ea8c77 0x189a318c6490c61 0x18a430446278c52)) (q (w 0x186e314861a8c13 0x6a191c3230035 0xafc00d42c38586 0x18a6393801a857f) (w 0x6a15ac2b50035 0xb1400d42c18582 0xc7618e801a858b 0x6a194c3290035))))))) (q (q (q (q (q (q (w 0x1c8400d463d8d96 0x191e38a801a8c7f 0x6a324c72f0035 0x1c6400d464b8e66) (w 0x196e37e801a8c9b 0x6a32fc7230035 0x1b9400d46618e3a 0x19c6338801a8cc7)) (q (w 0xcaa00dc68d0035 0x1abc19540198032 0x3e007832a8d1b 0x1a3200ac0150655) (w 0x52423c432b8d7a 0x2660a3809888f3 0xad2314c6bb0c51 0x52416242b58d5a))) (q (q (w 0x11d60a08474858b 0x18f20a0c1410c71 0x1adc31f46398d46 0x18fe35886468c7b) (w 0x192a323c6c10c91 0x1acc32646498d86 0x1936355865a8c97 0x198232dc6b90cbd)) (q (w 0x1a9c331465f8d6a 0x198e33386708cc3 0x1e5a00dc6830035 0x4a43ef4667863e) (w 0x7e40fb87f88ce3 0x5400c872a8d1b 0x12d2357c77d001e 0x1af60b986bb8b06)))) (q (q (q (w 0x1b2e278837b0a51 0x14aa372c2eb0ddd 0x179237ec4cb0a16 0xef41e0838f05da) (w 0x1c66166876e8e2b 0x1c1238ec4c10edd 0x130439c47218982 0x1c9e1ba84648e47)) (q (w 0x1db2397c4c10dd9 0x14042e647338982 0xe2c1c487f68e73 0x1f7e20483a68f2f) (w 0x1f623f4c7e90421 0x68e2e085bf0346 0x6523ecc59b0bad 0x17923fbc1e503b2))) (q (q (w 0x107c3f247f9815a 0x11141cd87fe8fcb 0x2f404d48538b3a 0x27406b8201073a) (w 0x1df43fb867c813b 0x1c2f942018d7e 0xcdc1d340078172 0x2b40fe82228be7)) (q (w 0x21ae1fd83a08efb 0x1f62443c41f08bd 0x110c357489f8afa 0x232629f8222917f) (w 0x462465c59f0b7d 0xa7444f48cd80de 0xffc443489f889a 0x221e1a0806a87ff))))) (q (q (q (q (w 0x233e22584450d5d 0xaca468c0610115 0x19404048d3853a 0x1fe246bc06f11ab) (w 0x185c13247f98162 0xa340c4862291b3 0xa14159428d8486 0xd0401682e08c47)) (q (w 0x15cc05180f90766 0x237626e85b091b7 0x16d246fc1fb0a81 0x30c39548e18b2a) (w 0x4ac46948e3817a 0x1834327825091cb 0xa943ec48e789ae 0x237626b88dc91d3))) (q (q (w 0x1292475c12f11a5 0x11cc243403d807a 0xd3c1aa84a091db 0xf601d803c91df) (w 0x14c2478c44d0f15 0x11cc24248f38a16 0x23de1b6863291eb 0x23e619a83390915)) (q (w 0x86c47dc5590b7d 0x137426c85ca91fb 0x240619c848491ff 0x12aa47ec56d11f9) (w 0xe541d949038a16 0x11841a685ca920b 0x11f42a04907884a 0xcc15f447d8b56)))) (q (q (q (w 0x24261b983128b57 0x242e1ca80a30765 0x1ee22d5c1430b55 0x13b2486c78b11e2) (w 0x136c242490f8cb2 0x13dc3e6491189ae 0x21a3e6c56d04fe 0xda2489c07506f2)) (q (w 0x1d41bc850d05ee 0xccc3c949158896 0x79c1594917865e 0x246614e812b118e) (w 0x246e318865309d5 0x1974276491d833a 0x19427b81ac923f 0x143c0bb84b09243))) (q (q (w 0x3c00a864a9247 0xf52492c74f0032 0x167c2e14927872a 0x238c46783cc9253) (w 0x24b614888c69257 0x79c0ed82911181 0x24be168830e9183 0x24c60f8812f0565)) (q (w 0x24ce05582e50799 0xb8249ac34b08bd 0x107c3184937801e 0x107c3194939884a) (w 0xe24435493b884a 0x24f6226874490d7 0x24fe1ca83d9075d 0x17724a0c44d0e61)))))) (q (q (q (q (q (w 0x101c22f45dd86c6 0x79c0ed81949287 0x251e1b98460928b 0x252605582e507a9) (w 0x156e1ea855b0969 0x16c24a5c4070e1d 0x1074230494d8b26 0x11e62718478929f)) (q (w 0x1e8a4a8c39d0585 0x1cc04347a389ea 0xa9c2ea495383ba 0x1bc04049558a26) (w 0x5842af821a92af 0x242602b890882c3 0xdb4185834f08c1 0xb2c274848492b3))) (q (q (w 0x257619f82e092b7 0xbd6185805305e9 0xc2a477c8ef08c1 0x25861b6895f85d2) (w 0x1e4a17ac2f50625 0x118a169c4e905a6 0x5941104793926a 0x258e0b38224926b)) (q (w 0x184c30785eb0ff2 0xd341a484a092cb 0xe4a477c8ef12cf 0x9404349698cae) (w 0xb541d340258112 0x12bc17e84b085ab 0xbfa17ec5750b8e 0x12a6254896b86c6)))) (q (q (q (w 0x1ea4a3c125128d 0x72e08a81130396 0x23024b6c4ef0b75 0xc3a460c57b0a16) (w 0x139c242496f859a 0x25ce039811092e3 0xbfa4bac4070db9 0x25de1e883cf06c2)) (q (w 0x1b524bcc579073a 0x9f4342497b897e 0x2286450878c92fb 0x25fe279815d0921) (w 0x18e24c0c4770921 0x1eb2060c0bb0182 0x2cc2f7498384fa 0x18cc18c8715015e))) (q (q (w 0xd4e1a98358930b 0xe921acc5fd0c65 0x17c41d24987859a 0xf9c1f683a29313) (w 0xaec15c885c9317 0x263e14287ca931b 0xaec1d249918a02 0x8e43644993856e)) (q (w 0xeba4cbc6e3132b 0x159c4ccc3ab0062 0x267611e86c89337 0x1c5a4cfc1210199) (w 0x7d42a049a1931a 0x12aa4d1c2bd0576 0xf5c4d049a58a26 0x269e12b82109343))))) (q (q (q (q (w 0x130424249a98b7e 0xadc27384ef0e3e 0x4c4233471f857a 0x26b61c0846a9357) (w 0x174a1a2c37f0689 0x237a4d7c57b0a16 0xae41df4247848e 0x10f425549b18576)) (q (w 0x16041e8443d8a22 0x26d613e85c09367 0xeca4dbc27d0b7d 0x113c255448d891a) (w 0x17f40aa49b98a22 0x26f602b80d29377 0xf3a1bbc37708d9 0x1c4a236c57907b2))) (q (q (w 0x13242c649bf9326 0x10ec38b49c18aee 0x271609c846a9387 0x271e1e5804b079d) (w 0x27262bc839507b2 0x272e02881ef0309 0x16324e6c0c307a9 0x12424e7c57907b6)) (q (w 0x4b423449d189de 0x85e10b849093a7 0x16ea4eac43f08c9 0xb824ebc2e1067e) (w 0x38a4ecc4ef09ea 0x17024edc59f07ee 0x1444255471f8e3e 0x19be422866e93bb)))) (q (q (q (w 0x25b2422c1f30ac1 0x155c4e3496d8ad2 0x22c42e049df8a9a 0x148e29182b29163) (w 0x11aa4d0c9a1137d 0x7b429949e18882 0x26864d086fa93c7 0x1f9a4f2c4ef1251)) (q (w 0x15a42de47e78862 0x260e2b589828b7b 0x11a420e83bb1385 0x4b44d082bb0572) (w 0xd741af84aa9343 0x15ac4d387ac9387 0x279c43c872c93cf 0x15ac4d449e783ea))) (q (q (w 0x279c39885910e5a 0x26fc4d1858f03ea 0x265437189a10d16 0x271c16049958df6) (w 0xeac2ab85ba9343 0x15ac19d833d1353 0xaec15c83ba93cf 0x27ae033808a93d3)) (q (w 0x1c7c39449ed86fe 0xd7c295471f933a 0x27be2e286e2933b 0x1cb438f825704ee) (w 0x2504496471f8df6 0x15f439286ad0316 0x9a44f749f18e62 0x1c94356825713e2)))))))) (q (q (q (q (q (q (q (w 0x27be37d898d0e2e 0x1ab434589411231 0x263438b87310afa 0x19ba345c6fb13de) (w 0x24b40f389ef11d6 0x484207845f083a 0x1cc42be87250d16 0x265438d898d0e2e)) (q (w 0x19be35686fb0e3e 0x19bc2c889a3132d 0x124a337c6fb0e3e 0x1454295468b8296) (w 0x1bee17f83ca8d5b 0xf3a38fc0ab0449 0x15a43df49418736 0x26562c2822c8f7f))) (q (q (w 0xeaa4cbc1b90725 0x69c0af49ef8ad6 0x27c625f84a0834f 0x18fa4f9c79f0449) (w 0x1cfc00a800f0032 0xf3c17d895093eb 0x1f3a4a8c581079a 0xe1c1df47cf83aa)) (q (w 0x27e62bd84ae93ef 0x12c425985811021 0x201e2c1880693f7 0x27f6285857b096d) (w 0x27fe14382890fa5 0x57a3dbc3dd0f6d 0x20a40d28a018066 0x6ec2dd85550922)))) (q (q (q (w 0x6e40b44a0389de 0x1af2502c4a1094a 0x3242304a0788ee 0x4cc4694a098622) (w 0x65413889289417 0x1f9e1cd87e69253 0x283605a879f0445 0x16ec0d4824b0329)) (q (w 0x1a341084a0f8b7e 0x28462c887ec8d1b 0x183a503c4c7140d 0x5dc45149bb9376) (w 0x1f163e283bc9147 0x141a509c2390d41 0x15ec4344a1582ba 0xc2a50cc50b142f))) (q (q (w 0xcfc16f4337866e 0x164421185ca9437 0x287e2bd85d6943b 0x27ee259835b13f5) (w 0x2042510c11f01a5 0x1af635e84b106c6 0xbf2511c25711c9 0x144c46142fd8a16)) (q (w 0x289e0eb8892944b 0x106a1aec35d08dd 0x160c4514a298662 0xbf626482fc9147) (w 0x14ac299835f0a39 0x28b601982de9457 0x28be27a837b0a65 0xe542b583d7075d))))) (q (q (q (q (w 0x28ce13e87dc9463 0x26406d83670ac1 0x4f43e8409984a6 0x284c35282350d52) (w 0xaf40a0413d8d42 0x94e15e84748283 0x11b223ac567127d 0x15cc485446d872a)) (q (w 0x1a9625d88bc8d43 0x23aa354c4bb1175 0x15d42eb48bd83e2 0x242e2b489e491d7) (w 0xb4a476c4bb11d9 0x444bc42d38822 0x25e62b28a02927f 0x12ce259854f096d))) (q (q (w 0x245a25bc4cd12f1 0x101418c454f8822 0x155c246491787f6 0xa042df85c111fa) (w 0xcc4ae448d8146 0x23f42e085570766 0x15ac05182810fae 0x23f60a882128faf)) (q (w 0xc424bcc33f0b81 0x2bc1df49e586d6 0x11a2501c2eb071e 0x15fc4744a1387be) (w 0x90c122822091d3 0x6c440084a2946b 0xbac25041b18366 0x33a250c4730367)))) (q (q (q (w 0x166c50f4801816a 0x166c2bf8560943f 0x13dc13f85c0946f 0x1844322842c84ff) (w 0x104441d83a0885b 0xdcc09184628c8b 0x1540674123881e 0x12140cd82509473)) (q (w 0x198a128c53b0912 0x19ec00a800f0032 0xd761ae84689477 0x27ba51ec37b08d5) (w 0xa7444e4a3f87ae 0xfb61f686369483 0x2c21d80bd12a1 0x109c2e54a43802e))) (q (q (w 0x1e6c2e64a458b2e 0x291e0fb82108f37 0x2926230833108bd 0x207a3dac5790f69) (w 0x4f42ef481f827a 0x178e09e85e28bbf 0x17ba3cbc13d0f2d 0x4f42f245ef827a)) (q (w 0x17ae09e85ea8bcb 0x1852309c13d0c25 0x4f43074615827a 0x17a609e85e88c1f) (w 0x622305c13d0c15 0x4f438a4189827a 0x1e09e80068e2b 0xa323e9c13d0fa5)))))) (q (q (q (q (q (w 0x4f43fc428d827a 0x259609e89648ff3 0x27fa4c2c13d1309 0x4f434649ff827a) (w 0x4f609e89ba8d1b 0x26ee2f58607027d 0x28a4525c62f0c85 0x29362f586129453)) (q (w 0x5a6307860502d1 0x6400780150cbd 0x17bc18c4a4f8eba 0x294e09a82b294a3) (w 0x29560b282890fe5 0xe742c280bf079d 0x3dc08080f8817f 0x406512886881ef))) (q (q (w 0x20f21cec5590fd5 0x190420b47eb828a 0xbfc1e6460d8c1a 0xbec25a483d92a2) (w 0x21d2434c58102ea 0xb245284a25882a 0x7d405a822294af 0x296e0f686d894b3)) (q (w 0x12ba52ec4c30961 0x273252fc4b1009a 0x8242b049cd85f6 0x298612d85c48413) (w 0x1582531c2eb0615 0x138c27283950b0a 0x11ba0ffc57303fe 0x15ec2ea4a658276)))) (q (q (q (w 0x29a617284b294cf 0x462535c0b513e5 0x15c4004a6d8266 0x8b4172886294df) (w 0x1244500848e90c7 0x29c605b83bc9403 0x25601880950581 0x2172539c34b14a1)) (q (w 0x28fa42ec0b51192 0xe544cc48c9872a 0xa6c3c64a3f8ad6 0x3d401480f294eb) (w 0x29e62b7849094ef 0x183a450c2eb1141 0x22720a9c1530bfa 0x1b6244ec57f054a))) (q (q (w 0x13417f4a7b899e 0x29fe11e86d894fb 0x1f22540c5910b65 0x17ac3034a83859a) (w 0xff440f4607940a 0x2a1e0a58214950b 0x1b62544c04705fd 0x1bf652d84df0dfa)) (q (w 0x217a545c9a70b81 0x217e27084e50afe 0x1d3c546c0b51151 0x1754255857d083a) (w 0x1dcc27084e5053a 0x139642f870b0dfa 0x1d3c21d83d70799 0x296237ec0ab016a))))) (q (q (q (q (w 0x132c36c485f850a 0x296c26f84e10a56 0x2a4626f8a8a951f 0xc44549c0550ff1) (w 0xa6c111849f1276 0x1c9426a87f30f96 0x269c15944d583ea 0x4bc26a8285134f)) (q (w 0x1e042c8895b0a82 0x8e437981f51522 0xdac267876908e6 0x13943c284b90706) (w 0xc9c29587730eba 0x296c26f84e10a5e 0x1c2a190c6d90642 0xc8619086d9046a))) (q (q (w 0xb3439f86fd019d 0x1fe4307432785ca 0x139653d876889ab 0x12e41888313064e) (w 0x19ec02b836b0a56 0x137c270852f0702 0xb34272432794b6 0xbac3a781ff0e7e)) (q (w 0x14ac25c83110626 0xe0433d805706d6 0x296c26f84e10a5e 0x57e017815e83ff) (w 0xf5c1ca84970762 0x138c26f818f0ade 0xa540fc89a6831f 0x33c069811d000e)))) (q (q (q (w 0x134c0c7873f059e 0xbac163874f046a 0x1bcc188831305de 0x15c193870b03fe) (w 0x1dcc19083810cf6 0x14bc25c836b151e 0x1c9426f84e10a56 0x1f420c7ca7f14b6)) (q (w 0x108c54641ff8296 0xc9e05680cc8643 0x172a0b5c5ef02d5 0x1fa21d8c4250a06) (w 0xf5c23344df859a 0x109c1dd44e18876 0x193a271c2eb071a 0x7e400344e58bd2))) (q (q (w 0x81405d87e08cf7 0xcd423140bb8732 0x118a102c36f0626 0xb2e1b782cb1202) (w 0x16c236cc0b50f21 0x17ba379c59307ce 0x16ca37ec0af0166 0x216a385c59504b6)) (q (w 0x7d45454725881e 0x1d3e20284628e7f 0x1d7609f860b0c05 0x19123b4c0450231) (w 0x28443f4645870e 0x1e060b182268ee7 0x1e160da81bd0945 0xefa3dec2cd0f79))))))) (q (q (q (q (q (q (w 0xbce37e85ef05e6 0x1f021f5c3eb0a81 0x190c20c47e186a2 0x11044d644198c5e) (w 0x33437e89168c87 0xe1c1d184570842 0x245e11786c690ff 0x33a50fc29d143d)) (q (w 0x34a182c3bf060a 0xe8c43f84570042 0x245a1dfc387074a 0xc141d2487f816a) (w 0x21fe43f8305870e 0x186252dc5af0429 0x85253dc2670312 0xb9c18c4a7f81d2))) (q (q (w 0x246413c88c69517 0x16443228318918f 0x2a2a322c4270852 0x26d248cc2b90dfa) (w 0x100434286dd09de 0xcd436b89190806 0x20bc1164a8b8da6 0x16fc159854d0346)) (q (w 0x2a2a417c18f0ad2 0x1e441dd8a83059e 0x2a2e1c383a3074a 0x1074547c1331425) (w 0xedc1cf86d11516 0x189c1454a8b8b0e 0x21541a881bd0632 0x95c3d686df0b96)))) (q (q (q (w 0x84c10a853903ee 0x1b4c48c85690046 0xeec36e80b51506 0xefc1fd84070f22) (w 0xe8c1d283351516 0x21fc36286c90dae 0xb9c5284855870e 0x136c2a0487f859e)) (q (w 0x165c18c491989ba 0x17442e7835114a3 0x20bc2b488fa9517 0x23ee037804e905f) (w 0x2a462cc82430b9d 0x130c285847713f1 0xdec00a807a952b 0x11ac08c83750702))) (q (q (w 0x9f4344407b831e 0x176e54385da952f 0x2a1e27781bb04ae 0xbb616482ed10fd) (w 0x194243fc8e90e05 0x21fc3b146518bca 0x69e01581a690ff 0x2972048c0b70121)) (q (w 0x2de2bd84770a16 0x1084214887f0ec1 0x15542474421883a 0x11dc261848e90ff) (w 0x1bbc1e985691533 0x63c1484a9b8dda 0x6560c781948523 0x20c23d4c18f0f51))))) (q (q (q (q (w 0x63c1384831831e 0x9a60c7826884e3 0x230a44dc18f1135 0x63c13748c3831e) (w 0xa860c782a084df 0x68a007c18f001d 0x63c3fb41a3831e 0x560c780148fef)) (q (w 0x24b200cc18f0031 0x63c49b492d831e 0x25160c78944926f 0x283a460c18f1181) (w 0x63c3e74a0f831e 0x24a60c789288f9f 0x4023f5c18f0fd5 0x287c3774101831e))) (q (q (w 0x2dc35c418f8df2 0x287e0a286b70d86 0x19822cac59511bd 0x17a446c48df801e) (w 0x3c00c864c91b3 0x2a7e4d6866c953b 0x2a86097812b0cc9 0x27f2551c5010a61)) (q (w 0x8d43704aa58996 0x4ac0998692954f 0x2394289889a9553 0x2aae14e81ed0956) (w 0x237e00c801511bd 0x2ab60ab84f30921 0x13cc2494aaf899e 0x18e2558c4cf02ae)))) (q (q (q (w 0xa82559c00f0032 0xa9c4d242a192aa 0x255601e8a04854f 0x83e2da8539041d) (w 0x12aa55ac4730911 0x10442164ab78a02 0xd3c3d283e7080e 0x1cc040441190ca)) (q (w 0x2ae611a86c490cb 0x104455dc2350e05 0x1e9420386d10e36 0xefe4c983be8823) (w 0x10b255ec0b50609 0xcd455e871b0842 0xf9c1c383bf074a 0x6521dfc4110f4a))) (q (q (w 0xe7c547441181b2 0xefc20e8587076e 0xa8c14f8194877f 0x108611a8710853f) (w 0x281c3bc442d8dbe 0x2afe11a86de8e37 0xeea560c239154d 0x2bc4c983a505da)) (q (w 0xe1c3d283fb0f22 0x152c12a4ac3877e 0x2b1e1b185d2958b 0x13e0b68077009d) (w 0x3c00c80150035 0x2b260d285c082db 0x1d5a1f8c59307e1 0xbac1668759140e)))))) (q (q (q (q (q (w 0x1c0c1d283bb05ca 0x1b441df83870db2 0x11045474a079586 0x281c2c3839f076e) (w 0x142c0f1852a940f 0x5455941e38996 0x2a7600a8a9c951f 0x1c62559c4090d3d)) (q (w 0xe9417282eb0e36 0xe1c36c87110776 0xefe50386df077e 0x191238cc1b5027d) (w 0x2af456046458dfa 0x4cc381471b90aa 0x281e16783a490ab 0x295e15b82cf14ad))) (q (q (w 0x11aa198c3310615 0x20cc0ca4abd86ea 0x281c3224833853e 0xadc1df8387060a) (w 0x29fc06946458f92 0xc1437e80210046 0x109c19a83190e36 0x106415b83bf0852)) (q (w 0x10a42138423066a 0x19143e482b7077e 0x19161c383a30833 0x133c277856910fd) (w 0x187c145487f92da 0x7dc1454a078c16 0x94c3108541037a 0x17942cb8a451516)))) (q (q (q (w 0xb3417682eb0dfa 0x2bc15b8387059e 0x1f2419a83bf0166 0xe1c38d83bb0f22) (w 0x552057c7a50c8a 0x84c10881f78332 0x106436c80ae84a7 0xaca057c3870746)) (q (w 0xb3424242b7928a 0x7d411a870885db 0x1b5c26d83870a82 0x2be05784dd0e36) (w 0x23621dfc1f51231 0x165e0de8419833a 0x19f2310c1570a0d 0x143c258464580ae))) (q (q (w 0x1c6e21f86ae8dfb 0x14ba3d2c43f1579 0x16446b47c98a2a 0x13bc267849091af) (w 0x12440188a1a91b3 0x78446b4919892a 0x23ae14e88ea91af 0x22250dc27d0d0d)) (q (w 0x16320c0c1830302 0x13dc3d4458d8aea 0x9e42898830948b 0x15c1884a7f9136) (w 0x6543f586fc9517 0x2b2e2aa859f1587 0x2cc566c053019d 0x2b4628084b2959f))))) (q (q (q (q (w 0x281629a86051409 0xe92569c1630449 0x6d4146447f88fe 0x13aa56ac225051b) (w 0xa8c11644e589ca 0x2b661bd846e95af 0x33256dc2c70fd1 0x36c0784add823a)) (q (w 0x59e0b38a4c95bf 0x652526c2e515a1 0x68a0ebc1e103ae 0x1bf40ca41d583aa) (w 0xa7c116855d0406 0xe7c5094ad18b06 0x1d7c099841d076e 0x2b8e0cc8a7a95c3))) (q (q (w 0x2aac3c44ae58486 0x2b9e35f841d0846 0x2a72574c3730621 0x2362575c447089e) (w 0x217c2eb4aed8286 0x166c2ba8791083a 0x2bbe02388108f23 0x2bc615981d90345)) (q (w 0x1b12579c7a90565 0x66409e4af58476 0x1f4402a82870512 0x171454180cf14b2) (w 0x2bd411b86c7016a 0x2d43c84a83847a 0x2bde11b86c68f23 0x2a0c11e86df0f22)))) (q (q (q (w 0x1b5a3c8c23d15ea 0xa423c8c791047a 0x9540ca4a8389ee 0xacc12a894495eb) (w 0x2864541852a95f3 0xaca541c8c10a16 0x15a44e84afb9186 0x285e28c8a1693a3)) (q (w 0x1a6a28cc5190961 0x2b865708ae7101a 0x230c13d8291142d 0xe1c57086d8942f) (w 0x1b663d482b6870f 0x21520eac1d50565 0x7dc2e24ae1816a 0x8d43554ae78fa2))) (q (q (w 0x14ac28788c295fb 0x242e485894495ff 0x1b6c11a83870e19 0x14621c3c0af0f22) (w 0x14662bd81950fd6 0x6523c8c4f50a65 0x77444947eb89ee 0x151406e83f89127)) (q (w 0x67c24840dd8a92 0x58c526419f9402 0x167c4918194949b 0x16745474b018aaa) (w 0x260626189809607 0x2802582c4fb0b75 0x2b5a583c5bb0aaa 0x2b242834ad782ee))))))))) (q (q (q (q (q (q (q (q (w 0x160c56b450789fa 0x221e01688869593 0x28fa56bc5630f59 0x15c42464a3f87ae) (w 0x190e0988642891b 0x2362584c12d09c1 0x52457648d98ad2 0x248e2c1892295db)) (q (w 0x1e5a582c5691609 0x16042ad42bb8576 0x1e5e2d48a9a8ab7 0x6c2048c1fd0121) (w 0xa7446341b182ca 0x123624687d683fb 0x12823ebc56915d9 0xe3c04844a1897a))) (q (q (w 0x231e09488d68123 0x29fa46bc2611449 0x10745064a2584fa 0x166c50c89af050a) (w 0x17042cf87ea9433 0x29fe13887eb8b7e 0x2a6e2a685590459 0x20ca38dc4350e35)) (q (w 0x452419c29f116a 0x77404448b581b6 0x2bb626086d283bb 0x2802585c33b05bd) (w 0x69623b8981034a 0x2c363e7881b0a31 0x1d92587c0e107f1 0xa142e84765897e)))) (q (q (q (w 0x12cc2ae8501045a 0xef417280ab096a 0x2c4621185830ffa 0x1c1a589c4bf0ddd) (w 0x232c0ca4b15897e 0x1ae2137c56d04de 0x1d92465c6b70976 0x142c45947658982)) (q (w 0x22ce0a281490d86 0x1b3235bc4c10d6d 0x7e41094b17870e 0x27c1cc87da83f3) (w 0x1074211818e9633 0x10744748880831f 0x285e50b87ac9637 0x1b6a58ec50f0a61))) (q (q (w 0xe343fe4b1f95ee 0x1541b68307130a 0x118450b86df060f 0x15ac58d80d31492) (w 0x1b2436b86a30d9a 0x2c6e3638387076e 0xaca590c27d15e1 0x9f453f8b2383b6)) (q (w 0x15ac14a8b2094ff 0x1a8c36686690d0a 0x484092811d070e 0x2c7c2c38b1b047e) (w 0x5dc0f9822c9637 0x9ec4618211053e 0x3e20f9c58304ae 0x2a6a58fc0610142))))) (q (q (q (q (w 0xacc2df81a302ee 0x2c6e58d86d08347 0x16fc0d181451535 0x51c0a2822c8347) (w 0xa542c181a303e6 0x2bc442741a38156 0x19a20f9c6a30ad6 0x1e7c08f841d135a)) (q (w 0x95c13e82110d0a 0x15ac0d1829503e6 0x1b140d180cd019e 0x2c5c58d81330ad6) (w 0x70c0ca41a38d8e 0x7ce28087c48387 0x1af60b985830d79 0x14223cfc05b0101))) (q (q (w 0x218a58bc47702b6 0xa1428084b30a8e 0x2c4429b829b0b96 0x184a431c5830846) (w 0x1f1a588c25904ba 0xb460a888fd05a2 0x68a3e3c33b05c1 0x285c3884b1b846a)) (q (w 0x118452483069643 0x10740f98530860f 0x19b40f689ad0702 0x334067811d00ae) (w 0x15ac50b87110996 0x7ce35583870dfe 0x19b4592c11f1379 0x2a7c5928a96964f)))) (q (q (q (w 0x2a742ce84350b7e 0x2b840f687a5145e 0x1bfc2b5845303e6 0x2c820f9c4cb070e) (w 0x29fa54ec56b0d56 0x48434489b5148a 0x1bfc2b586ab023a 0x2a7e0f98703070e)) (q (w 0x108c54f830701a5 0x1bfc0f98703153a 0xe1c58d866f0e12 0x17dc06a41a38346) (w 0x29a442e40d587de 0x1e0405a879b0a02 0xc1e26581f3816a 0x180c1de80e701a9))) (q (q (w 0x26ec09f838f0122 0x6d402980550486 0x89440080cd0b8a 0x87433781f514b2) (w 0x240634091816a 0x1e7403581190016 0x1cc513808106fa 0x2bc413e827b1186)) (q (w 0x26ea005c1eb0d4e 0x27cc1de806b871e 0xa2400586eb031e 0x4743358307050a) (w 0x144029805500ae 0x19bc1db8801019a 0x2442fa80b5043a 0x2e1c3849b0346)))))) (q (q (q (q (q (w 0x17d40058a170df1 0x126c1c380910d4e 0x29343e2400b8346 0x63e25689f301ab) (w 0x1b12183c09f0cc1 0x68c24d800b0122 0x68e04f886e8017 0x27cc1de828900d5)) (q (w 0x2d410e866f141a 0x108c05a818e80d7 0xdf601f83c0831f 0x151a1f7c2e5061d) (w 0xafa1cec39d0a4a 0xb6419580150032 0xb0c1d942dd85ba 0x5400789370032))) (q (q (w 0x5cc43145f78656 0x1c541a8890e8f03 0x1b3238ac3c10f8a 0x218e37f879b846a) (w 0x21be38182350da1 0x243e34482350d09 0x1c3449bc2350db5 0xef40de829a942f)) (q (w 0x1ffa38ac7150f8a 0x1aa513c59d072e 0x1ae05a89f306fa 0x1ea21bec23d0da1) (w 0x293609a82ab10e2 0x23da1c7c38f14e1 0x23de524846107fe 0x2a3a534c06f0105)))) (q (q (q (w 0x185448f4a7186f6 0x167c27b86d8923f 0x27ba36cc5bf0b82 0x15a44c04a9d85c2) (w 0x2c6e1cb8a36953f 0x1ec2590c0b5133d 0xacc33288c300e6 0x58c3ca811d024a)) (q (w 0x260c0fa81ed044a 0x1a0c34280b5053a 0x12aa3d8c9831642 0x2a3c22387ad0faa) (w 0xa744dc87a30ad6 0x298e1b58a628fab 0x404153857f15d5 0x1eb4575c29d1186))) (q (q (w 0xcaa594c7a30ad6 0x51c0a486ab1636 0x15ac14e89b91652 0x6923d8c7b10f46) (w 0x1b620d2c4ef0986 0x108258dc56b0256 0x2ca634f81210f2a 0x2c6c5944b2b84fa)) (q (w 0x1f52594c6c31656 0x2c840b647d58d46 0x230c57582a7088e 0x15ac3d6829d1372) (w 0x1aaa3d6c7a31306 0xcac1cb8a371642 0x1eb40a381490d06 0x260c2b587a31372))))) (q (q (q (q (w 0xa4408047ad853a 0x14fc3c6410184f6 0x2bae5908684946f 0x5416180a70765) (w 0xb741958019001e 0x1b62595c56b09f6 0x2bac095827d0d46 0x26da596caf70ad6)) (q (w 0x167416e49b78ad6 0x2ba243fc96d10fe 0x10741504b2f80ae 0x15d42cd8a8d0d46) (w 0x286436a42a18f9a 0xa8636f82330542 0x1a323e6c019014d 0x6bc0a7868d959e))) (q (q (w 0x1b6412b88c3042a 0x1a8c36482d10266 0x1b6c2b584c10dae 0x3c3e64a198da6) (w 0xd74333837b0bee 0x15ac13e82b108de 0x125c0af83b28563 0x230c4a287c882bf)) (q (w 0x10cc4d7426d84da 0x19dc3d489308867 0x1e92237c6b5023e 0x167454787a58266) (w 0x9dc2e084f506ae 0x1f3646187ea8f93 0x171412b846f0199 0x1ad43e6818b016a)))) (q (q (q (w 0x2c6a237c6eb1576 0x11bc34987eb84fa 0x11be11c856b0d6a 0x6524dcc29d1371) (w 0x167c31087cf0d5a 0x1ab626784ef0aaa 0x1e723e7c11f0f31 0x26b40398181145e)) (q (w 0x1a1c3e7866b0702 0x2d4099829914fe 0x29fe2b587cd03da 0x29fc09985e70db1) (w 0xb443464a8d8ad6 0x1b6412b8215029e 0x6bc337870910aa 0x1b84382856b0f9a))) (q (q (w 0x269a346c235151a 0x7d452c82850266 0xed427a85f68db3 0x2a721dac6670ad6) (w 0x21fa2fbc56b1332 0x8e437c46ad8d5a 0x22441428ab690ab 0x29a546c0b510ba)) (q (w 0x155410b4a9d8126 0x13bc4b681bb096e 0x155c2fb4217899a 0xac42e085bf09ea) (w 0x155c4f742b18ad6 0x2942e085bf12ba 0x147429740a58432 0xed41ba89d48433))))))) (q (q (q (q (q (q (w 0x2962b580a4876b 0x15ac16e8b2b1351 0x17de19582c2896f 0x1dcc2ab8b05002a) (w 0xb7425b89ef1632 0x9fe13f826e896f 0x2d4546841d0781 0x5f60be88948ee7)) (q (w 0xa6a44ac2870c25 0x2284454878d043e 0x1b441db86df1102 0x82c00549a98976) (w 0x26a44f7c6d513ab 0x28241b786109353 0x25541c685030c06 0xbac454878d0942))) (q (q (w 0x1b2436b86df1102 0x27bc23984bb076e 0x1b4c3ea89a90da2 0x26a60dc87d28fab) (w 0x1f54362848d15d5 0x123448b86c4891b 0x118a246c6d10faa 0x1a0a206c36f081a)) (q (w 0x298c13646838242 0x1b5416382dd0972 0x9dc0d2815f160e 0x15542ab859d04f6) (w 0x13bc2b5896d0376 0x9b6246815f8d46 0x155413d82771401 0x1236277896d0376)))) (q (q (q (w 0x3e23eac2771435 0x106a0b0c8db02c2 0x23fc3c1441b9496 0x245e229826c91b7) (w 0x13b62e581bd09d9 0xf0214dc5370536 0x1e34175853b12aa 0x18141d8863293df)) (q (w 0x1e344f78537071a 0x12843b8460591fe 0x6e44b4478d89b2 0x1e3425085d90c22) (w 0x176617587728943 0xbac4dd80551001 0xfe01f821d0cde 0x260c15981eb0cc9))) (q (q (w 0x48409287d5053a 0x245c3d88795023a 0xf040da803e8f1b 0x2d450689f3071e) (w 0x29641428af0807f 0x1a7c340885504fa 0x49401f84230d86 0x15ac3ca811d0242)) (q (w 0x2ca201fc78d122e 0x27a401f89170c0a 0x245a1c7c7ad1492 0xfc3838605846a) (w 0x10821c7c38f0016 0x108c01f89170f5a 0xe3e48b8239071e 0x193446387a903a9))))) (q (q (q (q (w 0x2a5c3368b1f0346 0x245c2b586ab0d12 0x494090811d007e 0x12fc01fc605071e) (w 0x1c1c04886ee83ab 0x123a0eac00b03aa 0x245a19ec33d0676 0xfa0eac1d50472)) (q (w 0x8e4005438f8eca 0x181626086948843 0x3c00a82c5091d 0x279c1af801905ba) (w 0x7b44f1852b0cce 0x161c1f084ef0ad6 0x114c1db838f0972 0x2a01fc03f122e))) (q (q (w 0x245c0ea803f0462 0x75625f8778807f 0x332118c587047d 0x2a3a1c7c11d15c2) (w 0x734298878d86ea 0x1674517838f0566 0x9fc13b835703b6 0x1a8c01f826d0462)) (q (w 0x8c60af858709a6 0x161c362815f1431 0x57e118822f04da 0x57a118c3971091) (w 0x1b6213fc03f08de 0xfc346438f83da 0xfe1c78afd0416 0x29fa1c7c6e50ee5)))) (q (q (q (w 0x8e4353446f8472 0x1d940af803f08de 0x57c3b2803f1582 0x154497403f84fe) (w 0xbac501860684ff 0x1f5c356896c88df 0x278c4ce887e89a7 0x22a42e488908c0f)) (q (w 0xfa2e4c0b510ba 0x9b201fc15f09a6 0x12c20afc03f0842 0xfa136c4af10da) (w 0x1f240af403f8016 0x8e401f415f807e 0x57e36d803f82be 0xfc3688b2d0db5))) (q (q (w 0x1b6c1ee82b08843 0x8ca210c421007e 0xbac36882a1095a 0x8ce36a842102be) (w 0x57c1ee80a50769 0x2a052c2330842 0x296052815f0476 0x57e2cc82870b9d)) (q (w 0x248c257881b0329 0x299c2aa85a10b46 0x8ce14b850b1182 0x163209bc13708d5) (w 0x101c2da42a187b6 0x1c2411a86d6876b 0xe541eb83ca8843 0x1636166891089a7)))))) (q (q (q (q (q (w 0xf2a2ccc50d1189 0xbfc1ea468d8a92 0x136c26c89f08d5b 0x114622883a28db3) (w 0x1b964b3834b0f75 0x2b123d6c1e90329 0x1340bd47b18a8a 0x9523ddc4b1095e)) (q (w 0x1d023e4c54d0aa6 0x11cc4b847d58cce 0x16ec3ba82cd097a 0x25b42a185810ed6) (w 0x1d443f380fb1282 0x11a42ce87d5070e 0xb3425e88f48fab 0x1ed43a587490faf))) (q (q (w 0x139c4e0896d0a4a 0x206e2ce85630b76 0x14943da86670e69 0x16742b185bb1036) (w 0x12f417583108f6b 0x19cc02b85510e76 0xdac2d486671382 0x16ec3da83870ac6)) (q (w 0x11942ce87d50ac6 0x19ca2a8c4690262 0x199e1c3803f137a 0xbfc0e880130329) (w 0x25041e6858114fa 0x26f433a47b5864a 0x149c28f87b50fab 0x38407d80ff01fa)))) (q (q (q (w 0x4c408e85510cce 0x16fc0d4846508d2 0x1f5207ec59d0b76 0x154433380fd0fce) (w 0x3f62348131023a 0xfe407d83cf0fa9 0x199c07e85430a92 0x4742ce81310aa2)) (q (w 0x271c17f40fd88d2 0x3444a4831081ff 0x4b44298a128263 0x19ea0d4ca270b0e) (w 0x84401b805503ea 0x1b3a2a8c0cd01a6 0x7d43808667846a 0x15ac2df82570422))) (q (q (w 0x19ee2ce87350dd2 0x19ec01f85871425 0x19ee2ce83570266 0x26b23dacac914f9) (w 0x15c33987d58276 0x15f4520481b81a6 0x11ac1c086729093 0x1a3c40d811d023e)) (q (w 0x3f40d4867b07ae 0xe7c1ef80fc8353 0x170233dc1a90b0e 0x1bb213dc4f704f6) (w 0x65240dc8351312 0x19ec3f380e104f6 0x51414a899490bb 0x19ec062885d028e))))) (q (q (q (q (w 0xf543da822c8cf7 0x15242a182a3018a 0x71c53647b58a96 0x284a42ec2a3045a) (w 0xfe43da885d01f6 0xc942a185490a96 0x6a41cf85870b3a 0x3141ef40fb8cf6)) (q (w 0x1bf23dac39f0b0e 0x1b3c1ea82ff0a4a 0x11ac08c822900ee 0x15742af8133046a) (w 0xa8c1c3832510ba 0x19ec07d87b50b76 0x3ee2ce80fd0352 0xe1c07d85850ccd))) (q (q (w 0x5242b040fb8352 0x1341164147828e 0x1cc3fb8afa8453 0x73c1ce89948547) (w 0x11c17f82a3008a 0xa54062811907aa 0xe6c2c2832501c2 0x386218846b0fce)) (q (w 0xf6c07080fb0d7d 0x386099843101fa 0x3ee37383870dd1 0xe1c0e7c03f0d99) (w 0xc9602b86728547 0x1acc01f83870c7d 0xe7600b800d0026 0x199a2aec2a30d9d)))) (q (q (q (w 0x8dc49b40e181c2 0x157c11a82a28abf 0xfc2af40e181c2 0x29c3ed42a38f36) (w 0x19ee1ca83d7147e 0x4e44bc835d0655 0xf5c464867b04fa 0x19ee00b86b30d62)) (q (w 0x1ed636783d70561 0x1b323edc4371579 0x1ed6151822f0f6a 0x10dc26980bf1341) (w 0xe541eb8a3f096e 0x1b3407086cf0b0a 0x384117867b0f6a 0x23d205fc2350546))) (q (q (w 0xd8c29742a3859a 0x19ee1c386ce896f 0x17c23dac235017e 0x95c2e083a509ce) (w 0x1b4c166885d8fd2 0x157c05f8aed0d8a 0x20ba2afc235045e 0x384195829f018a)) (q (w 0x13f427d81390f6a 0x1a2417c27d136a 0xa607a80f30052 0x11ac1ad80c507a9) (w 0x16fc2ab882f086e 0x1ed42c2827d0272 0x1f6c3da40698ad2 0x4ec08e88508fb7)))))))) (q (q (q (q (q (q (q (w 0x1f6e11a87db105f 0x95c3f482c70bb5 0x47c42845db8b82 0x176c27d816d1476) (w 0x16e4422821082db 0xb0c1628af104ae 0x5400c800f053e 0x176c27d84fd0656)) (q (w 0x3843ed816d0276 0x15a403487b50b0a 0x1b1405f82350abe 0x1b12034c235045e) (w 0x1b3205fc235045e 0xe1c4fa40e18cf6 0x15f43fa416d924a 0xd6c00a82fe853f))) (q (q (w 0xdde21b837689fb 0x1a3207ec43101f9 0xf1c180455f8a86 0x145c17b89f88b73) (w 0x15f421c87d88a2f 0x2a5402680b68bb7 0x1a3616e83aa8cf7 0xaea3dac4cb1595)) (q (w 0xe9c1d180370042 0xf2a3ecc0cd01a6 0x18e23edc2c10586 0xe1c37f4845847a) (w 0x10d40d448518e02 0x2246262849490db 0x23161c3803f0e6d 0x3ee374803f01f5)))) (q (q (q (w 0x51a48bc4ef153d 0xeea0a3c3950ad6 0xcc21ddc38d07ce 0x166c0a34331866a) (w 0x1ece3d9842a828f 0x29e2497c439053d 0x22a249bc1490286 0x259c4af4949843e)) (q (w 0x51e2be814692bf 0x125a2dec59b0b79 0x5240a1856909de 0x25a61a787d292cf) (w 0x1ab24bcc38b0745 0x175c25585570a22 0xd6c17f46ad8afa 0x5240a1888a9313))) (q (q (w 0x33454980d28293 0x3411a86389117 0xf024cac013002e 0x2654326499d85ce) (w 0x2686009800d002e 0x26ee35f823d0d45 0x8424f3c2c9074d 0x22122d6c5390b5a)) (q (w 0x4cc45248858872 0x2782452c3cb1312 0x15f445249e18266 0x31441948a58872) (w 0x15e41ed83ca93d3 0x211642286ae93df 0x23aa4f8c3e30799 0x10e44f748eb889a))))) (q (q (q (q (w 0xf5405580cc93df 0x284e21889c69403 0x16842d18b0d13f1 0x26bc28584cb0aaa) (w 0x28661c08a6493f3 0xe8250dc4070f15 0x14c23743a18f7a 0x102c231446f80aa)) (q (w 0xbdc2cc47bd86de 0x1334278848e8b33 0x26e2ac809a944f 0x225e2c082f7112d) (w 0x22a3e1c5430f85 0x2152082c085020a 0x2afc388814b0fa2 0x11dc35d48558dbe))) (q (q (w 0x27ee4fd85308d77 0xb5a51dcad50445 0x10c44a042d7865e 0x159423b88909483) (w 0x292622282dc9123 0x20f20eec07103b9 0x153c2314a4b8876 0x133c299454f880e)) (q (w 0xde446f4a6389e2 0x254a532c531111e 0x145446f806706fe 0x15c1894a6d8252) (w 0x29965368a6494f3 0x1f6a3c8c37f0f21 0x25464a880c3017a 0xeba536c009014d)))) (q (q (q (w 0x25744da4a7d953a 0xf641ca83ab1332 0xdd41bd88de94ff 0x2a4e21d8468951b) (w 0x155c4ef84a913dd 0x27be42186f48953 0x7f254bc89b0565 0x143c4184a9d889a)) (q (w 0x45a54fc89b04f2 0x29940398ab781b6 0x7c409789311136 0x4943354a658d4e) (w 0x2996090868714ca 0x237a55dc0db11bd 0x36c5268abf86fe 0x1ea403289130212))) (q (q (w 0xab615682ab0d4e 0x242a526c4230f1d 0x1a32485c1db1186 0x24c1d7468d8ade) (w 0x2c5c330868d1482 0x225c2b786c510d2 0x2c4c397858108ee 0x225e25c839507ae)) (q (w 0x25c1e783f30ac1 0x15bc1ca83af0126 0x166204bc4770b02 0x13c454c43f38b02) (w 0xfcc46f859985ba 0x21a458b8661012e 0x12e458984770d8a 0xfe204bc72f0ade)))))) (q (q (q (q (q (w 0xb7422280df0136 0x1a1a04dc3950752 0x16c420783b3013e 0x123c37b84e70b22) (w 0xe5404d856f0f2e 0x2f41f984bf0982 0x12e44348b170cc2 0x1cbc58984770d8a)) (q (w 0x81c28c4097812e 0x26c04b86f88137 0x21a458b8661155a 0x160423b856f0d8a) (w 0xe543538b130e5e 0x225c37540978972 0x16141ea4097812e 0x14c2f2409b818a))) (q (q (w 0x4ac08a40df80aa 0xf8c4a04207818a 0x2a5433d88108753 0x1e5e1728a8a8a33) (w 0x15e41ec83950795 0x258e01e8962912f 0x237a545c0db0d0d 0x1982556c4450896)) (q (w 0x227c37c4ac1817a 0x294e0f88a52958b 0x15142a587a915e9 0x9c44da87cd09ee) (w 0x1444224829e84e3 0x14461648856853f 0x173a1f9c4c307e5 0xd4418544ed89da)))) (q (q (q (w 0x172e212836d0b96 0x1bd437684c11035 0x4a44f4481b9086 0x10941b6845c90af) (w 0x16c42cb87c093d3 0x16443c787ef0486 0x234602d88d08b2f 0x21a623b84c710d1)) (q (w 0x114c4f7858707c1 0x2b262be892c87c3 0xab41b588770d0d 0x4bc08c81130112) (w 0x15c055866b00de 0xab620e80d3019a 0x103c3438135116d 0x118422f866b06d6))) (q (q (w 0xab60f682ad128e 0x4d405388871209 0x62c03881dd010a 0x44230836b0f9a) (w 0x1f32038c56b0012 0x4bc03781190532 0x1a9c1f1856b0186 0x107422989ef0b0e)) (q (w 0x21415686f6810b 0xab2042c3e100b2 0x26f433541dd80b2 0x21fc4eb41dd83ba) (w 0x46c482851513b6 0x1dc14c80a703a2 0x10743e680c30fd6 0x2400886a7128e))))) (q (q (q (q (w 0x1c203bc56b03da 0x1dc3358059010a 0xf8c1f081ed0d4e 0x161c22981dd0dee) (w 0xa74466407193de 0x494335844d0186 0xbec4d94077823a 0x29a402c86c4810b)) (q (w 0xd0419d80a70252 0x251c1d583af0cd6 0xf4420e8aad0a86 0x2400880c3079a) (w 0x21a43624009872a 0x2220eecb130e5e 0x1640f5812f06fe 0x2ab44a3866b00de))) (q (q (w 0x1b1406183cd083a 0x4845458112855b 0xdfc23088df155a 0x19ac097808906d6) (w 0x48420643e1928e 0x1542f786870632 0x1ea4188877d00ca 0x22408c836b050a)) (q (w 0x1bc4371812f0102 0x2cbc33548698d4e 0x109411a86e110d2 0xb9401a841d083e) (w 0xf840258043008e 0x11c17c81dd03da 0x776362804b0086 0x103c37b85f50f99)))) (q (q (q (w 0xf421f0c6a70812 0xeb42a182c707de 0x253c1e743ef875e 0xfbe1ca83ee8beb) (w 0xc1a434c43908d1 0x24c16043078142 0x21de44b89c908da 0x1b1243fc0c31581)) (q (w 0x144082888783de 0x2424335887f07de 0xb1c19d834105b6 0xfbe04b86eb075a) (w 0x2ab2245c1990915 0x210c37a843b07de 0x4bc443808a87df 0xb843358027005a))) (q (q (w 0xc2c1b582c71212 0xebc2b7855f05ca 0x1bac04b8395058e 0x9e42186f507de) (w 0x165e22f81210b2d 0x88c11381fb1351 0x165c20f89ff0f96 0x9e01383ac83f7)) (q (w 0x19aa443c7850b99 0xc2c02b836b1356 0x157c16382e5061e 0xe5401383af075a) (w 0xfbc42186f5012e 0xeb416d887e804f 0xebc1f78543079e 0x1652013c395004e))))))) (q (q (q (q (q (q (w 0x1bbc40f84eb08e6 0x2b42c087cb0c6e 0xf3c31789ff0ca6 0x107420f893903f6) (w 0x1b8c4058597033a 0xe541cf83b70de2 0xc1c0ee82ac83f7 0x1bd4013840f0d0e)) (q (w 0x7ec3f742ad9086 0x2a4414541fb855a 0x16442e787c1037a 0xc1a156c6310c4a) (w 0x165c207868703ba 0x16141e783d1083a 0xe5437881fb0dc2 0x1bd4375832d004e))) (q (q (w 0x21418341dd9086 0xec409086ef0d0e 0xe542c881dd120e 0x29a2042c6eb004e) (w 0xc1c00481290086 0x212c0824009804e 0x4441e86c503de 0x2434380a70242)) (q (w 0xcec1a089090cd6 0x15ac1d58999058e 0x1a9c37580850dee 0x210c37a8097072a) (w 0x292a004c31b004e 0x1a9c01880a70022 0xeaa018c0e50636 0x2401380310f86)))) (q (q (q (w 0x4e456c4031872a 0x2601886870012 0x1382018c0c3060d 0x240558add06f6) (w 0x4840188686810b 0x41620785968063 0x21437580310199 0x2601380090156)) (q (w 0x277c17c87ff11bd 0xc1c55680c3079a 0xc60048027072a 0x18ca042c01114d9) (w 0x103402a81dd8ff2 0x1bc437188df068e 0x2541fc41fb8242 0x161437081fb0756))) (q (q (w 0xf341e785430a9a 0xffc00483950d4e 0x48406680ab01a6 0x9c01880850d0e) (w 0x237a018c009155a 0xc4204ac431086e 0x47c02b80cb1266 0x11941b583810cd6)) (q (w 0x25442186f5012e 0x7ee00480310dd6 0xc2c17280c30799 0xeac1638b0906d6) (w 0x1a1c18389c70a86 0xc4375809503f6 0x1bd404b80270012 0x44a004c3951086))))) (q (q (q (q (w 0x1bc463804f0822 0x462013c1290186 0x19c444d80730532 0x1a9c1ea8543120a) (w 0xc1c09483950012 0x7ac08380808063 0xc443f806101e2 0x1a9c01383070252)) (q (w 0x144484866b004f 0x1b1418582e50626 0x1bd404b83d70dd6 0x772027c00907b2) (w 0xffc066840d12b2 0x1b8402786870242 0xc2c02a82e50136 0xe5437886e30626))) (q (q (w 0x1bac1ec86f5012e 0x612027c00907ae 0x2a9a04ac4cb02e6 0x1b1449d80550ff2) (w 0x33420680d308c2 0x1bac37886e30242 0x9a083c00907ae 0x237c03a808306b6)) (q (w 0x19ac094805115be 0x776083868700ae 0x35c33082f9004d 0x4a402880750226) (w 0x15c335806110fe 0x24142a283f883f7 0x7740fd88df01b6 0x1a1c02782c7072a)))) (q (q (q (w 0x2aec089404f820e 0x9c061806f05f2 0x19ac094804f060e 0x41c343805100ae) (w 0x1943cf8660809f 0x46406b87a9118e 0x1ffc46f80750226 0x19ac1ea81eb0a9a)) (q (w 0x47409280ab05ca 0x13c06980cf0622 0x1bd404b83950d4e 0x241eb86eb07b2) (w 0x13e36281070d0e 0x25143d480651225 0xf24089811901b2 0x20a083c0750252))) (q (q (w 0x21fc067806100a2 0x1eb2041c1290156 0x18401281dd92a6 0x35c06c82f90cc2) (w 0x41c041811307aa 0x241ca86a700ea 0x20c08941078252 0x19456f40838252)) (q (w 0x1bc0398307032a 0x36c3ff85a50106 0x1a9c094810711be 0xdcc335836b072a) (w 0x241eb86eb009e 0xbfc01580948107 0x22403780750cc2 0x26c09781ef0116)))))) (q (q (q (q (q (w 0x17943fc808d0dc2 0x1b1401b805100aa 0xffc06680d30c66 0x1b8c04186870242) (w 0xdbc1b583950de2 0x13c1b9866b06da 0xae00483d70dd6 0x2aea027c1250f31)) (q (w 0x20e08c811500ea 0x1ea4032827901f1 0x47409086870106 0x24ec47b40838d4e) (w 0x1cc1bf8086812b 0x3e406c889b0fee 0x1a9c068811d01e2 0x37c069410780ce))) (q (q (w 0x1bc4371893b03f7 0xcb400483d70dd6 0x37c47b43c98056 0x34c37886e30792) (w 0x241eb86eb0242 0x3340568aa68793 0x1bac09086c50792 0xd121e4c00907ae)) (q (w 0x1bdc2c885b309ce 0x198416d89050ad6 0x3c407c80d704ae 0xbec18380670252) (w 0xb6e01583c90d0e 0x44c06c81d70d89 0x11c02181290102 0x1a9c1e382db05fe)))) (q (q (q (w 0x1a1c033831b0012 0x21a0ebc02b0792 0x44c06c837f03ba 0x19c35380c300de) (w 0x9c36241dd8252 0xc4055810700a2 0xf2434381dd060e 0x26f2013c1d70056)) (q (w 0x9c335802b824a 0x9e00483d70dd6 0x1f943c783e11451 0x1bc437182850526) (w 0x41e4a9889a8063 0x1a9c183806701ee 0x60c3c840f7825e 0xf8437b8893047e))) (q (q (w 0x75e09781f1081e 0x3de07b806f010d 0x75c0eec68700ce 0x2a6a0ebc1f1025e) (w 0x1f3429785bb0392 0x7720e4c56b09ea 0xc40e486f7020a 0x1bc40eb81f1025e)) (q (w 0x251c335839f0d4e 0xcb41ec841d078a 0xdb41b58027155a 0xc600483d70dd6) (w 0x48437b8a330d0d 0x1bc4018845f0b2e 0x107400483d70dd6 0x3da018c027155a))))) (q (q (q (q (w 0x3de033837f03e2 0x7643fb889b107d 0x48407b8686820b 0x2ab40188461023a) (w 0x9c20e89470cd6 0x2600483d70dd6 0x1984040805b0d89 0x3c444d80d700e6)) (q (w 0x9e18386a701f2 0x2437c83d710d1 0x1a9c08280268063 0x1bac00486f900ee) (w 0x20a013c11d0062 0x9c033806110fe 0x1bac03b8307089a 0x2437c811d0062))) (q (q (w 0x49433581210d0e 0x9e08e80310dd6 0x4ec335836b0f2d 0x10e4269846908ca) (w 0x2437c857d07ae 0x1ee2018c9ef012e 0x20e00486f90afa 0x168446f829d13b9)) (q (w 0x20e04180090df2 0x124038c0710d89 0xf5402680708093 0x15f41ca89c70092) (w 0x78a024c0090df2 0x1a9c362892d09f2 0xbfc00486f90afa 0x20c0248a010636)))) (q (q (q (w 0x1be4013857d072a 0x113401886eb0012 0xc600480278df2 0x175c50781cd0fe9) (w 0x21dc23a40498b36 0x1361ca83d91336 0x1882024c56b0091 0xb7a038c477098e)) (q (w 0x1b92041c02d0682 0x6840e140978692 0x7c3e840f78496 0x11408841a181a6) (w 0x70e10180d9045a 0x12820e4c84f019d 0xd842ee41cd8936 0x14fc10941dd9022))) (q (q (w 0xfc38941e3874a 0x50c48b42038e5a 0x92e28f8464845b 0x123a149c57112fd) (w 0x2bc36642db85ba 0x15bc16d43078d9e 0xd16166880285b7 0xd261c4840107e1)) (q (w 0x16d41e2c2430831 0xef40da85370b62 0xf2605a8a0d14d6 0xdda1f0c2390d99) (w 0x265c3d543778276 0xe0409b43ef8d4a 0xfc62be8884826f 0xfe611187190449)))))))))) (q (q (q (q (q (w 0xcc44058333066d 0x10060de87c0866f 0x36408b44198f1e 0x12862b189c088eb) (w 0x284a270c04b0b71 0x159451344f98736 0x6962b481a48a3f 0x25ba10bc565042d)) (q (w 0x15fc11945958982 0x165e2a687b48467 0x81a2dcc58112a1 0x135c1e24207852a) (w 0x177626c891e878b 0x20ca2f2c54d1601 0xb341d046218252 0x18962b38a7e8743))) (q (q (w 0x582082c1350209 0x229418041618146 0xab647f82ac8603 0x11aa31bc4bf0eed) (w 0x1eea338c4531552 0x70629684b10382 0x1a5a219c5a10865 0x109c27646a5897e)) (q (w 0x109e528865d0632 0x97c540819b0ff5 0x164c1f385b48dcb 0x1c661b7874e8b27) (w 0x15402983270bdd 0x90c111432781a6 0x19407a4245848a 0x17be14c87a91136)))) (q (q (q (w 0x1cb62be8439138d 0x1cea3a7c4cd139d 0x2a4a3cbc387007e 0x1e7e1ed8799825a) (w 0x1f023d6c34f0fc1 0x181a3dac34d0696 0x7b43b284b909de 0x73c36e460792f6)) (q (w 0x6d40de84a6839f 0xc4416b830e8f73 0x1f0e21a846885af 0x157a3f0c0ab15b9) (w 0x8ec42140ff81fe 0x127e24f87c48feb 0x1e1a3e2c8a90e29 0x1b72401c84d015e))) (q (q (w 0x111c2eb4833846a 0x11c0e8483d8b42 0x5e626181790966 0xe8c1c4838b14ad) (w 0x12ec47a483f874e 0x21de09087d890d3 0x6ae0d5834309fd 0x1d3a1a1c4230831)) (q (w 0x152407f44ff8aca 0x1d3e20a882281ff 0x16d2442c36d08c1 0xf162c8880b078a) (w 0x119a44bc56f1301 0x2a442ee44678702 0x6b2452c9e90fde 0x13cc55881570106))))) (q (q (q (q (w 0x117419985b0916f 0x1eb43f843338816 0x2ae40c786e0918f 0x1f4c0738348919b) (w 0x11741a68289078a 0xccc0af87c10f1e 0x67437186f108be 0x16441da84071016)) (q (w 0x27fa073cab90dc2 0x67437186f10be6 0x16441da84071016 0x109420f8ab90dc2) (w 0xe8c37340e781ce 0x88c01d883e8693 0x1bc41a4853f0442 0x1bac00489e90dce))) (q (q (w 0x29921a4cab90dc2 0xdac231845d083a 0x1bb41e984cf13c6 0x54a1a6c6c50dd6) (w 0xd141d082d50336 0xa1c14286f1069a 0x39c55c86e10512 0x13041a641538dd6)) (q (w 0xd2414280e702a6 0x1bd400486e70dd6 0xde455f40e79086 0x1a1c4da86f682a7) (w 0x39c37384070812 0x206a16ac0090dd6 0x101c37b84e709de 0x1bac07386e705aa)))) (q (q (q (w 0x252445040e78012 0x1bbc26588cc85ab 0x1b843c782d50d8a 0x108c07d86f71572) (w 0x1bd437580e70dd2 0x233458942d59086 0x39c37482d50972 0x39e42186f50dd6)) (q (w 0x1a1a16ac4570f29 0x1e5437043499556 0x4841e4434d9572 0x1bac378834d08b2) (w 0x3ec37b8ab90dc2 0xd3642186f5076e 0x118c20e81210691 0x1b14353834d08ba))) (q (q (w 0xd3637580e70df2 0x2aac0a981d711bd 0x1a9c092866b1372 0x1b143758ab91086) (w 0x33407386f90462 0x101c20786e70d0e 0x2ae437080b5069a 0x1bd41db80fb0dee)) (w 0xa9c6eb1086 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25994340335139282386731012),(4,968391029953650740),(5,139103724535895),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,7674638256168252850309),(19,968391029953642548),(20,61662153550824910076723344),(21,794641),(24,118211795648564),(30,468430992672219143),(31,139102516093015),(34,113260906021007),(36,9408979023552426188962),(38,1121518367436087458),(39,6509740049),(52,16980385975),(53,4685932413567103328260),(56,1139537714687090857),(59,77076953911106461466263585),(61,68010268689580802167799958),(65,14228693133),(66,98966516703367),(72,56080931938357),(74,980486898419940576772554489885),(75,468430991934496847),(76,42208100642531451327920473807355355291),(77,999917328870719671),(78,118209647976595),(82,1139536064345866327),(87,8120885333),(91,140203236565158),(93,117110270566547),(95,1499188),(96,100616589467780),(106,574473998380395573308752715798),(110,1103503969194827933),(111,218257487446025),(112,139102583947432),(115,123157382946868),(123,105016045478050),(125,1139528365549494324),(126,1139534415481471191),(127,74357977846845786507894990),(128,1148557009710719138),(130,797226205023707276),(131,62871116218891690396754060),(145,68725986533393),(152,609133602644441471966393925640),(155,123709957578897),(158,32040223829836485148057604),(159,1324114368627269638),(160,218259904036963),(163,1148557007630540963),(164,1099005867796832419),(169,123157382619188),(170,1315106069726666756),(175,69825297080375),(176,604183655802143359661023428765),(179,17614360195764928077432756408097587204),(180,32038674285319895036256262),(181,222855202075917003446466691076),(182,9335034403677772824780),(188,71939609694261269792940167),(189,819750800968704134),(190,9187519006128649609381),(192,8597119579990615269518),(196,1806001728584532012),(199,8560329651540653170743),(202,102266259734690),(207,604186074354943536044875063464),(208,30240126795781),(209,959370085461631123),(210,9335092958717722132648),(211,98967322140813),(212,9335065933273679994964),(213,138554371768461),(216,468430989786751023),(217,495453140528414807),(219,30239925592079),(221,16980418748),(224,4990062093292194452270971035762856),(225,4989982851225372839189438702731408),(228,11275468822),(229,67102983767830900373586054),(230,311992023466418580665611681858),(231,756672915240050772),(234,1144040757646008425),(238,77078245480472634096861318),(241,46733808017444),(249,8560329651539981877303),(251,1315106070867517444),(252,3557064723),(253,218257487560722),(254,1148553159809187997),(255,11073413173),(256,1116994974048518160),(257,558512880086581315),(258,468427692728123400),(259,999917327058444442),(260,5071211541165059883753948109504658),(263,563000534983155748),(267,139104932896936),(268,76775497444674020832575662),(276,74356280566225577106915463),(278,139103724937379),(280,140202431127709),(281,1148545463831945378),(290,33539064520726),(291,441397847553171511),(293,1076490618170753240),(296,110016824845891427021455428),(297,1315106070330753028),(298,9224227824150620029085),(308,103915996954786),(310,74357719601440902302318798),(311,1139510223205400738),(312,139099899183261),(317,2072749),(319,57181383213061),(326,4649056922774018555943),(328,140200551743650),(329,1044961022799421613),(333,13503588675189469765710),(335,140204712845519),(336,9408961008055076266199),(337,486445941273698389),(339,17114579119),(342,2576175533086661015109635825705014),(344,9335079445721628975284),(346,80273342496835),(347,855787295776981152),(349,32039670540121858879045636),(351,887298196832829572),(352,896305396087570564),(353,950348591616016516),(354,124804368744580),(357,3837377684776531107872),(360,57181383073797),(361,68726255427661),(362,436901396899094583),(363,97926828761958441661038596),(365,71335183677961896652873934),(366,1031444175731146949),(367,116561924366468),(368,125358017388676),(369,125358554259588),(374,486445941139456085),(377,123616465476733269268643844),(378,98531291680774055686422596),(382,140204444541154),(383,126457663250566),(384,77077507516135193789915270),(386,5839167510),(387,117661972627577),(396,15053020595190753755202),(398,923326993851793540),(400,572013784035156023),(401,932334193106534532),(402,116557896908809),(403,224854557515808),(404,986377388634980484),(405,119860593524899),(408,57180846399558),(409,563017030140936269),(411,572025879132741702),(414,9003056068993060839629),(417,572025878663061551),(418,486445941139406933),(420,77077212165542189459734556),(425,38387453479846891496267846),(427,16980590773),(428,10810269458237556883522),(430,123709555335328),(435,1144052860663316666),(443,1013428677844263057),(446,16711942240),(451,16979255381),(455,631418939911468078903471824948),(457,1648386740299874350),(462,139102583545977),(464,468429892758446116),(468,614092616688596180594318803094),(470,118761551593620),(472,572024229798355023),(474,563017030140862524),(477,51133398310982),(479,58829375463477),(481,7674638254518985408648),(482,38388006873148707509223452),(486,999917878962077846),(496,14228562004),(501,441403896880578610),(502,14757823148216879308818),(503,906210194384796718875747663942),(504,1148541614467752086),(505,127008962699471),(506,628941247698974383220416757902),(508,10847144912743133528070),(511,572010485097168925),(512,572025878461538351),(518,53331481591837),(520,783720904035377307),(524,69827377741871),(525,2515281262251981731506388558430236),(528,876598),(531,1010197459362812227416389943362),(534,17046683702),(535,311992929939422362203222278210),(537,140203236532443),(542,140202833731774),(552,50583239622709),(563,1013431976445870225),(566,1121518367436087446),(567,31435871780660139377737737),(570,8191210155471317213326),(572,15436906723),(574,37782953708079925550268453),(575,454917993894920229),(581,3984965149812410785837),(582,1139544861714456744),(585,1062977070777794724),(588,30225580658762184805892100),(591,38387195225429858958237718),(592,139104932913368),(596,5172635970095348083144870864814295),(597,140203706269886),(598,572010484829044791),(601,1071984270166769830),(603,1062963875161890992),(617,9076811516241478590662),(618,262463237744594295481530769412),(623,55531041947701),(624,126458401448087),(625,69825901322327),(626,32947139744644019507281964),(629,1639370194458083372),(630,13503588686185123004494),(636,9076811514592278274183),(638,1035947775090065607),(639,136904567431383),(643,1139538264443338925),(644,8560320698775009263749),(648,53332018872397),(651,9408884439714182652111),(652,1148544913942167758),(654,1144045712428351662),(655,1121522216464916676),(657,1076475222658875552),(675,1071984270166614182),(679,563003285440143392),(680,387345855864545312),(685,70126220933327874010955926),(686,139102583586937),(687,1103503968993730758),(710,58830852235349),(713,68725852823612),(714,544991085953859592),(715,9335183031808640229538),(716,73752998423698609201070285),(723,136904768676053),(725,108312969494662),(726,68727731888181),(732,8523395679932774629508),(734,140204712960188),(736,16980476092),(738,4026982453),(740,4685941425714160517175),(741,4686022491057880162372),(748,1148475086497046583),(749,1148557008301646014),(750,4095636594410358423596),(751,1751936540138848260),(752,8191210140627708854419),(753,1769950938648330244),(754,76473819401112416920371362),(755,12684025909),(756,1751958533056086060),(757,1823994134176776196),(758,3318039),(759,7047385907268150313105),(760,486445941139333188),(762,609131789255712075312540549152),(763,65894242622850078675615876),(764,3318049),(766,3252517),(768,3186983),(770,1026906485068472348),(771,1139537163857109097),(772,3350823),(773,1769972931565568044),(774,2150173130585465956269840052797468),(775,1783483730447679532),(776,14499618272979467206722),(777,1819512527466643500),(778,1842030525603495980),(781,3350845),(782,3187007),(784,67102135271651103778979985),(785,103365905481791),(786,9335174022963004088477),(787,3350847),(788,80273342496875),(789,3318085),(791,14794766178158820032578),(792,14942340130748496445506),(793,14610298737421724516418),(794,14647120165776485146642),(795,1135033558257049705),(796,92368775725188),(797,3318111),(798,1026900988382969956),(799,954843394345042004),(801,17114603665),(802,136349106503689),(803,1134987379439861884),(804,1143994578694602878),(805,963850593599782998),(806,819735405523927094),(808,1643850149081956356),(813,1035908187637710950),(815,1008886589873487968),(816,810728206269186100),(817,657604719426961424),(819,14362796118),(823,1491011),(824,123709957996572),(829,140203236565127),(833,89620667441185),(837,1062977070777794597),(838,8449590689239293116622),(848,968391031027835037),(850,1035913684323213340),(852,544996034964398118),(854,77077507502623843809411206),(855,1117012568181407864),(859,125355265302633),(861,8560329707622524969126),(862,70126220951341721758015622),(869,1071984270032773325),(876,66527634972742),(882,572025875844210733),(889,68726725271643),(893,609136020754362200886062203014),(894,9076843046387410395302),(901,68726724976693),(906,38387158331941711203450884),(908,53332018831392),(909,1117016417612955768),(910,1144039658134380649),(911,83016819294246),(912,1026920778719633462),(913,1026937271394050132),(914,68725987065885),(915,123709958062287),(917,1116972980930379896),(918,9408852906269715611783),(919,1026919679208005684),(921,1135032458745421929),(924,131400163344446),(927,139104059056181),(935,68726255427613),(942,32040297616812779986280454),(946,126459139006569),(948,67102983902946036691419280),(953,9408307908583805730871),(958,4161200147),(960,70126220757662195010773079),(962,468430992672546863),(966,1013429776953213096),(967,69827377741886),(968,1139538262832316561),(969,53332488609824),(970,5838921760),(971,1139537157682937943),(972,123709555400861),(973,14228578388),(974,1013432525396541492),(975,136904298913949),(976,34088551882774),(977,140204712829133),(978,1843407),(979,138549270642784),(980,12819202210),(981,495453140528439366),(982,69827377619015),(983,136350247354464),(984,1103486374928408733),(985,262472306053458114634320543810),(986,69827377635407),(987,1121531562716569813),(988,468430990793498671),(989,609138438975003871658447847592),(990,68725986926624),(991,1139538264443338948),(992,69827377872990),(993,123709756735648),(994,4685896380920384110596),(995,125358352932996),(996,1112493574183149725),(997,69827377872958),(998,139104596902050),(999,1946337297),(1000,3691421732),(1001,262470492037476332793191841836),(1002,15101313169),(1003,59380540940373),(1004,3911124121526622322720),(1005,609133602681357510002217107588),(1006,16980222140),(1007,53332018757661),(1008,1319063),(1009,16980082797),(1010,69825498669118),(1011,1139534415481462938),(1012,46733808074805),(1013,139102516428957),(1014,563017030140600349),(1015,69827377725500),(1016,274854729019115366590001463342),(1017,34088551882790),(1018,2039860),(1019,102266460979345),(1020,1787965339640979460),(1021,32989040255012),(1022,572010484829143110),(1023,1126021967331868829),(1024,5838921736),(1025,138546787311701),(1026,130300651741276),(1027,75566866777478066511241399),(1028,74357940935341591244529847),(1029,69827377856604),(1030,53332018872349),(1031,105007051874342),(1032,117661570228358),(1033,122609909424262),(1034,16711598134),(1035,16711860310),(1036,104465417109565),(1038,30240126844950),(1039,314470321470415540720478142508),(1040,16711843924),(1041,6778749013),(1042,114905475416096),(1043,68726255525973),(1044,9187541525778134745284),(1045,17047691390),(1046,50583239565348),(1047,15100870817),(1048,9298230997419579277484),(1049,16912932988),(1050,1026919676791791668),(1051,1071984268623085677),(1052,1026920776303419446),(1053,563017029805252677),(1054,140204243116222),(1055,477432143741042694),(1056,68725986992196),(1057,16711581748),(1058,65894058146370255682830456),(1059,68726725247061),(1060,140204511600855),(1061,1122336),(1062,16913473660),(1063,11275468809),(1064,1139528367697477686),(1065,139102919516317),(1066,17047003262),(1067,67103315912816914985099409),(1068,436900846605959197),(1069,53332622934045),(1070,9334520931189321662517),(1071,105009199374389),(1072,68725987008597),(1073,14227767350),(1074,6494042131851214160008),(1075,436900845532217353),(1076,544994935452770372),(1077,53332421550148),(1078,1139534415480692820),(1079,15033172022),(1080,62870636653085369849487502),(1081,68725651243059),(1082,68725651243061),(1083,32040113302515872980107293),(1084,68723033915421),(1085,68723168157725),(1086,999899733328838798),(1087,968372886065676340),(1088,1144031964371361887),(1089,986391683225854100),(1090,53332622827552),(1091,38387896273771601955930159),(1092,563003285440167968),(1093,218257487749152),(1094,68725315903517),(1095,130857454641328),(1096,1121523316177797284),(1097,936844940499099784),(1098,122106193731488467680346156),(1099,1062976521022120100),(1100,1013413280788676748),(1101,103915527094429),(1102,140204511600823),(1103,17114833111),(1104,468430992404308006),(1105,8781695141208258961583),(1106,2576175538225038555907869116842028),(1107,8781505959783715618961),(1108,56631157776406),(1109,846779545021554836),(1110,56630687973398),(1111,73753035317191151377784965),(1112,9335065929974206136480),(1113,127558852305022),(1114,8191340761509778399382),(1115,8449563652245882773673),(1116,130855843790957),(1117,495453140528439334),(1118,17114300561),(1119,77078171589914098054824056),(1120,140203236139170),(1121,139100905914530),(1122,1139533859148005463),(1123,21104030009140724960266295978515513390),(1124,1139534415213011140),(1125,1035953269560516713),(1127,1117015317564457080),(1128,62870636635070971340005509),(1129,140200350449824),(1130,53199119357155448965939336),(1131,68725181423645),(1132,1139536614974103716),(1133,17046528094),(1134,8389484636),(1135,981897982156111924),(1136,68725651243067),(1137,1117010915222388856),(1138,140200350449821),(1139,37480722203628425615786028),(1140,140204712902839),(1141,140204511797463),(1142,544994935452770340),(1143,3837386691975785865248),(1144,1135029716073300092),(1145,1148545463832150192),(1146,486445941273698372),(1147,980486898419940586668159139869),(1148,468429892825489444),(1149,7305658333200229924999),(1150,55528894382085),(1151,8523702366),(1152,3837377684776262672452),(1153,140203236507838),(1155,572024229395554336),(1156,57181114761233),(1157,139103590293666),(1158,9298285048310816292988),(1159,10469425180),(1160,58830852235332),(1161,932341890627543180),(1162,127008023109777),(1163,139103724937380),(1164,73753035317191154599231637),(1165,269902968788186869195566759980),(1166,269902968788186869195566759997),(1168,76471494859125663271723153),(1169,1044962122311065775),(1170,981902380337037398),(1171,9076798001594171441302),(1172,76473561164678446676459677),(1173,74961370777932934717407352),(1174,1148553159809269922),(1175,1148557009174143191),(1176,12752224401),(1178,463904850171019311),(1179,1062977070777933987),(1180,122408425186410819356295234),(1181,119688342092277903713206338),(1182,1004420928631717972),(1183,9187514495383337353363),(1184,9076798003793396162710),(1185,563003286044188704),(1186,12483698850),(1187,6510329873),(1189,9297978721614351212598),(1190,68726725247067),(1193,936844940499099788),(1194,88859885128367218314625047),(1195,6493974569610130817159),(1196,468427692862636064),(1197,563007134804754509),(1198,130307430326404),(1199,468430992672677956),(1200,468430992605569092),(1201,3837386691972967055367),(1202,17614360195764928077450771906454241284),(1203,139103590449315),(1204,2150170653798176453410861072367660),(1205,131407076188294),(1206,16980590821),(1208,1067410293070250052),(1209,7010550965915685666961),(1210,1134999471584419925),(1211,74357424381469331744276614),(1212,6174711827),(1213,126455112474729),(1214,139100905865244),(1217,140204712829085),(1218,262471701406067351385574752260),(1219,6778691666),(1220,126457864577158),(1221,6376087637),(1222,5839020087),(1223,105011884302446),(1224,131404458352765),(1225,696387),(1226,1499299),(1228,1098997070630109317),(1229,1121515068766961797),(1230,51682885623830),(1231,6509797398),(1232,1335350),(1233,67074706038837),(1234,140202632265903),(1235,855780696961490994),(1237,1013431976446263441),(1238,123709957603473),(1239,140204511650014),(1240,5839020054),(1242,16980476061),(1243,139104999874717),(1244,2089167),(1245,1335416),(1246,262161),(1247,1736771),(1248,136905574113496),(1249,140201759989950),(1250,123709957996701),(1253,8560050449808729710601),(1254,9076838537839242788999),(1256,1139538264443338916),(1257,123709958062237),(1258,139103723774005),(1260,139104127328388),(1263,1130525566757953671),(1264,17114603728),(1266,114905944997896),(1267,6174711885),(1268,69825498677327),(1269,62871706577752443885592712),(1270,7563957791726800871560),(1272,74961665957369359715844246),(1273,423386197419933718),(1274,981901280825409620),(1275,47834460635158),(1276,1148544913472037026),(1277,71939646596776407676010630),(1278,1148545463832068262),(1279,2576128490155799620174094440783916),(1281,6912925715),(1282,119990425964225068932710406),(1283,3910993502292410744876),(1284,3837359668177857462295),(1285,140202833576112),(1288,572025878662783005),(1290,9335097462319832539309),(1291,16643981366),(1292,15101264017),(1293,9372080965826292457557),(1294,572025879535558743),(1295,89618654216292),(1296,1946296328),(1297,140199544987709),(1298,77077581316607441821253789),(1301,9372008966515296960686),(1302,116561924366501),(1303,1139538264174731440),(1304,1139534415213011092),(1305,16980222109),(1306,33539064520742),(1307,56631157776435),(1308,180229),(1309,38085074302354262623354902),(1310,123709957972128),(1311,1139534415213011077),(1312,9076811514592278274198),(1313,1040455223477985427),(1314,139104127279266),(1315,4027015221),(1316,8449613206687674122437),(1318,572025878663061566),(1319,1008926177124515936),(1321,104466222391441),(1322,572013781216305199),(1323,32039855016569794759639046),(1324,47832917008437),(1325,563009883046584356),(1326,9076870067985376362662),(1327,9076870068535266394247),(1328,68723436609589),(1329,1031438677635891369),(1331,1148555359906750654),(1332,7674566190327542120583),(1333,51682885427238),(1335,5838921745),(1336,1013429776953229480),(1337,2150170653798360943369593620054020),(1338,572013783833829438),(1339,846764701413228677),(1340,57179973910545),(1341,37480611392548597035008028),(1342,604180029024783594414740267140),(1344,69827377856572),(1345,1148557008771539106),(1346,21104030009139818081447655068085469228),(1347,139103590449205),(1348,126457663250575),(1350,1013429776953016372),(1351,119860593524904),(1352,69825297096763),(1353,123709555400864),(1354,140203236565190),(1355,7010555477212431384733),(1356,1099008066954502340),(1357,1130507972356915350),(1358,1148553159339425949),(1359,623991906020791993725806198941),(1360,10804756496),(1361,127557308907631),(1362,1148544911861424294),(1364,10805313564),(1367,1099004218327802025),(1369,9371648620262064889941),(1370,468430992873914404),(1371,8191340761509778399374),(1372,12282396724),(1374,123709957988512),(1377,609136625549358421578226147490),(1378,1139528915305349172),(1379,9408965512753544028359),(1380,1148539965199974562),(1382,180231),(1384,70126220757663846895992982),(1385,91812912316438),(1387,140204713124028),(1388,123709555318944),(1389,108307600080949),(1391,986376289861664908),(1393,37480611392548597034950684),(1394,37480611401557445557133340),(1395,1315106070464995332),(1396,468427692258238472),(1397,756690505815482423),(1398,125355600846953),(1399,117661570228367),(1401,846773498512949408),(1403,16711483446),(1404,75564874335436930402222237),(1407,76473265998790206036508834),(1409,1139548708260118696),(1412,1013428127954239645),(1413,116562259910788),(1415,1126021967331868859),(1416,14905446626656480772125),(1417,1035926878462746676),(1418,1035927977974374454),(1422,1044962121103048879),(1423,7859159740101682143365),(1424,53332152868893),(1425,104466222538912),(1426,237585),(1427,100065222246429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508504,get4 s2508504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b120ebc5e10cc1 0xd360a986e901ce 0x7ac468887f03ad 0xdac3358687053a) (w 0x474092812100ee 0x101c4a1844d08ba 0xc4373834d0dee 0x39c37c86c50dd6)) (q (w 0x1a1a03bc1530dd2 0x1bac353812103fa 0x1be40a986e90afa 0x75e03b841d01ce) (w 0x22241a588770691 0x1bdc20381d70a9e 0x1a9c018834d0dce 0x1be436286eb0de2))) (q (q (w 0x10740a986e901ce 0x132c479403180ee 0x2c4c1c7407783da 0x2ae437088430dea) (w 0x168442440e78dde 0x8fa0a9c031151a 0x39c2198a8d00ee 0x9c37488430062)) (q (w 0x11aa013c6f91572 0x10e40a980778266 0x9c37380af0dd2 0x210c37a80310df2) (w 0x10ec03b8030804f 0xe3446340778062 0x1f044548419065a 0x10743ce83bd0782)))) (q (q (q (w 0x2d437b813308d6 0x1bc403b86e901f6 0x2ae437080310dc6 0x1de42186f5004e) (w 0x20d2073c79d0061 0x1bd40d4859d12da 0x33a07dc0311086 0xb2416786330ff2)) (q (w 0x1b8402b86e30de2 0x200437441539572 0x1eb40a986e70012 0xc4c18880fb0dee) (w 0x19ac1f2805701ce 0xdac1c0837b151a 0x2ae4370803100ee 0xdec5314009804e))) (q (q (w 0x1b140f6879d004f 0x210c37a80310e5e 0x29bc33540778012 0x1ba4099846b0702) (w 0xc403b8ab90dc2 0x16945578ac281cf 0x1a1a07dc4770a8a 0x19ac02b87ff1442)) (q (w 0x1dc099846b0702 0xfcc46f80fb0736 0x160401881ed004e 0x2c4c39786c501ce) (w 0x2425c88430dea 0x2c456640098d4e 0xc615d83a4804f 0x240a03bc3651511))))) (q (q (q (q (w 0x39e54a867b1026 0x142c23b84c30f75 0x9a400440fb8af6 0x1a42f3870082a7) (w 0x1acc52285c08353 0x1b3c0d481ed0566 0x75e11c80088353 0x20ea11cc2770011)) (q (w 0x17140044335866a 0x95c35982690693 0xd361b28aee8697 0xa4e23b84c30525) (w 0x1d0a1c7c50f114d 0x41443243c98812 0x25cc44d41059136 0x246a075c12901d6))) (q (q (w 0xf4e3c785cd06aa 0x22fa2f0c2991135 0x200c3a145f38892 0x151457c46618ea6) (w 0x13cc515454b8a96 0x19ae15587a90532 0x67a33dc2af153d 0x169c36745218a42)) (q (w 0x4ac34846878d9a 0x1b1621a87fe8d4f 0x1b943c7833313fd 0x6c40df46e18b22) (w 0xa240db850502ca 0x6de0d087f88363 0x2b8a0dfc25b11c1 0x8941118245036a)))) (q (q (q (w 0x8940da81668dc7 0x29ca0b3c1f50f42 0xe24010832f0162 0x33423180d30716) (w 0x102440687df10b2 0x103c43942258242 0x1d12197c87904c2 0x1a2a373c755015e)) (q (w 0x1ba6273868b858e 0x24c20e1c7c90385 0x242c29946eb84fa 0x852376c4c309de) (w 0x97c54086ef8336 0x251444d88aa8de3 0x1a3a0edc12b03b6 0x1d2a37ac407081e))) (q (q (w 0x102c54246f78f2e 0x1c42cb896c8df3 0x165e19d853280e3 0x20a40cf803305be) (w 0x8dc40a419f8aca 0x17c441c83a48e5f 0x299a2f8c7051072 0x1e5e17e850b0aaa)) (q (w 0x1e761c388611005 0x2612096c12d022d 0xb3436647ff933a 0x17de00785f69003) (w 0x17da406c59d02d9 0x2c40b45f7802a 0x85a005c7f50416 0x2082038c22d00e2)))))) (q (q (q (q (q (w 0x208a116c00b07b2 0x206e36988138812 0x213c334812501a5 0x28cc54789151043) (w 0x2c40d868510a6 0x1b4411e822d00e2 0x128400583db047a 0x1c60998a928017)) (q (w 0x1cba116c445149d 0x2c42687f510f6 0x206e005884c8943 0x20a64ff87f90f41) (w 0x20d62b383d91381 0x20ee36688011081 0x8f441a881b0da6 0x34c02b8aa09087))) (q (q (w 0x67c2484849823a 0x11dc2b287f50416 0x101c4158805098a 0x206c17e823d0d9a) (w 0x67e4218477106a 0x8f4368879f0d09 0x67e40b84a1033e 0x67c39784c9031d)) (q (w 0x20440be889085fb 0x143404181ab00de 0x14c4299808b0112 0x1b3419281ef0702) (w 0x1edc0cf83b70016 0x47418280510aee 0x1cbc05a80cf019a 0x20ac17e837d033e)))) (q (q (q (w 0x217c3cb400b8992 0x67c005872f0fea 0x175c25484aa8017 0x5f621c83db0aea) (w 0x15142af8ac701fd 0x213c57440ff8872 0x1114587419f8cd2 0x267c36841ab8736)) (q (w 0xa740fe817d0d0a 0x5f62bc86a3089a 0x1b540be88a90d9d 0x2217ec41d0016) (w 0x165c28f437d84ea 0x24b4547894509e6 0xa7441e85550b46 0x1a8c475844d1372))) (q (q (w 0x1a1c41386d30aea 0x3fc15044a1876e 0x3fe2ba800b07b6 0x15d4351810115ad) (w 0xa8425086dc8543 0x1b3207fc0ff0da2 0x1b3c17580b513ee 0xf0420e81fc8543)) (q (w 0x1b5417585750d46 0x2bac36780b50016 0x1b721edc6cf0da2 0xf7426682b110f2) (w 0x82c0fa82a10f6e 0xf6c2ba800b0daa 0xbf44e942b18fea 0x1a1415087b707ba))))) (q (q (q (q (w 0x1b5405a83db0562 0x2bdc36785750016 0x155c2c583ce8563 0x3fc0be80ab11d6) (w 0x3fe2ba82b1089a 0xaea0bec9870d99 0xc3c18982e906de 0x1b5c067817d0162)) (q (w 0x20040fa821302a2 0x1b720bec4bd0d9a 0x95c27385af0b82 0x12f426f83a70546) (w 0x19a409186848563 0x1a8c4a281f104d6 0x8ec3f6800884d7 0x1b4407f86df0b22))) (q (q (w 0x204c36642fd8d0a 0x266c53e897687b7 0x158c00583af010a 0x1b3c1ec83950af2) (w 0x1b3c312823b014a 0x21623d86dd014a 0x7c449889210f51 0x5f4109884f0296)) (q (w 0x8ec40a800903ea 0x2c36a86a3046e 0x2141ed868504fa 0x1b4a042c6dd0da2) (w 0x21636e8085042e 0x95c3358a531041 0x101c11d800910ea 0x1b4407f800b0d46)))) (q (q (q (w 0x296266808505fa 0x1b1c05283210d0d 0x1b5436984cd046e 0x1b4407f86df0016) (w 0x1a1c2808a1c814b 0x18e20bec5a91062 0x17d406180bd1336 0xe543348373024a)) (q (w 0x2f44cc8638842f 0x85c03981110186 0xc8436783950132 0x226c0be858b0b12) (w 0x1a8c13582a904f2 0x11ec23c86d50b52 0x159c1cf800b014a 0x8dc363823b0256))) (q (q (w 0xbf407f86df0da2 0x1343674099810a 0x1a8c142810f149a 0x13c334404d8dbe) (w 0x1b44055804d14a6 0x26404282fd01fe 0x494036807e809b 0x19a4427811106e6)) (q (w 0x25140f882ab01b2 0x1b609586a303a6 0x111449f83670411 0x15e41ca83d908da) (w 0xa141478a4d0d9e 0x264026806d0566 0x16a411b823b0256 0xbf436880ff0dbe))))))) (q (q (q (q (q (q (w 0x29423d8479010a 0x29441d85670016 0xc4a026c6d1010a 0xb34158406d909e) (w 0xe7c15084ff0da6 0x1b1c026800b0daa 0x1fe11d8009046e 0x1f0c56c835d151d)) (q (w 0x1b341ee80858266 0x1702026c04d00fe 0x1b7203fc40912fa 0x1b241124099913e) (w 0x48c33440a58dae 0x10744d282691262 0x21ec004829d0d46 0x13436d80a5039e))) (q (q (w 0x13436d81cf0e4a 0x22f2052c6cf014a 0xdcc564866904e6 0x1c942318009083a) (w 0x484351840f065e 0x26636f80a50132 0x2964c1889f01c1 0x1a14070c6a303f9)) (q (w 0x7c44f540ff8afa 0x113407f410f826a 0x95c13a834881ff 0x1b7c04c80fe8247) (w 0x9544a288d281ff 0xa9c2a685531136 0xa74351841d03fa 0x26434286df0256)))) (q (q (q (w 0x16dc28988b882fb 0x22f40f882571136 0x11741b583730cd2 0x29436e86a302fa) (w 0x29636f80990d0a 0x5f610e8275047d 0x22f40e9c9470cd1 0x264026868502fa)) (q (w 0x1b3c05282d50dbe 0x15fc070409981fe 0x23a436e840f0d0a 0x12e4119897a814b) (w 0x1b1c20e80a481c3 0x1b6c44f855c814b 0x743ff40ff809a 0x1b5c36480ab0182))) (q (q (w 0x21c1bf8a8e82fb 0x18840ec8073089e 0x1a8c13c889b01d6 0x8c409586c7052e) (w 0x1b342078685117a 0xff4205817d080e 0x1b1c05280ff0dba 0x1b3a052c0a503a6)) (q (w 0x103c34280a5153a 0x15fc35180ff0dba 0x1a8c54e40a58d8e 0x2fa0bec6c70afe) (w 0x3fe07f86dd065e 0x5f6363817d0d0a 0x1b3a07fc0ff0d8d 0x13436d81d3815e))))) (q (q (q (q (w 0x19c083417d82fa 0x4941b5866914a6 0x1074547845f08ba 0x4ac35181fd1372) (w 0x1a140be86cd0462 0x15fc14b80a501fe 0x26636f80990d8e 0x1b5423582eb13c9)) (q (w 0x4cc220829d1206 0x1b441eb86cf0dbe 0x39a052c099109e 0x38405b80fb038a) (w 0x292070c97b15da 0x1a8c1eb80e10c86 0x264368804d0db6 0x26436880850dbe))) (q (q (w 0x20f451e8a8e810b 0x15f4099829d1372 0x1b3405786cf0872 0x1b4402686db010a) (w 0x18e2042c6df0132 0x214c5474099817a 0x102403f868509ea 0x18644168264814b)) (q (w 0xcd448d862f0906 0x1f4a070c3a7033a 0x22041a183331522 0x171c36b86c90d9e) (w 0x16442d885b5033a 0x27fc15640e7810a 0x11fc10940fb8f1e 0x2207fc53d0a76)))) (q (q (q (w 0x26f2083c22f0422 0x28456f417d8242 0x1bc54786390752 0x244c045808106fe) (w 0x161442b806503d2 0x1fe404681290d8e 0x15406f884f0156 0x1a8c06980cd00a2)) (q (w 0x22042c3841d08a6 0x1b5c364893b0b8e 0x25ec1f98aec83b3 0x67c097887c83d3) (w 0x31404d82e506ca 0x17a104c3950896 0x4bc012c089004a 0x7c403b82f906b6))) (q (q (w 0x11141bf84fc80bf 0x12c09781190112 0x7c402f82ff0086 0x85e1728077033e) (w 0x22040578725039d 0x281211bc5c70d9e 0x48447b85cf1116 0x22406f89e48477)) (q (w 0xa54363812f0efa 0xd4021823b1276 0x85c02f828505fe 0x1a140908237081a) (w 0x1dc36a86d70d92 0xb94042819f03e2 0x262201ac04d0db6 0x19443880810086)))))) (q (q (q (q (q (w 0x2624012405f80ee 0x36c088402580ee 0x2241bf84fd0f52 0x17c01280430096) (w 0x67c0f88035026a 0x9617286a300ee 0xcdc1da891d1015 0x109420f8591080e)) (q (w 0x2062b4848c806b 0x1b4c26180350dba 0x85e04286d70d92 0xb341858455074d) (w 0xaec4c34217842e 0x14c1b6836f046f 0xb3413f85950616 0x29605289748477))) (q (q (w 0x1f044058501106d 0x11741b586ed0dba 0x8ec36984c3014a 0x1b3c17b81f1042e) (w 0x67c35186d7015e 0x1b6c1728085004a 0xf9416d40a5809a 0x1b4c48d84c308ee)) (q (w 0x85e27386d70d92 0x1f943e081bd1149 0x2c7c31c423b883e 0xcbc34280bb8176) (w 0x27fc363822f0012 0x4bc04286d70d92 0x1fcc05d86c684ab 0x2ee12b868504ca)))) (q (q (q (w 0x8bc36387f9044d 0x6e405d832f0012 0x9543e587f1030e 0x95c0cf812f05f6) (w 0x8ec18c861b0c66 0x9fc36486d70936 0x202c3f7819d042e 0x29436689e9066e)) (q (w 0xbdc01282e5010a 0x27a424d823b01ce 0x202c3f7819d004a 0x5dc11f40bb810a) (w 0x1cc15b81d104ee 0x64c14c850f00e7 0x1b742b581f10f9a 0x67c351812f0176))) (q (q (w 0x1b3402682e5004a 0xa6403940bb814a 0x143c0c981f1025e 0x1340cf86a30f9a) (w 0x9436686dd0ad6 0x2822039c0a505ca 0xd0c1e087f10f6a 0x1b243678881143a)) (q (w 0x13b2073c5c70dae 0xdb422a86110cae 0x2c7c0d1863882ef 0x18404c80ea8327) (w 0x1a8c0c981050bc2 0x5dc1888051026a 0xff434280e705f6 0xcc40398591081e))))) (q (q (q (q (w 0x67c05286cd0176 0x1b2404280250936 0x73a012c2e50dae 0x2c36d4073815e) (w 0x28c00440998daa 0x2961bd84648147 0x170412b82770691 0x2ee03486c709ea)) (q (w 0x2af418c811d064d 0x9c41f84130806 0xd1c36b86c90d0a 0x1b1c21b8375138a) (w 0x111454740e780d2 0x7462258a8e833f 0x3e210bc3fd08bd 0x8be03386a31136))) (q (q (w 0x36407a80f70221 0x29a404380410fee 0x28404f863900de 0x19c3518953045e) (w 0x3de2b785988083 0x2ac14a84351169 0x28f43c641118272 0x8be09c80e50ce2)) (q (w 0x1b24117841d0f89 0x96c523423b810a 0xbac25f85c884ab 0x21c408485ee84cb) (w 0x22084c7a903ca 0x86c00441e587c2 0x29e10580a68437 0x22054c20b0151)))) (q (q (q (w 0x15cc00442698ada 0x9ce2b8800884d7 0x220acc1590011 0x82c11f415d82ba) (w 0x9d61408008847f 0x2204ec09d0011 0xd5c00442778d42 0xa3e50a80088503)) (q (w 0x220d2c20b0349 0x584004426f84de 0x69e10581a682c3 0x22105c20b0a41) (w 0x7c0f140098526 0x2c39d401f8042 0x20342df40218e82 0x8e41ef88b106ba))) (q (q (w 0x10d4492429384d2 0x161c1ef835d08d2 0xa841ef88b08543 0x161c14985e70b0e) (w 0xa4e099806910a2 0x262c3a482d30fa5 0x1e3c45b81b906aa 0xa143d487f30b9a)) (q (w 0x1acc3a681ed0566 0x4cc2c887350e2e 0x171412f825b04ae 0xa4e38082930cc2) (w 0x1b9c14e81ed0565 0x4cc2e282570526 0xd543d942938e02 0xa862c885cd0f1e)))))))) (q (q (q (q (q (q (q (w 0x199c367829303ad 0xabc45c8a808527 0x18ec21542ab84ae 0x96c492861307ca) (w 0x28f4235821106ea 0x1e3c0dc841d06aa 0x1ea43a981970f96 0xa7411087550352)) (q (w 0x1acc3a68453050a 0x199c38081d703ea 0x65c2f382b2832f 0x1c0436781d703da) (w 0x1d2a0cbc1330cce 0x1a32010c021070e 0x249a0d4c3d7072a 0x3541e042af8afa))) (q (q (w 0x110c2e940d593e6 0x7f215bc57d0b42 0x7f63588745127a 0x170451f89d91191) (w 0xfc034885085a7 0x73a16ac3b7118a 0x73e16a870f046a 0x1c3a16ac3871005)) (q (w 0x80446a42db9066 0x1fca100c18d0cfa 0x135217ec1b9037a 0x334424825904ba) (w 0x68408e81f50422 0x1c0438b874d023a 0xc841a582b28643 0x7b40eb8701053a)))) (q (q (q (w 0x140438086a902ca 0xc86285874b0a26 0x16f43a988790d4d 0x7d414e834b0566) (w 0xc843a481d70e02 0x2492190c1ed0a26 0x223c193c9c3088e 0xc9a198c4ab0a62)) (q (w 0x224c1a5432786fe 0x7b408e82b30306 0x3443fc86588693 0x23bc181830907de) (w 0x11cc43488ed0046 0x1c042e387170982 0x19d4193852f09ce 0x12ac20e8461128e))) (q (q (w 0xc0c26787488607 0x132c3a583270692 0x10744a386750662 0x65c3a3829d0956) (w 0x1b3c38081ed0642 0x205c3a843038cce 0x14e42d943038606 0xe641cb85f68643)) (q (w 0x8a60258228864f 0x24ec22b81a11051 0xcc610e866f084a 0x29ac256849f00d5) (w 0x19a2035c423016a 0xaac1594349964a 0xd240f8813b0702 0x1f043c78501050a))))) (q (q (q (q (w 0x1cc39286d1010a 0x160c23b826c8277 0x4ec342426d95da 0x7a407b8a8e8557) (w 0x1f6a0f4c97b15da 0x10c44cc83af0126 0x16042b78a4109f2 0x1a8c4bd8aed03d2)) (q (w 0x119a049c3d7072a 0x10c406681c9023a 0xdec1eb84648697 0x1f3c1bb866886af) (w 0x2c24342435d87ae 0xd76055837506ba 0x10ec1ae8357151d 0xd2e1eb80ab0696))) (q (q (w 0xc2c427836b1355 0x150c1d582c7061e 0xe541e683cf05ca 0x10ec1a5809307ae) (w 0x76c0048af28127 0x9ac09980a302c2 0x89c0dc85dc8013 0x10a449882850f96)) (q (w 0x1a14155834904c6 0x161c351823f0012 0x1cc05a824504ae 0x1b3c36382650daa) (w 0x8ea004c0850126 0x30408a41db9472 0x10d444180db0142 0x10fc0e189448143)))) (q (q (q (w 0x2ac1178a530566 0x1b3c35180a103b6 0x28614a81330126 0x2843428261017d) (w 0x24c36780730012 0x2d4145400984ae 0x109c1c68627077a 0x2143e080a18fe2)) (q (w 0xb9c36b86c900e6 0x26b41a440c185d6 0x10742c981c38c1a 0xce409980c103b7) (w 0x2454085910b6a 0xe7c2298073010a 0x1b3c17386d70d92 0x41c36340c18126))) (q (q (w 0x21400482870492 0x3040ed8418820f 0xce409982e7020e 0x2454085910b6a) (w 0x24c3678073010a 0x1b5c364839f08a6 0x107421481c28183 0x114c1cf86c90dae)) (q (w 0x18743204107810a 0x4ec05a84170516 0x4cc08384190782 0xe7c2298a810672) (w 0x242da80c10776 0x1b3c03980850b22 0x29c429741c38126 0x18344a28111068e)))))) (q (q (q (q (q (w 0x4ec12085010d8e 0x1f040af83c10556 0x3041dd81070386 0xce409984e70d46) (w 0x2454085910b6a 0x24c3678073010a 0x1b5c364839f08a6 0x1e3c2c981068183)) (q (w 0x16d419c81330182 0x2142c880091502 0x2604986cf00e6 0x2841e2825b0b69) (w 0x1b5c17587f107fa 0x1e3c1a18a1d0d92 0x108c39285910666 0x2436880730f5a))) (q (q (w 0x28615682108127 0x282436a84b904d9 0x2841a3836d0762 0x1b1c29f838d017e) (w 0x24c25687fd0782 0x164421185010666 0x1cc1db86c9143a 0x86a039c0090da2)) (q (w 0x1cc042409382ba 0x1061bf804080e7 0x102c0de81d90f81 0x1b1c012809a8143) (w 0xf4c20e83310982 0xc6430a80a10f1e 0x1b242c889070816 0x16d437886d707fa)))) (q (q (q (w 0x1cc36783951502 0x1b442c88a110d0a 0x1e3a060c0850012 0x117a050c0a103b2) (w 0x1b5c3e980a103b2 0x1b442c889070d92 0x85a050c25f0012 0x1ef40504107883e)) (q (w 0x284434280c1020e 0x28600486d1010a 0x225c06d81a701e9 0x1cc367897b03d2) (w 0x9404d823e8183 0x139c27486d30182 0xccc205841d1016 0x1cc36783950b0e))) (q (q (w 0x21450886850b22 0x30600486d1023a 0x17a449c84010fc9 0x27a432786531236) (w 0x462083c5af09d6 0x1bc1428347033e 0x64c3c780fb0186 0x1b2436b83fd08ae)) (q (w 0x1cc36780090da2 0x2a3a088c257023a 0x3ec1f2823f0412 0x1b3c2c386c90dae) (w 0x1b444f4825f00e6 0xbf42e640fb8012 0x1f4c36389ff0277 0x3ec20e841f0136))))) (q (q (q (q (w 0x1b5c020811113d2 0x1cc36783950d92 0x494334811d0b22 0x24368802504be) (w 0x41c088880a81f7 0x30407d84c10082 0x2844342825704be 0x47436b86c9010a)) (q (w 0x1b4405081250cd2 0x11140e840c18012 0xde4012836881f7 0x1b4454781e900ea) (w 0x1cc36780fb0012 0x36c103823e804b 0x140402080fb004a 0x3042da84570f82))) (q (q (w 0x28408e81250cd2 0x164403986cf0b0e 0x1b440428a110d0a 0x7ea012c2550012) (w 0x67436389ff0efa 0x16d44f480bf1276 0x1c941ff840d1016 0x1b2436b840f0242)) (q (w 0x1ea2020c0850b22 0xf5408c85530126 0x3ec06182f900f2 0xb41a082dd0c72) (w 0x220c07c827702c2 0x28c1be812b013a 0x1b4435180410d0a 0x1cc36783950012)))) (q (q (q (w 0x1faa012c02504d6 0xb601286dd0d46 0x95c4988295047d 0x1b2459286690aa2) (w 0x9ec3d440418b0e 0x1b7411c86a31262 0x5f43344025804a 0x4840398041004a)) (q (w 0x24368802d0d0a 0x9602686da8013 0x179c36340098012 0xb603482810b7e) (w 0x25b405d80e71605 0x11aa020c0090d9a 0x10dc1ba8073905e 0x2402686db060e))) (q (q (w 0x150404781c880f3 0xbbc24e82bb14ae 0xc4c18882cf0592 0xe04547884f07ca) (w 0x1b3436b836b06f6 0x10ec039408f8012 0x1f042818079011e 0xc1c02086dd0b22)) (q (w 0x1b6c004849b12f6 0x674083408f809a 0x101c40583330486 0x24e2c8878f076a) (w 0x26d403f885b0d09 0x1b4404986dd09de 0x1b3436486d7011e 0x23e042847b0012))))))) (q (q (q (q (q (q (w 0x21204ec4fb151d 0x130c04040a18b8e 0x212051c08f0daa 0x11ec36486d70126) (w 0x1b3a049c0090d9a 0x2436680af0876 0x12c41e387688183 0x1f041428501095e)) (q (w 0x11a423583810f1e 0x3042c08477010a 0x1b4405786cf07e6 0x130c05186dd0126) (w 0x2c36d80090d9a 0x2a3a047c08f0daa 0x130c28584330d96 0x1b3405786cf07e6))) (q (q (w 0x30600586db0012 0x24c368882f011d 0x462047c0a30dba 0x144408e853f0e3e) (w 0x1b1c51a87d30a9e 0x6bc4518299038e 0xed40ce86c90dae 0x214203880b0b22)) (q (w 0x24e0b180090d9a 0x2fc46b825b01c1 0x101c40586c90dae 0x1b340428591076a) (w 0x24c3dd40a38012 0x24e05184770962 0x14043e589e713fd 0x67405186c70126)))) (q (q (q (w 0x107c212880b076a 0x1b7420380850b22 0x23c20e86c90dae 0x20400486cd0b02) (w 0x228c40481948103 0x1b12049c58108ee 0xfdc09640a38ab2 0x7140e380a30ac2)) (q (w 0x1054342809302f6 0x1b7c547880b0736 0x30427984f10dba 0x107435184e709de) (w 0x1b4400486cd011e 0x12bc17b8a5f0102 0x24e2c084770962 0x2c2c0e081e3017d))) (q (q (w 0x1244163814b0066 0x243668093091e 0x20b2019c58108ee 0x3744a2409394b6) (w 0x1b2c1158a8f0566 0x1a8c45181391136 0x204368808f083a 0x11dc25782f70962)) (q (w 0x1b7446b86850b02 0x1b3401982730ad2 0x4e408c40a38012 0x7140e3881d0156) (w 0x1a1405186c702f6 0x9cc2b486dd11ae 0x297c25881630066 0x160423b808f083a))))) (q (q (q (q (w 0x20436880090d9a 0x1074362822e8067 0x151404086d1011e 0x9cc46b86850a92) (w 0x2436685690dba 0x143c1058a968147 0x2143e582850266 0x11dc35188d70d0a)) (q (w 0x20436880090d9a 0x30605180330a02 0x78a06ec1a50375 0x123c24882c70296) (w 0x30406e86dc81c3 0x167428d809c8183 0x8e4016826f0b82 0x1b4423b86a3051e))) (q (q (w 0x30405180330102 0x54c291846a805b 0x1f2c14281330a1e 0x1b44047841d0d46) (w 0x30401985010102 0xb6042802d0dba 0xb2019c62d05e9 0x114411c402d8986)) (q (w 0x1b340dd807f04ae 0x1b4203fc4ef0012 0x1eca020c07f0082 0xc44189834f0592) (w 0xe04547884f07ca 0x1e4039836b06f6 0x23c20e86c90dae 0x13436d84bf076e)))) (q (q (q (w 0x24366802d0daa 0xbbc41f407388a6 0x12fc2128407006a 0xd403986d0806b) (w 0x13436d80410dba 0x2436686c90dae 0xb436a808f08f6 0x2436681d3010a)) (q (w 0xb544468684805b 0x9201ac0090d9a 0xb241ac4025805a 0xe9c01181550712) (w 0x1652016c82d0746 0x1844019404185ca 0x1ce2e586328067 0x1b4c40088410db9))) (q (q (w 0x1fe00486cd004a 0x163c29a89710b85 0x2160ce848a8103 0x14ec2e588e70909) (w 0x208c20283a50a6e 0x21643585a9010a 0x18b429a817705e9 0x239c30882a3090a)) (q (w 0x1fa4366408f880a 0x2042e5409d8012 0x21ac2d483a7011e 0x5dc019408184d2) (w 0x14d420280338b96 0x21ac1518485068a 0x2060cd8080811f 0xe8447c85350065)))))) (q (q (q (q (q (w 0x23c0408489156a 0x21ac042809d04ea 0xedc36486d715da 0x1b3401286d31002) (w 0x28436f807f0012 0x9d43f182a28067 0x12f403f80090d9a 0x2c36a80250da6)) (q (w 0x1b3203fc0330db6 0x9436980090562 0x200403f800b0daa 0x1b6c01286d30012) (w 0x12f404c40338066 0x1fe01286d315da 0x28f2040c5af074d 0xcc36881390876))) (q (q (w 0x4dc1b5806c811f 0x1e45478431138a 0x9436980091002 0x23c01986d100fe) (w 0x13418386da8067 0xd4019c0090066 0xa0447e8650806b 0x104c29f838b04a2)) (q (w 0x208c01389870b3a 0x2ec07386c7151e 0xd436786c900d2 0x1fc3a786dd1002) (w 0x9436980330d0a 0x1b4201ac0090d9a 0x2436680351026 0xcc34280250da6)))) (q (q (q (w 0xe7c1c382928013 0xce4548750804b 0x19e201ac23d0011 0x240411b404d964a) (w 0x3fc0a888231222 0x1ea44d3406d859a 0x114c11e86bf0f5e 0x9ec00481ed03ea)) (q (w 0x1fe27a873e80f3 0x612047c86d13e9 0x34009814500ba 0x149c159823f0f52) (w 0x170423589ad0a4a 0x52c099843b04f6 0x8742e287d104ae 0x23c01280790b0e))) (q (q (w 0x9603c87a500fe 0x65c038c3d700e1 0x1e4012803f00ff 0x1e60eb8008804b) (w 0x257c036408f804a 0x11cc4b182cd0fa2 0xa2409d406d83ea 0x140c21483528133)) (q (w 0x55c004409d8f6a 0x15bc55780088143 0x133c00440a388ee 0x3060b980088177) (w 0x37621c89f90011 0x177a073c407108d 0xfe207cc0ad0162 0x3e440e80cf0072))))) (q (q (q (q (w 0x3ee57385fb0c02 0x41e14486e51129 0x1a72088c94b0dfd 0x1c0208cc6f50792) (w 0x3ea096c6ff015e 0x1fe404a40fb83ea 0x34c066840d00aa 0x23c0348700812b)) (q (w 0x54e39c852e8277 0x220abc4cb0011 0x564004415d82ea 0x5860b7800882b3) (w 0x14c20b7c2350011 0x142c28c88c106b6 0x26ba0b9c4c3152a 0x5d622485170aaa))) (q (q (w 0x223c47989c3149d 0x17542d086b51182 0x55c285857b053a 0x5f6225822c82f7) (w 0xaca0c9c1e70359 0xd542ee419b8522 0x5c60b88008833b 0x67e274833510d1)) (q (w 0x21420d2c2c10135 0x1efa0d3c701007e 0x10dc19541bd899e 0xdac53c41c18862) (w 0xf5c50c84650cc6 0xafc16381c105be 0xcec28e85288387 0x6440e1831b09e2)))) (q (q (q (w 0x1cac32d84bf057e 0x1f841ea41c389fe 0x52417f846b0a92 0x15f415f831b0676) (w 0xc0426941c58872 0x71416f839507ae 0x12c20e2c57d0872 0x5140e185810496)) (q (w 0x7042d582c50922 0xafc0a482df07ae 0x51405b81c48387 0x226400d40b7857e) (w 0x2a43f4826104ae 0x15bc139863f0106 0x191c16380b70386 0x2a616285ab13a2))) (q (q (w 0x2de034808f0c99 0xb8a054c0bb0151 0x14a2054c0a900e2 0x2c28e800909a2) (w 0x1ea0e1c2bf0322 0x354142841d0266 0x31c35c84cb03e6 0x19340c880b504ca)) (q (w 0x70c39580090c96 0xcfc19d831f0636 0x26542e382bf0152 0x2784361407b857e) (w 0x1ee15f833b00f6 0x1740f684cf0309 0x27841c082e10012 0x1ec15f81450b56))))))))) (q (q (q (q (q (q (q (q (w 0x70e0c28008818f 0x16ac49b852700ba 0x1ec17082bf028a 0x1ec17080bb0702) (w 0x3442fc8126838b 0x21e403e87cb020e 0x14402e8501016a 0x614298864d03ea)) (q (w 0x240f6823503ae 0xafc0a285ab0c52 0x2dc32380bb08a6 0x31c32480a90c96) (w 0x1ee03d82e1038a 0x13342b2814905bd 0x1ec31f80af0d7e 0xb8c15f80a90c96))) (q (q (w 0xc6c10c407b80f6 0x6440f682e10f8e 0xafc32d886909ce 0x51c004863d058e) (w 0xafc360864b05c6 0x7c40ab879080fb 0x1f417089090cc6 0x1b0403d865f058e)) (q (w 0x1f615f86b7057e 0x198c00489cb061d 0xb1425a890905ca 0xafc0a285ab058e) (w 0x16040ab807b0cbe 0x2a615f86b70c96 0xcbc00d8183021d 0x31e03d865f03ae)))) (q (q (q (w 0x31a068c593042d 0x242433182e10f8e 0x2403d865f058e 0x242433181ef0a66) (w 0x23d427380090f8e 0x196c163807b0cbe 0x1f435b80a90c7a 0x13442d3407d857e)) (q (w 0x1afc17180a98012 0x1f615f864b00fa 0x1af4324818f0c99 0xbac35c8aa50996) (w 0x4bc0458051061e 0x7b415f8145058a 0x198c1a087c70012 0x1ec32f82c71212))) (q (q (w 0xedc170831b1022 0x12f432d40c780fa 0x12e431e88b30293 0x18f400581488323) (w 0x1e04355400b818e 0x1cac4658009031e 0x31c25c81910016 0x1ec32f82bf00fa)) (q (w 0xc343d687d28017 0x61432680510132 0x7b411a870b04be 0xff4540817700f2) (w 0x12fc004880b0816 0x51416382b50c52 0x191c2c8807b0cbe 0x139c16285ab13a2))))) (q (q (q (q (w 0x12e400582bf126e 0x18fa03ec2bf1376 0x197c163807d1082 0x12e44e8864700f6) (w 0x1f616285ab0016 0x2c23d84bf143d 0xafc4dd82bf00fa 0x1b0446c800880fb)) (q (w 0x2c2d582c5018f 0xb1c31f8841057e 0x294a0a4c07b0cbe 0x24da0bbc257053a) (w 0x192440584e70176 0x2424331887502ee 0x1f400582bf0292 0x197c197801b058e))) (q (q (w 0x116c189414980f6 0x7bc0c2805101a6 0x16ac0a48009099e 0xafc4848663028a) (w 0x197c163807d0016 0xb14063807900f6 0x2e00582bf0b56 0x18a400d86830129)) (q (w 0xde4551407b856a 0x163c19582850b9a 0x9f44db885314a6 0xe7402e879100f6) (w 0x8d432681ed030a 0x8f43958143028a 0x106a03ec0b70cbe 0xb2c4778463083e)))) (q (q (q (w 0x4945928373128e 0x1d40c040c788e6 0x4d42ce85250656 0x52651989b7136a) (w 0x198c0a4807b1341 0x1f4265865b018e 0x18a411e872b0d6e 0x2c4b3863d056a)) (q (w 0x1ac432380b70cbe 0x21426f407b8012 0x8f439586b7059a 0xad403d800903ae) (w 0x197c00589670c7a 0x192a03dc647016e 0x1ec36182d5113e 0xe744dd407d8c8e))) (q (q (w 0x1b0c03e86b1028e 0xeca03dc64700f6 0x1e4161800b014e 0x1fac323856b00f6) (w 0x125a03ec64700f6 0x2c16284ef03fe 0x1f4437185c4810b 0x267c32681f5018f)) (q (w 0xca40b680ab018a 0x1ec191831d0c8e 0x18f20a3c07d0c52 0x193432d808500da) (w 0xf442a185850b02 0x5b416182c1028e 0xc8c18e86470652 0x1f41f1863f00f6)))))) (q (q (q (q (q (w 0x18f203ec58708a6 0xb142608009037a 0x1f6323807d0016 0x191c03e80b70cbd) (w 0xc8c18e8329108a 0xb54101407d80f6 0x1ee00b807a810b 0x8205bc5a50355)) (q (w 0x10ec0be40218dee 0x3de18d80f6828f 0x2482087c37f021d 0x143c0bc41498506) (w 0x5de26b84e482db 0x3aa0bcc4d71235 0x12ec1f740eb8bc2 0x416097810482fb))) (q (q (w 0x2720c0c12b0a95 0x77c004409d85e2 0x63e0f08008830b 0x220c8c1eb0011) (w 0x131c00441ab83da 0x16e02d8008837b 0x2202cc0590011 0x56c00441838306)) (q (w 0x260bf800882b7 0x125203ec07d00f1 0x19220acc27302b2 0x5fe40582570336) (w 0x16da0cdc14b1059 0x124c27384f302fe 0x6c0d5812b0336 0x2c0ac840711ae)))) (q (q (q (w 0x19320bfc07d058a 0x7163e8819b82de 0x5642b784950296 0xb140bf863f0016) (w 0x1ea40c0417f8176 0x6c24a849309e6 0x1f4412b82610296 0x26c32681f50422)) (q (w 0xb140ac817f028e 0xb0c160807d0016 0x221a04dc0bb063a 0x259414541598a0a) (w 0x182c2a0861f0722 0xff43f7825b041a 0x56449c86310f1e 0x15bc24a417f8b22))) (q (q (w 0x4dc02e41818176 0x6ac32f81c30382 0x13c40a28847080e 0x124c27388d70036) (w 0x2ec005809b0286 0x130431e405d80fa 0x1f5c04084de828b 0x2043f441c1859a)) (q (w 0xbb4040c0930906 0x18f403e814501fe 0xd4395405d80ba 0x18fa02ec05d0127) (w 0x66a054c05d0152 0x18a415a86330ff2 0x16cc511864881ff 0x118424185ad084a))))) (q (q (q (q (w 0x6c1b6895908c6 0x1f426081ab065e 0x6920e3c0a90e56 0x696056864d1342) (w 0x37c49d88e50c91 0x18a415a841d034a 0xff407f41a58356 0x33412b81a508be)) (q (w 0x34407f41a580fa 0xe5406681c7034a 0xcbc00d805d0c7e 0x346069815100fa) (w 0x85429e85af090d 0x34423180ff8426 0x2a439584c10f7a 0x34407f41c780fa))) (q (q (w 0x2a439584c10f7a 0xb440d240ff80fa 0xdb407f820f01a6 0x13043de80d1038e) (w 0x6c02e863f072a 0x2a4395807d065e 0x6040a1809a81a3 0x2c068809b8c7a)) (q (w 0x34602e863f058a 0x18fc162800b0135 0xec40bf409b80ba 0x16443ae819f08e6) (w 0xa3401c825b0c26 0x1e8440e85c5036a 0xad4064816f0c9a 0x7140a781510c52)))) (q (q (q (w 0x2a4395814500fa 0xe604d80d108f6 0xbf432481070f95 0x95c12d860f11ca) (w 0x2b42e287f90bd6 0x6c31482b50162 0x49433181f1065e 0x3440e2814f02a2)) (q (w 0x1f404d8039019e 0x29c1d640398336 0xe432f83d70016 0xf5c3cc805d0c7e) (w 0x17431f80390cbe 0x1762e2819a8073 0xa1414a8a590c99 0xaca04dc0390c96))) (q (q (w 0x26c02e82570356 0x95c02e409b8266 0xcbc00d81ab11ca 0x6e04d865f00fa) (w 0x18f40a8806b0335 0x1924162800b0302 0x197c01c864b0036 0x2e0e2814b0136)) (q (w 0x18fc01c80af0c95 0x1e4005c0930016 0xa7448186ac8037 0xe34179865c8073) (w 0x280c17581cd02fa 0x1ccc35d863680bb 0x61405081c280d7 0x12c021807d95a2))))))) (q (q (q (q (q (q (w 0x5c4399863700d6 0x1b0403e40438d82 0x95c0d6404b818a 0x1d0c16380830fd2) (w 0x61427988970926 0x12c062800915a2 0x11dc25883631022 0x18dc0358583017e)) (q (w 0x25e2025c6c10e66 0x177c06686e301d2 0x22a035c02701f2 0x18e031818f00b6) (w 0x10e06080430095 0x12e27882d90925 0x1f60d580bb0a65 0x1f2049c0b5142d))) (q (q (w 0x8203ec37b09e2 0x861db89d5007e 0x182a01fc3fd0dc1 0x56c284409b84aa) (w 0x1f42053c1bd08ee 0x1644ab40a98046 0x1f043c289688163 0x11cc40f85cd0f56)) (q (w 0xd6c25b40bf8b22 0x3fe2be810081a3 0x1ad443c8a9d0d25 0x2a72080c1f50afa) (w 0x40403c41078afa 0x1ea080c76110de 0x126203dc00d0026 0x11c08d4143859e)))) (q (q (q (w 0x30c2d182af01c6 0x23c414e8107107a 0x15f4008807b121a 0x2ac4788038808f) (w 0x13bc57f81ba8073 0x1a7a0a2c90b0986 0x1bf20a7c1210fd6 0x6a0a8c15702c2)) (q (w 0x5f600780150032 0x5fe382883910b9 0x123c4e88a2f1459 0x25b41268555128a) (w 0x13bc2d4807b0376 0x1c9a03dc0bb0ad2 0x1a4383418f886e 0x23c03486fe8337))) (q (q (w 0x2a1c12b8ada833f 0x14ca0bfc17f0376 0x61605d84f3030a 0x15f421c872d0df5) (w 0xc4404b805c834b 0xbac237895b04fe 0x69202ec473097e 0xf5c26984ab06c6)) (q (w 0x2a04bc439072a 0x2e0078019002a 0x1bfc38381c10e09 0x1a5c0e08694801f) (w 0x4e451e40158d1e 0x1fa412b81928033 0x13cc24982c70106 0x1bfc00780bb0142))))) (q (q (q (q (w 0x175c2d0800a801f 0x2e2be8439087a 0x6963bb887b0d2d 0x5f20ddc139152d) (w 0x23cc44781bd86ea 0x142c21981570356 0x71e1eb8a92838b 0x143c0b0816d13f5)) (q (w 0x6ac0dd847702ae 0x2b9c03585fa82db 0x277c4b583ca80d7 0x15f42eb84ab0aae) (w 0x7361f483ea8393 0x20b407386e9074d 0x74627b85c081cf 0x5f40ca824f0fcd))) (q (q (w 0xa7c3ee81d10a26 0x5f20e8c5db125e 0x4c00d41d380ea 0x2a6a006c017001a) (w 0x31444e86ad02e2 0x5a2009c439054a 0x2a41d340178372 0xa7422681c8818b)) (q (w 0x7262c383e302e3 0x1aa0ebc16f0e0d 0x17140fa821d0cde 0x3fc0e8406b8fa2) (w 0x1f400a40ff801a 0x3c14b800b0376 0x62c0d582db11ae 0x3fc00684391592)))) (q (q (q (w 0x95c505400b8392 0x7240d5800b0b8a 0x7f4347400b80f2 0x171c00986ff10f6) (w 0x7240cf87430afa 0xc0a005c0790016 0x218a007c00b015e 0x1cd417584bf0ee6)) (q (w 0x2e005800f0e76 0x19bc007c1b70199 0x4440734013843a 0x97c09e40158e1e) (w 0x1f62e287d104aa 0x142c15b817502f9 0x163c20e89ae81cf 0x198420385b108ba))) (q (q (w 0x2a0c1b584e701ce 0x5ec479852b111e 0x340d5850b02ae 0x3fe00581c50016) (w 0x142c0ab888f01cd 0x30c47d40e78356 0x44617d815d00b2 0x8ca09ec0e70015)) (q (w 0x5d60058157001a 0x1cd40ba80910dfd 0x2c07f849b027a 0xe9a005c0ff03ca) (w 0x12207fc2130d16 0xcbc344413d8afa 0x267c34e41758e06 0x2c2e380470072)))))) (q (q (q (q (q (w 0x46c00880e28073 0x4603b84e105fe 0x1994550837f00c5 0x30c05e804f0036) (w 0x1fb400883d50156 0x175c0be858f0072 0x26e40838171107a 0x2c09e8395053a)) (q (w 0x342be892d031a 0x34005813d0202 0xe63fc881c8023 0x4603c80e70021) (w 0x372023c103012d 0xfc40e38047001a 0x1134005857d0022 0x11e429878a8023))) (q (q (w 0x7e2027cab30e89 0x8dc2fe80df03ee 0x14c00f84251276 0xdb41848030803f) (w 0x2b8c2e2403188c2 0x74c04440638fa2 0x5f444480468113 0x219a023c34706da)) (q (w 0xaec1fd83a5085e 0x4a44f680470fb2 0xedc3c186810322 0x14438c89930022) (w 0x11e029805700aa 0x1b64210858d01f5 0xf342a882e5003e 0x1c644c983b7083a)))) (q (q (q (w 0x34c02a80cd0156 0x7c46d8030803f 0x1540298047003f 0xc6008871901a6) (w 0x1d41bc81910785 0x8140be8051064a 0x1d0c20d8853065a 0x11e389873d01ca)) (q (w 0x24ec0b780130dfd 0x1d14389873d0f7a 0x22203ac0310022 0x212c044c12913da) (w 0xdac1b986730322 0x1d0c023885308c6 0x1d14212841f00ea 0x114c2c383e30062))) (q (q (w 0xfc3a140478022 0x5bc08486ff0dd6 0xdac1b68673026a 0x11c230894708be) (w 0xc43a2873d0e26 0x114c008858707c6 0x1e4c41f4031801a 0x1c6400f8783009e)) (q (w 0xf8c069805500a6 0xc422980110b0e 0x1a3c04a8862803f 0x7c3a2873d0e26) (w 0x5f200fc0310022 0x6444f6808906f2 0xa2417e85d08063 0x208c0cc802c807f))))) (q (q (q (q (w 0xb64f4882d08a2 0x101c0b7817f0e1d 0x44210842d005a 0xb34035402d9326) (w 0x1b8c0648313059e 0x17140fa845b080e 0x208c0a140478fa2 0x13e4c98979074e)) (q (w 0x13c22b88db008d 0x17143e880270332 0x39400f8011005a 0x1cf40728062805b) (w 0xfe2035c16f0dfe 0x2a418887f900a6 0x183c2e583510c06 0x1f0437c86e10c16))) (q (q (w 0x1ac2c883fd0dca 0x116c22b815f007e 0x443a287130e7a 0xfe0b786ff03ea) (w 0xc400481490f51 0x340c888530dd6 0xc4c02a807c8013 0x2643e9833509d2)) (q (w 0x164440581bf0dca 0x116420f80090e86 0x5bc37f87130e7a 0x27a408e81250ce6) (w 0x1ae0088745007e 0xf9429681830061 0x1f0437084e70a02 0xdac00487431016)))) (q (q (q (w 0xfc4f4806b08ba 0x19cc0c8816f0dfe 0x1d1439e8713024a 0x7c08e8011005a) (w 0x7c090890e805b 0x664027403f805a 0x84c34c8047004e 0xfc0fa81210b8a)) (q (w 0x1a3a01fc02d003e 0x7c016803f0242 0x64c0418492803f 0x24a2016c4f30142) (w 0x15a4277850702a2 0x2c54387858108ee 0xfe00684b90e42 0x1c8401f85a90029))) (q (q (w 0x560b7801f0972 0x5d400681450e1d 0x540b78721162a 0x13a00ac01f08a6) (w 0x1c7401389171436 0x84c0cc814b03aa 0x29ea01fc5c503ea 0x14dc46d815f0132)) (q (w 0xe9c1d28457080e 0x84c0cc80a90342 0x3ea023c5c503ea 0x130410e866f097e) (w 0x44072803f008e 0x18da01fc015003e 0x102446b80ff09de 0x11e25c87650d4a)))))))) (q (q (q (q (q (w 0x8943ef84810ecd 0x1ae10e866f0c0a 0x245c07d81190189 0x84c0a5806b08f6) (w 0x19bc01f80470936 0x7c00a821d03ea 0x7fc48c80f2802b 0x6543d487b101b2)) (q (w 0x54444d802d0256 0x3439d858108ee 0x1d0c2b487cc807f 0x1bfc01f868f1422) (w 0x160423b81510f36 0x1d1439184bf0e76 0x4400f84b9002a 0x2b941094015801a))) (q (q (w 0xf405c401f8422 0x145419e817c807b 0xfe299852b0aaa 0x15f402487a30be5) (w 0x112c5244047801a 0x130c27780e08093 0x3b40e3406b88ee 0x70a03aca3105a6)) (q (w 0x5f2041c15b115e 0x22605280fd031e 0xfe4b684ef007d 0x171412a825f0fa5) (w 0x4ac14c82b2812f 0x30e00687ea814b 0x25201fc59d007d 0x31609087290ef6)))) (q (q (q (w 0x1d7c061869b142e 0x11c3c440d9806a 0x9c2023c03501b2 0x6ac006827d014a) (w 0x1d04204869b01b3 0x11e01a875f008e 0x45206ec89f0f11 0x2f406b81a30bc2)) (q (w 0x6a071c00d0256 0xe542c089cd014e 0x5bc009870c81cf 0x1ca43bd84571276) (w 0x4c31940ed8816 0x16c08240f3910a 0x340958b1f00c2 0x68c07580f081fb))) (q (q (w 0x34095809f01ae 0x1ea44678ab6813f 0x164100810f0062 0x238c04f801b00de) (w 0x3cc092867d01fa 0x34394877b0256 0x3b43af8741142e 0x103c34d83fd0816)) (q (w 0xc63af8787080e 0xc202cc5811399 0xe0a018c035008e 0x6b4025835f00ca) (w 0x13cc05081850a56 0x1be05d81ab04f2 0x286028810f0c89 0x1e1c20781070d35))))) (q (q (q (q (w 0xc43c4875f008e 0x1c32018c00d006a 0x6a2023c08f00d2 0xf5206bc431086e) (w 0x36c2a6811300ee 0x1d0203bc39b0d8a 0x1e1c34d841500e2 0x20a075c031008e)) (q (w 0x15142aa88e3008a 0x1b1403b866b022e 0xe6c09c81ab01b6 0x3405d80190d5e) (w 0x178401687a8808b 0x4e40e3804502da 0x238a022c00d0176 0x16433d81cb14ee))) (q (q (w 0x1dac0e0877502ae 0x1abc1cd80db008a 0x4dc0e383750e82 0x3ac09c8019138a) (w 0x3401880470f0e 0x3aa018c0310876 0xd40068031020e 0x11604f801a8063)) (q (w 0x1a6a02cc0fd11c6 0x1e1a03bc0dd018a 0x7d434d807710f2 0x27c203bc75f142e) (w 0x33427b80ab01a2 0x1abc33e87a9024a 0x214c46780090566 0x6ac3af87eb0256)))) (q (q (q (w 0x3403b8a3304fa 0x19405880588013 0x1ca400781250cfa 0x3e09581ab0ebe) (w 0x184c22f87bd1271 0x20e2e2825b04be 0xf3402d810d0401 0x1ea409588cf1256)) (q (w 0x223a058c00d0cfa 0x1474058810f0306 0x19f402f80651226 0x3c1f18083024a) (w 0x1ca415980a50f52 0x183c12b812b0356 0x96c3ba8a5504be 0x1dc08387890b8a))) (q (q (w 0x243c380310ebe 0x34a004c00d0ef6 0x284069400f8c8a 0x34208802880bf) (w 0x16c412808a8053 0x3446785b900c2 0x4ac0d583e300be 0xc43af8077001e)) (q (w 0x3c08880590012 0x70a007c00900ee 0x3bc055802f15a6 0x36c4a0806100b6) (w 0x6ac467817d0b72 0x24540ab85810256 0x2f801a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,25994340335139282386731012),(4,74961887327305437310017589),(5,17114497145),(6,163),(7,74961665925791924984651808),(8,17114521721),(9,218256749535264),(10,968390476238168117),(11,33551602465288054177587206),(12,123709957972125),(13,9798992004),(15,37480611401553047779131420),(16,1139477233024032821),(18,139103320858677),(19,450567),(20,61662153559838706602582160),(21,794641),(22,1044961021859954861),(23,337598493825482095469304716354659407028274),(24,118205553811509),(25,9150548896857805537302),(26,249),(28,14647012062340917280772),(30,688326097714452092432729432082),(31,76473819455156165291671727),(32,896282853078900744),(33,76170886965403966797455465),(34,7859020123014870122628),(35,139104865755256),(36,1031446924644491461),(37,1044961021927202980),(38,9664552989),(39,414377897915359238),(44,74961333875411745963556984),(45,9731907717),(46,311998673296354778566795739190),(49,37480611379036149355233308),(52,16980385975),(53,9335151506615073153077),(54,3837386693624247803957),(55,1031447474265759901),(56,15101255893),(57,65799361959462409428094531511872159810),(58,1139534415213011101),(59,9150593985084438544437),(60,52),(61,139103590686932),(62,37782843023090990998470660),(63,15101239382),(64,563009883583717429),(66,68177841807427),(68,1139534415682797783),(71,16980385847),(72,56080931938357),(73,136347495620631),(74,38387305919393554151768093),(75,2535563670948496279326199401324590),(76,572024226576769071),(77,14499703850166802300972),(78,572025879065714767),(79,959353042360230033),(80,1117005418066804745),(81,127008962683053),(83,127008962683013),(84,37936842579973),(87,8120885333),(91,14698602683),(93,1908965),(95,172884213733463819398723349341585698930732),(96,15503646887),(97,16980287645),(99,37480611365524250760019990),(106,70126220505419381507285014),(107,1031448024693006549),(108,2072733),(111,218257487446025),(112,73753182904656193364074549),(113,999917329071710355),(115,8523427208428701524114),(123,1040457422635442381),(124,1751936542622015492),(125,3763586187287060717572),(126,117108525637765),(135,112710479126664),(136,127008022601863),(145,12684861495),(150,963886880704634934),(152,609133602644441471966393925640),(155,123709957578897),(157,139103322161238),(159,1324114368627269638),(160,218259904036963),(163,122609976574048),(167,76776124557386039155236897),(168,135255434215599),(169,8707800048278948495422),(170,1315106069726666756),(171,1908967),(172,4686022491058282971183),(174,15503515783),(175,69825297080375),(176,15503581351),(179,17614360195764928077464281604348329988),(180,32038674285319895036256262),(181,222855202075917003446466691076),(182,8523427210076290826397),(183,183),(185,1148544913942167714),(186,8264961085924356571189),(187,4021840609816753848364),(188,32946918338680239438708780),(190,14631420108),(191,9334872213609523888181),(192,1031448573777576100),(196,1806001728584532012),(202,102266259734690),(203,15101247574),(205,1139537164662259766),(206,4095636603756207259692),(207,139103322144852),(208,30240126795781),(209,959370085461631123),(210,9298194926832661749813),(211,1139528365683712054),(213,177),(216,4685941425712012869679),(217,495453140528414807),(221,8301890613867200135325),(222,123709689569484),(223,68725651234869),(224,563006585048834101),(225,1044931881714614408),(226,17114652897),(227,123709488275616),(230,53882311630898),(231,4575337518617277923382),(233,119860458823823),(235,15435874358),(238,77078245480472634096861318),(252,3557064723),(276,9076694405056833142919),(280,140202431127709),(291,441397847553171511),(297,1315106070330753028),(298,8389091381),(306,572023680042459191),(317,2072749),(333,13503588675189469765710),(336,2576175536713659888931101622157374),(339,17114579119),(360,57181383073797),(363,97926828761958441661038596),(365,16912449590),(382,61026586763311),(385,17114513494),(386,5839167510),(400,68726724984883),(403,117112150016204),(407,68725986730013),(411,572025879132741702),(422,14362927247),(455,8523251542751781896337),(457,1648386740299874350),(472,572024229798355023),(479,58829375463477),(502,14757823148216879308818),(505,127008962699471),(506,628941247698974383220416757902),(524,69827377741871),(528,876598),(534,17046683702),(567,31435871780660139377737737),(570,8191210155471317213326),(574,37782953708079925550268453),(601,1071984270166769830),(625,69825901322327),(629,1639370194458083372),(652,1148544913942167758),(654,1144045712428351662),(675,1071984270166614182),(680,387345855864545312),(685,70126220933327874010955926),(714,544991085953859592),(732,8523395679932774629508),(738,4026982453),(748,1148475086497046583),(751,1751936540138848260),(752,105016045355165),(753,1769950938648330244),(754,76473819401112416920371362),(757,1823994134176776196),(758,3318039),(760,8412535012124344885302),(764,3318049),(766,3252517),(771,1139537163857109097),(772,3350823),(775,1783483730447679532),(777,1819512527466643500),(778,1842030525603495980),(785,103365905481791),(788,80273342496875),(789,3318085),(792,14942340130748496445506),(794,14647120165776485146642),(795,1135033558257049705),(797,3318111),(801,17114603665),(802,136349106503689),(821,9371990951017208864930),(823,1491011),(829,76170886965428710171492509),(855,1117012568181407864),(876,66527634972742),(881,307041168527744598310457147414),(882,572025875844210733),(887,59927410679853),(888,69827377405997),(889,68726725271643),(892,2576175538225075449395465035399212),(901,68726724976693),(906,38387158331941711203450884),(909,1117016417612955768),(910,1144039658134380649),(912,1026920778719633462),(921,1135032458745421929),(942,32040297616812779986280454),(958,4161200147),(962,468430992672546863),(967,69827377741886),(970,5838921760),(974,6510272597),(976,34088551882774),(979,138549270642784),(980,12819202210),(984,1103486374928408733),(988,468430990793498671),(992,69827377872990),(995,125358352932996),(996,1112493574183149725),(997,69827377872958),(998,139104596902050),(1000,3691421732),(1001,262470492037476332793191841836),(1002,15101313169),(1010,69825498669118),(1015,69827377725500),(1017,34088551882790),(1020,1787965339640979460),(1021,32989040255012),(1022,572010484829143110),(1027,75566866777478066511241399),(1029,69827377856604),(1031,105007051874342),(1036,104465417109565),(1039,314470321470415540720478142508),(1041,6778749013),(1060,1318940),(1066,17047003262),(1079,15033172022),(1082,68725651243061),(1084,68723033915421),(1085,68723168157725),(1101,103915527094429),(1104,468430992404308006),(1110,56630687973398),(1117,495453140528439334),(1120,140203236139170),(1121,139100905914530),(1122,1139533859148005463),(1124,1139534415213011140),(1129,140200350449824),(1131,68725181423645),(1134,8389484636),(1138,140200350449821),(1150,55528894382085),(1151,8523702366),(1163,139103724937380),(1169,1044962122311065775),(1176,12752224401),(1178,463904850171019311),(1180,122408425186410819356295234),(1186,12483698850),(1187,6510329873),(1190,68726725247067),(1194,88859885128367218314625047),(1197,563007134804754509),(1198,130307430326404),(1200,468430992605569092),(1201,3837386691972967055367),(1202,17614360195764928077450771906454241284),(1206,16980590821),(1222,5839020087),(1223,105011884302446),(1224,131404458352765),(1231,6509797398),(1233,67074706038837),(1239,140204511650014),(1240,5839020054),(1244,2089167),(1247,1736771),(1250,123709957996701),(1254,9076838537839242788999),(1258,139103723774005),(1278,1148545463832068262),(1281,6912925715),(1283,3910993502292410744876),(1291,16643981366),(1292,15101264017),(1294,572025879535558743),(1298,77077581316607441821253789),(1306,33539064520742),(1307,56631157776435),(1308,180229),(1309,38085074302354262623354902),(1311,1139534415213011077),(1313,1040455223477985427),(1324,47832917008437),(1326,9076870067985376362662),(1328,68723436609589),(1338,572013783833829438),(1341,37480611392548597035008028),(1344,69827377856572),(1354,140203236565190),(1356,1099008066954502340),(1360,10804756496),(1364,10805313564),(1416,14905446626656480772125),(1422,1044962121103048879),(1424,53332152868893),(1425,104466222538912),(1426,237585),(1427,100065222246429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508504 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x16c2dc810b01e9 0xdfc0878067010e 0x44402c83e3005e 0x6ac00781250cfa) (w 0x171412b812b03ea 0x34004875f00ee 0x96c12f860e8013 0x260048a16801f)) (q (w 0x16c41c482c902f1 0x652017c3a3074e 0x343d44059801a 0x17e006889a80b7) (w 0x2302030c00d1185 0x345124065801a 0x1de00685e480cf 0x16e2041c00d0f99))) (q (q (w 0x343354087801a 0x296006867a8117 0x5ca058c00d0bc1 0x340b640c5801a) (w 0x36e00681ba81a3 0x251206ec00d029d 0x21ec34d400d801a 0x2402380eb8f0e)) (q (w 0x3be016805a81db 0x95c411876b0176 0x95c159874110ea 0x3b409c81c710ea) (w 0x2402387870062 0x222004ca170356 0x22018c3d701ae 0x47c0654009806a)))) (q (q (q (w 0x33a044c67d0c8a 0x30452e40cb8772 0x267c34d40d788ee 0x11e02380c30ebe) (w 0x1d443ba84230065 0x107401940ed8012 0x33a019c009138a 0xe0401940f18c8a)) (q (w 0x285c3ba80eb01e2 0x1e2402380ed0ebe 0x28438d81368067 0x190c3af40478c8a) (w 0x1d4404487950242 0x28406740898012 0x22434d82310d5e 0xce0198a171372))) (q (q (w 0x226211815701a9 0x194472815700cd 0x1a6c0448789018a 0x243a8870d1642) (w 0x33a032c03302de 0x1c3443d869b008e 0x243a889d50f0e 0xcc032875f02de)) (q (w 0x2418287508067 0x1d4404980330e82 0x2c7406d40098012 0x8a42aa81dc8067) (w 0xa944fe84b10a8e 0xd341fa40478182 0x20c02d8b2280cb 0xd4004408984f6))))) (q (q (q (q (w 0xd601f896c8013 0x11f4241863500e5 0x2a042c8840b07fa 0x87433781f50fde) (w 0x48404a403f8ff6 0x28d2039c21d0cde 0x99c3018187027e 0x3e405686170bc6)) (q (w 0x66410e866f0dc6 0xe63ae80388127 0x164412d8099001e 0x23f40cc80730126) (w 0x19bc0fa80270426 0xe43074095843a 0x4c201cc21d0cde 0xc42050c947083a))) (q (q (w 0x28e2060c2ef00a6 0x1d4a05cc0030172 0x23c3bf40d58276 0x97c01c40eb8842) (w 0x1d0a01cc5c5004e 0x1a438840ed833e 0x2e40aa40f1811e 0x8404882da8173)) (q (w 0x23c132878a8043 0x3ce5938688811f 0x1f2a07ac3210421 0x3e6503878f033a) (w 0x207c3e987b90f95 0x27427183370de2 0x2412a82eb097e 0x1cc0618696813b)))) (q (q (q (w 0x1d5a07fc7590eee 0x49447e8761122e 0x15c59280d30126 0x52c01385c503ea) (w 0x30c33241018fa2 0x40e33b867f00e6 0x4162b5812f0111 0x68c00d410784ae)) (q (w 0x4bc049869d003a 0x1d843a980730222 0x95c0808103020e 0x7d42e287d1004e) (w 0x4941b980a08127 0xaa40b0838e8143 0x1860d5810500c2 0x1d2a07fc09301fd))) (q (q (w 0x40e0048759002a 0x2439b80150e69 0x19dc00a8674820b 0x245c3a441078012) (w 0x2400a80950ea6 0x24c413d805a8213 0x95c08181090ec2 0x1f44080814b020e)) (q (w 0x3fe07f81030b8a 0x5401580610cd9 0x1c3c38381078012 0x3fe07f87030e02) (w 0x943bb410980fe 0x156c02880408217 0x2ac0b1876d0386 0x16c11187f3005a)))))) (q (q (q (q (q (w 0x95c0a582b3050a 0x1e9c2e287d10876 0x240d5802501da 0x42c0ab81f508a6) (w 0x10607f80d50212 0xf5c03a8a1901e5 0x1d40bf86fe80eb 0x3fc02087010e1e)) (q (w 0x1de4008874a8083 0x404030868081ff 0x40600480110f16 0x404084c3030ea9) (w 0x1d52080c00901fe 0x240058763002a 0x1c0400887108017 0x240058101021b))) (q (q (w 0x44012878a8203 0x404086800901aa 0x1060b780090082 0x30c030804d0d31) (w 0x1dfc075875b002a 0x2402087710e9a 0x2430381028083 0x134085819a809b)) (q (w 0x1c0a026c0090c6e 0x1040268093020e 0x2dc07b817c80c3 0x11dc051815100b2) (w 0x184399809387e6 0x10402685810012 0x30c348406182de 0xc9c40340d580e6)))) (q (q (q (w 0x248c03b850d00b2 0x354380858301ae 0x13bc0518a9905b2 0x1d4c3a4856b08ee) (w 0x130425c80610e8e 0x186020804d0012 0x1d5c035c56900d5 0x1ac3a440778ec2)) (q (w 0x41403b80150ea6 0x13400484c100c2 0x167c00640618082 0x25743e385bb0a66) (w 0x15ac4648a3f0062 0x39a006c4b90276 0xc61eb843b1486 0x1cca021c0430e1d))) (q (q (w 0x2400687530062 0x940b78720801b 0x29ea018c00900f6 0x3a402c80990482) (w 0xe941d3802d0a6e 0x684054814d04ae 0x12e407d85c50fa2 0x10c00489bf0982)) (q (w 0x1ccc2c0847702a2 0x3401887530e86 0x12e4004804d00c2 0x215448b400d8082) (w 0xd8454a40318e3a 0x166c3a489af0a32 0x1d4a018c0310022 0xc4021c78b0022))))) (q (q (q (q (w 0x2407f80090982 0x15a40a880828063 0x1dfc3b3858108ee 0xc400687710e9a) (w 0x8400480410982 0x28e438a400d8012 0x1bc02d89308043 0xfb418b829a8063)) (q (w 0xc01c40418c6a 0x6240a085410082 0x195c2e2825b001e 0x26437281f50136) (w 0x25401f40038b22 0x3e00484c1015a 0x28e43d082870071 0x264001800f801e))) (q (q (w 0x1d640818707073e 0x6a01fc5910ee2 0x29c20e89cd01c6 0x23fc34c8581072a) (w 0x21ec001874d0ece 0x3f433c4003873e 0x2734071802b0c52 0x1a641c28581083a)) (q (w 0x21ec1df874d11fe 0x2641cf8003001e 0x9c02740038b22 0xc08287d1080e) (w 0x24a001c6e5007e 0xf9c150400f8b02 0x6fc143815f09d2 0xb4401c40418e16)))) (q (q (q (w 0x104026c0090982 0x19bc01f800f0eae 0x1d1c3ad85910132 0x1ec407040418006) (w 0x51c0a8805909e2 0x21c23b802d050a 0x1d7400e87570fe6 0x9540138039009a)) (q (w 0x1041f181050246 0x1d6c3a386930b02 0x21ec37280990006 0x55c00485910b0e) (w 0x6a001c00d007e 0x1c046801d81fa 0xb4433680370222 0x19bc01580cd01a6))) (q (q (w 0x5400787050e42 0x27a003c7010012 0x44407e801b017a 0x5400381250cda) (w 0xc38081750e06 0x5bc0068009007e 0xacc3ae880e8007 0x34405880ee800f)) (q (w 0x9c12b80068037 0x17140d58aa904aa 0x264372887b08a6 0x1e001800d0b22) (w 0x1f2c0d58aa90c45 0x1c26c86990246 0xc229800d10f6 0x1c1404085f0800f))))))) (q (q (q (q (q (q (w 0x36c02f805b005a 0x1c1c0ab80f9035e 0x1a2412a86f10356 0x9e00686ff11ae) (w 0x1a24013801b0e41 0x2403886ff11ae 0x6e3838157001a 0x9e29889910065)) (q (w 0x1c210801b0e01 0x112001c16f0006 0x194259815d01fa 0x140433682850156) (w 0x1bfc4a3878f0042 0x1e742118a1d0256 0x1c1c0ba870302ae 0xedc2e3800d0122))) (q (q (w 0x3e2003c66f0006 0x3ca00dc6f104aa 0xc42010c0e50faa 0x28c39080570196) (w 0x4dc1b580290cda 0x1a24013805f0032 0x6bc20c841d0042 0x55c0d581330036)) (q (w 0x2443838709025a 0xedc004800d000e 0x72001c16f0006 0x1a7c34081110346) (w 0x1e0d588d30eaa 0x1a00cc0570141 0x3c38e8019014a 0x16041ca869f0256)))) (q (q (q (w 0x16a400a81570022 0x5bc086887b0212 0x16543b740078012 0x70c01682e500a2) (w 0x58c21d805b0ab6 0xa1411182210156 0x1f44091814b0566 0x1d8c09c81c70e8a)) (q (w 0x7d443d869f000e 0x55c0d5816f021a 0x3400481090022 0x1e004800301fe) (w 0x75a007c0910859 0x19c47240198122 0x55c0ba81ab018a 0x15ec2858091008e))) (q (q (w 0xedc006801902ae 0x6943834019800e 0x6ac14e816f01b6 0x640e28441054e) (w 0xc00685a9001e 0xd428e4003800e 0x13bc295853306be 0x91a003c56b0176)) (q (w 0xb443be87e502d6 0x7d4031801f0422 0x258c039821d0cde 0x1c34a800d88e6) (w 0x6c42e3849b0d3a 0x2403981f5097e 0x19fa003c1ab073e 0x84401582570062))))) (q (q (q (q (w 0x2400a80c303ea 0x12fc0d8800c801f 0x1db2006c00903ea 0x2400a80c3001e) (w 0x541cf800d000e 0x1a42003c0090006 0x1cc003875301b2 0x3605d808a800f)) (q (w 0x88c3fc88fd0eae 0x964498860f050a 0x84433b825704ba 0x87433781f5164a) (w 0x3c06c8692801f 0x171c24d80070ec2 0xc0fa84bf0362 0x95c04440078012))) (q (q (w 0x19b4090812f0aa2 0x15ac0b7866f0d12 0x4b2007c2db0056 0x3c00cc01502de) (w 0x30c16d400f8012 0x1c004800f0032 0x1a62003c00710de 0x5410f80c3133e)) (q (w 0x1dfc3ad85cd0946 0x136426d84210e9a 0xc25f800709ba 0x22c15940078012) (w 0x17143b682570176 0x1fc3d3874300da 0x2425f849b004a 0x3e0d584530b8e)))) (q (q (q (w 0x1a403a817f01d9 0xb6c0048003097e 0x1c0cb8003001e 0xa1449a8b10800f) (w 0x30c09782b30d3e 0x171405682570bd6 0x3e3c1873103ea 0x3c00cc16f0219)) (q (w 0x34c340805300aa 0x1d8c06e802b019a 0x6ac00880f10016 0xc00380430212) (w 0xe4405f40078012 0x1f4239895b0a82 0x16444d18a3902ce 0x7d425f81b10dca))) (q (q (w 0x5dc405400b8012 0x23f4189836f08b6 0x2c3fc80c90152 0x12fc0d8860f0026) (w 0x16444d186e503ea 0x332007c00914c2 0x1f2c2518457043e 0x136426d88dd11fe)) (q (w 0x3e00484bf001e 0x202c3e0849d0399 0xdc431881770de6 0x23f4187831305d2) (w 0x1fe406481270152 0x183c00585f90026 0x12fc0d882550c26 0x268c43d86e503ea)))))) (q (q (q (q (q (w 0x1d6c005c0090b22 0x30405c400f801e 0x24e4405836f09d2 0x17f43e5878f0df2) (w 0x184c3078a070bda 0x1bc412a8421097e 0x74c23a40138012 0x12442798059016e)) (q (w 0x1c1405d856f0096 0x11c42398285083a 0x14140ac87cb0f82 0x12fc0a58013035e) (w 0x24015866d0b22 0x37c01e80ce8027 0x564309860f0bda 0x12fc0fc82130a7a))) (q (q (w 0x1c0200dc4210012 0x6c0b781750026 0xcbc00785911542 0xc37882550056) (w 0x101c0174013800e 0xec400981050382 0x1c00186f10b22 0x12940ac81688027)) (q (w 0x4c15c8005057a 0x2425f82550de2 0x1c00784210b22 0xc007886f0006) (w 0x263c159400f800e 0x1714005825709b2 0x114c0d5887b1552 0x54c1bd81bc8017)))) (q (q (q (w 0x10ac1f286f309ce 0x1f2c3c7863b0a06 0x114c2c88a070c26 0x2aa440c40138842) (w 0x1e1429e88790422 0x4c28287cb050a 0x12fc378825508a6 0x3c00581ab0012)) (q (w 0x2532005c0070006 0xdbc22d809709d6 0x23f432a89610626 0x18540d080a900aa) (w 0x7d412a84bf12ca 0x242e287d10332 0x1643e483d4801f 0x12440c084f30092))) (q (q (w 0x1dbc23880bb0ade 0x22ec251828505ca 0x59417e87f3094e 0x2ac056800f035e) (w 0x12fc00a83951476 0x1a7c0fa87830e62 0x52c084801110f6 0x171412b87d10332)) (q (w 0x343b740138012 0x71c15987450382 0x212412b80130ec6 0x6ac24d887b0b8a) (w 0x6400481090022 0xc003800b0012 0x7c09080d2800f 0x14fc29d81b508de))))) (q (q (q (q (w 0x108c3fe88a114ea 0x1b6404e8265097e 0x1d82005c00905d6 0x2c0e7400d918a) (w 0xbac36c80af013a 0x22005c00904ca 0x69c3874011839e 0x11cc2ff82528027)) (q (w 0x15423785eb0a7a 0x1e5406680d30166 0x560048a03097e 0x660fa80b5018d) (w 0x2400c816f0025 0x1ee40074013876e 0x1b6450184bf14b2 0x28da007c00905d6))) (q (q (w 0x6643a821108ae 0x8c22c8a370425 0x12fc02a830f0622 0xb5a00dc2eb0012) (w 0x17fc2ef862b00a6 0xec00b401d8bf6 0x14fc0d984a5115a 0x12fc0aa82130a7a)) (q (w 0x7e00482eb0db2 0x6400d801d04be 0x4c12a800f00ba 0x280c25f80af0242) (w 0x2c00482eb0db2 0x1764047400f802a 0x12fc0578011001a 0x6640b3400d8012)))) (q (q (q (w 0x2d43e885c51472 0x95417586d91406 0x5c25240118012 0x84c12f853d0366) (w 0x1541878023042a 0xbac36c84bf0002 0x3d2000c00904aa 0x7400f825f0dde)) (q (w 0x954008805d0002 0x280c25f80af05d6 0x3c00640018012 0xe4a000c00b0002) (w 0x18240b4865d0de2 0x12944aa82550372 0x263404289b10366 0x418a8005057a))) (q (w 0x12fc00382eb0db2 0x3c80090006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  intro h10 h12 h20 h28 h32 h36 h44 h58 h59 h64 h79 h92 h96 h100 h110 h120 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508504 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1271 121),Z2335,Z3498⟩,⟨Z400,Z1545,Z2557,Z3917⟩,⟨(R u79 Z754 79),(R Z1815 u100 100),Z2806,Z4055⟩,⟨(R u92 Z1033 92),(R u120 Z2057 120),(R u121 Z3039 121),Z4159⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2387,Z3609⟩,⟨Z503,(R u79 Z1595 79),(R (R Z2615 u59 59) u179 179),(R Z3981 u20 20)⟩,⟨(R u12 Z790 12),(R u101 Z1892 101),(R u120 Z2889 120),Z4088⟩,⟨(R u85 Z1104 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3143 121),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1447,(R u79 Z2418 79),Z3742⟩,⟨(R u79 Z555 79),(R u101 (R u65 Z1698 65) 101),(R u36 Z2661 36),Z4014⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4121⟩,⟨(R u85 Z1156 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3208 u110 110) u128 128),(R u85 Z1156 85)⟩⟩,⟨⟨Z284,Z1519,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3866⟩,⟨(R u79 Z660 79),(R Z1761 u100 100),(R u101 (R u85 Z2742 85) 101),Z4034⟩,⟨Z932,(R u101 Z1995 101),(R u121 Z2945 121),Z4139⟩,⟨Z1220,(R (R Z2274 u76 76) u100 100),Z3318,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1282,Z2342,Z3506⟩,⟨Z404,Z1571,(R (R Z2565 u58 58) u178 178),Z3945⟩,⟨(R u79 Z764 79),(R u36 Z1831 36),(R Z2830 u56 56),Z4059⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2070 57),(R u92 Z3087 92),Z4166⟩⟩,⟨⟨(R u65 Z66 65),(R u92 Z1369 92),Z2399,Z3613⟩,⟨(R Z509 u76 76),(R u96 (R u92 Z1633 92) 96),Z2626,Z3985⟩,⟨(R u79 Z805 79),(R u101 Z1898 101),(R (R u120 Z2906 120) u128 128),Z4097⟩,⟨(R u85 Z1111 85),Z2158,Z3158,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1458 21),Z2425,Z3756⟩,⟨(R u12 Z570 12),(R u36 Z1723 36),(R u120 Z2678 120),(R Z4020 u20 20)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1959 37),(R u121 Z2933 121),Z4125⟩,⟨(R u85 Z1168 85),Z2206,Z3231,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1527 96),(R (R Z2484 u110 110) u128 128),(R Z3900 u20 20)⟩,⟨Z687,(R u36 Z1771 36),Z2770,Z4040⟩,⟨(R Z957 u20 20),Z2009,(R u121 Z2977 121),Z4143⟩,⟨(R u120 Z1224 120),(R u37 Z2281 37),Z3323,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2346,Z3522⟩,⟨(R (R Z429 u10 10) u137 137),(R u96 Z1583 96),Z2589,Z3951⟩,⟨(R u79 Z771 79),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2840 120),Z4064⟩,⟨(R u85 Z1065 85),(R u57 Z2083 57),(R u57 Z3106 57),(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1422 92),Z2409,Z3663⟩,⟨(R u12 Z520 12),(R u96 (R u92 Z1644 92) 96),Z2642,Z3996⟩,⟨(R u79 Z812 79),(R u37 Z1907 37),(R (R u120 Z2910 120) u128 128),Z4101⟩,⟨(R u21 Z1131 21),Z2167,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1131 21)⟩⟩,⟨⟨Z141,(R u85 Z1490 85),Z2429,Z3813⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u36 Z1728 36),(R u120 Z2691 120),(R Z4025 u20 20)⟩,⟨Z903,(R u37 Z1970 37),(R u121 Z2937 121),Z4130⟩,⟨Z1180,Z2220,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1180⟩⟩,⟨⟨Z332,Z1536,Z2488,Z3905⟩,⟨(R Z719 u110 110),Z1782,(R u120 Z2791 120),Z4044⟩,⟨Z970,(R u36 Z2024 36),(R u121 Z2981 121),Z4148⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z2299 u173 173),Z3328,(R u120 (R u96 Z1228 96) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 Z1326 92),Z2353,Z3602⟩,⟨(R u65 Z449 65),(R u96 (R u79 Z1587 79) 96),Z2593,Z3955⟩,⟨(R u79 Z775 79),(R u37 (R Z1888 u5 5) 37),Z2850,Z4084⟩,⟨(R u21 Z1081 21),(R u121 Z2100 121),(R u57 Z3118 57),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 (R u92 Z1431 92) 96),Z2414,Z3670⟩,⟨(R Z538 u15 15),(R u37 (R u1 Z1672 1) 37),Z2647,Z4004⟩,⟨(R u96 Z819 96),(R u37 Z1913 37),(R u57 Z2925 57),Z4116⟩,⟨(R u21 Z1142 21),Z2188,Z3193,(R u21 Z1142 21)⟩⟩,⟨⟨Z173,Z1506,Z2444,Z3821⟩,⟨(R u79 Z647 79),Z1755,(R u37 (R u21 Z2716 21) 37),(R Z4029 u20 20)⟩,⟨Z924,(R Z1983 u167 167),(R u121 Z2941 121),Z4134⟩,⟨(R u96 Z1216 96),Z2252,(R Z3261 u128 128),(R u96 Z1216 96)⟩⟩,⟨⟨(R u79 Z344 79),(R u96 Z1540 96),Z2537,Z3912⟩,⟨(R Z723 u110 110),Z1809,(R u120 Z2795 120),Z4049⟩,⟨Z981,(R u120 Z2047 120),(R u121 Z3028 121),Z4153⟩,⟨(R u57 Z1245 57),(R Z2325 u110 110),Z3473,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1274 121),Z2336,Z3500⟩,⟨Z401,Z1546,Z2560,Z3942⟩,⟨(R u79 Z756 79),(R u36 Z1819 36),Z2823,Z4056⟩,⟨(R u92 Z1035 92),(R Z2059 u100 100),(R u121 Z3040 121),Z4160⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2388,Z3610⟩,⟨Z504,(R u79 Z1596 79),(R (R Z2616 u59 59) u179 179),(R Z3982 u20 20)⟩,⟨Z792,(R u101 Z1894 101),(R u120 Z2895 120),Z4090⟩,⟨(R u85 Z1106 85),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z3144 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1449 21),Z2420,Z3746⟩,⟨(R u79 Z556 79),(R u101 (R u65 Z1703 65) 101),(R u120 Z2674 120),Z4016⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1941 101),(R u121 Z2930 121),Z4122⟩,⟨(R u85 Z1157 85),Z2201,(R Z3209 u110 110),(R u85 Z1157 85)⟩⟩,⟨⟨Z285,Z1520,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3868⟩,⟨(R Z669 u69 69),(R Z1762 u100 100),(R u101 (R u85 Z2745 85) 101),Z4036⟩,⟨Z936,(R u101 Z1996 101),(R u121 Z2973 121),Z4140⟩,⟨(R u120 Z1221 120),(R (R Z2275 u76 76) u100 100),Z3319,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1288,Z2343,Z3517⟩,⟨Z405,(R (R Z1574 u15 15) u32 32),(R (R Z2567 u58 58) u178 178),Z3947⟩,⟨(R u79 Z765 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2837 120),Z4060⟩,⟨(R u85 Z1060 85),(R u57 Z2074 57),(R u92 Z3098 92),Z4167⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1372 92),(R Z2404 u15 15),Z3639⟩,⟨Z512,(R u96 (R u92 Z1637 92) 96),Z2630,Z3986⟩,⟨(R u96 (R u79 Z806 79) 96),(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2907 120) u128 128),Z4098⟩,⟨(R u85 Z1112 85),(R Z2164 u110 110),Z3166,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1475 85),(R u79 Z2426 79),Z3769⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u44 44) u140 140),(R u36 Z1724 36),(R u120 Z2680 120),(R Z4021 u20 20)⟩,⟨Z883,(R u37 Z1960 37),(R u121 Z2934 121),Z4126⟩,⟨(R u85 Z1169 85),Z2217,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1169 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u96 Z1529 96),(R (R Z2485 u110 110) u128 128),Z3901⟩,⟨Z705,(R u36 Z1773 36),(R Z2776 u56 56),Z4041⟩,⟨(R Z959 u20 20),Z2011,(R u121 Z2978 121),Z4145⟩,⟨(R u96 Z1225 96),(R u37 Z2284 37),Z3325,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2347,Z3524⟩,⟨(R u65 Z434 65),(R u96 Z1584 96),Z2590,Z3952⟩,⟨(R u79 Z772 79),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2841 120),Z4081⟩,⟨(R u85 Z1066 85),Z2086,(R u57 Z3111 57),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1424 92),Z2411,Z3665⟩,⟨(R u12 Z521 12),(R (R u96 Z1656 96) u128 128),Z2643,Z3998⟩,⟨(R u96 (R u79 Z813 79) 96),(R u37 Z1908 37),(R (R u120 Z2911 120) u128 128),Z4102⟩,⟨(R u21 Z1133 21),(R Z2168 u110 110),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1493 85),Z2435,Z3816⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44) u140 140),Z1729,(R Z2697 u100 100),(R Z4026 u20 20)⟩,⟨(R Z904 u20 20),(R u37 Z1971 37),(R u121 Z2938 121),Z4131⟩,⟨Z1182,Z2221,(R Z3258 u128 128),Z1182⟩⟩,⟨⟨(R u79 Z334 79),(R u96 Z1537 96),(R u57 Z2490 57),Z3907⟩,⟨(R Z720 u110 110),Z1785,(R u120 Z2792 120),Z4045⟩,⟨Z971,(R u36 Z2029 36),(R u121 Z2982 121),Z4149⟩,⟨Z1235,(R u101 Z2316 101),Z3427,Z1235⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1339,Z2354,Z3604⟩,⟨Z455,(R u96 Z1588 96),Z2594,Z3958⟩,⟨(R u79 Z776 79),(R u101 Z1889 101),Z2851,Z4085⟩,⟨(R u21 Z1083 21),(R u121 Z2102 121),(R u121 Z3132 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R u92 Z1433 92) 96),(R u79 Z2415 79),Z3701⟩,⟨(R u79 Z550 79),(R u37 (R u1 Z1677 1) 37),Z2649,Z4007⟩,⟨(R u96 Z823 96),(R u101 Z1932 101),(R u57 Z2926 57),Z4117⟩,⟨(R u21 Z1143 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3205 u110 110) u128 128),(R u21 Z1143 21)⟩⟩,⟨⟨Z179,Z1507,Z2450,Z3823⟩,⟨(R u79 Z648 79),Z1756,(R u37 (R u21 Z2719 21) 37),(R Z4031 u20 20)⟩,⟨Z925,(R u101 Z1985 101),(R u121 Z2942 121),Z4135⟩,⟨(R u120 (R u96 Z1217 96) 120),Z2255,(R Z3262 u128 128),(R u120 (R u96 Z1217 96) 120)⟩⟩,⟨⟨(R Z349 u69 69),(R u96 Z1541 96),Z2541,Z3913⟩,⟨(R u79 Z751 79),Z1811,Z2796,Z4051⟩,⟨Z983,(R u120 Z2051 120),(R u121 Z3036 121),Z4156⟩,⟨(R u57 Z1248 57),Z2330,Z3488,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z1277 121),Z2340,Z3501⟩,⟨Z402,Z1553,(R (R Z2562 u58 58) u178 178),(R Z3943 u20 20)⟩,⟨(R u79 Z759 79),(R u36 Z1822 36),Z2824,Z4057⟩,⟨Z1038,Z2064,(R u121 Z3041 121),Z4161⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2390,Z3611⟩,⟨Z505,(R u79 Z1598 79),(R (R Z2618 u59 59) u179 179),Z3983⟩,⟨(R u12 Z795 12),(R u101 Z1895 101),(R u120 Z2897 120),Z4092⟩,⟨(R u85 Z1107 85),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z3150 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1452 21),(R u79 Z2421 79),Z3752⟩,⟨(R u79 Z557 79),(R u101 (R u65 Z1704 65) 101),Z2675,(R Z4017 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1957 u110 110),(R u121 Z2931 121),Z4123⟩,⟨(R u85 Z1166 85),Z2203,(R (R Z3210 u110 110) u128 128),(R u85 Z1166 85)⟩⟩,⟨⟨Z287,(R Z1521 u32 32),(R (R Z2482 u110 110) u128 128),Z3896⟩,⟨Z671,Z1765,(R u101 (R u85 Z2746 85) 101),Z4037⟩,⟨Z954,(R u101 Z1997 101),(R u121 Z2974 121),Z4141⟩,⟨(R u96 Z1222 96),Z2276,Z3321,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1293,Z2344,Z3519⟩,⟨Z406,(R (R Z1577 u15 15) u32 32),Z2586,Z3948⟩,⟨(R u79 Z767 79),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2838 120),Z4062⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),(R Z3099 u128 128),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1393,(R Z2406 u15 15),Z3644⟩,⟨(R u12 Z515 12),(R u96 (R u92 Z1638 92) 96),Z2639,Z3991⟩,⟨(R u79 Z807 79),Z1905,(R u120 Z2908 120),Z4099⟩,⟨Z1128,(R Z2165 u110 110),Z3168,Z1128⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1482 85),(R u79 Z2427 79),Z3774⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44) u140 140),(R u36 Z1726 36),(R u120 Z2684 120),(R Z4023 u20 20)⟩,⟨Z900,(R u37 Z1961 37),(R u121 Z2935 121),Z4127⟩,⟨(R u85 Z1170 85),Z2218,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1170 85)⟩⟩,⟨⟨Z300,(R u96 Z1530 96),(R Z2486 u128 128),Z3902⟩,⟨Z709,(R u36 Z1774 36),(R Z2777 u56 56),Z4042⟩,⟨Z968,(R u36 Z2016 36),(R u121 Z2979 121),Z4146⟩,⟨(R u120 (R u96 Z1226 96) 120),(R u37 Z2287 37),Z3326,(R u120 (R u96 Z1226 96) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2348,Z3525⟩,⟨(R u65 Z437 65),(R u96 (R u79 Z1585 79) 96),Z2591,Z3953⟩,⟨(R u79 Z773 79),(R u37 Z1878 37),(R u120 Z2842 120),Z4082⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2093 121),(R u57 Z3112 57),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z88,(R u96 (R u92 Z1425 92) 96),(R u79 Z2412 79),Z3666⟩,⟨(R u12 Z522 12),Z1659,Z2644,Z4000⟩,⟨(R u96 Z817 96),(R u37 Z1910 37),(R u57 Z2923 57),Z4114⟩,⟨(R u21 Z1140 21),(R Z2169 u110 110),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1496,Z2437,Z3817⟩,⟨(R (R Z642 u5 5) u15 15),Z1732,Z2700,(R Z4027 u20 20)⟩,⟨(R Z906 u20 20),(R u37 Z1972 37),(R u121 Z2939 121),Z4132⟩,⟨(R u96 Z1213 96),Z2222,(R Z3259 u128 128),(R u96 Z1213 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u96 Z1538 96),Z2511,Z3908⟩,⟨(R Z721 u110 110),Z1791,(R u120 Z2793 120),Z4047⟩,⟨Z972,(R u120 Z2045 120),(R u121 Z3026 121),Z4151⟩,⟨(R u57 Z1239 57),(R u101 Z2317 101),Z3428,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨Z35,Z1341,Z2382,Z3606⟩,⟨Z491,(R u96 (R u79 Z1589 79) 96),Z2606,Z3959⟩,⟨Z777,(R u101 Z1890 101),Z2858,Z4086⟩,⟨(R u21 Z1085 21),(R u121 Z2106 121),(R u121 Z3137 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 (R u92 Z1438 92) 96),Z2416,Z3703⟩,⟨(R u79 Z551 79),(R u37 (R u1 Z1678 1) 37),(R u36 Z2650 36),Z4008⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),(R u57 Z2927 57),Z4118⟩,⟨(R u21 Z1144 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3206 u128 128),(R u21 Z1144 21)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1517,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3825⟩,⟨Z654,Z1758,(R u37 (R u21 Z2720 21) 37),(R Z4032 u20 20)⟩,⟨Z927,(R u101 Z1986 101),(R u121 Z2943 121),Z4136⟩,⟨(R u120 Z1218 120),Z2261,Z3263,(R u120 Z1218 120)⟩⟩,⟨⟨Z353,(R u96 Z1542 96),Z2548,Z3915⟩,⟨(R u79 Z752 79),(R Z1813 u100 100),Z2797,Z4052⟩,⟨(R u92 Z1017 92),Z2052,(R u121 Z3037 121),Z4157⟩,⟨(R u57 Z1251 57),Z2332,Z3491,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1280 121),Z2341,Z3505⟩,⟨Z403,Z1566,(R (R Z2563 u58 58) u178 178),Z3944⟩,⟨(R u79 Z761 79),(R u36 Z1825 36),(R Z2829 u56 56),Z4058⟩,⟨(R u21 Z1050 21),(R u57 Z2067 57),Z3052,Z4165⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2394,Z3612⟩,⟨(R Z506 u76 76),(R u79 Z1599 79),(R (R Z2619 u59 59) u179 179),Z3984⟩,⟨(R (R Z801 u15 15) u32 32),(R u101 Z1896 101),(R u120 Z2901 120),Z4093⟩,⟨(R u85 Z1108 85),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3155,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1456 21),(R u79 Z2424 79),Z3755⟩,⟨(R Z562 u76 76),Z1712,Z2677,(R Z4018 u20 20)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1958,(R u121 Z2932 121),Z4124⟩,⟨(R u85 Z1167 85),Z2205,Z3211,(R u85 Z1167 85)⟩⟩,⟨⟨Z288,(R Z1524 u32 32),(R Z2483 u110 110),Z3899⟩,⟨Z674,(R u36 Z1770 36),Z2753,Z4039⟩,⟨Z956,(R u101 Z2000 101),(R u121 Z2975 121),Z4142⟩,⟨(R u120 (R u96 Z1223 96) 120),(R u37 Z2278 37),Z3322,(R u120 (R u96 Z1223 96) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2345,Z3521⟩,⟨(R u1 Z420 1),(R u96 (R u79 Z1582 79) 96),Z2588,Z3950⟩,⟨(R u79 Z769 79),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2839 120),Z4063⟩,⟨(R u85 Z1064 85),(R u57 Z2080 57),Z3105,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 (R u92 Z1421 92) 96),(R Z2408 u15 15),Z3661⟩,⟨(R u12 Z516 12),(R u96 (R u92 Z1643 92) 96),Z2641,Z3992⟩,⟨(R u96 (R u79 Z811 79) 96),(R u37 Z1906 37),(R (R u120 Z2909 120) u128 128),Z4100⟩,⟨Z1129,(R Z2166 u110 110),Z3178,Z1129⟩⟩,⟨⟨Z139,(R u85 Z1487 85),(R u79 Z2428 79),Z3810⟩,⟨(R (R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44) u140 140),(R u36 Z1727 36),(R u120 Z2686 120),(R Z4024 u20 20)⟩,⟨Z901,(R u37 Z1969 37),(R u121 Z2936 121),Z4128⟩,⟨(R u85 Z1171 85),Z2219,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1533,(R (R Z2487 u110 110) u128 128),Z3904⟩,⟨Z718,(R u36 Z1775 36),(R u120 Z2790 120),Z4043⟩,⟨Z969,(R u36 Z2022 36),(R u121 Z2980 121),Z4147⟩,⟨(R u120 Z1227 120),(R u37 Z2291 37),Z3327,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1325 92),Z2351,Z3598⟩,⟨(R u65 Z440 65),(R u96 Z1586 96),Z2592,Z3954⟩,⟨(R u79 Z774 79),(R u37 Z1879 37),Z2849,Z4083⟩,⟨Z1076,(R u121 Z2096 121),(R u57 Z3117 57),Z1076⟩⟩,⟨⟨(R u1 Z90 1),(R u96 (R u92 Z1427 92) 96),Z2413,Z3668⟩,⟨Z528,(R u37 (R u1 Z1666 1) 37),Z2645,Z4002⟩,⟨Z818,(R u37 Z1911 37),(R u57 Z2924 57),Z4115⟩,⟨(R u21 Z1141 21),Z2170,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1141 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1500,Z2439,Z3820⟩,⟨(R u79 Z645 79),Z1737,(R u37 (R u21 Z2710 21) 37),(R Z4028 u20 20)⟩,⟨Z922,(R u37 Z1974 37),(R u121 Z2940 121),Z4133⟩,⟨Z1214,Z2250,(R Z3260 u128 128),Z1214⟩⟩,⟨⟨(R u79 Z343 79),(R u96 Z1539 96),(R u121 Z2516 121),Z3909⟩,⟨(R Z722 u110 110),Z1808,(R u120 Z2794 120),Z4048⟩,⟨Z980,Z2046,(R u121 Z3027 121),Z4152⟩,⟨(R u57 Z1242 57),(R u101 Z2322 101),Z3443,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1358,Z2385,Z3608⟩,⟨Z492,(R u79 Z1591 79),Z2613,Z3960⟩,⟨(R u12 Z788 12),(R u101 Z1891 101),(R u120 Z2888 120),Z4087⟩,⟨(R u85 Z1103 85),Z2117,(R u121 Z3138 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u92 (R Z1444 u76 76) 92),(R u79 Z2417 79),Z3706⟩,⟨Z554,(R u101 (R u65 Z1692 65) 101),(R u36 Z2655 36),Z4012⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1937 101),(R u57 Z2928 57),Z4119⟩,⟨(R Z1154 u151 151),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3207 u110 110) u128 128),(R Z1154 u151 151)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1518,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u79 Z657 79),(R Z1760 u100 100),(R u101 (R u85 Z2736 85) 101),(R Z4033 u20 20)⟩,⟨Z930,(R u101 Z1987 101),(R u121 Z2944 121),Z4138⟩,⟨(R u96 Z1219 96),(R (R Z2273 u76 76) u100 100),Z3317,(R u96 Z1219 96)⟩⟩,⟨⟨(R Z378 u136 136),Z1544,Z2551,Z3916⟩,⟨(R u79 Z753 79),(R Z1814 u100 100),Z2804,Z4054⟩,⟨(R u92 Z1029 92),(R u120 Z2053 120),(R u121 Z3038 121),Z4158⟩,⟨(R u121 Z1265 121),Z2333,Z3495,(R u121 Z1265 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

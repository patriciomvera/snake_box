import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2742580 : Store4 := (node (node (node (node (node (lf 155653) (lf 810742502202318980) (lf 5839118407) (lf 1007667)) (node (lf 756688309946753156) (lf 11611185293) (lf 1712209) (lf 3350935)) (node (lf 12147925139) (lf 12282388627) (lf 15101305051) (lf 3309887)) (node (lf 10478164998020038606868) (lf 68723570860061) (lf 131957033582820) (lf 3482023))) (node (node (lf 10000343173) (lf 100616656707719) (lf 4765294601) (lf 16980599003)) (node (lf 1171471) (lf 11745419407) (lf 123709085556881) (lf 3293461)) (node (lf 47830433718279) (lf 846777897163571348) (lf 192420978049102) (lf 3490121)) (node (lf 10805797015) (lf 139100906021045) (lf 132507057823949) (lf 3383707))) (node (node (lf 10134560903) (lf 1333088032240467976) (lf 6241787981) (lf 141304224653501)) (node (lf 97316511015049) (lf 62126769446929) (lf 1728661) (lf 3309861)) (node (lf 14429905047) (lf 106115288719541) (lf 1603340847750594628) (lf 3178845)) (node (lf 15100813457) (lf 9298010295745849426076) (lf 16175194343) (lf 15100813457))) (node (node (lf 1677795333) (lf 1433773) (lf 8707854109071898083468) (lf 17248952513)) (node (lf 7748434236364146507923) (lf 132503030800529) (lf 745555) (lf 3391789)) (node (lf 6789122479188201341064) (lf 4228358203) (lf 1612349146651181094) (lf 3539301)) (node (lf 55528894341157) (lf 869298094524989600) (lf 1657386792661942320) (lf 55528894341157)))) (node (node (node (lf 1204357) (lf 30239724216359) (lf 5839052807) (lf 1666398938913718322)) (node (lf 86321394720901) (lf 15906218125) (lf 7583965261) (lf 3383707)) (node (lf 99516071190661) (lf 11363464594523139899412) (lf 15101305037) (lf 3473729)) (node (lf 86322065875085) (lf 35738221912093) (lf 1941613) (lf 3424627))) (node (node (lf 11074117765) (lf 127005875364007) (lf 180324605132808) (lf 16846119099)) (node (lf 113809185431687) (lf 1450033) (lf 1080978823360118928) (lf 3408153)) (node (lf 10256777044238822162438) (lf 1499191) (lf 193520556802128) (lf 3244363)) (node (lf 87971266216078) (lf 139101174472885) (lf 132507057627309) (lf 98966515908636))) (node (node (lf 11208351879) (lf 101716705222823) (lf 7315497029) (lf 1139548160517701820)) (node (lf 7674638256168252850316) (lf 132503030849705) (lf 120960373522580) (lf 3375401)) (node (lf 153933305790484) (lf 106115288719513) (lf 130307497681093) (lf 3318163)) (node (lf 106113677893777) (lf 1432179870104240174) (lf 16175194287) (lf 106113677893777))) (node (node (lf 2751602697) (lf 1417261) (lf 7449747535) (lf 141304224555201)) (node (lf 29139004465171) (lf 8855301943827497287824) (lf 16846119067) (lf 3391797)) (node (lf 10537361555) (lf 12685107379) (lf 128108608413863) (lf 3506535)) (node (lf 10773348927599102173188) (lf 1153027619828400288) (lf 132507192074417) (lf 10773348927599102173188)))) (node (node (node (lf 872488965) (lf 56628540203047) (lf 127008023109831) (lf 1859795)) (node (lf 112710479126669) (lf 4228259887) (lf 6510223377) (lf 3457297)) (node (lf 10537312389) (lf 11363464594523139899412) (lf 139103322218653) (lf 3178821)) (node (lf 103914386137229) (lf 68723570810925) (lf 68727060930637) (lf 3219847))) (node (node (lf 7231862348606289805445) (lf 1035927981531660455) (lf 745549) (lf 1711436586065690716)) (node (lf 13892706439) (lf 62126769446959) (lf 6107619411) (lf 3522841)) (node (lf 12282175639) (lf 1396146124410372118) (lf 1153045214430625952) (lf 3391821)) (node (lf 10335993998) (lf 103915996946589) (lf 1080994217999302828) (lf 1490998))) (node (node (lf 13356032135) (lf 6789194545579406164104) (lf 14832771277) (lf 17181917422)) (node (lf 1543675923) (lf 106114751766697) (lf 14430036119) (lf 3506473)) (node (lf 101715094462613) (lf 101716973658265) (lf 1062977070778040516) (lf 3473761)) (node (lf 123708011454617) (lf 175926223028284) (lf 16040714415) (lf 123708011454617))) (node (node (lf 92918464454791) (lf 7315267629) (lf 909391) (lf 3187075)) (node (lf 29139004465157) (lf 3959857203) (lf 53332555816989) (lf 3522869)) (node (lf 14698111123) (lf 16845856923) (lf 1071984270166999206) (lf 3211631)) (node (lf 125905692598437) (lf 5167947781) (lf 9445818464107210014928) (lf 125905692598437)))) (node (node (node (lf 2483200005) (lf 10847144912193109417990) (lf 126458200178887) (lf 2056315)) (node (lf 112711552966797) (lf 4228243471) (lf 132506252353743) (lf 3490067)) (node (lf 1237015) (lf 103916265447589) (lf 139103053652125) (lf 3375433)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 68726792233005) (lf 3441021))) (node (node (lf 4764803079) (lf 26940786663461) (lf 1794255) (lf 1711436585126035516)) (node (lf 10035244958226898321416) (lf 62126769446957) (lf 1794259) (lf 3490077)) (node (lf 14429642899) (lf 101167352135830) (lf 15436906723) (lf 3408215)) (node (lf 15100813469) (lf 7084401006900703232156) (lf 62129856897103) (lf 1867876))) (node (node (lf 22541666164743) (lf 8560118009301034123400) (lf 13758931085) (lf 17249050865)) (node (lf 10403094675) (lf 132504104607917) (lf 1843353) (lf 3244331)) (node (lf 12416393367) (lf 833265998702641304) (lf 1062977070777794724) (lf 3391845)) (node (lf 29140078370853) (lf 106115557105825) (lf 1657386792662171728) (lf 29140078370853))) (node (node (lf 92919001325701) (lf 12685025453) (lf 16040714439) (lf 3260675)) (node (lf 99516071190675) (lf 12282405043) (lf 68725987057693) (lf 3506487)) (node (lf 33537050976269) (lf 35738222026781) (lf 132506789404901) (lf 3375473)) (node (lf 99517413499013) (lf 13758931077) (lf 9445818464106941382832) (lf 99517413499013))))) (node (node (node (node (lf 155655) (lf 1026915284316102788) (lf 6912860231) (lf 811091)) (node (lf 1155085) (lf 15906218149) (lf 6510223439) (lf 3416479)) (node (lf 86321931657349) (lf 837769598330101906) (lf 16980353243) (lf 3375425)) (node (lf 10478164998020038606860) (lf 35738221977645) (lf 128108541542568) (lf 3506545))) (node (node (lf 11074084997) (lf 127005875314855) (lf 5436383241) (lf 16980598971)) (node (lf 1216014783430647814) (lf 16040452263) (lf 132505178579089) (lf 3277079)) (node (lf 47832447000599) (lf 828761849185206420) (lf 192420575363150) (lf 3539273)) (node (lf 10805797007) (lf 139100906021021) (lf 132507057823917) (lf 92368640737296))) (node (node (lf 11208302727) (lf 1333091880732508168) (lf 7315529805) (lf 1153060609606910172)) (node (lf 6493974569610265067656) (lf 91882494582086001678942224) (lf 1810629) (lf 3211559)) (node (lf 118209782145159) (lf 101717107974313) (lf 1603340847750594596) (lf 3277149)) (node (lf 15101075617) (lf 9298023808193998979228) (lf 132507192058063) (lf 15101075617))) (node (node (lf 2751537157) (lf 1532077) (lf 1695823) (lf 17248821441)) (node (lf 1220629) (lf 132504104607889) (lf 745499) (lf 3178801)) (node (lf 1269787) (lf 8254890043) (lf 1612345298024710182) (lf 3359079)) (node (lf 55528894275589) (lf 1153027620096901296) (lf 1657386792527724592) (lf 55528894275589)))) (node (node (node (lf 1204359) (lf 30239321546759) (lf 6912794631) (lf 2056419)) (node (lf 95117487743109) (lf 8707709976289488437388) (lf 5436448785) (lf 3211529)) (node (lf 10268876933) (lf 1387141674136125476) (lf 16980386013) (lf 3506497)) (node (lf 103914386186381) (lf 68723839311917) (lf 68727060930661) (lf 3252619))) (node (node (lf 13221601413) (lf 127005338427527) (lf 180325276237832) (lf 2072701)) (node (lf 11745239183) (lf 35737416622121) (lf 1080987069898670224) (lf 3424537)) (node (lf 10268893331) (lf 34638307581975) (lf 17248821457) (lf 3260747)) (node (lf 10738679958) (lf 106115557073053) (lf 139104127590605) (lf 1277980))) (node (node (lf 13355835527) (lf 128104984289445) (lf 7315628109) (lf 1153060608667254972)) (node (lf 7674638256168252850312) (lf 106114751783057) (lf 1761367) (lf 3408169)) (node (lf 1261021641035644936) (lf 101717107875993) (lf 125909316706469) (lf 3375457)) (node (lf 123705863938193) (lf 1432179320012849198) (lf 132507191861423) (lf 123705863938193))) (node (node (lf 2751668233) (lf 3288703013) (lf 5436465167) (lf 141303419248833)) (node (lf 15944596496389) (lf 8855301943827363070096) (lf 1126020867820241050) (lf 3424565)) (node (lf 12550643867) (lf 12685107355) (lf 131407143526599) (lf 3539303)) (node (lf 10773348927599370608644) (lf 9445602263833815416992) (lf 141303419363537) (lf 10773348927599370608644)))) (node (node (node (lf 1409359877) (lf 56628540137479) (lf 118211393151111) (lf 1859763)) (node (lf 112711552868493) (lf 7449485359) (lf 7583965201) (lf 3490065)) (node (lf 12147990677) (lf 1387141674136010772) (lf 16980353229) (lf 3227973)) (node (lf 121508719730829) (lf 68723570810909) (lf 68727060930605) (lf 3375485))) (node (node (lf 1105927) (lf 1035923583082487942) (lf 181425459019852) (lf 1711436586065690684)) (node (lf 13892968591) (lf 35737416605737) (lf 5839151123) (lf 3293467)) (node (lf 14429659287) (lf 1396149973036613654) (lf 1859683) (lf 3178833)) (node (lf 10805813401) (lf 139100905971885) (lf 1135039063399170220) (lf 1572928))) (node (node (lf 7305658333200028598407) (lf 8560118009301034123428) (lf 15906513101) (lf 2097402)) (node (lf 1812127763) (lf 97318390276241) (lf 118211594469526) (lf 3522857)) (node (lf 10268893333) (lf 106115288604825) (lf 1062977070778040484) (lf 3490145)) (node (lf 123708011454609) (lf 175926223028272) (lf 1080995317645164718) (lf 123708011454609))) (node (node (lf 92919001325703) (lf 7315234853) (lf 14027448519) (lf 3195139)) (node (lf 10182728842672787832836) (lf 3959873587) (lf 68725718605853) (lf 3359031)) (node (lf 14698373275) (lf 1126003273486450842) (lf 1044962122311188646) (lf 3285391)) (node (lf 99517145063557) (lf 6778560517) (lf 9445818464107210014896) (lf 99517145063557)))) (node (node (node (lf 4630683653) (lf 100617059377319) (lf 117661570228358) (lf 8389615707)) (node (lf 774704907479523460) (lf 7449600047) (lf 123709085573265) (lf 3178773)) (node (lf 30238247673875) (lf 103916265447573) (lf 9298167940976811278492) (lf 3408201)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 13429734148748914294828) (lf 3473789))) (node (node (lf 2617434119) (lf 22542605918217) (lf 14631420108) (lf 139105067180253)) (node (lf 10035389090457605750792) (lf 35737416572945) (lf 1728659) (lf 3522845)) (node (lf 118209782145171) (lf 828762948696850582) (lf 1876069) (lf 3424599)) (node (lf 10805780625) (lf 9298023808194401697964) (lf 62129856897071) (lf 1884262))) (node (node (lf 1677795335) (lf 8560118009301034107016) (lf 15906611405) (lf 17249050849)) (node (lf 10403111059) (lf 132503030833297) (lf 15034138776) (lf 3260715)) (node (lf 10805780617) (lf 864792845495894168) (lf 1892455) (lf 3424613)) (node (lf 29139809902597) (lf 141300197728433) (lf 1657386792662171696) (lf 29139809902597))) (node (node (lf 92919001391241) (lf 11879686285) (lf 13893165199) (lf 3293443)) (node (lf 10268876947) (lf 12550840499) (lf 68725718491165) (lf 3522871)) (node (lf 51129237020685) (lf 68723839311931) (lf 128108608659625) (lf 3408241)) (node (lf 125906229502117) (lf 15369543813) (lf 9445818463007429755056) (lf 125906229502117))))) (node (node (node (node (lf 141838207991812) (lf 1026919682362613892) (lf 5302181895) (lf 811059)) (node (lf 42333143965709) (lf 12684992653) (lf 7583965263) (lf 3514795)) (node (lf 99516339658901) (lf 1482805) (lf 14832853149) (lf 3408193)) (node (lf 10478164998020038557708) (lf 35738221977629) (lf 131957033582760) (lf 3539313))) (node (node (lf 13221568645) (lf 127004935774343) (lf 180325276237892) (lf 2056411)) (node (lf 9731956871) (lf 16040452239) (lf 132506252353681) (lf 3293463)) (node (lf 47832446984211) (lf 846776247694688404) (lf 1843297) (lf 3162443)) (node (lf 10403111055) (lf 106115557138605) (lf 139104396091597) (lf 1179664))) (node (node (lf 13355786375) (lf 1333091880732491784) (lf 5436448781) (lf 1153060609606910140)) (node (lf 7674566190327676371080) (lf 106114751783081) (lf 1810581) (lf 3227943)) (node (lf 7896026202252887867526) (lf 101717107974297) (lf 1603336999258325028) (lf 3211615)) (node (lf 88521223381137) (lf 35738356244535) (lf 132507192058031) (lf 88521223381137))) (node (node (lf 22541666230281) (lf 1532079) (lf 5436465223) (lf 141304224686305)) (node (lf 15944596496403) (lf 8855301943827497320616) (lf 16846135515) (lf 3227955)) (node (lf 1270064576834273307) (lf 4228341811) (lf 1612349146650951718) (lf 3408231)) (node (lf 10773132750418941878276) (lf 1153027620096901280) (lf 141303419363565) (lf 10773132750418941878276)))) (node (node (node (lf 9798992004) (lf 56628540153895) (lf 56630687948871) (lf 2056403)) (node (lf 112709673787525) (lf 1433647) (lf 62128917192781) (lf 3293455)) (node (lf 12147957909) (lf 1387141674136125460) (lf 15101304989) (lf 3522881)) (node (lf 121506572230797) (lf 68723839311901) (lf 62129722662989) (lf 3449251))) (node (node (lf 11074183301) (lf 127005875298439) (lf 180325276221448) (lf 68727732019293)) (node (lf 13892722831) (lf 62125695688745) (lf 1080987069898653840) (lf 3473689)) (node (lf 100615582834835) (lf 1396149973036711974) (lf 15101206689) (lf 3293515)) (node (lf 10738679950) (lf 139101174472877) (lf 139104127590573) (lf 1376296))) (node (node (lf 11208417415) (lf 128105521160357) (lf 100344827939109294114897932) (lf 17249034479)) (node (lf 7674638256168252833928) (lf 132504104607919) (lf 5839052823) (lf 3424553)) (node (lf 153933305790472) (lf 106115288703145) (lf 130307766132933) (lf 3408225)) (node (lf 123708011454621) (lf 1581121) (lf 16040911055) (lf 123708011454621))) (node (node (lf 79790579942186610048679940) (lf 4094042157) (lf 647239) (lf 1157563658807279808)) (node (lf 29139004497941) (lf 1466419) (lf 1810525) (lf 3473717)) (node (lf 14698127515) (lf 16845873339) (lf 131407143297191) (lf 3178861)) (node (lf 99517413531813) (lf 1613893) (lf 141303419363505) (lf 99517413531813)))) (node (node (node (lf 4630585349) (lf 10846928735012546469894) (lf 127007486173319) (lf 1728691)) (node (lf 95118293049477) (lf 4228243495) (lf 62128917192721) (lf 3522833)) (node (lf 12147925125) (lf 101716973740197) (lf 14832738461) (lf 3293509)) (node (lf 6936696433977169445004) (lf 68723570745373) (lf 68726792429645) (lf 3391869))) (node (node (lf 1543577607) (lf 1035927981531652230) (lf 1695949) (lf 1711436586065559612)) (node (lf 927837190414786694) (lf 62125695672361) (lf 1522266157846519826) (lf 3391773)) (node (lf 100615582834823) (lf 101717107859607) (lf 6913040483) (lf 3342675)) (node (lf 10805813393) (lf 139100905971869) (lf 1135037413527748780) (lf 1753174))) (node (node (lf 1122313) (lf 8560081976655523119240) (lf 14027432077) (lf 2097390)) (node (lf 82814444134824463330082835) (lf 132503030833321) (lf 1843415) (lf 3162411)) (node (lf 101715094462601) (lf 864792845495992488) (lf 1044961022799544484) (lf 3514795)) (node (lf 8265006124671490523280) (lf 175926223011888) (lf 1974385) (lf 8265006124671490523280))) (node (node (lf 84122371432581) (lf 90673421238059478307602444) (lf 16040730831) (lf 3227907)) (node (lf 10182836931262867980292) (lf 3691405331) (lf 68725987057741) (lf 3408183)) (node (lf 981886983818403986) (lf 1548349) (lf 1071984270166769830) (lf 3309935)) (node (lf 125906229469349) (lf 1459221259950268420) (lf 8892402629997261095088) (lf 125906229469349)))) (node (node (node (lf 4630814725) (lf 96218610196615) (lf 126457663250566) (lf 8389615675)) (node (lf 918828891648401540) (lf 11879702695) (lf 132505178595473) (lf 3227925)) (node (lf 47830433718291) (lf 103915996881045) (lf 6510305367) (lf 3424585)) (node (lf 8117414155484147122316) (lf 139101174472891) (lf 13429788191944442740780) (lf 3506557))) (node (node (lf 4764917767) (lf 26940786647049) (lf 1679437) (lf 139105067180221)) (node (lf 10035389090457605734408) (lf 62126769446953) (lf 14698602707) (lf 3178789)) (node (lf 12282159239) (lf 101167352037526) (lf 55531981545509) (lf 3473751)) (node (lf 12953329817) (lf 9298023808194401697948) (lf 1648379043718479918) (lf 1966192))) (node (node (lf 1140924421) (lf 385069) (lf 14832738445) (lf 17249050817)) (node (lf 12013756563) (lf 106114751733905) (lf 1794139) (lf 3309867)) (node (lf 12416458905) (lf 864792845361676440) (lf 61029808136231) (lf 3457381)) (node (lf 55528894308389) (lf 141300197728417) (lf 13577312605488510795824) (lf 55528894308389))) (node (node (lf 756688309476966532) (lf 15906250925) (lf 16040714383) (lf 3318163)) (node (lf 99516339626131) (lf 12148170899) (lf 12839366271999406604316) (lf 3178813)) (node (lf 51131384569877) (lf 33539064504349) (lf 132506789404841) (lf 3441009)) (node (lf 125905692565637) (lf 125358017388676) (lf 1007715) (lf 125905692565637))))) (node (node (node (node (lf 1106053) (lf 1368103) (lf 6912925767) (lf 679987)) (node (lf 24740957888517) (lf 15906349229) (lf 6510223437) (lf 3547567)) (node (lf 10537345173) (lf 33538661720085) (lf 139103053766813) (lf 3440961)) (node (lf 88521223397525) (lf 68723839311925) (lf 131957033566376) (lf 3391859))) (node (node (lf 10000375941) (lf 100617059360903) (lf 1477224662940811272) (lf 2056379)) (node (lf 96216999387271) (lf 1071953480082833550) (lf 1080987069898670284) (lf 3375385)) (node (lf 47832446984199) (lf 846777897163456660) (lf 6510321745) (lf 3195211)) (node (lf 87971266216078) (lf 106115557138589) (lf 139104396091565) (lf 1245208))) (node (node (lf 10134610055) (lf 97318121824421) (lf 6241755205) (lf 1153060609606779068)) (node (lf 7674638247921714299016) (lf 97318524493969) (lf 1613973) (lf 3309863)) (node (lf 1253401) (lf 106115288719529) (lf 1603340847750348836) (lf 3293535)) (node (lf 106113677893785) (lf 35738356211759) (lf 16175194319) (lf 106113677893785))) (node (node (lf 1677860873) (lf 12483674284) (lf 663631) (lf 141304224686273)) (node (lf 29138736029715) (lf 8855234388183685070992) (lf 14832853147) (lf 3375413)) (node (lf 1270064576834265106) (lf 4228341787) (lf 131407277777095) (lf 3457383)) (node (lf 10773348923201055662084) (lf 1153027620096835744) (lf 141303419363561) (lf 10773348923201055662084)))) (node (node (node (lf 1089541) (lf 56627600613383) (lf 56630687883271) (lf 2056371)) (node (lf 95118293082253) (lf 3288719399) (lf 7584096337) (lf 3440913)) (node (lf 99516339626117) (lf 1387137825643986964) (lf 123709890863261) (lf 3547567)) (node (lf 88521223348365) (lf 33538661785629) (lf 62129722662957) (lf 3187075))) (node (node (lf 13221798021) (lf 819750800968704134) (lf 647245) (lf 68726792364093)) (node (lf 11745222791) (lf 35737416622097) (lf 1728595) (lf 3490073)) (node (lf 10268893319) (lf 1396149973036711958) (lf 17248821409) (lf 3342667)) (node (lf 10738647182) (lf 139101174472861) (lf 130307497500845) (lf 1474612))) (node (node (lf 13355901063) (lf 128104447385737) (lf 14027432133) (lf 17181917422)) (node (lf 1204243) (lf 132503030849681) (lf 1540278906820018198) (lf 3457321)) (node (lf 153933305774088) (lf 106115288703129) (lf 130307497435301) (lf 3440993)) (node (lf 106113677861009) (lf 1441187619047702576) (lf 16040911023) (lf 106113677861009))) (node (node (lf 84122371432583) (lf 3288702989) (lf 7449731143) (lf 3162371)) (node (lf 29138736029701) (lf 3691421747) (lf 68725987057755) (lf 3506485)) (node (lf 12550627475) (lf 12550824091) (lf 1071984270166999238) (lf 3309933)) (node (lf 95119098552453) (lf 6778626117) (lf 141303419314353) (lf 95119098552453)))) (node (node (node (lf 2483134469) (lf 10847144907794660253702) (lf 127008023044231) (lf 137454121795762)) (node (lf 112710479093893) (lf 7449468967) (lf 101553901350691461298487312) (lf 3358995)) (node (lf 6641530511650192507012) (lf 103915996995749) (lf 16980353181) (lf 3342661)) (node (lf 8117288054694580748428) (lf 95507501207548606221221916) (lf 68726792429613) (lf 3416479))) (node (node (lf 2617319431) (lf 1384489) (lf 1794253) (lf 14020088513050138345532)) (node (lf 1187857) (lf 35737416605713) (lf 1761491) (lf 3440925)) (node (lf 12282159251) (lf 101167352135846) (lf 15504023779) (lf 3359063)) (node (lf 12953329821) (lf 139100905906333) (lf 1957999) (lf 1835104))) (node (node (lf 1140924423) (lf 8560118005452542083208) (lf 15906480325) (lf 2048238)) (node (lf 10134659219) (lf 106114751766673) (lf 1761433) (lf 3195179)) (node (lf 10268893321) (lf 864792845495992472) (lf 1062975421309026468) (lf 3539297)) (node (lf 1351717) (lf 141300197728441) (lf 62129856946225) (lf 1351717))) (node (node (lf 92918464454789) (lf 11879686309) (lf 14027448463) (lf 3252619)) (node (lf 86321931657363) (lf 11289668611578937106450) (lf 53332555702301) (lf 3473719)) (node (lf 1286173) (lf 35738222026805) (lf 1071983720075411622) (lf 3342703)) (node (lf 125905424130181) (lf 15369609413) (lf 9445818464107209818288) (lf 125905424130181)))) (node (node (node (lf 9463472261) (lf 127005338443943) (lf 126458200121478) (lf 2072827)) (node (lf 918828892453707908) (lf 16040468655) (lf 132506252353741) (lf 3277077)) (node (lf 30238247673863) (lf 846777897163571364) (lf 6510272591) (lf 3457353)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 139104396091621) (lf 3539325))) (node (node (lf 9597689991) (lf 1333091880732508196) (lf 5436448837) (lf 141304224653533)) (node (lf 97316511015053) (lf 62125695639569) (lf 14430134419) (lf 3227941)) (node (lf 14429642887) (lf 100617260679318) (lf 59930162274341) (lf 3490135)) (node (lf 12953329809) (lf 9298023808194401632412) (lf 1648378493358686254) (lf 2064508))) (node (node (lf 22541666164741) (lf 163831125229612) (lf 15906480269) (lf 17248952545)) (node (lf 14161240211) (lf 132504104607913) (lf 761947) (lf 3326251)) (node (lf 12416393353) (lf 1531963) (lf 1612349146651181126) (lf 3506533)) (node (lf 55528088969221) (lf 141300197695665) (lf 13577312605488510795824) (lf 55528088969221))) (node (node (lf 756688309946753158) (lf 12684992677) (lf 1071971074416623758) (lf 3326211)) (node (lf 10537312403) (lf 12550856883) (lf 12839492372788972978204) (lf 3277119)) (node (lf 10478020865789331144716) (lf 68723570860085) (lf 132506789388457) (lf 3457393)) (node (lf 125906229436549) (lf 1630279) (lf 1007699) (lf 125906229436549))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe1432485170f55 0x1e343a747c186ea 0xce23e2c6ab0f87 0x1e5c3ac47c785f2) (w 0x2723e4c77b0eb3 0x1e8439b47cb88b2 0x1f363d086f28e6f 0x52419787cf8d4e)) (q (w 0x1e5c3ca47d185de 0x123eac74d0fa7 0x2d23ebc05900be 0x184c2b847d9854a) (w 0x1f7639b86a68fb7 0x1dea3efc61f0c85 0x3b418647e18fa6 0x1f9630383850fc7))) (q (q (w 0x1f9e18082ff02e9 0x1ad23f4c5350abd 0x1fae3a686b58f2e 0x1fb630f865d0c8d) (w 0x1fbe3db81c30f65 0x614375878d0d6d 0x1c1235bc38f0612 0x1e4439347f18f2e)) (q (w 0xd4e1a987ac8fe7 0x187c32347f58f66 0x1fe61d487ec8fef 0x1baa3fdc3510f59) (w 0x19743d946eb8f1a 0x1cf23ffc7bf0ffb 0x1d4a39ec7670f02 0x1d9e38587538eaa)))) (q (q (q (w 0x1eba400c7f10dd1 0x187c32247fb8ff6 0x201632d87f69007 0x1ea2403c7cd0e05) (w 0xb4413347a9821a 0x13b42c486489013 0xc2617783089017 0x20363b187a10ef1)) (q (w 0x192a407c10d0f5d 0x19f435248118b3e 0x1a1634286b88cfb 0x1cb2352c7c90bc5) (w 0x97c21986dd0e92 0x204e2e482668d73 0x205608082fd0641 0xfa240bc1010019))) (q (q (w 0x1a0436f4819837a 0x88419e46df84be 0x20761da86469037 0x1ba23d4c1070f51) (w 0x1694325481f8f2e 0x1d5437748218a32 0x209640083d49047 0x17c2413c7a10ec5)) (q (w 0x185419d48298b3e 0x20b631084ea9057 0x97a417c1bd02c1 0x142c40246dd8dba) (w 0x1446288881c900b 0xf4240ec1c3035d 0x1bcc1984831900e 0x1bac3cc46898d12))))) (q (q (q (q (w 0x1bce3c687988dd7 0x205a419c6eb0c69 0x20041864817822a 0x1fc63f88794906b) (w 0x1e5c365483787a2 0x1e3438348398dd2 0x20d41ea483b8d9a 0x18a63148616907b)) (q (w 0x1cea41fc8330615 0x1e3438e473b8f1a 0x10ac421c74f1083 0x211e30f864e908b) (w 0x1436c878b0ce9 0x212e1d982669093 0x1df4426c78d0d99 0x214627684c8909f))) (q (q (w 0x195a425c3a11095 0x1f5431a48538c1e 0xbbc18548558a52 0x2166313865690af) (w 0xc8a42dc5fd0a85 0x141c275485d85f2 0xbbc196485f82da 0xe8c1db826690c3)) (q (w 0xede340867e8747 0x185a33fc2fd01c1 0x1d5439f468185fe 0x8fa431c6f90e7f) (w 0xbfc133486583ba 0x21a63ea852890cf 0x18d2435c76707a1 0x20041e84837906e)))) (q (q (q (w 0x14a2437c30d10db 0x16a421d4871891e 0x17ce2fc85f308e6 0x21ce2fc827d0be1) (w 0x8ba2dac5f10b6a 0x99a124c29d0492 0x1fc431945f18c4e 0x21de1c383d510eb)) (q (w 0x18ca431c8630661 0x1d5439048798b26 0x10ac43ec6d110f7 0xaf4247887f8486) (w 0x175e2eb86329103 0xfa2358c6870d61 0x19d40024883836e 0x5ac0d548858cee))) (q (q (w 0x18a625e8628910f 0xce2444c06b0851 0xc7a445c22910ce 0x1f0c366488d85f2) (w 0x1b4e34386d28d9b 0x99a37dc6870df5 0x123c21547c3843e 0x66e0b5819a911f)) (q (w 0x97a448c6870de1 0x210c29448499092 0x224e24784249087 0x150236cc6d904bd) (w 0x1ca421948958bfa 0x225e1cc82668e53 0x22661d8839f04cd 0x1dfa44dc7f10c71)))))) (q (q (q (q (q (w 0x22763a8877f8f02 0x223a44fc5290bc6 0x13aa450c48f1086 0x228e31284eb82da) (w 0x229637487970d51 0x2192453c7590e35 0x1a1c3c24865857a 0x1f2343c70d0bc6)) (q (w 0x9fc19048a98046 0x1c7e3c0871e9157 0x37418148ad8d5a 0xc0e456814e81bb) (w 0x223a457c089033d 0x14a2181c06b0606 0x22ce0a788b18f8a 0x19d633b86750fad))) (q (q (w 0x53233bc5ad0aa5 0x19bc00247cf8f9e 0x5a40d5466f8ce2 0x1f5e38283d48ce3) (w 0x1ab4367c7810d9d 0x218e43184ce916b 0x53245bc6250cad 0x1e3435548b9823e)) (q (w 0x52445dc7070d57 0x22fe452830e917b 0x1840a748c1829e 0x23161fd85549187) (w 0x532463c06b0299 0x232e1ea88c99176 0x3bc0a748cd80d6 0x23460ee8240919f)))) (q (q (q (w 0x662418c83110c1 0x23c06448d382d2 0xc34300863491ab 0x1a0c374879511af) (w 0x1ba61c388308d07 0x1e5635788230619 0x322411c8ad0299 0x38c264483185b6)) (q (w 0xc0430b48ad861a 0x5a407048d98976 0x235a46ec0ff11b7 0x129a46bc79d0dde) (w 0x71406180cb0122 0x23863b3852891bf 0x1d406248e387a6 0x1b263d086c891cb))) (q (q (w 0x662473c07b0195 0x21b418548e982da 0x23ae2c5863090db 0xdc61b8836f0c2d) (w 0x148c21987f30e89 0x23b604488e48fe7 0x2d21ddc36b0775 0xaec1ea40b58542)) (q (w 0x225e1d2889691df 0xf0a473c2e111cd 0xcca1dec3bd04c6 0xf521e1c3d3100e) (w 0xe341ea4807917a 0x23c63028542917b 0x1e34378875b061e 0x1bc63cf87990e1e))))) (q (q (q (q (w 0x1ac12188b5029d 0x23d6035824291e7 0x23de26786030abd 0xfa41f282cb112d) (w 0x23ee249842a91f3 0x15ca47ec0ab0195 0x23c0cf48ff8a6e 0x240e2e782669203)) (q (w 0xf9414f827905cd 0x1bcc3ad490587d2 0x241e09d800c8de7 0x99a484c4b902e9) (w 0xc7a485c39b0756 0x243613182fb0406 0x243e02780510675 0x158a488c281033d))) (q (q (w 0x14dc2b849138c06 0x245e3c6877c922b 0xc8a48cc7c90bb5 0x1e343ad491b821a) (w 0x247637985428eb7 0x18ca364c6c90ec5 0xffc2bb47638b16 0x1d763c0875c923f)) (q (w 0x1c72490c10d0641 0x10b42f1871d922e 0x248e0348493122f 0x133a492c29d07d1) (w 0x5ac1b949139226 0x24a6285864a924f 0x24ae0108023064d 0x1912496c16b0331)))) (q (q (q (w 0x1142b9492f8b3e 0x1d54390842a9263 0x18c43f085e28e43 0x24ce309831e8fc3) (w 0x10b249ac3ed0859 0x184c19149378926 0x24ee22f809e9273 0x155a1dbc3b70009)) (q (w 0x1a4216493d84fa 0x25061668896927f 0x332492c925066d 0x2ac0d749438052) (w 0x251e13283be928b 0x19424a4c1ff0645 0xa8c19b494b8b6e 0x253e30f8651129b))) (q (q (w 0x15824a8c71d0855 0x22ac19149538a6a 0x1c36387870c9157 0x255619e82a1035d) (w 0x67a4abc4930bc5 0x14d42b149598052 0x9dc172495b880e 0xbe44a7884a85cb)) (q (w 0x10c02480c2929f 0x257e0e183e892bb 0x99a4b0c29f0be1 0xf021cec3ad073a) (w 0x15ba1e0c26104ca 0x17242f849638a6e 0x194a4b2c6550ca6 0x1c341e949678c32))))))) (q (q (q (q (q (q (w 0xbe4098833892d3 0xfa44a083e492d7 0x25b630585569283 0x17c4329496f8c86) (w 0xa4140820292e3 0x1f6623e87d892e7 0x2d23e5c02b0f95 0xdbc06e40b58092)) (q (w 0xdbe1a087c681bb 0x23b24b5c34512d5 0xafc49148ed838a 0x19ee33d80049247) (w 0x12339c6730009 0x1a5c06a40058cf2 0x35634c80d48cf3 0x97a34bc6d504bd))) (q (q (w 0x1b6c12f46998dae 0x9d6370827484bf 0x10ca17bc6e505ed 0x1c9c21946d58e4a) (w 0x1b6e39584328daf 0x10ca370c72d0865 0x1cc422644338e5e 0x12d639a84b4889b)) (q (w 0x1822372c7870c11 0x1e8433c46098f12 0x9d63cb82748cf3 0x1b92226c7970899) (w 0x1e0434846e58f2e 0x18263c686088d23 0x1aba349c7550d25 0x1d5406a46af8eaa)))) (q (q (q (w 0x1aee38786ba81ab 0x1a5a34ac70f0d29 0x1e3c36a46978f1e 0x19ce3c886728dab) (w 0x1b5a34cc7910d31 0x1e2c34e46d78f22 0x1afe3c586be8d3b 0x1c4a362c78b0d89)) (q (w 0x1e2c17b470f8f16 0x163b9800485ef 0x1b6a12fc77304bd 0x1d2434646db8ee6) (w 0x1a863a486a08d1b 0x1c52359c7490d65 0x1d243a347138e92 0x19ee3a4867a8e2b))) (q (q (w 0xcf2370c7490dc1 0x8c10147259116 0x32393c3231156 0xc2a395c135025a) (w 0x1e64448875b11e2 0x7742c586330f3e 0x1cbe11185728e5b 0x189c45583bf0641)) (q (w 0x162c4ab47318c1e 0x122c22647358582 0x165427d83ef010a 0x11360f98322810b) (w 0x2582245c84f0bc5 0x1d742a1474784f2 0x1cb418585fd0dda 0xc2a3a4c58b03ba))))) (q (q (q (q (w 0x18043a44755904a 0xb418f472d8e5a 0x67a016c90d05f6 0x1dce193874992e6) (w 0x1f4c2a185fd0c61 0x123c21647818eb2 0x1e26421842c8f0f 0xa0e22d82830b61)) (q (w 0xc823c5c61f0ca5 0x99a016c2fb005a 0x22123c6c2d70596 0x16342ec478f8236) (w 0x1e5e075814e8f23 0x178a3d0c20d12a5 0x249a405c5291016 0xcac121482585f6))) (q (q (w 0xaf41ea4843829a 0x188425e885e909f 0x222e358878490bf 0xbf425f813901c1) (w 0x1e92070c0fd02d2 0x1ac442148f18f1a 0x1435148438da6 0x1dbc2ce46a38252)) (q (w 0xbd4197459d8dc2 0x254e1a0888c921b 0xc924abc45b0b61 0x191a4b0c0e303ae) (w 0x2940d749758c46 0x9124bcc00d12ef 0x2134355814f12c2 0x16002869e92f7)))) (q (q (q (w 0x27a34fc2770405 0x3940a4497d88b2 0x19d436c497f8236 0xf4c1e283c71086) (w 0x25fc38683d50712 0x8342b146758d62 0x260e22d86469303 0x191c22d85030875)) (q (w 0x10b24c2c61f1006 0xfb448b49878e3a 0x44c32484c90b12 0x1ffc3c549898a2e) (w 0x263631586751317 0x26343ab87851015 0x1ac24789890f56 0x202a4c4c4b70c3e))) (q (q (w 0x123c4bd874f0efa 0x1ec417c861f00d6 0x19ea4c4c7b51312 0x222c2ee498d81ca) (w 0x91429f85e28bbb 0x1ee4035848f085a 0x1c2442688410efe 0xea43d983d50e0e)) (q (w 0xcc24c4c98906ea 0x19743c5498f8416 0x264e09f89769323 0x1e3a4cac48d0a51) (w 0x38c428478f823e 0x53c29483ed10a3 0x265e035848f085a 0x18ac4c482bd1315)))))) (q (q (q (q (q (w 0x1a5c37e83969313 0x7e4145436386c6 0xf2412f86fe872f 0xd8c31846fd86c2) (w 0xac1fe43638c72 0x44c0cf84c908b2 0x18d430d87f29333 0x267630e86349337)) (q (w 0x12dc4cc43818702 0x1d4c4cb499f874e 0x1e643ce86b11082 0x162c18283630f3e) (w 0xaf415a82ad0f72 0x47c3d84363896e 0x39408c888506de 0x77c36c814f029a))) (q (q (w 0x1f4c3c08381047a 0x21c43ab874d0d62 0x1ee42c587b506c6 0xad415689890f7e) (w 0x267a11ec2bd0f66 0x13b427c87ab0392 0xaf43d287b3047a 0x26243df87b5057e)) (q (w 0xab6247889e847b 0xad609c813f0019 0xab21b1c143120d 0x26243df87b90b16) (w 0x123c48b42ad847a 0x44c26483ed00d6 0x13b427c87ab096e 0x1efc2c5823d055a)))) (q (q (q (w 0x8f64c487b90f6a 0x53a156c65d1005 0xbe41ad490781c6 0x90248bc327064a) (w 0x1ac402c814d0076 0x19841f349898da6 0x267e00d8546932f 0xc82399c6d50e65)) (q (w 0x211a4d0c2f90682 0x6c0a749a38cb2 0xd9417b86d8934b 0x269e151884a85ef) (w 0xd041f183a512c9 0xa3c19949a98cc2 0x77c12049ab8522 0x26be148832c935b))) (q (q (w 0x165c4d8c26d0c71 0x26d61bd899c9367 0x165421f88950c61 0x1600280f4936f) (w 0x245a4dcc1b7132d 0xf42b149bb83ae 0x11b4238855e937b 0x269602f89a4937f)) (q (w 0x17e24dec03b1379 0x77c4cf45f98b82 0x27060a0833e933f 0x13224e1c5c10ca9) (w 0x271e1f689c5896e 0x4a24e4c06b0855 0x14d410c86c70cfa 0x9b431941298a8a))))) (q (q (q (q (w 0x2254319467d8b2e 0x273606880049397 0x902017c02f0019 0x402f89a50252) (w 0xcac31783d08003 0x165c42d867c8253 0x26244b0814e8b2f 0x22e233ec6b100b2)) (q (w 0x9c44d848b980b2 0x195c2e0866c92c3 0x17c12249898ca6 0xec4e649b183be) (w 0x273e121814d029e 0x27460a788b50489 0x53c12280e31375 0x12dc08984c89377))) (q (q (w 0x1d263a4891693a7 0x26ea4eac9b1139d 0x8dc0a386b10da6 0x275e30c86569377) (w 0x27661d985a71005 0xb6c167802d04cd 0x6a40c680c893b7 0x4fc052843b093a)) (q (w 0x2b424e80c893bb 0x1fde32c87f693bf 0x4644f0c207067d 0x259416c83e693c7) (w 0x1b724f2c661036e 0x26e24f3c2ab0566 0xb644b249b9874e 0x24d4c6611352)))) (q (q (q (w 0x245c155800503ae 0xc140a389bb0cfa 0x1c6c3ac86d3046e 0x1ac40a6814f01a2) (w 0x6d43d240018e46 0x1d24000842d0922 0x1ecc3dc8237028e 0x274c1f687b105f2)) (q (w 0x13e43d5811300d6 0x2512000c7b509da 0xaec3d28141036a 0x1aac42689d49377) (w 0x1eca4eac3d50e0e 0x13e43d587b11376 0xdd444c89d50f6a 0x13e43d5806b0002))) (q (q (w 0x63d987b9060a 0x53c4d280d101e9 0x5dc0358789029a 0x1a843ab86b1060a) (w 0x1d343e989b513ce 0xf2c1e840f58a52 0x1bfc07a87ab071a 0x1c343e989b504be)) (q (w 0xaac29487570e9a 0x257445449a58566 0xa2a4aec973019a 0x99c21d808f0b52) (w 0x5ac05580ad12ba 0x6d40d5833f035e 0x121c3f984dd0282 0x8f43de8237028e)))))))) (q (q (q (q (q (q (q (w 0x1e9415482f90f6a 0x257623384810576 0xd9c291871513cd 0x1c3435d83d10306) (w 0x165422286390f3e 0x11161c684670862 0x344075867d0d45 0x1e7c358814d029e)) (q (w 0x1fcc30d863500d6 0x25743d5838d088a 0xbe43dc89a508ce 0x1ac4e744458f62) (w 0x1b4c1ea89b1071a 0x14a43ab870d0d62 0x1bfc1e5467d860a 0x16a416d83968797))) (q (q (w 0x3421d82670112 0x29405580ad02d6 0x6d426e81af0356 0x1ed43f980e10282) (w 0xe5e3d8867d08ce 0xe341ea897b0e0d 0x12443d283970f56 0x111433e806b090e)) (q (w 0xbe411e87bd0f72 0x269433e43978f62 0x10a429e8608888b 0xbdc0ef86a3007a) (w 0x53c10380d10482 0x210419f83d1029a 0x50438686b10da6 0x186c31a879f0f32)))) (q (q (q (w 0x1ac24387f309c2 0x1ed418282ab0566 0x119c1ba87b105f2 0x1f4c4cd42f7888a) (w 0xbdc1ea84870e0a 0xe5c1ba844508ce 0x20ec12142f78f72 0x417b439787a6)) (q (w 0x4a412040018f66 0x53c4e681df133e 0x1b4c3ac88b9029a 0x1c8c38d870d0d62) (w 0x274c1f6806b085a 0x13b427c85270f56 0x3ac0c04129860a 0x186c359867b02ce))) (q (q (w 0x25fc4da863513ce 0x1ac435d87d31172 0x1eac1c687570e9a 0x221207ac52901ea) (w 0x46c19586d9135a 0xf4445c814d078a 0x1e7c38686b10da6 0x22a406641678c6a)) (q (w 0x245c28a89dd12e6 0x77e0da81130e92 0x59c1ba838d0f56 0x121c3f984dd0c36) (w 0x1ac07a848108ce 0xaec15582b30f4a 0x8dc11e87bd0552 0x1ecc0008129028e))))) (q (q (q (q (w 0x266a07ac7b90f6a 0x1c143ac87d3136e 0x273a0b3c46707aa 0xfcc35886d30cea) (w 0x1ac29487890eae 0x11161e3839685ef 0x1fcc26e89db03bd 0x1e941ba838d0f56)) (q (w 0x119c243849102ce 0x4a407a82f70902 0x8f43de87b5060a 0xca41ad87b30f72) (w 0x60a382370002 0x194a07ac60b0cad 0x134a094c61f0cb2 0x21142944167896e))) (q (q (w 0xbde09487bc83bf 0x600087bf047a 0xfb435889071389 0x1724423453d8eae) (w 0x1aac38383d08c13 0x19f645d814e8ceb 0x1bfe28c85070875 0x1d2627c89b90f55)) (q (w 0x1204422c7530a51 0x16a43d085fb0ed2 0x189421d87bb0b06 0x25942db85c70b82) (w 0x198411b86550ca6 0x1d2415487b90f7a 0xaa43de89a90f62 0x22a633089648e93)))) (q (q (q (w 0x8343d086c90485 0x19542db85c10f76 0x198403587b90e92 0x1ef400089a90f62) (w 0x27643df46c9847a 0x433088a90d92 0x10b2000c23d0f7a 0x18da11ec6ad0e3e)) (q (w 0x9ac13685430bfa 0x18de3e9875904e2 0x1b261d381131341 0xcca3a4c5130875) (w 0xdb401643338f9e 0x146c0da80c4805b 0x1e8621c80ad093a 0x1f3e327860b0add))) (q (q (w 0x20da45cc6fb0ed5 0xf4241bc4f9071a 0x137c291487590ea 0x22ee0a083388a47) (w 0x90c45ac8b50299 0x25762c585e2920f 0x129a4bdc4790cad 0xb34133497f88e6)) (q (w 0x183c191499b85b2 0x1c0c3e6832e933f 0x26a61e88601134b 0xe2c2c9889b07a9) (w 0x15bc151822e9137 0x1b3412149ad8ae6 0x26c6358876a8d9b 0x16d248ec91d0c71)))))) (q (q (q (q (q (w 0x2440cf45b58b8e 0x26e627787f2936f 0x26ee2d285130fbd 0x19424e6c60f0ca5) (w 0x226419049cf8b92 0x29406149d58226 0x276e02d814c93b3 0x27761f785950a81)) (q (w 0xcb24f4c45707f9 0xcc24f5c3c70422 0x1b6433d878f0426 0x1dc42de49ed8dba) (w 0x32c00f80c893df 0x27ce15b83d493e3 0x166a4fac3870c65 0x7c04f49f78eda))) (q (q (w 0x190a00fc0c90196 0x167c32149f98cca 0x124c4c3873493f7 0x27f62c589ca930f) (w 0x27f2498c0431261 0x197442349fd870e 0x280605581a693ff 0x227a501c4950bc5)) (q (w 0x157a502c2c1092a 0x14a2503c5b90806 0x18e2504c5e1113a 0x198440c4a0b8de6) (w 0x21a64348638941b 0x1922507c08f0199 0x20342b24a118b5a 0x168c0fd85529427)))) (q (q (q (w 0x285e29b8552942b 0x2866081807502c1 0x1fb250dc2070679 0x158a50ec3af0a2e) (w 0xa7c4854a1f8e7a 0x220c0db83e50caa 0x6fc3c683e09107 0x288e0eb87809443)) (q (w 0x23de39b882711ed 0x18e2512c5350a85 0x13d42c888710faa 0x25864b083d48fab) (w 0x48c2674a278716 0x28ae29b86169453 0xba516c3870e59 0x1324193832105fa))) (q (q (w 0x28be15281ae805f 0x12942984a318caa 0x28d605981ae9467 0x30a51bc5c10c9d) (w 0x171c32a4a39859e 0x28f62e685769477 0x191251fc5170c91 0xeb62d6861f075a)) (q (w 0x1f7626787dd0291 0xf4a520c9a507a1 0x7342984a438576 0x291e22b85b0948b) (w 0x532524c13f09a5 0xbbc1864a4b80ce 0x293e05081ae949b 0x14c2528c41309a5))))) (q (q (q (q (w 0xa242d94a538a1a 0x295e29b855494ab 0x21e252cc4750ca9 0x124c2f048798716) (w 0xa1c2d94a5b8582 0x297e420870694bb 0x177a530c2bd0bc1 0x2440664a638efe)) (q (w 0x8dc2c14a658946 0x204633288108b07 0x187c2cf86590c85 0x1f7e32d87de94cf) (w 0x3e41914a698a16 0xa041004a6b83ea 0xd0c0fa885c94db 0x16dc429833e90bb))) (q (q (w 0x29be2b1855f040e 0x16d2538c38707a1 0x16d632f84350932 0x99c2f888991049) (w 0x29ce16d82cf104b 0x10ca404c2c51011 0x85253ac44b09be 0x8562af8563052e)) (q (w 0x19fa397c5370e5d 0x29d253bc4bb0202 0xc343198019076e 0xcf253ac30b0c6a) (w 0x29e605a83490262 0x155a53dc3910c69 0x15ec3974a7d8b5e 0x49c4c781e68e5f)))) (q (q (q (w 0x1b7436c867b0d7e 0x9ce139863894ff 0x2a06152847d0ba5 0x207c1c882730615) (w 0x183c49242738fa6 0x2a0e0dd8160924b 0x113233ac6750291 0x8a448a444d822a)) (q (w 0x2a1630a8322922b 0x1952543c5c1108d 0x18342694a898b6e 0xffc2694a8b8cae) (w 0x123c2f04a8d8232 0x2a4627c8528951f 0xf82549c4910a51 0x4344174a95837a))) (q (q (w 0x117c14485b0952f 0x2a6e30684c89533 0x23f254ec5c90739 0x169c3254a9f858e) (w 0x295622f8a549543 0x2a1a1d6c65d0759 0xd445354a878cb2 0x1cc630f873086a3)) (q (w 0x2502535c3411281 0x9ac2cb49418cc2 0x1e8621a87a08b2f 0x20244dc2b91135) (w 0xbaa03fc07f000e 0x12aa040c2e904c2 0xd42174c4ad086a 0x3ac4c642eb85fa))))))) (q (q (q (q (q (q (w 0x12ae54c819e86a3 0x26f442444ad8c96 0xc2c148836101a2 0x2184198823f061e) (w 0xbbc37d86d31122 0x9b4185498d841a 0x1b4c448898d047e 0xc3a136c20d05de)) (q (w 0xbbc448826d0026 0x1d84210854484db 0x8342b1824104da 0x78c187426d8a6a) (w 0x108632d884683c7 0x133a2a2c65f1465 0x263620384b3023a 0x28ce247858b10d1))) (q (q (w 0x14d4551c4070abd 0x2a9e091814a954b 0x192a554c61f0c2d 0x95a2d3c5a70766) (w 0x1d32555c0730442 0x2ab62c588710f02 0x2abe36b87450a41 0x5d2558c407099d)) (q (w 0x2ace0d781b10366 0x2ad609282f50661 0x7aa55bc2970b7d 0x1af40f54ab984d6) (w 0x202415182509577 0x113417d8853112e 0x43403c81f3064e 0x146c264444d869e)))) (q (q (q (w 0x4bc095800c957b 0x20ba560c44d157f 0x434175800d00e6 0xbae560844d069e) (w 0xf64128821d112d 0xbf4006807302c2 0x11341a7810d0646 0x20be20c805287b3)) (q (w 0x2a5e560834f152d 0x185a55ec3fd1579 0x28cc3dc464d8c9a 0xea41ba87bd0f7e) (w 0x17d651785f49587 0x13b422d84511586 0x2b161d387aa945f 0x2b0c56284f90f7d))) (q (q (w 0x132422b844f0bea 0x29dc0b88abd145e 0x93c039800d0976 0x225c4048a9702b6) (w 0xe9c56082eb07b2 0x113408683a90732 0xbae2e7865682b7 0xd3c0ad82c51529)) (q (w 0x7b419082fb04ce 0x4340ad834f064e 0xf6642d876282b7 0x28920adc15b0f6d) (w 0x240c2bb444d9416 0x127c28785308beb 0xa3c14b85e08a1f 0x26964d283ce851f))))) (q (q (q (q (w 0x1322505c65b0f15 0x135c3da4a2f8c22 0x3255ec7a7152f 0x1d0a07bc0f70206) (w 0xf144f346db8db6 0xc3a3a1c3d107aa 0x2a744ff49e783ba 0xa24143819e953b)) (q (w 0x37e06f89089583 0x13f636a874109f9 0x1b56143827d07cd 0xee2484c4670bb1) (w 0xf2a561c26104ca 0xd0c446425f84be 0x147c28e87288797 0xce410d8866958b))) (q (q (w 0xd144a44867867a 0x4542644ac78212 0x182c30983729593 0x2b36103891e9597) (w 0x2b3e1778123065d 0x15c2568c37f0d71 0x7741224ad38af2 0x15c4028856e95ab)) (q (w 0x292620b8a4895af 0x91256cc5930d71 0x41c0b04adb80d6 0x2b7e203842495bb) (w 0xbbc12288390615 0x1ac49a483983ba 0xcc43038a28926b 0x2241fd803095c3)))) (q (q (q (w 0x2b961fd855695c7 0x2c02680491565 0xbe41a2891a95cf 0xe5e035839695d3) (w 0x244e20781271225 0x2bae0f286bf0db1 0x25a654789690f09 0x1072576c6df0eed)) (q (w 0x16ec35c4aef80a2 0x2bce18383d495e3 0x1da257ac7371561 0x229c21247218e42) (w 0x163435c45418a82 0x19f41ea48a78b1e 0x2bde0ee830a8cfb 0x2be61ea883b0489))) (q (q (w 0x107257dc75310e1 0xbc41854afd8096 0x27261ff89c895ff 0x125a580c6970ed9) (w 0x4dc46e44978e66 0x10b2399c4bb0602 0x82c44248dd80d6 0x137c3184b038db2)) (q (w 0x4841db4b058c36 0xdfc3194b07823a 0xdc5704b098c3a 0x1b0a01bc1230072) (w 0x198c32a40398d32 0x119c23684248d33 0xe410b4ae187da 0x2c2e015819e8073)))))) (q (q (q (q (q (w 0x1782586c5fd0ac1 0x49c4424b0f8536 0x2c4e1e286d89623 0x1a6e337869b01e5) (w 0xc2a489c2131225 0x22441e788610472 0x134a1e7c70d0df6 0x119c2f04b15808a)) (q (w 0x197c32a4b1788e2 0x1941224b198b82 0x2c6e30e863280cb 0x90a10cc25d0431) (w 0x178a12ec2411572 0xeac4b24ab98582 0x2c6a4f2c9e50757 0xd2419e4b1b86f6))) (q (q (w 0x2c7e1a48338963b 0x2c8600980190489 0x2c8e052806f00a5 0x1196232846f0bb1) (w 0x258a237c0a500a5 0x2bfa592c5790b82 0xd3c1934aff86fe 0x6bc23e8656964f)) (q (w 0x29b60148a6c9653 0x133a06ac12501a9 0x17045694b2b824a 0x8342b24ad38a6e) (w 0x10862e78420965b 0x2432597c5790aa1 0x7441f2490d824a 0x14dc59741d1869e)))) (q (q (q (w 0x29ae3358a6a965f 0x1b72598c2bd0bc5 0x2b042d84b33878e 0x1fdc59ac64908be) (w 0x2cd40cf4b37833e 0xed430f8b36966b 0x2ce608281b3166f 0x2cee09889cd0671)) (q (w 0x10be21784310a41 0x6ba218c80907d1 0x195a404c12f0162 0x204e30782fb1026) (w 0x18e210ac9bd0429 0x180418549bd870e 0x295e2bd8a56967b 0xdde1bb83830db9))) (q (q (w 0x25c259ecb3d0c69 0x46419c4b3f9462 0xf941cd84309683 0xb1c061439b8cc6) (w 0x65c0cf81a50746 0x2ac06144318112 0x206e09a881a9687 0x664047816b04cd)) (q (w 0x2aca5a2c3a3033e 0x2ace54085d30872 0xf2a5a3c6bd03cd 0x2bc02943cb83ea) (w 0x75c2a14b49843a 0xe0c0f0830a9697 0x2adc1e38860969b 0x24b41334b4f8b7e))))) (q (q (q (q (w 0xa5410b4b518746 0x2ad655a890d042f 0x14c25a9c12b0ce1 0x221c1334b558932) (w 0x2d66220842496af 0x325adc99b07cd 0x2d7e09e8b5d826e 0x1f1a39ec73d1561)) (q (w 0x19c3d247c78e56 0x17162e2857096c3 0x126e24d84a10875 0x52250fca1f1451) (w 0x10c0064b638246 0x2d9e33289fa96cb 0x23aa5b4c1c907c1 0x22641934895912a))) (q (q (w 0x1c343c24105820a 0x16ec108856091d7 0x2b662c88ad88ac3 0x1df40338841126d) (w 0x178c23485da96d7 0x2db615883d288d3 0x10ec5b7c5d10cad 0x5325b8c6151146)) (q (w 0x1c7c215423d847a 0x2dd602d814a96e7 0x195a429ca8110a5 0x6ba5bbc1af1502) (w 0x1d6c5a5485390a6 0x14a43b383d48eb7 0x2d2e45281488ecf 0x8d2487c90f0019)))) (q (q (q (w 0x81c1984b79853a 0x1bf614a86fc96f7 0x166a5becacf0662 0x12542944b019602) (w 0x19c160867c96ff 0xcee096833a9703 0x1bf25c1c16d032d 0x7341cd46fd8722)) (q (w 0x2e163628ac48737 0x17625c3c2c107a5 0x2ac1334b898e3a 0xb4c16382669717) (w 0xf141e38848971b 0x2e3e20d85769093 0x2cca5c8c2c11405 0x17344234b33878a))) (q (q (w 0x82c2048862908f 0x2e56034888e9727 0xcf25cbc77f151d 0x22940a54b998546) (w 0x2e6e13f82008297 0x27fa5cec0af04cd 0x173c2b849ff8b9e 0x27fe4ff839c973f)) (q (w 0x2e7a5d0c8a50625 0x23f23e1c2670f86 0x26421d4b9f859e 0x2e8e0cc819f02da) (w 0x285a5d2c6090745 0x24645124a178af2 0x16602c814c9233 0x19f25d3c229067d))))))))) (q (q (q (q (q (q (q (q (w 0x138c0b2467d80d6 0x138e3e48b3082cb 0x1e1a3e4c2b106ed 0x21f60098b2110fa) (w 0x2bc248ac5cf1229 0x4c45bb4af18b72 0x2ea60ec830a9643 0x32081c103115d)) (q (w 0x49c5c948af80de 0x2bc1528b8e9727 0xac4be42a58166 0x2b1e17c8ac692fb) (w 0x2aaa40dc34b1035 0x198c3294aab8696 0x15160e08544971f 0x2e9206ac2f501a9))) (q (q (w 0x198c0e842f58cb2 0xa9615082a483a3 0x9b255ac0031569 0x183c5b8426d83ba) (w 0xbc00389e896e3 0x192430a84c90a9e 0xc9c28b83210c1e 0x352017c3b50226)) (q (w 0x19844f240d58966 0x10c60da84308a9f 0x53a4f2c06b154d 0x1b3c1364aa780ce) (w 0x183c19f426d904e 0x25164a28b56974b 0x200a2b1c8b90ac5 0x1a2435348039306)))) (q (q (q (w 0x22e657685be8d13 0x6aa4c1caf50f75 0x18144314aed82da 0x2e1a50fc123143e) (w 0x1f1a24ac49511c2 0x5323e3c345158e 0x1f3439b86ab006e 0x1b7a01bc7030e0e)) (q (w 0x219a5abc2b90562 0x25d413348678696 0x77446049759096 0x2d2c18748c180d6) (w 0x236e25d88da9697 0x5225d5ca0b0f6d 0x27fc3f647c58f8a 0x27fe26584da8fdb))) (q (q (w 0x173432b4bad8a4a 0x2ec61148266975f 0x1f261e887c907a5 0x2ece0448111033d) (w 0x155a5dac0ad035d 0x1d225dbc5ab07ee 0x2dcc35645038a06 0x1d2655380670926)) (q (w 0x1b72218c0770861 0x1b725b9c3790712 0xff21bec37d071e 0xabc1e9438f889e) (w 0x2ee617f833e87fb 0x6ba469c0ff11a5 0x9ac1ea4bbb8096 0x262a5dec3830626))))) (q (q (q (q (w 0x2d840a6498b8c56 0x2f0607687aa977f 0x1625e1c3f70875 0x12e427540598242) (w 0x29fa275c5170c42 0x91253fc1dd03b2 0x2bcc1224bc5916a 0x2f1e1f6892295e7)) (q (w 0x29fa5e4c3ed1111 0xbd44104a7f85de 0x2eb65d68baa9043 0x2bce38686d315e5) (w 0x3125e5c5b70cad 0x2d12015c02b004a 0x6c43e4b45836a 0x2f3627b86b890fb))) (q (q (w 0x1e8a5e7c4d90f6d 0x3123d1c2bd0582 0x49c4c74bd1814a 0x3a4078867a931f) (w 0x2f562cf8a1697a7 0x29321becbd306f9 0x5225e9c149114a 0x2f5e07687958f2a)) (q (w 0x53a5ecc4b90c2d 0xe140768ba19742 0x208e411842a97b7 0x2f5e177838517ad) (w 0x218c19886030ac5 0x218e50f86070ac7 0x25d250fc20d12b5 0x182628585a70c12)))) (q (q (q (w 0x11fa5eec12317a5 0x48c4314bdf883e 0x2f86106840710c7 0x45a544ca8911ed) (w 0x15ec3e14be381ae 0x22fe45f89e48f87 0x53a5f2c1dd17b5 0x169c4ba4be781da)) (q (w 0x25d624386d68b4f 0x2fa613082cf003d 0x14a25f5cb730e85 0x2fbe2438bed89ee) (w 0xaae1e382ab07a5 0x2b400f4beb97d6 0x25bc18e84c8803f 0xb3e167826692df))) (q (q (w 0x221236ac6d50b61 0x4342644bf181ca 0xf4415c8b32821b 0x440bf4bf387aa) (w 0x1aec35880eb029e 0x2fb62468bec8023 0x2cde28b8113166d 0x2bda36dc6db09fd)) (q (w 0x1bc0b04bf585e2 0x18c1f9878697ef 0x2cd628b8b3497f3 0x1e5a5fdc05f160d) (w 0x10343f4405f80be 0xddc5fa440d8b72 0x2cc4432828f114e 0x1fa60558be88f2f)))))) (q (q (q (q (q (w 0x21961c482b307a9 0x155c2ac85370b09 0x9141f6858903ae 0xafc034893f0bc6) (w 0x1c463378710927f 0x2db25f4c2f91551 0x2fcc5b98b6d878e 0x2c425fec6e117eb)) (q (w 0xa5c4f74b11824a 0xa5e552895b0dae 0xfd24adcb7317e5 0x27be2158425002a) (w 0x1a2c33984b31655 0x1094215801500da 0x2fca00ac4071226 0x2ff2036c6e106ee))) (q (q (w 0x39c1db437797da 0x113c2a8468b81de 0x28bc2a84b2b88a6 0x2226203888897ff) (w 0x1c5a5e4c4071791 0x17c0a683f5160e 0x228e25c88a280bf 0x10a2600c13d067d)) (q (w 0xd444ad4c038036 0xcac2b24c058292 0x10a22b2c82711ee 0x1d1433983f100c2) (w 0x12c42388521155e 0x48c4898a2911ee 0x1cdc4c68407104e 0x19cc1a888c287e3)))) (q (q (q (w 0x192290c6c30d8e 0x230c33d4065857e 0x8b460046c386a2 0x244e36186dc9187) (w 0x2b92068c0d10d35 0x199c3d9469b83fe 0x279c1be8af68ccf 0x138e2718a2486fb)) (q (w 0x207c426877f0f2d 0x1c1438387090dc2 0x123c1ea851f0a3a 0x16343e08797857a) (w 0x1ef424784e30b12 0x1eec0ee861f0cb2 0x1e2c3d787b90f5a 0x1b8a271c98b0f6e))) (q (q (w 0x1e9a161c2c30d2e 0x282c27146e389b2 0x109429f8b3089c7 0x1b4c43d8779047e) (w 0x287c3b58769104e 0x1ec415e8407041a 0x22044f1882295cb 0xbe44b587a700d6)) (q (w 0x1eb43de848f15ca 0x101c27187b70f72 0x138e094878b0ffa 0x1eea3fec70b17f9) (w 0x1a9c60244e389c6 0x282c2714ae58e06 0x140c23185be89c7 0xa6c36f86490eee))))) (q (q (q (q (w 0xdd41c483790b12 0xf4c1ea8b3114c2 0x1d5c3a8870d0efe 0x1e9a14dc61f057a) (w 0x1ec414a896b11ea 0xf4c1ea837716e6 0x202c3c2870d0da6 0x147437082eb1096)) (q (w 0x156c14d8bed0a3e 0x1dde30f82bd091e 0x132c59b81b309b5 0x29843bb87aa94c3) (w 0x1eb43db862b0ffe 0x2fb43cb47778f7a 0xa6e24783850536 0x6cc59a82eb0745))) (q (q (w 0xa6c3d581070c3e 0x1ddc5d687af0ffe 0x138c2ad862b0f7a 0x1e2c3d687b90f6e) (w 0x91214dc78b0cb2 0xaf43c38b310a7e 0x1dfc38f86cf091e 0xf544008af689c7)) (q (w 0x13645d6453f870a 0x278447a429b8536 0x1dde15e86ad0d9e 0xa8c2b684790ba5) (w 0x19543068ba509a6 0x4544a447978ca6 0x170e2e189629003 0x14fa4b1c2091605)))) (q (q (q (w 0x11242cd453f857a 0x298627c8a3293c3 0x3bc4b1878f0661 0x177a581c2ef01ce) (w 0x14419f45df91d6 0x2dce26a87b49663 0x2e92334c6690f15 0x2ec42bb4c01816a)) (q (w 0x14144514bb18a6e 0x1346268841e9147 0x301e2e684110add 0x4e0a680130291) (w 0x103e109840f10c5 0xace159838b15f1 0x2be617c8b5f067d 0x302651389b50db1))) (q (q (w 0x19224d2cb331349 0x74c0654c0b8c3e 0x2c940288ad2981b 0x2ea61c88ba895a7) (w 0x303e0ff89391189 0xefa608c16f077d 0x13bc2194c1386d6 0x24fe249893e982b)) (q (w 0xc823c8c48d0f21 0xc141ba838d0f52 0x18d430d8ad8982f 0x2a3a60cc4f90702) (w 0x138414b4a139426 0x1cdc41389dd1562 0x1aa435384670eb2 0x101c29a814d1046))))))) (q (q (q (q (q (q (w 0x2b461c88ad089c3 0x207c39b87e51561 0x3b40a486a90d4e 0x2d662238b588fcb) (w 0x24be30f8659125d 0x1fdc32485ab0955 0x11f454544ab8a32 0x1ae223ec1af08f6)) (q (w 0x124c3904519890e 0x2a2e2478a908fef 0x107260dc41d09a5 0xa4c2ec4c1d88e6) (w 0x307e33686508527 0x9b6373826d0dd9 0x14c2610c2c107a9 0x25120e1c6630386))) (q (q (w 0xe1c5204c238282 0x23c0ca4c2585de 0x13b440b84c8984f 0x155c13f89109853) (w 0x9dc49e49119582 0x30ae2e98656927b 0xf9a616c50d0991 0x17fc2674c2f927a)) (q (w 0x15542bc8a5c899f 0x7fc34d8341122e 0x217417c894907f6 0x12ec1b8485d8a6e) (w 0x8b457c491794ee 0x30c60ff8af9801a 0x7aa5ecc62517b1 0x19ec35e86c70432)))) (q (q (q (w 0x64091811d0cde 0x9140a7814d0076 0xee15e806b11ea 0x213a0f5c0e70ce5) (w 0x8661c686390fe2 0x19ce40f87d31679 0x2ad23f8c5fd0c69 0x1b0c4ad4b3d970a)) (q (w 0x14a25c2c11b12b7 0x170a619c48709ea 0x162c3c045c38822 0x22fe17788be986b) (w 0x30de056849d0189 0x11de06684770185 0x19cc3a64c398392 0x22940a64c3b90e2))) (q (q (w 0x242a61ec12310ae 0xaf411f4c3f8596 0x21b61c3886c9883 0x238624888e111dd) (w 0x310e10684070ac5 0x18c2622c2b71665 0x1a240a64c47899e 0x1d8a109c05b0426)) (q (w 0x22d446846898c02 0x30e421d48b580d6 0x10ea468c5150a0a 0xc4a624c5150a0a) (w 0x258a625c0ed0726 0x164c31c496386fe 0xa4412f4395872a 0x2d4e0d98b52989b))))) (q (q (q (q (w 0xeee0cb83bb033d 0xc4221fc43f07e9 0x1d74448879b0d12 0xc462c58a250ec2) (w 0x9b6177826d15ed 0x20aa344c3a914b9 0x197c2fc4761840e 0x10d421c851a8bf3)) (q (w 0x20ae4d488748a37 0x1d7a43ac9050ca1 0x1c7c213475f8ea6 0x22c455349058d5a) (w 0x1c08b48b18922 0xfa461f83e49353 0x15c40288248944b 0x5dc3d442498ade))) (q (q (w 0x2f0c2d08b2e8adf 0x1f163e285288f53 0x221257bc14109a5 0x106a597c06100b6) (w 0x27ba61fcb2515a6 0x171c4d14c4f8e1e 0x170e2bc85c298a3 0x26ea629c06f17a1)) (q (w 0x6d461149bb8cb2 0x26a600589a89847 0x27125c1c5051705 0x2940644c5587f2) (w 0x1e34485819a8193 0x19c411419b8596 0x3166312865298af 0x270a62dc3fb1389)))) (q (q (q (w 0xba42304c5d8cc2 0x294609f8a5098bf 0x272e3ac87d31395 0x31862c585d90ef6) (w 0x106a0f5c0ef03d5 0x234230497b92f6 0xcd433f4c6387f2 0x106a33fc2f90642)) (q (w 0xcfc23c8c658276 0xbe400585730ae2 0x40433f4c678a6e 0x185c1b8836d18ce) (w 0xdb617c85370976 0xa1c33fc1010649 0x8a413381fb0aa6 0x8a61b682f90a6e))) (q (q (w 0x8a417c80d7067d 0x154c143832481af 0x31945d34c6783f6 0x11e406b8c6704ce) (w 0xdb411485730ae2 0x35e17c85370016 0x32114c04f067d 0xdb600681ff118a)) (q (w 0xdb411682290ae5 0x35e06b82f90a6e 0x213a114ca5d0aad 0xd0419b48c99192) (w 0xcec4874c6585f2 0xcee17c8ac7068a 0x8a618c83b50451 0x7fc19f804f16b9)))))) (q (q (q (q (q (w 0x15e43de431985f2 0x70426d490f81ae 0xfec1148175035a 0xa9c0408137001a) (w 0x106c21a843908f6 0x99419b833f009e 0x159c2bd82f90a6e 0x15e42b4833b18ca)) (q (w 0x21745ae408181ae 0xc6c027841b086a 0xcec17c8337067e 0x35c040884b0ad2) (w 0x35c2b483188103 0x2d7c3bb814e8453 0x8a419280e3022a 0x2043d387ad00d6))) (q (q (w 0x15a419d857b05f2 0x31943d9890f01ae 0x10ea040c0d70ad2 0x316c34d84e508b6) (w 0x3409d833e8453 0x12dc40b86170452 0x15a404084170822 0x20606b82f90a6e)) (q (w 0x12dc040813b09a5 0x18ec22d8a5c8453 0x316c0ff869b064a 0xcee0a184d28633) (w 0x3218cc1150631 0x185c19d83190452 0x15e417c8537096e 0xc92114c08101ae)))) (q (q (q (w 0x99a18cc1fb0766 0x22f219dc2f9174e 0x1efc3d588f51076 0x1ef43d187a70f5a) (w 0x14ac29780cd0f66 0x173432a82070cda 0x1f42ab8bc3067e 0xa1c1d88279050a)) (q (w 0xc641928341068a 0x13a419d81fb1156 0x15e417c8a77122e 0x2c00480d70af6) (w 0xc6629b88d90202 0xe6444b894d1761 0xbe41a089a11156 0x4dc18c433b8102))) (q (q (w 0x2044818bb08633 0x139628986488733 0x1c1c42686ab0075 0xc941cf87ab117a) (w 0xc142ad853b1862 0x15ec3d682bd05f2 0xee06b85790f7a 0x1ecc01d8bad0f7d)) (q (w 0xc6411487b50f4e 0xae412f403b8732 0x7ec53e40d78562 0x13a617c88c28453) (w 0x13a40068ac70075 0xfdc11483190676 0x45457c403b8a6e 0x10ea01dc3190076))))) (q (q (q (q (w 0xbe42e6833b97b2 0x14dc11685770076 0xe841cc40818102 0x1a6c42e83250b5a) (w 0x3408a8ac703fe 0xbe429b803b0102 0x8b419f403b8632 0xc6629b8bb68103)) (q (w 0x1f0a1ccc61f09c9 0xc641cc8b9b04fe 0xbfc2d5803b0a6e 0x136a040c43b0102) (w 0x20409a814314d2 0xcfa040c43b0b56 0x1424230852b139a 0x50c0b384da8287))) (q (q (w 0x14dc2ab8a6d045a 0xcf20a1c72f0076 0xf8218cc22d02ba 0x123c50443998692) (w 0x1ef43d987b7057a 0x13b418c83990f5a 0x136411685770b6e 0x118459182e88733)) (q (w 0x24f40a184d90732 0x155c5cd8a6d0402 0x1cbc21d803b1786 0x3409e822d0a6e) (w 0x99c17f88c28287 0x15dc2e781430b5e 0x3421d822d0a6e 0xe665e185508287)))) (q (q (q (w 0x159c2e782670b5e 0x2e9419f865105fe 0x99a1d0c5370cc6 0x295c48a81f11772) (w 0xd7419e44e98af6 0xe8401d8bc309d2 0x50c116843b009e 0x50c20b84db001a)) (q (w 0xc640d343a1801a 0x237c62f431982ea 0x98c2d783190a2a 0xec536820104ee) (w 0x12c02780450876 0x13645e1800d0286 0xd2460f404b8742 0x16bc2b38725174a))) (q (q (w 0x136402585570aaa 0x10ec11685371786 0x340a1804f0102 0x7c4555404b8742) (w 0xe84025857b10ce 0x12e0068143009e 0x20611684151479 0x320a1c2bb1179)) (q (w 0x1ae213bc0fb0216 0xf4431c82910886 0xc6651389b507aa 0x321d0c12f17ed) (w 0xc9c0ff832105fa 0xcbc10b8330882b 0x110e1f98424842f 0x13a628085090875)))))))) (q (q (q (q (q (q (q (w 0x28ea280c16b0359 0x13c268452f8cc2 0x40e0e2810289a3 0x303a2b4c1c11769) (w 0x1964304463b822a 0x1cbe0888ae28c13 0x12aa3bbc1b51289 0x7240cd44ab8c3e)) (q (w 0x7264b7864a8337 0x24fa109c11f0425 0x2b041dd464b846e 0x189451b47a394aa) (w 0xe2c4f947c38cbe 0x17c414e85709077 0x198c52245718c16 0x219e0b6843a90bb))) (q (q (w 0x18d2461c261128d 0x150a46fc61b09be 0x994615454384d6 0x2c09d8c1a9207) (w 0x8fe4d7823e8277 0x2c9a3f1c3930fc5 0x199449441098212 0x28a42368aae921f)) (q (w 0x2cbc36c49158e6e 0x24a61d18a3e922f 0x10a6215843f0851 0x17c221fc1b315d9) (w 0x1c44214493f8b9e 0x251602781ae8e23 0xb9a4a3c41b1359 0xf9413c8875124a)))) (q (q (q (w 0x76c1db487587d2 0xe860dd83a0924b 0x11324a6c51713a5 0xc84191837503ae) (w 0x2fec0a7444d8b16 0x1a944ee496f8292 0x2902244c58b0912 0xda179c37b05e6)) (q (w 0x124c41140378246 0xb3e16d82ce8d4b 0x1d9a4d0c38d14c1 0x26023b3c38d09f2) (w 0x310c30286070e7a 0x20c604788308e7b 0x195a4d6c5cf054d 0x198c62c49af8c1a))) (q (q (w 0x99c2f88680936b 0x134c2b686568d03 0x273630f866c8adb 0x14a24f9c5b7151d) (w 0x28a627c838d0632 0x198c1cd8a2510e9 0x155c0fb85848737 0xf1c34b45518aa2)) (q (w 0x12cc5588b3c90eb 0x24ea512cb11076e 0x10c11a493b8512 0x291608f8b74947b) (w 0x288252bc47b15f9 0x129a534c19502d6 0x32c06184551012 0x20a2404c0a500de))))) (q (q (q (q (w 0x1b4c11f48298cca 0x250211fc2090df6 0x1eba4a0c7af069e 0xea43d74897912e) (w 0x14dc2bc8a1494db 0xe9416b83e694fb 0x24341e38b129557 0x1b0435f86a101e6)) (q (w 0x2d0a0f3c01903ce 0x23a2350c90b0336 0x280448545058a0a 0x21c235fc1b50316) (w 0x14043c6486b90d6 0x1cc639887ae8f1b 0x23a608880ff0019 0x29ea318c6f10c61))) (q (q (w 0xc9a378cba90dd6 0xea415687f90506 0xd061a087ae8507 0xea602180410679) (w 0x24b2364c6c90f5d 0x6dc166899b1216 0x177e2ef83d4859b 0x27d2486c60113e9)) (q (w 0x6e41dd492d8dd6 0x2ecc469800c9403 0x2b1e1c38a3294f7 0x122e15f848b00c9) (w 0x181c2ff892d0619 0x24341864607870e 0xe6e0e6839a921b 0x134a33ec2bd0cf9)))) (q (q (q (w 0x132c55e44118822 0x600087ae925b 0xf620e7c1cf11c9 0xf662c587590fa6) (w 0x225233fc2fd0cfd 0x22562c587590fa6 0x2322571cb331481 0xc3257cc38d00d6)) (q (w 0x1bbc56783310dfa 0x1bf617781230df2 0x2582567c3871499 0x1aa435787d30e16) (w 0xf14179438b8716 0x2586204882285e7 0x195257ec1bf035d 0xbbc1e74b138b9a))) (q (q (w 0x8fc4c7837c879f 0x77417786fb1122 0xdf61c88962847f 0x3324b1c1bb18a5) (w 0x58c0c145ed8bda 0x29de53b87ae9647 0x1bec1e7898f1091 0x7744364b3d85de)) (q (w 0x216c4fa4b5d85de 0x2dd62d5839890b7 0x6b2115c22b0be9 0x22646134b9b8156) (w 0x3f40b48b9b104a 0xec41cf822a81fb 0xaf445e422b9132 0x31413d809e974f)))))) (q (q (q (q (q (w 0x1194212409f8196 0x3163bd871b090a 0x1c1435489db1809 0x1d6e3ad879888cb) (w 0x78a089c1130f5d 0x3bc03088cf114a 0x47c10588b483c7 0x22d628187ec8417)) (q (w 0x82c07382b31091 0x1ac46081dd16ba 0x216a105c2ef03c6 0x1bb4448875d0f3e) (w 0x2932185c3870616 0x532375c6330dd6 0x186c48a485b965e 0xcc414a80389183))) (q (q (w 0x1f440a486a70f9a 0xe177800301ce 0x29fc25981650cf1 0x2c0c35988bf03b6) (w 0xcc410486d90dba 0xe617781230f9a 0x52e076814b0fc5 0x293437588c10dcd)) (q (w 0xe4c37541658c0e 0x181e0718a2e852b 0xe214ac0ed0529 0xe617787e31752) (w 0x2ea45268b030db1 0x78448c467985de 0x31022c7c2b90b1e 0xf1443a46b3841a)))) (q (q (q (w 0x1f4616789f08dd7 0xc7a1d3c3a70f5d 0x19c243ac1fb074a 0x315209cc1b70272) (w 0x30a43d746718222 0x23064d58b0e917f 0x235406180451839 0x10ea46aca57011e)) (q (w 0x2244e283f91706 0xc6248ac1b51892 0x11343d7431991be 0x6c40c381ae889b) (w 0xbf617e87ae830f 0xe1441b860110dd 0x16962d2890e906f 0x2ef21a7c34f0f5d))) (q (q (w 0xec43d7490f81da 0x7e60fc87ae8763 0x1eba0f6c1ed0f5d 0xc8c3d7431f863e) (w 0xc8619087ae8647 0x1eba1d2c3a50f5d 0xc9c3d74325864a 0x45e1828116864f)) (q (w 0x1eba087c10f0f5d 0x4043d740f981f2 0xc6e18d87ae8203 0x1eba08ac1150f5d) (w 0x7cc3d7434d869a 0xd0e1a187ae83e7 0x1eba1a2c3450f5d 0xc141dc42f985f2))))) (q (q (q (q (w 0xc5618a87ae8773 0x1eba18bc3170f5d 0xe7c3d742fb85f6 0x7d60fa87ae873f) (w 0x1eba0fdc1fb0f5d 0xc141ae41ff83fe 0xd66182835886bb 0xd521abc30506ad)) (q (w 0xc141004355860a 0x81618282048403 0x1eba1dec3050779 0xed43d7431d863a) (w 0xece1d987ae876b 0x1eba446c88d0f5d 0xc1406e48999132 0xdbe1b787ae81bb))) (q (q (w 0x1eba48cc92b0f5d 0x22ac3d7492b92d6 0x212e42587ae9157 0x1eba4a7c94f0f5d) (w 0x24cc3d749499292 0x24e649c87ae9267 0x1eba1e0c3050781 0x1c9c3d740e181c2)) (q (w 0x25ae4e987ae8e4f 0x1eba4a9c9530f5d 0x1fe43d749999332 0x269e4d387ae8ff3) (w 0x1eba4d5c9d50f5d 0x1dcc3d745118a22 0x246e48d87ae8ee7 0x1eba4e9ca730f5d)))) (q (q (q (w 0x205c3d7415b82b6 0x275656487ae902f 0x1eba4edc3051585 0x204c3d741d183a2) (w 0x209641287ae9027 0x1eba1e5c3cb0f5d 0x2ce43d74a6b94d6 0x41608287ae94e7)) (q (w 0x1eba017c02f0f5d 0x18243d747c78f8e 0x7260e487ae8c13 0x1eba561cb370f5d) (w 0x169c3d7469b8d36 0x2b2660b87ae8b4f 0x2f8a31dc63b0f5d 0x2c9c3d74b03860a))) (q (q (w 0x248649087ae961f 0x1eba1ddc3050775 0x1a243d7410d821a 0x205640a87ae8d13) (w 0x1eba593cbe90f5d 0xec3d7402d805a 0xdb61b687ae8077 0x1eba114c2290f5d)) (q (w 0xc144d44a15942a 0x105620a87ae9353 0x1e8a400c8010f5d 0x267c3d747a3860a) (w 0x25364a687ae933f 0x1eba542ca850f5d 0x2ba43d741098212 0x2aae55587ae95d3))))))) (q (q (q (q (q (q (w 0x280233fc67f0f5d 0x29f43d74305860a 0xa0e14187ae9403 0x1eba47cc8f90f5d) (w 0x8ac3d740fd81fa 0x1ebe43a87ae8457 0xdf243ac4a30199 0x2b34215437d83b6)) (q (w 0x19c5f34a7d8486 0x195c4e68654959b 0x189c17d8616939b 0xc9c2768a22966f) (w 0xdd41ec47738ee6 0x20923b9c58b0ee6 0x32480c8991202 0x6ac0528a2382d2))) (q (q (w 0xc9259ccb5f035e 0x155a1cfc2fb073e 0x185418b84c908b6 0x293c05d445b87ee) (w 0x16c5b68c04949f 0x1d5c38686b1029a 0x27325aec12310e2 0x2e4400a4b6d8b9a)) (q (w 0x2b7c30189810892 0x2db43dd8ab1080e 0x1ef424783cd17fa 0x147c28e88270e6e) (w 0x1c343a585030f6e 0x1dfc3a788410eae 0x2d7424785290ea2 0x563db84ed0f7a)))) (q (q (q (w 0x243640f87d31219 0x97c26a81650f69 0x194c32f87bd0572 0x1c141e888bd0522) (w 0x187430c80ed121a 0x18e427c87b709f6 0x18043f188910f3e 0x6e42874165870a)) (q (w 0xcb430289808a1f 0x9c42a1432d904e 0xe0400e8aea8a87 0x162c3e98781112a) (w 0x1816312864e8703 0x193e17783851481 0x25a244ac6eb168d 0xfec4ea4aeb8582))) (q (q (w 0x236e17e88da968f 0x7f42ab82890061 0xe4c27c868283fb 0x2d762788bcc8513) (w 0x99a25cc4b90875 0x171c23f88590166 0x2cc60278b3088ff 0x2ec62d181fb0ab1)) (q (w 0x2d2e09182ef1695 0x213a5dcc3410679 0x1643454bcd86ea 0x1fac0c0496f92de) (w 0x5fc00b831297b3 0x28ea00bc6b5103e 0x7ec1924be38cbe 0x274c04489de97cf))))) (q (q (q (q (w 0x26de28a89b697d3 0x13225fbc11902cd 0xa3c5864ae195c2 0x2fee2438424961b) (w 0xc6623383870631 0x21ba607c11b0d85 0x20d2437c2ef070a 0x1ada60bc2ef070a)) (q (w 0x21c1358a6709da 0x1ae43de8beb144a 0xddc56286e10866 0xc34377875317de) (w 0xf1c177851f0a3a 0x305c1ea886f078a 0x21e39b87cd070a 0x2fbc28f851d0d71))) (q (q (w 0x21c373874b177a 0x21bc1e383c5182e 0x147c28e8376810f 0x2022135c7030e96) (w 0xb043d283778376 0x21a35bc7bd0552 0x3ec006803301c6 0x41c3d5880f0216)) (q (w 0xa5a043c4d90f6e 0x26ec21d87bb09ba 0x175432c8a3b150e 0x2fbc28f83d50d6e) (w 0x207c41387530e0a 0x1ee418686e70dde 0xbbc26c87b7010e 0x42c07d800d01c6)))) (q (q (q (w 0x203c08387ab070a 0x13760dd8976810f 0x206c3d688ef0f4a 0x1adc4f986569037) (w 0x1dfc30f81290f7a 0x42c07d800d0e12 0x3ec006881b0f6e 0x203c08387ab070a)) (q (w 0x42c04387b10e56 0x11cc5a4408789b2 0x132425d800d0972 0x224048838f157e) (w 0x1ec1638a9f0186 0x145c5a280ab0536 0x183417587ba88e7 0x1eb417784c91886))) (q (q (w 0x11cc21883b507f6 0x21c28b8b450206 0x4c43d88abf0232 0x28e425344318376) (w 0x10e421b897d0056 0x98406f81750992 0x6ec5cd402b84ca 0x1d409580870056)) (q (w 0x10c40dd84d9157e 0x12743f4402b8156 0xac2818513002a 0x136409887b10232) (w 0xae21887ab0376 0xa45ea841f08fd 0x1f44472829b04c6 0x54056849d11ce)))))) (q (q (q (q (q (w 0x6ec26c84cb0a06 0x25f425c84c8802b 0x2ffa06fc08b011a 0x27ec1fd859f0bde) (w 0xb3c17086230536 0x10ec25c882c883f 0x3344ef81a50946 0x12744f844398186)) (q (w 0x107c21c80df015a 0x9ac5b68982883f 0x25f406f84c9095e 0x2afc08c83cd0116) (w 0x1eac3db81310f62 0x21645c640df8f7a 0x10e61e682e504d7 0xc41fd826b0535))) (q (q (w 0x239406184750872 0x9ae03a81bb015a 0x129c47281a51059 0x6ec26483f90876) (w 0x91c2b985d288e7 0xf3417284390496 0x1c2415c8b96848f 0x193c2db8bfd1666)) (q (w 0x212c13f83b910b2 0x91c066845309ca 0xfe401887bd079a 0x1eac28e843d0dc2) (w 0x184425c87b70a3e 0x9ac20d84730c1a 0xac00a841f01be 0x1d426c84310f56)))) (q (q (q (w 0x2afc08c80870376 0x4c43d884cb025e 0xae03d829a802b 0x21e32289570c8d) (w 0x1ed206fc1111229 0x313a00ac133002a 0x1eb2099c729092e 0x1bac35e42478796)) (q (w 0x15745cb86ac84d7 0x1ac18188f3029e 0x124c55c427f857a 0xb960dd8bb48537) (w 0xc9a12dc25b0f59 0x7d43d643b9874e 0x3e417e832283eb 0x4260ff810881f3))) (q (q (w 0x195c1ee85cf16ed 0x283c41243cb8ca6 0x25da20fcb9f13a6 0x6ba218c00d157e) (w 0x1a7c0b08415007e 0xd3c1f0815b157e 0x73a01fcb0f037a 0xbec0168373034a)) (q (w 0x178c3d288f10902 0x1e043a6877b16fe 0xd3c1f082a909f2 0x4243dc858b037a) (w 0x1dec50187a4805b 0xb43d5877314d2 0xa43dc81610b16 0x1ef401f81091232))))) (q (q (q (q (w 0x25040ad81d70f6e 0x1efc1f082a9161e 0x6f41a783e50cba 0xfe3078320805b) (w 0x2062016c1d10059 0x147c60c4109869e 0x19520e7c4f90c72 0xb444b8109053e)) (q (w 0x56e26c815a8213 0x1ef43dc858b1239 0x252455f83ca83a3 0x14cc49c81d703a2) (w 0xdd41a7860b0c26 0xe9c3d584f9112e 0xb43308a6d0f7e 0xa940d741d18212))) (q (q (w 0x1c6c3e981ce8643 0xc843dd8407111e 0x252455f816100aa 0xc863d5828d0996) (w 0x2dfc15280c30f49 0xf64226874d0f76 0xc843dc89730e4e 0xdd426581d7062e)) (q (w 0x1eea18bc7ab09f2 0x202450f8587128e 0x209c3a98b7f0f4a 0x162c31c87930f3a) (w 0x1eb41ba84cb0f72 0x2dbc3d584f90f62 0x1ef40e88317133e 0xf6c1ee815b0cc2)))) (q (q (q (w 0xe9c53687bf0212 0x136444b834f152e 0xbac2c24321805a 0xc8422d86890aa6) (w 0x74418b899f1236 0x1efc1d3834f152e 0x56c1ee83db14da 0xb433087bd112e)) (q (w 0x24ac26c87b70212 0x1ce03987ac805b 0x21fa016c80f0059 0x13e431c4109841a) (w 0x95c3d6415b8726 0x139c228843a83a3 0x67c0ca8c39019a 0x65604483d707be))) (q (q (w 0x67a068c01901a1 0x187c40142578226 0xc864b68648862f 0x28621a7c1471759) (w 0x197c5aa43cb838a 0xf6e21a87a887af 0x4ea1eec6631105 0xe1c564413b897e)) (q (w 0x11360da8a7a8873 0x1e3222dc08911a1 0xe1c4864473836e 0x5e078801688eb) (w 0x240223fc1bf0d41 0x76c53f4497836a 0x13960da8a68897f 0x1eb2289c2ef1349)))))))))) (q (q (q (q (q (q (w 0xb4c3d642d185a2 0xb5616a87ac85a7 0x1eb20f7c1ef0f59 0xb143d641ed83da) (w 0xb7616e87ac858b 0x1eb216fc2df0f59 0x15ec3d6455d8afe 0x15f62be87ac8af7)) (q (w 0x1eb21a3c3470f59 0xb843d6434d869a 0xb2616487ac85c3 0x1eb2163c2c70f59) (w 0x1ec3d6424b8496 0x1e603c87ac80f7 0x1eb203bc0770f59 0x7cc3d6407180e2))) (q (q (w 0xd2e1a587ac83e7 0x1eb21a1c3430f59 0x86c3d6424d849a 0x87610e87ac8437) (w 0x1eb210fc21f0f59 0x88c3d64225844a 0x7c60f887ac8447 0x1eb20fbc1f70f59)) (q (w 0x8843d6424f849e 0x94e12987ac8443 0x1eb2128c2510f59 0x9543d6425984b2) (w 0x8c611b823084ab 0x8ca117c237045d 0x8dc1014233846e 0x80611b82008407)))) (q (q (q (w 0x1fa102c2370409 0x8dc1ad407f846e 0xb9e11b82e686b7 0x1f22bfc2370b09) (w 0x8dc1ae407d846e 0xd6611b835886bb 0xa11bc23706a9 0x175432540038236)) (q (w 0x16160fa855486ab 0x15ca2c3c23504a9 0x214418945738446 0x13e443446118ce6) (w 0x180445646238726 0x162431c863309da 0x1f4c30881d70aae 0x18462ae85848c03))) (q (q (w 0x191611183470679 0x285a323c4bb1859 0x148410a464b8b46 0xb4c03b80cc842b) (w 0x88400645218116 0x1a7e17088748d13 0x1e9c3d580ed17a5 0x173c4e646a1870e)) (q (w 0xf8e1a683e28d6f 0x1c9e16a82c904cd 0x1efa0bcc1790179 0x1cae2768517186a) (w 0x25743df87ff0959 0x38c0bc87ab0e56 0x207c349878513ce 0x1b2c36886d306ea))))) (q (q (q (q (w 0x175415f8ad51072 0x14ec248806905de 0x20d45f9417983ba 0x218401e8848895b) (w 0x196441046938662 0x10d437f86708e57 0x88c1a383368ce3 0x16841fb85588dff)) (q (w 0x106c02787248ee7 0x1e92392c573068e 0x1bbc3578aa70a8a 0x1e9c3d983870626) (w 0x15742fd478181c6 0x2a8a3c6c2df0cd6 0xd1c3d8479d9296 0xdd4177818f07d6))) (q (q (w 0x312c189830f0f56 0x1e743b5889101c6 0x1e9c3da86430f7e 0x23ea0c7c5330c16) (w 0x21ec187c7a516c2 0x1e740c7876905ba 0x182c2998a2f0cc6 0x1e9c21b84350732)) (q (w 0x1ed43dd840709b2 0x1ef428483f709aa 0xfae22f84550f1a 0x1e743d28b610fed) (w 0x14cc305840705ba 0x13643d38a2f031e 0x14241fb84d50f6a 0x117c22a878d0f7a)))) (q (q (q (w 0x934125895e831f 0xfdc3dd818f0aae 0x63e33183eb08be 0x21ec18781d30a61) (w 0x14cc331879d0ed2 0x63c0eb855712da 0x117c22a878d0f7a 0x1eec20384d90f4e)) (q (w 0x14241fb84d50f6a 0x92e22981c2831f 0x2cfc2db811911ed 0x92c230852b0caa) (w 0x1eec20385250fde 0x14ac329424d879a 0x16bc0f8846112da 0x101c1878719049a))) (q (q (w 0x16843c6424d8f76 0x1c460643eb893e 0xb1404d800d014e 0x200444b83a70202) (w 0x184c49989390f5e 0x63c0fa834d0aae 0x29e1fb850908c2 0x29c24d84550499)) (q (w 0x1ed426c87a7086e 0x1ef428483f709aa 0x29e284824b07d6 0x2ee40c7c0a50465) (w 0x20045af8955035e 0x2f843d882f90682 0x74c3dd84d90f4e 0x66e0cd80c8849b)))))) (q (q (q (q (q (w 0x192125c5090495 0x1c8c2ac86d303ae 0x1e942ea830f0afe 0x804364809a80cb) (w 0x2b2c5ad43eb8052 0x26c0e681910312 0xfac2ab8a2f004e 0x26c42af409b8cd6)) (q (w 0x254c2db8533159a 0xa142fb87ab0aae 0x26c16c80990502 0x1ef424f866b08c2) (w 0x1ec420387a500ca 0x13643d380a717c2 0xfdc26a87b50f76 0x8ca04cc24b0a12))) (q (q (w 0xf9c4d4833f0782 0x19ac1718a6b1606 0x155c2bf8613145e 0x74c33484d90ab2) (w 0x26c100824c8137 0x318c23080910126 0x1ec412580990942 0x13543da80a717c2)) (q (w 0x13643d3850907ee 0x181c4e840998f76 0x1ef42bf82bd0732 0x1ac1fb8437086a) (w 0x13cc23381328137 0xe34053c1850856 0x1ab43df86b50e3e 0xc740a785a50d52)))) (q (q (q (w 0x101c292843d01c6 0x29a099c5d500d6 0x1aa435686b50e3e 0x902053c407029e) (w 0x1ac4369814d13c6 0xedc38b84290e46 0xe3405380eb01ca 0x12ec00687bf0066)) (q (w 0x4cc54d84c913f2 0x80417c809b0baa 0x14ec292843d03ae 0x1ac04c87b3080e) (w 0x13643d38be10f62 0xfdc26a87b50f76 0xe34053409b8a12 0x27e42ea80e30f7e))) (q (q (w 0x155c4b6857f145e 0x24c3d5809b0ab2 0x318c23080830122 0x1eec29d8525087a) (w 0x14241fb84d50f6a 0x1e9c03580990f66 0x26e25080b709b2 0x2104355805f1111)) (q (w 0x17e03588bd0e0e 0x914107801d0e21 0x1cec426898d11ea 0x29e444806b080e) (w 0x195c59c81111535 0x72c3de85db0b6e 0x29e42080a68267 0x1eac053877d0265))))) (q (q (q (w 0x1ef43df82bd00be 0x26c2c485a10b56 0x2643d9853b087a 0x13643d38be10f62) (w 0xfdc26a87b50f76 0x162414d405f8a12 0x1ed43dd840700ca 0x28a032c7a50f66)) (q (w 0x1a34323800d0066 0x1eac36e8113012e 0x1efc0a1883b070e 0xdd41b082990b4a) (w 0x11ac15d88ef07a6 0x118404180b9017a 0x1943de849f0b42 0x29c383868f0efa))) (q (q (w 0x1ac02f87a50576 0x1eec26c87a70a76 0x14241fb84d50f6a 0x1efa02fc0990f66) (w 0x75c0fa89f90f02 0xe642ac860b145e 0x10dc21a85a10aba 0x26428483f709b2)) (w 0x6580be 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412152194057900466201),(1,252557299467982551282696265747),(2,1918587496001439842308),(8,15975150599754777567237),(9,153933305790469),(10,1139494828498886721),(11,15384854802590412783621),(15,515045625780947561594479673489),(21,9335079406134445023319),(22,12953264180),(23,139100570230836),(27,1445703312832929799),(28,8377397775154481537004558327554073),(29,127008962437172),(31,1130506872912248884),(37,594281042772655960526140096644),(44,1261055727171215367),(47,1035953823477768233),(50,1085493969403257037),(54,6490650874821122007319212234022958),(56,79723788034088),(57,84121834545192),(59,79723788017704),(60,84121834528808),(61,84122371432488),(62,684622468900487209),(63,83572548509737),(64,1040455772629557383),(66,15385147562957692182545),(67,77380587633869427754631340),(76,1035953823477768385),(79,515044717463179285298995593348),(83,127243242994126699519877145),(90,113260906021007),(98,1873559574641500228),(100,7674638256168252833927),(104,1365185175439756402694),(106,15827698258648691277843),(107,4169256929272646778929),(110,100067571884085),(111,968387180119597189),(112,118208037281844),(122,1949923),(123,86321931657350),(124,828752501658509364),(126,720662261908250676),(128,10000425012),(129,8117414155484079988869),(130,6789185535630768283700),(132,31132791649410708484202504),(134,990907379897016372),(135,86321663090740),(137,10537312308),(138,10000310324),(139,5756068780064155664437),(148,2072817),(156,118210453282963),(157,1035946125621125267),(165,37780887443024900887068680),(173,14020088505352818434077),(178,37783470248423791700189209),(179,14430027926),(188,3245465341562101665653990000762897),(195,86321730330766),(199,8486285992060509085737),(202,5213057168912366278167256118657157),(205,544756488549351156386360295559),(225,123709823779009),(228,633901773380099974109601497140),(231,940872212958153023740040298525),(232,8560118003803140194344),(239,436899746759098376),(241,454892702778204165),(243,421966752096641590490151750466759366475797),(245,1769943792292634630),(246,95118829191208),(247,95118829854760),(248,125905692565544),(249,90718635196456),(250,125905154768936),(251,125905155432488),(252,95118829854772),(253,125905692565556),(254,69219341984059481622904965),(255,125905155432500),(257,1026915284114505769),(258,1026911433608568873),(261,37782658398024266944946201),(265,463901001544572935),(266,3992214523903731288613849752090623032835588102),(267,767611684168060962188527058950),(268,37783101313557161721536541),(269,100617059360808),(270,96218475716648),(271,127005338427432),(272,100616522227752),(273,127005875298344),(274,127004801294376),(276,8449626711987856973876),(277,69823804902882792161992756),(279,819750800901324841),(280,1035927981531652137),(281,1035923583015108649),(283,864792845494951977),(286,360325355262885896),(287,130869946607429905199472669),(291,1031427681042202664),(292,71939646596776408280121521),(295,128104178720808),(296,6789194543930004275240),(297,8560118009300832780328),(298,8560081975006121230376),(299,8117414157133615824948),(300,8560118009300832550952),(301,8560118009300698333224),(302,732948758531360015135107252228),(303,283758665985802284),(309,1319590429175767084),(310,3800484175735572308009),(313,15385147558008279416877),(314,126034501461787381667758092),(315,10268876934),(319,34155954870277359087591444),(321,76473413554707506146738228),(324,15385147560757058314260),(327,1657386790648406055),(329,13577312604387119865903),(330,37783433354930146722947097),(331,886398921851765678675059130444),(333,1657386792527601681),(338,1040455773099253903),(341,1441187618577834025),(342,139104060186812),(345,4611978777144930369544),(346,14429642884),(353,33852062992223840661471248),(354,106114751782952),(355,97318524297256),(356,132503030849576),(358,8892321541560777023636),(359,132503634845841),(360,106114751766568),(361,97318390079528),(362,132503030833192),(366,106114751537192),(367,132504104607784),(368,132503030603816),(370,113809722359953),(371,8855234388183684874281),(372,131956429430928),(373,16779108527),(377,562985691509088278),(378,139104395698333),(379,2072688),(380,12282388532),(381,12550823988),(382,12013690932),(385,4169401048307872243732),(386,5111724359635903771192778510401589),(388,11363464595622852853780),(389,37782916814576383022219300),(391,1477259850198597657),(392,309519165776233357734404456468),(394,101716839407668),(395,140754468577468),(396,114859759342597482102661173),(397,103916265185332),(399,846777896962129972),(400,76473265985273360310304932),(401,828760198978109492),(402,846774597487591476),(403,846777896022474804),(406,1022632168001088806074351689766),(409,2287643984011888607240),(413,124258640036018),(416,106115288719412),(417,101717106917416),(418,101717107744820),(419,106115288719400),(421,101717107744808),(422,106115287646248),(423,16979255321),(424,1823973793681547270),(425,106115288473640),(426,111233277801849628905512977),(427,864792845495762997),(428,833265996822650921),(429,864792845495762985),(430,864792843481686057),(433,118209782145156),(438,8560320698770512724020),(439,106115154231348),(440,124258908332187),(443,8855446058464407855239),(446,309503447969474753250602557458),(448,69288544861294173983790269972288438301),(453,1265580220942393389),(455,125358352932996),(458,14020088508101261893661),(459,2398355979150169522201),(460,8707908163813708087502),(461,8855450571411964747933),(462,139101174472878),(463,842263300809064500),(464,828746454008995975),(465,139100905914525),(466,106115557072948),(467,106115556941876),(468,101167351799943),(469,1153054008711553181),(470,139103590424749),(472,103915459944500),(473,139100905906228),(474,139100905775156),(475,224851335888900),(476,7121271964953813876788),(477,5111711971772292256281481385705525),(478,1135012671898484789),(480,1135011021691519029),(481,2398355982998929981462),(485,6789108968389319204997),(487,130868618329269356340879401),(491,1085491220020060320),(492,15385147569556372815908),(493,1085494519159013581),(494,123708011643037),(497,9445602263833277530152),(504,124833692403246359770488857),(510,1441187619047596049),(518,13208377720165559361615),(519,463918594066161671),(520,1040449725517127830),(522,8449455563653923258420),(527,72845455197978332723478580),(528,139103724904623),(532,12102523333613012975620),(535,23488888909),(536,720660062817886340),(537,224306412503116),(540,6789203543979815608381),(543,120407060586646),(545,1477236208484007941),(546,19647073926784455528464392),(550,990895282651799686),(557,66800272769640569601327237),(562,1030000267238164954842717691926),(564,1657386792527716400),(567,7305658333200229924999),(569,869292045398843534),(570,15385147566805177770004),(571,7637744768020833730696),(574,118211392831638),(575,66498041373283707463499912),(580,4612194980717195272240),(581,34156139261143708042731537),(586,4169401060404111065105),(587,8117351105088961257524),(589,123709689569425),(597,9334975842585475784852),(598,1000289706295338351192688705556),(602,1837518131762454546),(604,14161658060),(607,6287762396230307252567783200038930),(615,1540298698364862486),(616,15436669079),(622,84122707042439),(624,309518863544778468918638592008),(625,128452537753131901211975688),(626,58337607600926225503232140),(628,15101305038),(629,16980336797),(638,3542193746400837730332),(640,102815075901582),(641,16980353230),(642,986391683225854100),(647,1153054010859167901),(648,9445872513899069415476),(649,1000275199001013015807512641558),(652,29319771904422479869100076),(653,1135030266232430748),(656,7674624745369370665000),(657,192420776689742),(663,16174932161),(670,13024392226159095652360),(671,34155880939179279707873309),(672,3984951637365066612804),(673,1603336999258169389),(674,132506252443793),(679,16174817437),(680,72544257076034364935536773),(686,132506789388328),(688,13208377720165357772847),(689,31133049903827740552118294),(690,124825649622825273462874167),(692,123708950888593),(694,9224412486580292608150),(695,86321931657268),(696,9261337509272361509036),(697,8560329705973257527336),(701,128108608659496),(702,132506789404712),(703,131957033582633),(705,128108541542441),(706,8560320698773867495464),(707,4706088535477877643378293350645800),(711,34156213151735781605679149),(715,14021128846212858257453),(718,37480722248671019093557292),(723,9445872508950931685428),(730,9298244508218461790415),(737,1085494519158989007),(738,8892375605650314879142),(747,114852565098909483380736049),(750,10367579136663048814640),(751,34156213174242234870497328),(758,636374026791797746632246788232),(760,16845750444),(761,633898146676441616215547707565),(762,8523413684433733386406),(764,8892375605650248040624),(768,8458527445006288408157860892475445),(770,17181819099),(772,139104395993140),(776,8892362092100639424552),(785,4612172460518827008029),(788,1017933926738911410),(792,309521886043794948979329105940),(795,15385147562958698979373),(797,1044961019980455988),(802,1040437629076815912),(805,1085494519158644900),(806,1157556511042060466),(807,2398355982999265452054),(819,141304224686144),(820,16980385985),(823,213856219611140),(824,1139528916983324805),(825,15385147558008749203492),(826,2398355985746165415956),(827,9335097462319832473764),(828,51513832128326560638222427171619938329),(829,222652312633348),(830,4169256927622238248980),(831,103365100068916),(832,1017928976788996268),(833,15385147558008749203476),(834,3514653),(835,1445717610041311280),(836,824250550828695592),(837,1842001386330562566),(840,3481873),(841,51509025048696179136321836715130109956),(842,3547409),(843,213858904293420),(844,15973753025),(845,1062975421308510260),(846,3252501),(847,72845344517507293060857896),(848,47153715338154636757868566),(849,3173083187703512612868),(850,4169279426377646481416),(853,3449113),(855,3514649),(856,3547417),(857,89464680079549716725309476),(859,1080990919195885743),(860,3320765255823988736044),(861,3547421),(863,7121294479103190245517),(865,14943123723544997019654),(866,3252519),(870,1589797059492626440),(871,3481897),(873,3547433),(874,77380107959970117470134432),(875,216060075294796),(876,217707194990636),(877,4575211414528572620828),(878,222105241501740),(879,224854020571180),(880,222657145061452),(881,1843224),(882,1878068121400131634),(884,4611978786491718869030),(885,1751935993403334700),(888,37783433282871452972195881),(889,3121509),(893,3547447),(894,1059714455770170201917100335124),(895,1040437629077045288),(902,3547457),(903,3252549),(905,3318085),(906,3318111),(910,3023177),(911,3481929),(912,197367706468360),(914,4706091024657542326580500145471528),(915,132503634845736),(916,217709342736460),(917,139104395829405),(918,4612194980714644938793),(919,8449347462419258081413),(920,9261130317296189997108),(921,12282208403),(922,13577366650332836798481),(923,3383639),(926,3800421130838347161622),(927,3514711),(929,14906410399176231149609),(931,138004749852849),(932,508945242477723665),(937,3514721),(938,2398346974700297912356),(940,3416421),(941,1715962174986035298),(942,3481957),(943,2924897),(944,950360688727080999),(945,14020088513050473963580),(947,4612122911576070422557),(953,1085495068914720932),(955,94568537309329),(959,3481969),(963,1477242806694608904),(964,436899746759081992),(965,2097405),(967,1787959290313760772),(968,13577312605488041173069),(970,2213848007114865426452),(971,1153053460432085142),(976,623994625845600194305648066696),(977,5111761502976050173704969630416949),(992,9335178530950610395189),(993,132506655138011),(994,3579082725447514112020),(995,125906363555892),(996,14906410425564845817909),(997,108313439240333),(998,3383607),(999,1153052362061701318),(1000,72845455315073572302602373),(1001,3416445),(1002,563012082338471996),(1003,228702781145136),(1004,131401304367238),(1005,1071984270166614182),(1006,3210102802479491235860),(1007,139104060448988),(1008,37783433377477284535599152),(1009,11363757328498918924313),(1010,31133049881308641494245398),(1011,981885336094474395),(1013,2892061),(1014,139103724863681),(1015,10805313600),(1016,1711436584522055740),(1017,49483795251276),(1018,101715093749800),(1020,139102986444852),(1021,101715093651496),(1022,1059710829103454884412294357021),(1023,17247993920),(1024,1031425481684066356),(1026,16980385980),(1027,2398346971949840908308),(1029,7464798320405253933127126395519024),(1030,3023207),(1031,10268876852),(1032,9335137994716412084412),(1033,132503165042740),(1034,103366442246196),(1035,10000318516),(1036,1153027619828400281),(1038,123708011364494),(1039,3416373),(1041,360326454774513672),(1042,95669055627316),(1043,3383655),(1044,76473450493253093336817872),(1045,37782916652445147639242774),(1046,1139531666702352538),(1047,569517103203430547493825347719),(1048,72845455256526777952116878),(1049,1391681012522254396),(1051,37782510824075525559132180),(1053,1441220604597739537),(1054,2398346974700297912340),(1055,37783433282875301464260644),(1056,3449161),(1057,130868544510761266101559304),(1058,235851754471504),(1059,140754468790479),(1061,139100905914420),(1062,3449129),(1063,1441214007528095785),(1065,1080990366419910806),(1066,4612235510914415722556),(1067,1387141674270367780),(1068,1949883),(1069,1788082985371877394),(1070,1013430876397641885),(1071,139102919516317),(1073,3800421130838347137049),(1074,1441187617906696221),(1075,113263389155483),(1076,4612172460519632535612),(1077,4169401060404111065148),(1078,4611978786491584626724),(1080,193521630584924),(1081,9445818464106941382829),(1083,4612235516959917514800),(1084,14020088513050473668653),(1085,3514697),(1086,4169401036213244305413),(1088,34155733387751284634075144),(1090,218254266122244),(1091,102815075901590),(1093,3023129),(1094,846777897297674292),(1095,1477242806694625288),(1096,3547445),(1097,1477242806694625348),(1098,247607655226182268162763169796),(1100,103915527053364),(1101,563012082002829357),(1102,3023201),(1103,4169450602750603296816),(1104,508960090381402120),(1105,1794205),(1106,2531609),(1107,34156176249234388490338350),(1108,16174817452),(1109,828760199582089268),(1111,689131017068421252),(1112,436899743067701265),(1113,3579082725447514095624),(1114,139103724748993),(1115,1949915),(1116,4095636594410358423596),(1117,118209849516210),(1118,1441220604597764125),(1119,945863682880675892),(1120,911217564834384499353651109910),(1121,1135012671898640540),(1122,1044961022799282309),(1123,153934379556886),(1124,34154552751081375735660552),(1125,2398346971949840908296),(1126,2398346971950914674710),(1127,1261037034399662085),(1129,990895282853224595),(1130,69520577224711166858862737),(1131,15790975927630359339028),(1132,137454121574547),(1133,707147614802567220),(1134,1477224662806372377),(1135,208915598630972),(1136,3579082717203525869585),(1137,3579082725450198794288),(1140,10537312390),(1141,3023169),(1142,7674552683927042113669),(1143,1441187618913329169),(1145,216195324652494868),(1146,1333091880732508185),(1147,15237506057473788264470),(1148,9445602261633181294644),(1150,7674638264415596716168),(1151,1044962122512515238),(1153,1126031863674683579),(1154,1265555480454397960),(1155,1771072099553237975048),(1156,1657386792662171727),(1157,106115557081245),(1159,96725429056282854917644313),(1160,567044850418962585529831628948),(1161,693263953121495995176022327302),(1163,2140029502324100710409),(1165,828760198978150452),(1167,1071983720075149383),(1168,846777896962039860),(1169,508966136084504593),(1170,15089675365617135403014),(1171,1126003273486450845),(1172,1139548160517324957),(1173,12282175540),(1174,1761304),(1175,139104396026044),(1176,1044962122310688903),(1178,1477288985041903641),(1179,1477242804748034056),(1180,1022418281489924148),(1181,130302598029444),(1182,1031448572636569773),(1183,138004750196908),(1185,62870636617056572025143429),(1186,109412145545351),(1190,1139528916379344948),(1191,9445872480361213517876),(1192,202865264607240),(1196,66497856797758229383905413),(1197,53174799185879753336284697128371109894),(1198,13577366650332836921392),(1200,3210093770541023428615),(1201,936832844864520327),(1202,17181843628),(1203,2097275),(1204,4169459609948045951024),(1205,990910128676118580),(1206,1130533264211607716),(1207,15090697708022389874713),(1208,17181294764),(1210,1769967985911013454),(1211,87970997739655),(1212,720658413550444676),(1213,137453316399238),(1214,108313439338637),(1215,1080987069898653895),(1216,13208332681418425950249),(1218,140754468585660),(1219,37783101282018770190213128),(1220,1135044560554819776),(1221,2072640),(1222,1540287703248216083),(1223,11437373169107428777991),(1224,2072769),(1225,118208238592135),(1226,1585329197751697485),(1227,1085473625686278304),(1228,68916889231285581740482612),(1229,132504104681649),(1230,1711436584052031547),(1231,1130504672546816052),(1232,4612194980717128065053),(1233,16980517102),(1235,1139542110049198132),(1236,702645114753835061),(1237,828760199649271860),(1238,1040428282691240078),(1239,1949907),(1241,14020088501504192159789),(1242,15101288641),(1243,7564011834922329342097),(1244,4612122918724305535052),(1246,14020088505352482988085),(1247,196819494387791),(1248,118209782366374),(1249,17181843687),(1250,120960709066900),(1251,120960708673605),(1252,1477290084553531417),(1253,15385147566807593812028),(1254,131957369077952),(1255,140754267545775),(1257,1085464827512627252),(1258,990907379896852532),(1259,1949819),(1260,6493974569610130817159),(1261,864795044049289269),(1262,1603350193599430733),(1263,8892262985418631422092),(1264,13429734148748914237484),(1266,10330568524684251570196),(1268,130307430326404),(1269,11437445232199360462895),(1270,51509674068472335329081600336944316420),(1271,12102523333613684621382),(1272,7674638256168252850309),(1273,1657456062095958064),(1274,14020088513050138124341),(1275,14315177864286972772396),(1278,940942028867029691635065167925),(1279,15033630807),(1280,1085494519158644788),(1282,4169450602750603173905),(1283,1612350795918622799),(1284,4169459609949858037808),(1285,2072801),(1286,1085473625417842841),(1288,9335178527112722612397),(1289,34156213151733582917926950),(1290,8892375604550803234868),(1293,101167351906343),(1294,16980123805),(1295,13208332683068834242601),(1296,869298094659272849),(1297,86322065752196),(1299,14020966716625669070893),(1300,7708187255893969360900892949749789),(1301,1126026915805282482),(1302,4612194980714980483113),(1303,124809335308436),(1304,140749233717398),(1305,4612194980717128286268),(1306,113811198836886),(1307,140754267545831),(1310,1035927981531652233),(1311,1139548160517439645),(1312,2398355985748178911254),(1313,1441187619047546897),(1314,1261038133911388167),(1315,1080994217999245484),(1316,127008023134343),(1317,153933305790481),(1318,1387141674270367764),(1319,82212859367482298728587272),(1320,118211594543239),(1321,1153045213624926365),(1322,138554573168781),(1323,15436669071),(1324,17181581519),(1325,1657386792661819409),(1326,1135039063399170237),(1327,2695489),(1328,4612194980717128024093),(1329,15680241429891399680048),(1330,72845344589573134576918664),(1331,139104396026076),(1334,139101174472756),(1335,13208692997978132856902),(1336,1441220604597878837),(1337,9335079442968889991220),(1338,63144577091463313614227046648068063238),(1339,84672462872628),(1340,7600927853712000549007),(1342,6653363282440614524867427883622408),(1344,131957436235919),(1345,6789090952341408063624),(1346,950360687451996212),(1348,15238163583019384356886),(1349,1585335795895246877),(1350,118211593429015),(1351,1657386792662081584),(1352,1585335794821365789),(1353,193520556802065),(1354,869298094524989593),(1356,131957302001805),(1357,138003474841748),(1358,139104395731133),(1360,9445872508950931800237),(1362,1612349146651205719),(1363,153933305774097),(1364,139103389237426),(1365,9445602255585867341876),(1366,4612194980717128286244),(1367,52782598570060),(1368,1540287703248683030),(1369,594283460661044545149633478802),(1370,93702598165064096694992915),(1371,1648378493358686247),(1373,14315123789751604518916),(1374,704536),(1375,10268893316),(1376,8744747577974843482260),(1377,1139536060789006388),(1378,217709812572236),(1379,37783101282034714921148469),(1382,1261037034668236817),(1383,11363757335096324431892),(1384,37782252628212985899687982),(1385,132506655170695),(1386,10920927384338698674184),(1387,1071984270166999175),(1388,37783101318059662709833774),(1389,1333091880732491801),(1390,6789122481387425939592),(1391,1477237308465479748),(1392,1477301638150651983),(1393,122103906128053346454831126),(1394,8356632550800440628375754327113734),(1395,981886984556585095),(1396,100616321048628),(1397,4169459609948045950993),(1398,120407261946006),(1399,126457663250599),(1400,34156250045217882449068076),(1401,130868618288730361684992008),(1402,1860043276791988246),(1403,118211594469559),(1404,37783101119874337782046742),(1405,235852828254300),(1406,106112939597966),(1407,1387177408666705956),(1408,33853944789819433645621292),(1409,5756068781163868618805),(1410,208915598770267),(1411,1842020078028251140),(1412,1711436585125765173),(1413,66498188942734347585355909),(1414,911232072313303401007386591279),(1416,1787976884513071108),(1417,17181761743),(1418,968389378673025159),(1419,202317723459632),(1420,16175128801),(1421,1711436585125814331),(1422,869295344537772182),(1423,869295345343078550),(1424,9224453027221464154265),(1425,10478448742390829391884),(1426,132506655170758),(1427,1139534964633034804),(1428,137452846317718),(1429,1044961022799651021),(1430,13208364209364596613161),(1431,218254735982601),(1432,109413689344135),(1433,1819489987813892140),(1434,626473226597592412882832957588),(1435,124258908332084),(1436,824246703276302468),(1437,140749837885593),(1438,71946230002444430340019658803351011332),(1439,140749032390806),(1440,101167352135703),(1441,6494042131851214160008),(1442,9335043388883103547537),(1443,1031445275040849972),(1445,3209981195944441618452),(1446,11363649248705133297709),(1447,906265804603555089398026919989),(1448,76472675441738631404036244),(1449,10537345171),(1451,1842034374364053553),(1452,180326148710470),(1454,29319882571365127322697757),(1455,12282159236),(1456,9663881225),(1457,1261055728110739476),(1458,91819019935876),(1459,9335178533710396661980),(1460,7121289990348714778769),(1461,1661890389470289937),(1462,1080990919196008640),(1463,16778911919),(1464,990904080221462685),(1465,1843286),(1466,76473118411324070645317837),(1467,1126031863674306710),(1468,1035927981732978822),(1469,1396207697397170198),(1470,51509349564775770947007771657772408854),(1471,1585329197751697425),(1472,4169256927621164466193),(1473,986376289861664908),(1474,53174799185879753336284697128371150854),(1475,1441214007528112145),(1476,1481746407194722384),(1477,102266125295759),(1479,16779059393),(1480,13577312604388260847633),(1481,3210102794234831904775),(1482,12101573072442370629649),(1484,1076461478293659798),(1485,96218006110353),(1486,102266125279367),(1487,8892267488468502978696),(1488,2213847999418284015624),(1489,66498520984134821384265876),(1490,138000991568022),(1491,11806479219254303727645),(1492,11363757328498919055401),(1493,2072672),(1494,16979787863),(1495,16779108559),(1496,8892375604548789968948),(1497,8117414157133615865989),(1498,113810192122001),(1499,1139536614974398628),(1501,109412145610887),(1502,11807303351597028188180),(1503,153941291769878),(1504,85765463941141),(1505,125908712800453),(1506,1771072098453726347272),(1507,887271256247050257),(1508,12101951378110745485337),(1509,2048111),(1510,1441255792191217705),(1511,1253472),(1512,7674566190327542120583),(1514,1139543212379906212),(1515,2398324456700751585302),(1516,13023815680191956729876),(1517,2398315440155648008200),(1518,3210003715043230949396),(1519,71939572733229025648033926),(1520,463918594066292761),(1521,16175079631),(1522,30527775260712291088408584),(1523,8449455560357066211380),(1524,72845418304490185304350772),(1525,14906410399175895490589),(1526,1585329197751574557),(1527,193520556679197),(1528,14646845412659882409988),(1529,14906410425564845801527),(1530,14906410425564845760541),(1531,14430027799),(1532,12101573074643205824517),(1533,1477234009259425860),(1534,792315780617812745034083524637),(1536,9261193367140814684303),(1537,1477219162093846533),(1538,53174799185879753336284697128371142662),(1539,1044962122311327951),(1540,119697677108564913964982318),(1541,139104060407996),(1543,122414069660376405389795334),(1544,76169411036720840517574803),(1545,9298023808193461977243),(1546,15053106167432971141196),(1550,126457864577158),(1552,1441214007528095761),(1553,968374536742609041),(1554,4611978786491718869014),(1559,633894519456098771227775443104),(1561,193522435891277),(1563,8892262976621531725960),(1564,62569032400989367489888392),(1565,37783101264017565485015076),(1566,26296350433634148675690504),(1567,1085494519158980814),(1569,3800421122591674408982),(1570,14905261980171404451857),(1571,940937797626638517488289628182),(1572,14832746653),(1573,11363757328497979400217),(1574,283758665985826860),(1576,16980517071),(1579,360326454774513681),(1580,2097371),(1581,1031445275376517253),(1582,16175128769),(1584,37783101322569309785456700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742580,get4 s2742580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae415883671225 0x5fc1ea83d10242 0x1c143d5898d0292 0x24439b86af0d0a) (w 0x1e9437386ef103e 0x101c3d387490626 0x297c610409b8106 0x244051c7a5061e)) (q (w 0xe1c04d80ed0f56 0x101c3d381d703ea 0x5245b182148137 0x1cdc41386ab131a) (w 0x2e620387030e0e 0x48c3d883430671 0x175a090c6130232 0x1f4c39b88f7099e))) (q (q (w 0x4840a486a90d4e 0x3401980b907aa 0x38c29984070202 0xdcc5c540b9871a) (w 0xef406c81c1034e 0x1eac05c81171606 0x1d243d280910126 0x184c51780e3004e)) (q (w 0x1e9c04d855712da 0x1ed43dd840709b2 0x1943de805f0f66 0x26428483f709aa) (w 0x1a5452740278f7e 0xb0441187230232 0x126c3d28b61061e 0x9a04dc4810a5a)))) (q (q (q (w 0x1ef404d84610fbe 0x101c04c87b300ca 0x1ed426c87a70f76 0x10dc28483f709aa) (w 0xefc3f18246804f 0x1ec412f835f06ca 0xf4415c82b107e2 0x1c344488841117a)) (q (w 0xe343cf87930f32 0x26e3df87b30f56 0x2c241df82470f61 0x1efc3d9835f078a) (w 0x176438e89ee8173 0x1b7457884850e26 0xae415880b90d72 0xe3429d88bd07a2))) (q (q (w 0x2e63df87b30f56 0x10a206cc5b91211 0x1c3c597814f01d6 0x1dfc4c680d90e52) (w 0x1c2439b88410d56 0x14ec05c87030e0e 0x18e427987ab080e 0x1ecc3d5838d0136)) (q (w 0x137c31c409b8f7e 0x132430a832506ea 0x186c4fa81f50226 0xc3c08c87768173) (w 0x1e6439b88411562 0x1e9c25880b90f26 0x13543da840709b2 0x53c60184288173))))) (q (q (q (q (w 0x364394870f165e 0x1cdc420877f131a 0x1e4c3cc879b0d62 0x27ba08bc4070f3e) (w 0xedc3948717090a 0x486030805b165e 0x18e44de837504ad 0x10ac24284fd0267)) (q (w 0x149418781cb0242 0x72c099412182ee 0xa6c06c87a509fa 0x482099c1770a4a) (w 0x1df439b8841131a 0x2e408b81330ef2 0x1e9c29d85250136 0x13543da840709b2))) (q (q (w 0x29542d787bf0f66 0x10f401385890b56 0x1943de805f0f76 0x9e04c850907ee) (w 0x17e1108b5f0679 0x15cc20d800b0095 0x15ec29b8437086a 0x1a8407183048097)) (q (w 0xf343d3812317ba 0x1ec2032c7bf070e 0x16bc0fb80650096 0x16142aa85ab14aa) (w 0x1ed421a857b0732 0xf6c28484d50a6e 0xfdc26c8027086e 0x18043b088f48097)))) (q (q (q (w 0x48c40f884d0f62 0x232438287070232 0xd3c3df8387109e 0x1ac1e6853706ba) (w 0x1eaa032c2bd0f4e 0xc9c3df811315f2 0x232c0eb8375176e 0x1ec41ad8123178a)) (q (w 0x1ac15e80650076 0x13543da83cd0096 0x14dc26c87a707ee 0x10dc01383db0f7a) (w 0x128433185308097 0x1ef41aa87a503a6 0x12c3d9843707b6 0x1ab43bf871f0d9e))) (q (q (w 0xec3d88123029a 0x142426a87b5004e 0x19626c87a700d6 0x26632a893f0ca5) (w 0xd640a583dd0f55 0x1ed419482ef0246 0x26204dc7a700d6 0x312c0eb85570b5e)) (q (w 0x99a05cc53707ee 0x189c2e7890b185e 0x73429b86530caa 0x1aa440f80b90f56) (w 0xd3c3df806b029a 0x19401387b50f4e 0x198c1fb84d509b2 0x300205cc04b0f66)))))) (q (q (q (q (q (w 0x70c5c7881d0936 0x10dc21a80b90232 0xd3c3df809b0f62 0x1ecc03287b50f4e) (w 0x142426a84d90096 0xdd45b08c3c80cb 0x340e6819f0336 0x3b426487ab0976)) (q (w 0x1c943d88b4b01c6 0x29542d781d703ee 0x2cac2c285550b56 0x1ecc032857b0732) (w 0x13543da84350096 0x13643d3850907ee 0x9c29b843707b6 0x19608983b88097))) (q (q (w 0x144a04dc1ef04a1 0x260205cc6e11622 0x2244413879f0fe2 0x2f2c59641178dce) (w 0x88458e4121904e 0x7dc4624133826a 0x74209ac57b0a6e 0x99a0a1c25b16f2)) (q (w 0xce417f833d0436 0x5fe16a825a8297 0xce419e83010d11 0x5ac5ce800c830b) (w 0x6260d581af02d2 0x2c7a0c8c2c504cd 0x1e404d419b8602 0xc04340800d05a2)))) (q (q (q (w 0x4cc11186130c2a 0x10ca04dc3530dfe 0x2b642c88aff124a 0x184c4bd85f4834f) (w 0x88c13082650c1e 0x26e04d86ff0266 0x32096c12d0335 0x1cc03c824f01f2)) (q (w 0x17a42f786508267 0x74607a891e8337 0x806111857b11fd 0x2762107c5fd0c65) (w 0xb4c047821580e2 0x6d43998777001a 0xc5c4e7884a8497 0x7bc12a424d8c3e))) (q (q (w 0x95e20e8166849f 0x10c13381ed04b5 0x11412a4043843a 0x2f0c28a89c484bf) (w 0x15f410f85c484cb 0xa6642388b4850b 0x17ea16ccaa112c9 0xb8e2ae85a305aa)) (q (w 0xc162ae81f50ab1 0x17042fc88730ae1 0xc7616882668627 0x19541f386270b9e) (w 0x74c47c434f8ca6 0xd4e62c843a83a7 0x183c5c743619626 0x10c12943658dfe))))) (q (q (q (q (w 0x63e055818e8087 0x321ccc1f10c95 0xfae03983b980f2 0xd0c1d981ed1119) (w 0xfc4123808687e3 0x5043cb4087929e 0xd0c30f8086848f 0xfc65ab8432810f)) (q (w 0x412214c0191129 0x299421d445383da 0x11f4576843a88bf 0x25942f2865688c3) (w 0x16141828bb10c16 0xee412d43058aba 0x4141cf82c90086 0x1fec07c855d0ade))) (q (q (w 0x2a421d404383ea 0x126c06480cb0122 0x3265038ad88153 0xd4a07cc12f0fb1) (w 0x10ea1a9c65f17c6 0x114c41243b9815a 0xb1441244538ff6 0x119e0db83e105a2)) (q (w 0x6421cdc3470735 0x194c1f3862705a2 0x17602e89368323 0xb1454785f11795) (w 0x11ae1f082a905a2 0xbd421d850705b1 0xb6632c8c510e56 0x6ec21f8bb50875)))) (q (q (q (w 0x5fe0f6817e85eb 0x2da221fc61f0a21 0xd3423344a185ba 0x127c21d4467874e) (w 0x28dc3058313180e 0x2b5a189c7c30cbe 0x181421d45078b9e 0x9366288659049a)) (q (w 0x6d404782d30199 0xa1430582ea8a13 0xb2410f82588a23 0x4fc23742c98afa) (w 0x144e20b822500e2 0x17ca295c4850865 0x21644b287cf0e4e 0x197c3e1857d0b82))) (q (q (w 0x2ac16382a68a5b 0x2972153c5cf043e 0x2e6432b453188ae 0xcfc15182328a67) (w 0x8ca151cb310cae 0x18542b645598542 0x22ec0a0860f067a 0x15b659b82668abf)) (q (w 0x43e08789590649 0x18a21d8c3b117cd 0x196c21f457185f6 0x15ce27a8994887f) (w 0x2e94024c0490ab1 0x156609881af1642 0x2ea22c8c6eb1575 0xdfc4ce45a185de))))))) (q (q (q (q (q (q (w 0x9342e4884a8b4b 0xe1c41f424d925e 0x2c0410789be8b5f 0xe1c33c420f8d72) (w 0xf1c1e288910df6 0xbd609882f48b8b 0x117e5f4807508bd 0x11321e7c387079d)) (q (w 0x12dc5b783a314a2 0x19522e4c5170c3e 0x1dc00645d793e6 0x288c0cb45e580e2) (w 0x1454048807100ee 0x85228ac2e114ca 0x37c21d800d0122 0x17be1fd83048bd3))) (q (q (w 0x17ce577804d09a5 0x17e60fa855d04a9 0x104c269804d0082 0x1360da85e88083) (w 0x104e52b89450839 0x10ea2fdc1f70e5d 0x28ac06e882d16ea 0x180629b861f0a06)) (q (w 0x1ae214cc65d0531 0x32302c4fd04e6 0x134c19f84170602 0x31a303c22306c6) (w 0x30120d1c5210346 0x2c0ba4629970a 0x134420e86438362 0x44462d44d194ae)))) (q (q (q (w 0xc1e183814e8c8f 0x192e11187db1381 0xf3a189c57d0625 0x235457b43cf8b8a) (w 0x2bdc2a784d08b8b 0x194c31288a904c6 0x198432a85c718ba 0x14cc2af82328b8f)) (q (w 0x22ec19e860f00a2 0x15b2299c14115ee 0x2f0c21d85370452 0x6bc23e8a570156) (w 0x37a23ec4b709a6 0x2c522afc1b517d2 0x4fc23e456d827e 0x3840da855f001a))) (q (q (w 0x2f0c4e2447d9146 0x7160e28a648abf 0x6d453283b90195 0x196603d82e10773) (w 0xee4335c49d0875 0x2ed233cc2e114ca 0x622344c1b50282 0x2ef2047c089011e)) (q (w 0x19e2346c70d1122 0x1e9402a8679836a 0x1e92347caa7029e 0x196624084910cb2) (w 0x25a43d282a90099 0x157c3dc404d95d6 0x13437581870b1e 0x59c12b8a570016))))) (q (q (q (q (w 0x228c21d8671056a 0x118c3de87bb0b72 0x27a44e2400b8e82 0x24a447486710b56) (w 0x228c35b8a490876 0x12dc29283cd0016 0x296a005c4630c3e 0x92c3d2830f0e3a)) (q (w 0x50457b85b707fe 0x12dc00587b10cae 0x228c21d86710c3e 0x118c26b87a70f7a) (w 0x18ac27686db09fe 0x1802005c12902ee 0x1362bd8537180e 0x17243d28b6b0535))) (q (q (w 0x135c3d388a30876 0x10f4223844b0f7a 0x2dda005c1290016 0x17240da80df056a) (w 0x23a45a2429b8c3e 0x13fe25b82a71492 0x1c12005c4df0015 0x47c33d4017802e)) (q (w 0x2f5c25681e30236 0x12b6076838505de 0x276c21b85b11815 0x174c48184d104c2) (w 0x163e30f865708f2 0x1a0403b82d3049d 0xa9c30385670ad6 0x2bdc32b858f0446)))) (q (q (q (w 0xf343dc84ad0f62 0x3b45c087a50c3e 0x93e3d587bd070a 0xc22256c11917ad) (w 0x1a3400883d1112a 0x58c391870d1122 0x157c1f6882d1126 0x12b412b89a9138a)) (q (w 0x3b43f9846d08c6 0x1ef4127853b070a 0x4a42658abd0f56 0x13426b87b1096e) (w 0x4a42658abd049e 0x25fc0634011896e 0x1c60584371276 0x276c16384d10bca))) (q (q (w 0x174c481813b04ae 0x195c23c814114ae 0x4d4303404d8c3e 0x93c0088af7009a) (w 0x2af40768b810f4a 0xe1429283cd0996 0x4a43de84b70f56 0x13b43d584f709e2)) (q (w 0x2294347400b8016 0x1b9438d4011959e 0x14d42a084250c5a 0x120c201855f0f72) (w 0x1ca425a83ed08c6 0x3bc44283b7138a 0x228c00880e701c6 0x132c3d882ef0426)))))) (q (q (q (q (q (w 0x1eec3d584ef09ea 0x2c3df84f9125a 0x118c12b404d89da 0x39c35187f30066) (w 0x1ac43478a4b119e 0x27141f684270e46 0x6d43d28b610922 0xffc52b81af030e)) (q (w 0x132c451814115ee 0x13d40268329096e 0x13e449687ab09de 0x136276800b0f7e) (w 0x75c12982070dd1 0x53209dc2ef10da 0x120c20283ed120a 0x19ec54d878f165e))) (q (q (w 0x2ccc4c486d90d72 0x39c09d83c7078a 0xbbc00881e301c6 0x14941e687b106ae) (w 0x228c2be81470f7e 0x9a41cc87b90c96 0x2164288872704ce 0x24b4026857d0b82)) (q (w 0x1eac27784f509da 0x4600587bf09f2 0x1361f68c610f71 0x16dc2e68a9b0abe) (w 0x292447486550ca6 0x1ef424784b7070e 0xa7c12c413b9146 0x174c57780450b02)))) (q (q (q (w 0x61c23c82570abe 0x61e54088a302ce 0x23a462d804d1535 0x16dc0c3813f056a) (w 0x4ec3de86550ca6 0xe1c1e6824706ae 0x24b40a387bd091e 0x61e2bd85528277)) (q (w 0x1eac008866d0275 0xf3427687bf09f2 0x69a005c00b0a4a 0x2c5c01e828f01ce) (w 0x223c47a814f0bc6 0x210442686ab0efe 0x1c143838709103e 0xaf424788c9109e))) (q (q (w 0x10ea008c06b070e 0xaca09dc5c307b6 0x1dac3cf820f03b2 0x1ba41e783c7078a) (w 0x1ee409d87bb041a 0x228c29987b10416 0xd7403584b7070e 0x443de83cd028e)) (q (w 0x13d427787ab125a 0x1e92008c00b09f2 0x2d144e28589178e 0x1ef435b88e91252) (w 0x14941e681290c3e 0x13b43dd84b71492 0x1eac00887bf0016 0x27143918934834f))))) (q (q (q (q (w 0xaf413f80e315e6 0x13b409487bd0a4e 0x2c03580110f7e 0x213c3de41a7834e) (w 0x1ee43578bd50e16 0x2e845f2814f03ae 0x78e076838500d6 0x78c3dd827f05ed)) (q (w 0x1efc00581a701da 0x99a005c92d0022 0x1adc44383a31422 0x171461140118c3e) (w 0x1eda0d3c1b5097a 0x2e00581e389aa 0x11dc05480890019 0x10ea054c5e50396))) (q (q (w 0x126c05480cd0122 0x10ea054c5e50396 0x6e41eb865f0a1e 0x83e1638b428397) (w 0x17a2127ca510019 0x234c42f82dd176a 0x271212cc1b7075e 0xa3e474800d1616)) (q (w 0x262a159c01d07e9 0x4d400642f78016 0x532184c4b71492 0x11fa1abcb2f0f1e) (w 0x6dc5d9808900ee 0x234c35f81968733 0x3fe0db80ff02d2 0x11c42368b89061d)))) (q (q (q (w 0x1ef426583990fe6 0x2c3d987bd091e 0x162c27784f50f4e 0x1eac32387bd0f72) (w 0x1edc17b87bf09f2 0x2eec0b3419789da 0x4e40db82b5001a 0x13e43d58197079f)) (q (w 0x1ecc3db82f70f7e 0x153c3d541978016 0xbdc3df84f907af 0x2c3d981970f6e) (w 0xdd422687a4832f 0x162c0ee872d0916 0xf3c00386470f72 0x13b43df87bd091e))) (q (q (w 0x13e43d5800b0f66 0x153c3d943db8f7e 0x65c1ed800b07eb 0x1efc27c87ab0f4e) (w 0x2e26a87b705ee 0x65e367871f14f9 0x51c49642f78d5a 0x21c2005c00b07b7)) (q (w 0xa643df82890e9a 0x3b43db87bd0016 0x1ae214cc7a70f56 0x1dfc5038af1161a) (w 0x186c30e8593104e 0x21a43a587510bfa 0x123c43887d510aa 0xe4c3dd800b080b)))))))) (q (q (q (q (q (q (q (w 0xa644c887bf0f7a 0x1e2214cc7ab0f6e 0x1e945b08b7f0a7a 0x234c147813f04b2) (w 0x1ef400581b7091e 0x9663db8517075e 0xad404480771871 0xb740db80ad035e)) (q (w 0xa6412c87a6851f 0xad407f800c84b3 0xa3c62440ff8732 0x3fe3d2851301fe) (w 0xc3c08c83ff02cd 0x65205bc0b71496 0x11ac05b87a50bca 0x64435888410efe))) (q (q (w 0xdd43ab874f0ea2 0xf3c088840510e2 0x2c3de8139036e 0x114406640b78f76) (w 0x1efc05b8298832b 0x2de3d387b704b2 0x28cc55686b1060d 0x19c5bf87b90eae)) (q (w 0x2c09c80ff0612 0xa6405b87bd0f4e 0x2de3db82590f7e 0x199c54e8c511309) (w 0x2d8209cc3cd01ff 0x6040b181ab037e 0x4643578685029e 0xe4c3f187950dde)))) (q (q (q (w 0x3b400581390f7e 0x171a09cc2ef0f56 0x1ec41a388bb0c2a 0x4e605b87a70272) (w 0x22ca0dfc8331499 0x9663d28b610922 0x2de05b854f0271 0x256a09cc9df0875)) (q (w 0x47c08d870d0d62 0x21ac3e28757078e 0xe14076848f10e2 0xa3e3de87a70016) (w 0x18433d8b330f91 0x1a340a78a450236 0x1ac4386848f0f8a 0x1a4a14cc8710eae))) (q (q (w 0x3084213832b0706 0x1e945b084951496 0x1bec386848f05de 0x1d3c42087570d62) (w 0xa6407380ef10e2 0xa6a183c7b30f7a 0xc1a14dc51709fe 0x38c14d8517138e)) (q (w 0x1edc3d987bd0532 0x2254538429b8016 0xe1c563889b1876 0xa64077829b0f7e) (w 0x2c43887570e1a 0x1eac3db87b30f7a 0x2dc3d987a7051e 0x34c48b428f8f6e))))) (q (q (q (q (w 0x1f140a7829106ce 0xf44487818107aa 0x19b2148c38501da 0x91c230824b0ce2) (w 0x1f1408c824b836a 0x1aec14887ab04b2 0x1d5c38686b11122 0x1ecc3de848f10e2)) (q (w 0x228214cc00b0f6e 0xf602d814d007a 0x504351824b177d 0x39c01e87b10996) (w 0x1eac3d8829901de 0x1ac444886bb0522 0x123c43887570e1a 0x2c3db87b30f7a))) (q (q (w 0xf63d380b7051e 0x1b0c45e82711665 0x46c38286a902ca 0x20dc14481bf023e) (w 0x2c09487bf0d42 0x1eac07687b3070a 0x4a43df41658f4e 0x9c635482890497)) (q (w 0x6043df868511ad 0x132c35180d30252 0x53c01a80610016 0x3b41c282710292) (w 0x2dc3d581650f66 0xd601e87b70f4e 0x1a0c35488a30d1d 0xc642944061870e)))) (q (q (q (w 0x1ac43e9870b0eae 0x277a069c6a90d5e 0x1dc21d82b5011e 0x228c0da83b90a2a) (w 0x14a43d2848105c2 0x1eea0b2c00b1526 0xf1c30c89ed1312 0x9cc53885a50c6a)) (q (w 0x1d3438686fb0fa6 0x3bc07381650eae 0x1efc1c3806101c6 0x1edc3d9800b0252) (w 0x1424611406185de 0x1d3402a85290902 0xe1c12c8683029e 0x31320c0c00b01a6))) (q (q (w 0x29c41ea85a5144e 0x1d5c3a6870d0fa6 0x1efc1c3800b02ca 0x1efc0c080e305b2) (w 0x1ec43db87b305b2 0x2dc01e803500c2 0x2fdc46340358f4e 0x22843ab83ff0d62)) (q (w 0x1e9c035800b10e2 0xf63de80350f6e 0xd40358271029d 0x1e9c07687b7007a) (w 0xf42a780618f56 0x34c12540b78f66 0x2dc005806b029e 0xf401a87b70f4e)))))) (q (q (q (q (q (w 0x596132843a816f 0xb3c10589df0f72 0x14cc04788870f62 0x4643d281b51146) (w 0x34c1c388c711c2 0x12dc00581290f7e 0x38c1fa83cd06ba 0x1edc3d38061016e)) (q (w 0x2e26a803d006a 0x2bdc30a8049067d 0xf6c005403594ae 0xf601a81ae8017) (w 0x32024c2dd04a1 0x65a030c3a10796 0x2a4c50487510b6e 0xaf42478069016f))) (q (q (w 0xf60a0803c81a7 0x1a0c339842907a1 0x14a43ab874d0e1a 0x18c20c0c3871136) (w 0x96a0eec1dd0b16 0x1dda105c253147a 0x136a0d3c1a705b6 0x966005824b8a4a)) (q (w 0x63e19a818f035d 0x22443e98b090071 0x2374391871b0e32 0x99622584470882) (w 0xeea138c04b0875 0xfec2ab89110052 0x9ce474800d0f46 0x210412282b30859)))) (q (q (q (w 0x17843c2877d0da6 0xa464c887be851f 0x2cbc4b042998f66 0x2f7421980e70d16) (w 0x48c247851f158a 0x19542e7890a8537 0xace33181cd069e 0x2c3da829b0f79)) (q (w 0xa5415987aa860f 0x9c43dc858b0e5a 0xa565898c5912ce 0x1ef418387b70cc6) (w 0x1eda183c7b10f76 0x2b12184c7ab0566 0x994184431990b6 0x1eec18384f509f6))) (q (q (w 0x1ecc00587b50f62 0x2df2132c7a70532 0xa183c12305de 0x1be4357831912de) (w 0x13d428f8433060e 0xe1c8837f0246 0xf72184c3090f65 0xc3db830906b2)) (q (w 0x1eec3d387b30f6a 0xe4c3d5800b0f62 0x1ee2001c29904ca 0xd841b2872d0096) (w 0x1ef412c87b70cc6 0xc263d9829904cb 0x11a4200848512a1 0x10f403582a909fa))))) (q (q (q (q (w 0xd841cd81cd07ce 0x1eac12c87b70cc6 0xc241ba83930c5e 0x1ecc3de87b50006) (w 0x1eec14c87a70016 0xa543de400389be 0x21742278a9a852b 0x2c26d43098ca6)) (q (w 0xc6433182948633 0x1ec43dd82990f66 0x207c01c42958f4e 0xacc4f286a90d4e) (w 0xe63d8800b0f6a 0x38c0cf845506c1 0x14340e6885d0072 0x1e9c3d983190cc6))) (q (q (w 0xe4c3d5837f06ea 0xe614a87bb0532 0x1ee2132c2650f75 0x12c30c80e303ba) (w 0xe6c28686530612 0x1eac18c866306c2 0x1eec3de82650726 0xc14c87b30072)) (q (w 0x13d4568829a8007 0x133a01cc51f0a3a 0x48c0df86fd0e7e 0x1f4c39f8c46837f) (w 0xc1c56c86f50df2 0xe4202837f0722 0x844091851d0a3e 0x2c3da840710c6)))) (q (q (q (w 0x8540c583c08073 0x36c0a283e7061e 0x20740d682c50e32 0x16dc54085d311ee) (w 0x1fbc0e1865514b2 0x101c2ad82990c56 0x1ec45f081230f7a 0x2c3da80030f4e)) (q (w 0x36e3d987b70cc6 0xc3d8803909da 0x62e3d387bd0532 0x36c0df850d1781) (w 0x1edc00587b5080e 0xa6400187b10072 0x62e0c587a70f7a 0xe4c3d5850d01b5))) (q (q (w 0xa6401c87b70316 0x1ec400187bd0f4e 0x36e27c84048073 0x20740d6813702e9) (w 0x189c4da85250fde 0x4de3d986630ca6 0x9c3698ad50f71 0x1e942548723057e)) (q (w 0x120424d8a590856 0xe6c0e68a5300d6 0x1e9c32a8a81026e 0x2c3da84070ab6) (w 0xc644da86630f7a 0xe01c87b30006 0x25c2013c90b0899 0x147c35b86b904d2))))))) (q (q (q (q (q (q (w 0x14dc0c340398a4a 0x1e7c59e8894826f 0x137c46f85af1136 0x10ec2318aaf0c36) (w 0x2c3da87b90096 0x61e1c382ef0f6e 0x12143e98b050c09 0x10240a688230d52)) (q (w 0x2ccc36c867b165e 0x61c2c5830b03c2 0x1e5407380ef05e6 0x30941e382ef070e) (w 0x1ec400587b50246 0x7ac01b8bf281cf 0x39a01bc7450e2a 0x48c3ca8037085e))) (q (q (w 0x1ed43d8838705de 0x228c0bb87bd0016 0x48c12c86a10f7e 0x1ec43d38bad0f7e) (w 0xde00587b50006 0x35a073c2591755 0x1e5433a880705e2 0x9cc040843a81af)) (q (w 0x20628685370096 0x177c5b082a90151 0x100424284711046 0x2a43d240ef8f7a) (w 0x2a63de82a90582 0x17f430d8489155d 0x162c07780a910ee 0x228c04087b9145a)))) (q (q (q (w 0x3b43d587330372 0xf343de87b501ae 0xe1c19487b70016 0xdc12c87a70f7e) (w 0x35e3dd800301ce 0xaf41ae8a1b11e5 0x6bc052841b0402 0x2e043d281c10ad2)) (q (w 0x2c1e687a70f7a 0xc07387bf070e 0x3be12c87b7006e 0x1ccc0dc88a30101) (w 0x1e9c07780ed0f56 0x9643db8003079a 0x27f2040c0e7006e 0x17643ae879f0846))) (q (q (w 0x1dec3768891029e 0xe1c23a830d0d52 0x2a43eb40ef8b16 0x1eac1f688a31396) (w 0x3bc07180ed0992 0x195c2db85cd09d2 0x2e9417686150602 0x28b42c58223067e)) (q (w 0x35c08c80810f72 0x9643db87a70f7a 0x39c3df8387006e 0x2aba040c7bb0006) (w 0x133c31a88df16b2 0x1c1c39b87d31082 0x1ed420387030e0a 0x213c05483d481af))))) (q (q (q (q (w 0x12c21d846301ae 0x1eac3de83870f6e 0x228c00587b50fca 0x1ed43f287ab0e66) (w 0x9c2054c7bf0016 0x7042b48b770c4a 0x28c01b80a90232 0x2042ad87b5080e)) (q (w 0x2c07387bf070e 0x1edc3d387bd0006 0x14841dd40a984b2 0x2ce424d81110112) (w 0x35e0e0850d1146 0x11d408c876514dd 0x35c3d580ed0fca 0x1ee429a8a2d0b16))) (q (q (w 0x1e9c20380a30152 0x39c3df8387079a 0x20400587b50006 0x9643db80370f7a) (w 0xde34383d48007 0x70a040c66909b5 0x136c29784e9093e 0x19842978c590876)) (q (w 0x2a600587b30006 0x35e0db890b07c1 0x39e02a867916c1 0x16dc1718aa50f71) (w 0x1eec1a98655093e 0x209c296865f12ca 0x1ed418c80030d4e 0x24c1a940ef8016)))) (q (q (q (w 0xb84066865f12ca 0x1e9402a81c1094a 0xc0778acd029e 0x1e9c3d580ed0632) (w 0x143445181ca81df 0x61e18c80030223 0x2f244b640ef81de 0x194c38f85a30f76)) (q (w 0x75c35689651632 0x2f945ed814f0f72 0x2c3da87ab01da 0x1e9c077806b0152) (w 0x61c18c80030cbe 0xb141ce83e48007 0x2a632e8819037a 0x1efc3d980030fea))) (q (q (w 0x27e056809e81db 0x3be177820d0ac5 0x2a0421d84e70359 0x28bc07a851b08ba) (w 0xfec0188a550aa2 0x1d6c0ad418783ee 0x16042c585350286 0x1c08581870f72)) (q (w 0x1eec31585250006 0x2dfa0adc7ab0f7a 0x3405287a517b2 0x6bc07180fb02c6) (w 0x56c55f81610356 0x1ef400187ab09f2 0x6341b9826682b7 0x184c5178b6f0326)))))) (q (q (q (q (q (w 0x25c4b685510876 0xfec0188a55012a 0x3ca04bc8a303ee 0x1ce434e8ab10966) (w 0xfbc1ec8311158a 0x14d40a1854103ae 0x25c3dc85810b16 0x58455f812f001e)) (q (w 0x51c0ad8177020e 0x1ef4247862b0006 0x2c3da87bb080e 0x16ec0e787aa812f) (w 0x6ac3e988f702d2 0x10ac095871b0e32 0x123c001805507d6 0x25c00587b5080e))) (q (q (w 0x188a04bc7bd0f76 0x1ef424787b90b16 0x15540f88266830f 0x13042638371054a) (w 0x2afc0b081ab035e 0x62e2bd81350a6e 0x636162821f1359 0x5ac0c6831d01ad)) (q (w 0x182c152418d834a 0x2164133419385d6 0x128416887d9036f 0x6b40c9890b01ae) (w 0x41c0b0812f031a 0x1fd40c581870f56 0x1ecc0058003037a 0x13e430c8854830f)))) (q (q (q (w 0x5a43ec87ab0cae 0x1ec09581ab035e 0x61c00183eb00e6 0x1ef424780970257) (w 0xa6400187f5037a 0x183c59040978f66 0x25c04d81310672 0xc3fa800b037a)) (q (w 0xb7c50640978f66 0x1fd404b80030137 0x1e9204bc7b30006 0x1c6c3bd80a506aa) (w 0xa240d7800d0d96 0x38c07d81510216 0x2da0a8c7bd0006 0x2de2478069057e))) (q (q (w 0x221407480d511ad 0x12e45c9843d158a 0x58c1338371095e 0x6bc0d58bb50326) (w 0x7f40ac84f905de 0x35629b800f07f6 0x2f0c54d845d0329 0x3740b886170876)) (q (w 0x340d58bb50976 0xc1bb80d5157e 0x2dc3d287b102a2 0x1ee429b87ab09f2) (w 0x2c3da85250e5a 0xf7c4b840d58f7a 0x1e9406a82cb05ae 0x14dc3d584f9016e))))) (q (q (q (q (w 0x310c3dd872d0f72 0xd243d881bd05de 0x2c3da87bd0006 0x254058800c82a3) (w 0x242c133819f1746 0x56444381af0326 0x2c608381bd16a6 0x310c3dd815989da)) (q (w 0xc1a487b105de 0x65a0c3c00b0f6a 0xcc442b82390476 0x1e7c3cd86fb1122) (w 0xbbc32b86190c6a 0x63662480b08317 0x123c0c3818b0b9a 0xbbc62187bb0a6e))) (q (q (w 0xd243d8872d0f72 0x2c3da87bd0006 0x61c0af8150830f 0x3bc3d841518006) (w 0x1eec2ac840701df 0x61e001800b0f6a 0x3ec085815312f1 0xcbc46083c881f7)) (q (w 0x75c33986f50ef6 0x23437080310e02 0x2a3a0a9c2ef087a 0x2a5433982a90ef6) (w 0x19342ab836903ae 0xd7c0a984b90b66 0xfec0fe89710bea 0xe8455f822f0836)))) (q (q (q (w 0x17343d280fb02c2 0x62c05b85b70b9e 0xca439687b90a6e 0x5443de848f0c56) (w 0x6f40c3851f0a3a 0x25c00587b50006 0xa643d584f90f66 0x3ec5948a7882a7)) (q (w 0x2c7c0b081af0c1e 0x5440a987b10262 0xa6404b8003037a 0x193440c40fb8f66) (w 0x6ac25d80c101ba 0x1d455f800d035e 0x62c05b87a500de 0xca439687b90a6e))) (q (q (w 0x13e400181bd091e 0x139c26440c18f56 0x8401286150fce 0xea40068b1f0356) (w 0x3043d8812d0262 0x61c0a887bd01f6 0x1ecc14c8003037a 0x249c1334021812e)) (q (w 0x2a6c30a82eb1216 0x17340c540c18992 0x7f406084ed1892 0x41c0b08abf07f6) (w 0x1ef439687b90a6e 0x123c00181bd030e 0x2b7207dc1510f7a 0x54407d87b10262))))))))) (q (q (q (q (q (q (q (q (w 0x67a07dc003037a 0x242c06b826704f6 0x55c0d788870326 0x8ba06bc107037a) (w 0x55c58f81af0326 0x223c1ff857715ce 0x186431a87991082 0x216407a86570c1e)) (q (w 0x35c2768c490b9a 0x1540de87bd1146 0x2c0c3802101f6 0x25c00181bd02a2) (w 0x1eea010c7b30532 0x1ec41778c4318ba 0x2c3da80030692 0x101c59d80ee81f7))) (q (q (w 0x1ed462e87bb0cc2 0x8407d80030016 0x1efa010c7b3012e 0x9dc0b040978152) (w 0x582054c07b06ee 0x1540ef40ef87d6 0x6f43d584f902b6 0x101c3de848f0006)) (q (w 0x3ee00587b50f76 0x3ec0b483eb15b9 0x3ee00181bd0356 0x1ef424781bd0255) (w 0x3ec3d9800301da 0x46400187f501da 0x26c01083290f66 0x3b63d980030fea)))) (q (q (q (w 0xc0de8853163d 0x3b43d8809b0c8a 0x1fd401081190f66 0x16b404e409b8006) (w 0xeb459f409d8b56 0x1fb43dd40ed8cba 0x1dac5da8a1f0a06 0x1ee40bc823f0f4a)) (q (w 0x1ef450e87ab01da 0x1ec40de809b0232 0xc3d980210692 0x3fc00587b50f7e) (w 0x12fa07dc7bf0f66 0x91453a82090c3a 0x1b4c44887d30486 0x2e54391871b0df6))) (q (q (w 0x494177851f099a 0x3fe15f8069024e 0x1ef400183490f62 0x2f0a095c00b0f6a) (w 0x23142aa800d02e2 0x45c07a885703ae 0x1ee43dd857f1502 0x2cfa0a8c7bd0e5a)) (q (w 0x3520a9c2d707be 0x5dc27c815102be 0x35605287b10006 0x3543d58c49004d) (w 0x6bc05280ab02a6 0x1e945da84cd0356 0xd240de81190256 0x26c001800b0f6a))))) (q (q (q (q (w 0x9e07d87b30042 0x41c16683ab132d 0x6f427684f90f56 0x27845fd40d58cc2) (w 0xedc31c876d0866 0x76c3e9887b0cde 0x168442b87650ed2 0x9b42db8117165a)) (q (w 0x317426686550f76 0x49c092851d0a3e 0x2c3da86610baa 0xc1a487b101aa) (w 0x1ecc010809b004e 0x344526402781f6 0x1c8c36988910482 0x49c203820d0856))) (q (q (w 0x35406b87ba81ab 0x1eac083816100aa 0x4640a384ed09f2 0x1ef400181bd091e) (w 0x54206ac00b0f6a 0x6bc3d280a5176a 0x1eec20380ff0356 0x2c3da87bd0232)) (q (w 0x76c339871a81af 0x2b143878b1113de 0x10f419d40fb899a 0x6ac5da80dd01f6) (w 0x123c08c80b70f4a 0x1cb43dc85370652 0x1ef406b800b0f6a 0x1ecc06a8003037a)))) (q (q (q (w 0xa64013809b0042 0x1d405a81ae8137 0x8b4006810b02c2 0x4b40de8b291642) (w 0x1ec458f860f163a 0x4643d980030136 0x6aa04dc0270042 0x28341f2899b06d6)) (q (w 0x46400181bd0cc2 0x9c01087b30136 0x9e55f81888043 0x211c0768119030d) (w 0x26e00181bd0daa 0xab418b80030fea 0x841ba87ff130a 0x25a05bc7b30f7e))) (q (q (w 0xc5c00180b70136 0xdd43ff8985055a 0x14bc3d987bf0042 0x1ecc3df87ff130a) (w 0x140204bc02106ea 0x99c443865701f2 0x128416282d10be2 0x1eac0e3837507c2)) (q (w 0x1ecc01080970726 0xcc204dc0030fea 0x1f8437b8ad90412 0x2de03482bf032e) (w 0x2ed40aa845b157d 0xf7c30c80b70f4a 0x173432a865701ea 0x1ef40e380b1031a)))))) (q (q (q (q (q (w 0x10c2058c3490f62 0x2c206acb530206 0x71c1bf818702b2 0x8404b83930f56) (w 0xbbc04d87bd091e 0x1ecc00183490f62 0x2c3da851f0a3a 0x90c1be82448163)) (q (w 0xafc5ca87230da6 0x2ed462440d780d2 0x133406b87a501aa 0xdd40588119024a) (w 0x1eac0e3800b0f6a 0x1ef401080970726 0xc1a487b10136 0x24f417340b18f66))) (q (q (w 0x1ae4491828d07da 0x1e943de84f50c5e 0x1f2c06040dd8a6e 0x2da060c19f04f6) (w 0x30462485cd13ae 0x1ee429b80dd020e 0xe441bf87a502f2 0x147c28e87bd091e)) (q (w 0xbbc058837507c2 0xe4c3d581c7030e 0xc3d98021012e 0x2de04d800b0f6a) (w 0x11c05f80f709c9 0xf845108473110e 0x133406b4047838e 0x26c3de80b7024a)))) (q (q (q (w 0x2c3da80470f4a 0x25c1c987ab0162 0xc3d9802106ea 0x2d43078b288137) (w 0x4c419e8b1f035e 0xdd4023809b0f62 0x25c1c987ab038e 0x2c400187b30042)) (q (w 0x25c1c987ab0a9e 0x3ba010c0210f66 0xd2c09881b30e66 0x1d44574047820e) (w 0x26e3d08c48812f 0xeec16d8a650271 0x26c00181071706 0x26e01083cd0a4a))) (q (q (w 0xbbc1c282c11079 0x2212058c0210f62 0x5ec56280bd00ae 0x1a443a98b7f17de) (w 0x3a407887090e16 0x1ef416080b107aa 0xe1400587b50252 0x225202bc4910042)) (q (w 0x19cc0428a7101e2 0x187435c870d0d06 0xadc15787570e9a 0x13e43b38a9310aa) (w 0x1ec41c280570f7e 0x1ed428f851d0042 0x1e4202bc4910016 0x2cca042cbef113a))))) (q (q (q (q (w 0x2c4440f864f169a 0x2ff456286e10e0a 0x2c628f851d05de 0x2c404285b71399) (w 0xf343dd81350f72 0x1ed401087b10a4a 0x21600787bd0016 0x129a058c1bb16ed)) (q (w 0x7bc23b803107f2 0x2de16985210116 0x187c042855b0161 0x8402b87a5002a) (w 0x24c06640858006 0x10ec5e1838f05a6 0x5bc0b884c904ce 0x6bc0d585030156))) (q (q (w 0x12ec03d81bb05ca 0x137413b8085001a 0x15c3d28003002a 0x602042c1290042) (w 0x2c627c848f1342 0x21a205ec08d0d3d 0x7bc240828b0b12 0x99a05fc5210116)) (q (w 0x6ac21d80ab02e6 0x3060dd82e5035e 0x60a00fc49d003d 0x120404185290fd6) (w 0x58c0d289f10186 0x17ac4a182548107 0x8d44b286570bce 0x18944c480831736)))) (q (q (q (w 0x2fc060801f0876 0x5dc2928007017a 0x1efc27c807b0376 0x24c34f401f85c2) (w 0x5bc0b882670876 0xb940d781ab0156 0x25dc006807b0376 0x2c43de801f157e)) (q (w 0x6ec04287bf077a 0xf3400180570f4a 0x843d8838502ee 0x7643598b4e803f) (w 0x2fbc36b859d0ee2 0x21343bf8753151e 0x1c2c3b380370f9a 0xaf438187070e12))) (q (q (w 0xe14247884f0a7e 0x1bc428c405785de 0xf1c4c4861910aa 0x310c32782f30f76) (w 0x149400587b5079a 0x13e401082ef070a 0x5c5f540838f7e 0x10f456286e11622)) (q (w 0x58404b81710876 0x6ac052816304ee 0x841c282e5035e 0x2c3da851f0a3a) (w 0x20c08c80030376 0x1efc27c88e10f4a 0x147c02b87bd0252 0x1ed43d883850a3a))))))) (q (q (q (q (q (q (w 0xf3400f82370016 0x179c12d40178042 0x2cec32b8ab305aa 0xc0417f860f0296) (w 0xcf410d82230672 0x1e40f781310696 0x4c41a581850296 0x2a3c30f8bca803f)) (q (w 0x1c243b3877f0f7e 0x15e247884f057a 0x23425185ed0cad 0x2ac4b280c10be2) (w 0x1d409881bb035e 0x31642f588b68107 0xb6c0458175019a 0x2403a808304c6))) (q (q (w 0x2609881bb0356 0x16a461f82050515 0xb3c21d818f0126 0x5c419c833f04ce) (w 0x24006830102de 0x6bc0d580ab014a 0x23843d281bb176a 0x4a43df83bd09f2)) (q (w 0x5dc1e680570f7a 0xe1400b801f0262 0x2600580210006 0x1e9421d80151769) (w 0xf5437082c1087a 0x1eea00bc1b317e6 0x111c21d8adf16da 0x1d4c29486db087a)))) (q (q (q (w 0x1494383870b1082 0x147c28e87bd091e 0x2cc2e88bde803f 0xba45a88007026a) (w 0x354560809d0876 0x1f040cf8b350956 0xf3400f801706ea 0x147c28e81b30a4a)) (q (w 0x8427585170c56 0x41c30f87b50f7a 0xc00487ab0016 0x1d2c2b9806c802f) (w 0x290447b83c70e06 0x2a0420381af0232 0x1ec40d982ef0f76 0xc00487ab0f7a))) (q (q (w 0x2c3da851f0a3a 0x7e2db8021070e 0x10ec26483f70099 0x183445181071892) (w 0x16dc00f89890b9a 0x243d580030caa 0x149433687bd091e 0x843df8387079a)) (q (w 0x1eaa00bc7b1002e 0x5c0018009008e 0x227c2238922802f 0x1f041e3858900da) (w 0xaf424788ef1486 0x147c28e861f0f7a 0x2c3da8021002e 0x138c1aa87b8803f))))) (q (q (q (q (w 0x1c24420884d0efe 0x84034801f0e0e 0x18200fc7bd002e 0x2d4c00f87a5002a) (w 0xc00487ab020e 0x5c3d883cd046e 0xe8c59a401f8042 0x4c459086b70022)) (q (w 0x187c28b85250366 0xf34001801f020e 0x4601080090f56 0x213c384877f0bad) (w 0x1efc3368387057a 0xf343de80170022 0xf52008c5250042 0x5e1c38a71188a))) (q (q (w 0x3cc2598ab11569 0x2b3c42b80191622 0x1c143e68737103e 0x1a7436280170e06) (w 0x14741c38ac50dc2 0x79c33940178a3e 0x16542cc86fb0d06 0x30cc43487570e9a)) (q (w 0x19e200cc38709ea 0x5c3d2401f80f6 0x228c32c8019003e 0x243d58003028e) (w 0x8400587b50022 0x76c05c8ac4802f 0x23843aa84f503b2 0x14741c382ef0576)))) (q (q (q (w 0x34457140198a3e 0x263c2d08acf10ae 0x1c0c38287cd103e 0x7e1c382ef0e86) (w 0x2b44768831004d 0x1b8421e843b093a 0x147428f80190f4a 0x5c00f88a30366)) (q (w 0x1eac00881290f7e 0x51c01080090f62 0x2e00587b50006 0xc00487ab008e) (w 0x1a4405080ba802f 0xaec4778709035e 0x26a00cc0690922 0x1e9417a80970122))) (q (q (w 0x6cc09887330032 0xb643df83870006 0x243d580110016 0xa004c021002e) (w 0x422001c009179e 0x19a43d94009880e 0xb442d9400b8f7e 0x362008c25b0aa6)) (q (w 0x1c1a00bc40d101a 0x2e0c33c4019814e 0x82a00fc0770112 0x7c006402184c2) (w 0x9e10d8336803f 0xfc2023ca490019 0x1362ec85db090a 0x13d421284490c71)))))) (q (q (q (q (q (w 0x2c4c61f4057890e 0x316c12740618cbe 0x23f2036c4b71786 0x13d460a4077858e) (w 0x1ee03d8a828107 0x21628289b70875 0x22600183b5147d 0xa7c2a9813304a1)) (q (w 0x1e2c32b8641134e 0xc42587fb03ea 0x1fec1938939133e 0x22e001880f03ea) (w 0x23a048c0030499 0x145c1da819f002a 0x5600181bb101e 0x227c1c4837916b9))) (q (q (w 0x1a6c55f4093806e 0x212c05580f5035e 0x25e00181bb1816 0xf4c43285910d65) (w 0x14a43ab870d0da6 0x24c2c4809709da 0x16ec3d280150f56 0x18c03485b70b72)) (q (w 0x101c10680091426 0x22c24782bd0a76 0x1f1c3d880910f7a 0x173425c40158006) (w 0x16ac13389cd166e 0x1adc4258c0b1422 0xc29b861f0a4a 0x18c5b6850280c7)))) (q (q (q (w 0x149401680150f76 0x2f3c00187b50122 0xb43df84d70f66 0xc2b840158006) (w 0xa143088bc304ce 0xc29b8a010b86 0x1a240d3816480c7 0x22e00181410076)) (q (w 0x4440a89310019 0x4d42c2845714ba 0x7d429b857b026e 0x28aa048c003069a) (w 0xc17e867f0c7a 0x44c036894c812f 0xc33f885f0a2e 0x12dc1fd80468137))) (q (q (w 0x27606381d4808f 0x8cc070829d12fa 0x2cc460e800d00fa 0xfec57b803d006a) (w 0xbe44e08141096e 0x15b412840358006 0x284413382c5043a 0x29b418f82fb0c1e)) (q (w 0x1ef201ec00303ea 0x26a03ec003049a 0x59a04dc00303ea 0x342f9829f04be) (w 0x2dbc32b854d056a 0x18fc13389c518b6 0x187c0fa84b70b5a 0x130c60540a18006))))) (q (q (q (q (w 0xbec3c580a10aae 0x7d433f83250c26 0xa7c04e40a18006 0x1144bf84130ba6) (w 0x16ac49d865714ae 0xad4528832102ce 0x45400684c7098a 0x5433f809b0142)) (q (w 0x175429281f5096e 0xc3df807d0c3e 0x95c022809c8137 0xad4253816716ee) (w 0x271462d843712fa 0x195c54080150abe 0x94403887a4813b 0x45418d8b81001a))) (q (q (w 0xa7c04e80e30202 0x2dbc32b8503134e 0xdd41da83b31096 0x175429281f50136) (w 0x187c3d9892d00fa 0x3203ec0030f7e 0x19dc04b82670a0e 0x15ec09b8135166e)) (q (w 0x1efc25b807d0a6e 0xf203ec00303ea 0x45400684b7098a 0x29b433f834d064e) (w 0x1efc03e800303ea 0x9343df403d83c6 0x1524593407d8006 0xbc4a6808906b6)))) (q (q (q (w 0x25e001861f096e 0x8344408a8d120d 0x2bea04dc2bd00d6 0x2b6c26486d109da) (w 0x27615e81d70a96 0x233408c82a309a5 0x2aa404e832506ea 0x38c04d87b105f2)) (q (w 0xaf425b87bb04fe 0x2f1204ec0030c3e 0x10540eb841717ee 0x2d72050c003064e) (w 0xde41c4846d0412 0x19f418188f31166 0x2c6247806b057a 0x38c05086b71095))) (q (q (w 0xec3d8835b0162 0xaf404b87ab013a 0x54292807d0f7a 0xf403587b30f7e) (w 0xa440f18003125a 0x1abc27b87fc807b 0x1f60918b630f8a 0x25e01e80150495)) (q (w 0x101c2078a8915c9 0x1ec421081230f76 0x21c3d587bd051a 0x196c21f8a671096) (w 0x25c3db850b100a 0xf43da80150f4e 0x21e00187b30f7e 0xaa43dd801907a9)))))))) (q (q (q (w 0x172c41485f70af2 0x18840e48bc30932 0x2d9c2d383750c1a 0x14ec2cf86651022) (w 0xf43da80150f4e 0x1edc28580870f66 0x6600187bf012e 0x108438380a70f75)) (q (w 0x20141ba884b109e 0x1edc00c87bd057a 0x14ec3d98087012e 0xf43da80150f4e) (w 0x1efc04080030f7e 0xefa00ac03d002a 0xc2ae8043142a 0xf637187b68033))) (q (q (w 0x1cba021c00311b5 0x1552040c00303fe 0x18ac2bd81370a62 0x21e00181f5002a) (w 0x2dbc5e18c490219 0x267c54288a3020a 0x2a204bc003101e 0x1a6c3d28abf0376)) (q (w 0x1d9c13c82870582 0x123c04b87ab077e 0xbec00c87b30f7a 0x246c49c83270f6e) (w 0x18ac0fa84d90ff6 0xc016880f002a 0x33 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(1,53),(2,1918587496001439842308),(4,31133049948863736691630088),(5,15100510272),(8,343044507402265591544284910129212891922472),(9,153933305790469),(10,1876092),(11,4169450606049742217295),(12,15369183272),(15,596735461761282129832096874536),(16,574473698252265859756670091304),(19,828762948696924200),(21,9335079406134445023319),(22,12953264180),(23,139100570230836),(26,38219950105277692210048143163428896809),(27,4169450593402942357552),(28,42540164215408514502084484573033873454),(29,127008962437172),(30,786456),(31,1130506872912248884),(32,4888627756005556645476356460019752),(33,86321730322579),(35,1040457422433984658),(36,58337459945912690623447080),(37,15369773261),(38,911158025127214130058922303546),(43,114860054490505409966161980),(44,1261055727171215367),(46,1477242804748034053),(47,828762945810890792),(48,1085494519159070934),(49,1085494519158988840),(50,869295894159401012),(54,69219120722232881943052434),(56,79723788034088),(57,84121834545192),(59,7674633752568625430568),(60,84121834528808),(61,6789090952341408063528),(62,153823748563345367667284652675146673496084),(63,83572548509737),(64,1031410636062523525),(65,1837537373954220110),(66,7600905323069748445329),(67,8855477612803756892200),(68,139105000063133),(69,72846230208941702486589585),(71,720662262109577357),(72,9298240004069145452584),(73,2292179709580527356068476905439261),(76,17181761708),(77,4361238033757563871141476685914137),(79,515045625780875495203341926532),(80,38386103582459725257928296824970616840),(81,5313171238473513271321),(83,127243242994126699519877145),(84,4868332957631082428957446001270824),(90,113260906021007),(91,4868332954305946075159262550597672),(98,1873559574641500228),(100,7261412157273295615087827338346542),(105,571996606628054973955877183505),(109,4612194981816639651869),(111,968387180119597189),(112,118208037281844),(115,8892312514561117986825),(119,55616491349509745386078248),(122,1949923),(126,720662261908250676),(128,10000425012),(135,66497856856305024539598900),(136,16175079581),(137,10537312308),(138,10000310324),(144,15238136561420479160361),(148,2072817),(155,1062976521021718568),(157,1085494519159013591),(161,574473698252265853157117050920),(179,14430027926),(191,72846340749789057327202344),(196,774707107375267972),(200,1153027620096704552),(203,1052320973002253923653435858952),(205,137455128617137),(209,4219177004745136744132275436822568),(219,15973335212),(226,72845344589571485041041544),(232,130857387212871),(233,9445746381770670088244),(239,436899746759098376),(241,1761376),(246,95118829191208),(249,90718635196456),(250,125905154768936),(252,95118829854772),(253,125905692565556),(255,125905155432500),(257,1026915284114505769),(263,6457081081462711713832),(265,463901001544572935),(267,767611684168060962188527058950),(268,37783101313557161721536541),(270,96218475716648),(272,100616522227752),(273,127005875298344),(274,127004801294376),(276,8449626711987856973876),(277,69823804902882792161992756),(279,819750800901324841),(280,1035927981531652137),(281,1035923583015108649),(286,360325355262885896),(291,140753596244151),(292,71939646596776408280121521),(293,14362542177),(296,6789194543930004275240),(297,8560118009300832780328),(298,8560081975006121230376),(301,8560118009300698333224),(302,732948758531360015135107252228),(309,1319590429175767084),(314,126034501461787381667758092),(321,76473413554707506146738228),(327,6571780519281169461847835686543368),(329,13577312604387119865903),(331,886398921851765678675059130444),(339,127005338247208),(341,1441187618577834025),(346,14429642884),(353,33852062992223840661471248),(356,8892371076208741384232),(359,132503634845841),(366,106114751537192),(367,132504104607784),(368,132503030603816),(373,16779108527),(377,562985691509088278),(379,695794241688064404482488082440),(380,12282388532),(381,12550823988),(382,12013690932),(386,1085493417431433256),(391,1477259850198597657),(393,1085494518890553384),(394,101716839407668),(401,828760198978109492),(402,846774597487591476),(403,846777896022474804),(406,1022632168001088806074351689766),(409,2287643984011888607240),(416,106115288719412),(417,101717106917416),(418,101717107744820),(422,106115287646248),(424,1823973793681547270),(425,16175079628),(427,14647975832659295354884),(429,864792845495762985),(432,17181761740),(433,118209782145156),(438,8560320698770512724020),(439,106115154231348),(448,69288544861294173983790269972288438301),(453,1265580220942393389),(458,14020088508101261893661),(459,2398355979150169522201),(463,842263300809064500),(464,828746454008995975),(466,106115557072948),(467,106115556941876),(472,8449410521610939695156),(474,139100905775156),(475,224851335888900),(481,2398355982998929981462),(487,118210453282948),(491,16174817308),(492,15385147569556372815908),(497,9445602263833277530152),(510,1441187619047596049),(514,4612194981816639914044),(519,463918594066161671),(520,1040449725517127830),(527,72845455197978332723478580),(537,224306412503116),(540,6789203543979815608381),(545,1477236208484007941),(546,19647073926784455528464392),(553,783712657093328936),(559,4888600509535820726267678190247988),(562,1030000267238164954842717691926),(563,106113408598056),(567,7305658333200229924999),(574,8892362086050708987956),(587,8117351105088961257524),(589,123709689569425),(604,14161658060),(615,1540298698364862486),(624,309518863544778468918638592008),(625,128452537753131901211975688),(628,15101305038),(648,132506654728232),(653,1135030266232430748),(657,192420776689742),(661,1837530776414593100),(662,132506655137832),(663,16174932161),(673,1603336999258169389),(674,132506252443793),(686,132506789388328),(688,13208377720165357772847),(690,124825649622825273462874167),(695,86321931657268),(701,128108608659496),(702,132506789404712),(703,131957033582633),(705,128108541542441),(706,8560320698773867495464),(707,4706088535477877643378293350645800),(715,14021128846212858257453),(730,9298244508218461790415),(750,10367579136663048814640),(754,80274080735272),(759,1085493413203574824),(760,16845750444),(764,72846230033291969760231464),(765,8449315930624192716840),(772,139104395993140),(788,6491064353745087077183190567428102),(795,15385147562958698979373),(797,1044961019980455988),(801,8043618171440029876359),(821,1085487370991141009),(828,8892312514568165326888),(829,222652312633348),(830,4169256927622238248980),(831,103365100068916),(843,213858904293420),(844,15973753025),(850,4169279426377646481416),(855,3514649),(856,3547417),(859,1080990919195885743),(860,3320765255823988736044),(861,3547421),(865,14943123723544997019654),(870,1589797059492626440),(873,3547433),(876,217707194990636),(878,222105241501740),(879,224854020571180),(880,222657145061452),(881,1843224),(885,1751935993403334700),(889,3121509),(893,3547447),(902,3547457),(903,3252549),(906,3318111),(912,197367706468360),(915,132503634845736),(916,217709342736460),(920,9261130317296189997108),(921,12282208403),(922,13577366650332836798481),(926,3800421130838347161622),(927,3514711),(931,138004749852849),(937,3514721),(940,3416421),(943,2924897),(945,14020088513050473963580),(947,4612122911576070422557),(953,1085495068914720932),(959,3481969),(963,1477242806694608904),(964,436899746759081992),(967,1787959290313760772),(994,3579082725447514112020),(995,125906363555892),(998,3383607),(1000,72845455315073572302602373),(1001,3416445),(1006,3210102802479491235860),(1015,10805313600),(1017,49483795251276),(1020,139102986444852),(1021,101715093651496),(1024,1031425481684066356),(1029,7464798320405253933127126395519024),(1031,10268876852),(1033,132503165042740),(1034,103366442246196),(1035,10000318516),(1042,95669055627316),(1043,3383655),(1045,37782916652445147639242774),(1046,1139531666702352538),(1047,569517103203430547493825347719),(1053,1441220604597739537),(1056,3449161),(1057,130868544510761266101559304),(1058,235851754471504),(1061,139100905914420),(1063,1441214007528095785),(1066,4612235510914415722556),(1068,1949883),(1073,3800421130838347137049),(1074,1441187617906696221),(1075,113263389155483),(1080,193521630584924),(1084,14020088513050473668653),(1086,4169401036213244305413),(1093,3023129),(1100,103915527053364),(1103,4169450602750603296816),(1104,508960090381402120),(1105,1794205),(1107,34156176249234388490338350),(1108,16174817452),(1109,828760199582089268),(1112,436899743067701265),(1113,3579082725447514095624),(1115,1949915),(1116,4095636594410358423596),(1118,1441220604597764125),(1119,945863682880675892),(1121,1135012671898640540),(1122,1044961022799282309),(1132,137454121574547),(1135,208915598630972),(1136,3579082717203525869585),(1137,3579082725450198794288),(1141,3023169),(1143,1441187618913329169),(1147,15237506057473788264470),(1155,1771072099553237975048),(1168,846777896962039860),(1173,12282175540),(1176,1044962122310688903),(1190,1139528916379344948),(1198,13577366650332836921392),(1201,936832844864520327),(1202,17181843628),(1204,4169459609948045951024),(1205,990910128676118580),(1206,1130533264211607716),(1210,1769967985911013454),(1211,87970997739655),(1213,137453316399238),(1215,1080987069898653895),(1216,13208332681418425950249),(1219,37783101282018770190213128),(1225,118208238592135),(1228,68916889231285581740482612),(1232,4612194980717128065053),(1233,16980517102),(1237,828760199649271860),(1239,1949907),(1241,14020088501504192159789),(1243,7564011834922329342097),(1244,4612122918724305535052),(1247,196819494387791),(1248,118209782366374),(1249,17181843687),(1250,120960709066900),(1252,1477290084553531417),(1253,15385147566807593812028),(1257,1085464827512627252),(1258,990907379896852532),(1262,1603350193599430733),(1268,130307430326404),(1269,11437445232199360462895),(1275,14315177864286972772396),(1279,15033630807),(1282,4169450602750603173905),(1283,1612350795918622799),(1285,2072801),(1295,13208332683068834242601),(1300,7708187255893969360900892949749789),(1303,124809335308436),(1304,140749233717398),(1306,113811198836886),(1314,1261038133911388167),(1315,1080994217999245484),(1316,127008023134343),(1317,153933305790481),(1322,138554573168781),(1323,15436669071),(1328,4612194980717128024093),(1329,15680241429891399680048),(1337,9335079442968889991220),(1339,84672462872628),(1345,6789090952341408063624),(1349,1585335795895246877),(1352,1585335794821365789),(1353,193520556802065),(1356,131957302001805),(1357,138003474841748),(1362,1612349146651205719),(1365,9445602255585867341876),(1371,1648378493358686247),(1374,704536),(1375,10268893316),(1377,1139536060789006388),(1385,132506655170695),(1391,1477237308465479748),(1392,1477301638150651983),(1396,100616321048628),(1402,1860043276791988246),(1404,37783101119874337782046742),(1406,106112939597966),(1408,33853944789819433645621292),(1411,1842020078028251140),(1417,17181761743),(1420,16175128801),(1421,1711436585125814331),(1425,10478448742390829391884),(1426,132506655170758),(1432,109413689344135),(1433,1819489987813892140),(1439,140749032390806),(1440,101167352135703),(1443,1031445275040849972),(1455,12282159236),(1456,9663881225),(1457,1261055728110739476),(1458,91819019935876),(1463,16778911919),(1464,990904080221462685),(1465,1843286),(1469,1396207697397170198),(1475,1441214007528112145),(1479,16779059393),(1480,13577312604388260847633),(1487,8892267488468502978696),(1491,11806479219254303727645),(1495,16779108559),(1505,125908712800453),(1506,1771072098453726347272),(1510,1441255792191217705),(1511,1253472),(1512,7674566190327542120583),(1520,463918594066292761),(1521,16175079631),(1525,14906410399175895490589),(1526,1585329197751574557),(1527,193520556679197),(1528,14646845412659882409988),(1530,14906410425564845760541),(1531,14430027799),(1532,12101573074643205824517),(1534,792315780617812745034083524637),(1539,1044962122311327951),(1540,119697677108564913964982318),(1543,122414069660376405389795334),(1544,76169411036720840517574803),(1545,9298023808193461977243),(1561,193522435891277),(1563,8892262976621531725960),(1567,1085494519158980814),(1572,14832746653),(1579,360326454774513681),(1580,2097371),(1581,1031445275376517253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1bc20f81c50cd5 0x117c55f8043001a 0x228c0d9880f13a6 0x173c32840978006) (w 0x2f0c62488991536 0x27600188a3010a 0x124403482bb0011 0x1c0c3e6832c8163)) (q (w 0x2152059c20d07a2 0x16f42fe877112ea 0x147441385651302 0x15c35c40b9880e) (w 0x1c0c3c9871910ca 0x2cc1e383c50172 0xe3427c851d0a3e 0x2c43d280970f56))) (q (q (w 0x175401687b3080e 0x7fc46240578006 0x57439840b38006 0x2afc00681af0086) (w 0x15e423d897b0166 0x14dc5928ad3187e 0x203c00a80570f76 0xc26587b7005a)) (q (w 0x26dc4bf846e8167 0x23c44c823117a2 0x10c00680031462 0x1e9402a8081157e) (w 0xca42ad80b10012 0x6cc315866d101e 0x1edc24787670f56 0x1ecc3de82bd002a)))) (q (q (q (w 0x16fa004c003005a 0x1dd41478ab7088a 0x13bc39486e10e1e 0x1a4069851f09ea) (w 0x272040c48f057a 0x14dc04087a51626 0x1eac0d980090f76 0x1ef415e848f0ece)) (q (w 0x14ec3db80b30cda 0x1ecc40780150c56 0x2af426c8003005a 0x179403b40098032) (w 0x44c28680fd092e 0x8aa00cc0030382 0x6bc01f8145009e 0x3f424b80ab05d6))) (q (q (w 0xc0e081130a1a 0x1b6430d8878809f 0x243d340778e52 0x11e33f80468013) (w 0x20617e81010645 0x1612032c34d00c9 0x14dc2bd8087008e 0x1960018064808f)) (q (w 0x10ea00cc49b0031 0x17bc451800d0082 0x44c1cf872701c2 0x15743b984b70f56) (w 0x2c8a020c00303ea 0x22f459981b104de 0x13e438686bb07a2 0x304c0d8408f871a))))) (q (q (q (q (w 0x154c1348613064a 0x30cc31c85890b36 0x131c04787570f3e 0x1b0c52b83050ede) (w 0x46408d811f09a6 0x18c25b862b0a76 0x241e681f50aba 0x1041c684f902ee)) (q (w 0x23e00180150f7a 0x3411a88c30cfd 0x17bc15a84d300a2 0x18c25b83290c56) (w 0x540bb83cd03ea 0xb842fc40518006 0x276001805516c2 0x14404e808f0299))) (q (q (w 0x14600487bd0082 0x30cc1e283c71601 0x1c2c3ab863907a2 0x1abc358838b0fa6) (w 0x13e41c680510d52 0x1ef400a853b0082 0xb7c01088a88083 0x18c02087b3069a)) (q (w 0x7d419487bd0aba 0x28a010c0030f6e 0xec41ba8b3f036a 0xffc329860f064a) (w 0x240fa811902ce 0x5431583cd0cda 0xc01081130baa 0x6d415a89768083)))) (q (q (q (w 0x142fd80cf001a 0x4c02a805b16c2 0x1eac020814d0292 0x1b2009c0030012) (w 0x21c4276896b01c2 0x316400986b10eae 0x18ac1e6866d0f6e 0x44c01085d5002a)) (q (w 0x11a009c0030f56 0x1012020c00303ea 0x1eec00984f9071a 0x8400a85d50082) (w 0x2bf418740138f6e 0x4640b383ff14ae 0x9441768b7a8083 0x2d8407182dd0646))) (q (q (w 0x1040a6814900aa 0x1d3c37d86b11082 0x2443d58a910eae 0x4c3d9834d00ca) (w 0x1edc01085d5091e 0x7d400480150c56 0x4e3da84d50006 0x24009814713fd)) (q (w 0x10600180808043 0x18ec12d8b6504a5 0xd34020855d05be 0xd4a023c00303ea) (w 0x842ae81f50ee6 0x124c11e40518006 0x125c1f687a516c2 0x29543098b710aae)))))) (q (q (q (q (q (w 0x54315819f064a 0x18e00181130f7a 0x18c1ba80190145 0x143402588a30372) (w 0x8409181f50f56 0x1ef40098009080e 0x18e00187bb00a2 0x12c441380c90c65)) (q (w 0x1f7435385ff0c06 0x101c09182f316c6 0x5ec13a4065871a 0x7a415c83950b26) (w 0x3ac1a886c10dba 0xe3423287d300ca 0x101c431821100c6 0x1ef429d87bb081e))) (q (q (w 0x48c00a805105e6 0x18e00180090026 0x124c16085b714c5 0x5343d285750d5a) (w 0x95402a85e5008a 0x19fc13e836d044a 0x16142c484570b66 0x14dc2bd8137010e)) (q (w 0x7d400a862b00c6 0x1ef400980090246 0x122022c00300a2 0x1c640a6830f00aa) (w 0x126001834d0d4e 0x12447b85b70d31 0x1eec2038863040e 0x24c400840498246)))) (q (q (q (w 0x4dc2c2836d08ae 0x5431585370af6 0xc0fa834d0082 0x1ecc02387bd0092) (w 0x7d40098021008a 0x134a008c0030012 0x210c08c87231392 0x124415d8907072e)) (q (w 0x1ac106847d0f4a 0x13543db84b70022 0x22da009c0030012 0x1eec010c13b0b82) (w 0xf5c3d940138026 0x2262009c7ab0026 0x26c3dd80a10d6e 0xca41e682bd06b6))) (q (q (w 0x44c25b806b028e 0x4c3de80110012 0xc3d584d50f6e 0x23143098324808b) (w 0x156c2bf83cf03fe 0xe9c00981130022 0xc3d580450f66 0x31243078bae8027)) (q (w 0xf3c0ff8c5b064a 0x1ecc1d380130f76 0xc3d58113008a 0x1a9c3618bea8027) (w 0x11608f811b0e06 0x1894398810102e9 0x6c402281210c4e 0x4640b383ff14ae))))) (q (q (q (q (w 0xc1e6855b02ee 0x18e461989f6808b 0xe2c3e987570dd6 0x53419986a90d62) (w 0xf341c6835b008a 0x13e403581470652 0x182c1144045841a 0x259462c843b1786)) (q (w 0xc330852f0ca6 0x14ec3de80450f66 0x440048013002a 0x1b4c360825c808b) (w 0x1d5c205801b06a2 0x21c445088b30f12 0x14ec1068045091e 0x13e4004801100d6))) (q (q (w 0x1160018013002a 0xffc3588bf70299 0x1ef443888a10eae 0x13e402287bb0042) (w 0x24008806b002a 0x1ed40f187b50026 0x132c0a3824a8027 0x11600480130043)) (q (w 0x1143db84cb00c1 0x240098be10f76 0x173417b40478022 0x1e9421d84931496) (w 0xaf41ad804f1146 0x1ac0a38329079a 0x2f843dd81230996 0x198c1b040498f7a)))) (q (q (q (w 0x12c02380490f66 0x1eec29b80450f6e 0x44004801317c2 0x198c0258360808b) (w 0x1ac43ab8a8b0f6e 0x2f843dd806b029a 0x11c3de8af90f66 0x1143d58011002a)) (q (w 0x2600480130246 0x46001866303a5 0x1064042807f00a5 0x99c51a8227015e) (w 0x1434089819902d6 0x4e001813d0372 0xc00487c70f61 0x17c00640458f4e))) (q (q (w 0x7d41a180411002 0xc00487b105f2 0x22fc24881de808f 0xd43d283ff1662) (w 0xec40a0808b02ce 0x1ac0a382f90226 0x11425b803b008e 0x1ec426a87b7079a)) (q (w 0x2712024c0030012 0x8cc28d8261006a 0x59c598841d102e 0x5431581411382) (w 0x1140a382f90076 0xc00487b109aa 0x1ed402387bd0092 0x19b41234035879a))))))) (q (q (q (q (q (q (w 0x18ac1e680350baa 0x1ec43da84d5002a 0x20041b140358012 0xd43d983410672) (w 0x243d882f90f6a 0x8402240358006 0x43c0064049806a 0x1ccc28682f90026)) (q (w 0x2d1a009c0030372 0x143451a81890972 0x12e001804b0372 0x275435384af15e9) (w 0x4645af814d07f6 0x143400988990096 0x1eec17c81130762 0x11c03581470076))) (q (q (w 0x1ec402280350996 0xc02487b70012 0x25b41fb83528027 0x25940fd85a30ca6) (w 0xc02487b70cbe 0x2e9c00987aa8093 0x1ef415e80a70e0e 0x11c00a853b0092)) (q (w 0x243d8803b0f76 0x4e0018045006a 0xd044008b5f06dd 0x1ec417c80130f66) (w 0x1cf2004c0030012 0x1b345494013880e 0x7e200ac0690576 0xc19140358006)))) (q (q (q (w 0x11600183408077 0xc92023c0030749 0xc19340498006 0x14600181128097) (w 0xbf2029c0030229 0xc0f2405f8006 0x18e00182f880c3 0xbea036c0030629)) (q (w 0xc1da407f8006 0x21e001880e8103 0x24aa045c0031131 0xc455408f8006) (w 0x26e001884a8123 0x1cc204ec00301c1 0xc4cc40a18006 0x29e00187f88147))) (q (q (w 0x2002c0030009 0xc4d540018006 0x2ce0018a768157 0x209205cc0031025) (w 0xc53940bb8006 0x2fe0018608817b 0x2482060c0031585 0xc45f40c38006)) (q (w 0x3260018814818f 0x2532067c003102d 0xc57440d18006 0x3560018aaa81a7) (w 0xba06bc0030505 0xc1a2402f8006 0x376001856e81b3 0x125a070c0030701))))) (q (q (q (q (w 0xc01640e98006 0x3b600187fa805b 0xfa078c0030699 0xc0f9403f8006) (w 0x3de001834281e7 0xf8a07cc00303d9 0xc23340fb8006 0x3fe001845281fb)) (q (w 0x43a080c00302fd 0x2f843da40038006 0x41603f82668207 0x19e2083c05f0019) (w 0x29403881a902da 0x14400f81b5027e 0x3cc01d401f813a 0x2a0c3d2405380a6))) (q (q (w 0x3cc025405580aa 0x1c606480cf001a 0x3264ee875f1865 0x1e9a084c0090f71) (w 0x414055410b81da 0x4162be82c90202 0x1e9a086c0910405 0x3044059402d805a)) (q (w 0x1c4067800d0122 0xa04101409180a6 0x1440cf80030092 0x28c30a80038012) (w 0x24086803a8147 0xb601687b28077 0x182086ca450c51 0x43e00e86970d7a)))) (q (q (q (w 0x2bc10e8b6f105d 0x1cc03f80f904ce 0x1c4061804b025e 0xa455f404b81da) (w 0xac054820f04b6 0xaa416087a50376 0x24076812909b2 0x13b44d784c88057)) (q (w 0x2b7c29485b707da 0x209c4208753154a 0x123c38187070e16 0x26c01583d500ff) (w 0x1ef42c0804b06ea 0xbc05087b70252 0x1e9c076808709b2 0x156c1e68abd0996))) (q (q (w 0xae00487bf0212 0x94130827d0b0d 0x1b44f48a47000e 0x2401780d10112) (w 0x1d5c291887080db 0x158450386290d62 0x432054cbf50e2a 0x1dac37d86b113d6)) (q (w 0x84c5fa83510152 0x2fb427887f28153 0x209c3a98a0710e2 0x1eac05487030e16) (w 0x16043db82ed00da 0x4a426a86170f7a 0x14d42ad8539096e 0x1efc30f802b0212)))))) (q (q (q (q (q (w 0x1b600487b50f62 0x2ff41a8848d00f9 0x6d406040a997ea 0x38c03f40af8012) (w 0x2bc3d580a900fa 0x123c28e8c570f4a 0x1edc28f81290f7a 0x48c5058407081e)) (q (w 0xac3d887bf00da 0x26fc4dc402b8212 0xf141e8406d9526 0xf1c1fe407d86f6) (w 0x100c39089be80ff 0x1e3c52540838106 0x1e243ab801b0d62 0x1b640418a931162))) (q (q (w 0x124441d807f0dbe 0x6d400f401b80fa 0x39c00d801f8f4a 0x1ec401585351146) (w 0x1ef455e81090f6a 0x1d4c036801e80ff 0x1fc381870b104e 0x42429a80c90f6a)) (q (w 0x6a00fc7bd0056 0x174405d401b80ce 0x195400680df016e 0x1442f281b51326) (w 0x23ac00d406d813a 0x19b403687a51722 0xf3400f85d50b16 0x1ec4015862b0a6a)))) (q (q (q (w 0x2af429281090f6a 0x150c37989b2803f 0x1f400d83c70586 0x1ec429a83d1117a) (w 0x2af4084838d01b6 0xac00f87ab09f2 0x237c4df87f28037 0x1c0c38288270fa6)) (q (w 0x7c3d5801b071a 0x42401585350192 0x50a00dc7b503c6 0x42c0978abf01e6) (w 0xfc025401f8f4e 0x37402180ee807f 0x98405c40438366 0x7c029858101fe))) (q (q (w 0x1e9c0218157157e 0x28a200fc0090216 0x1da438687d30ea6 0x32414b876b0eca) (w 0x14d428f89a10a3a 0x1e9408c807a8097 0x1d4c31a8a93099e 0x1d943b487d30e7e)) (q (w 0x268428e80c9052e 0x1eac1ba84f90a3e 0xac29a801f007e 0x424085855b0996) (w 0x1e9c043801b080e 0x138200fc7a7179e 0xfe20380670d4a 0x8600d8021003d))))) (q (q (q (q (w 0x228c01080190f6d 0x1ec4091803f0f4a 0x424015801b003e 0x15145f184e88033) (w 0x19400e8bf08043 0xf644e589dd00ee 0x119400b87590fa6 0x1edc01087bd0b16)) (q (w 0x643d5838d0096 0x844207853505e6 0xfc3d2840710c6 0x6c00f87b10246) (w 0x236200bc1090056 0x9a00cc00d0142 0x6200dc0f700c6 0x88419b4019819e))) (q (q (w 0x18c02980ab0032 0x14e400b801b01ee 0x5e00483cd0ab6 0x6608281570085) (w 0x24200dc6b701fd 0x1cc55f800d00be 0x3a200ec0ed00f2 0x43c4e5401f854e)) (q (w 0xe342cb82b107b2 0x1d6445e807d0b16 0x143400f40218fa6 0x16a4603843a803f) (w 0x254024828b0c26 0x2ec045872701e6 0x29242888859001a 0x15f402888a3013a)))) (q (q (q (w 0x12dc00b87bb0b82 0xd5c60440278f6a 0xabc38686b10fa6 0x3ac07287570e9a) (w 0x12444588a930ece 0xf1c161402b89f2 0xe341e8807d07aa 0x14a424187f2807f)) (q (w 0x1f4c3a988df17de 0xac01f87050e16 0x144442c826704d2 0x9c3d584f9071a) (w 0x1efc55e85d50f62 0xc4c3db85c11346 0x9e00b87bb0f6a 0x6740d0841110cd))) (q (q (w 0x2240408a9908ae 0x187c060851701a2 0x14425b80170f76 0xae00480270f6a) (w 0x28144c383ed018d 0x292403687a516c2 0xac3df866d0b16 0xf3425b84d50f6e)) (q (w 0x1ed400b87bb0f72 0x2401387bd157a 0x1841358b868057 0x20b40d185470f4a) (w 0x9421d84a70eb2 0x314134827d001e 0x291c4f4845708c6 0x2ff42c48a9907da)))))))) (q (q (q (q (q (q (w 0x13dc27886490992 0x26c30f87b909da 0x292406783cd0d6e 0x1efc26a87b7096e) (w 0x9c3de802b0f56 0x1ed400b87bb0f62 0x16c1a8400f8012 0x303a012c7c5029a)) (q (w 0x1d5c3588025023e 0x1ec45fa800f10e2 0x123c55e802b0f56 0x1ef43da84d50f6e) (w 0x2b843f9400f804e 0x2fbc43884ed09e2 0x1c1c38588410ea6 0x1edc52480cf001e))) (q (q (w 0x5c3dd84b709aa 0x9c01587ab0f7a 0x29843dc400f8f6a 0x78c00487ab071a) (w 0x9c3de802b001e 0x42c00c400f8f6a 0x6600b87bb0f4e 0x741648101036d)) (q (w 0x15f43d3810b0252 0xf3400b87bb0b82 0xf3400d40198032 0x14943d380170f76) (w 0x147c5fe401b8032 0xeda00ec4f109ee 0x147c21984cd0886 0x13c400e87071082)))) (q (q (q (w 0x494093848f09ee 0x1e1c02e8054803b 0x21045fa867b07e6 0x14a43ab874f0e1a) (w 0x4640938125003a 0x9600487b9091e 0x30c01982ed042d 0x1f34175809b00e2)) (q (w 0x2ff437087030d8e 0x26c1d08070804f 0x163450282eb0f4a 0x5c3dd87b909ee) (w 0x243d380870216 0x147c28e80268057 0xac00b87bb004a 0x1ee44d087bf0f62))) (q (q (w 0x1e9c04383cd0142 0x3c00d87ab0216 0x6600480190f7a 0x51c29289ff001d) (w 0x6e01e80198032 0x1edc00b852d0f75 0x222c52540258032 0x14400f40278e6a)) (q (w 0x9c3d280170f76 0x643db8a0b0f7e 0x1ec409180250f7a 0x243dc801b001e) (w 0x195c2db804c803f 0xfbc27986190efe 0x272c31c87630e12 0xf1c23287d30042))))) (q (q (q (q (w 0x7c3d5838d1056 0x162c00d812305e6 0x1edc0078a0b0f7e 0x943de87b10032) (w 0xcda007c0090f72 0x18c07b87bb0446 0x1eca007c017001e 0x3ea00bc00f01fa)) (q (w 0xb7c3308965008e 0x663de800f0f66 0x1efc06b84c5014d 0x38200dc0090f66) (w 0x1d4431b877f0526 0x2a2c27c889f0e9a 0x5c3d5801b0b16 0x3c42ea87b9091e))) (q (q (w 0x64004800f0f66 0xfa43a38190802f 0x3c43f78699171e 0x3c3d987b70cc6) (w 0x23c3d3400f802e 0x66155800e802f 0x3200dc08b0109 0x57c03a806f0082)) (q (w 0x1bc083803a803f 0x86007815f00ea 0x2a6c517819b0491 0x258c05284590196) (w 0x9625185c1010e 0x132416784590199 0x3425d80b302de 0x21c55f8161004a)))) (q (q (q (w 0x5bc05940258946 0x258c066800d059e 0x10ec251802508ba 0x3655f85c1116e) (w 0x3421a849d013d 0xc200fc01f001b 0x10ea012c3f9011a 0x1f42015c5c1116e)) (q (w 0xac24e80ad10b2 0x21c00f8075004a 0x84006401f8b82 0x66c2ba400d810e) (w 0x2e7c066822f0be2 0x170420d802b0946 0xd461b800f000e 0x7c00680230052))) (q (q (w 0x3c00480a2800f 0x77c10381d0801b 0x3c2488069002a 0x1c2407a8196802b) (w 0x13b4006837511de 0x2c43dd85c1002a 0x1ed403484910576 0x135c3d287b70f62)) (q (w 0x1e9c00780970366 0x1e940dd8006801b 0xe3402b88e10f76 0x1ec43d587b509f2) (w 0x4a43df84d70f6e 0x5c00687a7001e 0x51c4ff8000800f 0x363db8009001e)))))) (q (q (q (q (q (w 0x1e006802d000e 0x562e685cf0035 0x1b8c003c0070f79 0x197c4e187ba8037) (w 0x2dcc3d8800f17c2 0x8ca00fc0070036 0x316419f80b50c86 0x151413082630222)) (q (w 0x16d408c84e912ca 0x1ac3dd858309c2 0x2fc3df80630cbe 0x2c64004800f0f72) (w 0x1c00d84d50f6a 0x40c3dd4007803e 0x1ef200dc00f0f62 0x229c0494007800e))) (q (q (w 0x1c2c5e68048803f 0x5345e286af03ae 0x2f2010c00f057a 0x2112011c0090a2e) (w 0x287c0098769003a 0x19ea009c00f091e 0x1d3c599884117f2 0x494093852911c6)) (q (w 0x3c24782bd003a 0xf0c10488b8803b 0x9600782bd12d2 0x147401283c7003d) (w 0xde41c4801d0a3e 0x3c009848f057a 0x1d4c04d880a803b 0x1c2438586b70efe)))) (q (q (q (w 0x4c3dd801d109e 0x123c2ea82bd079a 0x4e3d5800f0c3e 0x1e9c3d881090046) (w 0x1efc00387b7157a 0x40178012803b 0x1edc3dc87bf0f62 0x3c0a383cd06b6)) (q (w 0x5c003801d0012 0x2400087b68027 0x5f40024001801e 0x53c438811d10fa) (w 0x1d444278059029a 0xaf427187090d5a 0x1edc007806b000e 0x4c000c0010212))) (q (q (w 0x646198038800b 0x2c6c50f87bb079a 0x1c343e988270ea6 0x1e143bd87790f06) (w 0x1ec42c5895d0a3a 0x19b415e8abd0f72 0x1431583cd0baa 0x3c00387b7091e)) (q (w 0xf643bd40138012 0x3644ae81d70872 0x18c3d387b901a6 0xaf43db848f0026) (w 0x3c0048007000a 0x3d402740018002 0x4e3718000800b 0x1efa002c0150009))))) (q (q (q (w 0x6e400240159416 0x9c3d587a500a2 0x40c09187bb15f2 0x2dcc26587b90f62) (w 0x4c0a3835b002a 0x3c00083cd000e 0x2dcc00040058012 0xc150808a802f)) (q (w 0x4640dc833f035e 0x18c028850d0042 0x2c1c2954003801e 0x3ac01b84f30882) (w 0xe3410c8af90cfa 0x1ee42c580030f56 0x4c0358017002a 0x400382bd000a))) (q (q (w 0xb4000c009001e 0x292a002c00d0007 0x1e9415484930bba 0x16dc02380d507ce) (w 0x48c3f786990132 0x198c29287b10036 0x1ed400587b90b16 0x1400087b309aa)) (q (w 0x260048003000e 0x1e9410382bf120d 0x11400883371682 0x1ecc035800900c6) (w 0x40038003000a 0x1e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h44 h47 h52 h58 h59 h64 h79 h95 h106 h108 h122 h123 h124 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2742580 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z930 u81 81),(R u36 Z1770 36),(R u57 Z2925 57)⟩,⟨(R Z193 u100 100),(R u85 Z1108 85),Z2011,Z3328⟩,⟨(R u106 Z495 106),(R u121 Z1277 121),(R u106 Z2356 106),Z3611⟩,⟨(R Z694 u16 16),Z1510,(R (R Z2694 u100 100) u124 124),Z3830⟩⟩,⟨⟨(R u65 Z63 65),Z970,(R u36 Z1822 36),(R u121 Z3137 121)⟩,⟨Z300,(R u85 Z1167 85),Z2052,Z3418⟩,⟨Z521,(R Z1337 u122 122),(R (R u47 (R Z2406 u15 15) 47) u63 63),Z3658⟩,⟨(R u79 Z751 79),Z1533,Z2791,Z3881⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1013 u28 28) u52 52),(R u37 Z1907 37),Z3199⟩,⟨Z385,Z1202,(R u108 (R u106 Z2147 106) 108),Z3495⟩,⟨(R u79 Z557 79),Z1421,(R (R Z2562 u52 52) u58 58),Z3742⟩,⟨(R u79 Z812 79),Z1551,(R u127 Z2837 127),(R u79 Z812 79)⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1060 85),Z1957,(R u127 Z3299 127)⟩,⟨Z455,Z1227,(R u47 (R u37 Z2287 37) 47),Z3528⟩,⟨Z612,(R u21 Z1449 21),(R (R Z2616 u52 52) u59 59),Z3783⟩,⟨Z901,(R Z1653 u95 95),(R (R Z2884 u52 52) u64 64),Z901⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z941,(R u36 Z1774 36),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z284,(R u85 Z1112 85),(R u36 Z2023 36),Z3341⟩,⟨Z499,(R Z1309 u28 28),(R u106 Z2366 106),Z3617⟩,⟨Z702,Z1514,Z2753,Z3837⟩⟩,⟨⟨(R u65 Z67 65),Z980,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3150 121)⟩,⟨Z333,Z1182,(R Z2060 u100 100),Z3433⟩,⟨(R Z538 u15 15),Z1341,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3665⟩,⟨(R (R u79 Z772 79) u111 111),Z1539,Z2795,Z3944⟩⟩,⟨⟨(R u65 Z126 65),Z1020,(R u37 Z1911 37),(R Z3209 u122 122)⟩,⟨Z403,Z1215,(R (R u106 Z2168 106) u122 122),Z3508⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1426,Z2573,Z3756⟩,⟨Z817,(R (R Z1577 u15 15) u63 63),(R u127 Z2841 127),Z817⟩⟩,⟨⟨(R u36 Z160 36),Z1076,(R u37 Z1961 37),Z3306⟩,⟨Z465,Z1233,(R u101 Z2322 101),Z3564⟩,⟨(R u79 Z645 79),(R u85 Z1478 85),Z2630,Z3791⟩,⟨(R Z907 u17 17),(R Z1657 u95 95),Z2892,(R Z907 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z954,Z1808,(R u121 Z2942 121)⟩,⟨Z288,(R u21 Z1131 21),(R u36 Z2029 36),Z3395⟩,⟨(R u106 Z503 106),(R Z1313 u58 58),Z2371,Z3632⟩,⟨Z714,Z1518,Z2767,Z3868⟩⟩,⟨⟨Z87,(R Z984 u81 81),(R u37 Z1875 37),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u79 Z344 79),Z1191,(R u57 Z2076 57),Z3439⟩,⟨(R u79 Z544 79),(R (R Z1365 u28 28) u59 59),(R Z2485 u111 111),Z3672⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1543,(R Z2802 u117 117),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z130 65),Z1036,(R u101 Z1933 101),(R u127 (R (R Z3259 u95 95) u123 123) 127)⟩,⟨(R u1 Z408 1),Z1219,(R u108 Z2205 108),Z3514⟩,⟨Z594,Z1434,(R Z2588 u122 122),Z3761⟩,⟨Z822,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u127 Z2852 127),Z822⟩⟩,⟨⟨Z173,(R u21 Z1080 21),(R u47 (R u37 Z1972 37) 47),Z3318⟩,⟨Z476,(R u57 Z1242 57),Z2333,Z3570⟩,⟨(R u79 Z657 79),(R u85 Z1493 85),(R Z2642 u123 123),Z3820⟩,⟨Z922,(R u36 Z1725 36),Z2906,Z922⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z962 u17 17),(R (R Z1812 u97 97) u100 100),Z3105⟩,⟨Z293,(R u21 Z1143 21),Z2045,Z3408⟩,⟨Z512,Z1325,Z2375,Z3652⟩,⟨Z720,Z1527,Z2773,Z3876⟩⟩,⟨⟨(R u1 Z92 1),Z990,(R u101 Z1895 101),(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z374 u16 16),Z1197,(R u121 (R u106 Z2096 106) 121),Z3456⟩,⟨(R u79 Z551 79),(R (R Z1390 u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3718⟩,⟨(R u79 Z807 79),Z1547,Z2812,(R (R Z4145 u60 60) u124 124)⟩⟩,⟨⟨Z149,Z1040,(R u101 Z1938 101),(R u127 Z3292 127)⟩,⟨(R u65 Z437 65),Z1223,(R u108 (R u106 Z2262 106) 108),Z3521⟩,⟨(R u108 Z601 108),(R Z1444 u124 124),(R Z2593 u122 122),Z3776⟩,⟨Z894,Z1646,(R (R Z2880 u52 52) u64 64),Z894⟩⟩,⟨⟨Z181,(R u85 Z1104 85),(R u101 Z1996 101),Z3323⟩,⟨Z488,(R u121 Z1265 121),Z2345,Z3578⟩,⟨Z688,Z1503,Z2674,Z3826⟩,⟨Z926,(R u106 Z1756 106),Z2910,Z926⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z932 u81 81),(R u36 Z1771 36),(R u57 Z2926 57)⟩,⟨Z247,(R u85 Z1109 85),(R u36 Z2016 36),Z3331⟩,⟨Z496,(R Z1282 u81 81),(R u106 Z2361 106),Z3614⟩,⟨(R Z695 u16 16),Z1511,(R (R Z2697 u100 100) u124 124),Z3831⟩⟩,⟨⟨(R u65 Z64 65),Z971,(R u36 Z1831 36),(R u121 Z3138 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u85 Z1168 85),Z2053,Z3427⟩,⟨Z522,(R Z1338 u122 122),(R (R u47 (R Z2408 u15 15) 47) u63 63),Z3660⟩,⟨(R u79 Z752 79),Z1536,Z2792,Z3900⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1014 u28 28) u52 52),(R u37 Z1908 37),(R Z3205 u122 122)⟩,⟨Z400,Z1205,(R u108 (R u106 Z2154 106) 108),Z3500⟩,⟨Z558,Z1422,(R (R Z2563 u52 52) u58 58),Z3746⟩,⟨(R u79 Z813 79),Z1552,Z2838,(R u79 Z813 79)⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1062 85),Z1958,(R u127 Z3300 127)⟩,⟨Z459,Z1228,(R u47 (R u37 Z2291 37) 47),Z3545⟩,⟨Z618,(R u21 Z1456 21),(R (R Z2618 u52 52) u59 59),Z3784⟩,⟨Z903,(R Z1654 u95 95),(R (R Z2885 u52 52) u64 64),Z903⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z944,(R u36 Z1775 36),(R u121 Z2939 121)⟩,⟨Z285,Z1128,(R u36 Z2024 36),Z3352⟩,⟨(R u106 Z500 106),(R (R Z1310 u28 28) u58 58),(R u106 Z2367 106),Z3618⟩,⟨Z705,Z1515,Z2764,Z3854⟩⟩,⟨⟨(R u65 Z68 65),Z981,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3158⟩,⟨(R u79 Z334 79),Z1187,(R Z2062 u100 100),Z3434⟩,⟨(R u79 Z539 79),Z1358,(R u108 Z2478 108),Z3666⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1540,Z2796,(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z127 65),Z1028,(R u37 Z1913 37),(R Z3210 u122 122)⟩,⟨Z404,Z1216,Z2170,Z3509⟩,⟨(R (R Z589 u28 28) u44 44),Z1428,Z2577,Z3758⟩,⟨Z818,(R (R Z1579 u15 15) u63 63),Z2842,Z818⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1077 21),(R u37 Z1962 37),Z3310⟩,⟨Z470,Z1234,(R Z2325 u111 111),Z3566⟩,⟨(R u79 Z647 79),(R u85 Z1481 85),Z2632,Z3792⟩,⟨(R Z908 u17 17),Z1658,Z2893,(R Z908 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z956,Z1809,(R u121 Z2943 121)⟩,⟨Z289,(R u21 Z1133 21),(R u36 Z2030 36),Z3397⟩,⟨(R u106 Z504 106),(R (R Z1314 u28 28) u58 58),(R u106 Z2372 106),Z3635⟩,⟨Z717,Z1519,Z2768,Z3873⟩⟩,⟨⟨Z88,(R Z985 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u79 Z346 79),Z1193,(R u57 Z2080 57),Z3447⟩,⟨(R u79 Z545 79),(R (R Z1366 u28 28) u59 59),Z2488,Z3689⟩,⟨(R u79 Z804 79),Z1544,(R Z2803 u117 117),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z139,Z1037,(R u101 Z1934 101),(R u127 (R (R (R Z3260 u95 95) u111 111) u123 123) 127)⟩,⟨(R u1 Z417 1),Z1220,(R (R Z2222 u111 111) u123 123),Z3515⟩,⟨(R u108 Z595 108),Z1437,(R Z2589 u122 122),Z3762⟩,⟨Z823,(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2855 u117 117),Z823⟩⟩,⟨⟨Z175,(R u21 Z1083 21),(R u101 Z1985 101),Z3319⟩,⟨(R Z481 u42 42),(R u57 Z1248 57),Z2339,Z3572⟩,⟨(R u79 Z660 79),(R Z1496 u95 95),(R Z2644 u123 123),Z3823⟩,⟨Z923,(R u36 Z1728 36),Z2907,Z923⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z967,(R (R Z1813 u97 97) u100 100),(R u57 Z3111 57)⟩,⟨(R Z294 u69 69),(R u21 Z1144 21),Z2046,Z3412⟩,⟨Z515,Z1326,Z2379,Z3653⟩,⟨Z721,Z1529,(R Z2776 u53 53),Z3877⟩⟩,⟨⟨(R u1 Z102 1),Z992,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3192⟩,⟨(R Z378 u16 16),Z1199,(R u121 (R u106 Z2100 106) 121),Z3458⟩,⟨Z554,(R Z1391 u123 123),Z2541,Z3719⟩,⟨(R u79 Z808 79),Z1548,Z2813,(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨(R u36 Z150 36),Z1041,(R u101 Z1939 101),(R u127 Z3293 127)⟩,⟨(R u65 Z443 65),Z1224,(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3522⟩,⟨(R u108 Z609 108),(R Z1445 u124 124),Z2594,Z3778⟩,⟨Z897,Z1647,(R (R Z2881 u52 52) u64 64),Z897⟩⟩,⟨⟨Z184,(R u85 Z1105 85),(R u101 Z1997 101),Z3325⟩,⟨(R u106 Z489 106),(R u121 Z1268 121),Z2349,Z3579⟩,⟨Z689,Z1504,Z2677,Z3827⟩,⟨Z927,(R u106 Z1758 106),Z2911,Z927⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z933 u81 81),(R u36 Z1772 36),(R u57 Z2927 57)⟩,⟨Z262,(R u85 Z1110 85),(R u36 Z2017 36),Z3337⟩,⟨Z497,Z1288,(R u106 Z2362 106),Z3615⟩,⟨(R Z697 u16 16),Z1512,(R (R Z2698 u100 100) u124 124),Z3832⟩⟩,⟨⟨(R u65 Z65 65),Z972,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u79 Z331 79),(R u85 Z1171 85),Z2057,Z3428⟩,⟨Z528,(R Z1339 u122 122),Z2435,Z3661⟩,⟨(R u79 Z761 79),Z1537,Z2793,(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1015 u28 28) u52 52),(R u37 Z1909 37),(R Z3206 u122 122)⟩,⟨Z401,Z1213,(R u108 (R u106 Z2156 106) 108),Z3501⟩,⟨Z562,Z1423,(R (R Z2565 u52 52) u58 58),Z3752⟩,⟨Z814,Z1554,Z2839,Z814⟩⟩,⟨⟨Z158,(R u85 Z1066 85),(R u37 Z1959 37),Z3304⟩,⟨Z460,Z1230,(R u101 Z2310 101),Z3557⟩,⟨(R (R Z642 u5 5) u15 15),(R u21 Z1458 21),(R (R Z2619 u52 52) u59 59),Z3786⟩,⟨(R Z904 u17 17),(R Z1655 u95 95),Z2887,(R Z904 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z945,Z1782,(R u121 Z2940 121)⟩,⟨Z286,Z1129,Z2025,Z3388⟩,⟨(R u106 Z501 106),(R (R Z1311 u28 28) u58 58),(R u106 Z2368 106),Z3619⟩,⟨Z706,Z1516,Z2765,Z3861⟩⟩,⟨⟨(R u65 Z69 65),Z982,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3166⟩,⟨(R u79 Z335 79),Z1189,(R Z2063 u100 100),Z3436⟩,⟨Z541,(R (R Z1363 u28 28) u59 59),(R u108 Z2479 108),Z3668⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1541,Z2797,(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z128 65),Z1030,Z1931,(R u127 Z3239 127)⟩,⟨Z405,Z1217,(R u47 Z2188 47),Z3510⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1431,Z2579,Z3759⟩,⟨Z819,Z1606,(R u127 Z2849 127),Z819⟩⟩,⟨⟨Z162,(R u21 Z1078 21),(R u47 (R u37 Z1969 37) 47),(R Z3316 u124 124)⟩,⟨Z471,Z1235,Z2329,Z3568⟩,⟨(R u79 Z648 79),(R u85 Z1482 85),Z2639,Z3810⟩,⟨Z920,Z1712,Z2894,Z920⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z957 u17 17),Z1810,(R u121 Z2944 121)⟩,⟨Z290,(R u21 Z1140 21),Z2031,Z3399⟩,⟨(R u106 Z505 106),Z1316,(R u106 Z2373 106),Z3639⟩,⟨Z718,Z1520,Z2770,Z3874⟩⟩,⟨⟨(R u1 Z90 1),(R Z988 u81 81),(R u101 Z1889 101),(R (R Z3181 u58 58) u64 64)⟩,⟨(R Z349 u69 69),Z1195,(R (R Z2086 u33 33) u42 42),Z3452⟩,⟨Z546,Z1375,(R u57 Z2490 57),Z3706⟩,⟨(R u79 Z805 79),Z1545,(R Z2804 u117 117),(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨Z141,Z1038,(R u101 Z1935 101),(R u127 (R (R (R Z3262 u95 95) u111 111) u123 123) 127)⟩,⟨Z429,Z1221,(R u108 (R u106 Z2250 106) 108),Z3517⟩,⟨Z599,(R Z1442 u124 124),(R Z2591 u122 122),Z3763⟩,⟨Z829,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2859,Z829⟩⟩,⟨⟨Z178,Z1102,(R u101 Z1987 101),Z3321⟩,⟨(R Z484 u42 42),(R u57 Z1251 57),Z2343,Z3574⟩,⟨(R Z669 u69 69),Z1500,(R Z2645 u123 123),Z3824⟩,⟨Z924,(R (R Z1737 u33 33) u42 42),Z2908,Z924⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z968,(R (R Z1814 u97 97) u100 100),(R u57 Z3112 57)⟩,⟨(R Z296 u69 69),(R u85 Z1156 85),Z2047,Z3415⟩,⟨Z516,Z1331,(R u47 Z2383 47),Z3654⟩,⟨Z722,Z1530,(R Z2778 u53 53),Z3878⟩⟩,⟨⟨(R u1 Z103 1),Z1001,Z1905,Z3193⟩,⟨(R Z379 u16 16),Z1200,(R u121 Z2102 121),Z3488⟩,⟨(R u79 Z555 79),(R (R Z1392 u95 95) u123 123),Z2551,Z3721⟩,⟨(R u79 Z809 79),Z1549,(R (R Z2830 u53 53) u63 63),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R u36 Z154 36),(R u21 Z1044 21),(R u101 Z1940 101),(R u127 Z3294 127)⟩,⟨(R u65 Z449 65),Z1225,Z2276,Z3524⟩,⟨(R u108 Z610 108),(R Z1446 u124 124),Z2613,Z3780⟩,⟨Z898,Z1648,(R Z2882 u52 52),Z898⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1106 85),(R u101 Z2000 101),Z3326⟩,⟨Z491,(R u121 Z1271 121),(R Z2351 u42 42),Z3598⟩,⟨Z690,Z1506,Z2680,Z3828⟩,⟨Z928,(R (R Z1761 u97 97) u100 100),(R u57 Z2923 57),Z928⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z936,(R u36 Z1773 36),(R u57 Z2928 57)⟩,⟨Z264,(R u85 Z1111 85),(R u36 Z2022 36),Z3339⟩,⟨(R u106 Z498 106),Z1305,Z2365,Z3616⟩,⟨Z698,Z1513,(R (R Z2699 u100 100) u124 124),Z3835⟩⟩,⟨⟨(R u65 Z66 65),Z979,(R (R u36 Z1840 36) u44 44),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z332,(R Z1180 u95 95),(R Z2058 u100 100),Z3432⟩,⟨Z532,(R Z1340 u122 122),(R u47 Z2437 47),Z3663⟩,⟨(R (R u79 Z771 79) u95 95),Z1538,Z2794,(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z125 65),Z1016,(R u37 Z1910 37),(R Z3207 u122 122)⟩,⟨Z402,Z1214,(R u108 (R u106 Z2158 106) 108),Z3505⟩,⟨Z565,Z1425,(R (R Z2567 u52 52) u58 58),Z3755⟩,⟨Z815,Z1558,(R u127 Z2840 127),Z815⟩⟩,⟨⟨(R u36 Z159 36),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u47 (R u37 Z1960 37) 47),Z3305⟩,⟨Z462,Z1231,(R u101 Z2311 101),Z3563⟩,⟨(R (R Z644 u5 5) u15 15),(R u21 Z1461 21),Z2626,Z3789⟩,⟨(R Z906 u17 17),(R Z1656 u95 95),Z2890,(R Z906 u17 17)⟩⟩⟩,⟨⟨⟨Z35,Z946,Z1785,(R u121 Z2941 121)⟩,⟨Z287,(R u21 Z1130 21),(R u36 Z2028 36),Z3394⟩,⟨Z502,(R (R Z1312 u28 28) u58 58),Z2370,Z3620⟩,⟨Z708,Z1517,Z2766,Z3866⟩⟩,⟨⟨(R u65 Z71 65),(R Z983 u81 81),(R u37 Z1873 37),Z3178⟩,⟨(R u79 Z343 79),Z1190,Z2064,Z3437⟩,⟨(R u79 Z543 79),(R (R Z1364 u28 28) u59 59),(R u108 Z2480 108),Z3670⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1542,Z2798,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z129 65),Z1031,(R u101 Z1932 101),(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨Z406,Z1218,(R (R Z2194 u44 44) u59 59),Z3512⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1432,Z2586,Z3760⟩,⟨Z820,(R (R Z1628 u28 28) u64 64),(R u127 Z2850 127),Z820⟩⟩,⟨⟨Z172,(R u21 Z1079 21),(R u37 Z1970 37),Z3317⟩,⟨Z473,(R u57 Z1239 57),Z2332,Z3569⟩,⟨(R u79 Z656 79),(R u85 Z1490 85),(R Z2641 u123 123),Z3816⟩,⟨Z921,(R u36 Z1724 36),Z2903,Z921⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z959 u17 17),Z1811,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z291,(R u21 Z1142 21),Z2035,Z3401⟩,⟨Z506,Z1319,(R u106 Z2374 106),Z3641⟩,⟨Z719,Z1521,Z2771,Z3875⟩⟩,⟨⟨(R u1 Z91 1),Z989,(R u101 Z1891 101),(R Z3183 u58 58)⟩,⟨Z353,Z1196,(R u121 (R u106 Z2093 106) 121),Z3454⟩,⟨(R u79 Z550 79),(R (R Z1389 u95 95) u123 123),(R u121 Z2516 121),Z3716⟩,⟨(R u79 Z806 79),Z1546,Z2806,(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨(R u36 Z148 36),Z1039,(R u101 Z1937 101),(R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127)⟩,⟨(R u65 Z434 65),Z1222,(R u108 (R u106 Z2253 106) 108),Z3519⟩,⟨(R u108 Z600 108),(R Z1443 u124 124),(R Z2592 u122 122),Z3764⟩,⟨Z883,Z1645,Z2863,Z883⟩⟩,⟨⟨Z179,(R u85 Z1103 85),(R u101 Z1988 101),Z3322⟩,⟨Z486,(R Z1256 u17 17),Z2344,Z3577⟩,⟨Z671,Z1501,(R Z2646 u123 123),Z3825⟩,⟨Z925,(R u106 Z1755 106),Z2909,Z925⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z969,(R (R Z1815 u97 97) u100 100),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R Z298 u69 69),(R u85 Z1159 85),Z2051,Z3417⟩,⟨Z520,(R Z1336 u122 122),(R u47 Z2387 47),Z3656⟩,⟨Z723,Z1532,Z2790,Z3879⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1011 u28 28) u52 52),(R u37 Z1906 37),Z3198⟩,⟨Z382,Z1201,(R u121 Z2106 121),Z3491⟩,⟨(R u79 Z556 79),(R (R Z1393 u95 95) u123 123),Z2560,Z3722⟩,⟨(R u79 Z811 79),Z1550,(R (R Z2832 u53 53) u63 63),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z155,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1941 101),(R u127 Z3298 127)⟩,⟨(R u65 Z450 65),Z1226,(R u47 (R u37 Z2278 37) 47),Z3525⟩,⟨(R u108 Z611 108),Z1447,(R (R Z2615 u52 52) u59 59),Z3782⟩,⟨Z899,Z1650,(R Z2883 u64 64),Z899⟩⟩,⟨⟨(R Z192 u100 100),(R u85 Z1107 85),(R Z2009 u111 111),Z3327⟩,⟨(R u106 Z492 106),(R u121 Z1274 121),(R Z2354 u42 42),Z3610⟩,⟨(R Z692 u16 16),Z1507,Z2686,Z3829⟩,⟨Z929,Z1765,(R u57 Z2924 57),Z929⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

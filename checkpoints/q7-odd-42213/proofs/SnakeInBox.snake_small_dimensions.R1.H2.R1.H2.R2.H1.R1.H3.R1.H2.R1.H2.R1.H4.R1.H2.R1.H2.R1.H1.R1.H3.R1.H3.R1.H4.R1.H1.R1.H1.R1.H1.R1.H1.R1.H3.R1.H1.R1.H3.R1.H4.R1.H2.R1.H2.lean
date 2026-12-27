import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094124085) (lf 3375385) (lf 57349)) (node (lf 15944596496403) (lf 936859236700815496) (lf 3457393) (lf 15944596496403)) (node (lf 8191210140077751713934) (lf 140202699514015) (lf 98966650126366) (lf 8191210140077751713934)) (node (lf 7449468967) (lf 7449747505) (lf 117659958689846) (lf 7449468967))) (node (node (lf 10000343173) (lf 8523341855) (lf 3326247) (lf 10000343173)) (node (lf 30238247673875) (lf 16040714439) (lf 3473791) (lf 30238247673875)) (node (lf 55528894275589) (lf 13208364209366475784230) (lf 1597475) (lf 55528894275589)) (node (lf 3959873587) (lf 2039929) (lf 15435874371) (lf 3959873587))) (node (node (lf 13356032135) (lf 581699) (lf 3506487) (lf 13356032135)) (node (lf 100615582834823) (lf 1761491) (lf 98966247473176) (lf 100615582834823)) (node (lf 127005338443943) (lf 827465) (lf 16643981347) (lf 127005338443943)) (node (lf 846776247694688404) (lf 1720444884832075838) (lf 136352864600136) (lf 846776247694688404))) (node (node (lf 110512261111941) (lf 56630687883271) (lf 3342667) (lf 110512261111941)) (node (lf 153933305790472) (lf 122060220809366) (lf 11274616860) (lf 153933305790472)) (node (lf 1433773) (lf 7315693645) (lf 139649252048936) (lf 1433773)) (node (lf 16711606425) (lf 3252619) (lf 15301697636) (lf 16711606425)))) (node (node (node (lf 1597573) (lf 4094009373) (lf 3490073) (lf 1597573)) (node (lf 29139004497941) (lf 114362699776136) (lf 3375481) (lf 29139004497941)) (node (lf 303139) (lf 193520556818512) (lf 125354929586206) (lf 303139)) (node (lf 1450033) (lf 1007715) (lf 12214689846) (lf 1450033))) (node (node (lf 13221798021) (lf 140200551866527) (lf 3195179) (lf 13221798021)) (node (lf 47830433718279) (lf 6510223439) (lf 92368640737296) (lf 47830433718279)) (node (lf 125906229469349) (lf 130857387704486) (lf 13423108168) (lf 125906229469349)) (node (lf 12148170899) (lf 8523833403) (lf 1597547) (lf 12148170899))) (node (node (lf 40133852209159) (lf 1728707) (lf 3375425) (lf 40133852209159)) (node (lf 118208171532435) (lf 14161584277) (lf 109961363914776) (lf 118208171532435)) (node (lf 127005875298439) (lf 991305) (lf 98967321215016) (lf 127005875298439)) (node (lf 1396146124410372118) (lf 141304358887647) (lf 126458199326806) (lf 1396146124410372118))) (node (node (lf 17043571204103) (lf 113812943986823) (lf 3318163) (lf 17043571204103)) (node (lf 10268876937) (lf 1826911) (lf 1597468) (lf 10268876937)) (node (lf 1532079) (lf 1957999) (lf 109963242962996) (lf 1532079)) (node (lf 16711491737) (lf 3350935) (lf 15435915366) (lf 16711491737)))) (node (node (node (lf 1597587) (lf 12685058221) (lf 3522845) (lf 1597587)) (node (lf 10182836931262867980292) (lf 15705161922) (lf 3506553) (lf 10182836931262867980292)) (node (lf 1351843) (lf 1876069) (lf 136350046027806) (lf 1351843)) (node (lf 401453) (lf 1666398938913718322) (lf 13422362691) (lf 401453))) (node (node (lf 4764803079) (lf 860289795624386718) (lf 3326251) (lf 4764803079)) (node (lf 47832446984199) (lf 6510223433) (lf 9664462864) (lf 47832446984199)) (node (lf 125906229436549) (lf 843877) (lf 1335392) (lf 125906229436549)) (node (lf 6863008549520194945170) (lf 2105595) (lf 17046683715) (lf 6863008549520194945170))) (node (node (lf 40134926082057) (lf 13490495621) (lf 3522881) (lf 40134926082057)) (node (lf 118209782210711) (lf 52232641372183) (lf 126454038577176) (lf 118209782210711)) (node (lf 10920688686960707141640) (lf 893035) (lf 109962437656616) (lf 10920688686960707141640)) (node (lf 12819292327) (lf 1153061709118423230) (lf 139652339056726) (lf 12819292327))) (node (node (lf 113810124972175) (lf 127008023109831) (lf 3490145) (lf 113810124972175)) (node (lf 32437673631771) (lf 53332690001951) (lf 15301640220) (lf 32437673631771)) (node (lf 3288703013) (lf 110621361574202983892762670) (lf 126455917625396) (lf 3288703013)) (node (lf 136351522816152) (lf 3547567) (lf 16643981419) (lf 136351522816152)))) (node (node (node (lf 1409359877) (lf 4228309039) (lf 3227941) (lf 1409359877)) (node (lf 12147957909) (lf 14027448519) (lf 3416479) (lf 12147957909)) (node (lf 1351717) (lf 125909249589412) (lf 12080021539) (lf 1351717)) (node (lf 1466419) (lf 1859795) (lf 786499) (lf 1466419))) (node (node (lf 11208302727) (lf 21475344444) (lf 3522869) (lf 11208302727)) (node (lf 118207768879251) (lf 14027440272) (lf 10200776728) (lf 118207768879251)) (node (lf 56628540153895) (lf 843817) (lf 15436374118) (lf 56628540153895)) (node (lf 1387137825643986964) (lf 1941693) (lf 125357748158536) (lf 1387137825643986964))) (node (node (lf 110511187370119) (lf 1630279) (lf 3293511) (lf 110511187370119)) (node (lf 13745439023113) (lf 1540282755446259734) (lf 139648178307096) (lf 13745439023113)) (node (lf 11342749833) (lf 1941739) (lf 126455112319016) (lf 11342749833)) (node (lf 12282405017) (lf 3162371) (lf 1925216) (lf 12282405017))) (node (node (lf 10134659219) (lf 8486466157489704943750) (lf 3457383) (lf 10134659219)) (node (lf 10551960982613777399830) (lf 69825364418591) (lf 17046683676) (lf 10551960982613777399830)) (node (lf 15906218125) (lf 1144045712696983758) (lf 139650057355316) (lf 15906218125)) (node (lf 12819325083) (lf 3293455) (lf 139654620758136) (lf 12819325083))))) (node (node (node (node (lf 9518817198302440767492) (lf 4094124061) (lf 3408153) (lf 9518817198302440767492)) (node (lf 29138736029715) (lf 936859236700815496) (lf 3482023) (lf 29138736029715)) (node (lf 88521357598865) (lf 139652943691934) (lf 13087522846) (lf 88521357598865)) (node (lf 16040452263) (lf 892977) (lf 12214599734) (lf 16040452263))) (node (node (lf 11074084997) (lf 69823216705591) (lf 3424553) (lf 11074084997)) (node (lf 47830433718291) (lf 16040845519) (lf 3506559) (lf 47830433718291)) (node (lf 88255274378863047984037892) (lf 127008828350631) (lf 1335363) (lf 88255274378863047984037892)) (node (lf 3691405331) (lf 3080313) (lf 15436636262) (lf 3691405331))) (node (node (lf 7305658333200028598407) (lf 680003) (lf 3522871) (lf 7305658333200028598407)) (node (lf 118207768879239) (lf 1728659) (lf 100065759117336) (lf 118207768879239)) (node (lf 127005875314855) (lf 827433) (lf 16644333688) (lf 127005875314855)) (node (lf 1499191) (lf 1720444884831944766) (lf 139651399532616) (lf 1499191))) (node (node (lf 110511187435657) (lf 98531217785703672605851654) (lf 3359063) (lf 110511187435657)) (node (lf 153933305774088) (lf 118211594469526) (lf 12080021532) (lf 153933305774088)) (node (lf 1532077) (lf 7315693613) (lf 100067638165556) (lf 1532077)) (node (lf 12148088985) (lf 3260675) (lf 15772450916) (lf 12148088985)))) (node (node (node (lf 1335431) (lf 33538661785629) (lf 3522841) (lf 1335431)) (node (lf 29138736029701) (lf 12175328519692063703106) (lf 3408249) (lf 29138736029701)) (node (lf 319523) (lf 193520556818512) (lf 126454441230366) (lf 319523)) (node (lf 3288719401) (lf 1007699) (lf 15772074038) (lf 3288719401))) (node (node (lf 1006706695) (lf 140200551833775) (lf 3244331) (lf 1006706695)) (node (lf 47832447000599) (lf 53331750395977) (lf 98965710602256) (lf 47832447000599)) (node (lf 125905424130181) (lf 127008761233574) (lf 14362001443) (lf 125905424130181)) (node (lf 12550856883) (lf 2089211) (lf 1925315) (lf 12550856883))) (node (node (lf 22541666164741) (lf 1859779) (lf 3408193) (lf 22541666164741)) (node (lf 118209782145171) (lf 1613973) (lf 117657945423896) (lf 118209782145171)) (node (lf 6715398561535624495238) (lf 991273) (lf 100066832859176) (lf 6715398561535624495238)) (node (lf 1396149973036613654) (lf 140204578824383) (lf 14362173526) (lf 1396149973036613654))) (node (node (lf 25840603766799) (lf 127008023060679) (lf 3375457) (lf 25840603766799)) (node (lf 720660063086346376) (lf 53332690034775) (lf 13422362652) (lf 720660063086346376)) (node (lf 1925295) (lf 8523735143) (lf 117659824472116) (lf 1925295)) (node (lf 100067639099544) (lf 3416479) (lf 15772467302) (lf 100067639099544)))) (node (node (node (lf 873787397950718084) (lf 1564735) (lf 3490079) (lf 873787397950718084)) (node (lf 10268876947) (lf 5436465223) (lf 3539321) (lf 10268876947)) (node (lf 1368227) (lf 13134568224772871192612) (lf 139648580960286) (lf 1368227)) (node (lf 3288670225) (lf 2056419) (lf 13423370312) (lf 3288670225))) (node (node (lf 2617434119) (lf 1144019321196298414) (lf 3375413) (lf 2617434119)) (node (lf 84023517438318590189256710) (lf 53331750363153) (lf 126453501706256) (lf 84023517438318590189256710)) (node (lf 6641602578041397330052) (lf 6913040425) (lf 15301640227) (lf 6641602578041397330052)) (node (lf 1482805) (lf 16846266557) (lf 17047249022) (lf 1482805))) (node (node (lf 79791760605864921497911300) (lf 125907571875973) (lf 3547567) (lf 79791760605864921497911300)) (node (lf 118209782145159) (lf 1540282755446358086) (lf 10201423896) (lf 118209782145159)) (node (lf 11342766245) (lf 909419) (lf 117659019165736) (lf 11342766245)) (node (lf 12282290327) (lf 1148555359906676926) (lf 15301640288) (lf 12282290327))) (node (node (lf 7674638247921714299016) (lf 127008023044231) (lf 3514795) (lf 7674638247921714299016)) (node (lf 10478020865789331144716) (lf 69825498701855) (lf 15435874332) (lf 10478020865789331144716)) (node (lf 4094009381) (lf 140203773452495) (lf 12080472116) (lf 4094009381)) (node (lf 4228358203) (lf 3383707) (lf 16644923512) (lf 4228358203)))) (node (node (node (lf 2483101701) (lf 4228309023) (lf 3211559) (lf 2483101701)) (node (lf 12147925125) (lf 14966989007) (lf 3359103) (lf 12147925125)) (node (lf 29140078370853) (lf 129757741613220) (lf 12080930868) (lf 29140078370853)) (node (lf 3691421747) (lf 1859763) (lf 1597536) (lf 3691421747))) (node (node (lf 13355786375) (lf 21475344432) (lf 3359031) (lf 13355786375)) (node (lf 87421443301511) (lf 1728595) (lf 10200834072) (lf 87421443301511)) (node (lf 56628540203047) (lf 8121016361) (lf 1925155) (lf 56628540203047)) (node (lf 1387141674136010772) (lf 140754267504828) (lf 126457259802696) (lf 1387141674136010772))) (node (node (lf 110512261111943) (lf 56630687899719) (lf 3342663) (lf 110512261111943)) (node (lf 1261021641035644936) (lf 12617996332616565440534) (lf 10603446300) (lf 1261021641035644936)) (node (lf 792726454291169416) (lf 1958123) (lf 11275165736) (lf 792726454291169416)) (node (lf 16711606453) (lf 3187075) (lf 16643981408) (lf 16711606453))) (node (node (lf 12013723795) (lf 1646665) (lf 3539303) (lf 12013723795)) (node (lf 10551960982613777367054) (lf 140202699579599) (lf 10603487262) (lf 10551960982613777367054)) (node (lf 3288719399) (lf 1076488969238724782) (lf 12214362166) (lf 3288719399)) (node (lf 12550824091) (lf 3178773) (lf 12550824091) (lf 12550824091))))) (node (node (node (node (lf 1106053) (lf 4094074925) (lf 3424537) (lf 1106053)) (node (lf 29139004465171) (lf 110514207752328) (lf 3359091) (lf 29139004465171)) (node (lf 10805772432) (lf 193520556818512) (lf 109961766567966) (lf 10805772432)) (node (lf 16040583343) (lf 663601) (lf 125356540198966) (lf 16040583343))) (node (node (lf 13221568645) (lf 69823216672799) (lf 3522857) (lf 13221568645)) (node (lf 30238650343447) (lf 16040714383) (lf 3539327) (lf 30238650343447)) (node (lf 99517413531813) (lf 131407143297191) (lf 1597603) (lf 99517413531813)) (node (lf 12282405043) (lf 2097401) (lf 876611) (lf 12282405043))) (node (node (lf 1122313) (lf 1614019) (lf 3277117) (lf 1122313)) (node (lf 118209782161559) (lf 14430134419) (lf 10201096216) (lf 118209782161559)) (node (lf 127004935774343) (lf 8120999977) (lf 17046683683) (lf 127004935774343)) (node (lf 1396149973036711974) (lf 1720444884026638398) (lf 14362083414) (lf 1396149973036711974))) (node (node (lf 110512261177481) (lf 118211393167559) (lf 3424599) (lf 110512261177481)) (node (lf 10268893333) (lf 122060220711062) (lf 12214255644) (lf 10268893333)) (node (lf 1925293) (lf 15906676909) (lf 12080144436) (lf 1925293)) (node (lf 16711590057) (lf 3293443) (lf 136354743648356) (lf 16711590057)))) (node (node (node (lf 1597575) (lf 11658617006051033448476) (lf 3391773) (lf 1597575)) (node (lf 29139004465157) (lf 1695939) (lf 3424633) (lf 29139004465157)) (node (lf 417827) (lf 23623114832) (lf 10604077086) (lf 417827)) (node (lf 401455) (lf 1007667) (lf 136351656640566) (lf 401455))) (node (node (lf 1543577607) (lf 140200551833759) (lf 3260715) (lf 1543577607)) (node (lf 47832446984211) (lf 6510223437) (lf 100065222246416) (lf 47832446984211)) (node (lf 125906229502117) (lf 130857387475110) (lf 14362632278) (lf 125906229502117)) (node (lf 12282388627) (lf 2056379) (lf 16643981379) (lf 12282388627))) (node (node (lf 40133852209157) (lf 1613893) (lf 3440961) (lf 40133852209157)) (node (lf 100615985488007) (lf 14094467220) (lf 10201333784) (lf 100615985488007)) (node (lf 1384489) (lf 598057) (lf 11274838056) (lf 1384489)) (node (lf 12282388647) (lf 1153061709118554334) (lf 15772336214) (lf 12282388647))) (node (node (lf 9961593105863934074886) (lf 118210990497927) (lf 3408225) (lf 9961593105863934074886)) (node (lf 1269787) (lf 53332690001999) (lf 14362001436) (lf 1269787)) (node (lf 1925307) (lf 8523735119) (lf 12080382004) (lf 1925307)) (node (lf 136351657132184) (lf 3449251) (lf 136354877866086) (lf 136351657132184)))) (node (node (node (lf 1089541) (lf 4228341815) (lf 3522847) (lf 1089541)) (node (lf 12147925139) (lf 6375989319) (lf 3187075) (lf 12147925139)) (node (lf 1466531) (lf 129757741859012) (lf 11274616867) (lf 1466531)) (node (lf 401449) (lf 2056403) (lf 14362001475) (lf 401449))) (node (node (lf 4765048839) (lf 4228358193) (lf 3391797) (lf 4765048839)) (node (lf 87421443301523) (lf 6510223377) (lf 136349106503696) (lf 87421443301523)) (node (lf 8412526037914533249156) (lf 991335) (lf 15302156388) (lf 8412526037914533249156)) (node (lf 1387141674136125476) (lf 2105581) (lf 117661166649416) (lf 1387141674136125476))) (node (node (lf 92918464454791) (lf 15369543813) (lf 3211591) (lf 92918464454791)) (node (lf 6715326495144419672198) (lf 1540282755446358038) (lf 15771828248) (lf 6715326495144419672198)) (node (lf 92919941079177) (lf 876643) (lf 11275075624) (lf 92919941079177)) (node (lf 855784546461073558) (lf 17249067257) (lf 15435874400) (lf 855784546461073558))) (node (node (lf 1543675923) (lf 7896134315035445444742) (lf 3539297) (lf 1543675923)) (node (lf 1279055281468424212) (lf 69825364451415) (lf 1925148) (lf 1279055281468424212)) (node (lf 15906218149) (lf 140203773452463) (lf 15772057652) (lf 15906218149)) (node (lf 4094124083) (lf 3178761) (lf 17046683755) (lf 4094124083)))) (node (node (node (lf 2483134469) (lf 8523341879) (lf 3227943) (lf 2483134469)) (node (lf 810731505810817156) (lf 16040730831) (lf 3383707) (lf 810731505810817156)) (node (lf 55528894308389) (lf 1892455) (lf 12214255651) (lf 55528894308389)) (node (lf 3959857203) (lf 1728691) (lf 15301640259) (lf 3959857203))) (node (node (lf 11208417415) (lf 21475328048) (lf 3408183) (lf 11208417415)) (node (lf 100615985504407) (lf 6107619411) (lf 10939990040) (lf 100615985504407)) (node (lf 56628540137479) (lf 6912811049) (lf 1335403) (lf 56628540137479)) (node (lf 12148170917) (lf 2089087) (lf 13422649416) (lf 12148170917))) (node (node (lf 110510650499205) (lf 47833655336967) (lf 3244363) (lf 110510650499205)) (node (lf 153933305790484) (lf 122609976631495) (lf 286748) (lf 153933305790484)) (node (lf 385069) (lf 1925347) (lf 15771959336) (lf 385069)) (node (lf 12282306713) (lf 3195139) (lf 17046683744) (lf 12282306713))) (node (node (lf 7748434236364146507923) (lf 44535120453641) (lf 3285391) (lf 7748434236364146507923)) (node (lf 8191075032088930599054) (lf 122609976598687) (lf 10940039198) (lf 8191075032088930599054)) (node (lf 4228259887) (lf 1144045712696787118) (lf 13087719478) (lf 4228259887)) (node (lf 16845856923) (lf 3277077) (lf 16845856923) (lf 16845856923))))) (node (node (node (node (lf 1335429) (lf 4094074909) (lf 3473689) (lf 1335429)) (node (lf 15944596496389) (lf 114362699792520) (lf 3252619) (lf 15944596496389)) (node (lf 1335331) (lf 23623114846) (lf 10603986974) (lf 1335331)) (node (lf 16040452239) (lf 1657385143260282928) (lf 126456051843126) (lf 16040452239))) (node (node (lf 11074183301) (lf 140200551866551) (lf 3162411) (lf 11074183301)) (node (lf 47830836387863) (lf 1712209) (lf 10939924496) (lf 47830836387863)) (node (lf 125905692598437) (lf 130857387704518) (lf 13422362659) (lf 125905692598437)) (node (lf 12550840499) (lf 8523833435) (lf 1925187) (lf 12550840499))) (node (node (lf 22541666164743) (lf 1630403) (lf 3350935) (lf 22541666164743)) (node (lf 100615985488019) (lf 1728709) (lf 13087473688) (lf 100615985488019)) (node (lf 127005875364007) (lf 6778593321) (lf 17046986878) (lf 127005875364007)) (node (lf 1396149973036711958) (lf 141304358985967) (lf 125358687682646) (lf 1396149973036711958))) (node (node (lf 110512261243017) (lf 127007486189767) (lf 3490135) (lf 110512261243017)) (node (lf 10268893321) (lf 999917328870719638) (lf 548892) (lf 10268893321)) (node (lf 1433763) (lf 130307833233580) (lf 13087703092) (lf 1433763)) (node (lf 16711590041) (lf 3326211) (lf 139653278580836) (lf 16711590041)))) (node (node (node (lf 1335443) (lf 12685107381) (lf 3490077) (lf 1335443)) (node (lf 10182728842672787832836) (lf 1925327) (lf 3449251) (lf 10182728842672787832836)) (node (lf 811043) (lf 15504023779) (lf 15771877406) (lf 811043)) (node (lf 3288703017) (lf 679987) (lf 139650191573046) (lf 3288703017))) (node (node (lf 2617319431) (lf 140200551768223) (lf 3309867) (lf 2617319431)) (node (lf 47832447049751) (lf 53331750395921) (lf 13087408144) (lf 47832447049751)) (node (lf 125905692565637) (lf 1071983720075411622) (lf 786467) (lf 125905692565637)) (node (lf 12550824083) (lf 17114816699) (lf 16644595832) (lf 12550824083))) (node (node (lf 22541666230281) (lf 15369576645) (lf 3506497) (lf 22541666230281)) (node (lf 118208171532423) (lf 1761367) (lf 125354526933016) (lf 118208171532423)) (node (lf 2751766537) (lf 8120770601) (lf 13087604776) (lf 2751766537)) (node (lf 12282388631) (lf 1153061709118554302) (lf 136353804124246) (lf 12282388631))) (node (node (lf 87420906365063) (lf 127007083520135) (lf 3440993) (lf 87420906365063)) (node (lf 17044376608787) (lf 69825498701911) (lf 786460) (lf 17044376608787)) (node (lf 1053944579064430754) (lf 8523735087) (lf 125356405981236) (lf 1053944579064430754)) (node (lf 136351657033880) (lf 3514795) (lf 139653412798566) (lf 136351657033880)))) (node (node (node (lf 872488965) (lf 8523341883) (lf 3178789) (lf 872488965)) (node (lf 10268876933) (lf 7449731143) (lf 3219847) (lf 10268876933)) (node (lf 1859747) (lf 129757741858980) (lf 11275624488) (lf 1859747)) (node (lf 401425) (lf 2056371) (lf 14362894422) (lf 401425))) (node (node (lf 10134560903) (lf 175926021685296) (lf 3506485) (lf 10134560903)) (node (lf 100615582834835) (lf 114912858284177) (lf 139647641436176) (lf 100615582834835)) (node (lf 1368103) (lf 843849) (lf 15435874339) (lf 1368103)) (node (lf 1387141674136125460) (lf 17248919741) (lf 13422559304) (lf 1387141674136125460))) (node (node (lf 110510650499207) (lf 1026930679425286276) (lf 3227975) (lf 110510650499207)) (node (lf 1253401) (lf 1540278906820018198) (lf 136349643374616) (lf 1253401)) (node (lf 11342766217) (lf 1007723) (lf 125355600674856) (lf 11342766217)) (node (lf 12282405033) (lf 17249059064) (lf 876640) (lf 12282405033))) (node (node (lf 1812127763) (lf 8486430125394151096454) (lf 3391845) (lf 1812127763)) (node (lf 1279055281468375052) (lf 52232909938719) (lf 16643981340) (lf 1279055281468375052)) (node (lf 15906349229) (lf 131407143362735) (lf 136351522422836) (lf 15906349229)) (node (lf 4228341787) (lf 3211529) (lf 17047576702) (lf 4228341787)))) (node (node (node (lf 2483200005) (lf 8523341871) (lf 3309863) (lf 2483200005)) (node (lf 1237015) (lf 14966972615) (lf 3441023) (lf 1237015)) (node (lf 55528894341157) (lf 61029808136231) (lf 12215148598) (lf 55528894341157)) (node (lf 3557187603) (lf 137454121795762) (lf 15302418532) (lf 3557187603))) (node (node (lf 13355901063) (lf 1597507) (lf 3424567) (lf 13355901063)) (node (lf 118208171548823) (lf 5839151123) (lf 92369177608216) (lf 118208171548823)) (node (lf 88859811084653856798556166) (lf 991333) (lf 1925283) (lf 88859811084653856798556166)) (node (lf 12148056213) (lf 1720444884832075870) (lf 15772221512) (lf 12148056213))) (node (node (lf 110511187370117) (lf 56630687948871) (lf 3293515) (lf 110511187370117)) (node (lf 1261021641035644936) (lf 122060220809414) (lf 1335324) (lf 1261021641035644936)) (node (lf 10994736881380318609442) (lf 2056427) (lf 136350717116456) (lf 10994736881380318609442)) (node (lf 16711606441) (lf 3227907) (lf 126459138850916) (lf 16711606441))) (node (node (lf 1220629) (lf 114362699792580) (lf 3342703) (lf 1220629)) (node (lf 8191210140627843072142) (lf 140202699579551) (lf 92369580261406) (lf 8191210140627843072142)) (node (lf 4228243495) (lf 909361) (lf 109963377180726) (lf 4228243495)) (node (lf 1548349) (lf 3211543) (lf 1548349) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161a2fdc21b0471 0x81c27b45fd866a 0x1014247846e8bff 0xf0a300c30708df) (w 0x126423b46038716 0xfcc23182d888ef 0xbec16f46058802 0x182624e84628c0f)) (q (w 0xca2305c49d0875 0x4941b3460d8736 0xe7416481c10252 0xe761ca83cc824b) (w 0x183e16a86090801 0xf0c308c38d038d 0xfbc24f84410c27 0x1856232846707da))) (q (q (w 0x71a30bc38f05a9 0x127424d46198336 0x26c12882cc8c37 0x81c04481b68c3b) (w 0x1032310c38f0c3f 0x1264225440d8932 0x189624e846a8c47 0x18a618586278936)) (q (w 0xe461f984850721 0x12160f181e70abd 0x118a315c3d50749 0x50c19546258c4a) (w 0x9ac195462d84d6 0x18c623984708c5f 0x18d61858633889e 0xc22311c6230869)))) (q (q (q (w 0x9ac17146378c62 0x18ee1c583be8c73 0x15da31ec49908d9 0x1216242854903d2) (w 0xb921ddc3ab0775 0xf0a31fc2ff04da 0x5140214641843a 0x127624e84488087)) (q (w 0x714321c60b0891 0xffc05946458476 0xffe0cd81b88167 0x103a323c6430475) (w 0x2642bc440f87de 0xe8c1f784908c93 0x11ac185464b88e2 0x10bc234845e8c9b))) (q (q (w 0x4a327c15f0516 0xfa42184651812a 0x1264245443182be 0xffc1d1848b886a) (w 0x195630182d28ca7 0x4a32bc4990869 0xb8a2d7c5430b5e 0xcfc267465984da)) (q (w 0x89e113816e8cb7 0x8ec24ec49d0935 0x197e311823c8cbb 0x1236226848f0919) (w 0x6ec21b840f01e5 0x10be217815e8cc3 0x4a331c60305a9 0x16d227ec4fd0a06))))) (q (q (q (q (w 0x8e2281c27104ce 0x26c32846658c86 0x65432f81ba8ca3 0xa42334c11d0ccf) (w 0x91c148466b8b9a 0x19be31181b68cdb 0x1912338c1950479 0x1744322c21d032a)) (q (w 0x114144467387aa 0xb041704675854e 0x13040ed84c28cef 0x7840f385628cf3) (w 0xec41cf46798cf2 0x52c0b582908cf7 0x19fe10e81c48cfb 0x199610e86650389))) (q (q (w 0x1a0633283d509b1 0xc62341c2670cd9 0xd0c2674685849e 0x1a2613382908d0f) (w 0x130a345c4d50d05 0xe7c0cc81cd0d02 0x1a041d2468d826e 0xfcc22486708d03)) (q (w 0x136417782d308c6 0x77c0e884bf07a6 0x130c0cd86808d1f 0x96434682bb0d1e) (w 0xe92340c3a5026e 0x1a041cb83950cf6 0x91c1678275053e 0xa421cbc2070082)))) (q (q (q (w 0xe5c265868184e2 0x13541918325048e 0xc321cbc4c10d16 0xd34264468d8562) (w 0x127c23386548d1f 0x10fc22083ed07de 0xfb610e82ef038a 0x12fa1cbc3970971)) (q (w 0x1192348c1e50d1e 0x1904169849f091e 0xbbc1f6838d071e 0x1a2c348839687db) (w 0x11961d583cc872f 0x127c21fc48f087d 0x1a461e181c50d17 0xc215848707bd))) (q (q (w 0x846108816e8d27 0x842211c48f0845 0x66c0da4211841e 0x1a5e17782d28d2b) (w 0xe7a34cc21d0475 0x71234dc1af075a 0x189c1e1469d8336 0x3f40fc82328d3f)) (q (w 0xfa41f340fd81fe 0x1f60d4807c83f3 0x1104119c47308cd 0xfa610e869c87cf) (w 0x8e2233c63d0869 0x6da31ec3070c66 0x188c11c446788ce 0xc1a351c1b70d43)))))) (q (q (q (q (q (w 0x65411d46a58c4a 0x1aa61d7816e8d4f 0xb641f3c3e70391 0x170a355c0ab0336) (w 0xd342a446ad869a 0x102e1f8840a8d5f 0xc32358c2b50615 0xf7c00146b3854e)) (q (w 0x180407143df87c2 0x1ad61a6855687c3 0x15442bf821d0d4d 0x13e02780e08d6f) (w 0x110a212c3f10849 0x5040b7444387e2 0xfc61f884388d73 0x57a21cc69302bd))) (q (q (w 0x84c1e9442b8856 0x117622e828a8d27 0x1a6a240c4830901 0x1264201469b858a) (w 0xd0c2dc4499886a 0x19fa35ec5510d77 0x15fc35b844d087e 0x874323867e8d6f)) (q (w 0x19fc1c686408c8f 0xfcc35fc43b0936 0x1b0e185846b0d83 0xc5a362c34d0a95) (w 0x2940e546c786ca 0x1b2e1c683c28d93 0xf661ed83d90005 0xb5a1edc6090865)))) (q (q (q (w 0xf9e055819b07ce 0x1aa2366c09f05b1 0x123c20246a986be 0x374247c44d080b) (w 0x1b4610d81ca8d9f 0x1b4e17786a50d2d 0x8f436ac20709d5 0x1b5e1338551032a)) (q (w 0x1b662a9834d0b69 0x199436dc20709d9 0x4dc2b585810336 0x11ac18646dd85de) (w 0x6c40b682908dbf 0xb04170867b00f6 0xc8c089824704e2 0x5b617486dd00f7))) (q (q (w 0x154c1a685030cd5 0x74c33b81b1848e 0xbbc0b685038286 0x112436b416d85d2) (w 0x1a5c15d867a8cd7 0x15a433583f308c6 0x1382335c259069a 0x118c21a86970c42)) (q (w 0x11ac23683f307d6 0x15242a882b10616 0xb3c13a82590cd6 0xd0435a466b848e) (w 0x1b6416e867a8d6b 0xc8c020866b0a06 0x50c1cb83a502da 0xaec36942dd839a))))) (q (q (q (q (w 0x9ac0d882590cf6 0xc8c0a181cd05ba 0xfb42e641b1874a 0xe0418542dd8b16) (w 0x112c236823d0647 0x18841df843507d6 0x118c24d86970716 0xb7433643eb840e)) (q (w 0x4dc12c826b04ce 0x13ac15886c285bb 0xac42b4443589ca 0xfcc2248239040e) (w 0x118e10e86bf0d86 0x118c2c0858b0d01 0x4dc0b68435048e 0xfac272443585ba))) (q (q (w 0xac4185846b07e6 0x10d41f685630afe 0x5b409b825905ba 0x5b61cb83a50362) (w 0x66c15884670615 0x170c27c8089040e 0x96435585d104d6 0x188427c41b1826e)) (q (w 0x72421d83f30866 0x1ec2e880ab07ce 0x163c0cd81b105d2 0xf542bc813704b2) (w 0x1ee1cb83a502da 0x15841a686890b85 0x17dc03d81430363 0xe941ea824702da)))) (q (q (q (w 0x17dc0f281b080f7 0x1ada0b6c24707aa 0x1b64369838f069a 0x4dc0ed8259029a) (w 0x5b4341866d04e2 0x52a0d8c3a500f6 0x5340d8816b03b6 0x6c603d80410226)) (q (w 0xbbc36181db0d89 0x19b415882710db2 0x4dc2ae86830aa2 0x1ec0b681b103ca) (w 0x11ac183407b874a 0xb5c1c781c882db 0xb7612a83188363 0x3821cbc38f05ad))) (q (q (w 0xf4a1f3c23d091e 0x11c418643eb845a 0x8e41f7c44f07de 0x27c0e443f38426) (w 0xac436f443585c2 0xb64312830a8877 0x119e1a6856088c7 0x1582236c6b50d79)) (q (w 0xe7a238c55305de 0x15aa0d6c2c3035a 0xf542bc83ed0d02 0xe9433c81e70aea) (w 0x35c1238259026e 0xfbc11d448f80f6 0x140e0f0807a8937 0x44c13881e90cf9))))))) (q (q (q (q (q (q (w 0x140c03d8041048e 0x152c1f685528c43 0x19e60f4807a8cd7 0xfb433ec34d0afd) (w 0x66c33983a487db 0x19ac12c83ed0b02 0x123c12c81370cf2 0x119a1f6c6210a06)) (q (w 0x123e1ea85c30cf2 0x11940f484670b85 0x9d414f83ed091e 0xc9402082470c42) (w 0x5ac341432580f6 0x44c19281e90296 0x1ee281807b0082 0xe7a0b5c6a10369))) (q (q (w 0x8f20fdc1fd03f6 0xd342b441fd8326 0x8ec32181ca864b 0xf5403d85dc87db) (w 0xd342db448f874a 0x1886367823c8a07 0xb32335c3430ba5 0xdac1df46738582)) (q (w 0x1a06187832a8cf3 0x32c341c2c505c5 0x1a8616082e28d13 0x1942355c2a106f9) (w 0xc3c1944651848e 0x11e624184788d6b 0x3bc034806b0871 0x1a607c80fb01e2)))) (q (q (q (w 0xc9a035c6090911 0xec19540f186d2 0xb0404c82cc8907 0x7e60fc80028133) (w 0xf12113c22b044d 0x9bc143422b893a 0x114622984508d6f 0xc9a35ec3390bd9)) (q (w 0x114c20a46bf861e 0xe8c246823a882b 0x5bc11483d08d8b 0xd6c1bc46cf8d52) (w 0x9e6123827886f3 0x9da1bdc35b06f5 0x91c13a4277848e 0x95e122825684eb))) (q (q (w 0xdf20a5c1130295 0xd641b3437d86b6 0x4ce088813286cf 0x1aaa09ac1110269) (w 0x42c09f46ab86b6 0x98e1208262827f 0x48a1b8c35306e1 0x33c31f41238212)) (q (w 0x4961ac81248c7f 0xa1f2c3e50005 0xf8c00143dd87ba 0xf8e213815e8007) (w 0x57a213c42902bd 0x117c145415f885a 0xa2e230828a8853 0x104a204c4730811))))) (q (q (q (q (w 0x114c208441388e6 0xf8e24a83e28823 0x109a1eec49707b9 0x121c20c4427892e) (w 0x1076243841c8833 0xa216c48708ad 0x11f40af400388fa 0xfe623483f882bf)) (q (w 0xf92229c46908b1 0x11a421443e588d2 0x108622384208853 0x4a223c5ab0025) (w 0x924009428d851a 0x91612280128493 0x4a22bc5210025 0x8fc00944598b52))) (q (q (w 0x91e1238012847f 0x4a125c24b0025 0x167c009445f8a9e 0x11a62c9801288c3) (w 0x4a239c5b30025 0x15f4009447d8b2e 0x12562d18012890f 0x4a24bc4c70025)) (q (w 0x159c00944c78b36 0x12be25780128a43 0xa42009c4e90025 0x149414840118022) (w 0x26004829089d3 0x13a2006c00d0521 0x14fc22342918a7e 0x41e0838456888f)))) (q (q (q (w 0x8fa22bc53d08b1 0x45c125423f8a46 0x116628b845e8497 0x11a222fc53508c1) (w 0x151c23944618a52 0x11ce296847c88d3 0x125223ec51f090d 0x12f424b44878a72)) (q (w 0x125e29884c6892b 0x12ba263c51b0a41 0x137c00944a7894e 0x67c0ce84388027) (w 0x12be12782888873 0x2400680110b5d 0x2bc0e344df8be6 0x110c0e344e98436))) (q (q (w 0x6141184521894a 0x8c61d5846507a2 0x1496110821b0b1d 0x179a29ec33f0add) (w 0xcfc2c2453f867e 0xcfc1a485b88a9f 0x123624683a28acf 0x2de06080b7098d)) (q (w 0xf42060c65f0369 0xab4145457d8756 0x189c18345938552 0x166e0d181c68b2f) (w 0xd0c2f240a18142 0xe3c0e3459f8696 0x8340af84448b47 0xe00183fc82bf)))))) (q (q (q (q (q (w 0x83611282f30789 0x181a1fec2690501 0xbf426f444584ca 0x16ae04083e48b53) (w 0x17dc004800d08d1 0x1b5e156830c8b67 0x1b76275826b09e5 0xb04085810d0869)) (q (w 0x1b7e05281c6886b 0x110c309c61b0c25 0x1962370c47508d6 0xbf41724659819e) (w 0x1b9606882e28dc7 0x15f2373c26b05bd 0x5ec0e546e9845a 0xc048417b82fa))) (q (q (w 0x24620584928007 0xefa036c06d01f5 0xc9a375c35706a6 0x3422f46ed84d6) (w 0x18e2377c0090022 0xba417246f18582 0x4412346f3813e 0x62c0c7842e8deb)) (q (w 0x2400684728317 0xf0a0c7c5cd0022 0x34c17146f78c36 0x186c1e246f984da) (w 0x1bf6115823a8df7 0x1b9a309c60b0c25 0x95c16646e78582 0x17dc00885b284af)))) (q (q (q (w 0x1bee37d846a8b67 0xc1a37fc4a50789 0x102406d47018c66 0xf541dd47038882) (w 0x1aee1a686ba8e0b 0xc2a157c2af0619 0x1c26071870788de 0x1c2e17383990655)) (q (w 0x1bd6132826d0de9 0x71a386c3430a11 0x1612387c4490c16 0xf2419647118686) (w 0x177a389c26b0dce 0x4e438987158686 0x112430581cb026e 0x29410d81950476))) (q (q (w 0x184a38bc1db0e22 0x179a38cc21b05e6 0x112438c871b8686 0x29410d81950476) (w 0x1c340ed87170e22 0x1872386c59f0d76 0xd0c22f47118582 0x18fc33b87110192)) (q (w 0x18fe38686bb05fe 0x1c5e13282fd05bd 0xb0406486f505c5 0x196423e47198e22) (w 0x162c16087110e32 0x15c143451f8a3e 0x76c28f86ba8e3b 0x1a9a28fc70d0b3e))))) (q (q (q (q (w 0x11a410e86130892 0xb8c174809f0192 0xa4412346a785be 0x1c641ae867a8e3f) (w 0x1a9c38f800f0352 0xb0438887170cb2 0x184e10e86128cf7 0xcac19381830295)) (q (w 0x18fc33d851e8297 0xa1a28fc6bb0e1a 0xa6c143463f8572 0x9413f463f8c7e) (w 0x112411d4025850e 0xb3233dc21d0c26 0x6141bd46a7812a 0x167c28f83a48d77))) (q (q (w 0x1c3616282488a3f 0x189e1838627077d 0x1c6617982210df9 0x1c7e28f83430b8d) (w 0x56a390c29d06f9 0x192c1834723808a 0x1b4605286d08e4b 0xef4193848f0651)) (q (w 0x1c9e3188490891f 0xb52241c0390905 0x189416a47298716 0x1c9c1854625860e) (w 0x1cae19f85568e4f 0xf12396c0590491 0x1ec194472f86d6 0xbc41854731864e)))) (q (q (q (w 0x1cd618783168e67 0x116239bc30f0629 0xc1a39cc09b012a 0xc3c398469f8d3e) (w 0x1cf620c845c8e77 0x1cfe17582bd0c49 0x1d06085810d0389 0xe8a3a1c0ab05ad)) (q (w 0x90c120874300d6 0x1d1619f859c80d7 0xe8c3a3c60b0911 0x1d2e0cd8749838e) (w 0x3723a6c30f073d 0x87430a474f8112 0xf542d8875185de 0x90412187430156))) (q (q (w 0x1d561b4873a8ea7 0x1d5e2ce824f0b21 0x1d661b98267064d 0x8fa3adc1970475) (w 0x15323aec0110012 0x12441d1475f868a 0x1d8e0ba81328ec3 0x16823b2c24f0599)) (q (w 0xc3c3424767866a 0x6da3b5c1290ed3 0xe14185476d87e2 0xb8414f82e28edf) (w 0x1b7e0cd86de8ee3 0x56a3b9c3d50af9 0x181a3bac1190312 0x1c3c11c460784e2)))))))) (q (q (q (q (q (q (q (w 0x16741a1854c8e1f 0x89436f477783d2 0x1de616082de8dbf 0x1dee16f803f05c1) (w 0x1dea3bec21b0475 0x104c220477b8582 0x1e06151837c8eff 0xa1c172829b0019)) (q (w 0xb9a3c1c039007a 0xf417142e7819e 0x131439d87768f0b 0x18541e280ab06d2) (w 0xbbc11984a3043a 0xd0c2ce44a38d2e 0x1e1e39082868eef 0x6da3c4c24f0629))) (q (q (w 0xe343a4478b8336 0xc3c0a2832a8e93 0x1dfc0e3478d84de 0x10243b040f981f2) (w 0x1d76006875c8ec3 0x1d72246c48d0479 0x27c075475d8b4e 0x1dfe161876481d7)) (q (w 0x8da3c7c30f0631 0x8740e34791843a 0x24c11f47938336 0xce425185a08f2b) (w 0x90c12081e90a9a 0xe942cc8753098a 0xf542d844a38af6 0x1642251c3a50946)))) (q (q (q (w 0x1e0c0a54753866e 0x153428f830f0d02 0x9ac2cc85a703ca 0x110c37f451f8b2a) (w 0x19ec0e3830b0702 0x18e4174809f0dc2 0x15940cd82c10dce 0x16c410e85990a3e)) (q (w 0x16542bd83a507aa 0xb1431c451f8946 0x52c3c1832a8dff 0xc3c3bb478384d6) (w 0x13140f4854d0f06 0x128c2ca85a70a3e 0x1bf4370876e8a3f 0xb7c17182e9013e))) (q (q (w 0xb042cc836b043a 0xf542d8851f0b42 0x128c2ca857b074a 0x147c132875c8a3f) (w 0x19b228fc4a30b2a 0xba416f866d84e2 0x71c22184a5078a 0xf123b7c2c1043a)) (q (w 0xb8417487778c52 0x66c160876f013e 0x1cec1b481e50aca 0xd341a0854d0b3a) (w 0x164415887530b42 0xf542d8821d0a3e 0xe942cc857b0b4e 0x1e0a251c4a30b2a))))) (q (q (q (q (w 0x19d4186451f861e 0x18c43b2807f01c6 0x124412782c10816 0x1ac1d185950926) (w 0x16642bd83490b22 0x16b43a284a30b5a 0xcfc2d6406b8946 0x164142457b8946)) (q (w 0x1d9404b8093051a 0x9942bd859d049e 0x16b429183490b22 0xb0403584c50946) (w 0x1e543b246758eba 0xe6413480230e8b 0xc5418d827f0512 0x99c1434753849e))) (q (q (w 0x8c02c87948edf 0xa641cc82850eca 0x93c3a983150636 0x17c1ce87448ea7) (w 0xa1414d829d00b2 0xf321cec24f04fe 0xeac1ce829f0542 0xa7c36985b0853f)) (q (w 0x15ec2ce8753076a 0xd242c882430482 0x16643ae86750b2a 0x1ac26284a30b5a) (w 0xa7e14d828080d7 0xc1a1cec1970479 0x9dc16f43cd85e2 0xa14135876684ef)))) (q (q (q (w 0x128e03581e10b5a 0x8fc16280e90ec9 0x1532074c4a300b2 0x9ac2d081dd0676) (w 0x3a4035805f050a 0x3a603581e10b5a 0x1ac1a781dd0a99 0x164403581e10b5a)) (q (w 0x1d8c18a40e981d2 0x15ee1cc84a38632 0xc64187833b0b41 0x124c1f881bb0232) (w 0x1fc27383a3040e 0x16b40ee854d059a 0x1ac0ec856503c2 0x89c1da83d08677))) (q (q (w 0xba42cc86970b62 0xe8c244860905a6 0x15ec18c8315025e 0x16b419d83950732) (w 0x9040ec81e103ba 0x1ac12185a70a46 0x8e2074c0e90b2a 0x24c3bf412f840e)) (q (w 0x7743af85ac8127 0x3a42ce806b03c2 0x766033828881d3 0x1d5a19dc199036d) (w 0x16b42a68345069e 0x3a403581e103ba 0xd1611681d481d3 0x1c321cac6170391)))))) (q (q (q (q (q (w 0xf4617282e104e6 0x10e139806f0085 0x1252273c0290265 0x1354004800d0022) (w 0x2ac30b81c68a47 0x6da2ccc6090c16 0xa941bd44398872 0xa4c1314187830e)) (q (w 0x87417786628527 0x1454322851c86f7 0x43408581e903c2 0x169c1ea85448b4f) (w 0x191603c81068b4f 0x1ad233ac09101c5 0x9ac34046b5828e 0x75c1a585148da7))) (q (q (w 0xb52386c1db0a82 0x44083463b8c76 0x1b9a3a2c009001a 0x1dac299475385d2) (w 0xcd419f85270a6e 0xd2c3abc5150692 0x4b4363475d8a82 0x1d8e16087648ebf)) (q (w 0x14ca3b3c3a30a81 0xd2c2a0476b867e 0xe942a08757074a 0x10e02a80428eaf) (w 0x1d0202ac30f0dd9 0x14540ca823b0c86 0x182c244876703ca 0x874086810b0cfe)))) (q (q (q (w 0x190e2a2870d0a3a 0x1d5c32183d50eb9 0x87434583c08c87 0x14ec17e87448e1b) (w 0x19e43aa85368e83 0xa8c0064679877e 0x1d561a485408e8b 0x1d5e19482a104e9)) (q (w 0x6e23aec3350a6d 0xd9a245c3a30916 0x434245417982f2 0xd9e32185190212) (w 0x542245c20709b9 0xb5428a80d9032a 0x14741c581df0372 0x182430d83e90cf2))) (q (q (w 0x11ac221842507e2 0x424086810b08ea 0x151417786430a32 0xc1c29783a507aa) (w 0xe941ea854505de 0xe1436144258a5e 0x14540ef851d0c8e 0x42c21285330686)) (q (w 0xf542a282ef021a 0x12ea1c2c52f074a 0xe161d283850b4e 0x1096321848b0a31) (w 0x6d21c2c3850ecd 0xe1424983f1084a 0x190c28c8109021a 0x10961778306870b))))) (q (q (q (q (w 0xd9e1b3808909b9 0x1a02245c07f0599 0x1bc4135851f03a6 0xce429985270a6e) (w 0x14ec0a68343069a 0x1912297c3850a56 0xa141718021006e 0x13ea2d3c3850a56)) (q (w 0x182c368843505fe 0x19940dd85450866 0x1d9403f84dd040e 0x1464084810d0216) (w 0x77c28e82c10c86 0x14bc28a83850a56 0x169c166410d8a4e 0x10d61c2852b0582))) (q (q (w 0x112418983830475 0x1b4421e860b08ee 0x9343a084fb0436 0x14dc13586e7086a) (w 0x149c08685330662 0x147408781090216 0x14541c2852b03be 0xf243c041098a5e)) (q (w 0x1a0416f83270282 0x19b418783a50582 0xd0419b85330a6e 0xe14295853b0212) (w 0x14da084c52f0a2a 0xce429985270a3e 0x78428a8343069a 0x14ec08484bb03d2)))) (q (q (q (w 0x18b2084c3850a56 0x17c142410b861e 0x2e437f410d84a6 0x30c3a282e4821f) (w 0xc9c086810f020e 0x14ac29d830f04d6 0x4242a0875d070a 0x41e08485410ed6)) (q (w 0x41c29381090ea9 0x41c1b384ba820f 0x4242a086430a32 0x3a607484c4820f) (w 0x12d2021c0cf0085 0x16ba084c55f00ca 0x1a0a086c55f00b6 0x21c2d5414180f2))) (q (q (w 0x4840dc424d820e 0x182c30483948627 0xafc05182d686cf 0x37e05580de8707) (w 0xe7a1c2c5e30ddd 0x28c16a43958756 0x96e12d82d68793 0x68e05681a30391)) (q (w 0xe7a21ac18106e1 0xf5423243c7878e 0xdc01d82e488cb 0xe9c17a83be88ef) (w 0x29c17b82d485eb 0xe9e22d826285ef 0xf62034c10700d1 0x41c1ee43d9820e))))))) (q (q (q (q (q (q (w 0x7e608381f887bb 0xf921efc10707bd 0x41c21743e5820e 0x10c60838430885f) (w 0xf8a215c1070855 0x41c21343e3820e 0x116e083864e884f 0x57a0c5c1070315)) (q (w 0x41c001415f820e 0x41e08384388007 0x10e61f2841f027d 0x172225dc631060d) (w 0x13162da85c70ed2 0x18f226ec3e5085d 0xfd227dc2f30442 0x125a1fac05307b2))) (q (q (w 0x17640088009001a 0x146619984d08a2b 0x1ae228ec11d0371 0x9cc195451f8226) (w 0xbac22e4527828a 0x84140452b85da 0x66c05581c68a5f 0xd741ac87888a67)) (q (w 0xca402083268a6f 0x117421682628a77 0xb9e13982e6885b 0x16fa09cc1390d91) (w 0xb0413b445d8a6e 0xce42ae42778ef6 0x151604484f48a83 0xb6222ec45d0bc5)))) (q (q (q (w 0x7e41d345a78156 0x75412c86cc874f 0x7241c787428b57 0xc5c27383148c5b) (w 0xd741ac816509cf 0x190e05682d482cb 0x191617780ab0cf5 0x193e177875105b1)) (q (w 0x110c30d86cb0389 0x1d0a0e2c4930912 0x124c22180ab0b46 0x13d2336c4890c12) (w 0x186c32a44f5840e 0x188c11b46558c12 0x18e03182868cf3 0x5960b283330bc5))) (q (q (w 0x752059c3dd0165 0x1e1233dc213013e 0xd6418b40418082 0x5942ae435986ba) (w 0x1cc42f581e903ce 0x5961ae835b0bb2 0x1d4430b85210789 0x148617780ab043a)) (q (w 0x14842c581df0a81 0xd6c39885eb06d6 0x13541ea85f706ba 0x15061d285d902ca) (w 0x6f42ae83590e3d 0x59426a85d903ca 0x15042e682c1073e 0x1a8a1acc35d06be))))) (q (q (q (q (w 0x6642c5821d0a8a 0x944245454589ea 0x6b42ae84470cd2 0x19642f1854503be) (w 0xe7c0b284d50a6e 0xd7c2a085cd0582 0x13d427d850f06ba 0xd642ba83d50bee)) (q (w 0x1572223c3a50bb2 0x151411e81df032a 0x17dc185847508a2 0xe7c0b284d507aa) (w 0x15d427a835f0582 0xba42df82b106b2 0x15042e6844704ee 0xd6c1d285d90e62))) (q (q (w 0x1a420b2c28f06ba 0x1d443278617063e 0x2ac10e852105de 0xa3e158864c84ef) (w 0x116a18fc7010479 0x6d21acc36306c2 0x84c299411d823a 0xd7617785a686b7)) (q (w 0xd7e05180a903f1 0xc2a13ac03f04e9 0xd2422e43618b26 0xbc3164363867e) (w 0x106a223c0ab0062 0x10ba22dc13f084e 0x17ca22ec21f042e 0x72a0b2c16506c6)))) (q (q (q (w 0x185c2744363826e 0xf7a245c2f1015e 0xfec04744d58162 0xa9c140408f87b2) (w 0x13e41a284da87f7 0xa4c16944f589ca 0x81408f81ba8527 0x14de0a4832a8a1f)) (q (w 0xd561ab83550721 0xe4608d82050375 0x166a2a0c36f0789 0x5940b74545815a) (w 0x89e0b2822682df 0x1b3a108c1650421 0x594004455d82ca 0x360b2800c8013))) (q (q (w 0x1bd2008c1650021 0x5943c1457582ca 0x5960b2851e8b17 0x10ba28fc009098d) (w 0x4423e459b8432 0x3424345a78012 0x147a2dfc0090022 0x116228fc011001a)) (q (w 0x5ba2e6c0090022 0x81421745d9845e 0x4a43c745e38402 0xc2c02283fa8bd7) (w 0x3400943fb81c6 0x6d22f9c0090022 0x1a722fbc205023e 0xdc61b884350432)))))) (q (q (q (q (q (w 0x169a21ac00d0b99 0x5fc09f45a7801a 0x33406385ae8b9b 0x3363ab832a818f) (w 0x1b1a30bc6ab0651 0x2ac06e4127824e 0x19361b483288c5b 0xbb4154825f08c5)) (q (w 0x2d605a84c688c7 0x137a327c18d0475 0xa6413c46838602 0xcb2348c2850512) (w 0x126406e46b986d2 0x1b2609b81c88d87 0xc12366c2b50619 0x96435c42938526))) (q (q (w 0x6e410281228d73 0x64411e46cf836e 0x166e10a859a8da3 0xeea377c2210e5d) (w 0x6c0dd436586ca 0xbbc37485f88777 0x1bd6178851105d2 0x3f237fc0a701b9)) (q (w 0x3f61bb82a3054a 0xeac1e782a30af9 0xf3e0c18680854b 0x1572380c3f10375) (w 0x15f4117821106ca 0x15761a085e486cb 0x1caa01ec03d0655 0xd2c2a8457d8696)))) (q (q (q (w 0x1d061a585608e57 0xca23a2c33f0ba5 0xd2c25f475586ea 0x1d761a585488eaf) (w 0x1e3a3b3c34b0ab1 0xcaa3b5c2530256 0x3423046178c2e 0x177a3bdc0110012)) (q (w 0x5943aa477f866a 0x1b2c0dc475582de 0x127624e86ca8f03 0x1b2e10e86650472) (w 0x17623c1c1370d71 0xc043bd45d98452 0xdac39d84d08f0b 0x10c41b0478986d2))) (q (q (w 0x1e560c685e286c3 0x8f23cbc37307d5 0x127435147998c6a 0x6da3cdc237093b) (w 0x19e60cd821d0cf2 0xe9a17bc2bd05ed 0x90421643a78482 0x3f61b980fc885b)) (q (w 0x8c21a8c35106b1 0xbe4377423186ca 0x9d6150827486b3 0xdb61b6836b074d) (w 0x112c30d86570f01 0x127411c47818892 0x4dc0c58150893b 0x36405481d507ca))))) (q (q (q (q (w 0xf5411840d9813e 0xc3c1b9848e82a3 0x8c61b786fc8317 0x1014247c44701c1) (w 0x1124226860b0c12 0x6440c684308f3b 0x1e861a585548f3f 0xf12395c3490e55)) (q (w 0xbbc34b81c50f06 0x716244861b0c12 0x91a3d1c34b0ab5 0x84c1e247a584de) (w 0xcb41cd836903aa 0xb5412c809f0656 0xbbc304861b0d2e 0xe8c04880dc8f4f))) (q (q (w 0x1dfe19f877e8123 0x15c229ac33f0a69 0x2ec05a47a9866a 0x2ee19a85ba816b) (w 0xe943d5c59f0abd 0x183e30780dc8f5b 0x8ea31bc5930c6d 0x1b0c0dc47818f02)) (q (w 0xe420dcc19f0146 0x87c22e85e30cbe 0xbbc0dc878107ca 0x10ba0dcc04b008e) (w 0x183a118c45d0462 0x1e6a307c2bf0146 0xf9422e82310402 0x11c02581b90236)))) (q (q (q (w 0x12e177860f032a 0x8c20dcc2ef0c01 0x38a32fc201040a 0x16742f081b90096) (w 0x3720dcc71b0686 0x167605480310c0a 0x1382302c4bb086d 0x48408346c3840e)) (q (w 0x1814287c50f0376 0x1674361849d043e 0x11c42b0855b0a9a 0x1e5432f459d859e) (w 0x11c42ce83e08c0b 0xb3c1ea81b90aae 0xdb432a41b98f56 0xbbc11d86fd0892))) (q (q (w 0x15241a1856e86db 0x15520dcc7ad0372 0x6e60dc83e18cd6 0x6e60dc8687097d) (w 0x16761d283b50629 0xbd41b04655849e 0x195c30d84750722 0x87c20184010816)) (q (w 0x12c37e80e3042e 0xc3c32a404b85de 0x12e0ca804a86c3 0x29c28287850dd1) (w 0x170c1ea86d50c42 0x15fc2c885bd0096 0xda41b08195069a 0xd8428143918e76))))))))) (q (q (q (q (q (q (q (q (w 0xe460dc83910a07 0xc3c193826709bd 0x17e43ac84de8cbf 0xc3c32f83690096) (w 0x1702025c5ad0be2 0x176c025865f869a 0x6da025c1b90722 0xe3410f83e50bc6)) (q (w 0xefc1e280a9009a 0xfc430d80dd01c6 0x183c23a846b0816 0xb3c2b084710616) (w 0x10d210fc55b0a9a 0xda4158821f0316 0x155432a87310aa2 0x6e4187804b0abe))) (q (q (w 0x152432a83248097 0x6e4187804b0aee 0x12fc32a868e8097 0x6e4187804b09ae) (w 0x62e23780dc8097 0x12420dcc0a70121 0xdcc1e9421f8976 0x13e41748796864b)) (q (w 0x12443188425060e 0x15e21c8c5f30746 0x11be109822d025e 0x12e02583a103e1) (w 0x164a0f8c20709c9 0xa4e1828293057a 0xc1612082430d2d 0xe9a0ccc19903a9)))) (q (q (q (w 0x1e5411d4297852e 0x13c225dc45d0472 0xa541d346c38686 0x1c603880fe874f) (w 0x6dc07fc2130331 0x13dc37a82070c7a 0x8e20ccc14303be 0x77c2ff81b701fe)) (q (w 0x17e207fc14308a2 0x77c26f85110f2e 0x11d418382e905de 0x29c0cc83b101fe) (w 0x77c37a40ff813e 0x17e423783248333 0x13dc26f8511064b 0xbbc0cc83b103be))) (q (q (w 0x11d418383cd05d2 0x374204840b089e 0xc1a07fc04b01fe 0xbbc19241998332) (w 0x137c18384f705d2 0x77c37f85110762 0x1024318844b0332 0x12c07f84370cae)) (q (w 0x3fc0ef85da81ff 0x77c2bb40ff8096 0x1b4207fc04b01fe 0x11441f284bb0c0a) (w 0xc2c3848475009a 0xd042c241998562 0x8f40c6850e864b 0x139422883f1040e))))) (q (q (q (q (w 0xa9c2c2830b08ea 0x55c0a982870ed2 0x1ee2c4806b00f6 0x7c411e87750375) (w 0x102c1f880e3008a 0x1ec183847508a2 0x1ac05481990afe 0x163c177860f0b12)) (q (w 0x1ec30080dc80f7 0xe941ea858f05de 0x3fc2c685630b06 0x109427c407b8096) (w 0x19ec11c40ff89de 0x624391419981ba 0x2420f8c23d01c6 0x18c407f446f813e))) (q (q (w 0xe4426d40ff8922 0x81c07f83ab09de 0xe8c249840b0dfe 0x6ec08c81f081ff) (w 0xfc4228814301fe 0x3fe1d184930816 0x11720f8c64b0849 0xc0428f43918322)) (q (w 0x14040f885790dd2 0x3fe07f856d0372 0x666103833b0331 0x50c30683730be5) (w 0x27c1de814309ea 0x1bfc0a1819901ba 0x124c228840b07e2 0x4ac16e41998746)))) (q (q (q (w 0x49c29e433b861e 0xd141cd81ab0eaa 0x146c0dc850108de 0x50c1d083d70332) (w 0x3fe025807b01fe 0xda4196860d0b55 0xe2c30183bf0426 0x186c30482ef0f4e)) (q (w 0x6ae19f85088333 0x6e61018209085d 0xd1611c83910479 0x12ec1a2815d0bc5) (w 0x169a1a2c3e502bb 0xc3c1a4857f0eb2 0x160c0f8858f0a9e 0x15fa03dc07b01fe))) (q (q (w 0x50c0cc40ff8692 0x1e340d684948287 0x6b632d830f0676 0x13641d583490992) (w 0xe8c24484c30286 0xe4603d804b099a 0x135a1dfc3490991 0x1ec261839103be)) (q (w 0x70c0f6404b8096 0xe4602583a100f7 0x106c15f8355084d 0x5cc0f9813f0872) (w 0x1e2c0bf801b088e 0x182429981c901be 0x1224221840b07e2 0x66c32983a30926)))))) (q (q (q (q (q (w 0x37e05581c300d6 0xd741b387830c75 0x1ee03d804a82e7 0x17741ea82a50a29) (w 0xa96155830c82ff 0x8140dd81710479 0xd56316804a8557 0xdc411a8351070d)) (q (w 0xbb40db86cf0b26 0xd43a182d9057a 0x106420e813f0002 0x17d4218842b08fe) (w 0x66c0e481c300d6 0x86410a80ab0f26 0xba418340018a66 0xaac0008773046b))) (q (q (w 0x1e4c109807b02fe 0x120422784750a66 0x102c32b860b0c12 0x100c20084070812) (w 0x534055831d06aa 0x186c0b940018096 0x5ce17780ab0c12 0x5cc0bfc62b0af1)) (q (w 0x15dc2b680dd0802 0xe4402580ab0002 0x12c0e181ea8003 0x64433c40018002) (w 0x180c0e24351840a 0x71617784890c36 0x2c40e4803505b1 0xc4c1ed869686ab)))) (q (q (q (w 0x604196843904b2 0xfa42a280b1026e 0x70c035831d0f26 0xd761b4821d0336) (w 0xf921b8c2070971 0xc4c1bd80b1015a 0x10f422086570466 0xd4421784cf06ba)) (q (w 0xf141d4836f0f12 0x70c03586410c06 0x874177819b09a6 0x13341778597029a) (w 0xf143c486868467 0x12fc0ca865d043a 0xbbc260821d0466 0x4025807b099a))) (q (q (w 0x12c31584d88097 0x13ba000c00100f6 0x912025c0010112 0x954148800d0022) (w 0x2240f884f680f7 0xd12119c04b0002 0xd16041808b0152 0x906120824305a5)) (q (w 0x15a2121c55d0b81 0x11c14b42d38692 0x38416c863b00a2 0x15b40f88576808f) (w 0x50c27740518466 0xbbc0b6423389ca 0x2242778233052f 0xd342aa42338002))))) (q (q (q (q (w 0x16dc1b0866a86a3 0x8cc028855506a2 0x1cec36184e086a3 0xbbc044863b06d2) (w 0x18d21aec61b0c12 0x15342a883450562 0xd34275436f85de 0x186c375836f0112)) (q (w 0x3621b7c35d05de 0x85c22e84230236 0x6541a2836d089a 0x20c054808b07ca) (w 0x7340e884e1060a 0xd741b7827b0332 0x224304861b0dd6 0x40f5829705de))) (q (q (w 0x3661a8823300a2 0xbbc29083230c89 0x1d4434586628237 0x12c177821d0f26) (w 0x93206cc0d90156 0x186c11880470152 0x824101840b0c12 0xc1c18f847508d6)) (q (w 0x21c0ef8549032a 0x15cc18e84e30102 0x11e2b682ef0aca 0x46e0b9846b0235) (w 0x1442b680470ac6 0x13e4023c0d90002 0x10e2028c0010112 0xd6c27240d9888e)))) (q (q (q (w 0xdcc18083eb07a6 0x18c41e685f309b6 0xe8c24984910886 0x12c1d5808909ee) (w 0x142025c0510002 0x14f2025c04b0c56 0xd242b48759061e 0x15dc02385790a3e)) (q (w 0x11c0bf40518096 0x10e2028c04b00a2 0xfa40588195031a 0x110c22887930f22) (w 0x6661a484d682ff 0x14426641cd80a2 0x23e074808e83a3 0xe8c24481430ead))) (q (q (w 0x14426c81d109ae 0x85e15f86428287 0xa4a118c0510971 0x2341ee81f908aa) (w 0x18c41aa82170462 0x122424884430c12 0x130c0cd83a30926 0x134c074831d0286)) (q (w 0x7440cc82ef09ae 0x14400084c109b2 0x4dc35c86968003 0x186c33f8603078a) (w 0x874177860b0c12 0x654103831e8287 0x13340ef84bf0972 0x66c0a1816c8333))))))) (q (q (q (q (q (q (w 0xbbc26081990986 0x14426c8001099a 0x13241d581ac8003 0x135c00081cd0eae) (w 0x1e620a1c1ed00a2 0x20ccc2b1032a 0x12a2000c1430c56 0x1e820a1c195032e)) (q (w 0x6b600085db03ba 0x5fa0e6c29d0019 0xfc4103878b011a 0x13bc2218793015a) (w 0x177406b80e9063a 0x176c2c183a30926 0x3a60d680010ada 0x174a0bfc20709dd))) (q (q (w 0x13bc103811d0a06 0x87411d844b0cae 0x6540f085830336 0x15b42ee81e90aaa) (w 0x472074c00101d2 0x23418941ad8336 0x7b600e812283a3 0x8c606e84990f15)) (q (w 0x122a119c33d0b81 0xe12149c60b0c12 0x1b2419542978946 0x8c60558230860b) (w 0x2ea0d0c1a109b9 0x1e404e40bb8692 0xa461488248863f 0xd161a683390b75)))) (q (q (q (w 0xd142a883370ab1 0xa4e149846a86a3 0x10d21aac0ab0afd 0x1cac3b3830f0eb2) (w 0x15f41a58741066a 0xd6e3d081f183e2 0x166a134c2690509 0xd7611e82390322)) (q (w 0xb5a1b6c6eb0be9 0xdbe1af81f9057e 0xc1a1bdc2b70b65 0x864327438785d6) (w 0xe46214835d0372 0x13520ecc24f03b1 0x6e41ae40ad815a 0x9641688304879b))) (q (q (w 0xc1615b876e85a3 0x1d3a1ebc6d70721 0x9f416c43db8156 0x9f6152852b0616) (w 0x14c18382af0a55 0xf7c1ee83f704fa 0xf5a029c0190102 0x9f60e1806b070e)) (q (w 0xa0a152c453083d 0xafc0014283849e 0xb6400c803100a6 0x90407080dd05aa) (w 0x90600084d080a7 0x24c12787a50509 0x170a157c33b00ce 0xa642df43878692))))) (q (q (q (q (w 0x19c0ec824f050a 0xf760f8877f0176 0x17841fbc27d09e1 0x124c228854f067e) (w 0x101e1d184910c62 0xd242de827d09d5 0x1da408882ae84fb 0xd2413e857e855f)) (q (w 0x1c941768407055e 0x124c24884510c62 0x9041ee81f10746 0x7141d1427d866a) (w 0x72406c80e0838b 0x864221840b0c12 0x22c04184930912 0x66c06f83a30e96))) (q (q (w 0x1ac2c385710156 0x9f406b8051066a 0x14a028c1f1029a 0x1b8430a840106a6) (w 0xbbc10e81730a42 0x164c39340538156 0x4fc15e84210746 0xb6416a8219006a)) (q (w 0x2ac304859906ce 0xc2c15483f681b3 0x53406c844908d6 0xcfc2f0831d03e2) (w 0x11441eb84f081bf 0x124c24886310bc2 0xbb4175833f0746 0x1dfc0f1865b01be)))) (q (q (q (w 0xcd426840df83e2 0xd941db81c0827f 0x3640b6427d80fe 0x37413e85ee81b3) (w 0xbc4285876105de 0xcd42f480d905d2 0x45c0f1813f0156 0x93c342831b0736)) (q (w 0x37c094814d0176 0x78c26440d983e2 0x4941cf427d8692 0xeac3aa820f034e) (w 0x14c1a485290b86 0x1da43af831704fa 0x4a406c85eb061e 0x6cc0f8814d01be))) (q (q (w 0xd24127857e80a7 0x14c2fe854f0bd6 0x14603581f100a2 0xa1414c800d04f1) (w 0x14e127806703b2 0x4fa06cc33509e5 0x14e3bf80bb00a6 0x37e08881170d09)) (q (w 0x105c1ec85a507c5 0x6740cf80a90246 0x37415581bb02fa 0x2242468239036e) (w 0xfc42058451040e 0x38a092c3a30926 0x81c04481250776 0xe8c24983f10816)))))) (q (q (q (q (q (w 0x14c0eb87a901b2 0x7c40a682cf067e 0x7740f8405380a2 0x75c00040d980a2) (w 0x7c4028805301b2 0xabc094800080a3 0x192426c40538ed2 0x4962d1825a81b3)) (q (w 0x4fe054826105b1 0xf320cec2bf0791 0x123c0cfc0dd049a 0x14419a85d483b3) (w 0x83e028874483e3 0x23a126c6f70911 0xd242db407580ea 0x14c1ad405180a2))) (q (q (w 0x146028820f03e2 0x1704029c3370bd9 0x5ae103816a811f 0x2ac13b87510e51) (w 0xa4c39941f185de 0x8f4311811c841f 0x8742a5411d840e 0x88c1e142778ac2)) (q (w 0x42c2f042238752 0x1e8c1a4833f0b7a 0x9e631585f48217 0x16f40ef834d0ab5) (w 0x9e408585f084fb 0x42e2c485cb0bd2 0x17d431583350be1 0xba433b410b8216)))) (q (q (q (w 0xdb4179850d01a2 0xef41d184890c36 0x16242e5810b0bae 0x9e613e85f08217) (w 0x17a40ef83390ab5 0xa6c297427d84d6 0x115c1288009059a 0x1a2416086f905be)) (q (w 0x42c2f8827904fa 0x1ab2085c5890b96 0xce42f74279849e 0x4760ca811c84fb) (w 0xa4e28985fb0b1d 0xc9a157c5750281 0x91215ec37304e2 0x3721adc0d30196))) (q (q (w 0x5ea00cc0e10032 0x5ee36283a30e8e 0xd96123824905bd 0xcaa1b3c20709f5) (w 0x9ac1b6c113022e 0x1442b543a98a5a 0xeee1a68458876f 0x12f419c81e90a2d)) (q (w 0x78423e43c38a86 0xe941ea86168793 0x14e40b381170226 0x11821e1c5430786) (w 0x3c00580070692 0x44c00580cc879b 0x1da429a40cd822e 0xcd41e685390222))))) (q (q (q (q (w 0x16ba1e1c3c30223 0xcdc24343cd8692 0x45c089832887b3 0xb041e386aa8227) (w 0x44c066836d074a 0xd242a183370a72 0x9ec0b38117022a 0x3c08885ae8227)) (q (w 0x1912088c00b000e 0x79423e8459032a 0x1c315854703b6 0x456088800b001e) (w 0xea208bc0010751 0x44c2948117022a 0x45c29c411581ae 0x35c06f845f0662))) (q (q (w 0x44c29481e50786 0x3c003800b0222 0xce408a85388223 0x1c007811108b2) (w 0x1e29883c30016 0x4dc005c32f090d 0x44e00383648223 0x45617181df01a9)) (q (w 0xa1208bc0650509 0xe14342862f02aa 0xcfc3bd8459090e 0x92c1a4834b066a) (w 0x1c1468247048a 0x39417f80d482ab 0xb7c17182cd039e 0x91c122824b073e)))) (q (q (q (w 0x3561d580070492 0x2a0b3c1a50729 0x65437e836906d6 0x92c08a81d308b2) (w 0x35423484fd0442 0x92416f82e905c6 0x121a005c007048e 0x35c00540f181e2)) (q (w 0x1c12482470dca 0x1cbc1b481108017 0x91c12586fd0d82 0x8ec224861b000e) (w 0xba41b24111843a 0x1c0ca8111022b 0x2c23e80d508d2 0x71c02481a0839f))) (q (q (w 0x10fc07080190142 0x1c08a40a1880a 0xf1439780f0822b 0x3c600382470496) (w 0x286171809f0141 0x127c05081170ef5 0x6440c684a701e2 0x116408a8111032e)) (q (w 0x2c23e821d039e 0x91c122823f08ae 0x11a40038249051a 0x5542d7400b81aa) (w 0x2fc181400b8016 0x354124824705c6 0x1c146800b0a46 0x60c1be400b8226)))))))) (q (q (q (q (q (q (q (w 0xf22050c32b064e 0x47414b40d58336 0xb34009809d01aa 0x6cc12482450496) (w 0x4e003828d029a 0x4e009834b0b5d 0xae204ec0a307e9 0x91413f828500ca)) (q (w 0x1c146877b048e 0x4e009845901ab 0x121c0a581670141 0x131c06a84590672) (w 0xa34123824b0026 0x1162009c0070492 0xd3424383850bd6 0xa3412283370682))) (q (q (w 0x2050c013000e 0x2841ec80d583d2 0x1c146800b031e 0xf3400983bb0026) (w 0x1504217400b8026 0x25c166401388ba 0x1514299800281e3 0x1582088c1c300d6)) (q (w 0xcc42f741138672 0x17e40f28578822b 0x1be0378072822f 0x170c2b083610e35) (w 0x45c2b0827d08ce 0xd0c2b041178bf2 0x112c3388560823b 0x81c08c81bb0cae)))) (q (q (q (w 0x55626c84f90112 0x59e3b2824f0af5 0x44c2f782790e6d 0x6cc09a813302ea) (w 0xfbc0fe41138ac2 0x13e425b82070566 0xb442f741358206 0x182c30482d704b6)) (q (w 0x6860cd86250876 0x3ae0d0813501d5 0xa24133837b0571 0x3ac2e182850d22) (w 0xaec00281e10b1e 0xb3416085d10732 0x13e2075c561012e 0x13a43058449025e))) (q (q (w 0x174407585130a4a 0x8c01482cd0582 0x163c0cd8113012e 0x17e40aa85dd03c2) (w 0x25c0f485f8812f 0x44e19885e681d7 0x45209ac3370b85 0x19cc2e881158002)) (q (w 0x3ac0d98029004e 0x6cc08a4155822e 0x32411a8676822b 0xcc42f7804308d2) (w 0x4542e884370c62 0x112c1ce84b702aa 0x25c07585dd0cae 0x81c27c4043822e))))) (q (q (q (q (w 0x45c2f38043022b 0x5560ef858e8087 0x68606480cf08d1 0xb0401480270599) (w 0x55408a86948053 0x45c04b80430232 0xf941ae40438bf2 0x38400c8083088e)) (q (w 0x1024225808381ba 0x10dc32b860b0c12 0x6842e886950866 0x13642d885f5013e) (w 0x182c055808282ab 0x10dc20484330c12 0x16ca041c6570896 0x1a520d0c67705fa))) (q (q (w 0x13642d885f50106 0x20c0d085d08107 0x163c075811902aa 0x25c021812b03be) (w 0x45c08a85f9022e 0x20e1a085e68087 0x195c22581df0525 0x22408c82070376)) (q (w 0x3ac02184f909b2 0x10e2fc8117012e 0x10a04bc29f05c9 0x1bcc06e40eb8746) (w 0x1be42c7411587f6 0x36404983ff08d2 0x1fc160811909b2 0x11a206cc763004e)))) (q (q (q (w 0xffc2c786f9055e 0x45e03f82c10a8e 0x254234826d0229 0x3642ee81170af2) (w 0x124420583f10c62 0x93c08c80eb0926 0x9e3b1802700fe 0x36619382a305bd)) (q (w 0x3ae15082a305c9 0x9e0218027070d 0x10a01ec03d0295 0x1a9a013c0270a7e) (w 0x1442e841158586 0x3c2013c043004e 0xe6418c404384a2 0x1a8a078c24f0eca))) (q (q (w 0xb8a08bc19b0112 0x32428041558172 0x9ac000856a8343 0xbcc0d08676839f) (w 0x158c10e877705d2 0x18ac0ef84c70af2 0x41b4856b0a4e 0x15c439d830f0676)) (q (w 0xcdc2b785490aee 0xac41a0834d0692 0x15d413280088343 0x15ba11fc2df03fb) (w 0x4242834306c2 0x1a6c0b2424b8aee 0x149c093862f098e 0x1d743d4830f0ed6)))))) (q (q (q (q (q (w 0x96e0fe828482cb 0x9fa13cc29b0a3d 0x87437e427d83fa 0xcb40cb857906d2) (w 0x1940ab84ab0e26 0x9ac0ef8563074a 0xa4c13c82868527 0x15c419c854884f3)) (q (w 0x30c05c84c68527 0xf401f84c68173 0x1d6a14bc3990586 0xc24255847508a2) (w 0x99c14382a7056e 0x86c14b82570a3e 0x2dc2b181e901ce 0x140405c856b05e2))) (q (q (w 0x9d205ac56d016a 0xc3c14b803d0eca 0x2dc05c80b50e76 0x15a205ac1e90ada) (w 0x954128856f068e 0x2d40f48549059a 0x1cc4150851e816b 0x78405a8399007a)) (q (w 0x158a05ac1e90ada 0x1124196861303a6 0xbcc38c823b06d2 0xb8a05bc09f0442) (w 0x2e606882c103fa 0x146c14980470ad6 0x15a40f584c10af2 0x2dc37840478c56)))) (q (q (q (w 0x40e7856b0ada 0x2de2b4862b0af2 0x140405b83390ae1 0x11e2a48195008e) (w 0x2de1d0824b0ad1 0x15ac37880e50169 0x15a40238293016e 0xb0438b851e808f)) (q (w 0x73c13c86e6816b 0x140417983310ae2 0x7a43158579016a 0x2de2b480470ada) (w 0x1942b7824f04b5 0x11243ad84ab016e 0x140405282f30c26 0x15b4260821d016a))) (q (q (w 0x18ac2bc851b03d2 0x15a402381df0ac6 0x12140f884c0816b 0x15c42b6814d0742) (w 0x158c05a856b01aa 0x18ac2bc804703be 0x68205ac6af008f 0x7a4260804701ae)) (q (w 0x33c0648364808f 0x11c05a40b787a2 0x2fc06881ea808f 0x11e023856c816b) (w 0x13e02782b50e0d 0xe8a06ac18b0619 0x59416940e58cea 0x1241ef41658a7a))))) (q (q (q (q (w 0x8741e04049809a 0x1b34319839c809b 0xe8c3a4824c8317 0xf120d0c225014a) (w 0xeda0e7c2f30442 0x11e023857702ca 0xc2a0b2c24f04f9 0x9ac1e7424b85e6)) (q (w 0x132126c37906fa 0x17c39642578c22 0x68617981a080bf 0xb8a12dc2250eed) (w 0xd6c378427584e6 0xc3c093427984a2 0x1f60e9807c824f 0x51c35a818503a9))) (q (q (w 0xe7c3548616830b 0x3c18781a50586 0x1f20b1c16302d2 0xb0c0fd8163012a) (w 0x2540e0407d861e 0x4b418b817702c7 0x694187814702de 0x702007c07d001e)) (q (w 0x1f6096831702ee 0xcac19482a10021 0x332007c30f001e 0xb7412240cd81be) (w 0x91c09881478632 0xc3c19483270292 0x2a0b4c0cd001e 0xc62098c1470262)))) (q (q (q (w 0xe7c096807d0592 0x75435583cb044e 0x524195803f030a 0x3c0d2830f0262) (w 0x4c201fc169019a 0x3e003830f001e 0xfc00782730a6d 0xbe437e400f861e)) (q (w 0x1f603d8314807f 0x33612382450509 0x110c018802f0361 0xbe24486090926) (w 0xc613182a50b99 0x72c00c80350221 0x110c055866d0c5a 0x552088c4930816))) (q (q (w 0x9c406c412d858a 0xc601a803081b3 0x2a01ac21902f5 0xccc2ea41478012) (w 0xbcc12d41498ba6 0xddc390827e82ab 0x71a0b4c73104ce 0x16da0bbc1f503e6)) (q (w 0xcc42c2417b867a 0x126024842a830b 0x95a01fc221007d 0x11ec23c84430942) (w 0x65c34c41a5843a 0xbe016802e8363 0x1e720e9c26f0e39 0xe5c0e341d58156))))))) (q (q (q (q (q (q (w 0x8e20f9c60b0c12 0xa640c741f5843a 0x89e19f85c683f7 0x16d2122c29b0709) (w 0xbec26f425780a2 0x9ac13c828484b7 0x9ce061827484c7 0x1a7a13ac1e7008d)) (q (w 0x9e617786250716 0x11a13ec6f10efd 0x32c00541d783ae 0x1442e240cb81a6) (w 0xca415085a681a7 0x54e18781530d02 0x54c149c3b5062d 0x169a0a9c3a5061e))) (q (q (w 0x18ac187824f02d2 0x54c2a5867d0b06 0x5a60ef86d882a7 0xdf40b083b509cd) (w 0x77c1d282c101b2 0x5a20b0c30f001e 0x5820b4c00f0002 0x78432a81690c56)) (q (w 0x5860a9830f0e62 0x1e3c0ba80290265 0x32a014c00f0e6e 0xa2065c02904aa) (w 0xc3c193827100f6 0xa407585148053 0xa60a981610196 0x784065c0010b89)))) (q (q (q (w 0x54c0b08029001e 0xb62014c15303be 0xa419240eb8d4a 0x224272413383be) (w 0xa1c03284ac82a7 0x1c1a032c2a7056a 0x9ac03286e705d2 0xa1c14d85a680cb)) (q (w 0x54c03280db008a 0x1bc413586e7013e 0x7a426180010b02 0x15fc0f280470b06) (w 0x152a032c1df0266 0xa42c280650686 0xa14128800a8267 0x9ac08780c301ce))) (q (q (w 0x39c31f41538de2 0x9ac1cc82df05c6 0x78425f40e78b16 0x194099834302c3) (w 0x133c0f0813282d3 0x16e20b4c02902d2 0x12c2a94297869a 0x11c0f08065097e)) (q (w 0x171a152c13303b6 0x11c0f083430096 0xa94099802903b6 0x78401482a50d0e) (w 0x2e414b42a58266 0x19a42f383670a12 0xa43618047040e 0x4cc15281db000e))))) (q (q (q (q (w 0x2e404486c28173 0x4cc0ed80470052 0x1dc421a40b982d2 0x15841b384ff016a) (w 0x11c03280b909c2 0x4cc15282c103b6 0x1c7c02340b58c56 0xa403283e08173)) (q (w 0xe6431c4029816a 0x2d60f2804680cb 0x52c0c180390f0d 0xc3c01481c30d02) (w 0xa1c14d85b28267 0x16ca0b4c26b0dce 0x5a40ab832d0546 0x17420abc6e704d6))) (q (q (w 0x7940f481570002 0x9c3b485e7023a 0x55e0d48162823b 0x20e08e80830b85) (w 0x9c041830f0525 0x97416c4027874a 0x73414340838162 0x7c04280b2823b)) (q (w 0x1c3c019816b0d46 0x1ac27d84b90cca 0xa410e819b0386 0x4315802706e2) (w 0x13340f481e5008e 0x7c1f240b383d2 0x6dc2fb859b0162 0x1a740e481a3036a)))) (q (q (q (w 0x70c035844307e2 0x1a2c3c940b18336 0xb8c174809f078a 0xda40b1c21d05be) (w 0xeb40d7874c82d3 0x9ac0b4832c8307 0x4dc38541698052 0x6be3c983e9013e)) (q (w 0x18ac014821d004d 0x79c0bf8046839b 0xa4e3c9827482ff 0x11c0d782710a29) (w 0xf120d7c02903ce 0x3a214bc1370c9a 0xa5c1f440e983ce 0x79c0d7804705d2))) (q (q (w 0x9c18780e90b8a 0x8dc224861b0c16 0xa42aa817f032a 0x174c0d6827481d3) (w 0x8dc225865701d2 0x15540ca802902fe 0x73426680b30c56 0x5fe05f86e281d3)) (q (w 0x154a0d6c4830d6d 0xac410741af8686 0xcb404f8362839b 0x1942c5420f85c6) (w 0x1a3a032c0290386 0x8de05984bf049e 0x1cdc14bc3b50749 0x16d211bc4cf046e)))))) (q (q (q (q (q (w 0x1437e82ef016e 0x16e4282830f0296 0x70c0ca8719069a 0xa410e80b30786) (w 0xda4074862b004e 0x11c205bc2a10546 0x40c0a186fd02fe 0x18ac013821d01fa)) (q (w 0xf41b4823701d2 0xa8401481c3061e 0x13fa01ec0b30aae 0x1544158803d02aa) (w 0x9c01480b3016e 0xf61b480e90c56 0x2cc01e873b08d9 0x2cc236403d81d2))) (q (q (w 0xc3c1da807c816f 0xf605b803d074a 0x4dc19682670709 0x81c37e86cb06d2) (w 0xa410e82ef09e2 0x65402380e9004e 0x8dc0f383610aae 0x1f6059862b007a)) (q (w 0xe64031824505bd 0x171c2c5826b01ce 0x70c01e836100fa 0xf611b80b30052) (w 0x18e01e8311016d 0xf40598343097d 0x2de1a1803c80fb 0x186c1f282230025)))) (q (q (q (w 0x47c04284490066 0x8e4332870f0242 0x4e103816b093a 0x1ac05b855b09c2) (w 0x9c10e80b30386 0xa40cd83a507aa 0xf403e81e7008e 0xf5401380e905de)) (q (w 0x54c0d74085874a 0xf4059807d010a 0x1b84191403d80c6 0x1f609986be80c7) (w 0x21610e814307d9 0x9240a582670011 0xe640f280290386 0xa12059c0070586))) (q (q (w 0xa4205bc26f0906 0x2dc05940098012 0x91a059c399058e 0x99c1378011000e) (w 0x19aa05bc0b30c3a 0x4540f28555049e 0xfb41c081ce81cf 0x1b8409b84a50612)) (q (w 0x83c013832d0886 0x4410d84450546 0x27c06482e909fe 0x1c7c2a980650dce) (w 0x93c0f2803d0052 0x87413c40e9822a 0x4ce1ea8026823f 0xf405583a5023e))))) (q (q (q (w 0x46c099414b8052 0xf401480e701d2 0x39e05b80b3074a 0x10401b811d0659) (w 0x1c7c2a9845900ca 0x79401e862b00fa 0x2dc059814b0c3a 0x9a020c04701ce)) (q (w 0x2ac04283ed0d26 0xcb42e28393026e 0xa743738195064e 0xa4006829b056e) (w 0x3f203ec555007a 0x9c01f8507020a 0xcb42e2836906e6 0xe4006819300ca))) (q (w 0x74c14384b1006e 0x35c01481c300fa 0x10424b8555007a 0x2cc30e80b701ce) (w 0x1cc04703ca 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,127005673848919),(1,19949194611137382822494212),(3,163),(4,116012302352518),(5,9798992004),(6,1687687),(7,127008962437301),(8,1687699),(9,21103644618595826687070105952500203549),(12,153933305790469),(18,114362699792517),(19,139654688727166),(20,16711999542),(23,1697904891965546503),(24,30830486416546752706707495),(26,66524144853014),(28,136904701452340),(30,16711999512),(33,115462211051653),(35,1474612),(36,2150116177182228783602249391816713),(37,8523206493555462152217),(38,1720444884832075831),(39,3579091711206292111377),(40,991319),(41,136354877866057),(42,1071983720276877513),(47,7785431311701242953865),(49,314470321249072618537153339414),(52,389300641935207681905832873525591345864708),(53,1491011),(54,47525377332660032134062992879561867270),(55,62870636590026727588167815),(56,67103020796430335752716433),(58,1033125767164584837124),(61,15369617605),(65,12617996332615961337863),(71,136354878521464),(72,66522131382292),(73,125907571515539),(75,64987400661665223802011784),(76,118210654806169),(78,14456814951072598404406563834676953092),(80,99515601305732),(86,14647106643980540108804),(88,1072088114281993254781722206246),(90,16711491636),(92,8412152194057900466201),(93,15436677241),(96,270245118056202276),(99,9150409306713055330424),(101,1040449173747597408),(102,7416320781044350500996),(105,14362288224),(106,436893145997950996),(108,1040455773166649551),(111,15369576611),(114,66522131365896),(117,436900846740488214),(120,125907571605652),(124,28412044404934394966654998),(127,109963377582134),(131,51177427936563469212387987540404125700),(132,9150490359409638965264),(133,7181353014),(134,74960817064825511073480744),(135,1040449724912705683),(136,13909236878833134829593),(137,139653278580839),(138,13154820243),(139,2287666511357753401369),(143,572010484828921878),(145,10773348923201055662084),(146,846844682422641374280125177878),(147,127008962355369),(150,118210788794515),(151,175926021627933),(152,8449626698791435518086),(154,139651399532647),(156,93695551328666361425813529),(159,12618036868861837647879),(160,118210788761747),(161,11275468849),(163,13825622150),(164,126459138801705),(168,631424684117423638007726383266),(171,103366241058963),(174,1819630179841818677),(175,32038784983802034472189980),(176,1121496923803811864),(177,64987511328579828742283317),(178,1031442526128119970),(179,8449514108251398111364),(180,616563962963247939863517847605),(182,27649646686),(183,102266259734690),(185,124830113842983000930181145),(187,1396149423549374486),(188,15906668685),(189,109958075777065),(193,1040457422098358419),(194,125356540223542),(195,16040902799),(197,6510051345),(199,14362984534),(204,436900845800882217),(206,1540282755445891091),(207,53174799168548895017744276937077080070),(208,4686017983607143129113),(209,1396163716931960851),(210,1616862092596797462),(213,125354929758238),(214,1040455772696813703),(216,175930383720465),(220,1819512527667970077),(226,69820152100728444130148407),(230,436896997510144031),(232,11363649242107862032389),(234,1445703312832929799),(235,12282306612),(236,3813863041891659532259938387156788760100937750),(246,10773348923201055662093),(248,4685936918815998140441),(249,15237402456538739040278),(250,175930383761463),(252,1842008532686258180),(253,117661771554902),(254,118210990497954),(262,14093884489946423025695),(264,103915996954786),(267,1540282755446136851),(271,25300836446),(275,125358687854678),(277,1445725306757038142),(280,3210003715043230949396),(281,1117002666804568105),(282,23624147041),(287,999917328870744226),(288,810731502656217112),(289,136354744303736),(293,1585336894332993567),(294,9372022475663905243337),(299,117661166936136),(301,1148554259388358776),(305,8523364146486898344072),(308,932355636938735751),(313,1040449725516685447),(314,16711360564),(315,1144014372185038888),(318,1026938926030569593),(321,1031438677367636104),(325,15053020595190753755202),(326,932334193106534532),(327,226505905651785),(329,11438102806128300056598),(331,2040045),(335,8228180212511533465736),(341,1441321209106374676),(350,1148544913740849359),(366,125909249327237),(371,8523395679382683246727),(378,1720444884026613847),(379,1540281106178498585),(386,1040445326866129032),(393,11363649242107861958661),(399,810731505945059460),(413,127008962322565),(418,15436677161),(424,15436677288),(426,7379517332449589927959),(428,1720444883556818975),(430,1819630178432155703),(431,15089828501747556081668),(435,572010482547023901),(439,1012738318503066872746860396548),(449,1540278906014343187),(456,792313664997628419433094897693),(462,21475328017),(467,30831113605845255811284996),(468,127007083225174),(479,109961364316184),(491,7140200494150643926110192521371677),(493,10330568524685056909337),(498,1823994134176776196),(499,270242367599198216),(500,1396185707164639270),(501,9408965508355497320607),(504,3547445),(505,105009870667836),(506,178283314408939000453610389508),(508,3318031),(510,7674777890300112208007),(514,3449113),(516,3514649),(517,3547417),(518,3416349),(519,3514653),(520,3547421),(521,3514655),(522,3547423),(524,3252517),(532,14942340130748496445506),(533,1783483730447679532),(534,262474119257666047147497807878),(535,1819512527466643500),(538,13825802280),(540,252559716987521837668862312452),(545,3547447),(546,1148536116574019785),(552,3547457),(556,756685010740740136),(557,262474118076930293647676858374),(561,463924093772226582),(562,140204444598494),(566,15302459560),(568,9371909852130196578344),(569,963850593599782998),(571,122060220211335),(578,84120693014568),(582,8120664112),(589,53331683164208),(599,125908041670792),(610,7895945109968381460552),(623,16644685944),(650,1687648),(652,1035911483957256216),(654,11363649242107862130708),(656,4685968444013389733913),(661,119687567288493311217205314),(669,130857387704455),(679,125356540370998),(686,136354743648329),(691,15302459513),(702,15302197369),(713,15053020599039849799746),(715,25703489630),(716,15237433991081979469849),(717,1819512527802261548),(718,136904567439556),(719,16644866089),(724,1117015317564088440),(727,1116972980930379896),(748,1148522919883980959),(763,1387164214124494893),(765,175925887426591),(768,18858385502),(771,1148544913002610895),(772,3383639),(773,3383607),(777,1860056471401062422),(778,12655038443398636167190),(779,1144041314113142950),(780,1396149973036736534),(781,3383679),(783,1387137825643929625),(784,270242367599198228),(787,572024230268117086),(788,210562987049040),(789,2089209),(790,1261055728110739476),(792,3514721),(794,176478126587984),(795,129672347174268019105546306),(796,1040449725517078678),(797,115465033918161135642271766),(802,4685909891718528237593),(803,571987392601653286),(808,896315842521899142),(811,3416373),(812,968389382095757447),(813,125354527105048),(815,136352864600105),(816,18135842811236782081998860),(819,270245117452124180),(823,1445688469291941908),(824,21475328041),(825,14430011540),(827,14899929238),(831,1396185707164614694),(833,1148554259387900024),(834,125909249630372),(836,118210789040275),(838,23623114825),(840,8486466154740724072582),(842,1387141674270367780),(846,1396149973036736550),(848,14430027926),(856,193520556818449),(857,23624032353),(861,131407076245695),(862,136354877866025),(867,125909249400996),(870,23623114769),(873,1040457422434017446),(875,23623114829),(877,117653516034101),(878,968383328137314332),(879,11437553313092724842521),(880,13023973324872827199510),(883,127008492937417),(885,210015244607582),(886,1071983720075550921),(887,1720444883556876319),(888,127008023060630),(892,968389382095954055),(893,1589840494832894014),(896,1950091627557322772),(897,1400633229484130312),(898,140204444582076),(902,1400689311288770615),(903,279256165937201174),(904,118210990350469),(906,126459138850857),(907,968389382498754719),(908,572017632325533727),(917,13423149177),(919,1720444883556876350),(922,129757876101284),(923,129757876101316),(924,815243901531111464),(925,1121527164602982497),(926,10810269458237556883522),(927,53332421566486),(929,12617964804669589348377),(930,15301812320),(933,544969643463712790),(934,1126026915805282482),(937,127008023060575),(941,21475344401),(943,125909249466541),(945,125908511432852),(946,125908175888532),(950,1950091627557437460),(952,118211594543254),(953,140204444467390),(956,14899929286),(958,175925551824927),(959,15436906617),(968,1441221703773904944),(969,1396185707164639254),(975,224857241894961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x51a01fc1e508d9 0x6f43a64041801a 0xed439b8317058e 0xfc1d2830f0762) (w 0x10201cc0470072 0x1c340e340118022 0xfe10e838f0716 0xc1a004c00d0011)) (q (w 0x81c08b400d8df6 0x19616181828083 0x10203ec6e10495 0x191a042c4ed043a) (w 0x58c0b4813706fe 0x1041a084eb0dba 0xb040cd831d043a 0xe941ea8027010a))) (q (q (w 0xe406b81b30096 0x42042c029007a 0xb0418780b381b2 0xf406b80cb0ba6) (w 0xe205bc0390366 0xf4014821d0082 0xe941ea802709e2 0x5140328472804f)) (q (w 0x63c1bb861702de 0x35c01c81b30096 0x49c1878007007a 0xb0405940658676) (w 0xc3c39d81eb00ca 0x2dc1d283d5004e 0xf406b80290386 0x9e04280390366)))) (q (q (q (w 0x13c2014c3a705a9 0xbcc00640398662 0x67a006c36b0442 0x6440bb815f027a) (w 0x8e43c981cb031a 0x1144221840b0476 0x11240cf84e0807b 0x182c09e813b0812)) (q (w 0xe240e383210882 0xf4252804d071a 0x3442a58277034a 0x156c2a6800d09fe) (w 0xdac2aa809f04b2 0xf542b080270ab2 0x12942218292801b 0x2fc2a584ff041a))) (q (q (w 0xdac00684bf018a 0x15641ea85610aaa 0x361d2809f004e 0x1ac201ec3310aad) (w 0x1d8c2be40658dc2 0x2ce179821e810b 0x2de16084450869 0x152c25f81a10aa9)) (q (w 0x196437c80c309fe 0x8414f8434818b 0x19cc0a080c508b2 0x31635082c105be) (w 0x158406282cb0109 0x76c0234085816e 0x32e0138350818b 0xaaa068c1a9008d))))) (q (q (q (q (w 0x30c37840e78112 0x3a60e080468187 0x11a04ac095008d 0x6fc023409b8136) (w 0x4160f1804681fb 0x11a08bc1a7008d 0x264023411b8252 0x47610880468133)) (q (w 0x11a093c739008d 0x194402341298e22 0x4ee0a880468267 0x12a09ec75f008d) (w 0x6cc120404b8366 0x60d980008283 0x11a0a3c1b3063d 0x45402340a18142))) (q (q (w 0x3e0078046822b 0x11a098c131008d 0x6cc0b3404782ae 0x54619c85528297) (w 0xf4a0a9c3310b8d 0x45c1cf41558756 0xe643b24157875e 0xa2401d81330262)) (q (w 0x42201dc11504fe 0x170405c828700ca 0xfd2032c0a5044a 0x3ec105802b00d2) (w 0x14740e881b701b6 0x3bc32b84090826 0x1b7c07c843d0882 0xa6c032819b0112)))) (q (q (q (w 0xc0c11280a503fa 0x150c2d685f10a22 0x179427b83bd05d2 0x16a42e785c10ec6) (w 0x182c09c402b8b9e 0x1bc406d85ed0802 0x150c146810d006e 0x1b7a01bc045014a)) (q (w 0x8401b80950e06 0xa0411280a5008a 0x7f42fc85110536 0xb2c12d85a909be) (w 0x173c2e0854300fe 0xac12d85f8806f 0x116a015c5cf006e 0x82412e818d032a))) (q (q (w 0x7cc11d81250406 0xde30482390396 0x84c029837302a9 0x137c18085f1006e) (w 0x11d4221845108d6 0x47c2fc82b1061a 0x3c2f640378bb6 0xc743bf40538672)) (q (w 0x66c103870e80cb 0x154c08c866680d3 0x93c1da831a81b7 0x1b6c1d2807f01b6) (w 0x14011869081b7 0x9c06d814b01e2 0xe642ce4005849e 0xc6a011c24f0eca)))))) (q (q (q (q (q (w 0x8c07e80db852e 0x93c06d4023849e 0xa240fd828481b7 0x36c127800502b2) (w 0x46c18d40058046 0x9c0a885c88047 0x36e2e781e90b9e 0x12ba059c0b30745)) (q (w 0x3be04980df00be 0x93c14282990011 0x3bc04980df00be 0x17e15b83fc8013) (w 0x16414282990021 0x2402180930016 0x2c02c8289049e 0x24021824f0126))) (q (q (w 0x10e02b806e8013 0x18ea02bc05700bd 0x42202cc6090c36 0x102c23a83390d9a) (w 0x114071804b0bda 0x2426b84f70112 0x7fc05583e680bf 0x65c08680470b1a)) (q (w 0x424030811b03ae 0x11400484d70abe 0x53402981ee808b 0x17c004804500a7) (w 0xb043b88010808b 0x84086807900bf 0x1be02285cf0ec6 0xb0403c86390d79)))) (q (q (q (w 0x1bc02285cf0ec6 0x11dc015858c80df 0x84037800b0df2 0x1142e787630582) (w 0x176c00484d704f6 0x4a404a800a8043 0x11d41eb402b8ec6 0x9a42d74045889e)) (q (w 0x137c07480470136 0x8c342839b0772 0x8e010824f0236 0x2401180530abd) (w 0xa8414e82828047 0x1be132828480a7 0x3da03cc6010bb5 0x81c0dd8437081e))) (q (q (w 0x1e4071801b002e 0x8c26b84f70116 0x102c02240798012 0x24e31680458812) (w 0x195c079801d0375 0x5c330401d881a 0x7420180e30036 0x8b40c3810101da)) (q (w 0x24c2c680c707d6 0x542f885ad040e 0x135c011804b0116 0xbac17682e90012) (w 0x17e41d582f10a22 0x13dc2ed807905de 0x9940a38096802f 0x5c2e7876309be))))) (q (q (q (q (w 0x84004824f002a 0x1bc26f40158046 0x163200bc021049e 0x17e41d583eb0126) (w 0x3ac17882ef0a22 0x17c42d682590542 0x84141401d8112 0x137c27b873f003a)) (q (w 0x173c02585ed08c6 0x135c01185db002e 0xa9c06a401d8012 0x176c27b8089003a) (w 0x7600484d70046 0x272037c2b70021 0x38c338839d0152 0x13dc044820701ba))) (q (q (w 0x5401185ad04f6 0x5c2e7800909ae 0x16203cc4010892 0x48a02cc2ef06d6) (w 0x11d40dd86d70e7a 0x102c0ca81910cae 0x81c06e86210806 0x14c26f408b8112)) (q (w 0x163401083ab07d6 0x7405385110156 0x2426b80170b9e 0xbd431b844e8043) (w 0xbbc029c36b02ba 0xd7c1f280210bf2 0x186c00e80a90146 0x542f885ad00f2)))) (q (q (q (w 0x173c02585ed0bb6 0x2426b8023002e 0x863418510803b 0x173c00484d7014e) (w 0x13da03cc01d002e 0xc4403c84630116 0x17b42d680150be2 0x176c00b85cf0096)) (q (w 0x1e600484d70046 0x17e403c82f70041 0x7e430d85f100a6 0x16b400a819d07ca) (w 0x12c2f68609027e 0x173c00e82e90046 0x2426b85db002e 0x176c00e82e902da))) (q (q (w 0x11c02e80a0802b 0x5d4236804300e6 0x624382813b02f2 0xa7425481ff040e) (w 0x17643ad82390476 0x61c10986bb0452 0x9c28b84650ee6 0x12fa00bc0510abe)) (q (w 0x8e40f88207090a 0x152c00b82770ac2 0x1442af80270ab2 0xfc430f80c4802f) (w 0xc1c3138475071a 0x4bc062401d86d6 0xd62010c7730426 0x156401085610b2e))))))) (q (q (q (q (q (q (w 0xbc4028855f004e 0x97c130806c8043 0xfc25282db082a 0x2bc1b583590c2a) (w 0x18ac2b0403f8436 0x10bc1fc803f0087 0x80c1048197031a 0x842a585fb0efa)) (q (w 0x15642ad84ff05e2 0x86028855f004e 0x1cac21a82650109 0x4201fc0510aa6) (w 0x10d2025c2c10e2e 0x1763bc805385fa 0x174029800d05c1 0x3601f855f0582))) (q (q (w 0x14e093836709c1 0xbcc15886290ddd 0xfc2af80270ab2 0x10c2a8800d09fe) (w 0x10e01f855f0aaa 0x14c19887650aad 0x10c2aa80b70ac2 0x157c16080270ab2)) (q (w 0x10e00684ff007e 0x50c12780570869 0xdac19887190aae 0x156405b85550ac2) (w 0x10c00684ff004e 0x157a006c03f0abe 0x34021c03f0196 0x86c0578068801b)))) (q (q (q (w 0xfc315855e80a7 0x7c400e854a80af 0x342a980270ab2 0x58400ec03f0abe) (w 0x3401f855f08e2 0x17602b85610aaa 0x129422880170041 0x154c01385590e5e)) (q (w 0x155400684710ac2 0x157c02b805d04ee 0x1382006c4e1007e 0x341748555003a) (w 0x18ac2b08009097e 0x156401e803f0abe 0x10c01f855f004e 0x5e0b88694801b))) (q (q (w 0x7634e80330c31 0x116a010c33909a1 0x27c01b4033803a 0x173c27b80bd0b1a) (w 0x9343764037817e 0x140a9403d81b2 0xcdc2da80270b92 0x1c2002c0270b92)) (q (w 0x46c006403f8206 0x15e1d480cc8087 0x179202ec0090ba5 0xcdc275406d802a) (w 0x1614004857e80e3 0x1e619b85ee80e7 0x15a042c3370b81 0x145202bc2cf021e))))) (q (q (q (q (w 0x5f4083408b85fa 0x11441f8823901ce 0x2442468493005a 0x22410383a301ca) (w 0x7e00f8074805b 0x1d619b83490bd9 0x32048c05109d9 0x1442c0409383be)) (q (w 0x25e17d8010812b 0x3204dc0df02c9 0x19c006409d83d2 0x16e02d800c80cf) (w 0x32050c1dd0019 0x51400640a383ae 0x2a6095800c814f 0x32030c0610019))) (q (q (w 0x2d400640af820a 0x360ad800c816b 0x1c0205bc0670509 0xb407284930036) (w 0x6e04482070746 0xb6117837502a9 0x2a05ec66f06b9 0x93414e81ad004a)) (q (w 0x961358055061e 0x156030805b0015 0x16dc030c3370ba9 0x9c19885d4818f) (w 0x3363a285da8197 0x2a618780a905b9 0x3204cc2550131 0xccc02e40d98232)))) (q (q (q (w 0x5ec04e80270baa 0x17601385d5013a 0xb5206fc34f015d 0x176a072c2d7052a) (w 0xb3c02ec05d01a6 0x3ae3cf828a81a7 0x1332006c1370019 0x94c02b405d80ba)) (q (w 0x29c1358067016e 0xdd429d40a78da6 0x164c216836e81db 0x8fa077c2a9055a) (w 0x3c600382c1012e 0xaf400840f38176 0x3cc3738567061e 0x1340854097812e))) (q (q (w 0x1f2026c35706a6 0x170203ec2f3014a 0x17b403a833100da 0x1d617e807a80db) (w 0x175203dc3390e29 0x2a400540f38672 0x1b9a07cc2c105ce 0x1dc02440fb8b52)) (q (w 0x354071817d03ee 0x8e407380f5047a 0x13dc024c2070112 0x114420583f10822) (w 0x1704158868d08ea 0x1de2f885ad0bb6 0x17e2073c0fb00d9 0x14441b380f181e2)))))) (q (q (q (q (q (w 0x1dc27b80e781ce 0x5ba03bc5db09ae 0x1c08e40f5800e 0x3f600381fc81f7) (w 0x98a01dc0070075 0x2fc02f4007800e 0x1de03b83670a22 0x17e416086070021)) (q (w 0x23c2ed84f700ee 0x2fe050858c80ef 0x13dc2ed80e700ed 0x39e19b84d080ef) (w 0x1684228804909e5 0xfc420882b10816 0x9c2f4868d08ea 0x9c0738077066e))) (q (q (w 0x9c1a2404980ee 0x27c03484ea81cf 0x24c2bf821d00be 0x1242e1804900ee) (w 0x9c1a280770c56 0x9c030404980ee 0x1242db804900ee 0x12404e80768093)) (q (w 0x7d2024c07701ce 0xa6c3bc405f840e 0x186008809b01fa 0x17bc10e804109e5) (w 0x10603b802709a2 0xdac16080fd02c5 0x18408940e78092 0x10407380410092)))) (q (q (q (w 0x161c03081848083 0x12403b80270126 0x10603b862b0082 0x1ea010c0270041) (w 0x18403d40e7804e 0x1dc0248041004e 0x12602480090083 0x9c2ef83430139)) (q (w 0x104024809d0672 0x4036404180ee 0x17a000c0410b9e 0x66c00940498c6a) (w 0xd340504013843a 0x1ee103818a80ef 0x195c03485f70b35 0x14ac214844b015a))) (q (q (w 0xbb4175819b0722 0xfcc01f84de80d3 0xdc17482070562 0x170403d84b50002) (w 0x3608c800c806f 0x10640dd81ed01ed 0xf94215808d0626 0x20c10c82150322)) (q (w 0xd7411c823d042e 0x11441f884110c12 0xac4185847508d6 0x16b401b819b040e) (w 0x173c2e0858d0be2 0x403b865f0082 0x14c05f40378b82 0x1042e780370a22))))) (q (q (q (q (w 0x144417881990002 0x173c2e08207006e 0x1a201bc4f70082 0x113c09086310dae) (w 0x81c0cd823d0182 0x10a404680bc807f 0xbac103819b00d2 0x3434a405385da)) (q (w 0x1b5c23a83f10162 0x16b401f818900a6 0x163402085cf0be2 0x81c000803700ce) (w 0x4dc0c480d8801b 0xfc4058823d0d2a 0x173c2f8847508a2 0x401b80670082))) (q (q (w 0x16340068307040e 0x13dc01b80150bca 0xdc00a85e50686 0x17941a180010142) (w 0x62ed8037002a 0x1322006c07109e5 0x5619b805906aa 0x24a01bc1350bdd)) (q (w 0xfe17782070332 0x16ec029c3390125 0x161a02cc027007e 0x11d420583db007e) (w 0xcdc15881410616 0x10400282ef004e 0x4013800d0002 0x15fc20083da807f)))) (q (q (q (w 0x16ec02c84c9002a 0x104002800d007e 0x9c01b8001004e 0x401380c70002) (w 0x1240f08586802b 0x401383370562 0x1e402080db05de 0x360008027001a)) (q (w 0x16ec00083390139 0x34c0008027001a 0x36020801501b6 0x3400ac62b0001) (w 0x40208004801b 0x1ac02283da806f 0x44a01fc58f0bea 0x17bc01f84d90012))) (q (q (w 0x9c17582ed05de 0x11630083da807f 0x189c23a838d0ed9 0x161c1b58207060e) (w 0x9c04480450b1e 0x4c2ef40458002 0x17a40a085ef0012 0x4e000802700d6)) (q (w 0x17a024c09d09b1 0x1241b5821d0456 0x4c19c80130002 0x1ca009c001007e) (w 0x4c2c384c30662 0x114000827b004e 0x3401b8001007e 0x24c0004013802a)))))))) (q (q (q (q (q (q (w 0x6ec0a780e2802b 0x112c2268657080a 0x5410380890ce2 0x134400485de802b) (w 0x24c01383430672 0x340098001002a 0x7c431584f88027 0x14c01384f309ca)) (q (w 0xe200ac02709e6 0x9c27984b90012 0x3400080150002 0x36009804109da) (w 0x160c01380530ba9 0x171404482070462 0x13bc000804100ba 0x361a48001801a))) (q (q (w 0x1722009c01b0001 0x1e4200ac5ef012e 0xfa200bc205002e 0x171a00dc21d0066) (w 0x1b9a019c5e7012e 0x1a01bc5070116 0x1654135868900aa 0x1e03585a10b22)) (q (w 0x124431886b30135 0x342dd80010746 0xe62ea80010efe 0x13ac01fc2350dcd) (w 0x18c400680070026 0xe400083a30922 0x110c36f80368083 0xde00083a30926)))) (q (q (q (w 0x160c3a286890049 0x401b826b012e 0x3401c80410b6e 0x16f43a986ea804b) (w 0x122430d80250bd2 0x96000800d0746 0x404b803f0b85 0xe8c2488631001a)) (q (w 0x17740128001002a 0x560008097004a 0x172c003801309d9 0x40288015001a) (w 0x4e1a58000800f 0xcd40004007800e 0x170a003c007002b 0xca012c5b5012e))) (q (q (w 0xcfc0004033867e 0x1344187803c806f 0x132401b8015099e 0x404b82c1001a) (w 0x402880070996 0x563a28000800f 0x41a480090b69 0x16da01bc015000e)) (q (w 0xd2400a8037014e 0x2ea00ac0070002 0x177c00380378012 0x5600a8001067e) (w 0x201cc54f0001 0x284003403d81fe 0x1c0698014807f 0x1061138000802b))))) (q (q (q (q (w 0x30c05b825100ad 0xf2022c06704d6 0x2401c403d807e 0x1c0508007007a) (w 0xf602880008073 0x401e800d0049 0x6d400f81b6801b 0x200fc00701ae)) (q (w 0xf1417486770122 0x7c100801b0302 0x5c33f801d009a 0x110c1f8861b00be) (w 0x124c244809f08a2 0x66c18e83a30e96 0x3401c821d0002 0x54006821d038a))) (q (q (w 0x3601c8001063a 0x3402280090081 0x360008051000e 0x1dfa00ac0010176) (w 0x1c00a8009001a 0x2bc000c0130002 0x9c4096800a800f 0x4401b800d84e6)) (q (w 0x4e00082c10132 0x8ca00ac00104e9 0x342f680070012 0x5416080110132) (w 0x95a006c0130002 0x4006800901be 0x17041a68006801b 0x3400082750012)))) (q (q (q (w 0x9b402d82848013 0x36000824f0056 0x2402884cb077e 0x11c1d9874c8023) (w 0x1d407c801381a2 0x5e18787350632 0x16dc0d085050176 0x14401282c10086)) (q (w 0x460088001001a 0x42009c0010025 0x405140118692 0x3400880ff0037) (w 0xc4419a84c48023 0x402880110086 0x2d2008c34b0692 0x2426b801d8002))) (q (q (w 0x34047401f8022 0x5c012c011003a 0xb0410e807d0a22 0xac400d858d0086) (w 0x3400e85c1003e 0x16ba006c0010022 0x1b1c00980f501da 0xc3c39a80a902ae)) (q (w 0x4400685f9004a 0x400e80430582 0x36008801d0bb6 0x3400880230cbd) (w 0x1841a240138002 0x360068013004e 0x4e00080230109 0x3c2c68173051d)))))) (q (q (q (q (q (w 0x170417780130bda 0x135c2ed80010046 0x4400685cf0012 0x7e05580d4802f) (w 0x3ec07a811701d1 0x7c341807f005a 0x163409e81cd0a22 0x4c2f6830f001e)) (q (w 0x135c01185c10562 0x10c00685cf0012 0x400880170bf2 0x17041a680110bb6) (w 0x3e00080110046 0x72008c001016a 0x2600780090042 0x1bc055804f0965))) (q (q (w 0x93c01d80c50b0e 0x9c17783390b76 0xd3401380f30002 0x3400280090022) (w 0xce400e4005801e 0x2431585ee8013 0x160078005004e 0x2e2001c0010005)) (q (w 0x409440098002 0x600080c4801b 0x2e005800d0acd 0x9f2006c0050355) (w 0x3e0028567000a 0x3406780c90015 0x2e00280b3001e 0x167c006c00709ad)))) (q (q (q (w 0xc14181400f800a 0x1704084806d0dce 0x6c425a8009077a 0x29417986130892) (w 0x4600285110b1a 0x144400882b100f9 0x90a008c58d043a 0x2c00780110096)) (q (w 0x89c2e7400b800a 0x1406680050016 0x2c2cf801a8017 0x3e00e800b800a) (w 0x540048519099d 0x14007800b004e 0x3c00580270292 0x1442f24009800a))) (q (q (w 0x14426b400b800a 0x2542c6400f800e 0x3e00780088023 0x2ac32280630a41) (w 0x4e10e800905de 0x4c0058343001d 0x6c008400b8012 0x2600482cf0016)) (q (w 0x2600480050b3d 0x2e0028015099d 0x2a007c01d0011 0x4c00780090686) (w 0xce400085868017 0x24005800f004e 0x2600287450003 0x174c00480cb0bb5))))) (q (q (q (q (w 0x32000c0050002 0x10b40f94009803a 0x1403285e48017 0x4019400d8662) (w 0x1c32d400f800a 0x3940184007800a 0xc15f83830346 0x38400c8111005e)) (q (w 0x124c205844301ba 0x1ac05584890c12 0x1d0a001c27b0746 0x10e40e4838f0052) (w 0xd400c8081005e 0x2ac00180dd01c2 0x124c205844300d6 0x9ec1d184890c12))) (q (q (w 0x1c007800d0a9e 0xe0028567000a 0x3c42e740078012 0xc12180010006) (w 0x18240ec4001800a 0x11ac22884430816 0x1662004c0ab08ea 0xc1c23580090432)) (q (w 0x126c0c68008801f 0x7540054011861a 0x4415683910892 0x3c17680ab0e7e) (w 0x182404380ee8017 0x6e422481d50c42 0xc34214839101d6 0x86410a80090dae)))) (q (w 0x1cfc00782ed0016 0x2ac00685f109ee 0x1ac2c68001000e 0xc2ae40018006) (w 0xc2ed80050002 0x167a000c01d0036 0x2800101ce 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h56 h58 h59 h64 h92 h106 h108 h110 h120 h122 h123 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u126 (R u110 (R u106 Z2361 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2367 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2372 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2374 106) 110) 126)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1501 32),Z3432,(R u1 Z3 1)⟩,⟨Z460,(R Z1866 u108 108),Z3829,Z460⟩,⟨Z776,Z2428,Z3964,Z776⟩,⟨(R u21 Z1142 21),(R u56 Z2869 56),Z4055,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1563 32),Z3506,(R u65 Z63 65)⟩,⟨Z515,(R u101 Z1996 101),Z3884,Z515⟩,⟨Z903,(R Z2620 u59 59),Z3990,Z903⟩,⟨(R u57 Z1248 57),Z3052,Z4089,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 (R u1 Z1672 1) 37),Z3578,(R u65 Z130 65)⟩,⟨Z546,(R u121 (R u106 Z2093 106) 121),Z3923,Z546⟩,⟨Z969,(R u56 (R u52 Z2659 52) 56),Z4011,Z969⟩,⟨(R Z1339 u122 122),(R (R Z3233 u59 59) u64 64),Z4111,(R Z1339 u122 122)⟩⟩,⟨⟨Z183,Z1785,Z3670,Z183⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R Z2219 u108 108) u123 123),(R Z3943 u78 78),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1060 85),(R u56 Z2765 56),Z4033,(R u85 Z1060 85)⟩,⟨(R u92 Z1430 92),Z3322,Z4142,(R u92 Z1430 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1514 32),Z3437,(R u65 Z23 65)⟩,⟨Z471,(R (R Z1870 u108 108) u116 116),Z3858,Z471⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3973,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1182,(R u57 Z2923 57),Z4059,Z1182⟩⟩,⟨⟨(R u65 Z71 65),Z1595,Z3519,(R u65 Z71 65)⟩,⟨Z521,(R u56 Z2019 56),Z3900,Z521⟩,⟨Z924,(R (R Z2642 u116 116) u123 123),Z3994,Z924⟩,⟨(R u121 Z1271 121),(R u57 Z3118 57),Z4093,(R u121 Z1271 121)⟩⟩,⟨⟨Z150,(R u101 (R u65 Z1703 65) 101),Z3614,Z150⟩,⟨Z551,(R u106 Z2152 106),Z3928,Z551⟩,⟨Z982,(R u56 (R u52 Z2664 52) 56),Z4017,Z982⟩,⟨(R (R Z1365 u28 28) u59 59),Z3245,Z4126,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z305,Z1798,Z3756,Z305⟩,⟨(R u92 Z605 92),Z2382,(R Z3948 u78 78),(R u92 Z605 92)⟩,⟨(R u85 Z1066 85),Z2806,Z4038,(R u85 Z1066 85)⟩,⟨(R u92 Z1440 92),Z3328,Z4148,(R u92 Z1440 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z1544 126),Z3458,(R u65 Z32 65)⟩,⟨(R Z484 u42 42),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),Z3863,(R Z484 u42 42)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2541,Z3978,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4079,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1600 u96 96),Z3525,(R u1 Z92 1)⟩,⟨Z532,(R u56 Z2028 56),(R Z3909 u112 112),Z532⟩,⟨Z929,(R u56 (R u52 Z2648 52) 56),(R Z4000 u112 112),Z929⟩,⟨Z1282,(R u126 (R u110 Z3187 110) 126),Z4101,Z1282⟩⟩,⟨⟨Z161,(R u106 Z1753 106),Z3619,Z161⟩,⟨Z557,Z2188,Z3933,Z557⟩,⟨(R Z1010 u28 28),(R u37 (R u21 Z2710 21) 37),Z4022,(R Z1010 u28 28)⟩,⟨(R u92 Z1372 92),(R Z3260 u123 123),Z4132,(R u92 Z1372 92)⟩⟩,⟨⟨Z335,Z1808,Z3762,Z335⟩,⟨Z621,Z2389,(R Z3953 u78 78),Z621⟩,⟨(R u21 Z1077 21),Z2832,Z4043,(R u21 Z1077 21)⟩,⟨(R (R u92 Z1446 92) u96 96),Z3339,Z4156,(R (R u92 Z1446 92) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1558 32),Z3491,(R u1 Z37 1)⟩,⟨(R u106 Z501 106),(R u101 Z1985 101),Z3875,(R u106 Z501 106)⟩,⟨Z883,(R (R Z2591 u116 116) u122 122),Z3983,Z883⟩,⟨Z1235,(R u121 Z2942 121),(R Z4085 u112 112),Z1235⟩⟩,⟨⟨(R u65 Z117 65),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3570,(R u65 Z117 65)⟩,⟨Z542,(R (R (R Z2061 u102 102) u112 112) u120 120),(R Z3918 u78 78),Z542⟩,⟨Z945,(R u56 (R u52 Z2654 52) 56),Z4004,Z945⟩,⟨(R (R Z1312 u28 28) u58 58),(R u126 (R u110 Z3204 110) 126),Z4106,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z176,Z1765,Z3649,Z176⟩,⟨Z567,(R (R Z2195 u44 44) u59 59),Z3939,Z567⟩,⟨(R u92 Z1029 92),(R u101 (R u85 Z2736 85) 101),Z4027,(R u92 Z1029 92)⟩,⟨(R u92 Z1423 92),Z3317,(R Z4136 u112 112),(R u92 Z1423 92)⟩⟩,⟨⟨(R u65 Z434 65),Z1817,Z3789,(R u65 Z434 65)⟩,⟨(R Z747 u16 16),Z2401,(R Z3960 u78 78),(R Z747 u16 16)⟩,⟨(R u85 Z1112 85),(R Z2853 u120 120),Z4049,(R u85 Z1112 85)⟩,⟨(R u85 Z1487 85),Z3388,Z4166,(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1503 32),Z3433,(R (R u1 Z18 1) u5 5)⟩,⟨Z462,(R Z1867 u116 116),Z3830,Z462⟩,⟨Z808,(R (R Z2432 u109 109) u112 112),Z3968,Z808⟩,⟨(R u85 Z1168 85),(R u56 (R u52 Z2872 52) 56),(R Z4056 u112 112),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1566,Z3510,(R u65 Z64 65)⟩,⟨Z516,(R u101 Z1998 101),Z3885,Z516⟩,⟨Z906,Z2636,Z3991,Z906⟩,⟨(R u57 Z1251 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4090,(R u57 Z1251 57)⟩⟩,⟨⟨Z139,(R u37 (R u1 Z1677 1) 37),Z3579,Z139⟩,⟨Z547,(R u121 (R u106 Z2100 106) 121),Z3924,Z547⟩,⟨Z971,(R u56 (R u52 Z2660 52) 56),Z4012,Z971⟩,⟨Z1341,(R (R Z3234 u59 59) u64 64),Z4113,Z1341⟩⟩,⟨⟨Z185,Z1788,Z3716,Z185⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z2220 u108 108) u123 123),(R Z3944 u78 78),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1062 85),(R u56 Z2766 56),Z4034,(R u85 Z1062 85)⟩,⟨(R u92 Z1434 92),Z3323,Z4143,(R u92 Z1434 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1517,Z3439,(R u65 Z26 65)⟩,⟨Z473,(R u37 (R Z1888 u5 5) 37),Z3859,Z473⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3974,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u32 Z1187 32),(R u57 Z2924 57),Z4060,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z89 1),Z1597,Z3521,(R u1 Z89 1)⟩,⟨Z522,Z2022,Z3901,Z522⟩,⟨Z925,(R (R Z2644 u116 116) u123 123),Z3997,Z925⟩,⟨(R u121 Z1274 121),(R u126 (R u121 Z3132 121) 126),Z4094,(R u121 Z1274 121)⟩⟩,⟨⟨Z155,(R u101 (R u65 Z1704 65) 101),Z3615,Z155⟩,⟨Z554,(R u110 (R u106 Z2161 106) 110),Z3930,Z554⟩,⟨Z983,(R u56 (R u52 Z2665 52) 56),Z4018,Z983⟩,⟨(R (R Z1366 u28 28) u59 59),Z3252,Z4127,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z308,Z1799,Z3758,Z308⟩,⟨(R Z613 u108 108),Z2383,(R Z3949 u78 78),(R Z613 u108 108)⟩,⟨(R u85 Z1068 85),(R u56 Z2811 56),Z4040,(R u85 Z1068 85)⟩,⟨(R (R u92 Z1441 92) u96 96),Z3331,Z4149,(R (R u92 Z1441 92) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1553,Z3465,(R (R u65 Z34 65) u69 69)⟩,⟨(R u106 Z489 106),(R u37 Z1959 37),Z3864,(R u106 Z489 106)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2566 u58 58),Z3980,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u32 Z1199 32),(R u121 Z2939 121),Z4080,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1601 u96 96),Z3563,(R u1 Z102 1)⟩,⟨Z534,Z2029,Z3911,Z534⟩,⟨Z930,(R u52 Z2651 52),Z4001,Z930⟩,⟨Z1288,(R u126 Z3193 126),Z4102,Z1288⟩⟩,⟨⟨Z164,Z1754,Z3620,Z164⟩,⟨Z558,(R (R Z2191 u44 44) u59 59),Z3934,Z558⟩,⟨(R u92 Z1017 92),(R u37 (R u21 Z2716 21) 37),Z4024,(R u92 Z1017 92)⟩,⟨(R u92 Z1375 92),(R Z3263 u123 123),(R Z4133 u112 112),(R u92 Z1375 92)⟩⟩,⟨⟨Z402,Z1811,Z3763,Z402⟩,⟨(R Z692 u16 16),Z2392,(R Z3954 u78 78),(R Z692 u16 16)⟩,⟨(R u21 Z1081 21),Z2849,Z4044,(R u21 Z1081 21)⟩,⟨(R u21 Z1449 21),Z3341,Z4157,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1559 32),Z3500,(R u1 Z38 1)⟩,⟨(R u106 Z505 106),(R u101 Z1986 101),Z3880,(R u106 Z505 106)⟩,⟨Z894,(R (R Z2593 u116 116) u122 122),Z3984,Z894⟩,⟨(R u57 Z1239 57),(R u121 Z2943 121),(R Z4086 u112 112),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z118 65),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3572,(R u65 Z118 65)⟩,⟨Z543,Z2064,Z3920,Z543⟩,⟨Z954,(R u52 Z2656 52),Z4006,Z954⟩,⟨(R (R Z1314 u28 28) u58 58),(R u126 (R Z3206 u122 122) 126),Z4107,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z177,Z1773,Z3651,Z177⟩,⟨(R (R Z586 u16 16) u28 28),(R Z2196 u59 59),(R Z3940 u78 78),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1038 u116 116),(R u101 (R u85 Z2742 85) 101),Z4028,(R Z1038 u116 116)⟩,⟨(R u92 Z1424 92),Z3318,(R Z4138 u112 112),(R u92 Z1424 92)⟩⟩,⟨⟨(R u65 Z446 65),Z1818,Z3792,(R u65 Z446 65)⟩,⟨(R Z749 u16 16),Z2425,Z3961,(R Z749 u16 16)⟩,⟨(R u21 Z1130 21),(R Z2855 u120 120),Z4051,(R u21 Z1130 21)⟩,⟨(R u85 Z1490 85),Z3412,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1511 32),Z3434,(R u65 Z19 65)⟩,⟨Z465,(R (R Z1868 u108 108) u116 116),Z3833,Z465⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3969,(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R u85 Z1170 85),(R u56 (R u52 Z2878 52) 56),Z4057,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1572,Z3515,(R u65 Z65 65)⟩,⟨Z518,(R u101 Z2000 101),Z3886,Z518⟩,⟨Z920,Z2639,Z3992,Z920⟩,⟨(R u121 Z1265 121),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4091,(R u121 Z1265 121)⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1692 65) 101),Z3602,Z141⟩,⟨Z548,(R u121 Z2106 121),Z3926,Z548⟩,⟨Z972,(R u52 Z2662 52),Z4015,Z972⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z3236 u59 59) u64 64),(R Z4124 u112 112),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z186,Z1796,Z3719,Z186⟩,⟨(R u92 Z594 92),(R (R Z2221 u108 108) u123 123),(R Z3945 u78 78),(R u92 Z594 92)⟩,⟨(R u85 Z1064 85),(R u126 Z2797 126),Z4036,(R u85 Z1064 85)⟩,⟨(R u92 Z1435 92),Z3325,Z4145,(R u92 Z1435 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1525 u62 62),Z3452,(R u65 Z27 65)⟩,⟨Z476,(R u101 Z1894 101),Z3860,Z476⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3975,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u57 Z2925 57),Z4062,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u1 Z90 1),Z1598,Z3522,(R u1 Z90 1)⟩,⟨Z528,(R u56 Z2025 56),Z3902,Z528⟩,⟨Z927,(R (R Z2645 u116 116) u123 123),Z3998,Z927⟩,⟨(R u121 Z1277 121),(R u126 (R u121 Z3138 121) 126),Z4097,(R u121 Z1277 121)⟩⟩,⟨⟨Z156,Z1712,Z3616,Z156⟩,⟨Z555,(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3931 u112 112),Z555⟩,⟨Z989,(R u56 (R u52 Z2666 52) 56),Z4020,Z989⟩,⟨(R u92 Z1369 92),(R Z3258 u123 123),Z4128,(R u92 Z1369 92)⟩⟩,⟨⟨(R Z323 u5 5),Z1800,Z3759,(R Z323 u5 5)⟩,⟨Z618,Z2387,(R Z3951 u78 78),Z618⟩,⟨(R u85 Z1073 85),(R u56 Z2814 56),(R Z4041 u112 112),(R u85 Z1073 85)⟩,⟨(R (R u92 Z1443 92) u96 96),Z3333,Z4151,(R (R u92 Z1443 92) u96 96)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1554 32),Z3467,Z35⟩,⟨(R u106 Z495 106),(R u37 Z1969 37),Z3866,(R u106 Z495 106)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z2588 u116 116) u122 122),Z3981,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u121 Z2940 121),Z4083,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1608 32),Z3564,(R u1 Z104 1)⟩,⟨Z539,(R u56 Z2031 56),Z3915,Z539⟩,⟨Z933,(R u56 (R u52 Z2652 52) 56),Z4002,Z933⟩,⟨(R (R Z1310 u28 28) u58 58),(R u126 (R u110 Z3198 110) 126),Z4104,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z173,(R u106 Z1758 106),Z3644,Z173⟩,⟨Z559,(R (R Z2193 u44 44) u59 59),Z3935,Z559⟩,⟨Z1018,(R u37 (R u21 Z2719 21) 37),(R Z4025 u112 112),Z1018⟩,⟨(R Z1393 u123 123),(R u126 Z3291 126),(R Z4134 u112 112),(R Z1393 u123 123)⟩⟩,⟨⟨(R u1 Z408 1),Z1813,Z3764,(R u1 Z408 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z2394,(R Z3956 u78 78),(R (R Z694 u16 16) u46 46)⟩,⟨(R u85 Z1109 85),Z2850,Z4045,(R u85 Z1109 85)⟩,⟨(R u21 Z1452 21),Z3351,Z4160,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u32 Z1560 32),Z3501,(R u1 Z41 1)⟩,⟨(R Z506 u78 78),(R u101 Z1987 101),Z3881,(R Z506 u78 78)⟩,⟨Z898,Z2594,Z3985,Z898⟩,⟨(R u57 Z1242 57),(R u121 Z2944 121),Z4087,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3574,(R u65 Z128 65)⟩,⟨Z544,(R u57 Z2076 57),Z3921,Z544⟩,⟨Z956,(R u52 Z2657 52),Z4007,Z956⟩,⟨(R u92 Z1316 92),Z3211,Z4108,(R u92 Z1316 92)⟩⟩,⟨⟨Z180,Z1774,Z3665,Z180⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z2207,(R Z3941 u78 78),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1044 21),(R u101 (R u85 Z2745 85) 101),Z4029,(R u21 Z1044 21)⟩,⟨(R u92 Z1428 92),Z3319,(R Z4140 u112 112),(R u92 Z1428 92)⟩⟩,⟨⟨Z455,Z1825,Z3823,Z455⟩,⟨Z772,Z2426,Z3962,Z772⟩,⟨(R u21 Z1131 21),(R Z2856 u120 120),Z4052,(R u21 Z1131 21)⟩,⟨(R u85 Z1493 85),Z3417,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 Z1512 32),Z3436,(R u65 Z22 65)⟩,⟨Z470,(R (R Z1869 u108 108) u116 116),Z3854,Z470⟩,⟨Z830,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z3972 u112 112),Z830⟩,⟨(R u85 Z1171 85),(R (R u56 Z2883 56) u64 64),Z4058,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1592,Z3517,(R u65 Z69 65)⟩,⟨Z519,Z2011,Z3899,Z519⟩,⟨Z922,(R (R Z2641 u116 116) u123 123),Z3993,Z922⟩,⟨(R u121 Z1268 121),(R u57 Z3117 57),Z4092,(R u121 Z1268 121)⟩⟩,⟨⟨Z149,(R u101 (R u65 Z1698 65) 101),Z3613,Z149⟩,⟨Z550,(R u110 (R u106 Z2148 106) 110),Z3927,Z550⟩,⟨Z980,(R u52 Z2663 52),Z4016,Z980⟩,⟨(R (R Z1364 u28 28) u59 59),Z3239,Z4125,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z187,Z1797,Z3722,Z187⟩,⟨(R u92 Z599 92),(R Z2222 u123 123),(R Z3947 u78 78),(R u92 Z599 92)⟩,⟨(R u85 Z1065 85),(R (R Z2802 u102 102) u120 120),Z4037,(R u85 Z1065 85)⟩,⟨(R u92 Z1436 92),Z3327,Z4147,(R u92 Z1436 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z1533 126),Z3456,(R u65 Z31 65)⟩,⟨(R Z481 u42 42),(R u101 Z1896 101),Z3861,(R Z481 u42 42)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u121 Z2516 121),Z3976,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u32 Z1193 32),(R u57 Z2928 57),Z4064,(R u32 Z1193 32)⟩⟩,⟨⟨(R u1 Z91 1),Z1599,Z3524,(R u1 Z91 1)⟩,⟨Z531,Z2026,Z3905,Z531⟩,⟨Z928,(R Z2646 u123 123),(R Z3999 u112 112),Z928⟩,⟨(R u121 Z1280 121),(R u121 Z3144 121),Z4098,(R u121 Z1280 121)⟩⟩,⟨⟨Z158,(R u106 Z1752 106),Z3618,Z158⟩,⟨Z556,Z2170,Z3932,Z556⟩,⟨(R u52 Z1005 52),(R u52 Z2667 52),Z4021,(R u52 Z1005 52)⟩,⟨(R u92 Z1370 92),(R Z3259 u123 123),Z4130,(R u92 Z1370 92)⟩⟩,⟨⟨Z331,Z1801,Z3760,Z331⟩,⟨Z619,Z2388,(R (R Z3952 u78 78) u112 112),Z619⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u56 Z2815 56),Z4042,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R u92 Z1445 92) u96 96),Z3337,Z4153,(R (R u92 Z1445 92) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z1557 32),Z3488,(R u1 Z36 1)⟩,⟨(R u106 Z500 106),(R u37 Z1970 37),Z3868,(R u106 Z500 106)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2589 u116 116) u122 122),Z3982,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u121 Z2941 121),Z4084,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u65 Z116 65),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3569,(R u65 Z116 65)⟩,⟨Z541,Z2044,Z3917,Z541⟩,⟨Z936,(R u56 (R u52 Z2653 52) 56),Z4003,Z936⟩,⟨(R (R Z1311 u28 28) u58 58),(R u126 Z3199 126),(R Z4105 u112 112),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z174,(R Z1761 u102 102),Z3645,Z174⟩,⟨Z565,(R (R Z2194 u44 44) u59 59),Z3937,Z565⟩,⟨(R u92 Z1023 92),(R u37 (R u21 Z2720 21) 37),Z4026,(R u92 Z1023 92)⟩,⟨(R u92 Z1422 92),(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z4135 u112 112),(R u92 Z1422 92)⟩⟩,⟨⟨(R u1 Z417 1),Z1814,Z3776,(R u1 Z417 1)⟩,⟨(R (R Z697 u16 16) u46 46),Z2395,(R Z3958 u78 78),(R (R Z697 u16 16) u46 46)⟩,⟨(R u85 Z1111 85),Z2851,Z4047,(R u85 Z1111 85)⟩,⟨(R u21 Z1461 21),Z3352,Z4161,(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1562 32),Z3505,(R u1 Z43 1)⟩,⟨Z512,(R u101 Z1995 101),Z3883,Z512⟩,⟨Z901,Z2613,Z3986,Z901⟩,⟨(R u57 Z1245 57),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4088,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z129 65),Z1659,Z3575,(R u65 Z129 65)⟩,⟨Z545,(R u57 Z2080 57),Z3922,Z545⟩,⟨Z959,(R u56 (R u52 Z2658 52) 56),Z4008,Z959⟩,⟨(R u92 Z1328 92),(R (R Z3232 u59 59) u64 64),Z4109,(R u92 Z1328 92)⟩⟩,⟨⟨Z182,Z1782,Z3668,Z182⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z2217 u108 108) u123 123),(R Z3942 u78 78),(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 (R u85 Z2746 85) 101),Z4031,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1429 92),Z3321,Z4141,(R u92 Z1429 92)⟩⟩,⟨⟨Z459,(R (R Z1865 u108 108) u116 116),Z3825,Z459⟩,⟨Z775,Z2427,Z3963,Z775⟩,⟨(R u21 Z1140 21),(R u56 (R u52 Z2866 52) 56),Z4053,(R u21 Z1140 21)⟩,⟨Z1500,Z3424,Z1500,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

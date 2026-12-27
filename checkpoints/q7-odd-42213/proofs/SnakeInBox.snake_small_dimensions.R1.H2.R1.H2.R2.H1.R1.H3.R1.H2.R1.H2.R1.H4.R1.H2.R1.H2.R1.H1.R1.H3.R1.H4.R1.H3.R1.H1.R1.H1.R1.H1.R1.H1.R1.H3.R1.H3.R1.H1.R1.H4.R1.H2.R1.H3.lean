import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2692197 : Store4 := (node (node (node (node (node (lf 57349) (lf 3691421747) (lf 105181121531399715726917660) (lf 3326245)) (node (lf 46732801187861) (lf 139100905971885) (lf 128108474179749) (lf 15771762704)) (node (lf 417827) (lf 5369266184) (lf 9298240007368015970476) (lf 704566)) (node (lf 483375) (lf 132506252353743) (lf 1153058410315055288) (lf 16644923512))) (node (node (lf 11074084997) (lf 32988905898004) (lf 139103053717661) (lf 3309875)) (node (lf 1515657) (lf 4094042145) (lf 131407143297191) (lf 131951865233436)) (node (lf 88255274414894044026257412) (lf 6241787981) (lf 1974385) (lf 15435874371)) (node (lf 7315267629) (lf 119860996235458) (lf 68727664902236) (lf 7315267629))) (node (node (lf 9731907717) (lf 16711622837) (lf 15101321423) (lf 3293533)) (node (lf 33537319477269) (lf 5704884293) (lf 136905372803241) (lf 16107462768)) (node (lf 56628540153895) (lf 1695823) (lf 9445818464107210014928) (lf 131955623329876)) (node (lf 7449485359) (lf 5839142982) (lf 8188182622) (lf 7449485359))) (node (node (lf 1187857) (lf 68723570860085) (lf 9445746397715736690848) (lf 3309935)) (node (lf 2214830097) (lf 1630279) (lf 62129722662989) (lf 138549740404776)) (node (lf 26391030824968) (lf 16040845519) (lf 2023603) (lf 136354475212896)) (node (lf 3288702993) (lf 68725987057755) (lf 3252619) (lf 3288702993)))) (node (node (node (lf 1335429) (lf 3691405331) (lf 123709890977949) (lf 3326247)) (node (lf 10537312389) (lf 1135011022429913260) (lf 1044961022799544484) (lf 10940022812)) (node (lf 1466531) (lf 12175328519692063703106) (lf 62129856897103) (lf 876598)) (node (lf 1417379) (lf 123709085556881) (lf 1024123) (lf 138554572243056))) (node (node (lf 11074183301) (lf 846777897163571364) (lf 9298167940976811278492) (lf 3211591)) (node (lf 14563844233) (lf 4161142816) (lf 9076843046387410583718) (lf 12080930868)) (node (lf 125906229469349) (lf 7315628109) (lf 62129722499121) (lf 1925315)) (node (lf 11879686309) (lf 50583239802900) (lf 141304224768189) (lf 11879686309))) (node (node (lf 95118293082253) (lf 4094124083) (lf 53332689952801) (lf 3228003)) (node (lf 51131384569877) (lf 5704818693) (lf 1117024664621449384) (lf 11274731560)) (node (lf 88859811084653856798556166) (lf 6375989319) (lf 9445818464106941382832) (lf 15301640278)) (node (lf 11879702695) (lf 16711885013) (lf 141304224751857) (lf 11879702695))) (node (node (lf 7674638256168252850316) (lf 4094009373) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 1297089471455658000) (lf 5839052807) (lf 68726792429645) (lf 116560312827956)) (node (lf 128105521160359) (lf 6510223439) (lf 1859795) (lf 15772450916)) (node (lf 62125695639569) (lf 68725718605853) (lf 3211529) (lf 62125695639569)))) (node (node (node (lf 1409359877) (lf 102266662445218) (lf 123709890928845) (lf 3260715)) (node (lf 14295408773) (lf 4228309039) (lf 56631493189671) (lf 13087506460)) (node (lf 55528357437477) (lf 1925325) (lf 7449927759) (lf 16912449590)) (node (lf 1532079) (lf 1080978823360118928) (lf 1007675) (lf 1532079))) (node (node (lf 2617319431) (lf 846777897163456660) (lf 6510338139) (lf 3260747)) (node (lf 1270064574820999186) (lf 581699) (lf 136904835916005) (lf 1597603)) (node (lf 125906229436549) (lf 15906513101) (lf 62129655382064) (lf 16644595832)) (node (lf 11611185293) (lf 990910679573217476) (lf 1153060609606910172) (lf 11611185293))) (node (node (lf 112710479093893) (lf 12685107355) (lf 53332488618016) (lf 3195245)) (node (lf 6936696433977169445004) (lf 55531042021381) (lf 876643) (lf 11274993704)) (node (lf 126455515504802) (lf 7449731087) (lf 1007667) (lf 16107044950)) (node (lf 12819226767) (lf 6376104027) (lf 141304157634800) (lf 12819226767))) (node (node (lf 5570207763) (lf 68723570810925) (lf 55531981545509) (lf 98965710602256)) (node (lf 1319057) (lf 13826056386) (lf 110016824868412175078228012) (lf 126455917625396)) (node (lf 6789194545579406164104) (lf 7583965261) (lf 16712130791) (lf 15435915366)) (node (lf 132503030849705) (lf 68725987057741) (lf 3326235) (lf 132503030849705)))) (node (node (node (lf 4630683653) (lf 33538661720085) (lf 123709890863261) (lf 3244337)) (node (lf 117110136348821) (lf 4228309039) (lf 56631426072614) (lf 125354795368476)) (node (lf 55528894341157) (lf 1794243) (lf 132507192058031) (lf 15033172035)) (node (lf 1053944579064430754) (lf 5704933395) (lf 2072701) (lf 1053944579064430754))) (node (node (lf 2751537159) (lf 3691397158) (lf 6376087639) (lf 3211601)) (node (lf 1286173) (lf 1630403) (lf 136904835915945) (lf 15302156388)) (node (lf 30239724216359) (lf 13758931085) (lf 132507057856721) (lf 125358553464916)) (node (lf 15906218125) (lf 990910679573102740) (lf 1153060608667254972) (lf 15906218125))) (node (node (lf 11745239183) (lf 4094124085) (lf 9445746397716005191888) (lf 3162479)) (node (lf 8117414157133615890572) (lf 125907840311429) (lf 1925347) (lf 11275165736)) (node (lf 26940786647049) (lf 16040730831) (lf 67076786634802) (lf 126458870415456)) (node (lf 62125695688745) (lf 14832853147) (lf 3162371) (lf 62125695688745))) (node (node (lf 46731190509587) (lf 103916399665309) (lf 55531914428452) (lf 9664380944)) (node (lf 15100813469) (lf 5436383241) (lf 139104396091565) (lf 136351522422836)) (node (lf 8560118009301034107016) (lf 6510223377) (lf 141303956185273) (lf 138553901154406)) (node (lf 132503030833297) (lf 51132995575837) (lf 3326241) (lf 132503030833297))))) (node (node (node (node (lf 155653) (lf 3959857203) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 46732801122309) (lf 139100905971869) (lf 130307497435301) (lf 131951059927056)) (node (lf 811043) (lf 647245) (lf 9298226494919463764140) (lf 15033172022)) (node (lf 876591) (lf 123709085573265) (lf 1121531562716496056) (lf 16912449643))) (node (node (lf 13221568645) (lf 103916265447589) (lf 139103053652125) (lf 3277117)) (node (lf 1777801) (lf 4161241136) (lf 9076870068535266394310) (lf 136349911810076)) (node (lf 99517413531813) (lf 7315529805) (lf 62129856946257) (lf 15436636262)) (node (lf 4094009381) (lf 1744981) (lf 68727664902204) (lf 4094009381))) (node (node (lf 11342520453) (lf 16711622825) (lf 1843297) (lf 3342685)) (node (lf 51129505521685) (lf 6778626117) (lf 1080992019110461608) (lf 16644333688)) (node (lf 56627600613383) (lf 5436465223) (lf 9445818464107210014896) (lf 136353669906516)) (node (lf 4228243495) (lf 6308945990) (lf 8188182590) (lf 4228243495))) (node (node (lf 6493974569610265067656) (lf 4094074925) (lf 9445746396616225063072) (lf 3342703)) (node (lf 53328528777233) (lf 5839118407) (lf 62129722662957) (lf 12080037940)) (node (lf 97318121824421) (lf 14966972559) (lf 2056419) (lf 138553498501216)) (node (lf 7583703085) (lf 53332555816989) (lf 3293443) (lf 7583703085)))) (node (node (node (lf 1597573) (lf 3959840787) (lf 139103053766869) (lf 3162411)) (node (lf 12147990677) (lf 1135011022429847708) (lf 1062975421309026468) (lf 92369446043676)) (node (lf 1859747) (lf 1695949) (lf 62129856897071) (lf 1925174)) (node (lf 1532077) (lf 132505178579089) (lf 8389615707) (lf 138555109113976))) (node (node (lf 13221666949) (lf 846777897163571348) (lf 9298167940976408625308) (lf 3162443)) (node (lf 14564139169) (lf 4026925088) (lf 9076870068535266164902) (lf 442403)) (node (lf 125905424130181) (lf 3984911095072614285324) (lf 62129789829200) (lf 16107044931)) (node (lf 12685025453) (lf 46734747664404) (lf 139105067180253) (lf 12685025453))) (node (node (lf 112710479126669) (lf 4228341811) (lf 53332622934096) (lf 3309923)) (node (lf 103914654638229) (lf 6778560517) (lf 1925227) (lf 11274838056)) (node (lf 88859811120685952352403462) (lf 7449731143) (lf 9445818463007429755056) (lf 15435874390)) (node (lf 12819243183) (lf 16711950553) (lf 141304224751841) (lf 12819243183))) (node (node (lf 7674638256168252850312) (lf 8389107757) (lf 15504023779) (lf 85771570872336)) (node (lf 1319069) (lf 56630687948871) (lf 68726792429613) (lf 12080300084)) (node (lf 128104984289445) (lf 7583965263) (lf 1859763) (lf 131956697071716)) (node (lf 7583703057) (lf 53332555767885) (lf 3178773) (lf 7583703057)))) (node (node (node (lf 2483101701) (lf 1482805) (lf 139103322218709) (lf 3309867)) (node (lf 14295670933) (lf 516151) (lf 61029808136231) (lf 116558702215196)) (node (lf 29139809902597) (lf 1695939) (lf 7449927727) (lf 14228676692)) (node (lf 1925295) (lf 1728595) (lf 16980599003) (lf 1925295))) (node (node (lf 4764803079) (lf 34638307680295) (lf 53332690001999) (lf 3293515)) (node (lf 12550643867) (lf 680003) (lf 128108608659625) (lf 14228414548)) (node (lf 6641602578041397330052) (lf 14027432077) (lf 132507192107217) (lf 16913031292)) (node (lf 15906218149) (lf 990910679573217428) (lf 1153060609606910140) (lf 15906218149))) (node (node (lf 918828891648401540) (lf 12550824091) (lf 123710025113761) (lf 3260781)) (node (lf 8117288054694580748428) (lf 97926681115943859833552900) (lf 1007723) (lf 123156577386536)) (node (lf 1384489) (lf 4058707078566841466894) (lf 811091) (lf 16643981398)) (node (lf 8781505959783715618958) (lf 8255152219) (lf 141304157634784) (lf 8781505959783715618958))) (node (node (lf 369322658980069395) (lf 68723570810909) (lf 59930162274341) (lf 9664118800)) (node (lf 1843361) (lf 5436399685) (lf 139104396091621) (lf 12080472116)) (node (lf 8560118009301034123428) (lf 62128917192781) (lf 2039929) (lf 15772467302)) (node (lf 132503030849681) (lf 53332555702301) (lf 3178785) (lf 132503030849681)))) (node (node (node (lf 4630814725) (lf 32988906012708) (lf 139103322218653) (lf 3309873)) (node (lf 117110136283269) (lf 12819316910) (lf 60480052314150) (lf 126454307012636)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 132507191861423) (lf 15033983072)) (node (lf 1417261) (lf 6107619411) (lf 68727732019293) (lf 1417261))) (node (node (lf 2751537157) (lf 4161200166) (lf 6376054863) (lf 3293521)) (node (lf 33537319477275) (lf 1728707) (lf 136905372803301) (lf 15436374118)) (node (lf 25841275035655) (lf 15906611405) (lf 141303419347121) (lf 126458065109076)) (node (lf 1433647) (lf 52232641470535) (lf 8255299679) (lf 1433647))) (node (node (lf 13892722831) (lf 4094124061) (lf 8302034753247350751392) (lf 3211631)) (node (lf 1269903) (lf 125908377182341) (lf 2056427) (lf 15771959336)) (node (lf 26391030841380) (lf 14966972615) (lf 2056439) (lf 15033262176)) (node (lf 7583703087) (lf 14698569883) (lf 3187075) (lf 7583703087))) (node (node (lf 46732801122323) (lf 139100906021045) (lf 59380406452260) (lf 123154966773776)) (node (lf 15100813457) (lf 5369282628) (lf 139104127590605) (lf 138550545711156)) (node (lf 385069) (lf 7583965201) (lf 141303956054201) (lf 16107044971)) (node (lf 132503030800529) (lf 68725718556701) (lf 3178789) (lf 132503030800529))))) (node (node (node (node (lf 155655) (lf 3557187603) (lf 123709890978005) (lf 3227943)) (node (lf 10182836931262867980292) (lf 139100905906333) (lf 1062977070778040516) (lf 136349106503696)) (node (lf 1351843) (lf 745551) (lf 1957999) (lf 15301640246)) (node (lf 10994736881380318609442) (lf 132505178595473) (lf 1153058409375531192) (lf 16913358972))) (node (node (lf 11074117765) (lf 103916265447573) (lf 9298167940976811344076) (lf 3350935)) (node (lf 1777849) (lf 4161241120) (lf 9076870068535266394278) (lf 138548935098396)) (node (lf 125905692598437) (lf 6241755205) (lf 62129856946225) (lf 1925187)) (node (lf 7315234853) (lf 51132995510293) (lf 68727664771132) (lf 7315234853))) (node (node (lf 11342585993) (lf 136351858458792) (lf 53332690051153) (lf 3211615)) (node (lf 33537319477261) (lf 5167947781) (lf 1117020816129425576) (lf 16912769148)) (node (lf 56628540137479) (lf 6376005711) (lf 8892402629997261095088) (lf 138552693194836)) (node (lf 7449468967) (lf 136904298930389) (lf 8188051518) (lf 7449468967))) (node (node (lf 7674566190327676371080) (lf 4094074909) (lf 1859683) (lf 3252619)) (node (lf 6509830173) (lf 6912860231) (lf 68727060930637) (lf 12080144436)) (node (lf 101716705222823) (lf 8781650092566125265038) (lf 2056403) (lf 126459138850916)) (node (lf 3288670225) (lf 68725718605909) (lf 3326211) (lf 3288670225)))) (node (node (node (lf 13020446852) (lf 92484965266054652776169490) (lf 121510733455517) (lf 3195179)) (node (lf 14295474325) (lf 4228341815) (lf 1062977070777794724) (lf 98966515908636)) (node (lf 1351717) (lf 1679555) (lf 7584211023) (lf 16107044918)) (node (lf 1925293) (lf 132506252353681) (lf 8389615675) (lf 1925293))) (node (node (lf 13221798021) (lf 828761849185206420) (lf 1826911) (lf 3195211)) (node (lf 14564139145) (lf 1597507) (lf 9076870067985174806694) (lf 1335350)) (node (lf 99517413499013) (lf 14027432133) (lf 62129789829168) (lf 16107724912)) (node (lf 15906250925) (lf 50583239688212) (lf 141304224653501) (lf 15906250925))) (node (node (lf 112711552868493) (lf 8254906427) (lf 53332622934048) (lf 3342691)) (node (lf 121508719763613) (lf 55531042086981) (lf 893035) (lf 13087604776)) (node (lf 127005338443943) (lf 5302181903) (lf 1007715) (lf 876630)) (node (lf 16040468655) (lf 136354476007636) (lf 141304224686305) (lf 16040468655))) (node (node (lf 7674638256168252833928) (lf 8389107741) (lf 1876069) (lf 10939924496)) (node (lf 10805813393) (lf 56630687883271) (lf 110016382146554406048989228) (lf 123157382692916)) (node (lf 128104447385737) (lf 62128917192783) (lf 1728691) (lf 136354743648356)) (node (lf 91882494582086001678942224) (lf 68725987057749) (lf 3227925) (lf 91882494582086001678942224)))) (node (node (node (lf 4630585349) (lf 33538661834773) (lf 123709890928797) (lf 3326251)) (node (lf 99516339626117) (lf 516143) (lf 60480052543558) (lf 10469687324)) (node (lf 55528894308389) (lf 1794255) (lf 110620845065368920025317422) (lf 704579)) (node (lf 1532067) (lf 5839167571) (lf 16980598971) (lf 1532067))) (node (node (lf 4765048839) (lf 34088551858214) (lf 6510338135) (lf 3342667)) (node (lf 14698127515) (lf 811075) (lf 136905372803303) (lf 1335382)) (node (lf 8412490009117514285188) (lf 14832738501) (lf 132507192107185) (lf 14227783764)) (node (lf 12684992653) (lf 972894631594852500) (lf 1153060609606779068) (lf 12684992653))) (node (node (lf 918828892453732493) (lf 16845856923) (lf 141302345474209) (lf 3309933)) (node (lf 8117414157133615939732) (lf 125908377247941) (lf 1941739) (lf 125355600674856)) (node (lf 26940786663461) (lf 14027448519) (lf 811059) (lf 16912449622)) (node (lf 1450033) (lf 6376087635) (lf 141304157569248) (lf 1450033))) (node (node (lf 1220629) (lf 68723570745373) (lf 59380406698052) (lf 13087408144)) (node (lf 15100813457) (lf 4765294601) (lf 132507057823917) (lf 15772057652)) (node (lf 8560118005452542083208) (lf 53331750395921) (lf 141303956299993) (lf 131956831289446)) (node (lf 97318390276241) (lf 68725987057693) (lf 3211553) (lf 97318390276241)))) (node (node (node (lf 9463472261) (lf 32988906012692) (lf 139103053717709) (lf 3326257)) (node (lf 1515669) (lf 4228358177) (lf 128108608413863) (lf 10469859356)) (node (lf 88253503491431971867082756) (lf 1679437) (lf 131407143362735) (lf 15301640259)) (node (lf 3288703013) (lf 5839151123) (lf 68727731888189) (lf 3288703013))) (node (node (lf 2751602697) (lf 12416622761) (lf 12913153249393756520526) (lf 3178845)) (node (lf 51129505521691) (lf 1859779) (lf 132506789388457) (lf 1335403)) (node (lf 56628003282983) (lf 15906480269) (lf 141303419314353) (lf 14227955796)) (node (lf 3288719399) (lf 51682885648454) (lf 8255168575) (lf 3288719399))) (node (node (lf 113811198713999) (lf 8389107771) (lf 9445746397716005191840) (lf 3244399)) (node (lf 999903581619568782) (lf 954875284410613892) (lf 1941613) (lf 131952670539816)) (node (lf 22542538801160) (lf 16040714439) (lf 2023651) (lf 15772418144)) (node (lf 3288703017) (lf 1810525) (lf 3195139) (lf 3288703017))) (node (node (lf 29139004465157) (lf 139100906021021) (lf 130307766132933) (lf 125353990062096)) (node (lf 303139) (lf 4698177544) (lf 139104127590573) (lf 1597494)) (node (lf 483373) (lf 62128917192721) (lf 1153058410315186392) (lf 16108052592)) (node (lf 1080961229026328744) (lf 68725718491165) (lf 3227941) (lf 1080961229026328744))))) (node (node (node (node (lf 9518817198302440767492) (lf 3959873587) (lf 139103322218715) (lf 3309863)) (node (lf 10182981046450943836164) (lf 851282596235411612) (lf 1062977070778040484) (lf 138548129792016)) (node (lf 1368227) (lf 876635) (lf 7584211047) (lf 15435874358)) (node (lf 1433773) (lf 132506252353741) (lf 2056315) (lf 136355548954736))) (node (node (lf 13221601413) (lf 103915996881045) (lf 9298167940976811344028) (lf 3227973)) (node (lf 12416458901) (lf 34088887386144) (lf 8781695141208057757862) (lf 11275624488)) (node (lf 99517145063557) (lf 7315497029) (lf 62129856716849) (lf 1597547)) (node (lf 7315365933) (lf 50583239802948) (lf 68726725247036) (lf 7315365933))) (node (node (lf 86321394720901) (lf 4228358203) (lf 53332690051105) (lf 3318163)) (node (lf 51131384602653) (lf 6778691653) (lf 1117024664621465768) (lf 98967321215016)) (node (lf 88858040197222780681601030) (lf 7449747535) (lf 9445818464107209818288) (lf 15033172054)) (node (lf 7449600047) (lf 15101272277) (lf 7382745150) (lf 7449600047))) (node (node (lf 7674638247921714299016) (lf 8389107765) (lf 6913040483) (lf 3187075)) (node (lf 6509830161) (lf 6912925767) (lf 68727060930605) (lf 13087703092)) (node (lf 128104984289447) (lf 1712209) (lf 2056371) (lf 15301697636)) (node (lf 7583703081) (lf 51133398294557) (lf 3350935) (lf 7583703081)))) (node (node (node (lf 1089541) (lf 12550840499) (lf 139103053766813) (lf 3244331)) (node (lf 12147925125) (lf 516155) (lf 1892455) (lf 10469425180)) (node (lf 29140078370853) (lf 1794253) (lf 7584210991) (lf 16643981366)) (node (lf 1433763) (lf 1080987069898670284) (lf 1007707) (lf 1433763))) (node (node (lf 7231862348606289805445) (lf 846776247694688404) (lf 53332690034775) (lf 3244363)) (node (lf 972878685320413320) (lf 565315) (lf 132506789404901) (lf 1335363)) (node (lf 125906229502117) (lf 14832771277) (lf 62129789599792) (lf 16643981379)) (node (lf 12684992677) (lf 121510330671253) (lf 141304224522429) (lf 12684992677))) (node (node (lf 95118293049477) (lf 4501284810151336230938) (lf 53332622835744) (lf 3178861)) (node (lf 121508719730829) (lf 46734412128261) (lf 909419) (lf 116559507521576)) (node (lf 95668787273890) (lf 7449862223) (lf 1007699) (lf 1925206)) (node (lf 16040452263) (lf 1794139) (lf 141303956250849) (lf 16040452263))) (node (node (lf 3422724115) (lf 33538661785629) (lf 59930162520101) (lf 92368640737296)) (node (lf 15100813469) (lf 98531217821735768159698950) (lf 110016824881924623630434348) (lf 125356405981236)) (node (lf 128105521225897) (lf 6510223437) (lf 1126035161941164210) (lf 138553766936676)) (node (lf 97318524493969) (lf 53332555767837) (lf 3326229) (lf 97318524493969)))) (node (node (node (lf 2483200005) (lf 29140480991253) (lf 139103322218701) (lf 3178801)) (node (lf 117108525670533) (lf 4228341815) (lf 60480052543526) (lf 123155772080156)) (node (lf 55528088969221) (lf 1925327) (lf 132507192058063) (lf 1597526)) (node (lf 1925307) (lf 6107603027) (lf 1135045110511911098) (lf 1925307))) (node (node (lf 1122313) (lf 4161200178) (lf 6510338127) (lf 3178833)) (node (lf 119859250954395) (lf 1614019) (lf 132506789404841) (lf 15033720928)) (node (lf 1368103) (lf 15906480325) (lf 141303419363537) (lf 123159530176596)) (node (lf 15906349229) (lf 990909030104334484) (lf 1139548160517701820) (lf 15906349229))) (node (node (lf 918828892453707908) (lf 1548349) (lf 141302345441489) (lf 3342701)) (node (lf 8117414157133615939724) (lf 117111747289221) (lf 1958123) (lf 126455112319016)) (node (lf 26940786663433) (lf 14966989007) (lf 679987) (lf 125359358771296)) (node (lf 3288719401) (lf 4501428942933745877018) (lf 141303889133792) (lf 3288719401))) (node (node (lf 29139004465171) (lf 95509714816837451367415836) (lf 59380406698020) (lf 116557896908816)) (node (lf 10805813393) (lf 5436399625) (lf 139104396091597) (lf 131953475846196)) (node (lf 8560118009301034123400) (lf 7584096337) (lf 136905775325369) (lf 136354877866086)) (node (lf 132503030833321) (lf 68725718556749) (lf 3244321) (lf 132503030833321)))) (node (node (node (lf 10000343173) (lf 29140413874196) (lf 121510330736797) (lf 3227955)) (node (lf 1319049) (lf 4228259873) (lf 127008828350631) (lf 15771861020)) (node (lf 88255274378863047984037892) (lf 5436448837) (lf 1080995317913600174) (lf 15302418532)) (node (lf 4094042157) (lf 14698586323) (lf 68726792364093) (lf 4094042157))) (node (node (lf 9740061023700435124228) (lf 136901614280873) (lf 15101321435) (lf 3277149)) (node (lf 51131384569883) (lf 1613893) (lf 136904835899561) (lf 1925283)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 132506789224625) (lf 15772319828)) (node (lf 4228259887) (lf 6308946002) (lf 7449862207) (lf 4228259887))) (node (node (lf 13892968591) (lf 33539064504349) (lf 9445746397716005126304) (lf 3285391)) (node (lf 1318945) (lf 1026932878448541828) (lf 68727060930661) (lf 136350717116456)) (node (lf 26391030841352) (lf 13893165199) (lf 2023635) (lf 131956428636256)) (node (lf 62125695672361) (lf 53332555817045) (lf 3227907) (lf 62125695672361))) (node (node (lf 46731190509573) (lf 103915996946589) (lf 130307766132901) (lf 126453501706256)) (node (lf 319523) (lf 5369282568) (lf 8855504637150434525356) (lf 14227767350)) (node (lf 876589) (lf 101553901350691461298487312) (lf 1153058410315186360) (lf 16643981419)) (node (lf 1466419) (lf 105180088500219139439820828) (lf 3309861) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8c23c6c2e70779 0x17123c7c095024e 0xe541df47918b12 0x16842a783a68f27) (w 0x137c163847a8f2b 0x1e662a785c48f2f 0x1e6e24c85550471 0x8d23cec2e70785)) (q (w 0x47c0c282990272 0x176c2f085fb0c1e 0x1e7e00385d90bbe 0x1e862b0856b0949) (w 0xb7a3d1c5070b85 0xec41d984f30056 0x1e961cf85930b62 0x17143d3c551046d))) (q (q (w 0x110421f831a8f53 0x1eb62ab83be8f57 0x16c43d7c5650765 0x1ece10082368f63) (w 0x323dac3950751 0x13cc37747b7811e 0x1ce23dcc6f70df6 0x1eee3a0874509e6)) (q (w 0xeca3dec55b0b61 0xe541de47bf8126 0x1f0e334862c8f83 0x1b4a329c65f0ca5) (w 0x1b7a3e2c6cf078e 0x11e23e3c23d0482 0x153c2e047c98aa6 0x1be23e6c3bd0f97)))) (q (q (q (w 0x1f1e3e386c70486 0x1a2a3e7c2930b89 0x1a4a3e8c6a30486 0x8aa3e9c68d0126) (w 0xcf42db47d58ac2 0x1f66100821e8faf 0x1bfa3edc5510b81 0x1d0a3eec6e30126)) (q (w 0x16e23efc6f90126 0x24c37d47e189e6 0x24c3a047e38e8a 0x191c31947e58dee) (w 0x1f9e0c283090c26 0xd361a683510f99 0xd460c285e70c29 0x16d230ac55508f1))) (q (q (w 0x8f437547cd8506 0x23437447e98da2 0xeca3e9c7d30116 0x8f436447eb8842) (w 0x1cc400647ed8dc6 0x90c38747318d86 0x108c27b85b88fdf 0x1fce11f857e8fe3)) (q (w 0x1fd6082810702e9 0x17123fbc4dd0b71 0x155c1d547f98b1e 0x184e30981848ff7) (w 0x1f323fec5070b8d 0x1e641df47ff8836 0x1ad438b800c9003 0x1c4c359800c8e2f))))) (q (q (q (q (w 0x200e149823a8e27 0x169a402c1150441 0x80410e480789be 0x1692405c7011013) (w 0x15142ea480d87ea 0x79c154480f8a06 0x17243a888118526 0x20562c485a49027)) (q (w 0x2ba40bc0df0555 0x2840354819806e 0x206e06f80e70cf2 0x1b8a40ec2410dd1) (w 0xa4c11a481f8482 0x208e08a821a9043 0x1402412c089015d 0x155c10e4827866e))) (q (q (w 0xc243e1865a9053 0x56a416c5151057 0xafc17d482f821a 0x20842a887ce9063) (w 0x19942ef4833886a 0x20de003860f106b 0x121424481b30a01 0x6b40d981789073)) (q (w 0xa040cc483b8a02 0x20fe26e8530907b 0xf741db4841890a 0x20f613d883c9087) (w 0xc2400388350c5d 0x211626e85a2906b 0x11da423c2010435 0x10d41de48498a9a)))) (q (q (q (w 0x213627d84869097 0x662427c2010469 0x11e2428c27d050a 0x179c2f24853822a) (w 0x6b429d88268bcb 0x4a424381790912 0x154c23a453b847e 0x662413c3a70bcf)) (q (w 0x4540ad4855835e 0x21662c485a090af 0xea242dc293109d 0x217e1f7885d8102) (w 0x1c32430c2670439 0x1142431c70509be 0xddc17f486586ee 0x21a6419870c90cf))) (q (q (w 0xaaa435c4e70b45 0x21be2a4886d83aa 0x113a438c5250b45 0xb1c1d6487386fa) (w 0x21de16383a690eb 0x177e2f085df000d 0x198a2f0c4350f81 0xb1c38247c186a2)) (q (w 0x21ee19385a090f3 0x61243ec14d0331 0xde42284837906e 0x183e307818490ff) (w 0xc22440c54d08e9 0x9e40cc462f8c5e 0x49c006427984fe 0x153c2d2427f8462)))))) (q (q (q (q (q (w 0xbea442c3a71107 0x159c1174887858e 0x222e14187cd1113 0x215a443c377110d) (w 0x6bc115488d83ce 0x7fc12b8228911f 0x224e1f788649123 0x8ba44ac04701b1)) (q (w 0x13f4243489783fe 0x226e15f83aa9133 0x208444ec5510b89 0x176c2ec8006913f) (w 0x176e1f783a88bb3 0xe9a450c3ef0899 0x20bc24448a3857e 0x229615c82f0905f))) (q (q (w 0x71c28a828f0f81 0x1d423e0c5c10b8a 0x20f413f48a786ee 0x22a6083814d047e) (w 0x1222455c107029d 0x4c440748ad85b6 0x203e2bf8231001a 0x1692457c2670b45)) (q (w 0x22ce10e88b18aa2 0x1b4245ac2db0771 0x10d422648b7886a 0x90441986ea9173) (w 0xf242c188bb903e 0x22f624e8571026e 0x18c035804b071d 0x4dc45d48bf81ee)))) (q (q (q (w 0x1ba42f086ea9183 0x1bfa461c8bd05c2 0x1aa462c8330bc2 0x37c40948c781e2) (w 0xdc01e867900d6 0x1b443a8870110ce 0x22ac0e485c9118a 0xc5c17081371152)) (q (w 0x1edc178835f06aa 0x224a454c2b9020e 0x20cc388489381ca 0x230c4548755026e) (w 0x22ec2bf48a9917a 0x12742b881371152 0x22ee01c88669153 0x160a032c04100c9))) (q (q (w 0x1f3c38248bd8792 0x232e13286a09193 0x233636488330da1 0x2312434c8690ea1) (w 0x1aa462c2e1026e 0x216c38048cf808a 0x22f409b88c511a3 0x22a424e85710486)) (q (w 0xf44638672918b 0x231e4198867006e 0x22f42be881b1025 0x9c16e48138792) (w 0x19e43a480671082 0x1cd401b803d110e 0x1c0445388671026 0x15c443481e7118e))))) (q (q (q (q (w 0xd5418582b905c2 0x17242a4481386be 0x53c46681c91026 0x12740838137118a) (w 0xbc41aa84a1093e 0x2d406a449f8572 0x204e09b885a8a93 0x127e454849f0e22)) (q (w 0x161240dc1e70555 0x20410e48418486 0x1d41d4486784e6 0x221e26f85a090d3) (w 0x1132453c7cf0e01 0x23161fa88a981ca 0x90c45e48c78d26 0xb8421a83c2919b))) (q (q (w 0x15ba468c13711a2 0x191212ac25504a6 0x192322c3090f86 0x94414447c3808e) (w 0x234e0f582a684a3 0x114246ac2410b05 0x23021bec37d01ce 0x234446148c191a2)) (q (w 0x4dc41986fe9187 0x127446088bd0e6a 0x72440748d18ae2 0x8c4006814f025a) (w 0x233a096c10704fe 0xfb440a414f83f6 0x4b412b88d104ff 0xbc418b830b06aa)))) (q (q (q (w 0x41c46088c30f6e 0x128424e82b90ae2 0x4b624f85990886 0x1f3a178c5531095) (w 0x127e21a849d8b12 0x15f2250c3c90af9 0xf2c46a47b78ae2 0x230615f83b8901f)) (q (w 0x21da461c37b0a61 0x37c15248cf87f6 0x235e1fd85a491a3 0x87c46cc55508ed) (w 0x23761fd87b491b7 0x154c24a48df8102 0x11fc11448e18782 0x16042ad85610b66))) (q (q (w 0x164035447f8b0a 0x239628385c091c7 0x1602473c3fb0751 0x173c2bf48e9878a) (w 0x12a2475c571096a 0x23b62b884b108d6 0x235a477c467092d 0x4d411448f18b12)) (q (w 0x8c20c5c18b041e 0xd7428f48f3821a 0x23de0d880d891eb 0x23e628885130fcd) (w 0x126a47dc5530931 0x23fe28388fd8282 0x8b2480c50711dd 0x240e04780af0042))))))) (q (q (q (q (q (q (w 0x16ca482c54d0929 0x16242e0490789ba 0x1b9c37a87aa9213 0x242e1c084608f57) (w 0x11ea486c4df0b45 0x2441d9490f89be 0x15c425885829223 0x245604582309227)) (q (w 0x245e01e837b0601 0x1d42da85670455 0x24661d383ab07ba 0x4342b3890708f5) (w 0xf02483c2310456 0xafc23c48fb91f6 0x7c01082309237 0x23ce03a88f2803f))) (q (q (w 0x1cea48ec4f30b65 0xf0248fc7410a0e 0x24c1da492185ce 0x24962b582289247) (w 0x118a493c56b0459 0x179400349298662 0x24ae01e83008bcb 0x8b2496c2e70935)) (q (w 0x141c297492f8262 0x223c116493186f6 0x24ce283852c911f 0x24d60f381e50d05) (w 0x36249bc455015d 0x119c24c4939804a 0x141c496493b85ce 0x24fe20983b2927b)))) (q (q (q (w 0xed24a0c08111cd 0x24405789438046 0x16242e149458abe 0x1c44136868e928f) (w 0x1de4136869a9293 0x16c42b1848a9297 0x253e163876e929b 0x41401281b10269)) (q (w 0x165e26d859692a3 0xb721d0c2bb0741 0xadc16f42dd856e 0x546083815085bf) (w 0x13fa28fc4d70a3d 0x135428044ff89aa 0x140e26a85028a03 0x4ca09ac1050269))) (q (q (w 0x94c1084133820a 0x94e26b88f48423 0x13ba278c4cd09e1 0x133427644ef899a) (w 0x51e07f814689db 0x5220a5c0ff0295 0x404106414981fe 0xb4e15782d2841b)) (q (w 0x472177c2b105dd 0x133c28a411d81fa 0x11a626884688a2b 0x48208fc0fd023d) (w 0x3dc3e1412181fa 0x20ee26a883a8f87 0x1e920c5c1950315 0x10ec1a647a58632))))) (q (q (q (q (w 0x23d626788f8869b 0x1a07ec0fd0f3d 0x177400345e38bc6 0x17763058184800f) (w 0x612305c60d0309 0x187c10641858c22 0x836310820c8c1b 0xc22308c62b0611)) (q (w 0x18c4184461f8c5a 0x18ae31983088c43 0x11a2184c6350611 0x1934234462d8c92) (w 0x11a632584688c63 0x1772319c6670cb1 0x199c30845dd8cce 0x18d633486508c23))) (q (q (w 0x182a003c669000d 0x19a430f460b8cd2 0x17b633285ec8c3f 0x18122fec6650bf9) (w 0x199431346058cca 0x1836332860c8c4f 0x612316c6650c59 0x197c31041858cbe)) (q (w 0x18ee323863a8c43 0x178a320c6470c81 0x191c31545e38c8e 0x180631286008c57) (w 0x18222f8c6250be1 0x18942f746098c4a 0x17e631285f88bdf 0x3230ec6250c39)))) (q (q (q (w 0xc4c00646258e52 0xaee15d800c8627 0x3215bc2b70019 0xab400646478e4e) (w 0xae615c800c855b 0x3215ec2bd0019 0xc64006430d861a 0x1926366800c8633)) (q (w 0x32325c71f0019 0x1cb4006464d8e66 0x196637e800c8ca3 0x3232fc7230019) (w 0x1b9c00646658e36 0x19a633a800c8ccf 0xc6a006c6910019 0x2c18d46758d62))) (q (q (w 0xc6e35f86748017 0x842312c6bf0c49 0x1af432342118212 0xab635782ac8c8f) (w 0x18c215ec10b0579 0x40c23446318206 0x40e081862c88d3 0x192a316c6a70c91)) (q (w 0x1b1432646498d72 0x193636086508c97 0x197a328c6ad0cb1 0x1adc33246598d76) (w 0x199635486668cbf 0x32333c66d0cd1 0xc3c3d2400d8d12 0x14ee25f853a8cd3)))))) (q (q (q (q (q (w 0x236a336c555043d 0x13742454675822a 0xed41ee85690b4e 0x45423d46918772) (w 0x45430a821a8d63 0x99413386a48c2b 0x81410188368d9b 0x88410e81130dcf)) (q (w 0x223c01081348dfb 0x2c398471b845a 0x994155471f8f02 0x1c9e46c821a8e47) (w 0x121c10784f50515 0x4a44938231045a 0x6dc2da4729897a 0xcdc2b2872d89fe))) (q (q (w 0x1ec41d983b90e67 0x24431647818826 0x7ac26f88c28f3f 0x68419387e68f4b) (w 0x236623b8479099a 0x177a46dc2e70de1 0xefc1e1839d05d2 0x1bdc28386f091f3)) (q (w 0x25560f582a892a7 0x1a324abc1270459 0x16c24acc26704da 0xadc1dc472d8e5a) (w 0x25761ee844c92b7 0x208a4afc2bf076d 0x1f3a4b0c90d0aa2 0x74403149638b22)))) (q (q (q (w 0xa411441cb8396 0x3620c5c18b041e 0x20d20e8c23112a2 0x11e241ac399072e) (w 0x1d42a98231021a 0x13fa4b2c3ad074e 0x8a419d89678366 0x156c2b085b30b6a)) (q (w 0x25ae3fd821c92d3 0x20de09e8143106d 0x8ac01481b30269 0x16e42da85670452) (w 0x83c0c5822a92db 0x141c0a084968317 0x10c43fc496f88ce 0xdb41b983088ff3))) (q (q (w 0x25c60a088ee86e7 0x25ce26684cf0a59 0x25d6315865509e1 0x11324bbc209046d) (w 0xf743fb49798862 0x25f619d84fe92f7 0x16d24bfc557046d 0x16c03449818b2a)) (q (w 0x9dc0c286229307 0x9de1f18978830b 0x8bc311c02d05bd 0xcdc3114979866e) (w 0x261e0a08498930b 0x10844c4c0990765 0x263604d83b29317 0x263e23385070929))))) (q (q (q (q (w 0x8e24c8c5510469 0xf741d44993827e 0x1d442149958b6e 0x134c2d187829087) (w 0x16244864997899a 0x266e03a83b29333 0xce44cec02705bd 0x267e04c80d9076e)) (q (w 0x16924d0c4d30b41 0x7042e149a38b1a 0xabc1d349a5837e 0x133c2e149a78566) (w 0x193c27749a989a6 0x68419189ab8c22 0x13344d549ad899a 0x26924d7c1a11357))) (q (q (w 0x26460df81bd1322 0x18da4d8c01908f5 0x55411a46378c22 0x26d60d084ee9367) (w 0x11da44bc10d112d 0x73c41e49b789a2 0x170a4dcc10709ae 0x12624ddc5910a2a)) (q (w 0x6fc11a49bd8aaa 0x268626689a0937f 0x209a4e0c19f0b4d 0x268a4e1c4e9059a) (w 0x22042d049a384ba 0x23ba4e2c4e9063e 0x11da4e3c1c1037a 0xb3441a49c988ce)))) (q (q (q (w 0x272e4d383a9075a 0x26c24e6c46708e9 0xca423d49b1822e 0x159c2da49cf864a) (w 0xca44d749d1845e 0x26d41a8865693a7 0x133c2e049b5899a 0x16442e249d589a6)) (q (w 0x11d24ecc28f13af 0x95c15249db8652 0x277e26e85b093bb 0x17024f0c4eb08f5) (w 0x278e21b844f068e 0x168a4dbc4cd136d 0xa924f2c4eb033e 0x11bc2ac49e7851e))) (q (q (w 0x22042d149e98b36 0x27b601682b693d7 0x2126275884913c9 0x19224f2c01702b9) (w 0x6844e049ef8016 0x27b608289ec9383 0x209a4f8c10d08f5 0x14524f9c31f0646)) (q (w 0x7e42a349f58cba 0x27e621b85c493ef 0x27ee26684d108e9 0x27da4fec5910b85) (w 0x108434349f78a0a 0xc8c3ca49ff8cd6 0x198c28a4795863e 0x280e2c585a49403)))))))) (q (q (q (q (q (q (q (w 0x184a4f3c25d13cd 0xaa2502c1d703ba 0x2c38b4a07852a 0x27643f34a098e9e) (w 0x28361cb83a69417 0xb7a507c46708f1 0x28461d983b5066a 0x12aa509c5950b65)) (q (w 0x4444f04a158a32 0x4ee09d815e93c3 0x169250bc00b05bd 0x18aa50cc3f504da) (w 0x261a50dc4370862 0xd541c7498788ce 0xdd61ba8450943b 0x8a250fc379089d))) (q (q (w 0x1c42510c109020a 0x95c4424a2387da 0x137c4134a2592ca 0x162c2d0482787da) (w 0x1ea614987a8944f 0x12a425181cf1155 0x28ae0a0815a9453 0x1a2516c04b01b1)) (q (w 0x8aa517c1f300b2 0x8ba518c09904f2 0x8ba519c9510ada 0x13a423a43af875e) (w 0xcdc16f4a358586 0x28e60a28238946f 0x28ee1a383430929 0x28f6035801d00d1)))) (q (q (q (w 0x109a51fc1a50239 0x15a213c42b061e 0x10ae034806b003a 0x8aa450c0e51141) (w 0x172c2c04a418116 0x291626f852c9487 0x16c2523c4130771 0xb1c5124a4989e6)) (q (w 0x292e16382fc944b 0x11d2526c0231245 0xddc2274a4f89ba 0x294e02080ae94a3) (w 0x142628482e50929 0x295601684810269 0x4d252bc9270911 0x296e1168a59911e))) (q (q (w 0xd2c28785910fcd 0x29761de85c70b8a 0x13d627a812f090d 0x129252fc5710afd) (w 0x121a096c4a3025a 0xb9c2f04a6188d6 0x298e25d857e8bc3 0x1212532c3950f19)) (q (w 0x18a533c4b108d6 0x29a645580590392 0x4b2531c5c914c5 0x29ae2b884b108d6) (w 0x29b62b884b10afd 0x298a1a6c34d06a5 0x29521a9c4f30f7a 0xb1c23c47bd911e))))) (q (q (q (q (w 0x16e2537c467111f 0x179c1d54a718826 0x9ac4e082aa8bcf 0xf441ea83a894e7) (w 0x2586133896094eb 0xa2a53bc5890ab1 0x10c4124a79836e 0x269e1f689a6904b)) (q (w 0xedc53dc9ed0461 0x29fe072886494fb 0x170a540c0f308b9 0x8042ac487190e2) (w 0x2a162828a6a9507 0x2a1e1fd826d1029 0x1efa544c4351141 0xa4c1524a8b878e))) (q (q (w 0x994547c0e5151b 0x2a4e12b8a8c9523 0x2a5615982b10781 0xe3422f4a978e2a) (w 0xac44254a998b9a 0x4a41184a9b8566 0x7cc0314a9d847a 0x2a860b184a4953f)) (q (w 0x204551c2650439 0x4ca553c201154b 0x120c1db4aa98366 0x2ab621085b69557) (w 0xa8a557c2650549 0x9041154ab18526 0x2ad61e2893e9567 0x2ade1d983350769)))) (q (q (q (w 0xaa255cc2670549 0x12d42be4abb83ca 0xa4c2e14abd8ae2 0x2b0625887b6957f) (w 0xee2561c2930f45 0x13cc2434ac58822 0x213416e8488958f 0x2b2e07c845c9593)) (q (w 0x804566c293046d 0x2b462c48ac2959f 0x1162111c223090d 0x11f42be44598882) (w 0x2b4e3d88a470abe 0x171a419c1411065 0x1d43484ad58526 0x2b5e10d821d021a))) (q (q (w 0x1faa551c2011545 0x15942da4ad9811a 0x24a649485b895b7 0x118a56ec1290459) (w 0x3841554adf81e6 0x284e2798a1295c3 0x1222571c1b90a01 0x15942d84ae588d6)) (q (w 0xcb419883b115cf 0x2bae079845a95d3 0x21aa576c0f308c1 0xdec297486b84d6) (w 0x9042c04aef83d6 0x2bce0db850095e3 0x14ba57ac4b90b05 0x99c2d34af783ce)))))) (q (q (q (q (q (w 0xacc15883bc95f3 0x2bf6121858295f7 0x2bfe2b085770455 0x2c061c5804b00d9) (w 0x2022581c2830fc1 0x146c2a14b0580ea 0x2c260728722960f 0x2052585c0e50549)) (q (w 0x2aa42424b0d84e6 0x16da554c5690912 0x17343f0483f907e 0x2c461e48580961f) (w 0x277e23a83dd13bd 0xec2589c5c90afd 0x24c1164b158826 0x2c6625a8b12962f))) (q (q (w 0x1c4a58dc1b10265 0x1c4a58ec73f0016 0x2243894b1f811e 0x4a410782289643) (w 0x14640f885429647 0x5da592c5b910a2 0xf02593c14d03e2 0x22942534b29872a)) (q (w 0xca41e883089657 0xa5c14c87e6965b 0x2cc61e2857c965f 0x6bc599c02d0265) (w 0x2cde2438b35890a 0x13cc3f085b10ac6 0x20c2f24b398b92 0xfb44424b3b80f6)))) (q (q (q (w 0x1df4005864c910b 0x9400e8170967b 0x1b9e373821c803b 0x20362c482731019) (w 0x178c2fe8993023d 0x169a2fec6130c1e 0x2cfe138821b034a 0xa260c381910511)) (q (w 0x2d0611c80350781 0x200614984351001 0x1aaa5a1c4350f25 0x3fe08080ff0472) (w 0x248a080c3951241 0xf7440a46ab8792 0x2d1e04d8956968b 0xeda5a4c26d0549))) (q (q (w 0x3ec035491b9236 0x1f2c1df4b4b871a 0x2d3e2b6822c969b 0x14ba5a8c32705f5) (w 0xcdc16e4b5386ee 0x2d5e2b8880e96ab 0x2d6645e8561162d 0x2d6e2c484350b81)) (q (w 0x2d761bc83f508a1 0x168a5afc3ed0f69 0x53450a4b6189da 0x129c1aa8b2a942b) (w 0x2d961ae88a496c7 0x12d445e4b67894a 0xf2c2c24b698ae2 0x2db612b87f696d7))))) (q (q (q (q (w 0x2dbe286843b1699 0x2dc619e81b909fd 0x23025b9c565076d 0x7bc47148c180ea) (w 0x104c56d893e96eb 0xd5c2314adb878e 0x2de6190840296ef 0x278c1a1854f1095)) (q (w 0x2dee190853093c7 0x99c13f4b7d8652 0x2dfe02180ae84ff 0xb724bdc25712f5) (w 0x105c4944b81805a 0x3ec1c684609253 0x2e1601b83009707 0x84405a85970add))) (q (q (w 0xad4234421184aa 0x40e15a810288d3 0x2b8a2b7c2b50c61 0x24c58f4597867a) (w 0x4b62b8812c8c63 0xd4a197c32f15d1 0x12dc59343538b92 0x2ba62668b2c95c7)) (q (w 0x285258fc24116b1 0x102c3344a15896e 0x14a629489ac8cd3 0x256a4d6c3f71385) (w 0x13344ba495b8126 0x21260ce884892eb 0x12aa4e1c4b71649 0x27ca253c4a70aba)))) (q (q (q (w 0x12ec59c44ab8642 0x271619089c493e7 0x1e323cac3f70f29 0x4543ec4b25886a) (w 0xf7c1f58308964f 0x2ce62338852965b 0x2aaa581c41b1605 0x16d42dc89d10aca)) (q (w 0x26414184211557 0x15944c283b696b3 0xa0c3e689d10b72 0x1ac24c2c4210132) (w 0x25ee30a887712f6 0x16e45b8cb7101b1 0x2e260a0885a970f 0x21da5c5c11b043d))) (q (q (w 0x7e42a54b8d872a 0x50411c4b8f89f2 0x254407780d89723 0x164c20787cc9727) (w 0x1f362608b12881f 0xbfa5cac3370b71 0x1ef458b4b9786ce 0x16042af85611246)) (q (w 0x16061e482410126 0x121c3dec3351701 0x13cc1a984851733 0xeac59d8b2c9737) (w 0x8d25cec0ff10ee 0xb7a5cfc2470492 0xaea5d0c02d0902 0x12525d1c56d1206))))))) (q (q (q (q (q (q (w 0x2e9e2338ba585ce 0xef417d839312bd 0x27be3b489ee9753 0x2eae27c82810b71) (w 0x29025d6c031028d 0x82411c4a41847a 0xfdc43d83a6975f 0x17642f580849763)) (q (w 0x6740904bb381fe 0x294e0478a52976b 0x29660498a59162d 0x2ede340800b0ccd) (w 0x16da5bbcb7708b9 0x7142974bb98836 0x6844ba4bbb837a 0x16925dec52b0a5e))) (q (q (w 0x138c3f34bbf84d6 0x3fc23c8477064e 0x163c21c85c09783 0x1e9e3d385c29787) (w 0x3fc21c843b0fcd 0xe241c1800a978b 0x113c190844c978f 0x1f0607f87c09793)) (q (w 0x1bf247ac0ff11e9 0x3fc41b46fd81fe 0x236607f88d8906f 0x1a2ecc0ff0bb1) (w 0x3fc41a400781fe 0x179607f85e4906b 0x178a2efc0ff0bbd 0x3fc30945e381fe)))) (q (q (q (w 0xd4607f83508c27 0x1772307c0ff0c1d 0x3fc30545dd81fe 0x23e607f88f88c17) (w 0x282a4e5c0ff1395 0x3fc3f34a0b81fe 0x281607f8a048fcf 0x26d20c2c0ff0309)) (q (w 0x3fc52e49b581fe 0x2cbe07f8b2e94bb 0x2cea373c0ff0dcd 0x3fc2fe4b3b81fe) (w 0x17f6133881481ff 0x1d025e5c3c90ea5 0x181c0a44bcd8792 0x188431f4bcf8bc6))) (q (q (w 0x184a5bccb7917a3 0x177c32e4bd38bc6 0xd2c174865d8a2a 0x1cd25eac78d1096) (w 0x1b425ebc5731796 0x17fa5ecc749022a 0x51a5edc11f0bc6 0x11320a3c60f0c0a)) (q (w 0x197a5eec42f07be 0xc225efc75d0016 0xa345024be18bca 0xbea5f1c2a50556) (w 0x2e525f2c36905c6 0x45410f4b95866a 0x6e40db80d897cf 0x21f6083887c836f))))) (q (q (q (q (w 0x18f41ff4be9894e 0x5c5ed4beb8c22 0x14aa5edc21b043a 0x2fb628685c1068a) (w 0xb1c1d5821908f5 0x10ec17183bc97df 0x61c0c8828697e3 0x2fd608c821a97e7)) (q (w 0x2fde219842f0c5d 0x22ca5fcc1c10a29 0x2f825fdc3fb0102 0x16243d14bfd8582) (w 0x135426d85b297ff 0x12145c084869803 0xc4626c84d50622 0x8ac53d856d1245))) (q (q (w 0x5ac5504a7b8126 0x1e12550c4d909ae 0x5044274c039802 0x301e2838a44980b) (w 0x57a604c4e70fcd 0x104c39f4c0b8282 0x303e17084a6981b 0x30463c28aad0d3d)) (q (w 0x1212609c10d090d 0x634599c4871666 0x189260ac4d909aa 0x95c1174c17811e) (w 0xc5c4524c198546 0x307645584a49837 0x64c26b88ab094d 0x99c6014c1b9836)))) (q (q (q (w 0xfe43174c0384ae 0x132c2ef8bb307ce 0x8245664c1f8e4a 0x25ec13387849843) (w 0xb8c6108c1f0c2a 0xe5459483ab074e 0x1d3c01d8039058e 0x12bc3b4870b0a7a)) (q (w 0x64c0c681fd1836 0x1d460c497b8db6 0x20d42b083ab0526 0xd0c25584ad0dea) (w 0x4fc0868117022a 0x58417e8301026e 0x132c26b897b02be 0x1c2c0ea872509b2))) (q (q (w 0x12bc3b482c70db6 0x64c0c681fd1836 0xb84594874e906b 0x7545584835906a) (w 0x105422f497b8e16 0x1d7421a874e9653 0x10b406f8b291833 0x1a7c14987910552)) (q (w 0x95c600878504da 0x1c2c41a873f12f6 0x7f460d853d0a7e 0x7f60ea8193031a) (w 0x1e1229fc2930551 0x14c41ee84df0b62 0x1df41bb85d70896 0x12e425984b70ed2)))))) (q (q (q (q (q (w 0x7f40ea84d509b6 0x2caa41acc190eba 0x136426b8835062e 0x20d409b889e906b) (w 0x20d63858c190526 0x58c55888911041 0x7f40ea813702ca 0x136418b84d71656)) (q (w 0x1e145dc869e82c7 0x95c0b2c26704ca 0x75426a84db0546 0xa4c41a81630dea) (w 0x8c404782b882c7 0x2a8425687b30dea 0x59c26c86bf09ae 0x58c151825702de))) (q (q (w 0x59e14981d503fa 0x158411481650de9 0xa8c12b816702d6 0x135426d816302de) (w 0xa4c41a81fd03aa 0x15345d241638e16 0x23820b2c5070f46 0x58c3b9850705ce)) (q (w 0x1e141ca899482cf 0x1d4049826d0e7e 0x8f4520822b0d3e 0x5ae12b84d509b6) (w 0x95c13282671821 0x1c2a0b7c4d509b6 0x121c086821b0402 0xc420fec4d909aa)))) (q (q (q (w 0x18420fec1fd02de 0x10043be863d0a12 0x1c9426584430b9a 0x142c5a943118f0a) (w 0x1c9426587e71356 0x14260b1877303aa 0x14241728a3b05f5 0x1dcc23383110eba)) (q (w 0xf742dc832902c6 0x8641d583ad072e 0x119c26a847908ea 0x99412b81630ee6) (w 0x99c3c2825904c6 0x1cfc163816f0e7e 0x5be0fe876902de 0x5bc15182930e15))) (q (q (w 0x7fc11b416f83aa 0x25ec385816b03fb 0xa4c0b786f50e9e 0x69c23b416b8e16) (w 0x99c151416f8346 0xc462838b5285cb 0xa2a284c7990f19 0x8a6114822d0116)) (q (w 0x248438585571721 0x1b6c0b187730e9e 0x1e6a0b5c16b0517 0x9ac3f3450b8282) (w 0x20d621a879c8f37 0x1682176c2ed11f5 0x8d2448c58b07ca 0xaa247dc141137a))))) (q (q (q (q (w 0x95c558499581be 0x2a860a08802937b 0x28d43858bc50939 0x5bc2d9878504ba) (w 0x2e9c289897b04ae 0x14f425e876908ce 0x1c9426a84cb09b6 0xa2c3a781630ee6)) (q (w 0x59c3be416382d6 0x198a0b1c74f02c6 0x15c460e416786a2 0x1dcc096875c82d7) (w 0x1bd41438c050836 0x63412182410db6 0xa4c26c819709ae 0x136c3c28c010b62))) (q (q (w 0x27220c6c70b09aa 0x135c0b54197822a 0x65a0b5c4d90326 0x1bd460a876909be) (w 0x5ac3b982410db6 0x150c3be818d0486 0x5ae26a84d702c6 0x1dca0c6c5890b45)) (q (w 0x1d3c0968395164a 0xf2c1e4875d0e7e 0x5ac2c284d709b2 0xa2e049822a82d7) (w 0x1dcc2838ad50e15 0x1df426c84d7025a 0x1d743a784350b92 0x294229ec16b0b96)))) (q (q (q (w 0x12743854543886a 0x1d3c21a853d0f0a 0x1dcc568870a92f7 0x1d742e7877d0ae2) (w 0x14f43c2816b12f6 0x304613389989653 0xf2c59488d50dea 0x25ec3ae85cf0efa)) (q (w 0x5ae0b5853d0f0a 0x5ac3b48afd1829 0x1d741e58b2911aa 0x434110416b92f6) (w 0x25ee1bb844a8a7b 0xddc57ec4350895 0x30562838ba69653 0x1da425c87730e9e))) (q (q (w 0x5ac260877d097e 0x306e16384749833 0xec41da808d0851 0x209e16388268853) (w 0x24ea60ccc190db5 0x261c3854c1f8282 0x1dcc60c874f05ce 0x5ac25d8769096a)) (q (w 0x1dca610c77d130f 0x13843f343118622 0x22ac2564c2389c6 0xc5c0c984d7114a) (w 0xf745c6419389b2 0x30640a98192862f 0x54c0b584c30ae2 0x64e61085211832))))))))) (q (q (q (q (q (q (q (q (w 0x5ac0c984b10621 0x64e6108c1903ce 0x2bc5d18a4d0c49 0x1892188c6bf0126) (w 0xb1c48b868114a6 0x3cc3b483110e7e 0x290c3c289610dea 0x64c3ae87690796)) (q (w 0x14c20c9cc191842 0x25bc385431186e2 0x306461085710ee6 0x1c2a0c9c1930ed2) (w 0x1d3c3b982e711fe 0x64c2588c191842 0x504496419382d6 0x1afe0f382a289b3))) (q (q (w 0xa4c60189870efa 0x90438586db0dea 0x5ac0c985790486 0x64e16383aa82d7) (w 0x28923b4c3e10895 0x28fc23a477387da 0x14442e048ff88f2 0xf94506492d886e)) (q (w 0x10e41de4987858e 0x193a506c2e70736 0x18dc1bf4a258bba 0x45c16884788c6f) (w 0x136c1418bb8947f 0x148c4a34a4d89aa 0x183c09f85de9747 0x30660f385309807)))) (q (q (q (w 0xa8a610c3710fcd 0x113a612c26b03c6 0xc7c3f34c2786e6 0x30ae0ed87e69853) (w 0x81c616c60b0c05 0xc842954c2f8292 0x522295c4e50b42 0xa3c3094c2d985a)) (q (w 0x24143d14c31852a 0x1a0407082a4920b 0x151c600838d04ae 0x3032340c77d0b9a) (w 0x30406385b70f6a 0x136c15482a304ae 0x7fc4ab44db89aa 0x8f411b8c170c4a))) (q (q (w 0x1a7c26d81e70db6 0x1c2c1498785149a 0x58c26a84d70d02 0x1c2c1498a4d0d3e) (w 0x168226ac74f0f0a 0x9745e284e516f6 0x21ac39284cb0546 0x135e2c485c30a1e)) (q (w 0x11741fb83c70e7d 0x168412e83dd178a 0x174426b85250b46 0x132c290886b0a1e) (w 0x16242e185990e4a 0x8ea0b5c42d02d6 0xe545d844cb838a 0x4fc007865c89af))))) (q (q (q (q (w 0x8ec31282090272 0xd3c3928aa1046e 0x3cc0b585890b86 0x13543858293093a) (w 0x10c093817082d7 0x8f411d8625026e 0xa4c0b1816b0db6 0x2ba0b1c74f0e16)) (q (w 0x2b3c385416b8046 0x58e3ae81630dea 0xa8c0b0810f1861 0xee226ac1e5007a) (w 0x25c45a44db8046 0x197617388fa8c4b 0x1c2a340c19d0435 0x58e0b184350f52))) (q (q (w 0x1c8a34fc2c70c29 0x153424b46db83ca 0x1bd60728450892f 0x56a385c3ed10ed) (w 0xfc41ba4725912e 0x5160a282ec86eb 0x213c176c1550435 0xeb239fc2010546)) (q (w 0x69c298475d8592 0x1e1616389648efb 0x1f2643b82c70f91 0x11e244bc0e71575) (w 0x21dc43a85530432 0x58e0b1874e91f7 0x1d3e1a783450a5d 0x255e15582691861)))) (q (q (q (w 0x14b425584e31789 0xa3c14a85bf0a5e 0x45c0b04a4d92e6 0x3041514b7b8022) (w 0x9b446b4c018552 0x30362e687fe91af 0x276e16689db074d 0x222e2e6841b1115)) (q (w 0x100260bc34b1211 0x1002619c6210c7e 0xe540c94c35860a 0x10ec5fc89fc986f) (w 0x15342e14c399862 0x198c1848bf913b6 0x15544ed861e9877 0x164428a824f0cb6))) (q (q (w 0x17c41a880b113fa 0xf9450140b19876 0x276e25584508be3 0xe9a501c4eb0b45) (w 0x92c1064c3b859a 0x5840de814a8497 0xd40ae4c3d82ba 0x310631e8400987f)) (q (w 0x5f6090817d0419 0x310e2db85870b81 0x2d82622c5cd1605 0x1f9c3278b618b1a) (w 0x168a623c3e50c22 0x5ec0a5458d8b1a 0x30f45da812102be 0x18446238c40976b)))))) (q (q (q (q (q (w 0x2d8612e8b609883 0x31262c884930b85 0x178c30185ff1769 0xb041844c4b800e) (w 0xa4c3d384cf189b 0xf041a48a950872 0x68c0b04a95872a 0x133426988ae989f)) (q (w 0x255e4ab82a898a3 0x135c1844c53940a 0x315621c843b0b12 0x315e13181190441) (w 0x184a501c26b1405 0x4840ad4c59840e 0x1f9c12e8c408243 0x9742c64c4187ca))) (q (q (w 0x18d45b0860a98b7 0x31041758c3d0c06 0x5740de81dd03ce 0xc9400a801b02c2) (w 0xb241718be0837b 0x2d860f389728c6b 0x4f6175813d0fcd 0x16e44e884dd13e1)) (q (w 0xf9c1fc8be093e3 0x444f24c4180fe 0x4400b816093cb 0x134c268855898bb) (w 0x43c131822098bf 0x641638c4a98c3 0x8840d384ee9897 0x171a631c1150cea)))) (q (q (q (w 0xb9c61e4c658a1e 0x43c07e4c6785ea 0x13f424540fd8402 0x3f608a80fc98d3) (w 0x31ae2c882470b89 0x100431e82e30c21 0x18ac2344c6d864a 0x1564637c2e305ce)) (q (w 0xc94636859d18e3 0x31ce23485588b3b 0x31d64cb82670f05 0x18ba278c32909e1) (w 0x312a63bc3f707ca 0x30d2625c2e705ea 0x18240a54c358606 0x31e617182e70612))) (q (q (w 0x31ee0ad81390c1d 0x31f604181130fb1 0x98c12c8a0518f5 0xe9a63dc2010436) (w 0xa443074c4d989a 0x7942ac82a3049a 0x2f8c5c880e908d2 0x317c63d8267021e)) (q (w 0x2812126c5f70402 0x14f44a6460f8406 0x2c3c2e6853d84ae 0x14f43f04c7f89e6) (w 0x106c34e453d89e6 0xba431a4c818eb6 0x190461a46358582 0x26ac13286550866))))) (q (q (q (q (w 0x318411089cf09de 0xe541d4867514ea 0xcc61f44ef822a 0x183c1514c358782) (w 0x18fc2008265154a 0x183e31586211862 0x1d9c3bd8c7f0f05 0xafc192860f0eb6)) (q (w 0xea41d58c6107ba 0x86426a837e8c43 0x18d401c8c3505fe 0x18ac30f8b3b0c72) (w 0x135603d83950612 0xa8c15281e501d1 0x18e608782191862 0x135654b82c109a9))) (q (q (w 0xe045248593176d 0x3cc54c845f0cfa 0x1e4c216892b0b9a 0x1c0c1ca83a707ba) (w 0xe9c619831d0642 0x1884040870909aa 0x1e4c21a84390876 0x1c443868395152e)) (q (w 0xc244e78c3a89ab 0x30d4041807b0bca 0x135408a84ef136e 0x2a5c1ca84390876) (w 0x111430744d58f26 0x318419289750a62 0x2d841d483ab14ea 0x14c2277c1e70e9e)))) (q (q (q (w 0x2df4619460f864e 0x2c6e0128b1a8c43 0x18863a783d10c41 0xdce1b9860f0611) (w 0x1124298832712e9 0x30d408782190556 0x1d3c5b083731676 0x10bc1ca84ef03ce)) (q (w 0xaac10c8c3486e7 0xe9c59684471676 0x79c3a78b6106e6 0xa8a1b9c39509de) (w 0x16fc193897504c6 0x79c3a78af70a62 0x2cec31c8c348893 0xc7c184862b0bf2))) (q (q (w 0x18841d384390892 0x1d3c277808106e6 0x2a5c1ca81e716c2 0xbfa1b9c4d50f26) (w 0x9bc11044498072 0x8142f2426f821e 0x19d410f82d115d2 0x135608a83a90756)) (q (w 0x1354277c3490781 0x100226aca97072a 0xe9c4e783d117ee 0x2cec2ef8643058e) (w 0x1354040808300f6 0xdcc08a89b7186a 0xdce3c98a97072a 0x3f2200cc6d0781))))))) (q (q (q (q (q (q (w 0x31f412f80bf00e6 0x80410e8b4118be 0x1ce3ec83950752 0x29d403984350801) (w 0x80462f83a90756 0x18e463d4073872a 0x177c2f1808118be 0x1cc03d85d90be6)) (q (w 0x2a5c1ca82011682 0x16fc24d40bf98fa 0x1e4a12fc141180a 0xe9a05fc373017e) (w 0x2cec2198b2d0582 0x1ec2ef8c5f17ee 0x8045a08c7d00e6 0x1e4c54b80bf072a))) (q (q (w 0x1d3c276407386e6 0x75c32780bf8612 0x318437e85d90bca 0x87410282210226) (w 0xe4502813a86e7 0x4ee277862b0fce 0x154410185a306e6 0x99c630821d132e)) (q (w 0xea453a83f70b32 0xf021b9c395152e 0x30d4003860318ce 0x1ec0418395042e) (w 0x13bc63b4401952e 0x20c1ca8c350bbe 0x265c307ca9700f6 0x85c10a8401074e)))) (q (q (q (w 0x8561b983950b32 0x2cfc2d38327017d 0x99c4d18a050be2 0x2fe32b839518be) (w 0x20c54b8b3b0bc6 0xdcc1d2821500f6 0x169c193813a8803 0x8641ca89a30be2)) (q (w 0xe942008c35021e 0xdcc1ca821518be 0x4ee54b879300e6 0xe5459d84ef0611) (w 0xe417e4401952e 0x79c623463985d2 0xa8a321c3f703ae 0x18ac32186fd9862))) (q (q (w 0x2a5c21d83f707a2 0x43c10c839518be 0x317c09d83a70c1e 0x1cc3c98373042a) (w 0x183c43b413b872a 0x4544db8c3509aa 0x1cc3c983950276 0xfb42ce83c08277)) (q (w 0xea41d58a75043a 0xe541008c5f1282 0x25041f6824c842b 0x85403d85df0bc6) (w 0x2a5c1ca82011682 0x2fc1d3421998fa 0x1ec59d85e30432 0x1cc3c98a97042a))))) (q (q (q (q (w 0xe541008b4118fa 0x6fc42740bf8276 0x178c309813910ae 0x86c03d826104e2) (w 0x2d0405f81150fb2 0x4ec1008c7d18be 0x1ce54b839500e6 0xf0449082f51769)) (q (w 0x30f462483c0817f 0x57454b862b0c0e 0x6c00a820d0496 0x17fc30380bf0006) (w 0xc9453a8a970c56 0x13bc1ca83a90756 0x17fc0be4003872a 0xd241a284488277))) (q (q (w 0x461a813b0c56 0x29d41928003000a 0x2a5c1ca83a90756 0x1dea001c0730f26) (w 0x1c24001413b96c2 0x165408288548007 0x16e42d8894d17e6 0x5f60b186ef0f72)) (q (w 0x2534106c1310ca1 0xafc1ee870d09e6 0xafc1ee817d0e0a 0x173437b417d8172) (w 0x3844ab42158dda 0x92e2e6870c8433 0x30ca10cc1e50431 0x5f654b832502fa)))) (q (q (q (w 0x5f4125c24b0e05 0x5f63c9843b00e6 0x9362dd850718e5 0xbe44ba81a502c1) (w 0x79c1268af70a5a 0x1c42126cc5f0c56 0x2a5c21d824d02fa 0x1e4c53a800318be)) (q (w 0xe541d483ab064a 0x5f617483c08007 0xe3c984350005 0x93606480c30555) (w 0xbd62ff8607017d 0x2a5c1ca8c4b0781 0x5f431582f486e7 0x2a5c1ca80190582))) (q (q (w 0x1126495867085eb 0xf7422f8a9906ce 0x1bdc10a82f5074e 0x3cc379842d072a) (w 0x93431042158dda 0x9360f382f5074e 0x2a5c1ca86f3042a 0x121210ac43b0872)) (q (w 0x1c2417a44d58ac6 0x310217ac43b0872 0x1a3c31c859d80f2 0x1c14381870d1606) (w 0xe541d38a970e12 0x85421d82f50496 0x8545b0824c842b 0x10ec21c8a97072a)))))) (q (q (q (q (q (w 0xc03987930e22 0xaa2001c793086a 0x9365588215818e 0x121217ac5bd0ab1) (w 0x30e45024607895e 0x540b081dd03ce 0xc2433085e50036 0x26a421d817d0c56)) (q (w 0x183e1498aa112ee 0xbd610482f512ed 0x11a417a82c90bc9 0x540ae4643872a) (w 0x6e5d785e50036 0xeac1928a750c1d 0x57654b83950752 0x79c62e8c011765))) (q (q (w 0x4fc2f2460f952e 0xa4c4bb8a950476 0x1f6654b80190f73 0x196c62e81dd0c15) (w 0x183c2ce85151766 0x81c09f8139099e 0x2a5c11b823b0f4e 0x30c152460f8526)) (q (w 0x183c1d3484f8192 0xa4c4bb8aa10fb2 0xc0ae83950876 0x181a001c79300e6) (w 0x58c0cc415d88d6 0x14ee0b1853a8333 0x9e2303c16310a1 0x58c41c427982c6)))) (q (q (q (w 0x20f60b1883c9073 0x285a005c1630015 0x58c518485182c6 0x255e0b189c290ab) (w 0x2fa24d4c163178d 0x58c43e49c382c6 0x21f62cc800282c7 0x27965d789e50109)) (q (w 0x285e2f584ef0c21 0x1400080850e12 0x31bc53b4a31952e 0x2a5c5d983c100de) (w 0x180c277861e94eb 0x29d40088017187a 0x2fe2518ca31152e 0x31745e285c303be))) (q (q (w 0x15645d982070466 0x4fc09c866105ea 0x17bc4f2862b0206 0x16241fd83f718ee) (w 0x2a5c039839518aa 0x190a17ac79307a2 0x199200dc01b0282 0x5f400d45ef8016)) (q (w 0x2a5c1ca8c550c56 0xfdc3c9843b0872 0x2efc26b87e68037 0x5f41b946439346) (w 0xe5403c83fb074e 0x2484518437380e6 0x10e41b9858909ae 0x1c243c9839500e6))))) (q (q (q (q (w 0xe9c26782f486e7 0xa4c3ec8aa10b86 0xe5421d858906e6 0xf407442f58f26) (w 0x2d7c0de83c086e7 0xea41d5817d11ba 0x6f61ca8a9705ea 0x31543008609017d)) (q (w 0x2a5c039817d037a 0xe5417a87930756 0xa4430940bf8e12 0xea400d83aa837b) (w 0x6e17a80bf072a 0x22c11781310c8d 0x265c34e81ff04ae 0x6c3798c5f0ece))) (q (q (w 0x1cc1ca82f511ba 0x56a001c00310fa 0xa00dc13d138e 0x70c4a340bf971a) (w 0x16244d2815b038a 0x28fc2338c3c827b 0x2140008011002e 0x82c00d86128023)) (q (w 0x11dc2cd84eb0ab2 0xe54385401b88ce 0x21217ac0030417 0xa2cdca97142e) (w 0x27a423a47d9858e 0x31e200dc4670036 0x21f60ad82a30386 0x462f686050021)))) (q (q (q (w 0x167c5e28c3910f9 0x11ec09e84eb09be 0xf4421d862b0cc2 0x57c1b982a8827b) (w 0x9743f38a05038a 0x27a461889eb0b86 0xf0400d813d0222 0x143ec83ab00de)) (q (w 0x18ac2c482f5072a 0xf4400189ad0876 0x2a5c62a85f9017e 0x974306401b8f26) (w 0x11c423985590b46 0xeac16885df186a 0x1624317801b0022 0xe5405f83d10876))) (q (q (w 0x26b454b80730f26 0xc1ca88cf0006 0x278459740118e12 0x25dc1e08349058e) (w 0x444d68a97072a 0x6e3c983d10006 0x2a5c1ca8b2f0161 0x13bc0018011135a)) (q (w 0x119c5d98b7b03ae 0x2a5c0398479186a 0x6c1fd879307a2 0x13ac1ca87d90756) (w 0x2fc2cf800309be 0x4400b859a8023 0x1e4c1e889ad00e6 0xeac05f801b07f6)))))))) (q (q (q (q (q (q (q (w 0x4600183950fb2 0xeac00889b10b35 0xf441fd801b0fb2 0x1cc3c98395017e) (w 0x27ea008c003135a 0xc008801b858e 0x2c62ce83aa8023 0x1c4209ec00b0ca1)) (q (w 0x85415142f58022 0xdce0f38a4d042b 0x1d4347888b0e19 0xca408683ab1832) (w 0x30cc4e782cd0956 0x2a5c1b9879288e3 0x2a6438643738006 0x86407983730ce6))) (q (q (w 0x1c0c23883f90c56 0xc2168a97072a 0xf441ee8b430022 0xbd43c9843b017e) (w 0x1bdc54c844888e3 0xb3425583291832 0x112637683dd1866 0x1bdc10c8a990ce1)) (q (w 0x11241fc83730c56 0xbd423886ed01e6 0x2fc1ee83d10876 0x1e4c2168a9700e6) (w 0x465a180110006 0x1ee205fc00b0cb1 0x1e4c0018a9705a2 0x183c1d542198022)))) (q (q (q (w 0x2a844bb8219074e 0xe54008843b0526 0xc00d80730f26 0x4617083c08007) (w 0x295a00dc2011681 0x8b2039c129097a 0x18b210cc109020a 0x11c01742f58016)) (q (w 0x11262a8821a86e7 0x192a238c4b315c9 0x67415144ef8016 0x5222cdc21b17b6) (w 0x98c30944918922 0x9b4345459f84b2 0x17e622485a48bdb 0x16dc024804b09fd))) (q (q (w 0x24328460581b2 0x66402786508c1b 0x183406c80d50166 0x3ac07986968c1f) (w 0x3ac078866a8f73 0x21f602280ae8fb3 0x11c2445c25d0549 0x7bc03144718252)) (q (w 0x34c06c80db0c0e 0x7dc0cc40db808e 0x181c30748dd83e2 0x2cc0cc460f8d5a) (w 0x181c06c80d50092 0x26c60f586208093 0x1812248c4910ab1 0x8ac11885670252))))) (q (q (q (q (w 0xcf402949c78506 0x48c60686050b6e 0x2a7406c82310ace 0xa0c045878f1482) (w 0x2c00649e1847a 0x21ce073887293cb 0x27a602280430ccd 0xafc386807310f1)) (q (w 0xb8c31a80b080e7 0x2fd2058c3e7072a 0x13f402a43e784c6 0x19aa02ac02f09f6) (w 0xaa24f5c0f901f6 0x52250bc29103b6 0x28c65d789770386 0x48c02985670fad))) (q (q (w 0x8c406c822b138e 0x95c42247d78f1e 0x12424e3c487108b 0x8dc11c85bd0532) (w 0x16742f28c4c8923 0x1792526c07f00f2 0x1b243168a31001e 0x522518c6090d96)) (q (w 0xa4c3d3823b038a 0xf0449082e90d92 0x1b2c62a8609072a 0xba45184a578006) (w 0x1b22518c3c11242 0x1ed253bc1ff159a 0x1a2c1848a4d07f2 0x29dc11582831462)))) (q (q (q (w 0x1b2c1ca83c105d2 0x295c370843b0872 0x23c3164a318006 0x1882518c0031462) (w 0x14541d380b103c6 0x182c3318c55059e 0x180c304861f000e 0x71410380350292)) (q (w 0x1e9c11b823b0926 0x1b2c058c3950782 0x25dc21d8439086a 0x2ff2167c0030526) (w 0xb3c3f644938592 0xb3e3c980031462 0x106c3eb85cd1231 0xabc24946218506))) (q (q (w 0x2c2518c3ab0fdb 0x10ec21c84350006 0x2c61498977152e 0x271e1188927138d) (w 0x170a52bc32105f5 0x30c42768a778a1e 0x2efc3218859058e 0x135c3158655074a)) (q (w 0x2b8c43146438b12 0x95c13c846d0b46 0x3c021878f14ea 0x1ab434787070ca2) (w 0xf0449082e9047a 0xe9c1fd84390b12 0x10e416783950c86 0x2a5c2c484d70876)))))) (q (q (q (q (q (w 0x4a425989c68c87 0xe5449088790e0e 0x162432183ab047a 0x1c42321c2cf072a) (w 0x2bc1e6868f0c42 0xe541d18301006e 0x30cc190823d0ae6 0x16721e6ca970f72)) (q (w 0xe541d283cd02fa 0xb3c21d8439086a 0x1ca1e6c643152e 0x156417985bb177a) (w 0x17ac042806f0782 0x18ac308892108d2 0x10ec21c82c1058e 0x190c54b82cf047a))) (q (q (w 0xe541e683a70032 0x1ce31a83c080df 0xf341d38a970872 0x1be0378079072a) (w 0x122425989210e0d 0xe5443c8129124e 0x1bc1d582bf047a 0x1942037c2cf072a)) (q (w 0x1e4c058806f011e 0x2c43c9406f8dc6 0x534307406f80de 0x255c29984a6810b) (w 0x92c386845f096e 0x2144d887030d5a 0x17a41708707007e 0xf0449087110602)))) (q (q (q (w 0xfdc190868f000e 0x1d403d80810106 0xe540be83ab0802 0x10e4216806f0006) (w 0x1c0c0798a9707ba 0xfe1ca83a7086a 0x2c62e18bf90545 0x92e2e6838108bd)) (q (w 0xfe001803f0d91 0x8842d181a5023d 0x1bc001858904ce 0x47e16382c9074a) (w 0xe54552820500e5 0x30cc157843900de 0xc243008435023e 0xabc21d8439064a))) (q (q (w 0x2694151411f807e 0x10e41ca80728593 0x1bc03d803f055e 0x14b201fc11f0f6a) (w 0x20c5e940738a1e 0xfc3c9411f80f6 0x12f427984d4807f 0x2fbc5fa42af9492)) (q (w 0x182c57485590ade 0x18240e185bd052e 0x124411c82370c06 0x2a5c100839505ce) (w 0x6c00183c10876 0x1e4c037803f072a 0x10e421d8492859f 0x1ec54b801b074e))))) (q (q (q (q (w 0xfc1ca82cf0752 0x1d9a00dc79300de 0x11c43b3403f9836 0x133c5d28771058e) (w 0xc00d86d909a2 0x1d456e406f857e 0x1bc4fd83ab0ece 0x1344269855903fe)) (q (w 0x1bcc1ca80030db2 0x1b64379823d0036 0x1c22001c01b0006 0xe5426985590402) (w 0xe00d800309a2 0x12a200dca870d45 0x1292037c4b916ce 0x1e343bb42cf84a6))) (q (q (w 0x1dbc4a78478879b 0x11a61f683a88803 0x2262248c4b914bd 0x1e943c34493824a) (w 0x13560f781f10d0a 0x534299c9210eed 0x10c13c84d502e2 0x1b0c39881270f1e)) (q (w 0x15be28c84a489ab 0x13522cec4090e3d 0x21fa26ac003072a 0x7c40bc45bb81ce) (w 0x1a8c1fd8b8c8b7b 0x118a26ac4d50006 0x1e2a2f4c5cd071a 0x182606f800313c2)))) (q (q (q (w 0x18c00e838900ad 0x1640f7814d00d6 0x30da307c83d0502 0x1d8430486a30186) (w 0x1c7a304c3dd0006 0x3bc4f046218882 0xf743b0878b0c6b 0x195608087768c87)) (q (w 0x10c398487f95c6 0x21fe361883d10fe 0x1c7c125c4410495 0x16d42dc859309ee) (w 0x21fe07985cd10fe 0x114361860f0ca9 0x1e1c07981eb0d0a 0xa9e14982a68cab))) (q (q (w 0xeaa32ac2570caa 0xe540f582a70192 0x8c40938730854f 0x271e03a8c369363) (w 0xf7443f86551362 0x182432180030ec2 0xc38780030f16 0x1e3c3984609971a)) (q (w 0x1d43da46438506 0x1a8c1f78b8c8cab 0x21da321c0030c86 0x190c304487f87de) (w 0x1f5a304c0030f16 0x190e141808b01ee 0xf0226ac4d50c11 0xfdc1ca858918e2))))))) (q (q (q (q (q (q (w 0x7bc0b8460987ca 0x1db4094868513d2 0x8b40ff86089363 0x1a8c3b681290116) (w 0x27860018a9707f6 0x29324f4c2571029 0x195454e49fb8872 0xc4f0876d13d2)) (q (w 0x278619182fa8cab 0x245232ac4d50ca9 0x173452449158506 0x4dc49e8776949b) (w 0x20f434289b10c1e 0x122a307c0f30d86 0x38415382bf00aa 0x1cc4021860f00c2))) (q (q (w 0x249c11889150d46 0x8b42b38a4d0f0e 0xc3b683dd0252 0x154047873080ab) (w 0x121a02ac0030f16 0x234a030c4f3097a 0x10c30782a781c2 0xa4c48a86a30e62)) (q (w 0x1843c3823104ae 0x21a43b68129124e 0xc3c5839500aa 0x183e1ee87b480ab) (w 0x15600180550e1d 0x1a8a27ec4fd0331 0x1d8409489151512 0xc3c5876d00aa)))) (q (q (q (w 0x21a644c819880ab 0x15626a865500a9 0x20f4591892510d1 0x13560ba81790392) (w 0x193232ac8250ca1 0xc645db84c10f4a 0xc4c18688d50c96 0x8b40578561008a)) (q (w 0x3e404588250432 0x10c00648698796 0x23c0064899815e 0x2a1c22187b91132) (w 0x173c2c248998796 0x192a492c4c111a7 0x30543bc49b1811e 0x8b42b088d50972))) (q (q (w 0x21a444c87891362 0x1dd2434c3cb124a 0x22662b881010f2e 0x15c444c81010ef1) (w 0x22c057816d0b06 0x4341e5892501f2 0x2a1c48786a082db 0x192c1e58925058e)) (q (w 0x21a4086812702da 0x2204443416d80aa 0x1c44385870290d3 0x16f244cc16d072a) (w 0x24343af45bd8982 0xfb432f80430b7a 0x8c413c82570b4a 0x26c62c4808b0432))))) (q (q (q (q (w 0x26c40938b430cbd 0x1a5a4d8c05502da 0x26c41ca870b119e 0x10c32548cf82da) (w 0x2c9425c87789363 0x26c42de85d50fe6 0x8c411682790ac2 0x16f604587630d8a)) (q (w 0x100253ac4350f9d 0x4342368a750a9a 0x10063b183950b7a 0x9e40cc820f1481) (w 0x100443f86a48b7b 0x5b444c88cf0ec6 0x20520b6c055072a 0x8b412b81ff0c12))) (q (q (w 0x22c32481290462 0x10061e580f9104a 0x1584021853b0afd 0x4a4493822d0cbe) (w 0x2d0c0458757097e 0x121c19b85008c13 0x100430448998912 0x10060b68055152e)) (q (w 0x8b4243820f14f1 0x4a425f8a9d124e 0x95c47886988c13 0x1a62467c2310c12) (w 0x2d542434a75950e 0x203c2ae848914f3 0x2a561d18a75097e 0x11a41ca88e70d2d)))) (q (q (q (w 0x233c03a808f152a 0x1540b68401072a 0x11a40948a7488d3 0x8c2200c16d0802) (w 0x14ea234c08b04f2 0xf2c40785850aba 0x176c3b148cf897e 0x1a943048075119e)) (q (w 0x5e40ba81c908d2 0x1dbc25f81291362 0xe540b684010d8a 0xf2c521416d80aa) (w 0x176e07285428803 0x18263ac8c150ebd 0xe543c6887f0d35 0x1c0a304c609086a))) (q (q (w 0x21da467c68f10fe 0x12e430448e787ba 0x158420089150982 0x53403749b1845a) (w 0x10044d88b130c12 0x249c116883d0ac2 0x182648a82190462 0x1cb42d8833115bd)) (q (w 0x18264e386089363 0x1f343ab88930ed5 0x1a6411685610802 0x23c3244893922a) (w 0x1826304889314eb 0x29040a6856b00dd 0x233c2dec2830b7a 0xe5443c8a0f0e0e)))))) (q (q (q (q (q (w 0x49c32c48938802 0x5b4304810d14de 0x4142de48cf80aa 0x7340bb45bd8246) (w 0x2a56093865e941f 0x2a243504add8802 0x11ec2718a5c95c7 0xe541f583df0526)) (q (w 0x2b8c43b8435058e 0x1f3456e810d072a 0x2a5c44988cf0b7a 0x1824091810d020a) (w 0x26c2449c05502da 0x172c1e58925062e 0x29765448758919f 0x434537869b119e))) (q (q (w 0xa0c02a85710ab6 0x2ba467c16d0faa 0x233c4494a6f81e6 0x224e02a816d0c12) (w 0x224a467ca5d0d35 0x49c3244893938e 0x238628388e0938f 0x271a52ec84b0ead)) (q (w 0x5b402a86091126 0x249c2d684868c13 0x1fd426a45ad8462 0xaf456444d58252) (w 0x12fc09484d50086 0x5b402a83a30c12 0x5340f7817280ab 0x13042e4858482db)))) (q (q (q (w 0x1fd62b88af48c13 0x1224243802b16a9 0x15742b0822d0057 0x2b260dd81989127) (w 0x20f44dc81cd02e5 0x5ce4938231025a 0x6620e6c2950f21 0x8ac118820f0246)) (q (w 0x302256ec2791373 0x20943324ae589ca 0x2a1c34687b90796 0x1c2c00186f90dda) (w 0x1bec02a86ef072a 0x2b4437b470b80aa 0xf2c48989250de2 0x2bd65a186ec95d3))) (q (q (w 0x1c2c37d86e315d2 0x1c2e00180550df2 0x12fc37b898f0ddd 0x1bc41e585850c12) (w 0x2ba62e5849111b6 0xc02a86f90e16 0xe9a385c05515ea 0x54c3e349df93be)) (q (w 0x1c7a385c0030e16 0xb7441c4af5816a 0x2b2e20d8aca9607 0x1fca591c3cb1249) (w 0x2cb625f81291126 0x135403080430579 0x167259fc129097a 0x8fc596459d8832))))) (q (q (q (q (w 0x6640b1856e965b 0x17ba2b7c5630b2a 0x11e25a0c407082e 0x85e2ac83ab042e) (w 0x12725aacacf0e1d 0xc5aa4b5f8876 0xa541644b678e16 0xb1c440890c8593)) (q (w 0x76c039488189be 0x3cc5bf864a80e7 0x2df628284a696f7 0x1a825bfc8250c91) (w 0x4dc11c4baf81f2 0x1fbc1e58654976b 0x2b3c46f868f01de 0x244a32ac70b0006))) (q (q (w 0x2d9a3f7c2430796 0x2b3c38846558caa 0x195632a8bb78e16 0x1c0a5dec2bf1109) (w 0x1c2c13f8bbf959e 0x10c41d46558caa 0x2b3c385483b866e 0x5425e9c703178f)) (q (w 0x5e40ba81518392 0x2f6e28687e68393 0x2fa61fb83e50fcd 0x1c7a512ca2509d9) (w 0xe1c2314bef8702 0x2c8e1218b2297eb 0x2eda5fec0b501a5 0x15c403746558caa)))) (q (q (q (w 0x2df61708b7c80df 0x1d825dbc0e7143d 0x39c4aa4c099686 0xea41608c3292ab) (w 0x7bc0cc42c18756 0x2f7461341f583ea 0x2f76131829d06a2 0x303620384170e3d)) (q (w 0x1f3a0dec28d0379 0xf741d34c1b8b0e 0x19542e58bd2984f 0x19563c9843516ce) (w 0x1ab4328808901b5 0xf2c23040db808a 0x30ce080870697a7 0x2d9c32a82430922))) (q (q (w 0x30e60f589308cab 0x1c1a32acbc70ca9 0x161c4ef4a6594ca 0x85e1638467042e) (w 0x1b024efc6070b69 0x3f2030c10500c2 0x97c1de40fd8226 0x1b4c2b8840084bf)) (q (w 0x29b43ab4bc78dae 0x13743584a6d8eb2 0x30ee1ee83a50b72 0x2dbc42582e91739) (w 0x1d9261ec2c7072a 0x1c3261fc4b50976 0x241a620c7050976 0x30fc3788907858e)))))))))) (q (q (q (q (q (w 0x2e343774c47896a 0x312e5b28a289893 0x19d61108b6d0ce9 0x1d9a444c9511111) (w 0x92c57a4b6d8326 0x313628787e695eb 0x238a62ac3dd0a79 0x2e6453348e383e6)) (q (w 0x24725ccc4bb08d6 0x13cc2ad855d166e 0x121a59bc4bb0b92 0x2df20d4cb330352) (w 0x2e3434c4c5f826e 0x170414788f498cf 0x10d41df4c6d8b8a 0x297c05287b698e3))) (q (q (w 0x30143ac84b50b92 0x16d2639c7030526 0xf2c2be855b062e 0x319a63bcc730b92) (w 0x118a633c3dd0836 0x319c2dc85390f72 0x17246398c770796 0x14e61ca81930102)) (q (w 0x14e4633c2570c29 0x30fa29ccb43058e 0x1d92639c293180a 0xf2c63987b7180a) (w 0x14e438287570526 0x1eda29ccb430b92 0x1bc2639c4b50796 0x1bb43718c73183e)))) (q (q (q (w 0x17245a185390dde 0x121c5ca8b808a73 0x172448e8563090a 0x2a7a5c0c4bb09e6) (w 0x1134073867f00b2 0x1a6c30380cf086a 0xf741ca86bb10be 0x1214232849890bf)) (q (w 0x217a232c1411146 0xe5405680ab164a 0x172425d857f0afa 0x1192055c3a31702) (w 0xf2c3ac870305ce 0x2e641ee83950156 0x12ec2be84f313e6 0x2ae1d185c9166e))) (q (q (w 0xf2c232c8330dd9 0x15f405586f10dc6 0x12ec4f98b371732 0x17241d1853909e6) (w 0x31cc10b86d68157 0x17241ca8b430da6 0x2942be42178d8e 0x1b5425d8b3714c6)) (q (w 0x2ae2e480ab042e 0xe545f286391739 0x1cbc3bf8217858e 0x15fe1638c668a73) (w 0x15fc3f88af501a9 0x3e420d85cd00ea 0x20435185390ec2 0x310a29cc3950326))))) (q (q (w 0xcb421185450a0a 0x6a4142802d05ba 0x11ac5998485090e 0x10d427983a3095e) (w 0x10d454486a3079a 0x14e43b683950ec2 0x6a605586f90dbe 0xf7420d885d0d45)) (q (w 0x14e43b683950fc2 0x12bc29943cd8b9a 0xa1452485631666 0x1db427983950836) (w 0x6a41e685cd0a72 0x108e05586f90dbe 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(3,1769950938648330244),(5,119860593524869),(6,10470064156),(8,13355376722),(13,1116978477884440661),(14,6789194545579405975685),(15,846777897163235461),(21,8560320698774942154901),(31,1026880095849824341),(36,626464157218677832465591206033),(42,6789217063573515853909),(48,9335083949867857633392),(50,7674566190327676371077),(55,1121523315976249510),(57,7584186415),(66,5132021624519178293436285646438454),(85,76473745654640480174661717),(88,110621214004751793209720892),(95,1035947774888738918),(109,76472675419214035995992118),(126,2150098843603716500108249126813702),(127,144296340263207871467024384530026814652420),(128,6912925781),(129,218259904036963),(142,10773132750418941878276),(143,2150145887743171664255145149112326),(144,722987208006830026910370938884),(150,9187550532977523703905),(153,810742502202318980),(154,1026915284316102788),(157,16107003945),(158,119860593524790),(162,56630687752199),(163,262460819745340580137078677510),(164,10847144907794660253702),(165,10847144912193109417990),(167,8892267485169968095374),(168,15436488871),(174,1085497268072390852),(177,1040433780048076967),(178,62129319895102),(179,1652879341253935148),(181,7969880750134926672005),(182,70126220762169095992148113),(183,55531914371117),(185,344407132251449542494082802584599095574625),(190,5839142919),(194,307041168527758110209454997532),(197,8412562077158187901096),(198,8389492796),(201,55531042127892),(203,486445391383273513),(204,102266259734690),(212,626470505923986285828569227349),(219,8744747577974843482260),(222,1819512527802261548),(228,8560325179281939660936),(229,7047444454062500708488),(230,8389378095),(232,4624934140076169162931527503552660),(250,837766848812695697),(254,12012994615),(261,563005485268787285),(262,125906229436470),(264,76171403451734879693414555),(266,51131451834397),(267,262473817284506097866183712809),(268,101167217795220),(273,71335183677961894706487477),(276,76169189653278907144962212),(293,9335137992517053178016),(294,418868853897297949),(296,1135011022027194523),(297,131957435981998),(298,1108009767241474203),(303,31133049957879182753439785),(311,238715522013962260),(315,53332421115933),(316,851279847053607069),(319,68725986992181),(324,138551150149807),(325,959370087072440498),(339,508940846780096529),(342,1081411),(343,77380587593330983257538729),(347,13221773444),(348,13355991172),(349,14161297540),(350,1859716),(352,20605184107795874617124120365495451668),(356,8187772975),(359,609139043437913678974176051366),(361,11953940565911115702276),(366,116561924366468),(367,125358017388676),(370,68723637919792),(374,2213848007116476194855),(375,12027736550504854511622),(376,54432335847494),(378,981897982156013608),(388,15053020595190753755202),(390,13758644356),(392,62129655357488),(393,13892862084),(395,121502813577301),(396,14698168452),(397,119860593524899),(407,9445872495206566863053),(422,4058707082415199346758),(424,1842030525603495980),(425,9335174030110769250488),(441,59243416400319521383055493),(442,563003284902903825),(446,62128917282833),(464,14631469267),(471,66801010733996155004666020),(486,42041866001034778044270904096676290601),(499,55528894382125),(512,1139547611433017528),(519,1153060607526084765),(529,626470504300618758099286286421),(531,1135030266232471708),(532,623989487689483388551901577412),(533,515044718053547161499015979150),(548,67623992074276),(556,9445746396616225063119),(562,67706487190204363288510505),(564,6789217066326187851933),(568,1040457421158785193),(575,633901773859715317825550090421),(584,1153058409308160169),(585,9335097462319832473769),(587,67627347927078),(590,8389378103),(591,68725987008567),(592,1153058410315186389),(595,1071984270166769830),(597,55531042119757),(613,61027056541743),(618,76473118411300978417803400),(619,563017029469773901),(620,495452589698506793),(621,8117540287059636330629),(630,13429734148748914294828),(631,1135026966690889852),(632,13429788191944442880044),(634,8892375604550803300525),(638,9335119980315284979874),(639,1080994217999302828),(640,1135039063399170220),(641,1135037413527748780),(644,56631157776446),(645,56629546901545),(650,13503521126143398363182),(655,131957436039342),(660,37480722203630075017445425),(661,563017031214809165),(665,1117019159478853714),(668,5132063720825566471145499434328105),(669,636377351706831180215142916232),(670,633901773564567414845756317716),(671,3691380768),(673,62128917241888),(676,8117553784115428565140),(695,5132071149981424160061994871103650),(704,9445854490153905987752),(710,68726724984891),(715,138554573168781),(717,2028404387190916764624879892971526),(718,9150598491985956544632),(719,1819512527668027438),(726,636377653311096762276567613588),(733,6510313489),(734,626472924587511945061249360029),(748,1751936540138848260),(749,62128917241885),(750,1751958533056086060),(751,1787965337157812228),(752,56631359103061),(753,1823994134176776196),(754,1842008532686258180),(755,486444290798026772),(756,76473450434699700238286993),(758,756690507694317608),(759,981897982156111924),(760,68725584339004),(764,563000534983155748),(766,8389361717),(768,3350821),(770,42041906563379013144303608042341171345),(771,1139514621251829917),(772,9335174030109896540329),(773,1769972931565568044),(774,1335350),(775,121501874036756),(776,14352044320389790793794),(777,1819512527466643500),(778,454900949786730537),(782,3350833),(783,14499618272979467206722),(784,9150598493086273863800),(785,125358017388709),(786,8449599696438547423365),(787,3252549),(789,14942340130748496445506),(790,11275370536),(791,14610298737421724516418),(792,12147925076),(793,3187055),(794,9335065932171618623645),(795,2271892347914856037619194541916176),(796,47833319546887),(797,3318097),(800,3318109),(801,626470203544975451130223108241),(802,12950091770787864870978),(803,1081451),(804,15301902436),(805,16912515196),(806,16107208816),(808,1081398),(809,3285357),(810,92915846799445),(812,15436120166),(814,463918594536169513),(815,15033466976),(818,12080676916),(819,9664757776),(820,9445872508950864920789),(822,54429382639636),(826,633901772789227611178028793876),(832,270245118056210477),(840,567041827846159126976353247292),(847,454910295635566633),(853,1121513419298078901),(856,486444289657053225),(863,62126568210473),(870,138548934582325),(877,238713322386726929),(883,2150098844208105591415719610859524),(890,53332488618013),(894,1819512527600877612),(901,761166616981053492),(905,14228160596),(907,1081430),(909,68915560935102388437680265),(911,1117012568181407864),(913,29140279623709),(914,56826191909803039687778342),(915,486444289120182308),(916,623994626029900987564490457236),(918,77380587633869427754893516),(920,16644079736),(921,633901773527709959895014596805),(927,279256165937225769),(935,62128782958640),(942,50583239294981),(948,563003286044237904),(953,6789217039383924580437),(958,508950742452011053),(960,633901773527669425848832401556),(962,6936804533558808641621),(966,56631157776466),(967,6936804533563372576901),(968,8389378110),(969,6308946005),(970,68725181653069),(971,563012082606972964),(972,6308913214),(973,2535563670948496279326199804018734),(974,6912983127),(975,117109263867944),(976,1071984270166614182),(977,67077793439806),(978,68727060865041),(979,7382482999),(980,770103),(981,1013432525396541492),(982,6308945971),(983,1130524467246309524),(984,77380587570808037050065044),(985,4161200181),(986,50583374045204),(987,1153058409375654104),(988,10805313564),(989,8744711522236567945300),(990,121510263562405),(991,990910679573217461),(992,36876370046356342671261740),(993,936835043887792261),(994,977373484559269928),(995,101712879058984),(996,55531511914532),(997,7382745171),(998,9335174032860353331369),(999,8188051511),(1000,833251701023899676),(1001,81919253839900),(1002,1112492474403037332),(1003,42041703689753284469790917725640695956),(1004,10804756496),(1005,7382745139),(1006,81919253856308),(1007,1116974629257904180),(1008,9445872508951536042172),(1009,1134989028035821620),(1010,1080945831702069300),(1011,262470492037476332793191841836),(1012,101710597357608),(1013,9335025395928627650708),(1014,32039855016569794759639046),(1015,1121523316178034857),(1017,9445854497302006636713),(1018,1121523315305283753),(1019,1153060607593250925),(1020,6510305342),(1021,46733808001044),(1022,62129319952446),(1023,9445872513899069612189),(1024,6510272567),(1025,450598),(1026,454896551270359060),(1027,563012082607030332),(1028,32989040254996),(1029,47283026960404),(1030,68725986730013),(1031,1121531562716569781),(1032,62126098292768),(1033,11207630901),(1034,8389361724),(1035,10805018672),(1036,972878685320413193),(1037,62126433837088),(1038,1121512867863625780),(1039,136901613240372),(1040,3691397158),(1041,454896551270432809),(1042,7969822195093433720965),(1043,563012082607071317),(1044,45633759518740),(1045,13540387581146570522690),(1046,2271904730338006202848682145497134),(1047,70126147164355522254413862),(1048,13221101638),(1049,463924093772029993),(1050,6913007703),(1051,2150190453584585897409895756611588),(1052,76171182117838041390874820),(1053,623994324093810170665763152005),(1054,1139514621721690274),(1055,76473782453557429774450736),(1056,1153058409375531177),(1057,959382182504931349),(1058,130304812490874),(1059,32989040255012),(1060,68726255132717),(1061,53332153090118),(1062,9335097462319832735908),(1063,51131451678741),(1064,1026940575633998021),(1065,454917442998018089),(1066,64382089111547529435299997),(1067,454892702644117542),(1068,8389492828),(1069,3691421734),(1072,68723033915412),(1073,1080989263283986486),(1074,62128917282848),(1075,562996686222671901),(1076,4612194984565687418948),(1077,68727664943149),(1078,11878760480),(1079,77380144857964063807209504),(1080,4612235519708495314993),(1081,62128917299217),(1082,55531511914516),(1083,55531511914578),(1084,125350030385206),(1085,563017029805252677),(1086,7969822195093433647249),(1087,454916894383292445),(1088,563012082606972988),(1089,68725651431484),(1090,563003285440069692),(1091,563017031214735452),(1092,75868507742891839291818125),(1093,68723637968928),(1094,508962286787174438),(1095,55531914567716),(1096,68726725238869),(1097,74659729681894428019957924),(1098,66497856775238581375606917),(1099,53330475032593),(1100,76171182117838041390612644),(1101,108307600261140),(1102,6308741171),(1103,51681207705638),(1104,53332622876701),(1106,1687751),(1107,8188051542),(1108,53332622934045),(1109,11678318759),(1110,8560320698775009263749),(1111,68727664902197),(1112,68725651243059),(1113,563000534983155732),(1114,8449599696438547349637),(1115,92365487071272),(1116,53332488675360),(1117,508960088904769543),(1118,1121531562716471480),(1119,594278926303732229409510375560),(1120,990910679572062229),(1121,62129655119889),(1122,68725987065885),(1123,7822122117520706748500),(1124,125352513667166),(1125,1080949679992578101),(1126,1121531562716471465),(1127,8486511165991677517909),(1128,10805035068),(1129,9187564043776003080376),(1130,1121531562716496053),(1131,68727664713757),(1132,2048766033420227578026672261546020),(1133,1035926876180766772),(1134,1085469776657326242),(1135,562997787881807901),(1136,62129319895110),(1137,8892267488468502978696),(1138,67077793439838),(1139,121502813560914),(1140,9445854497301537136824),(1141,1121528813870391480),(1142,1121523316177813670),(1143,60480052568102),(1144,68725181480989),(1145,846777897162416149),(1146,33551491928950896100589612),(1147,66497856833789775383339156),(1148,1787980734951604228),(1149,3726656680788855595061),(1150,495452588557656105),(1151,88255311515560969450618884),(1152,62129320009766),(1153,7969822201691711471749),(1154,508967237945180222),(1155,633901771609009859605614600277),(1156,8389509214),(1157,77380144799411771631329440),(1158,563017031214735420),(1159,563012082606833700),(1160,990910679573217413),(1161,1121523316177961144),(1162,1139511872942538909),(1163,62126970707985),(1164,633901771609009859601386586180),(1165,66498779337617297264885796),(1166,9445872513900143747260),(1167,1080990368634101844),(1168,6912925778),(1169,972894631594852533),(1170,9187564039927108141225),(1171,1022418282630906004),(1172,77380587521266241387331744),(1173,43985028849681),(1174,67077122302031),(1175,8449437547608159715461),(1176,62129319575569),(1177,62129655570480),(1178,131951059410985),(1179,77681785940487371027021960),(1180,66497856797758229383905413),(1181,56631627538470),(1182,62129319895078),(1183,9335065929974743187604),(1184,562996688168853533),(1185,7969952822021810364549),(1186,9113664467042368225413),(1187,8389509182),(1188,138548934582326),(1189,1135033560404377661),(1190,77380587570812985120686244),(1191,1135032458745126981),(1192,125355601207437),(1193,1080990366486618164),(1194,62128917037073),(1195,5192923329041194566386265514852509),(1196,98966516506685),(1197,8117540287061851127940),(1198,121502545199136),(1199,990909030103941189),(1200,563012082606710825),(1201,6308716599),(1202,56826302738913760392159300),(1203,1080994217999302821),(1204,633901773785977887723682726069),(1205,382843355748802580),(1206,633901773084911518939671339176),(1207,508963389520142377),(1208,495452590638030889),(1209,7584178224),(1210,307042076661112988414421516332),(1211,4161200147),(1212,71637267414776882990039188),(1213,62128917299292),(1214,1080994217999442092),(1215,5570543671),(1216,1153060607593251003),(1217,7674777876553801015436),(1218,9445872501803636400285),(1219,68726255476821),(1220,8117540287063797440669),(1221,9335025395928627847325),(1222,8117540287063797440645),(1223,62129320009798),(1224,3691388975),(1225,30239925542919),(1226,10805035056),(1227,16912310332),(1228,68727060865084),(1229,990910679573217301),(1230,125358017388685),(1231,564567156693471044646867304605),(1232,8389484636),(1233,8389361723),(1234,8187682863),(1235,68725986992195),(1236,1013429776952729733),(1237,307042983687519092713074475052),(1238,68726255427661),(1239,307042983687519092713074475057),(1240,633901773896658352168423358680),(1241,2287643990610569142309),(1242,307042983687456031321362907180),(1243,7181475876),(1244,56826302738953897734586516),(1245,110620845024821127531683886),(1246,12684025904),(1247,247725470584791078),(1248,68725651152941),(1249,71939646596761015184359593),(1250,68726255394893),(1251,1026920232185536612),(1252,59380540940324),(1253,262473817100029646078455365636),(1254,59380540940356),(1255,55531578957860),(1256,77380587498732848476881044),(1257,307042983687532610109160570929),(1258,876638),(1259,6308741179),(1260,770107),(1261,3726679202636424126496),(1262,12684083232),(1263,77380587633858429014261917),(1264,59928551669828),(1265,436896998047211552),(1266,981897982155915292),(1267,8389091360),(1268,12684599388),(1269,123705862881296),(1270,1613989),(1271,1026940575633997924),(1272,633901772789619494721535385668),(1273,76473745654667421699965096),(1274,14610325770565971460142),(1275,77380144848943668064821359),(1276,67076719501374),(1277,17614197988489741759606042385128267782),(1278,7382483003),(1279,8154420226473410658320),(1280,15053047628335000698926),(1281,68727664844845),(1282,1819512527466668073),(1283,3221610528),(1284,119860593524822),(1285,262471701406026817888745537580),(1286,6912958551),(1287,72241877839982844467003528),(1288,8412688192243149996164),(1289,9445872508951535780027),(1290,9076883578782177681577),(1291,62126098341920),(1292,68727664812061),(1293,14942340134597927993410),(1294,1080987069898653895),(1295,53332622442513),(1296,103366442524835),(1297,1134960438653132854),(1298,277331515939669825596911108140),(1299,68726725247067),(1300,9076843046387410583720),(1301,463901001410486308),(1302,66498484090639526938181777),(1303,8892267488468502978700),(1304,262470492295757778017409187846),(1305,68916557090809215412502669),(1306,68726255534157),(1307,130307430326404),(1308,56628540227591),(1309,56631426162767),(1310,7674638256168252850309),(1311,454917444138770437),(1312,846776247694729373),(1313,9335174032859279851704),(1314,563012083211083824),(1315,9335065929974743072916),(1316,9445872513900143747292),(1317,55531042029576),(1318,9335178533710396661980),(1319,130298906689604),(1320,62128917299232),(1321,7969822201690503389317),(1322,1049447026616762533),(1323,51132458647620),(1324,68916630859771112412479620),(1325,68915560935102388437680260),(1326,8412724158909507059782),(1327,1153058409375654072),(1328,1062977070912282788),(1329,9335174032860353700024),(1330,1035879597180887094),(1331,1121526065091354820),(1332,6198858197874842370184),(1333,1121527164602982497),(1334,77380439942792452984569952),(1335,1013428675763404936),(1336,9445872506202488479932),(1337,68725651120160),(1338,125356473491556),(1339,67077793103919),(1340,70126147164364328347664516),(1341,972894630118359221),(1342,66498779337639293068157076),(1343,62128917282845),(1344,1153045214564942040),(1345,549493036112338997),(1346,1121523316177100897),(1347,8389304349),(1349,1013430876733325493),(1350,4026982432),(1351,53330340929565),(1352,53330005368861),(1353,12684025888),(1354,1008905833676054624),(1355,67),(1356,76473450434700800018350225),(1357,6510272579),(1358,1031427680908943508),(1360,6912663593),(1361,30240126771220),(1362,46732801359901),(1363,46732935602205),(1364,70126147096801536703266948),(1365,633901773121805020831254225044),(1366,9335178530960543547549),(1367,34088417493021),(1368,4026982448),(1369,1121499673456427156),(1370,9335174021313602404500),(1371,972894631594926228),(1372,68723637919776),(1373,34087612186641),(1374,1153058409979633880),(1375,8188182583),(1376,1153058409308528856),(1377,67077793439799),(1378,8302007727800557535380),(1379,9335137996365948010660),(1380,102266125434927),(1381,9445872500154973225117),(1382,450610),(1383,450613),(1384,68727060881463),(1385,42540427931310390674857142852433633428),(1386,7382745143),(1387,567041827846159105529970335794),(1388,1139529467276443805),(1389,9445872500154369015956),(1390,55617266207346879662104724),(1391,1153045214430691536),(1392,32988570296337),(1393,8855139778501616001109),(1394,2535581007852476998544656895000622),(1395,1153060608667254995),(1396,626472923812537024233205325876),(1397,1013431976714764496),(1398,1153045214564909264),(1399,7584202769),(1400,1153058410315055285),(1401,1135039063399170237),(1403,62129789599785),(1404,68726725247029),(1405,6308945987),(1406,53332488675408),(1407,9187591057124946780308),(1408,72845344589573134576918664),(1409,623994323909329235074583462020),(1410,81917643251765),(1411,77380144848956864486310063),(1412,53329871110173),(1413,53330475188253),(1414,68725651185693),(1415,9335137994716412084412),(1416,1153058410315030712),(1417,9335174032860353724600),(1418,9335065929974743187652),(1419,959367887847833764),(1420,9335174032860353716408),(1421,98967322140813),(1422,981901280825409620),(1423,1121523864859746468),(1424,116558769856596),(1425,136905372737705),(1426,56631359103058),(1427,454893802491289620),(1428,62128917282903),(1429,8781695141208057823398),(1430,9445854487954815623337),(1431,262470492037476332793527459884),(1432,9445854497302006997205),(1433,71335183677961894102401192),(1434,584377824689863841435209760933),(1435,76473745681695617137934504),(1436,463926291520200745),(1437,15089819494550180372486),(1438,1080983771162443888),(1439,9335137994713660301481),(1440,9335065932723052249140),(1441,6510272597),(1442,14832083004),(1443,7859141737249454235781),(1444,68723637747741),(1445,8892344050210917433480),(1446,7382745175),(1447,950360688592978068),(1448,59928753053766),(1449,62129789739056),(1450,16643981365),(1451,1121523866068066485),(1452,9445872502353392214173),(1453,68726859505751),(1454,563003281882980369),(1455,68725315854391),(1456,7584178217),(1457,8781695141208057847974),(1458,1958087),(1459,1116985623434682453),(1460,1121528813870293176),(1461,1153058409375604920),(1462,1026879544617484308),(1463,7584014415),(1464,594282856124500891624589729940),(1465,1130524467044843668),(1466,7674633757517434462344),(1467,9445746396616225054880),(1468,20605184100368234344513846969725632540),(1469,76170628643433493229109372),(1470,1044962118283944007),(1471,68916741540228956391972964),(1473,9445818456959444779153),(1474,9194569796),(1475,5192923328738667914020240177209492),(1476,56628540252201),(1477,454892702778163205),(1478,55531511930965),(1479,77380587593332631719485585),(1480,56628540227625),(1481,564568668108900889777277214868),(1482,1153060606586691772),(1483,14026326024),(1485,626472924403049034315885871288),(1487,33539064520742),(1488,128106796458149),(1489,563012083143811134),(1490,60480052543575),(1491,60480052568151),(1492,66498779058364432614293574),(1493,9445872508950931742893),(1494,10846928735012546469897),(1495,1080987616432488476),(1496,563017029335531597),(1497,19949194611137382822494212),(1498,11207630898),(1499,6510329873),(1500,9335178530961348853917),(1501,62127776063527),(1502,887277852578979900),(1503,15033172021),(1504,18777495625973433720823837405930176548),(1505,7382720599),(1506,262472003526792244406432153644),(1507,76473745397928699915665448),(1508,53332622811168),(1509,119311306784854),(1510,1121528263174127700),(1511,252559716987521837668862312452),(1512,12876304794493026664514),(1513,9445854485756463677600),(1514,18611443528643608144297874386730500100),(1515,136903760986196),(1516,1026913079789002789),(1517,2292187139941215088357867306467372),(1518,1260136399559350896227383713793651889922285614),(1519,1008926177124515936),(1520,262470492037476332790507159556),(1521,14905446626106859135008),(1522,53332153065540),(1523,454892702778335252),(1524,2535563671855448907461402672087084),(1525,2150173130585465956269840052797468),(1526,67077793480783),(1527,74962293160180313788874872),(1528,5839142991),(1529,103915929854108),(1530,77380144799410672119685280),(1531,119687567288493311217205314),(1532,13503521126143398363185),(1533,562996686692458525),(1534,8117553768722064375948),(1535,68727060881470),(1536,34088081924117),(1537,17613609726801645310645872814238875652),(1538,463904850171043881),(1539,563012082741321776),(1540,1117015860943970389),(1541,463901001410486280),(1542,9335169517714511872120),(1543,1071984270166507591),(1544,68727060865077),(1545,1062977070778040357),(1546,62129320009815),(1547,68725785616455),(1548,62129655382057),(1549,16845094967),(1550,74357719601440902301991080),(1551,463926292795285545),(1552,2292174755704786923710474099212332),(1553,2292182188181463838263381710028846),(1554,68727060545581),(1555,121501739794500),(1556,2150158271677774283444292021501996),(1557,2292174755704676234238832587186220),(1558,262474118076930293647676858374),(1559,2150187974379703077300932383662086),(1560,222108462866476),(1561,126449676361782),(1562,391858250309730311),(1563,55531176370196),(1564,7584145425),(1565,5192923313017946214021553973436437),(1566,279806489139394929687976755253),(1567,1121528814003601508),(1568,1121524407836901430),(1570,9335137994716411764893),(1571,348491185613324433386043466831345322991668),(1572,8412525996127856271412),(1573,9076874572134893764776),(1574,2292187139941215097370564656316460),(1575,274745968568901640),(1576,8389484597),(1577,14905446625006407909405),(1578,633901773564567401644704571412),(1579,55528894341140),(1580,14905446623357811671084),(1581,8389492795),(1582,26391030702085),(1583,1044962114592628775),(1584,29140078370836),(1585,901257829432690471489281269780),(1586,62128715710511),(1588,9335083949869669654692),(1589,6308732987),(1590,36876037950913222093062188),(1591,262473515126851682402793218114),(1592,6510272594),(1594,16912310325),(1596,17614096576439003012277370320161398790),(1600,1139532208941039644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692197,get4 s2692197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25aa2bfc4af14c1 0xa1c0d7894d057e 0x13cc3078a490b2a 0x95c2e685390eda) (w 0x1be43518081079a 0x2ac36f81a90846 0x6a607784628157 0x2232143c5e30b3d)) (q (w 0x143c5ed43cd8272 0x98c12c854d0b82 0xfac1ef861508f2 0x10d408a89d5074a) (w 0x165427e4423952e 0x14e63158c3089fb 0x2f72307c0fd0435 0x96454b8435052a))) (q (q (w 0x141c53587068fe3 0x4e442d485d8a0a 0x228e2f1859f10bf 0x1cb24b5c3cb1581) (w 0x2a9c3824a618662 0x16d427e85b89513 0x2a9c34d44fd8c0e 0x29842d846078e0e)) (q (w 0x12c40528a5e94c3 0x2945364a5f9582 0x2a7e3ab848f1582 0x2a7c57ac1010eb1) (w 0x2a7e1ca81931686 0x11745c0c42d0f25 0x2e6620d83cb01f2 0x2a2434c4b9d953e)))) (q (q (q (w 0xe540c98b9d12d6 0x10e41604a89953e 0xb9c12f42c18876 0x1e342168a80973b) (w 0xf2c3da83dd0c0e 0xe5454f8a891732 0x297c10b876a8c0f 0x85e54b877b0ebe)) (q (w 0x2cea211c4231719 0xf7c5b783090c72 0x1d9c59483a507d6 0x30ea1d2ca970846) (w 0xe5443b861504ae 0xe943ab8423858e 0x85e3038a5f042e 0xe543af8b250ee9))) (q (q (w 0x2cec174884a874b 0xfac1ef8b6f0612 0x25cc54b83951652 0x97c3814a8983ce) (w 0xe94544875905ce 0x85e3038395042e 0x161c21684231191 0x106c07c89b108ba)) (q (w 0x97c211869884bf 0x181c04083cb1582 0x2e74347425f842e 0x85c12f8b990d36) (w 0x85e1ca86070102 0x30dc12fca5f0da9 0x40436b43a5842e 0xe9610b83a50847))))) (q (q (q (q (w 0x1b643698c3d04bd 0x1f3a12fc6dd0d96 0x26c422e8587085a 0x3e456086c90c0f) (w 0x1a2c12f83cb0836 0xf2c565425f8102 0x2c943c686d3085a 0x204345825f0dae)) (q (w 0x85e1ca8217074a 0x85c2e58b430ebd 0xe960f38b5284bf 0x167c630862b0df9) (w 0x133c287850d0c56 0x1ed41f583df074a 0x299a37ec1e7152e 0xe5429684dd1136))) (q (q (w 0x64c37e875703ce 0x44251452d872a 0x12c4235852d0a0a 0x172c37e87570ae2) (w 0x1bf457a83950326 0x2a245df452d8b96 0x85c12f852d0b96 0x14b65a186d284bf)) (q (w 0x14b237ec1db0b3d 0x85e10b85cb04be 0x13f212fc96b0ddd 0x105c3d544fd8836) (w 0xf2c2e5846317a6 0xc5c22e489b81e6 0xf2c0798793085a 0x97c5a186ed0b96)))) (q (q (q (w 0x85c5a186ed0b96 0x236c47e86e284bf 0x1b1c12f89530de2 0x86a10bc0ab042e) (w 0x22444a425f821e 0x16641ca82c0912b 0xf7c62685c68583 0x10d43da87f107d6)) (q (w 0xf7e12c826316de 0xb021d0c3db0741 0x1e1c3c983df04ca 0x1dfc39786f90156) (w 0xe40af42c1842e 0xb04404870e87b7 0x228a160c2170df2 0x1dfc387839502fa))) (q (q (w 0x1ec04186df0e5e 0xf7e10b86f90582 0x79c1ef8ab10e1d 0x85c36f80ab0f0e) (w 0x1fc60468b208f6b 0x26d2030c10b00c1 0x2a5c5d948a38342 0x23f610c8adc91b7)) (q (w 0x26e24b5c23d167d 0xad463749b59442 0x26e62668ae4856b 0x2e6a510c4cd1845) (w 0xa0c3eb4a5f8976 0x27f614b89fc8faf 0x5ca544c2e918f1 0x3b406d4173847e)))))) (q (q (q (q (q (w 0x1f064ea87c081b7 0x29f254fc9b71781 0x264210822b0ada 0x244416f4a7d8506) (w 0xec419b858508fa 0x104c2d883c50abe 0x2b2e2e588e90ab6 0x18d24c2cb591309)) (q (w 0x9cc5fd46358836 0xad626882b495bb 0x5ca158c2b11511 0x15c458c41738972) (w 0x2b960c987569513 0x2c66141808b0fa9 0x297e531855d14bd 0x2972450c8a10d1d))) (q (q (w 0x2b8c3af4a5d872a 0x1c1418b81d094c7 0x3ac0458915041a 0x1c0c21a88a10506) (w 0x1942106c213103e 0xf2c2b080f31206 0x84c40f820d0802 0x22864198756841b)) (q (w 0x2c645898c47120e 0x172410982830116 0x241e1d1824114be 0x233c1738c3714b9) (w 0x90452f8a89120e 0x2d0c57248cf8746 0xec5f04907872a 0x2a142e34a5d86e2)))) (q (q (q (w 0x4c432f8a85886a 0x582571c241122a 0x13740868c1905f2 0x79c15f84850912) (w 0xaa406383ac95cb 0x2a1434b8ae50546 0x11ac5718a6303ce 0x233c14989070962)) (q (w 0x20cc3ba4907841a 0x50449e4a638ebe 0x298c5a18759127b 0x233e10688cf120e) (w 0x161461b8921187d 0x172c1ca82410796 0x130c2c24907919e 0x90420083cb0ae2))) (q (q (w 0x298e48388cf0b96 0x233c2b884b1101d 0x24843ba4a8594c6 0x11fc12b8ab103ce) (w 0x298c54282410796 0x83446785cb120e 0x11fe296820d872a 0x11fc2218241178d)) (q (w 0x1b5a23fc20d091e 0x85c106847f1242 0x2db432a420d872a 0x14b63b3865488ff) (w 0x11fe1ca84bf08fd 0x1bca467c7090ca9 0x195426984d11506 0x134e10688cf072a))))) (q (q (q (q (w 0x160a467c24316d5 0x2cb444985ad0152 0x2a611f84d50252 0x1d944e38a7502e5) (w 0x30dc29645ad8d72 0x134c23f83a30152 0x10fc310420d841a 0x1dfc5b382c088ff)) (q (w 0x83438742c1841a 0x14b61068c0889a7 0x2e542a085191079 0x121409882dd070e) (w 0x1734257846b0afe 0x2d9c36f462189e6 0x14ce3108532920f 0xe541d18c370eda))) (q (q (w 0x1e1c29682c10d86 0x4fc51842c1841a 0x1e4c21c89770476 0x134c149877f072a) (w 0xb0610682c116de 0x134e17d8a5d05f9 0x8343bf82c1120d 0x2a244908758841b)) (q (w 0x2592160c241072a 0xa0c07581d107ba 0x1a5a296c2c700ea 0x1d5c29686219802) (w 0x43451587588a5b 0xa4c120891515c6 0x14b4310875f03ce 0xa4c160875f03ce)))) (q (q (q (w 0x9045a186d30e06 0x362160c20d042e 0xb04604452d8672 0x18860728a508583) (w 0x27420c5c27b0315 0x241e20d82831726 0x290c2b0871b14dd 0x83403a82410796)) (q (w 0x117a4e3c2170582 0x79c0ad4a2b8706 0x79c6004a318282 0xe54490869b0eea) (w 0x24845e34a5d8526 0x2c64497865114ba 0x290c52f89130ac2 0xe8c4e382410796))) (q (q (w 0x110c1068075072a 0x1a6210bc2170582 0x1a7a4e3c6ef0102 0x85c37c86df07be) (w 0x2ee21efc2170eda 0x106c5b880d91112 0x222648385cd0506 0xb04106807501de)) (q (w 0x10ec4fd43df87be 0xe540be877f0f26 0x1cbc10683df0d46 0x11fc485417d842e) (w 0x11fa1efc417181a 0xf7c231845d070e 0xa4c60043df81e6 0x241e35187938e1e))))))) (q (q (q (q (q (q (w 0x27ee077847f08bd 0xe541d185330155 0x85c160817d0d86 0x27ec1c1871e8157) (w 0x36409884fb00a6 0x103c0c389d10b72 0x1b0c20d84fd0506 0x1e1c0f387b5120e)) (q (w 0x83403a80f30156 0x5f410b86df0582 0x4c40fe822e80a7 0xa0c0be873100ea) (w 0x8343da870f0526 0x79c3c940ab842e 0x14c2e687870dbe 0x85c05586a30582))) (q (q (w 0x172455e4053841a 0x1d6c21a89d48157 0x26c20bec0530caa 0x156c04086551902) (w 0x233c5218ae9097e 0x110c2e58b230796 0x14c121820d02fa 0x85e3ad870a82fb)) (q (w 0x1a742b885bd02e5 0x16b443f80550ee2 0x83403a8219072a 0x5f411f83a30152) (w 0x85c1ca8b2500a6 0x156029817d0426 0x195426684d1007d 0xfe0298055097e)))) (q (q (q (w 0x133c3b88ba70ecd 0x172c59684910caa 0x5f411f83a3007e 0x76c1a8403f80a6) (w 0x20f44da405583c6 0x1dfc5b380528153 0x317c2e3403f807e 0x10d44258053913e)) (q (w 0x101c21f845c82e7 0xfe001803e82fb 0x76e2358b350afd 0x662106c08b11f9) (w 0x270a10bc83d1302 0x6460c88519114a 0x19d2160c1ff1599 0x46c373440f822a))) (q (q (w 0x2cc2268cc570442 0xcbc3d544fd8b96 0xc40a5453388ba 0x98c0e1860b0c06) (w 0x79c40282a904b2 0x16b62c9872c8297 0xbd22dec38308b5 0xee233ac40b083a)) (q (w 0x108438940298052 0xaa2344c0090d12 0x1a7661882a50dfa 0x1b9e023809701b1) (w 0x1bf620384171639 0x167c059804f1591 0x25c2f180d501b2 0x10744f24793801e))))) (q (q (q (q (w 0x78c61847b58816 0x11ac09588ac900b 0x104c20d869290ff 0x96c1348612919f) (w 0xa9440282aa920f 0xb0c1b8832a900b 0x163c1eb432b89c2 0xb7a1ebc4390736)) (q (w 0x29dc14344e1865a 0x87c14e8551040a 0x5ec2cf421f8442 0x20fa0bdc69d100a) (w 0x872143c2570542 0xe0c58e469d8406 0x26061bb8c18907f 0x5ce21a879902e5))) (q (q (w 0x26d611c80350785 0x277a4e1c03b0bbd 0x26a416f49d18842 0x277e19683550722) (w 0x1ec24fdc51d0959 0x10843f583b90e66 0x1fae07a8a988e67 0xada393c1150e4d)) (q (w 0x297616d82d50636 0x2c42882bb076d 0xb7c5b948518636 0x23e41a589f494c7) (w 0x1e6247cc3c3169a 0x23e45a683bf038e 0x45408780fe91f3 0xf14560878081ff)))) (q (q (q (w 0x95c43749f58b96 0xf1405589f490df 0x18140258a6293eb 0x181621080d90dce) (w 0x3fe54b820101fd 0x5a625681690945 0xcb41988ae7076d 0x12b61cd83be8663)) (q (w 0x10e447c46e78872 0x5540a44a63952e 0x994600821b1322 0x1c2f58603010e) (w 0xa4c1008a970bb2 0x17ac043414990b6 0x18aa043ca970bb2 0x2f24227827706da))) (q (q (w 0xefa0aac0e502f6 0x3b4024417b873a 0x17ae2ab821a86db 0x22ea53ac29302e5) (w 0x5ec04342e985d2 0x10d41748b091177 0x212a174c1e718ba 0x1e642e3813716fa)) (q (w 0x80414984351042 0x2a660f38b08950b 0x2144032836308b5 0xb5c01382db1352) (w 0xf1c1d9839f0772 0x79c0f5866e80cb 0x2b2601c85e286c7 0x2b8e3288aa30019)))))) (q (q (q (q (q (w 0x2b9603a8091011a 0x912573cacf0ca1 0x2c057835902d2 0x116c1968ae70046) (w 0xefc1e0842d05c2 0x157c523841301e6 0x24fc1cf85690726 0xa8a0b4c3c715ca)) (q (w 0x7ac1bd82a9050e 0x244403285650ce2 0xa4c07986650122 0x1bdc37183c70826) (w 0x2efc376416982d2 0xadc58a416982d2 0xe1c005831b0576 0x104c2318b770cd2))) (q (q (w 0x3cc1acc5cd078e 0x1c9a573c16915cb 0x29242d8875709ba 0x257e03a895e95d3) (w 0x2f82584c40f0c2a 0xb0c5318bf1186a 0x8842ab82050032 0x2a5c08a88230c2a)) (q (w 0x1854460822094c7 0xd4450048c1822a 0x86c00b81489403 0x2efa0a4c2011012) (w 0x2b943764ae795ce 0x2c520b4c16915ce 0xcbc2b28ae785be 0x29c25884631362)))) (q (q (q (w 0x13f420985cb0122 0x2ac2b889f51596 0x9c32f49b18792 0x23421080d90772) (w 0xf2412b82650d2e 0x2c4e12187f493eb 0x27d4590cab10e05 0x1d7c58986d303ce)) (q (w 0x1ee2598c3c90156 0x2c4c36981e70e46 0x37c1e480ab0ebe 0x5a44d886ed1662) (w 0x1ba456786fe82d3 0x2c72598c03f02d2 0x99449488cf16ee 0x10845c34b3584ae))) (q (q (w 0xf745944b3b811a 0x156c2b189fa967f 0xcc45308a1d117e 0xdb45ba81ef00b2) (w 0x19cc3568163008a 0x2cec13e82850d92 0x554347808d0842 0x175c54b8acf10e6)) (q (w 0x58e21a89d50886 0x58e0b18acf0e19 0xe3c50e851d094d 0x1141b68b750662) (w 0x19cc35684b3010a 0x1a3c04684210d92 0x2a5c567887302aa 0x21621a89d50886))))) (q (q (q (q (w 0x1b742598a750e19 0x110c2eb8163010a 0x640188086810b 0x18541108161040a) (w 0x1c1408a888d1046 0xfc0f38acf02aa 0x55621a89d5152e 0x1daa0b1c2011045)) (q (w 0x2754247815514c6 0x13c460c4155886a 0xd4432b83771652 0x88213ec46d021e) (w 0x994411428585d2 0xcc62c0858485d3 0x76e27984af03b5 0xefc10e83931335))) (q (q (w 0xde433f438f8f5a 0x13c64af86b0877f 0x14761c985531235 0x1a3a1d7c3af0915) (w 0x90c588458184ca 0x244451b83b090e7 0x2cdc2be488d8b62 0xf2412186089237)) (q (w 0x157c2bb888c92bf 0x164c52e45778ab6 0x12a2157ca49055e 0x164c59e488d976a) (w 0xf24120833093f7 0x2c242b28ae88663 0xedc15f86b0943b 0x16d42dc856509ba)))) (q (q (q (w 0x103c03a8a1d04ae 0x29d62b283b0943b 0x14f61db80750a79 0x19ea574c0fb06b1) (w 0x7540f28547070a 0xf7e1e383de9613 0xb2e08b82cb08f1 0x104c52485651515)) (q (w 0x102c20e8bde9623 0x237458381988817 0x13cc2b185950926 0x13dc42848dd897a) (w 0x24c27bc6690f62 0xb7a3d8c413078e 0x8f4523856d168e 0x104c1e38a8b0126))) (q (q (w 0x104c4888ae6960f 0xedc4ce80d295cf 0xabe46e82ae933b 0x88a396c9fb0e59) (w 0xd4c3f089f30ac6 0x88e25d84f31492 0x2b9a1a9c3c91081 0x159458a48418aca)) (q (w 0x29c42da8a3713e7 0x1162112c2250136 0x116620984f70702 0x2102112c4130449) (w 0x13de2098a61065e 0x2ad24fdc55b09f9 0x2ad61e2841315a6 0x29c42da847d13e5)))))))) (q (q (q (q (q (q (q (w 0xc6c15d447d8826 0x16d423e89fa8637 0x26aa23ec3c50826 0x208c4e482c302de) (w 0x26ae23381151672 0x24824f9c4f90a8d 0x2eac10b49fb8aae 0x2b9e0fd817695a7)) (q (w 0x9942da84210d35 0x2ca636b882304ae 0x645028c350bc5 0x8842ab8203040a) (w 0x4544db88230c2a 0x2cde45b879c936f 0x26aa59ecb890da6 0x2e9c2ab839b0a22))) (q (q (w 0x71450049ab8f1a 0x1e642e3884b0696 0x2754149885b13b2 0x80459e83e7086a) (w 0x161c5f887c08697 0x108404685b50a3a 0x298c12b82630b02 0x45421a89d50a42)) (q (w 0x14841a588350d92 0x16fc4db82a28697 0x1a5c4d58ba704ca 0x287459884210eb2) (w 0x16641a587190da6 0x59a1a5c2130a42 0x5245f8851504c6 0x5ec4c987990b8e)))) (q (q (q (w 0x2764100885f0526 0x1b5421a88350e0a 0xfc1a587570ece 0x7cc21541498a42) (w 0x2f521a5c18702cf 0x227c2a681c50596 0x1f3c0bd87990b8e 0x1ea23ccc4350526)) (q (w 0x241c5f1485f916e 0xdbc1f984509357 0x298e0eb82a8943b 0x217a4d5c9ab0522) (w 0x1e6654b85210f32 0x2cf613b862b18a5 0xe6c2c7878d0f81 0x11dc17982f0969b))) (q (q (w 0xaac451819d08f6 0x85c0dd87e7120e 0xda41ee862b1756 0x9dc50e844f089a) (w 0x22dc34589d901ca 0x166436586a70db2 0x2cf4347419d8a42 0x26145e4844f06d2)) (q (w 0x1a3a10bc435152e 0x276410b82f181ca 0x26140ce843513aa 0x6760a487990dc6) (w 0x208210bc7a90e05 0x95c48381390e4a 0x582179ca051562 0xec23d83010a52))))) (q (q (q (q (w 0xb0c31c85e3022e 0x6044dd41178c56 0x24c08b866105e6 0x1c6460f829312ee) (w 0x45e21c843b0eb6 0x261434b82170e06 0x16640ce86d30dda 0xaaa0cec1490a42)) (q (w 0x2b4c50281bb120e 0x9dc1b483dd0c56 0x27645e4844f089a 0x261421a869901ca) (w 0x1ae438e86d50dde 0x5240ce87570ece 0x16c403a8b728293 0x317445d419d881e))) (q (q (w 0x14a614a8a6285e7 0x264c0bd82970c1d 0x275c07e460f8402 0x5ec307821b1326) (w 0x10aa07ec9d50402 0x1702307c069036a 0x284c2c3819913ee 0x7542a34725923a)) (q (w 0x1e6622782ab06ce 0xb6c21a87cf0ca1 0x29242c385650a7a 0x253411383b69177) (w 0x39428d8798844f 0x2b4c113868b14ba 0x13cc35386c7130a 0x95c52485930aca)))) (q (q (q (w 0x253645d84350fc2 0x76c3788aa10dc5 0x22ee4a688bb0fc2 0x1f3c28282f10f31) (w 0x22ec4c284350b82 0x29243f0858704ae 0x3f434742f189e6 0x16c1a5872504ae)) (q (w 0x1a2c34487b513fe 0xd9c06f80e501ce 0x10d454d844b089a 0xf74279803f0b32) (w 0x1c96178841d0842 0x17c1c281f30c1d 0x1a243da89ff107a 0x37c07280e70d1a))) (q (q (w 0xf7401f85991172 0x662307c41d0842 0xe1402d812f0696 0x1a243da89ff075e) (w 0x37c07280e70d1a 0x284c2b185671172 0x1074392860f123a 0x166417883dd0842)) (q (w 0xbc60a484f3007e 0x6ac307c1f30331 0x19ec02d80f100d6 0xbf41b38037007a) (w 0xafc52e82e705f6 0x84c0ed87590a7a 0x159417886d30d6e 0x52452485930b2a)))))) (q (q (q (q (q (w 0x2c2455886508357 0x89c16d8a5d0a36 0x164c0d586ed107a 0x5242798a490aca) (w 0x95c17886d30d6e 0x89e55087028357 0x14f636981db0eb2 0x38433d83850695)) (q (w 0x2c2402f82ab01be 0x1a5c29e883d0a36 0x6ac210841d0816 0x1adc0a484f304ae) (w 0xbb20d5c2f10da6 0xb9c5d2849b0aaa 0x2c2428285170eb2 0xa5461442ed8556))) (q (q (w 0x2f0c17f82fd051e 0x141401b82e70b86 0x12bc2a3806b0eb2 0x6640cd8b8f03f2) (w 0x19ec1c2805b0696 0x99417680df01c2 0x1adc3ad871909e6 0x1c0a0cdc3410d2e)) (q (w 0xe140b342ed8526 0xaa406f80e10cf6 0x146c584805f05da 0x1bb41d7812f0332) (w 0x107420586970336 0x158c2b385870842 0x6ac48e8a130fc2 0x13cc17886b70da6)))) (q (q (q (w 0x1eb4411405f8292 0x59e59d868a8293 0x1bda0cdc4f1081d 0x79c395876b136e) (w 0xbc626e89808357 0x20142938bc30c55 0x2614350440f8556 0x1b740d58b3d09e3)) (q (w 0x113c5e489e3081e 0x27644ea8a9b0556 0x305436b41ab886a 0x1a2c4c286c7010a) (w 0x37c2b986d50dba 0x1bda207c1ab01ca 0x1dac3508149130a 0x5240aa87648a4f))) (q (q (w 0x2ac457b85070dc6 0x10d4072852703ce 0x394293837704ae 0x95c20784350356) (w 0x5564c2868e8293 0x149c0f38ab10292 0x10d40d580e5081e 0x59a0a4c05f04ae)) (q (w 0x22dc52880df01ca 0x2cec35041678dba 0x2cf427886f68357 0x1594528876b0336) (w 0x278c2dc85b509ba 0x11342278bc907ba 0x27644ea8a9b02ce 0xbc42dc440f886a))))) (q (q (q (q (w 0x3940d582f1967e 0x5240b3840f01be 0x153c3c6414980be 0x29d42da416791ca) (w 0x278c5a6862a8357 0xa942278bc91862 0x95c21a82ab03ba 0x103e36e877b0e56)) (q (w 0x261437b80fd0e19 0x10d420780e50d42 0x95c02f872b0dba 0x1b5a207c54301fb) (w 0x10d404284f182ce 0x15cc34589850d8e 0x79c4b9827c810b 0x276401f8599050a))) (q (q (w 0xa8c0a48295086a 0x37c072808503ce 0x95c07e805f081e 0x2140f38ab10dc6) (w 0x95c20780df01ca 0x2ac40aa80fd00be 0x37c072808503ce 0x3f402f8257081e)) (q (w 0x161c3e7870c81fb 0x11341ee85b5086a 0x52602f80fd086a 0x1a0c21088950c99) (w 0x37c07280e70d42 0x52602f80fd0292 0x150c06f80e50109 0x17c07e814905e2)))) (q (q (q (w 0x3f604983b6810b 0x1dc03e81430bc9 0x25d4087826f02b6 0x2f0c29783230612) (w 0x2c82087c5071266 0x95c0a1c6d303ce 0x526042805f0ebe 0x19ea0aac1690eb1)) (q (w 0x9be06f80e11306 0x81400c883702a9 0x185411084e30406 0x1d6c38c87271046) (w 0x80e08a88570426 0x158c2ad84c90949 0xa16042816884fb 0xbc6555809b0cbd))) (q (q (w 0x16d426e85650335 0x99434b84210b72 0x1d7c0f381490406 0x66e02f80850da6) (w 0x2f14049831f13e1 0x1c0c2da85870f9e 0x9a412d80731832 0x1c642dc814309ba)) (q (w 0x1b4c3af81490eb6 0x1bb44c2869700be 0x50e04287570336 0x6b40dc836704dd) (w 0x1d7c26e84ff1832 0x56c09b827c835b 0x8bc2e1810d0a0a 0x6b42d985670b0e))))))) (q (q (q (q (q (q (w 0x25bc15487590126 0x1b4c3af81e70526 0x1c0c4c286970eae 0x1bb40a1841d0816) (w 0x5242b987570336 0x5520a1c08500be 0x1d7c0f384dd1266 0x17c04282130da6)) (q (w 0xa14087875882ab 0x5542dc840b0682 0x1d6c38c85990426 0x17c3af81e70292) (w 0x50c23680850da6 0x2ec1eb8c20821f 0xa8c154826904b6 0x30641a0875b0e32))) (q (q (w 0x137414981e700e6 0x1adc18940738e06 0x158c2b383af0262 0xf7420580730b66) (w 0x52408786ed05e2 0x214369805f0ebe 0x554376405f8286 0x1a5c21089850b72)) (q (w 0x17e0a4808500be 0xaac15281e30379 0x21642f86c880e7 0x1b2205dc7cf0d91) (w 0x2254316410f9562 0x17c2b985d68287 0x28cc06c41498886 0x2f442014155933e)))) (q (q (q (w 0x10845b88aac8337 0x17943d689b4835b 0x113a101c17b15f6 0x276459e826f93c6) (w 0x3945e489d504fb 0x175a142c085152e 0xc417942f18a42 0x454631885702c2)) (q (w 0xa0c210815485e7 0x1f4c371868f075f 0x27643d48a0505e6 0x18ac226864f01be) (w 0xfc2cc819b0c22 0x14841428a97010a 0x119c3e043d7895a 0x11d4205c1110a9a))) (q (q (w 0x103e19489cf064a 0xc7c23a840b08f5 0xf5c207844b0646 0xc7e4ea8521010a) (w 0xf5e1cf80b51339 0xb8c5d482f30fa5 0x19043298a050606 0x112c1ee84030c7e)) (q (w 0x1484042803f0b32 0x2764182830313aa 0x212a142c31f050a 0xa141a183470f96) (w 0x17c2b985d7063e 0xd2a142c4350886 0xda422742f380b2 0x39421a827c8607))))) (q (q (q (q (w 0x1c743b38085810a 0xf4c464427d850a 0x9bc22683058336 0x1c743b3803f0b32) (w 0xc7e142827d086a 0x1c743b383050895 0x1f0c3244305886a 0xb8c182434b80b2)) (q (w 0x1241a583671752 0xc7c06f80e70cfa 0x10d435c803f0b32 0x9f434c808d0842) (w 0x774155427d850a 0x3945e4430584d2 0x11c16f431f886a 0xe7c05a83b701a6))) (q (q (w 0x1241a5838513de 0x37c073867d011a 0x1a645e484210d72 0x10d413e831d063e) (w 0x1452024c149050a 0x131a05ac5c1038e 0x434245848d08d6 0x14c40b082bf09ba)) (q (w 0x5260f4803d1256 0x21213ec10d0afd 0x10d450e8a9713aa 0x77462782aa810b) (w 0x1e3417b80bb0f82 0x2de41cd83d3077a 0x2a5c01f859906d2 0x11344ea8bc9010a)))) (q (q (q (w 0x15cc1788435089e 0x1b5a042c44300be 0x43c0ed829f0a12 0x1240a182570506) (w 0x394345842101be 0x175c04280e70cde 0x2ee221805f0ae6 0x541ce80390bb1)) (q (w 0x2f9431e83bd05fe 0x43e0cd840305c6 0xec1738a9711f1 0x43c19282fb0602) (w 0x39401f85990896 0x275405d8085152e 0x1a6c13e8160821f 0x28141e182e705ee))) (q (q (w 0xac20a1c9d513b2 0xdb40dd851515aa 0x4342bf86bb077e 0x2764502815f02c2) (w 0x275427982e705ee 0x234330836f06d2 0x18e44e182fc83b7 0xe4c1ce83b7057e)) (q (w 0x50c04681db077a 0xda41b7862b0c5e 0x21454b80e5021e 0x275402484f30176) (w 0x18ac0a1410f895a 0x112c1a0836f095a 0x43c1ee84210f6a 0x2ec0428a9701ca)))))) (q (q (q (q (q (w 0x175c4ea804909e6 0xbc4221805f0ae6 0x10d4221805f0ae6 0x31c06188088093) (w 0x2ee048864c810b 0x5fc0c181ed0e45 0x80c2ef83090c32 0xde41b48bc902f6)) (q (w 0xf8c10089b5089e 0x1f4551410f889a 0x8f4054407d821e 0x14dc6078ba8821f) (w 0x3c47c414386ce 0x1e742908a970ca2 0x1f94087417f8f52 0xdb2087c6c10dee))) (q (q (w 0x43c03e86a1011a 0x1a0c02280f116ea 0xfc52883790d82 0x5fc54b804902a6) (w 0x11341ee844f06ce 0x1cc50b890680fb 0x294438640738c56 0x1f603e817f021f)) (q (w 0xc4a0edc0f10ce5 0x7bc45f8063008e 0x1a0c022836d00b2 0x1a840738421011a) (w 0x11e06f84430d82 0x2dd42eb8c1b14c1 0x1a34338804506da 0x7402b42038d52)))) (q (q (q (w 0x114031806b0666 0x61c02c81ef029a 0x1f5c054866b0d36 0x2b3c101823d0432) (w 0x110c2b98ba905ce 0xddc22583dd01be 0x1240bf80e5008e 0x1f4a00ec07d01ce)) (q (w 0x1d4048808d15c6 0x1f401f80e5003a 0x1a3c06d8672803b 0x36e1bb844b07ba) (w 0x394023804901ce 0x1f40bf8049003a 0x8f425984d4803b 0x1f6c3404047808a))) (q (q (w 0xa940df8bf903da 0x1e7437182650e46 0xc2430f861d0cb6 0xda41bc83e313aa) (w 0x54c227844d1792 0x394290896b152e 0x1f63d4801d0092 0x1ea403e80e5021d)) (q (w 0x98c436854480fb 0xf4c5e187c10a0a 0x1e7437189d50336 0x11345e4836706d2) (w 0x2a5c01f8599089e 0x14844b584f3097a 0x5340a18b7482ff 0x1c1c022836d12ae))))) (q (q (q (q (w 0x1e7404684210ce6 0x18427984bd0d1e 0x5fc06f80e70a42 0x1f43d4801d0092) (w 0x39c06d870c803b 0x1ea403e801d021e 0x1640a7401d8092 0xa34616404981e2)) (q (w 0x1f63d982390522 0xbfc17d801505a5 0x7621a801c81b7 0x43e06d862717ed) (w 0x1aec07289d10d35 0x21c1ce83c08287 0x22320a7c2e7028a 0x2e24376417f85c2))) (q (q (w 0x2b943ac86d30e06 0x89c369419b803a 0x21ba101c01d0eb2 0xe0428d8adb01be) (w 0x17343d8809306b2 0x1734569819b0406 0x89e0cd82030826 0x1ae43568c1f0d75)) (q (w 0x15cc26282270d4e 0x1734588819a844f 0x1e020cdc2270406 0x205a113c093078e) (w 0x307c386427d84ae 0x238436e42858ed6 0x24455442b185ce 0xac4550870c85a7)))) (q (q (q (w 0xac60cd82e711c2 0x99403a86050d35 0x214c30a866d04ae 0x52a170c765022a) (w 0x291c03a8b27043e 0xe433f82e1057e 0x3cc0b0803d0076 0x1dc43908857022a)) (q (w 0xf1c3ba876503ce 0x95c4bc85b68297 0x291c2b2856d1562 0x1bc40498a8b0e0e) (w 0x79c20983c70296 0x80c15886d70eea 0x16fc1c7414b8336 0x2341d9421f8546))) (q (q (w 0x9942db869b0aca 0x2bdc26e821f04ae 0x104c0f383c71832 0x12340128132843f) (w 0x297427d833f009a 0x19fc220843f017e 0x87c1b3837b08b6 0x15cc26386f101e6)) (q (w 0x1b5c3ba814b0826 0x80c15883c70336 0x291c16d895a804b 0x104c1e380250126) (w 0x52c10182b10d76 0x13660a870c804b 0xa4c0a5c97f1241 0x74101c7030337))))))))) (q (q (q (q (q (q (q (q (w 0x141c14987a6843f 0x87e572821e8563 0x66c10f804d0e09 0x104c1578a4c809b) (w 0xbb2030c52100c2 0x1e4c32f421f803a 0x99434b87b90842 0x5144bb859b04ae)) (q (w 0x1d6c23681530402 0x1c0c00e821f0d6e 0x2a5c0268025003a 0x1862e68060843f) (w 0xabe17388e10e19 0x13410f8061159e 0xac4381421f804a 0x87c376896b0ebe))) (q (q (w 0x87e00e8025009a 0x87c030819b055d 0x1c1a026c025009a 0x87e0268061959e) (w 0x291c157c2d70619 0x87c3788093160e 0x1d641e386bb004a 0x2c5a170c04d003a)) (q (w 0x4a4545823d0ada 0x94170821f0de2 0x7402687590826 0x13621f80be804b) (w 0x61210fc8a50945 0x2cc401242e182de 0x45c10b42ed803a 0x14842cc86d30eae)))) (q (q (q (w 0xbb42b9805f0bae 0x1ee41d74117803a 0xbb408b80930d2e 0x45e00e8703003a) (w 0xa9412b81fd0455 0x2a540b842178526 0x38433d804503de 0x8f4054814d042e)) (q (w 0x7435b80250126 0xbb400e81170e06 0x1a5c11e8a7c8153 0x45c00e82ed0152) (w 0x116a08bcae50153 0x277c1ad825711a2 0xb45148851045e 0x157c04983c705ae))) (q (q (w 0x2a2c1cf85690ada 0x5c614985730992 0x116c21680530779 0x95c14982a501be) (w 0x28dc16f85b7065a 0x24c523802502e2 0x2a2c1c98565078e 0x132405482ed0826)) (q (w 0x1942029c573022e 0x245c33980f300ca 0x45c029870d0d92 0x24c52382bf0826) (w 0x14e05483c705da 0x45e2db8967045d 0x6b20b8c0df08b5 0x86415741ad8aca))))) (q (q (q (q (w 0x24c11e8b07148e 0x14c17680a9078e 0x16dc241822e80a7 0x121c098865e8153) (w 0x14c23584af09e6 0x15cc2eb801d004a 0x197a02fc05f05da 0x7402f84b310fe)) (q (w 0x122a00ec02500a6 0x2ac4356405f85b6 0xadc35386c103ce 0xb6c52680a904ae) (w 0x2a2c52385650ada 0x2a620983c70126 0xbb202fc13100bd 0x2a6029801d0152))) (q (q (w 0x12cc43f82bb127d 0xf1c11e80930432 0x14c00e80a905da 0x65c37c401d804a) (w 0x9636f876d0eee 0x1b4c45b88a90d15 0x2a60cb88a080a7 0x2a43b282e90d35)) (q (w 0x1b1a054c20100a6 0x7be37886ed1066 0x15dc56c83dd0152 0xf2425085850abe) (w 0x1dda012c01d004a 0x2a63b686df183e 0x307c4504217803a 0x86441187648433)))) (q (q (q (w 0x95c0f7820100a6 0x15dc2d98ad907ba 0x12842c2855b0abe 0x9426e82170792) (w 0x22dc0b386dc804b 0x85e36986d700a7 0x85c56784650de1 0x7401280a90b92)) (q (w 0x9942f58b24804b 0x147442540a9822a 0x2a43518421011a 0x1ddc37c811505ce) (w 0x743b0876d0dbe 0xa3c14a88d88153 0xd04152839b0556 0x1a3c09e8b2501ca))) (q (q (w 0x674210841d0b02 0x172433482bf09ba 0x59c38684791392 0x1c142338115086a) (w 0x1c0c38386e30d92 0x2a5c01280a90792 0x1b4c59b86d6804b 0x15942d5899a8153)) (q (w 0x85e1008b2917ce 0x10845f981430899 0x306c2d885b307ba 0x8643b28435042e) (w 0x1d6460f87568287 0xf240f780a90286 0x9426284c30b92 0xaac1cd89ae8153)))))) (q (q (q (q (q (w 0x4f40728b250682 0x108420e85810d1e 0xafc16184dd033a 0x1b2408a8b391392) (w 0x310438187070dc6 0x148454b85990152 0x130c2e483c90cd2 0x59a012c025098a)) (q (w 0x177430b40a9886a 0x13dc56f413d83da 0x1e1a0a1c3c70826 0x172c3b68167982a) (w 0x94572801d0286 0x13f457284c2833b 0x1ddc2e58acb0aee 0x94209801d033a))) (q (q (w 0x67619886de804b 0x1d840f7c8330e1d 0xcc400e8025033a 0xcc4012419d804a) (w 0x1d840f786de842f 0x7be00e819d0b92 0x8660f785d70339 0x157c3ea85af0765)) (q (w 0x24c1e4824111aa 0x7bc2618219055f 0x1dda0cec025033a 0x7be0ce801d042e) (w 0x7bc2e484c3055d 0x9400e819d0eee 0x89c00e83df033b 0x1e020f7c025033a)))) (q (q (q (w 0xf14565822508b2 0x960ce802503de 0x17343b681670eed 0x740ce80250b96) (w 0x59e072844e804b 0x2d520cec435089d 0x287c34241ef803a 0x55406f80ed042f)) (q (w 0x7421080990506 0x241c1524219886a 0x9dc3158c310a52 0x3940ce836906de) (w 0x1b7c3bf872f060a 0xa4c387419d81ca 0x8640ce86a2844b 0x1d840f786f9003a))) (q (q (w 0x12d4250419d803a 0x940ce85710b92 0xf24046873283df 0x176c567868e8433) (w 0xb0e2ed868c844f 0x99442342e9844e 0x1a8438682ed822a 0xba6174876b0dee)) (q (w 0xba436e86210d15 0x10d40ce81ef0432 0x1c0a174c19d0662 0x1a5c19886ed05da) (w 0xba436987570432 0x188a10cc1ef033a 0x2acc2b68923156e 0xba604983c90462))))) (q (q (q (q (w 0xee42b68a55162d 0xba414085af0f7e 0x5a4140c3c90126 0x8640128571117a) (w 0x1ee44fa42e9833a 0x1c0c100882304ca 0x1d5c17482410dda 0x1b22174c19d0da6)) (q (w 0xcdc08b42ed8526 0xee42b2856d155a 0x29f4141857b1316 0x31c208bc4210132) (w 0xbc61e48ad90726 0xa061208281055d 0x2ec05780410c99 0x2a1438640bb81e2))) (q (q (w 0x2edc34180bb0af2 0x89e21a83c9044e 0xbc411382c30ded 0x7bc1748281004a) (w 0x920cec19d0432 0x6720f7c19d1362 0x741ef41438286 0x50e0a1819d03de)) (q (w 0x384342806512b5 0x1b0c06f88890d46 0xaa420983c70126 0x17343c381e7044a) (w 0x740f786df0286 0x6742218169033a 0xf642124025804a 0x5a608a888e8287)))) (q (q (q (w 0x20520cec8290751 0x1afa10cc26d07ea 0x173c37b82258526 0x207c13682190dda) (w 0x90c34686fb0d8e 0x4e460142278482 0xabe36686be8503 0x173c35042c3844e)) (q (w 0x173c3c442e98d2e 0x213c40a42f18ec6 0xb0c17482f1043a 0xb0e11382010d9a) (w 0x1b5410d846b1825 0x1624457890d09ba 0x173c36e8ad10dae 0x90c16186e10da6))) (q (q (w 0x89c10086cd0af2 0x10fc202845a8587 0xee416983b085d3 0xc1622085bc85a7) (w 0x1a3a161c2930585 0xb6c328431d95ba 0xc7437f8b4505a6 0x1c344b087050d9a)) (q (w 0x1c0c2e786c90e22 0x15e42bd82430586 0x13b2161c2270482 0x154c1de42d3864e) (w 0x201a18eca3b068a 0x101c540431f87ea 0x306402387c4864f 0x2cc42d88a6109ba))))))) (q (q (q (q (q (q (w 0x14840b283910e76 0x101c2c9830f062a 0xf1c1b387350886 0x16d407089dc808f) (w 0x1cec59887ff0d26 0x1d043f586770296 0x3cc22f8293008e 0xc9c1e387350886)) (q (w 0xf1c37f8593080e 0x38436d4047864e 0x1ba401f86ea8667 0x7401f8712867f) (w 0xd6e16389cc8697 0x1aca1b4c4970b85 0x2c721b7c6b5007e 0x171a1c7ca09007e))) (q (q (w 0x2f121c9c4370a1a 0xa8a1d7c26b04ba 0x9c412f43bf837a 0xf4e25b856e84bf) (w 0xf6609889271159 0xf740ab8b9708b5 0x1e421efc5a50546 0x2f45f543e3885a)) (q (w 0x127c21c843b049e 0x100e0018791178a 0x152a205c5cf1579 0xfc37f440f8ba6) (w 0xdec0a4441d8e02 0x11e21f80468293 0x95c13687d30455 0x14145ad44258426)))) (q (q (q (w 0x7439b444f825a 0x140c2a24459807e 0x5a42a9819288cb 0x1bac00e833e82d3) (w 0xdbe565836e88f3 0x41408481890451 0x12c444c4229832a 0x6242cc89610d72)) (q (w 0x626360810b020a 0x2c8c241c8350d6d 0x12361498c050d4e 0x8b4114803f0c61) (w 0x1ad408281090482 0x1ad4246860c8453 0x123600482290cca 0x12a425285171149))) (q (q (w 0x123435d8571096a 0x1236361810b020e 0x1ad4121836f0905 0x1b0c3068ad10d8a) (w 0x18b21b7c48d0d82 0x1834149836f180a 0x1b0c00482290cca 0x42c083806e86df)) (q (w 0x12c416788ec80df 0x1b1401f871303de 0x15c4037862d0312 0x1994246836f0d76) (w 0x41c36186b50452 0x1be004818f0216 0x1c5a0c4c4f30afd 0x8a600486c50696))))) (q (q (q (q (w 0x2dc1e3841508b5 0x129c18a835f01ba 0x1adc0798b2b16c6 0x1e440b98505085a) (w 0x6540858107128e 0x2dc00186b2816f 0x1ad4328829b0526 0x1aec0ca818f0452)) (q (w 0x256440a40b78012 0x1aa43e9822e81bb 0x42412b826704da 0xf441de4107820a) (w 0xc9452b418f8736 0x1b044248c2a832b 0x1a9c25984b70c92 0x1abc3158009140a))) (q (q (w 0x81c20142298d7a 0x26440d083290452 0x168c21d8439054a 0x20543e782931562) (w 0x1b1408386510b12 0x1abc35a834b0006 0x2dc00486bb0d7a 0x8a61948bea816f)) (q (w 0x169a14dc6450879 0x121a167c3b907ba 0x7b218ac10b020a 0x37c1e380e107be) (w 0x186c35b8beb0546 0x10b421a85bf1116 0x144450588f50c56 0x305449d84eb0a26)))) (q (q (q (w 0x137418a8649174e 0x20542d1818f0652 0xb9c35e86af0b12 0x1b140018713020e) (w 0x1b120f6c0090696 0xc56004834b031a 0x55c15185bf0f39 0x148c32684bd0c5a)) (q (w 0xafc17e82fb03da 0x41c18a84dd0916 0xc35c810b020a 0xd2c36280b705ce) (w 0x2baa1afc00900de 0x111421686b7078e 0x154c2d283bd07ba 0xbec1b384950a9a))) (q (q (w 0xc5426e848b057e 0x1ae40858105020e 0xd2c36280030e26 0x18da1b7c2e70012) (w 0xef401e818f088a 0x15342a9862d0b4a 0xd7c3268499097a 0xc8c18e836f0a46)) (q (w 0x122c15f82fb05fa 0x41435c831509ba 0xb9c35e86af0216 0xd2c3628003020e) (w 0x2403780b703da 0xf1c0b8888a8217 0x18ac35b88f51862 0xf740c7844509d6)))))) (q (q (q (q (q (w 0x1af435785a50b46 0x2e9c0018713020e 0xc741b38467146a 0xb9c004834b0d8a) (w 0x13ac5054171885a 0x16942d18171031e 0x1af4357831d0b12 0x28d4001810705ce)) (q (w 0x2e9c49d81c508ce 0x5c6004834b0d8a 0x414084823d162d 0x178c2c68612820b) (w 0x211c03b84730232 0x134417d8015029e 0xc426281050cca 0x15cc236817105fe))) (q (q (w 0x1c4c17381ed091e 0x1abc00181070d7a 0x42c5d3893b038a 0x241a586c5016e) (w 0xe74003410580de 0x4145d686030782 0xbfc17d80150062 0x13140e2815302e2)) (q (w 0x42c2368ba71276 0x15cc35782e703da 0x1e03780b7091e 0x5615f8473059d) (w 0x1c5a037cab705bd 0xa6a003c009000e 0x2e2432840098a22 0x416139800c816f)))) (q (q (q (w 0xee2083c3e1144d 0x101422e4109882a 0xa4c4388ab08217 0x1fdc23a41198b12) (w 0x147a0a7c55307ba 0x5c625484a3039e 0x20e20c7c4150761 0x1aac38941cf897e)) (q (w 0xaec10986470e16 0xc341898a09056e 0x1aaa0f6c0070632 0x9ce00382bb056e) (w 0x1d412082c114b5 0xb1c32883950756 0x15c451484b10c92 0x1c4c0f682b9057a))) (q (q (w 0xc341898a0904e6 0x1942139c0070632 0x19640f6862d127a 0xc4c1868a0904e6) (w 0x18b20f6c0070632 0x6bc47b42738caa 0xb7e0db848b059f 0x192c323896104e5)) (q (w 0xc341898a09007e 0x1962139c0070632 0x148441c84b11242 0xfc1ca82b7057a) (w 0xc6418683131412 0x9cc32442fb800e 0x9ce0f6866505f6 0xbee2b884b91199))))) (q (q (q (q (w 0xbfe5ef83c51629 0xc341898c151411 0x73c32480070632 0xc3415b8521057a) (w 0xbec32c41cf800e 0x73e1398713039e 0x1c4c17d80a90cb1 0xc341898a0904e6)) (q (w 0x73c17f80070632 0xc3418982b70632 0x9cc38980070576 0xf74586864a839f) (w 0x63c1d88b15001a 0x1c15d82b7078a 0x9cc38981ed0cca 0x944b0864a831f))) (q (q (w 0x15c40b884b10c92 0xaf429080a90cb2 0x1c4c0f686650572 0x28240e7862d04e6) (w 0xc34189818f17be 0x10a20b8c0070632 0x1fc41dc418f8792 0xfa45ef89e5078e)) (q (w 0x19920e7c3dd07c2 0xec44918415020a 0x10bc2254273878e 0x16941398bdf06ee) (w 0xaec15b858b039e 0xd2c32580030e26 0xc6418683131412 0x73e0b88731000e)))) (q (q (q (w 0x26e40ec8bbb02b5 0x156425982490c5a 0xb9c1dd82b50cb2 0x122c313810d01b6) (w 0x13942198bf71072 0x168422589ef09ba 0xaf429088870b4a 0xc15b82ad0c8e)) (q (w 0xc4c504834b0c96 0x1cc40038319061a 0x36e1bb81cf02e2 0xfd44f287f1076d) (w 0xaec15b80db07ba 0xd2c32580030e26 0xc6418683131412 0x36e0b88731000e))) (q (q (w 0x36c5ef83c70761 0x1cc400187130576 0xc341898a0902e2 0x73e00382b70632) (w 0xf7420a81050b49 0xf1c4918665039e 0xaec15b80db17be 0xd2c32580030e26)) (q (w 0xc6418683131412 0x36e0b88731000e 0x36a082c3c70211 0x1cc41a5864b0b12) (w 0xc341898a0902e2 0x242206dc0070632 0x2bda084c74f0a1a 0x168a0b8c50d06d6)))))))) (q (q (q (q (q (q (w 0x73e1a889b904ea 0x1c5a0f7c22303dd 0x10438b4273811e 0xab6021871684eb) (w 0xad655b8ba10769 0x22c441142b98462 0xf1455a878085ff 0x159c2d4822a862b)) (q (w 0xf2403786aa863b 0xa6016802880df 0xb60488021126e 0x2fd2172c1e705c9) (w 0x684155435f8822 0x94406c41a7834e 0x38c5ae40d381a6 0x9461368ae081c7))) (q (q (w 0xdae2e784bb0b09 0xeac1d482bf18a9 0xeae20683b286df 0xec625d85c91235) (w 0x4121b9c2db06e5 0x9b45464105811a 0xed422a816a8777 0x1b34582416b9222)) (q (w 0x2b2c04683a30fc6 0x1de460286e0877b 0x1e241788abd124a 0x2dea1efcacb0886) (w 0x100e56583cb077a 0x4140578023056d 0xabc370442981f2 0xa4c201842907be)))) (q (q (q (w 0x2b2c36283cb077a 0x2dea157cacb0e22 0x2b2c15787e30796 0xadc49143bd8746) (w 0x2d3c0b543df8576 0xcc4016c3df005a 0xabc37d87e3077a 0x2b2c36283a30796)) (q (w 0xfb43ca845082d7 0xef61fa86f4855f 0x17ba1efc2d51589 0x2f4c22e8381080a) (w 0x226a201c35f0f56 0xf242e584130a66 0xf2c201443d81e6 0x1eaa201c5cf01e6))) (q (q (w 0x115622e8463070e 0x17bc37d840901b9 0xf741c383811682 0x3761e580f308aa) (w 0x3122204c49d103d 0x10b4375840906d6 0x37444d8bd30df6 0x100c22a86e907ba)) (q (w 0x1bba06ec0f30796 0x2162201c589110e 0x10f419f440989be 0x2ffc37b443d8df6) (w 0xa4c56086f101ba 0x115621e83cb0dc6 0x1bdc2e58ad10df5 0x3a2241c4550b9e))))) (q (q (q (q (w 0x1b8a246c60b0bea 0xb7c06944838906 0x307216cc05105b2 0x121c1ae8501030e) (w 0x28a441c89ed114a 0x106416c42df88d6 0x274332846b05be 0x12c458985710b9e)) (q (w 0x1bc4489822701f2 0x11542e583cb0906 0x200c4bb8280844f 0x1bec4cc825d04d6) (w 0x1bdc36385cb0526 0x102c58987b70dc6 0x1bbc1e586f30dca 0x37216cc00f044e))) (q (q (w 0xb7e37b80dd8b9e 0x254a22ac8a51451 0x1f1c40f897101ba 0x1bc411386ef0ae6) (w 0x50437140dd85b2 0x120e11386ef11de 0x10c0ba810d1391 0x23bc09b84830d8e)) (q (w 0x173c37b895309be 0x1bbc1e580dd0b0a 0x37616c86f1044e 0x157c19f84131221) (w 0x37437d85cb0afa 0xf7420140dd8796 0xb6616f8227087a 0x10433881e91185)))) (q (q (q (w 0x1441c841e989be 0x2ddc12b889501b2 0x2bc2bc899908c6 0x89c37783cb03d2) (w 0x148416c843d01ba 0x2662028c08901f2 0x89c21e86ef04da 0x1baa028c0510d1a)) (q (w 0x1bc411386ef182a 0x14436380dd0972 0x9ac5f4405185be 0x29144cc850d04ba) (w 0x14433240dd83ce 0x28a45b2812c80a3 0x2a44af86f6825b 0x1bec19f82fb0de2))) (q (q (w 0x15c425888bc83d3 0x1b1c01288330de2 0x1b8c37d833f03d2 0x1bdc1e483b083d3) (w 0x1bec19f80250152 0x141456a881e844f 0x9411386f114d6 0x7a437d833f086a)) (q (w 0x7a637581e90486 0x7a60f480510dd9 0x1222113cb4508bd 0xb6609584871076) (w 0xa0212ac3a104a9 0x77c29842df840e 0x8461d0821083bf 0x155c1cc82810471)))))) (q (q (q (q (w 0xe8624f86e2867f 0x24121d8c4df1831 0x2d42e244038a0e 0x15e0da8056816b) (w 0x136a0dac0911285 0x31ac3cd443d8122 0x16242e28909038e 0x12562068bfc8907)) (q (w 0x225a24bc19f0551 0x12cc24944998526 0xce416e449388d6 0x137c2f34339804e) (w 0x90c37044a1858e 0x9be21a826e8947 0xe761cd839d09a5 0x644185835508c9))) (q (q (w 0x2b9a0c8c1f1142a 0x1d521aac0450486 0x1a4a232c7450006 0x36c32644a784da) (w 0xbe04a802e8953 0x1b8434583fb0b41 0x130e04a84a8895b 0x1316367803f0da1)) (q (w 0x19a097c12f18d1 0x1a52033c05b0706 0x1cd4375875510ce 0x1a8446f8750898f) (w 0x1d4a268c7410f12 0x20b226dc743007e 0x704292834f07a2 0x265c15185c50b86)))) (q (q (q (w 0x162445783290b32 0xbd2271c267102a 0xeba27dc4050822 0xec4486850f138a) (w 0x79412843b18b12 0x6fc19187e689fb 0x268c15582a50b4e 0x1ef40c441bf94e6)) (q (w 0x208227fc4f302ba 0x55c61745098aa2 0x654019823b046e 0xce19083250602) (w 0x1ca4252814d04f1 0x4a40158893153a 0x55e25b823d08d6 0x168c05883291055))) (q (q (w 0x16941e88589102a 0x251c3c8834f0b12 0x8f43c787128163 0x8c409880da8643) (w 0x2164019853081b7 0x9741d789b906e2 0xa4c287886b0232 0x16243e7834f0872)) (q (w 0x9ac2658a008067 0x1bcc01980b104ba 0x1f3c1a782930dca 0x1bec37586e30b12) (w 0x3388f2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(3,163),(4,2251609940427045975506725385109570),(5,119860593524869),(6,10470064156),(8,13355376722),(10,534854477731978009061391564837),(13,1116978477884440661),(14,139102516093015),(15,846777897163235461),(18,1139536064345866327),(20,990910679572848773),(21,8560320698774942154901),(22,636369190239991591919601074324),(23,59244043621148172366184581),(25,810714460830089268),(31,16979255381),(35,1153060607929049172),(36,1085481871151014033),(38,8486515706431924699238),(40,136904298627124),(41,8855193816749342122024),(42,1842034377115516977),(43,918838238302544004),(47,8707894651364685815941),(48,15435874357),(50,68010194880070014773371013),(51,8301967175058919096456),(55,75264044945690459179745412),(57,2292174755704676234238832385720349),(62,262474117966281357701614469126),(66,418865005472260125),(67,3099179116718851145732),(84,62129319977047),(85,1139547611097522392),(88,37783064411067312673112124),(90,13503566162689428013134),(91,72574680080425),(93,8855410050010434379888),(95,1035947774888738918),(105,623988277361513036796581281932),(109,8449455563656137965681),(110,2535581006945598179907595091165225),(113,68725986533393),(126,990909030104334517),(127,2150079035656319750811386629996548),(128,6912925781),(129,218259904036963),(130,123709353918621),(131,68726725288027),(132,68727060684848),(133,77379554490088964776173728),(135,17614299425299583302709274226899599426),(139,636377653938335624569996877981),(140,68727060529207),(142,10773132750418941878276),(143,2150145887743171664255145149112326),(144,722987208006830026910370938884),(150,75264709114057053535797345),(151,9335083949869669720237),(153,810742502202318980),(154,1026915284316102788),(157,16107003945),(158,277330607474187983474303238160),(161,9298167940976408625307),(162,56630687752199),(163,262460819745340580137078677510),(164,74962256284679070644772881),(165,56630687809591),(167,77380587354569825738973252),(168,15436488871),(170,4624934147632103109475549521879188),(171,5111763979158766194400573458292898),(174,1085497268072390852),(177,454896551404675113),(178,62129319895102),(179,53332622835741),(180,454910295165706260),(181,1121520016569073788),(182,70126220762169095992148113),(183,55531914371117),(184,7583948841),(185,8560329635047307460663),(189,6308945939),(190,9445872500154771898528),(191,74357498236005658978082866),(194,307041168527758110209454997532),(196,1139543212379906212),(197,9335079424828760301736),(198,8389492796),(199,623997043697225916068012851396),(200,41875671936746386889544283431145668777),(201,55531042127892),(202,6241755206),(203,486445391383273513),(204,102266259734690),(205,6912925751),(206,414377898989232148),(211,7315234848),(212,9445746396616225063069),(213,77380587498748243787415740),(214,5132043909859360581162755589120148),(218,972894631594369157),(219,8744747577974843482260),(222,1819512527802261548),(223,2535563671553401933515878962790432),(228,8560325179281939660936),(229,7047444454062500708488),(230,8389378095),(231,556722723944823243670832252445381093605405),(232,4624934140076169162931527503552660),(237,10804969488),(239,508966136889843753),(244,136901278269492),(246,136901345443953),(247,633901773859769363221779382359),(250,837766848812695697),(254,12012994615),(257,123152215310423),(261,563005485268787285),(262,828761848916811933),(264,76171403451735979205042331),(266,51131451834397),(267,9150233644883486949408),(268,8389402653),(271,9076870068535266394318),(273,77380587629366377950445736),(274,62126433951785),(275,77379554490082913703403580),(276,2211045119104011747347490360803356),(293,9335137992517053178016),(294,418868853897297949),(296,68722698199057),(297,131957435981998),(298,1108009767375691931),(303,562979093835259945),(311,53332153065504),(313,12147925078),(314,9731907670),(315,53332421115933),(316,851279847053607069),(318,12684894256),(319,68725986992181),(320,2150098843603716459575852614696964),(322,8855464037675189329961),(323,76473782453516195873660961),(324,138551150149807),(325,959370087072440498),(333,262472306053458114634320543810),(339,508940846780096529),(342,11342520406),(343,563003285440143392),(344,7584145463),(346,8597155632980245651604),(347,13221773444),(348,576945348160505232766885339284),(349,14161297540),(350,1859716),(352,1466423),(353,9482761497894420971616),(356,8187772975),(357,55531914207237),(359,8117346605888185802900),(361,13429734148748914237484),(364,623994323909329235072704127109),(366,116561924366468),(367,2150098842696874520912291057254404),(368,2515281264670128415047038104092700),(370,563012079989465129),(372,8302021240249244057760),(374,11274805288),(375,12027736550504854511622),(376,9482761497890326970464),(377,72845455396146612939227281),(378,981897982156013608),(381,136904701550761),(383,4612140932571314167849),(385,53332622827552),(386,8302025743848468381841),(388,15053020595190753755202),(390,13758644356),(392,62129655357488),(393,13892862084),(394,77380587629365827926139028),(395,121502813577301),(396,14698168452),(397,981900731069595780),(398,9482766002593493065876),(399,4612194980717128024093),(400,7822266263499940536404),(403,9445872500154973249752),(405,508962289404715020),(407,9445872495206566863053),(408,1153058408100176040),(409,29139809837073),(412,14228693133),(415,2150145892881401568045444433780740),(421,139097080275031),(422,4058707082415199346758),(424,1842030525603495980),(425,1153058409375506601),(426,9187564043772244574353),(428,1139543211977121952),(429,59380540940373),(431,77380144799408472895103136),(433,92368641335345),(436,60480052248614),(437,9187564042126735638712),(438,76472675441733133644497041),(439,633901773564567340621071032340),(441,567040919343837847599174451333),(442,563003284902903825),(446,62128917282833),(455,1139530566720929996),(457,62128917176382),(462,18777495591306578706251749383349805062),(464,810716658913697844),(466,62129789739049),(469,8080646798916378140820),(471,309517049860838085356178350126),(472,2535581008456939957900914641616937),(477,68723167985693),(478,68725986951197),(479,14905446626106859192364),(486,4169419054460850004009),(489,626473529050466815860102471842),(491,564567156914845493124947746964),(492,70126147105802138955186309),(493,26391030841351),(495,8449622214436684669076),(497,14966300734),(499,55528894382125),(512,1139547611433017528),(513,62129319755838),(516,68727060865116),(517,1121528813870391512),(519,623996742093041386156436619440),(526,16980279350),(529,1035920279111114792),(530,6789217068522593222717),(531,1135030266232471708),(532,68010047306130620176113812),(533,515044718053547161499015979150),(542,990910679572619397),(548,67623992074276),(551,75264192600716634483335255),(554,9076843046387410649256),(556,1139533859148005463),(562,138552693194873),(564,6789217066326187851933),(568,1040457421158785193),(572,139100301500468),(574,77380587629359780612186300),(575,1117016417612955768),(577,309517049823958109107824115773),(582,262472304688200871703444946960),(584,1153058409308160169),(585,1139537714687090857),(586,8080633258976881049740),(587,34088954470432),(588,53330005270545),(590,8389378103),(591,68725987008567),(592,563012082606972948),(593,1135044007711178792),(595,954848891298807869),(596,1966212),(597,55531042119757),(598,76168525444359023743377448),(609,131953543323797),(610,139102449369128),(611,9298113875237132746802),(616,9298239993618885378101),(617,18777495598732707489532599266479063046),(618,76473118411300978417803400),(619,563017029469773901),(620,495452589698506793),(621,139104865648760),(624,125358352932996),(625,563006032944021557),(630,13429734148748914294828),(631,1135026966690889852),(632,8486258940772507901992),(634,8892375604550803300525),(635,633901773527669425848832401617),(637,8302030245798761267240),(638,68722228437009),(639,9335137995816192155860),(640,1135039063399170220),(641,1135037413527748780),(644,8254840870),(645,56629546901545),(660,3154452512),(661,563017031214809165),(662,66498484131187316948705428),(668,32039854985043497655459884),(669,636377351706831180215142916232),(671,3691380768),(673,62128917241888),(676,8117553784115428565140),(703,1085497268072390820),(715,138554573168781),(718,9150598491985956544632),(719,1819512527668027438),(726,77380587588826833874542796),(733,6510313489),(750,1751958533056086060),(751,1787965337157812228),(752,56631359103061),(753,1823994134176776196),(756,76473450434699700238286993),(758,756690507694317608),(760,68725584339004),(764,563000534983155748),(766,8389361717),(768,3350821),(771,5192923328738667936555834258227255),(772,9335174030109896540329),(773,1769972931565568044),(775,8892168410377017901201),(776,14352044320389790793794),(777,1819512527466643500),(778,454900949786730537),(783,14499618272979467206722),(784,62128917299229),(786,8449599696438547423365),(789,14942340130748496445506),(791,14610298737421724516418),(792,12147925076),(793,3187055),(794,1139534412930949277),(795,2271892347914856037619194541916176),(797,3318097),(801,626470203544975451130223108241),(804,15301902436),(805,16912515196),(808,1081398),(810,92915846799445),(812,15436120166),(814,463918594536169513),(815,15033466976),(819,9664757776),(826,9335047913926496157736),(840,567041827846159126976353247292),(846,32989308690452),(847,454910295635566633),(853,1121513419298078901),(856,486444289657053225),(863,62126568210473),(870,138548934582325),(883,745559),(894,9335065932723455115348),(905,14228160596),(907,1081430),(909,68915560935102388437680265),(911,1117012568181407864),(918,633901773527669423099382169712),(920,16644079736),(927,279256165937225769),(935,62128782958640),(942,50583239294981),(948,563003286044237904),(953,6789217039383924580437),(958,508950742452011053),(962,6936804533558808641621),(966,56631157776466),(967,6936804533563372576901),(968,8389378110),(971,563012082606972964),(974,6912983127),(975,117109263867944),(976,1071984270166614182),(977,67077793439806),(978,68727060865041),(979,7382482999),(980,770103),(982,6308945971),(983,1130524467246309524),(985,4161200181),(988,10805313564),(989,8744711522236567945300),(991,990910679573217461),(992,4501510013224797978668),(993,936835043887792261),(994,977373484559269928),(996,55531511914532),(998,9335174032860353331369),(999,8188051511),(1000,833251701023899676),(1001,81919253839900),(1002,1112492474403037332),(1003,5132043907440438895658787904135316),(1004,10804756496),(1006,81919253856308),(1007,1116974629257904180),(1011,262470492037476332793191841836),(1012,101710597357608),(1014,32039855016569794759639046),(1015,1121523316178034857),(1017,9445854497302006636713),(1018,1121523315305283753),(1020,6510305342),(1021,46733808001044),(1022,62129319952446),(1024,6510272567),(1028,32989040254996),(1029,47283026960404),(1030,68725986730013),(1031,1121531562716569781),(1032,62126098292768),(1033,11207630901),(1034,8389361724),(1036,972878685320413193),(1037,62126433837088),(1038,1121512867863625780),(1039,136901613240372),(1040,3691397158),(1041,454896551270432809),(1042,7969822195093433720965),(1043,563012082607071317),(1046,2271904730338006202848682145497134),(1047,70126147164355522254413862),(1048,13221101638),(1049,463924093772029993),(1050,6913007703),(1054,1139514621721690274),(1055,68010121088617062100770900),(1056,76473819383094722090934476),(1057,959382182504931349),(1058,130304812490874),(1059,32989040255012),(1062,9335097462319832735908),(1063,51131451678741),(1066,64382089111547529435299997),(1067,454892702644117542),(1068,8389492828),(1069,3691421734),(1070,9187509935151881396278),(1072,68723033915412),(1073,1080989263283986486),(1074,62128917282848),(1076,4612194984565687418948),(1081,1153058410315030697),(1082,55531511914516),(1083,55531511914578),(1084,125350030385206),(1085,563017029805252677),(1086,7969822195093433647249),(1088,563012082606972988),(1089,68725651431484),(1090,563003285440069692),(1092,626466576951970530033482834068),(1095,55531914567716),(1096,68726725238869),(1097,74659729681894428019957924),(1098,8117414157133615865989),(1099,53330475032593),(1102,6308741171),(1103,51681207705638),(1105,37480832969660160073408558),(1107,8188051542),(1109,11678318759),(1110,8560320698775009263749),(1111,68727664902197),(1113,563000534983155732),(1114,8449599696438547349637),(1115,92365487071272),(1118,1121531562716471480),(1120,66498890031566697129222185),(1122,68725987065885),(1123,7822122117520706748500),(1125,1080949679992578101),(1126,1121531562716471465),(1127,1139534415614607388),(1129,9187564043776003080376),(1130,1121531562716496053),(1131,68727664713757),(1133,1918587496001439842308),(1134,633901773933556344464017268898),(1135,562997787881807901),(1137,8892267488468502978696),(1139,121502813560914),(1140,9445854497301537136824),(1141,1121528813870391480),(1144,68725181480989),(1145,846777897162416149),(1146,33551491928950896100589612),(1149,3726656680788855595061),(1150,6789217066326523355284),(1151,88255311515560969450618884),(1152,62129320009766),(1153,7969822201691711471749),(1155,1819512527667970077),(1156,8389509214),(1157,77380144799411771631329440),(1159,563012082606833700),(1161,1121523316177961144),(1162,1139511872942538909),(1163,62126970707985),(1164,633901771609009859601386586180),(1166,9445872513900143747260),(1167,1080990368634101844),(1168,6912925778),(1169,972894631594852533),(1171,1022418282630906004),(1172,77380587521266241387331744),(1173,43985028849681),(1174,67077122302031),(1175,8449437547608159715461),(1176,62129319575569),(1177,62129655570480),(1178,131951059410985),(1180,66497856797758229383905413),(1181,56631627538470),(1183,9335065929974743187604),(1184,562996688168853533),(1186,9113664467042368225413),(1187,8389509182),(1188,138548934582326),(1189,1135033560404377661),(1191,1135032458745126981),(1192,125355601207437),(1194,62128917037073),(1197,8117540287061851127940),(1198,121502545199136),(1199,1139547611097374889),(1200,563012082606710825),(1201,6308716599),(1202,56826302738913760392159300),(1204,633901773785977887723682726069),(1206,633901773084911518939671339176),(1207,508963389520142377),(1208,495452590638030889),(1211,4161200147),(1213,62128917299292),(1214,1080994217999442092),(1216,62129655521321),(1218,1153060607123431581),(1219,68726255476821),(1220,8117540287063797440669),(1221,9335025395928627847325),(1222,8117540287063797440645),(1223,62129320009798),(1224,3691388975),(1225,30239925542919),(1226,10805035056),(1228,68727060865084),(1231,564567156693471044646867304605),(1232,8389484636),(1233,8389361723),(1234,8187682863),(1235,68725986992195),(1236,1013429776952729733),(1237,14905446623357140467741),(1238,68726255427661),(1241,2287643990610569142309),(1244,309519165997544756919495245870),(1246,12684025904),(1247,247725470584791078),(1248,68725651152941),(1251,8412526031313100775445),(1253,262473817100029646078455365636),(1254,59380540940356),(1255,55531578957860),(1257,307042983687532610109160570929),(1258,876638),(1260,770107),(1261,3726679202636424126496),(1262,12684083232),(1264,59928551669828),(1267,8389091360),(1268,12684599388),(1269,123705862881296),(1270,1613989),(1273,77380587593335930254393517),(1276,67076719501374),(1277,6912925747),(1278,7382458423),(1280,277332120402588641210264829996),(1281,68727664844845),(1282,1819512527466668073),(1283,3221610528),(1284,119860593524822),(1285,262471701406026817888745537580),(1286,6912958551),(1287,72241877839982844467003528),(1288,8412688192243149996164),(1289,9445872508951535780027),(1292,68727664812061),(1293,14942340134597927993410),(1294,53331481591837),(1296,279807395833728110513388732462),(1297,1134960438653132854),(1298,277331515939669825596911108140),(1300,9076843046387410583720),(1301,77379554490089513927573649),(1302,66498484090639526938181777),(1303,8892267488468502978700),(1304,508963386433019940),(1307,130307430326404),(1308,56628540227591),(1310,7674638256168252850309),(1311,454917444138770437),(1312,846776247694729373),(1313,9335174032859279851704),(1314,563012083211083824),(1316,9445872513900143747292),(1317,55531042029576),(1319,130298906689604),(1320,62128917299232),(1321,7969822201690503389317),(1324,68916630859771112412479620),(1325,68915560935102388437680260),(1326,1031444175731146949),(1327,9335174030110769184952),(1330,1035879597180887094),(1331,1121526065091354820),(1332,6198858197874842370184),(1333,1121527164602982497),(1334,77380439942792452984569952),(1335,1013428675763404936),(1336,9445872506202488479932),(1339,67077793103919),(1340,70126147164364328347664516),(1341,972894630118359221),(1342,1139527816062607517),(1343,62128917282845),(1344,1153045214564942040),(1345,549493036112338997),(1347,8389304349),(1348,1139547611097522360),(1349,1013430876733325493),(1351,53330340929565),(1352,53330005368861),(1353,12684025888),(1355,67),(1356,508960087763918877),(1359,2292162378722577750530310229311524),(1360,6912663593),(1361,30240126771220),(1362,46732801359901),(1363,46732935602205),(1366,9335178530960543547549),(1367,34088417493021),(1368,4026982448),(1369,1121499673456427156),(1372,68723637919776),(1373,34087612186641),(1375,8188182583),(1376,1153058409308528856),(1377,67077793439799),(1379,9335137996365948010660),(1380,14942159959821339664388),(1381,1139547610023633080),(1382,450610),(1383,450613),(1384,68727060881463),(1385,77380587593326032837787810),(1387,567041827846159105529970335794),(1394,139104395993301),(1396,1139543211977121937),(1398,1153045214564909264),(1399,7584202769),(1400,1153058410315055285),(1401,1135039063399170237),(1402,1035951066040688725),(1404,68726725247029),(1406,53332488675408),(1407,9187591057124946780308),(1408,72845344589573134576918664),(1409,623994323909329235074583462020),(1413,53330475188253),(1415,9335137994716412084412),(1417,136904701575337),(1419,959367887847833764),(1420,1139546507760279709),(1421,98967322140813),(1422,981901280825409620),(1423,1121523864859746468),(1425,136905372737705),(1427,454893802491289620),(1430,9445854487954815623337),(1431,262470492037476332793527459884),(1432,1139537711398125655),(1433,71335183677961894102401192),(1434,42540427871885943911077496508270485557),(1439,121503618965591),(1441,6510272597),(1443,7859141737249454235781),(1444,68723637747741),(1445,8892344050210917433480),(1447,950360688592978068),(1448,59928753053766),(1449,62129789739056),(1450,16643981365),(1451,1121523866068066485),(1453,68726859505751),(1455,68725315854391),(1456,7584178217),(1460,1121528813870293176),(1463,7584014415),(1466,7674633757517434462344),(1467,9445746396616225054880),(1471,68916741540228956391972964),(1472,14965989461),(1473,9445818456959444779153),(1474,9194569796),(1476,56628540252201),(1477,454892702778163205),(1480,56628540227625),(1482,1153060606586691772),(1487,33539064520742),(1489,563012083143811134),(1491,60480052568151),(1492,66498779058364432614293574),(1495,1080987616432488476),(1496,563017029335531597),(1499,6510329873),(1502,887277852578979900),(1505,7382720599),(1506,262472003526792244406432153644),(1509,119311306784854),(1510,1121528263174127700),(1511,252559716987521837668862312452),(1513,9445854485756463677600),(1515,136903760986196),(1516,1026913079789002789),(1519,1008926177124515936),(1523,454892702778335252),(1524,2535563671855448907461402672087084),(1525,2150173130585465956269840052797468),(1526,67077793480783),(1527,74962293160180313788874872),(1532,13503521126143398363185),(1535,68727060881470),(1536,34088081924117),(1539,563012082741321776),(1541,463901001410486280),(1544,68727060865077),(1546,62129320009815),(1547,68725785616455),(1548,62129655382057),(1550,74357719601440902301991080),(1551,463926292795285545),(1554,68727060545581),(1555,121501739794500),(1558,262474118076930293647676858374),(1560,222108462866476),(1561,126449676361782),(1562,391858250309730311),(1564,7584145425),(1570,9335137994716411764893),(1573,9076874572134893764776),(1576,8389484597),(1580,14905446623357811671084),(1581,8389492795),(1582,26391030702085),(1586,62128715710511),(1590,36876037950913222093062188),(1594,16912310325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c42c82c513c1 0x144c47a8613032a 0xa8c0d085a28997 0xe6c26541a184d6) (w 0xa5c2df817b0f1a 0x133c17381450296 0xc8c5a84145952e 0xf0a0bdc19510b2)) (q (w 0x104438f439b978a 0x9b415143c3880a 0x104c37e44cb8526 0x147607b88948a2b) (w 0xf6223ec5cb08f9 0x172c18a43d98136 0xd562608354862b 0xf4a28fc00711b9))) (q (q (w 0x25c1b943d38ab6 0xdce2678a00812f 0x552037c09300dd 0xacc19f41558132) (w 0xcfe4ea84828567 0x5220dfc9a1037d 0x2ac4380414982a6 0x34c0d780d88907)) (q (w 0x6dc06941af9636 0x13740ae41b78b2e 0xd961c083648a47 0x29e2292c00b0951) (w 0x149e23584710252 0x121c011853502f1 0x11c4094852702ae 0x21620abc23d08d6)))) (q (q (q (w 0x16244dc81cf07fe 0x73e308863d0612 0xffe2c583d10b49 0x14ce3a4803f0e71) (w 0x8da29ac9bf02b5 0x7b2123c249048e 0x3e411880af0042 0x14de2e68a708493)) (q (w 0x2ddc22d83810ba1 0x15160708aba8a7b 0xa022a7c23f0fe9 0x81c2a882330342) (w 0x263c38242338412 0x37606e84088adf 0x15de01f801d0e75 0x106c5bb804d08b9))) (q (q (w 0x15dc3bb85cb078a 0x1363a5803f0e76 0x13dc18a80cb08f9 0x114c19380bf0702) (w 0xf142e5832f009a 0xfc39d85770eee 0x106c2e581a90e96 0x1cec2bb8777078a)) (q (w 0x305a026c74b007e 0x30c40a40cb8692 0x8cc11d40c18182 0x6a654b8293046e) (w 0x8ce1a383451211 0xc9e370801d0d9d 0x70e0e181c70935 0x11920e3c0030f15))))) (q (q (q (q (w 0x2bc40f44347878e 0x42e21f810a8693 0x1e0c0b586550e89 0x21f2229c7550dc2) (w 0x128c229446581f6 0x234296810488a7 0x11f620882570d9a 0x126e100882308a5)) (q (w 0x126c3b7809d07bd 0x5ac12086fb08fa 0x11042778b810e8a 0x2761e580f3087e) (w 0x1de4489894f0601 0x79401e837b1262 0x117418b876e88fb 0x11f43c482f106d6))) (q (q (w 0x274229844301e6 0x2760b587450796 0x1a1c07d8a530c95 0x2761e58241013a) (w 0x1c4404e8acf0df5 0xd1c537409d8eaa 0xc5e400875485e3 0x28a20e3c09d038d)) (q (w 0xf342cf445388d6 0x71c5a1876288fb 0xce409280d2838f 0x11ac0db8a67090e) (w 0x10bc1f9807281a7 0xddc52884510866 0x15b4481407381ca 0x126e3258125836a)))) (q (q (q (w 0x244c037856d14b1 0x14b614985448947 0x118622085d108c1 0x105431289bd02a9) (w 0x1e2c1a3823d0e22 0x1a920aac0f30482 0x1c440f281550a5a 0x55611e864b0dc2)) (q (w 0x14141b285570021 0x1e9c02d8441046e 0xba420884ef0526 0x554343838d00ca) (w 0x24c388864b0eaa 0x3cc120878b068e 0x524239876e8023 0xdec2988161122e))) (q (q (w 0x11820aac789007a 0x104420284ef1352 0x192c0aa868700ca 0x3cc008878903ce) (w 0xd1c049823d0dc2 0x2a2a008c2410f16 0x1d8a032c39f080a 0x126c17840118022)) (q (w 0x1e2c1e3809301e6 0x460088763013a 0x4600883170e21 0xea41cb83990fd9) (w 0x71c3aa4155875a 0x4600882e98e8a 0x1d241bc82c71255 0x6e419e850285e3)))))) (q (q (q (q (q (w 0x13ac0b7818c8373 0x73621a81cc862f 0x16821a3c1eb04a1 0xee21b2c4e907ee) (w 0x7e430742d785ae 0x1bac1d081e883f3 0x2ba028c0510dda 0x9b418f41e981d6)) (q (w 0xc242768890863f 0x69c0c6437b8cae 0x6fe0df84508743 0xfc422583230b41) (w 0xea61a8837a8647 0x26e20efc4e703bd 0x51401943f78522 0x1bec2c481a1157e))) (q (q (w 0x1b8c14986eb08f2 0x3072019c0510df2 0x14d2028c3730376 0x105c50444058272) (w 0xc9443d444b880e 0x50428485c2864b 0x1fe451044618526 0x208c12c8b530a1a)) (q (w 0x79c1e682930402 0x1002239c9810e2a 0xb8223cc5710482 0x155410382a314ee) (w 0x3942398acd0aa2 0x79c3a684df1022 0x13d2170c7470526 0x93a24dc46b095e)))) (q (q (q (w 0x93e2c88207052e 0xa5e00e80030e71 0xb5a273c40d0a91 0x27c09242d78822) (w 0x82416f409f8146 0x7401f87408147 0x1a4a16fc789024b 0x2c72276c6950006)) (q (w 0x1cea277ca090006 0x88227ac74b0006 0x696138818d034a 0x1d1a281c5770e95) (w 0xa5c3a4445988b2 0x14b61e58702852f 0x244a29ac3c90839 0x113c38145498486))) (q (q (w 0x1c4438084b108d6 0x6dc0d784868af7 0x15f607c8415011a 0x15c460e825308a5) (w 0x2b042e784b108d6 0xcec10880d684a7 0xa2459985970a02 0x3e42be8253030e)) (q (w 0x15ec22185cf0586 0x2b04258846b0ae2 0x36206bc5491226 0x84c40f42118672) (w 0x1b2206bc91301ae 0x1c3442e8549074a 0x2b042e587030b92 0x94e1e480d781ae))))) (q (q (q (q (w 0x124c1e984ff1491 0x94e129841c8513 0x149a06bc52d01ad 0x11ac22743d38962) (w 0x94c38880d70962 0xcec53340d78e02 0xcee2a888ae84a7 0x1d1a227c09d0ec5)) (q (w 0x19543804493807e 0x15c438488cd0dfe 0x9438845018972 0x1404364870d12c2) (w 0x207c38080d70e0a 0x152620d85b88a5b 0xfc0e38961103d 0x1c1429686ff0e02))) (q (q (w 0x1404364870d01ae 0x15ee4b080328a5b 0x1c1401f820b038d 0x15ec0e3420b81ae) (w 0x15ee06b8705007e 0x19cc4f58a530ca1 0x21e443b891707f6 0xfc0e383950af6)) (q (w 0x1c0c1e580d70e0a 0x1404364852d0416 0x2ba105c7010e1a 0xafc0da891703b6) (w 0x1f720dac3b51422 0x33401441db92c2 0x128c58b828b1206 0x258418f80330d1e)))) (q (q (q (w 0x1c440ed81b50ada 0x1c141e48701004a 0x1c0c28086c901ae 0x14b410586ff0e1a) (w 0xcc3ee802c819b 0x2b2c474871112c2 0x82c37f80cd078a 0x1c1438686c90a5a)) (q (w 0x140400380d70ae2 0xb6049802c819b 0xd420dac10d0f2d 0xcec10e41db84d6) (w 0x1a4c01f86948417 0x2ee05d86828677 0x128e46083dd05fd 0x14b601f80250e81))) (q (q (w 0x1d522bdc4350f21 0xf2c205457d92c2 0x1c022c0c703019a 0x16041f683a7072a) (w 0x35c38286ff058e 0x162e13384a28b03 0x160406b87050792 0x35c40f8b6881af)) (q (w 0x1b2206bc581019a 0x1a3a06bc0d70a02 0x14d40554501918a 0x33606b8711019a) (w 0x35e3e082e30735 0x3421cdc20110c1 0x2a6401940d18286 0x9045a783b28287))))))) (q (q (q (q (q (q (w 0x137c43445358792 0x163612080328b03 0xf4a2c8c3310065 0xf4e25c846b05b2) (w 0x26642cac8cd0e81 0x99c46689130e72 0x165e25c85710486 0x12e42b888cd0e69)) (q (w 0x173c24f87368b37 0x17541e585968b3f 0x1664066859b0b3e 0x124425c8571119a) (w 0x14842ea44918486 0xcc40787f30b32 0x6422cbc4b90ae2 0x1a4c47e81870a32))) (q (q (w 0x165421a88c50fa6 0x2f5c2cc82430b2e 0xcc40787370a9e 0x61e25c85710922) (w 0x90c0c3815707a5 0xcc25c8599000e 0x12e42b888cd0922 0x61e141832082af)) (q (w 0x61c0c8cacf0065 0x2f5c2a180e50676 0x100458985950e6e 0x55c17d87451512) (w 0x90c25c80cd0ae2 0x61e25c8b5682af 0xbee3a8824311d5 0x1a8407c88250951)))) (q (q (q (w 0x250412183cb11d6 0x55c1ca81870066 0x1d6c32a418785f6 0x61e0ab81870e8e) (w 0x1d1c3ad865502ad 0xcc608818685f7 0xc863f78698830f 0x90c07c891316fd)) (q (w 0x55c01980810642 0x99c06688090796 0x203c17d81870066 0x61e17d84b90ae2) (w 0xfc3a383cb1625 0x61e0ab8187089e 0x55c1f689a10ca9 0x5e410781f485f7))) (q (q (w 0x1142548127045a 0xbee17d81868643 0x21dc3a4846b05b1 0xd5216cc5990a42) (w 0x94a248c0cd1026 0x11ac58180d3177a 0x12e443b82d90e92 0x16641d18201098e)) (q (w 0x99c06688b300ea 0x34e3a883ed0066 0x3dc06983ed1105 0x131c2dd86790922) (w 0x334019820104ce 0xfb42cc82430746 0x19e40b6846881a7 0xc7c1be810d0d2a))))) (q (q (q (q (w 0x1d441e987490f2e 0xfb42cc82430746 0x49c38b416d8972 0x12e402281fb02f2) (w 0x16ec33c42538486 0xbec069816d04a6 0x61c003815707da 0x5b615684d481a7)) (q (w 0x29040a68a0f0f41 0xfbc19d8283041a 0xddc1d18b850b76 0xfc0b68749058e) (w 0xfbc321833a82db 0xc82106c3a307ba 0x29fc19d42538116 0x5b433c820d04a6))) (q (q (w 0x64401f87510746 0x2a2406684b9000e 0x34c17481870486 0x1cda069c1570746) (w 0x143c06e41578926 0x3760f38a97148a 0x2a5c11b80a30475 0x5b614980cc8147)) (q (w 0x8c453681b50e6d 0x1a5c12083310116 0x95c133826d0066 0x14842ea80d3091e) (w 0x1b4c0b686bf0b32 0xd045fc418781a6 0x182c319845513fa 0x123c07485f50be6)))) (q (q (q (w 0x23c43ab846b0eb6 0xa940f281dd03ae 0x1b4c0b685710546 0x61c3af84b501a6) (w 0x6d61e48737019a 0x6ec5af882d157d 0x90404581d104f2 0xf9401986970f72)) (q (w 0x1a7c1b283dd07f6 0x1cdc0da846d0b4a 0x2a5c24783c90e8e 0x34c369875b000e) (w 0x6d60c38589019a 0x6d446a873f0065 0x34c369816d0ae2 0x61c3af84b5019a))) (q (q (w 0x123c2828050836b 0x2acc5af856b157e 0xcc34b808b0e8e 0x99c136826b04ba) (w 0x1d7c25a81b504ae 0x34c2b88589030e 0x23540c84051819a 0x15c401f87370792)) (q (w 0x12c40124187819a 0x61e01f8737030e 0x5bc3f38a210621 0x15342c7850f0a1a) (w 0x2a5c4b185c50b8e 0x2f9c09f811e82df 0x9641318857079a 0x47e0f38a970402)))))) (q (q (q (q (q (w 0x1d1a0dacb270065 0x34c028844f030e 0x9945d7892880a3 0x1cb20c3c82304ae) (w 0xfc3a8420d96ee 0x83420982538e82 0x61e3b58201030e 0x61c07c88cb0435)) (q (w 0x80436e876b022a 0x3ec1b182a8830f 0x13dc231420d81be 0x271c551421b8826) (w 0x99419d42638d32 0x181c20d82631046 0x233c2d642638402 0x95c1328b351252))) (q (q (w 0x131413187391046 0x11e40c3820d0436 0xd241008ac10156 0xf2c2cc85710b96) (w 0x104c1c74187819a 0x99c39f420d882e 0x34c0c3844f0437 0x98e02880cd02da)) (q (w 0xf2c131840b0db9 0x240a131c0d300a2 0x1a820fec4a903fa 0x3ec07c89350996) (w 0x90420586dd03fa 0xf2c06682630066 0x5b40288187089e 0x133c06e426381a6)))) (q (q (q (w 0x7f206ec1e7148a 0x132c06e869901f2 0x3760f385210796 0x9b425387d30491) (w 0x37439c899904ae 0x266206ec2130796 0x2bc0f6801f04ae 0x12b41e580f90116)) (q (w 0x37436a86cf09be 0x3342b88af1005a 0x61c227858904c6 0x244c069800702da) (w 0x1b5200fc0510796 0x7c0198c1105ca 0x113c13183cb1226 0x34c0b68051030e))) (q (q (w 0xb0c07c81ae803f 0x11ac2588ac1090e 0x266426e83dd0daa 0x16241e588af0b4a) (w 0x113c120803304ce 0x99c404807505ca 0x33400f82410066 0x1440c3844f04c6)) (q (w 0xca00fc0d302da 0x209c3a4402d92ca 0xe7c1d540518ea2 0x5b6149821a81bb) (w 0x3320c3cab30065 0x312a0d7c01f093e 0x12c423580d30ae2 0x7c0d7874914d6))))) (q (q (q (q (w 0x34c368882303db 0x7f613380cd0402 0x7c06985710259 0x1640e581d2825b) (w 0x29a413c851903e6 0x249c38d8ab312a2 0x1a54045812d0ad6 0x162433c8a1901e2)) (q (w 0x90446a8bd705e2 0x15c425a81fd0066 0x7b4236801f000e 0x2602096c0d30da2) (w 0x1b44096875109be 0x4b60f6801f01a6 0x72e0788a530951 0x1ce2096c1af0259))) (q (q (w 0x1d240d7c03f004a 0x14141d2801e83a7 0xd742b8845283db 0x7b406986d50962) (w 0x11ac2588a2883db 0x145c1ae81ed0ed6 0x1dba0f6c0d30ae2 0x7b453581d383a6)) (q (w 0x7b600f812d01a6 0x74e09680d303a5 0x7b4069857108a9 0x74e0e984b108d6) (w 0xcc0f6cacf0199 0x11f20f9c12d0022 0x58403d80831592 0x80408a81691046)))) (q (q (q (w 0xa0c0e841fd952e 0x22c0da42498482 0x1d440a18694836b 0x9404680930da2) (w 0x394408414388da 0x34c26280cd04c7 0xcea16cc01f03e6 0x131403a82d9036a)) (q (w 0x34c066801f0286 0x94c0f980ab03a6 0x74c00f80d30286 0x1c4a0a1c1f30156) (w 0x207448a80af0042 0xcec07581ed0066 0x2ac01f874105b2 0x2062010c1f30286))) (q (q (w 0x4341498161132a 0x3340198241122a 0x7f4055875103ce 0x1cd40f382d90676) (w 0x1314010874d0ea2 0x2ac0e980cd01a6 0xa2a010c14303e6 0x235412082b90ada)) (q (w 0x11cc151803304ae 0x1b443a881e70526 0x2ac0a18021004a 0x34c00f857103e6) (w 0x860e9846d019a 0x131422182e11301 0x2a2412081908157 0xba40e980ab0ea2)))))))) (q (q (q (q (q (q (q (w 0x34c09680210792 0x2bf2055c01f019a 0x2cfc124414387ba 0x37c072833b0fa6) (w 0x2074544852d1022 0x2ac01f81ed0066 0x74c23680cd003e 0x841e482e9098a)) (q (w 0xc6a00fc0d3025a 0x17b437040218016 0x26c0148b4e8157 0x9b434a40cd931a) (w 0x4b61a7829a81a7 0x1284487825711e5 0x2b4a0c8c2c71102 0x6d628b85190a2a))) (q (q (w 0xdca0e9c5550595 0x74c05141ed8272 0x86434a41d3846e 0x14344dc41f38eaa) (w 0x866616882083fb 0x87211fc23f0065 0x8041dd88150186 0x2b44364421d84da)) (q (w 0x92600f84228483 0xca129c30f0b59 0xa640e742b994f6 0x251c4fe852b0876) (w 0xa662c48bc31212 0xb2e36780030da1 0xc9a16cc3a11861 0x112445742e18006)))) (q (q (q (w 0x69c5e242e584ce 0x10ec5f580e113ce 0xbb43c842f18652 0xb2440a82f105f7) (w 0x16240198267115e 0xbd433783cf00ca 0x1b2c22d8387071a 0x13ec1d187c50db2)) (q (w 0x1b4c07983590dc2 0xbd621682fa85e3 0x3cc1ac86e105e2 0x2ac40a42f18da6) (w 0x26604c803285f7 0x296a045c08b0065 0x157c2b685830902 0x14d406687bf0772))) (q (q (w 0xc3e1f0844c819b 0x1b44188c49f0d91 0x24416b431b8dc2 0x269429742d7878e) (w 0x7439e431f8a1e 0xe2441f43218f06 0x73c1bb81de864f 0xdc418043318fce)) (q (w 0xe741e04349864a 0x60c18f82f705f2 0x2a5c01c8b6f0b12 0xcc41b88c188307) (w 0x2dbc0c189b916c2 0x1d520c1c6e7152e 0x6a61e3893f0352 0x2bc12b822f0489))))) (q (q (q (q (w 0x1d4421e80290d7e 0xf1c0a983590826 0x105406942f78122 0xbdc3aa853d102a) (w 0x6a4005856d0526 0x1c04007809105ae 0x10b41e783070e2e 0x3cc1e3857307a2)) (q (w 0x48c01941a98872 0x8b611680328247 0xca115c22b0065 0x8bc01940938126) (w 0x8c61188032845f 0xca17bc78f0065 0x23c0194095812a 0x26e04d8032811f))) (q (q (w 0xca11ec23d0065 0x83c0194127824e 0x9ee13d8032841f 0xca094c1290065) (w 0x84c12241318262 0x4ce1098132848b 0xca141c2830065 0x9e401943078a76)) (q (w 0xcc6407803284f3 0xca1aec9230065 0x20f401943639232 0xdf6481803286e3) (w 0xca1cec92f0065 0x262c01943a1924e 0xeae4b48032874b 0xca1e0c95b0065)))) (q (q (q (w 0x215401943cd933e 0x7460e88032879f 0xca1e9c96d0065 0x18c401943e59516) (w 0x108e5a380328817 0xca224caff0065 0x2c7c0194453988a 0x11ce529803288ab)) (q (w 0xca23cc9850065 0x11c4019447d8ee6 0x120631a803288e3 0xca248c7d70065) (w 0x11a401944938faa 0x1286449803288d3 0xca256c9150065 0x29f401944b1965a))) (q (q (w 0x12e64448032896b 0xca262cb190065 0x84c598418b8316 0x17e02f8032898f) (w 0xca26acad30065 0xf640194425884a 0x45e08b803287b3 0xca145c28b0065)) (q (w 0x3f4019406f80de 0x13de355803281fb 0xca295ca5b0065 0xbc019431d863a) (w 0x149e2938032805f 0xca261c4c30065 0x4bc01940db81b6 0x6de10981b6825f)))))) (q (q (q (q (q (w 0xca032c0650065 0x2d3c01940118022 0x9ce13980328427 0xca04fc09f0065) (w 0x1e14019449b8936 0x14be57880328a5b 0xca0e5c1cb0065 0x6d401941918322)) (q (w 0x14d64c48032836b 0x2e2a019c0cd0065 0x1b2066c2d10ff6 0x7c39d42d18716) (w 0x4b43c8438b8e86 0x1d2a096c5890b86 0x160229dc38b007e 0x22445f487e7059a))) (q (q (w 0xf1c21442cd89be 0x76e12e81da8853 0xa0614083db0bc5 0x20221edc0911169) (w 0xfa400445438d9a 0x2640a89470f22 0x9b400483fd1029 0xa665ad82988013)) (q (w 0x16243c881a11789 0x23c11e82308a9f 0x71e01f81c68ae3 0x8b22c0c0fb08e5) (w 0x13b4351458f8ac2 0x15cc0a487508b2b 0x173c2be87508b2f 0x163c297457d8b96)))) (q (q (q (w 0x302c380459b8b1a 0xdc00f874b03ca 0x10c13a86790da2 0x11943d28678806f) (w 0x1a54132880a84eb 0x22603a808904e6 0x167e1e5824314de 0x99c34a85490ea9)) (q (w 0x13740b1825704ca 0x16345374197832e 0x2e2438045498796 0x1b442d0c01f0e96) (w 0xdc04485490b3e 0x15f40cb8700806f 0x1d2400f874b0da2 0x9d403a820a8113))) (q (q (w 0x90c1e5826709be 0x1a520cbcb230ea2 0x13742d8841b154e 0x290c39a855b06b6) (w 0x65c3aa816b0b96 0xf2c04482430e02 0x1d4c00f874b0e92 0x119457786788113)) (q (w 0x7c3a585070796 0x9cc2c68b230ea2 0x173c283875082d7 0x1d2c2b0852f12e2) (w 0x14aa0cbc3cb003e 0x5ac368819704e6 0x1c042c68749006e 0xda201bc7530112))))) (q (q (q (q (w 0xdac3a885070526 0x1d2c38081410796 0x216c2c64089803e 0x1d2c38081410112) (w 0x1d4c01b86d1003e 0x5ae15683068113 0x1c042e58ad10ea9 0x90c25f87510b0a)) (q (w 0xf2c01b80891646 0xde3a9801f0e96 0x4dc07383550cf1 0xdc3a3885b1572) (w 0x1d4c0b587530526 0xab40e440898b32 0x2f5c1f685fd0252 0x7c044855d0b06))) (q (q (w 0x130401b87470486 0x9fc23e40898ea6 0x90c466873502d7 0x1d4c26080370e8e) (w 0x72623e8748832f 0x90c2cc85d50112 0x9d601b87470ea6 0x9d439a842300dd)) (q (w 0x65c2b0855f0486 0xdc2ea80890e92 0x284213ac7530b32 0x1cd4075808d104a) (w 0x15d413a827f03e6 0x2243a481970abe 0x90c01b87470baa 0xd4a044c5990ea6)))) (q (q (q (w 0x9fc3a887350982 0x1d4c00f874b15a2 0xad20cbc0370e8e 0xd4c0f9c59b0abe) (w 0x9d65e5809310e6 0x9d439a84b10391 0x1d4c1218089032e 0x21d2044c0370e8e)) (q (w 0x1220cbc44900ea 0x16ec228867906ce 0xfbc072819706e2 0x1d2456784c50d2a) (w 0x1ad43e6860914be 0x1d4c12180370e8e 0xbdc38b40498746 0x90c53f86950506))) (q (q (w 0x1d1c02487510ea6 0x3ac2484197806e 0xf741f786950116 0x90c01b8747032e) (w 0x1d5456780490ea6 0x24438b40498112 0x65e02280f1015e 0x19e20e4c1eb16a5)) (q (w 0xdc3a381c9032e 0x257c3a882430a0e 0x1d4c00f874b0eaa 0x2240248bd70e6a) (w 0x1612024c7010ea6 0x172425d8a5f1796 0x37c29f87008113 0x1b44078867903ca))))))) (q (q (q (q (q (q (w 0x16843a941978092 0x1c020e4c0490da2 0x9d601b8747151e 0x74408683dd0f91) (w 0x65c14184ad0116 0x1d4c02481c90b1a 0x95c01641d18e92 0x74434a83ef04ea)) (q (w 0x1d2416380370e8e 0x1242c887350112 0x16343a887550b92 0xca044c7530392) (w 0xfb43e9873517ae 0xdc3a383dd07ea 0x7463a9858d0092 0x9d60ff8b910e01))) (q (q (w 0x27a40c342ad8da2 0x1d4c0e481d10116 0x124368808904ea 0x61e3a9801f0e96) (w 0x34c0e481d11029 0x1a52044c1870112 0x7fc11c418781ca 0x7242c6819706fa)) (q (w 0x7c3a586d10282 0x1c0438b80490ea6 0x1c5c156839c832f 0xef402886950116) (w 0x7c3a5819717ae 0x12429087530b1a 0xdc3a3808906ee 0x219404440518392)))) (q (q (q (w 0x3941f780370e8e 0x28c20cbc0370e8e 0x7242c684ad021a 0x1b4402887550112) (w 0x1c043a9801f0e96 0x16bc01940898092 0x2f5c2c880930572 0x22434a81970e6a)) (q (w 0x7242c680510eaa 0x25a019c0490ea6 0x1c5a024c1310082 0x22c05740518262) (w 0x9cc160822c8113 0x8ea028c0510e02 0x25e14983730282 0x820cbc41308b1))) (q (q (w 0xc8c19f4021873e 0x74616c82a48393 0x7418283dd05f5 0x8e607d86d105c2) (w 0x3ec11c84150609 0xff41f485388473 0x94415281e1102a 0x1b2c36c80ab01c2)) (q (w 0xb8400e868b0682 0x2ae11c866f0da2 0x105422080ef0a79 0x1b4400e85730156) (w 0x1b4422182f08157 0x841d941e18156 0x13ec3cf83b9065a 0x174423140218156))))) (q (q (q (q (w 0x742b980f90473 0x1b440f080ab09f6 0x3ec11c42518042 0x8405584fb0ae6) (w 0x1a2c1a3866f003a 0x1b7436882e104a2 0x162406b402183c2 0x861e380208157)) (q (w 0x84369831105c1 0x35e218830e8043 0x1b420f0c41f1459 0x90436b40218042) (w 0x8e601086df003e 0x1b7c2e783c51501 0xe0457642418042 0x1b742e7824109f6))) (q (q (w 0x8436f83c50472 0x172c2098a808473 0x1b7c1e28239013a 0x1ff436b42398042) (w 0x8e436988b7003e 0x90601086df05da 0x1b742e48aaf0b21 0xc6c07282ed0482)) (q (w 0x8436f82390da6 0x9040f786dc84a3 0x94434584210da2 0x1b7c11c86d30636) (w 0x172402941ef8042 0x8e4369831b03de 0x8436f801f0dae 0x7c27840538da2)))) (q (q (q (w 0x14c21680210dbe 0xd842a041ef8da2 0x13cc111867506ae 0x1b742e480530976) (w 0x9401086df03de 0xbd402940218da2 0x51a010c0210dc2 0xa546324053806a)) (q (w 0x7be2e6845e828f 0xa92111c34506f5 0x2040ce4239892e 0x2a942ab836e833b) (w 0x8416540818102 0x1b7c12486ce8483 0x8636880210482 0x251a120c8df038d))) (q (q (w 0xcd406842498a26 0x241a068c4270672 0x71a128c2a91322 0x20c0664273893e) (w 0x153452785b68107 0xbbc52540cd8b0e 0x18a447f80010026 0xe5c184861f0c02)) (q (w 0x292a009c553111e 0x83213ac3010686 0x1104515420d880e 0x1c7c00f80be855b) (w 0xad609882dc817f 0xc2c215805d0331 0x2a5c140861280bb 0xae608887c88503)))))) (q (q (q (q (q (w 0x8fc59183ab0801 0x8c4093834a8583 0xb2e01f823d0816 0xb1c016814f06c5) (w 0xb41658734805b 0xb0429984db047a 0x16d42b283e4805b 0x136a016c02d0826)) (q (w 0x4a0a7c5cb0596 0x64c2e187a30a1a 0xf741fc884f019a 0x8f4240852d0676) (w 0x1cd43a68751058e 0x2a5c2998293029e 0x4e01685cd02a6 0x8f4145856d07c9))) (q (q (w 0x2b2a009c0130826 0x1a8c19d802d847e 0x94c22b8472829f 0x834292805780ae) (w 0x2dd45a583830712 0x19e4022805900c6 0xa9415180e103aa 0x95c34a80f30526)) (q (w 0x1c1b8823d0506 0x83402b423f8026 0x2d2c1c18389064e 0x7d402c806316ea) (w 0x9ec00e8677008a 0xfc1b8823d0506 0x136c1e3846480af 0x16611e86850fbe)))) (q (q (q (w 0xf2c33b840b08c9 0x38402b8059005a 0x2a4c01f823d01be 0xb6009823f000e) (w 0xb419d801d029d 0x4e0098283047e 0x1f2016c2910f65 0x6b2002c201000a)) (q (w 0xf1c04683b306b2 0x4a02bc0f90836 0x2e544204013959e 0x16620981ab0b6a) (w 0x6bc031cc1f0715 0x8401b803f004a 0x9a40e940378026 0x53e01f88cf00fb))) (q (q (w 0x264c0b082f909a5 0x15ac086817f050e 0x8c4249831d03fe 0x95c0f38a970456) (w 0x10e40a783d30816 0xaa412b8b6f02de 0x13243a081e70d7e 0x25dc2cc83210ae6)) (q (w 0x53e010803f0526 0x28bc2a3833d05e5 0x7540f28677071a 0xa0c15282a301be) (w 0x841e984d504ae 0x1720bfc5cd007e 0x19dc07d81f913e6 0x233c28a85450702))))) (q (q (q (q (w 0x17340da817f0836 0xa4c003818b029e 0x8414b8c1f0a06 0x17601f80370026) (w 0x53e2e680a51705 0x53c3a0807d0d7d 0x14542a286770882 0xa4c2cc8321119e)) (q (w 0x12e20a7c03f0042 0x37c03e833b0fa6 0xc840f386bf0552 0x8414b82930b32) (w 0x1f601f80370026 0x5fe04580f90971 0x17a41c680ad11c5 0xcec2a2867701f6))) (q (q (w 0x4942e684d502fe 0x1c02e814f00fa 0x4c01082970526 0x140c263803f006e) (w 0xa5c0108443183e 0xa0202ec0370026 0x47c12c89cf1146 0x20c358840500f6)) (q (w 0x5a41f3816311f6 0x1d34010820117b2 0xacc43b407b858e 0x1fc134825b0192) (w 0x9d4255837e80fb 0x18ec2f180390602 0x26cc3e44083858e 0x28140de80c3040e)))) (q (q (q (w 0x7740f280831356 0x120c03f8079152e 0xa5c3a6807d0886 0x20e01b80130042) (w 0xa4414682b90501 0x206c0f386bf0186 0x1e403f807d0106 0x1d3400982970042)) (q (w 0xa341404079806e 0x9d203ec2150522 0x1f40f389d302b2 0x28fc44784750222) (w 0xeb42a98399072e 0x5fc34a80790326 0x1d3439a82c700f6 0xa5c2cc8a9700ba))) (q (q (w 0x17601b80130042 0x7943a88ae90cf1 0x9f402c407983ce 0x1661e385cd06b2) (w 0x31c062832b0535 0xaa40d4874f0d2a 0x95c149816f00ae 0x1e402c87510906)) (q (w 0x2a5c02e801d0e9a 0x4c01082970886 0x6d42814013806e 0x19742e6838d0a8e) (w 0x79c14f81250f76 0x74359859903aa 0x102c1174037807e 0xa8c11b825703fe))))))))) (q (q (q (q (q (q (q (q (w 0xdc0b0810d0526 0x5243a04037807e 0xfc070833b08a6 0x15c01b867680af) (w 0x15cc009846d159e 0x140a01bc01d007e 0x152c28284af09b2 0x19dc2e6838d0a8e)) (q (w 0x79c0f281250f76 0x4c236859903aa 0x48202bc03f003a 0x3a448382690272) (w 0x177c26385ff0bee 0xf401d80390bc6 0xa8c32e80370a06 0x15c14989770552))) (q (q (w 0x4c2368443152e 0xde01f85990642 0x131c09485710a4d 0xa4c151803984ae) (w 0x15e00e84430966 0x2c3c48e851f0a29 0x100c3a040598b9a 0xb9c151825700b2)) (q (w 0xdc01080570a06 0xa4c00e803f0026 0x11c033838e80af 0x149c42683390046) (w 0x19dc263812908e2 0x12cc144874103d6 0x74359844308d6 0x140a023c1d5007e)))) (q (q (q (w 0x15c14f80470296 0x11e00980370042 0x11c4011823d02f1 0x12cc26385270252) (w 0x17343a081650a06 0x15c0ea829f008e 0xdc010801d0886 0xa92023c03f0026)) (q (w 0x110c25982930072 0x5943a04039803a 0xa4c152825700b2 0x8402380390a06) (w 0xfc009801d006e 0xe657284da806f 0x16d2012c0450049 0x2aa01fc5b312fa))) (q (q (w 0x10ec1a64047978a 0x138a02bc2330a22 0x288c37f40598526 0x19e00186fe80bb) (w 0x1c0203cc0d101b1 0x40a03dc6ff0006 0x17c4317846f1242 0x135c5418847115e)) (q (w 0x2d7c1ca82670b12 0x1fe2b9803280fb 0xdc2041c0130e01 0x7542a380810a36) (w 0x112c34a83810556 0x173427986b50836 0x10b445340ab84ae 0x92c504838703de))))) (q (q (q (q (w 0x30e52485870b26 0xd642e687350156 0x30e2e680c28157 0x19e4179819d06e1) (w 0x112c34a838101c2 0x30c1ee841b082e 0x1ad405583590e6a 0x1c02055c0f304ae)) (q (w 0x1a5433c85450526 0xce409740c38042 0x16c0fc819900d2 0x3cc04080c305e6) (w 0x158c20b8a130d6a 0x147c1c0841b0d2a 0x173448e8b0f0896 0x13cc05585370e6a))) (q (q (w 0x281a040c08300d3 0xc240e881db134a 0x39c1ba80d70c56 0x5e401040838b12) (w 0x30e5d883a88157 0x8aa062c1290041 0x2a41c540c78ace 0x10ec1198ba88193)) (q (w 0x35e054870681a3 0x10a2074c1630c91 0x5d40104103811a 0x4861a78372823f) (w 0x154444e8129957e 0x52e16d8690825f 0x3420a7cacb0675 0x2e8c42c40d185c6)))) (q (q (q (w 0x117c11383dd053a 0x10720acc0df06ce 0xada0b0c701003a 0x2dc0104163800e) (w 0x7438f80bf12be 0xc6418984a90e2e 0x2de3258007061a 0x13dc38b801d0e61)) (q (w 0xaec3258163016e 0x71c19040b7800e 0x596281853a817f 0xab204fc0a1013d) (w 0x45c23c40a181ea 0x45e2668a2481eb 0x20b20b4c2670849 0x2d7c0e3416f899e))) (q (q (w 0x5e628781fc82eb 0xb220bfc2670415 0xbac02b418b8b12 0x3fe08980fe80af) (w 0x1614089c2430041 0x67626080208327 0x820d4c1f70041 0x12fc01041238246)) (q (w 0x6b625e80208357 0x820d7c4b30041 0x7ec01041b5896e 0x7460f88020837b) (w 0x82022c0450041 0x49c01040438086 0x5360a68020824f 0x82095c12b0041)))))) (q (q (q (q (q (w 0x5dc01041d3847a 0x5de0a988aa8043 0x4ca09ac1530269 0x54c122413382a6) (w 0x76e001829882a7 0x25a0a4c5210291 0xc641c74097840e 0x1c18680b70626)) (q (w 0x31424440b78c96 0x137408682e483bb 0x12240d9813283d7 0x6b424441b3890a) (w 0x7c649d871683df 0x1c5a0fac267016d 0xfd404341f79242 0x7dc0388883010f))) (q (q (w 0x28e440488470236 0x1c605b83a30402 0x46e2fc88430441 0x6b40f781eb0909) (w 0x2dc15e81630952 0xedc0a1871683d7 0x2340a1c2bb02c6 0xde405b80e3001a)) (q (w 0x1c432840e38cce 0x7ac324865903ea 0x1b40dc840e80e3 0x23407b814306ce) (w 0x6f4022880d001a 0x12a403881b501c6 0x110c0f585730b32 0x87405b406d816e)))) (q (q (q (w 0x197c082800d0ca2 0x36003816300da 0x6461a80870cbd 0x8842ab8205078e) (w 0x208c251861505fe 0x661d180b7022a 0x137457c884302fd 0x192408d810d0916)) (q (w 0x1c13382bb0032 0x3405b82bd02c6 0x127c328400d8e2e 0xed438b83c70cbe) (w 0x58c04980070576 0xc3427780b7001a 0x3600383130632 0x44c0ce83cb11a5))) (q (q (w 0x194413987168033 0xc34036c18f0e26 0xc642cc81630576 0x1cc400c865f000e) (w 0x1c605b84a9001a 0x1c5c32f85e10e25 0x7c32c83cb0792 0x3a2043c00d0e62)) (q (w 0x163432881b304ce 0x1cc415e8163016e 0x197a071c071001a 0x38c2c285cf00da) (w 0x2dc2cc81630952 0x1c18c830d0576 0x1b6043800d0e62 0x1b425d81f10c91))))) (q (q (q (q (w 0x196403881410952 0x19440068731003e 0x1b64d2813c801b 0x8ec10381c5025d) (w 0xffc0df4071846e 0x1c2043c451068a 0x16241498abf1406 0x2de01b845880e3)) (q (w 0x1dc2071c1bd05a1 0x1f9a074c77f003e 0xfc421b8445063e 0x2c00641158b12) (w 0x1c043ce87068017 0x4be0c687548237 0x4f6272862b077d 0x50e20f82d50771))) (q (q (w 0x6bc235812b1159 0x5fe0e982308257 0x14bc04981f30b09 0x6740c9418f8b1a) (w 0x31422a41b38b92 0x23c09382308373 0x7c60a8758811f 0x1d44048092837f)) (q (w 0x37c55c858e838b 0x28441da894513da 0x15840b48293038a 0x6cc45e87630abe) (w 0x44c0df875f033a 0x37e23683a30e06 0x1084057843d0019 0x1d8c34b87b9011a)))) (q (q (q (w 0x44c404826704ca 0x37c3ab41698e06 0xed416d865e81bf 0x37c0d588bd0abe) (w 0x5a6089816900ea 0x37c0d9c1ab0371 0x7c57a40df82d2 0x37e06f81698e6e)) (q (w 0x5460558151023d 0x37e06f83c902d1 0x71a0b4c1a90155 0x27ec5c8407d80fa) (w 0x7c3ac80df0e06 0x1c0c38c805881bf 0x37c3b084590ec6 0x58c0ee41a98406))) (q (q (w 0x58e23581af0256 0x6e614981190161 0x7940a481ed02bd 0xd242a7403d807a) (w 0x5262c4850f0306 0x1d7c1c287c30cbd 0x7845ef805b0292 0x1ee4273803d0cf6)) (q (w 0x95c136825d0d2e 0x68421d81630372 0x24c14987cf157e 0x1d6c38c87370352) (w 0x1c0c10187590b12 0x37c3b084590ec6 0xf606f87610006 0x13a426f8bc50169))))))) (q (q (q (q (q (q (w 0x2d61a886630b12 0x316c08c84e902dd 0x162455f818104ba 0x4640c583728293) (w 0xa4c2c481a1157e 0xec4086817e82c7 0xdcc05a832508f6 0x10ec2c481a10a9e)) (q (w 0x2d42878070816b 0x95c13686970116 0x10e421d814902c6 0x6a414987cf157e) (w 0x80c381803d0eae 0x1d8c3ad87190b12 0xf606f876108b2 0x123205ac2610d39))) (q (q (w 0x9220a4c26d04ba 0xe040054163852a 0x42c220800a82ff 0x6a6021800c8303) (w 0xc220dfc03d0e8d 0x67c3be405580aa 0x6f402280aa833f 0x95c03a8078838b)) (q (w 0xafc19c8885075a 0x6a4055407987da 0x74c0d6846903a2 0x15b411740ab818a) (w 0x7ae0e9805083bb 0x5a20f6c05b0015 0x3e404441698246 0x7be0d480ae8113)))) (q (q (q (w 0xac19b8af30461 0x6bc06284870912 0x534010402b88d6 0x28b2010c1b503a2) (w 0x24e411741d181ee 0x130c06d4095812a 0x7c662e875c81b7 0xfb444282d30b4d)) (q (w 0x1134111845083e7 0x43411741f5855e 0x7d20fbc15b03fe 0xd4432781f30542) (w 0x269c1f689a30bba 0x7ce1f689c103ae 0x9b446283f5010d 0x12c071408781ca))) (q (q (w 0x246048800c8097 0xbf2071c0f71601 0x7b403540318062 0x2a035c0ed01c6) (w 0x2c0403580e3870a 0x208c08b406b837a 0x7645a9411784be 0x3b403541bd8a1e)) (q (w 0x3b60e0837280d7 0x1bfa0e0c08d0d35 0x1343ac41d99712 0x7b656886fe809b) (w 0x7d61c183890015 0x12a0fccb890d1d 0xfb43a0404b808a 0x1c0cc41fb8f12))))) (q (q (q (q (w 0x7f600382788333 0xf3a101c00706e1 0x1c1b64205800e 0x83600383c08417) (w 0x2aa081c0070205 0x8a42d14007800e 0x4f2055c589102a 0x10bc2198c1903be)) (q (w 0x4f613381e706ee 0x2ba035c04500d5 0x2fbc22d41df8122 0xb5c013847f092a) (w 0x41420a80f9078e 0x3841dd4027811a 0x1a84054869a842b 0x2a45488706843b))) (q (q (w 0x8860198b55003e 0x8741108a910e19 0xf40198b55003e 0xf240ef421d8066) (w 0x6020efc0450226 0x2b2a110c4630822 0x6ac0c942238226 0x88c20e80130796)) (q (w 0x7d41c842238b96 0x5f42318b77065e 0x104c5658315014e 0x5940bec3cb014f) (w 0x89e5aa85cb003e 0x10720bec5cb02f9 0x88c113817d1712 0x5f62218b55089e)))) (q (q (q (w 0x3cc0ef82150cfd 0x7c38382410e76 0x3cc4a2865083bf 0x15bc0d58113117a) (w 0xf140ef82e715a2 0x2b4412086fe8447 0x77e0ef8223044f 0x5b600f816d0e0d)) (q (w 0x42c0fa822117a5 0x19420fac0f3078a 0xb0c04880af0082 0x206c070867303ea) (w 0x9942218ad101e6 0x5b60b683c50b32 0x9040b682270e75 0x2d5400f817d03be))) (q (q (w 0x1d020b6c033043a 0x113c0e385cb014e 0x29e5aa83cb0886 0x1a0a05dc2150175) (w 0x2ec08981f509fa 0x134405d82c30796 0x16645aa83cb0886 0x874019816d014e)) (q (w 0x53a053c16d0e1a 0x2ee221844f0fa2 0x2ec00f81f90d35 0x2ee053821d16aa) (w 0x7c34d8ad10d41 0x29c05d8b550d1e 0x2ee0d481e8814f 0x7c0e081130792)))))) (q (q (q (q (q (w 0x1fc054814f8172 0x5b60df8b55014e 0x1865aa801f00c1 0x6fc5aa807f0152) (w 0x2ee08980ba82fb 0x20cc38641df811a 0x1d045e681df03d3 0x7c0be87750ebe)) (q (w 0x2d5403f81c7014e 0x274046831482fb 0x64c0d5801283bf 0x7d637f83cb0b96) (w 0x1340ef86ff1712 0x71c0be8443013a 0x29c5aa801f00fe 0x5f61e48b54809b))) (q (q (w 0xddc08784e51831 0x1c1a0efc96105ce 0x4f600f8a97027a 0x86c60c828d07ed) (w 0xd0409e87690e0e 0x3741bb81430016 0x2e400f81c10eca 0x3209ec961152e)) (q (w 0x77c4bd83dd07b6 0x258454b8b890e0a 0xcc0be8c51027a 0x6fc0b68b55009a) (w 0x2ea09ec0a70746 0x29c04683a3179a 0x1dd40f4813d16aa 0x4f40df8033003e)))) (q (q (q (w 0x44c08140bb96aa 0x4f605d80a716aa 0x15e424382cf0265 0x3743128a5d16ee) (w 0xf1420a83b30ad2 0x3745c4876481bb 0x3e40828103036e 0x258420a8599011a)) (q (w 0x6dc06e4133803e 0x3e408281030e0a 0x25840998415011a 0x2d540268599027a) (w 0xa12099c0a70176 0x41408181b701ba 0x166409e808d01f2 0x29c05d8415009a))) (q (q (w 0x1d445aa801f0eea 0x7b439d40a78266 0x1340538b55003e 0x2a5c03e8706809b) (w 0x134080801f0ee2 0x1dd2026cb550066 0x29c3a0801f0202 0x1365aa804d0ea2)) (q (w 0x42c0c0890b0015 0x1a6a03ec3c506be 0x1cec0a787071522 0x64a053cb55003e) (w 0x20d401940bb8792 0x7c08d40a7814e 0xcc21a883316aa 0x1bfa030c0a700c2))))) (q (q (q (q (w 0x29e00f873b1066 0x1f206ec445021d 0x13403ec5cf01e6 0x42e03081bf16aa) (w 0x6400f81d90e75 0x6fc085804d16aa 0x9fc0e3406180c2 0x2a085c03300c2)) (q (w 0x118c5bb8387087e 0x71c1fd87b908ba 0x173c1ee803300c2 0x6fc5aa83cb009a) (w 0x17f40e3404d8216 0x136026803300c2 0x251a030c5030ef1 0x69447a87e70386))) (q (q (w 0xb9c02b8a0d02f6 0x13ac0c640b5816a 0x2d6c3ad410b84e2 0xe1c0bf410f899e) (w 0x4ce0b087108237 0x9dc50d83030c55 0x279a09ec0e5143a 0xf8450587e7088e)) (q (w 0x2aa0a1c589125a 0x18ac0a18c31109e 0x283440a8163016a 0xc173805702f6) (w 0x3720a1c267009a 0x1e744908883032a 0x376026800305ce 0x283405a80c10155)))) (q (q (q (w 0x99c026800300ae 0xa3c1948046816b 0x2c40c688150316 0x5e408a88588183) (w 0x4564a387910ff2 0x53e19284e91399 0x5b60df80810ea9 0x1c0202cca9700b1)) (q (w 0x42c060417b959e 0x31d454b82670e0a 0x1c44026817b003a 0x1ec026817b003a) (w 0xba20becacf009a 0x16602c817f898e 0x148413388630319 0x1340bd801d0e22))) (q (q (w 0x5fa0c0c17d159e 0x60439c817b1822 0x1340bd800302fa 0x2f3c01a803082fb) (w 0x160028017002a 0x5603a808d0a85 0x5e0be812b0019 0x5c02c807b0099)) (q (w 0xc6383801782f6 0x216c01683e70009 0x80400a88471012 0x1dc454b87650062) (w 0xf427a83c70a06 0x5ec00b806104ce 0xb6c0064005809a 0x1c1c1008ad7005b)))))))) (q (q (q (q (q (q (w 0xf1c0308267000a 0xf4026801709ea 0x4ac328400582f6 0x42c60880c0802f) (w 0x5c382813304ce 0x742478c75152e 0x5e567804d0e02 0x5c567827f0dfd)) (q (w 0x2b3c099848f000a 0xc63838017809a 0x1f9a01aca9701b9 0xd402b84eb141a) (w 0x99c01888af13b2 0x31d40e68323093e 0x13400e8a97086a 0x2145f540318b12))) (q (q (w 0x1334194843b0872 0x63440a8791054a 0xe8c1498267152e 0x50c05a81a6806b) (w 0x99c01a8709031a 0x1654b8031000a 0x14030819b0265 0x4b2002c04d002e)) (q (w 0x1e4419483d1088e 0x2a5c152818d102a 0x1c0414982670e9a 0x2b3c0994005800a) (w 0x160268005002f 0x14018cacf00f5 0xd61998005809a 0x45a00bc0170099)))) (q (q (q (w 0xa3c1f081790f5a 0x10d440a818d0646 0x7342c4857b16b6 0x1c041338005152e) (w 0x1a6202cc017159e 0x3401181050d22 0x3fc03b87b9015e 0xa441468847021a)) (q (w 0x99c1cd80150b16 0xf1c2cc80050436 0x15cc6288153037e 0x1640268017000a) (w 0x2bc020800c802b 0xd433980fb0122 0xf1c00a81030d1e 0x15cc0a98059037e))) (q (q (w 0x132002c04d000a 0x1d42002c0050062 0x784005401582da 0x283447a401789ce) (w 0xe845634023974e 0x1406281ad03a6 0xd628384608063 0x184235805f0e2d)) (q (w 0x7ac27981331542 0x1060028011003a 0x175c1548479030d 0x13600284430526) (w 0x16600282831559 0x1d440f385730099 0xf6c106404d803a 0x6fc0cb83c700bf))))) (q (q (q (q (w 0x7ac0998041009a 0x1060028011003a 0x1e82026c0050365 0x1ddc28281af029a) (w 0x10d405482930b8e 0xf92030c0050406 0x1c3c03087610826 0x8b4118804d0f0e)) (q (w 0x3140e980310426 0x2572018c0050126 0x27b40ae404d81ca 0x20cc27987770312) (w 0xf240c740618062 0x1c3a03ac0050b92 0x1a8a030c07500c2 0x175c1bb847902ce))) (q (q (w 0x18421a84430f0e 0x72c33f4077800a 0xa4c419877512aa 0x35c3864085800a) (w 0x7c1e4858d010a 0x14018806100ee 0x104c02f40318066 0x1401881bf078e)) (q (w 0xc600280110082 0x26414181dd0749 0x1ebc02c4041800a 0x17e00280990842) (w 0xc2030c00503d5 0x2360308077893e 0xf1c109802d06b9 0x14062809303a6)))) (q (q (q (w 0x1c5a016c08d037e 0x5c02d83850f86 0x148455080b104ae 0x225c3ec8093152e) (w 0x1414985891432 0x45412e86be811b 0x19e40d0808d0ea2 0x1d3450c88970d2a)) (q (w 0xb42c48a970526 0x25c11a40b58062 0x251c5ff81410a26 0xa4c2c481a10682) (w 0x3e420a853c81af 0x10b406b81b901a6 0x1941ef800b0f22 0xa4c3a68747078e))) (q (q (w 0xb454b80310b32 0x2d600280b50126 0xdcc09c81f71041 0x68412b825d01da) (w 0x251c2678aa10162 0x141498589152e 0x2c1a0852101af 0xf1c04983df00ca)) (q (w 0x14c206ec0050062 0x2ac40ac825d1372 0x10e428781e70552 0x1e444a380d7085a) (w 0x2a5c2cc80dd0ba2 0xf7c032800b0682 0x1dc01e83c70126 0x2d400282930062)))))) (q (q (q (q (q (w 0x141c0ed400b805a 0x81c11b402d952e 0xf621c8a97039e 0xd240c682470305) (w 0x16243c8803d09ca 0x2a5c0ed850f16de 0x8dc09c8c58807b 0x4a424e40778476)) (q (w 0x2d62c4852913ce 0x2a5c3158b2f00ed 0x1de37380a3058a 0x7341f0879d02dd) (w 0x2d6c191844d04de 0x12206ec589086a 0x26e460c4049800a 0xf742dd867281f7))) (q (q (w 0x3405283db0092 0x2a5c0df80870d1e 0x3f2024c00b0062 0xbc1188213019e) (w 0x34098809f05b6 0x6fc043868f0092 0xc40058093152e 0xb6c106402f800a)) (q (w 0x141e38105082a 0x1944098814a8093 0xbc1e380491292 0x2c01885990126) (w 0xbe03f800b800a 0x12600284150a69 0x3cc057809f0019 0x127c04980df0b1a)))) (q (q (q (w 0x14017800b0062 0x1942017c00b0792 0x2c40f84bb07b2 0x110c2ea4087800a) (w 0xf240c780310b32 0x1401780870016 0x2bc04f86508063 0xf2401881bf01e6)) (q (w 0x2c017881f0126 0x140e9400b800a 0x340218150805f 0x47c0a682028063) (w 0x340188043011e 0x96c02a4043800a 0x2d4c152843107e6 0x3942e3839308a2))) (q (q (w 0x1a4c48f83770526 0x2a5c39e87410dfe 0x17408c81fa80ab 0x26aa02ec599102a) (w 0x238a043c0e5027a 0x3c410581d101c6 0x24e00282830116 0x1e41f6852310b1)) (q (w 0x14221800b0022 0xa0c108815c80f3 0x22c03c84f309fe 0x2a84043874b0d2a) (w 0x1d3424c867901e2 0x2a5c00587010e6a 0x28a03cc00500c2 0x1d040fd81f303e2))))) (q (q (q (q (w 0x1740d0825d022a 0x4ec23682930b12 0x140058a970022 0x67c123818480bb) (w 0x142cc8377037a 0x1d4414980870d7e 0x18454b813b00ba 0xc202ec70100f2)) (q (w 0x1406281ad0312 0x10d424f850080f3 0xbc00380790022 0x15da051c00500ba) (w 0x12bc1498aa102e6 0x127c17488330aee 0x28c005807b0016 0x6bc02a40a380ba))) (q (q (w 0xba40e38043095a 0x140e980c50016 0x10c24f807a8087 0x67c0c240438016) (w 0x394558896306ee 0x79c44f82a90272 0xa4c17480bf024a 0x1421a800b093e)) (q (w 0x174051804300ce 0x9cc38740438016 0x17400580430e86 0x1d0440e8a5e8087) (w 0x15600280110016 0x15402ec1c70065 0x231a02ac0430ae6 0x2c0538435000e)))) (q (q (q (w 0x28e002858d00a2 0x1634028805504e6 0x1c1a052c0050086 0x28c05280bf8bc2) (w 0x15400f858d00a2 0x32028c0050086 0x15600280f708e6 0x1d04051c2730065)) (q (w 0x15cc00580510e1a 0x2a439a40518086 0x1442b9800b0716 0x15cc02e40a58086) (w 0x10c2b980a280bb 0x2a401940a3814a 0x15cc00f80a30e0e 0xc2021c0510086))) (q (q (w 0x123c06281ad03a6 0xdaa018caa1000a 0x2c40e80518796 0x71433b40a3800a) (w 0x1a4c25382a501c2 0x74c03c80070022 0x1e002800b018a 0x1400880370101)) (q (w 0x4e419c882e80f3 0x9ac076837301b2 0x1e441a7825704ba 0x1cf454b89470162) (w 0x1cec257846b0526 0x10c39b80f90e82 0x206002808b0016 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,53),(3,8892375604541272866856),(4,309517050156026528429735657501),(5,1876181),(6,132),(8,16912449588),(9,139103523577911),(10,68177237901398),(11,64382900799802073301549201),(12,136905372737576),(13,1116978477884440661),(14,139102516093015),(15,2040039),(16,8892371076208741384232),(17,31133566489234544030859308),(18,9335079439119793856599),(19,74962293160177561519562872),(20,990910679572848773),(21,623994323872435739228702670888),(22,37783396483988038343122999),(23,1515560),(24,132506519920695),(25,983126),(26,62129319632937),(27,1139534408903745591),(28,1139547061341659256),(30,20771641885507841321125734238082490409),(31,77380587633869427754631340),(32,1139529467276066973),(33,1876065),(34,9731907624),(35,20771459326489038648186037416512307244),(36,1013428677710069917),(37,8892253969423082332200),(38,121502545199133),(40,1121528813736173752),(41,262464748901864310168371920935),(42,118759605117073),(43,68726389661775),(44,1139548160517644445),(46,16711123029),(47,1139540462594072733),(48,15368634408),(49,64077496113064433309638697),(50,123709756710964),(51,116556353429558),(52,1139543212245655638),(53,1085487367500996648),(54,302091223419552976038078513168),(55,9187505486534479478836),(56,563011532918399031),(57,34156065550753897650774045),(58,139104932995285),(59,262469585343080094424694620201),(60,1085491213576904759),(61,14228070454),(62,136905372737749),(63,2039894),(64,4645216540308468704756737650384937),(65,4612163453319438155793),(66,594280740061432528635240570921),(67,3911146629077854920733),(68,8302007711854417215540),(69,10537312308),(70,40047313915023168985761378401352343593),(71,846777893941313576),(72,1745045),(73,76473450412180598630260872),(74,66497856856305024539598900),(75,277332119369359289055831228457),(76,117108525670452),(77,117107988668468),(78,138555177050236),(79,117107183362100),(80,1153045214430617745),(81,1121528813736173652),(83,9187433365160512356393),(85,2535563672762327766641307019608092),(88,37783064411067312673112124),(90,37783064393027074163810336),(91,1139477232621379639),(93,1153058409375506472),(95,1035881246448328758),(96,309518863655463436963275046956),(97,1393962651314563488336662372927397546437230636),(98,125905154768936),(99,1130506872912248884),(100,7821959981337051586644),(101,8389255239),(102,9335043396577402855492),(104,8117526740525082402895),(105,85770296279101),(107,5460799257349334687785),(109,72543998632441405009436724),(110,4612190474917806358560),(116,8053940326),(122,76473745650163271846830132),(125,2535581002109120070633542283280425),(126,990909030104334388),(128,6912925781),(129,123709353820317),(130,123709353918621),(131,68726725288027),(132,68727060684848),(135,123153691795543),(137,16711622696),(138,309519165886895811077291327532),(141,132506252427473),(142,10773132750418941878276),(144,33854018585813373099032620),(145,95118829191208),(146,1139542655241158743),(147,90718635196456),(150,309517049897745089800708833342),(151,138545713561660),(152,125905155432500),(153,8322490422),(154,1026915284114505769),(158,1824016129711423517),(162,4612185974616713781292),(163,7584071727),(164,309517049897614463419134779408),(167,563017030543646797),(170,3911124121526621863942),(171,139103255036000),(172,77379554490037280816373793),(174,1085497268072390852),(176,16979533878),(177,8389451823),(178,139103657689190),(180,72846340749789057327202344),(181,828731057691697237),(182,132499473432662),(183,277332120254960645426268094510),(184,7583948841),(185,8560329635047307460663),(186,47834460708919),(187,11678310441),(194,307041168527758110209454997532),(198,8389492796),(199,1153058408301764660),(200,6788964831207721967668),(204,12483674284),(206,136905372803112),(208,68727664525357),(212,1122344),(213,136904835899432),(218,132506789404712),(223,1835104),(227,8322211925),(228,309521885637935053062493716541),(229,1080982670173937716),(230,68725987008559),(237,309521583996848026154640621623),(247,972878685320413224),(250,9335174021313534263336),(254,103915527053364),(257,139100905914420),(258,7859141735599918260276),(263,12550823988),(267,9150233644883486949408),(268,2150187975286545033979992230658054),(271,9076870068535266394318),(274,62126433951785),(277,846777896961998900),(278,828760198978109492),(279,846774597487591476),(284,4161118240),(294,418868853897297949),(295,32989308706842),(296,122105418770077888763133981),(298,1108009767375691931),(305,508960087898136605),(313,53332153114679),(320,2150079035656135283372299070357508),(321,139100905775156),(325,959370087072415796),(331,139103522725988),(339,508940846780096529),(344,7584145463),(346,8449563661043385016372),(358,20771479608898339994623588610886451244),(367,1080932088410931287),(372,16913170556),(395,68726255534125),(401,563017030140936269),(402,68727664648261),(408,1121531562716569652),(413,139102449270812),(434,563017030409297997),(453,116556286443604),(457,62128917176382),(471,309517049860838085356178350126),(481,9150598491986426708088),(486,564567156693471044645457993780),(491,564567156914845493124947746964),(497,14966300734),(511,68725852823612),(516,68727060865116),(526,16980279350),(551,138555176222816),(560,60480052191273),(572,1153060607123234868),(588,53330005270545),(589,1085494519158644788),(590,8389378103),(591,68725987008567),(592,74659729681894428019818548),(595,954848891298807869),(598,1139511871801630772),(602,1139527816062410804),(613,68723168116765),(621,139104865648760),(624,125358352932996),(627,8080633274370245238932),(630,116558702518300),(634,126458065264742),(638,68722228437009),(640,702630267856863286),(644,8254840870),(645,56629546901545),(654,990895282651799685),(660,3154452512),(665,139103523471460),(703,1085497268072390820),(704,8302007711853611884596),(710,16711622708),(714,136353670201372),(715,8855468546221477797905),(718,9150598491985956544632),(750,1751958533056086060),(784,62128917299229),(795,2271892347914856037619194541916176),(863,62126568210473),(907,1081430),(920,16644079736),(968,8389378110),(974,6912983127),(978,68727060865041),(980,770103),(992,4501510013224797978668),(999,8188051511),(1007,1116974629257904180),(1012,101710597357608),(1020,6510305342),(1034,8389361724),(1039,136901613240372),(1040,3691397158),(1048,13221101638),(1050,6913007703),(1058,130304812490874),(1068,8389492828),(1073,1080989263283986486),(1122,68725987065885),(1131,68727664713757),(1133,1918587496001439842308),(1139,121502813560914),(1152,62129320009766),(1177,62129655570480),(1187,8389509182),(1188,138548934582326),(1189,1135033560404377661),(1207,508963389520142377),(1219,68726255476821),(1223,62129320009798),(1228,68727060865084),(1238,68726255427661),(1253,262473817100029646078455365636),(1255,55531578957860),(1260,770107),(1261,3726679202636424126496),(1262,12684083232),(1276,67076719501374),(1278,7382458423),(1281,68727664844845),(1286,6912958551),(1307,130307430326404),(1310,7674638256168252850309),(1314,563012083211083824),(1330,1035879597180887094),(1339,67077793103919),(1347,8389304349),(1355,67),(1359,2292162378722577750530310229311524),(1360,6912663593),(1375,8188182583),(1377,67077793439799),(1381,1139547610023633080),(1382,450610),(1384,68727060881463),(1394,139104395993301),(1413,53330475188253),(1444,68723637747741),(1487,33539064520742),(1499,6510329873),(1506,262472003526792244406432153644),(1510,1121528263174127700),(1524,2535563671855448907461402672087084),(1526,67077793480783),(1535,68727060881470),(1536,34088081924117),(1539,563012082741321776),(1546,62129320009815),(1554,68727060545581),(1555,121501739794500),(1561,126449676361782),(1564,7584145425),(1581,8389492795),(1590,36876037950913222093062188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x13742bf82b502b9 0x2041ee841910b2 0x1d0439d80430e6e 0x2c2040c0050016) (w 0x1c03c8081094e 0xc4149873b095e 0x1d0439b80a30e86 0x10c54b800b0e7a)) (q (w 0x1e6002822c800f 0x8ba040c0050455 0x1404c40a3800a 0x26e002809a8133) (w 0x83a052c0050239 0x1409840a9800a 0x37e0028282819f 0x1fa2071c0050fbd))) (q (q (w 0x1440f40ed800a 0x3fe00281fc81ef 0x80a085c0050661 0x141e64117800a) (w 0x47600281848233 0x236a08fc0050409 0x1423c4129800a 0x4c600284a08257)) (q (w 0x3d209dc0050959 0x1414540f5800a 0x1be002806e8287 0x4207ec00501f9) (w 0x1404f4011800a 0x52e002849a813f 0x1920a6c0050969 0x142c64065800a)))) (q (q (q (w 0x54e00281ca82a3 0x642045c0050115 0x142c0415d800a 0x31600280c482cf) (w 0x49a063c005018d 0x140914127800a 0x5e6002818e8247 0x222047c005011d)) (q (w 0x140b44089800a 0xae002802a82d3 0x25206dc00501b5 0xa4c1264005800a) (w 0x1c0e3816c812b 0x1c0e387510086 0x5ee543859482db 0x144441081a1012d))) (q (q (w 0x162414984610a26 0x54402840978282 0x155c10380c280a3 0x20840b180cb0342) (w 0x16240a0850b0526 0x32e098810a8187 0xbc062800b0356 0x1e1c00180608217)) (q (w 0x10c3af80070216 0x11b4061410b8062 0x5b4018810b0ef6 0x6fa018c007152e) (w 0x71c03440c38086 0x9ac09040698022 0x2c43c8894704ba 0x42c0dd81768217))))) (q (q (q (q (w 0x251c28284cf094a 0x4340514121952e 0x4e412b815b0263 0xa4c08580b103ae) (w 0x2c42b080d30116 0x11ac25782930242 0xc030874b0e9a 0xc40618069152e)) (q (w 0x21140514121800e 0x158439880cf0afe 0x22c02887770b12 0x3fc12a80d4819f) (w 0x167410f85190332 0x12bc0a5846b0016 0x129409b823a8283 0x22c06781410a2e))) (q (q (w 0x12bc149846b01f2 0x2c0bd80510eee 0x144018800700d2 0xaa034c1210186) (w 0x1d42015c00b005e 0x1dd400f87870006 0x1e003803100d2 0x2c03d80510e1d)) (q (w 0x10c00387030e1a 0x7c5618758800f 0xba42c480030ec2 0x2c39b81570e8e) (w 0x28a018c0070086 0x2a40cc405183fe 0x30e227878a80d3 0xa4c09c850914ed)))) (q (q (q (w 0xb401584f4819f 0x2dc00182e90e7a 0x1c29080430016 0xac43bb402d80c2) (w 0x2c01684db0056 0x32a015c0070a42 0x31401581ab0226 0x552015c0310016)) (q (w 0xa02016cc01012a 0x2e7c01d82090346 0xee0af882102b6 0x165c33c851d0019) (w 0x95c174841b0a42 0xa4c01580070d7e 0xc6005803109da 0x4fc01882930059))) (q (q (w 0x33c14986bf0076 0xac00381e702e2 0xb600587350e9a 0x1afc0168c250291) (w 0x79c2cb82a9019e 0x10c3a687530526 0xb6003802b0a42 0x76c01e85bf0f9d)) (q (w 0x2dc39e82e90b12 0x10c54b800b0006 0xe9a018c0070056 0x9ac067807717d2) (w 0xa4c0ba822504ba 0x1d0c3bf82e9072a 0x2c016803109b6 0xb6003802b152e)))))) (q (q (q (q (q (w 0x592018c03709b5 0xb400f82e9006a 0xd600580070056 0x89434d825701b5) (w 0x79c56184cb02a2 0xb42c4801f0a42 0xae01a80070056 0x14840a98c390ce5)) (q (w 0x1c1c00380f70796 0x2c03d870f003e 0x1e021802b0e06 0x17c1dc8029146d) (w 0x1c21080990082 0x4f41288b0a8017 0x24a014c29301ca 0x2c21084e7015a))) (q (q (w 0x1a54046801101be 0x126433c80f1010e 0x2443a6875101da 0x12c20683d68017) (w 0x27e4041867900d6 0x53407587550b12 0xa4c3a680290d2a 0x1d52015c0070122)) (q (w 0x21c34a814d011a 0x2c01584990cf2 0x1c0439a87510e9a 0x108408c400b952e) (w 0x1d1a015c00701be 0x49c03c400b8016 0x316c08a402d8136 0x1a5201ac4df184a)))) (q (q (q (w 0xd401480110256 0x1c14987490e9a 0x14842eb87010e6a 0x2e3a3800b152e) (w 0x8ea01ac16f13f9 0xa4c3a6810b0272 0x26b409640379542 0xfac4ed403b930e)) (q (w 0x31c091803e807b 0x37c045802f0276 0x23c38b403f800e 0xba2020c02f01be) (w 0x1d241d1804102d6 0x1a52020c007005e 0x1c5402080298052 0xd2020c7470e9a))) (q (q (w 0xf40f3811d1542 0xa9415485290472 0xa4c3fc874d0e2a 0x272a01ac0070e92) (w 0x3c104813f0252 0xa4c0068acd0476 0x1ea421b8035088e 0x2c3a380410e92)) (q (w 0x3e00380b90e9a 0xd61f68409006d 0x10401a800f0051 0x2c3a687490e2a) (w 0x1fc38080070e8e 0x2a007c8350017 0x2a40a14029893e 0x840b481170332))))) (q (q (q (q (w 0x9410b4035836a 0x1a8c3bb80e5006a 0x3c21a814d003a 0x96003800b005e) (w 0x1cec14981b502e5 0x4400780250016 0x1e1a012c00b038e 0x2c0088025024a)) (q (w 0x5a4034811e804b 0x9201ac1b50042 0x1c3a012c00b093e 0xf601280378266) (w 0x8a020c0070e09 0x1e4414783170646 0x8e2c4843508ce 0x372021ca970082))) (q (q (w 0xd4022867301ce 0x1a3c386802f0e0e 0x10c0338435118a 0x2c01e870f152e) (w 0x172405d4025804a 0x1e743ba4035833a 0x7c21a8011006a 0xe2a01ac00b004a)) (q (w 0x15cc21a80350f3a 0xd6005802500ba 0x157c2b0802d00dd 0x1c0ce81130b06) (w 0x17540bc402d8792 0x1664012802d179a 0xd2016c3a3006a 0x7c05f40358052)))) (q (q (q (w 0xb4005803d8dfe 0x4d2012c025006a 0x164051800509f2 0x108401585650ada) (w 0x4c2015c00701be 0x137407e84770ada 0x153406685b7057e 0x3ac015402d8b0e)) (q (w 0xa4c4ee802c8057 0x1a8c02687cf01ca 0x1e1c3b684350056 0x2c00e81c701c6) (w 0x4400e870f000e 0x582015c00b004a 0xac3a182e90f52 0xae0058435038e))) (q (q (w 0x1c140118a03008d 0x43c0e689d90646 0x16240058435093e 0x8e0158007152e) (w 0x1d41e480850e19 0x2c008801f02a2 0x19ca015c023004a 0xf242808055176e)) (q (w 0x2c21a802901ee 0x2992015c02b0046 0x2c21a80a704e6 0xac011801f004a) (w 0x9616f87868047 0x740a686210d45 0x8c21a8011005e 0x98c351402b8016))))))) (q (q (q (q (q (q (w 0x44015801d0256 0x8c29085d70016 0x44408e86be803b 0x153419d8a9f007e) (w 0x27643e787f900e6 0x1cf414981470726 0x2a5c00e82e90e72 0x8c29085d7086a)) (q (w 0x76003800b038e 0x1c3b682970edd 0x7600e80368057 0x41c0e440298052) (w 0x162421a8bed1332 0xa402084df152e 0x7600e80230016 0x10d400786210d35))) (q (q (w 0x148407a801f0016 0x7400880070046 0x741e48178801f 0x148400785990baa) (w 0x9cc064400f8046 0x3c00e85730016 0x74007803d0046 0x1d22005c1bf0016)) (q (w 0x544565400f800e 0x2c3b7802b0a66 0x3cc0f7401d800e 0x24400583c7005e) (w 0x35c21d87908047 0x8c04880298526 0x7400780030e72 0x3e0038705000e)))) (q (q (q (w 0x2c00c8aa10e09 0x1db4003801f0eca 0x3e003876b001e 0x20200ecae50ea1) (w 0x7fc34a8099005e 0xffc1ea82570ab2 0x133c0a78009025a 0x110c23389470f22)) (q (w 0x16241498a970016 0xae01781028013 0x1a54136874d0161 0x4454b80090056) (w 0x2c0078293003a 0x43404c80508013 0x4e40ad86951042 0x42c150825704da))) (q (q (w 0x280c04b80b50162 0x16240048947099e 0x2c149801d0022 0x52004c00f152e) (w 0x2438040158886 0x5600a800a8013 0x3c00584430075 0x1ec14987350e9a)) (q (w 0x2600a8009152e 0xca00ac09700e1 0x23c00640098012 0x251c0a280b104ae) (w 0xc400885890342 0x40c39e8a970526 0x240058003005e 0xbc005810300f6))))) (q (q (q (q (w 0xf1c04881ee803b 0x93c036402b81e6 0x205415180e1017a 0x162425381a11692) (w 0x110c14980b70022 0xac27680030e7a 0xac03d800b0012 0x76017800b003a)) (q (w 0x1cc2016c1010011 0x82018c02f011e 0x1dda010c02f0352 0xc407f8021005a) (w 0x6c00e80230e86 0x240118743038e 0xebc055401b803a 0x53c0b18a0d18da))) (q (q (w 0x2400580030886 0x7600785891406 0x42010c0130e1d 0xc6003800b0026) (w 0xa400440338266 0x116c00284e08053 0x1f04060842d04ae 0x124068856d003a)) (q (w 0x280c05c8105082a 0x2c1e3800f0b12 0x7600380090122 0x15c1dc86371061) (w 0xf741fe83e905ce 0x252427e88150182 0x1c24079801d0d1e 0x110c1e380910052)))) (q (q (q (w 0x162450185990016 0x6c019800f0012 0x27c006401d952e 0xf1c04880f3015e) (w 0x1ec00a800e806b 0x5600d8033003a 0x1405181b10269 0x16003809901b2)) (q (w 0x116a00ec0390015 0x105408284e107c6 0x2c1e380f3004e 0x16c51e4027800e) (w 0x7540f2800d0d0a 0x10b422d83c30996 0x9c351811b0f22 0x2c1e3806501e6))) (q (q (w 0xa4c00d801d0022 0x13c0064027802a 0x35406c80b30332 0x239c07f808b01e6) (w 0x2afc21c816f0376 0x1a8c149800b0b8a 0xe542c4836502ea 0x9c3a18aa1001e)) (q (w 0x6c00e80110e1e 0x235c00a872f0012 0x162438780270e86 0x4600a801d0022) (w 0x2a002c56d0009 0x4200ac0110032 0x107200cc00b00fa 0x22009c0070026)))))) (q (q (q (q (q (w 0x117200dc00f00c6 0x10b41e580f3184e 0x6c1ca82c7093a 0x15cc00585cf0012) (w 0x3e00780150022 0x2740078c330dfd 0x2400580190026 0xaa007c011003e)) (q (w 0x2440128029005e 0x2c3c380030e82 0x3c386800f0012 0x460a880348013) (w 0x1dd2009c00b0012 0x1d04004801f005a 0x1c02004c00f0026 0xf1c22e400f8062))) (q (q (w 0xf745f480f90e6a 0x10b412e826b01a6 0x4bc42c850f0a1a 0x1d3426f89470f22) (w 0x2a5c00582930e92 0x148400785990ba2 0x3e38080070012 0x1c3828aa10ec9)) (q (w 0x3e03f800e8027 0x243828ad10ec9 0x2a841c54015800e 0x17ec05240198dfe) (w 0x8c39c401b8bba 0xe003800f0006 0x6c2aa80010431 0x2f1419289cf08ea)))) (q (q (q (w 0x97413584cf0a1e 0x21640c689470f22 0x2b442c4800f09be 0xc14980330012) (w 0x9740ac80fa8003 0x10b421c86bf0552 0x251c3c881090a1e 0x2c149800103ce)) (q (w 0x2429085d1001e 0x62b980330b32 0x1e9433980a1002d 0x95c4a4809901de) (w 0x1ec42c818d07ba 0x2a5c000870510c6 0x2429085d10016 0x1c2b980330b32))) (q (q (w 0x1db400f80128003 0x8c001c0070002 0x3c60a80088027 0x2c0008020802f) (w 0x14024401b800e 0x9b4351841501f2 0xf1c061899904ae 0x4c00084430036)) (q (w 0x4400480230016 0x24cc38340058016 0x30c0fa87428023 0x3c0058443038e) (w 0xbc0ae40138002 0x24000876d0e86 0x1e00380050026 0x2c1e581a90111))))) (q (q (q (w 0x3200dc007005e 0xa9c33f83cb02ce 0xa4c00b869b1296 0x166401780090016) (w 0x14a005c01f0026 0x240414a828f03c6 0x1c1c4c78bff180e 0x6c00a800b0e12)) (q (w 0x240098007003e 0x14341664007800a 0x2914005c26b0a1e 0x316c54b877f1332) (w 0x640e384df03ce 0x240078001000a 0x42006c0070006 0x640e384df03ce))) (q (q (w 0x240078001000a 0x3400f80070006 0x2914074800a801b 0x316c006896f1332) (w 0xc00c81c709be 0x24002800703ce 0x54b8001001e 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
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
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h12 h28 h32 h36 h44 h52 h58 h59 h63 h64 h75 h76 h79 h100 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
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
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2692197 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1239 57),Z2353,Z3496⟩,⟨Z478,Z1544,Z2583,Z3913⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2803,(R (R Z4055 u91 91) u107 107)⟩,⟨(R u21 Z1050 21),Z2045,(R Z3101 u122 122),Z4157⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2374,Z3560⟩,⟨(R u76 (R u75 Z599 75) 76),(R u32 Z1620 32),Z2639,Z3957⟩,⟨Z908,(R u37 Z1907 37),Z2859,Z4089⟩,⟨(R u21 Z1080 21),(R (R Z2112 u73 73) u107 107),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1080 21)⟩⟩,⟨⟨(R u76 Z178 76),(R u76 Z1436 76),(R u79 Z2417 79),Z3747⟩,⟨Z683,(R u36 Z1723 36),Z2691,Z4010⟩,⟨Z945,Z1958,Z2906,Z4120⟩,⟨(R u21 Z1133 21),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u21 Z1133 21)⟩⟩,⟨⟨Z353,Z1507,Z2486,Z3824⟩,⟨(R u32 Z791 32),Z1765,Z2765,Z4032⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1998 101),(R u121 Z2938 121),Z4138⟩,⟨(R u32 Z1196 32),Z2332,Z3322,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1251 57),Z2359,Z3506⟩,⟨(R u76 Z496 76),(R Z1548 u96 96),(R Z2591 u122 122),Z3942⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),Z2812,(R Z4059 u91 91)⟩,⟨(R u85 Z1061 85),Z2052,(R u63 (R u57 Z3106 57) 63),Z4163⟩⟩,⟨⟨(R u65 Z69 65),(R Z1336 u122 122),Z2379,Z3644⟩,⟨(R u76 Z606 76),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2644,Z3984⟩,⟨Z924,(R u37 Z1913 37),Z2875,Z4094⟩,⟨(R u85 Z1103 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3188,(R u85 Z1103 85)⟩⟩,⟨⟨Z287,(R u21 Z1452 21),Z2444,Z3769⟩,⟨Z690,(R u36 Z1727 36),(R Z2699 u100 100),(R Z4018 u91 91)⟩,⟨Z959,(R u37 Z1969 37),Z2910,(R Z4125 u107 107)⟩,⟨(R u85 Z1156 85),(R u76 Z2265 76),Z3301,(R u85 Z1156 85)⟩⟩,⟨⟨Z403,(R u32 Z1514 32),Z2511,Z3868⟩,⟨(R (R Z799 u12 12) u15 15),(R u36 Z1774 36),Z2770,Z4039⟩,⟨Z1024,(R u36 Z2016 36),(R u121 Z2942 121),Z4143⟩,⟨Z1201,Z2339,Z3352,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1282 u73 73) u91 91),Z2366,Z3522⟩,⟨(R u76 Z500 76),(R u32 Z1558 32),Z2610,Z3948⟩,⟨Z896,(R u101 Z1892 101),(R u63 Z2823 63),(R Z4063 u91 91)⟩,⟨(R u85 Z1066 85),(R Z2060 u100 100),(R u63 (R u57 Z3118 57) 63),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1340 u122 122),(R u63 Z2385 63),Z3666⟩,⟨(R (R Z640 u5 5) u15 15),(R u37 (R u1 Z1672 1) 37),Z2675,Z3992⟩,⟨Z929,(R u101 Z1934 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4098⟩,⟨(R u85 Z1108 85),(R Z2164 u122 122),(R Z3205 u122 122),(R u85 Z1108 85)⟩⟩,⟨⟨Z291,(R u85 Z1481 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3811⟩,⟨Z718,Z1732,(R u37 (R u21 Z2719 21) 37),(R Z4024 u107 107)⟩,⟨(R (R Z988 u67 67) u91 91),(R u37 Z1974 37),(R u57 Z2925 57),(R Z4129 u107 107)⟩,⟨(R u85 Z1169 85),(R u37 Z2278 37),(R (R Z3312 u96 96) u127 127),(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z415 1),Z1518,Z2551,Z3901⟩,⟨(R u79 (R u76 Z808 76) 79),(R (R (R Z1813 u67 67) u100 100) u107 107),Z2778,Z4043⟩,⟨Z1036,(R u36 Z2023 36),(R u121 Z3027 121),Z4148⟩,⟨Z1215,Z2343,Z3449,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1305,Z2370,Z3547⟩,⟨Z504,(R u63 Z1571 63),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3953⟩,⟨Z901,(R u101 Z1898 101),Z2839,Z4085⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2074 57),Z3158,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),(R u63 Z2394 63),Z3690⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),Z2682,Z4002⟩,⟨Z941,(R u101 Z1938 101),Z2897,Z4116⟩,⟨(R u85 Z1112 85),(R Z2169 u122 122),(R Z3210 u122 122),(R u85 Z1112 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1501 32),Z2482,Z3818⟩,⟨Z723,Z1757,(R u101 (R u85 Z2745 85) 101),Z4028⟩,⟨Z1001,(R u101 Z1987 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4134⟩,⟨Z1189,(R u101 Z2311 101),Z3317,Z1189⟩⟩,⟨⟨Z466,Z1532,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3908 u107 107)⟩,⟨(R u76 Z816 76),(R u36 Z1831 36),Z2794,Z4047⟩,⟨Z1041,(R u36 Z2029 36),Z3096,Z4152⟩,⟨Z1224,Z2347,Z3475,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1242 57),Z2354,Z3500⟩,⟨Z479,Z1545,Z2586,Z3914⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),Z2804,(R Z4056 u91 91)⟩,⟨(R u21 Z1052 21),Z2046,(R Z3102 u122 122),Z4158⟩⟩,⟨⟨(R u65 Z65 65),Z1325,Z2375,Z3602⟩,⟨(R u76 (R u75 Z600 75) 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2641,Z3958⟩,⟨Z920,(R u37 Z1908 37),Z2862,Z4090⟩,⟨(R u21 Z1081 21),Z2117,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1081 21)⟩⟩,⟨⟨(R u76 Z181 76),(R u76 Z1440 76),Z2435,Z3749⟩,⟨Z684,(R u36 Z1724 36),(R Z2696 u100 100),Z4012⟩,⟨Z946,(R u37 Z1959 37),Z2907,Z4121⟩,⟨(R u21 Z1140 21),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u21 Z1140 21)⟩⟩,⟨⟨Z400,(R u32 Z1511 32),Z2487,Z3825⟩,⟨Z792,(R u36 Z1770 36),Z2766,(R Z4034 u91 91)⟩,⟨Z1016,(R u101 Z1999 101),(R u121 Z2939 121),Z4139⟩,⟨(R u32 Z1197 32),Z2333,Z3325,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1254 57),Z2361,Z3517⟩,⟨(R u76 Z497 76),(R Z1550 u96 96),(R Z2592 u122 122),Z3943⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),Z2813,(R Z4060 u91 91)⟩,⟨(R u85 Z1062 85),Z2053,(R u57 Z3111 57),Z4165⟩⟩,⟨⟨(R u65 Z70 65),(R Z1337 u122 122),Z2381,Z3661⟩,⟨(R u76 Z610 76),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2645,(R Z3985 u91 91)⟩,⟨Z925,(R Z1931 u166 166),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4095⟩,⟨(R u85 Z1104 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3192,(R u85 Z1104 85)⟩⟩,⟨⟨Z288,(R u21 Z1458 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3773⟩,⟨Z709,(R u36 Z1728 36),Z2700,Z4020⟩,⟨Z962,(R u37 Z1970 37),Z2911,(R Z4126 u107 107)⟩,⟨(R u85 Z1157 85),(R u76 Z2268 76),Z3302,(R u85 Z1157 85)⟩⟩,⟨⟨Z404,(R u32 Z1515 32),(R u121 Z2516 121),Z3896⟩,⟨(R u79 (R u76 Z804 76) 79),Z1782,Z2771,(R Z4040 u107 107)⟩,⟨Z1028,(R u36 Z2017 36),(R u121 Z2943 121),Z4144⟩,⟨(R u32 Z1202 32),Z2340,Z3412,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1288,Z2367,Z3524⟩,⟨(R u76 Z501 76),(R u63 (R u32 Z1560 32) 63),Z2613,Z3950⟩,⟨Z897,(R u101 Z1894 101),(R u63 Z2824 63),Z4082⟩,⟨(R u85 Z1068 85),Z2064,(R u121 Z3137 121),(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1352,Z2387,Z3668⟩,⟨(R u79 Z647 79),(R u37 (R u1 Z1677 1) 37),Z2677,Z3996⟩,⟨Z930,(R u101 Z1935 101),Z2888,Z4100⟩,⟨(R u85 Z1109 85),(R Z2166 u122 122),(R Z3206 u122 122),(R u85 Z1109 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1490 85),Z2470,Z3814⟩,⟨Z719,Z1737,(R u37 (R u21 Z2720 21) 37),Z4025⟩,⟨Z989,(R Z1983 u167 167),(R u57 Z2926 57),(R Z4130 u107 107)⟩,⟨Z1180,(R u37 Z2284 37),(R (R Z3313 u96 96) u127 127),Z1180⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z1519,Z2560,(R Z3902 u91 91)⟩,⟨(R u79 (R u76 Z810 76) 79),(R u36 Z1819 36),Z2790,Z4044⟩,⟨Z1037,Z2025,Z3052,Z4149⟩,⟨Z1218,Z2344,Z3469,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2371,Z3550⟩,⟨Z505,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3954⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),Z2842,Z4086⟩,⟨Z1076,(R u57 Z2076 57),Z3166,Z1076⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),(R u63 Z2399 63),Z3694⟩,⟨Z674,(R u101 (R u65 Z1703 65) 101),Z2684,Z4004⟩,⟨Z942,(R u101 Z1939 101),Z2900,Z4117⟩,⟨Z1129,Z2181,(R u63 Z3225 63),Z1129⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1503 32),Z2483,Z3820⟩,⟨(R u79 (R u75 Z761 75) 79),Z1758,(R u101 (R u85 Z2746 85) 101),Z4029⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1995 101),(R u121 Z2935 121),Z4135⟩,⟨(R u32 Z1191 32),(R u101 Z2320 101),Z3318,(R u32 Z1191 32)⟩⟩,⟨⟨Z469,Z1533,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3909⟩,⟨(R u76 Z821 76),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2796,Z4048⟩,⟨(R u21 Z1044 21),(R u36 Z2030 36),Z3097,Z4154⟩,⟨Z1227,Z2348,Z3488,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1245 57),Z2356,Z3501⟩,⟨(R Z480 u12 12),Z1546,(R Z2588 u122 122),Z3915⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1879 37),Z2806,(R Z4057 u91 91)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2047,(R Z3104 u122 122),Z4159⟩⟩,⟨⟨(R u65 Z67 65),Z1326,Z2376,Z3613⟩,⟨(R u76 (R u75 Z601 75) 76),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2642,Z3959⟩,⟨Z922,(R u37 Z1910 37),Z2863,Z4092⟩,⟨(R u21 Z1083 21),Z2135,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1083 21)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1442 u91 91) u96 96),Z2437,Z3752⟩,⟨Z685,(R u36 Z1725 36),(R Z2697 u100 100),Z4014⟩,⟨Z956,(R u37 Z1960 37),Z2908,Z4122⟩,⟨(R u21 Z1142 21),Z2261,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u21 Z1142 21)⟩⟩,⟨⟨Z401,(R u32 Z1512 32),Z2488,Z3854⟩,⟨(R u32 Z793 32),(R u36 Z1771 36),Z2767,Z4036⟩,⟨Z1020,Z2009,(R u121 Z2940 121),Z4141⟩,⟨(R u32 Z1199 32),Z2335,Z3327,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1256,Z2362,Z3519⟩,⟨(R u76 Z498 76),(R u32 Z1554 32),(R Z2593 u122 122),Z3944⟩,⟨Z883,(R u101 Z1890 101),(R u63 Z2814 63),(R Z4061 u91 91)⟩,⟨(R u85 Z1064 85),Z2057,(R u57 Z3112 57),(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1338 u122 122),Z2382,Z3663⟩,⟨(R u76 Z611 76),Z1659,Z2646,(R Z3986 u91 91)⟩,⟨Z926,(R u101 Z1932 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4096⟩,⟨(R u85 Z1106 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3199,(R u85 Z1106 85)⟩⟩,⟨⟨Z289,(R u21 Z1462 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3774⟩,⟨Z713,Z1729,(R u37 (R u21 Z2710 21) 37),Z4021⟩,⟨Z969,(R u37 Z1971 37),(R u57 Z2923 57),(R Z4127 u107 107)⟩,⟨(R u85 Z1159 85),(R (R Z2270 u100 100) u107 107),Z3304,(R u85 Z1159 85)⟩⟩,⟨⟨Z405,(R u32 Z1516 32),Z2541,Z3899⟩,⟨(R u79 Z805 79),Z1785,Z2776,Z4041⟩,⟨Z1031,Z2019,(R u121 Z2944 121),Z4145⟩,⟨Z1205,Z2341,Z3415,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1294,Z2368,Z3525⟩,⟨Z502,(R u63 (R u32 Z1562 32) 63),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3951 u107 107)⟩,⟨Z898,(R u101 Z1895 101),Z2829,(R Z4083 u107 107)⟩,⟨(R u85 Z1069 85),(R u57 Z2067 57),(R u121 Z3138 121),(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u63 Z2388 63),Z3670⟩,⟨(R u79 Z648 79),(R u37 (R u1 Z1678 1) 37),Z2678,(R Z3998 u107 107)⟩,⟨Z932,(R u101 Z1936 101),Z2889,(R Z4114 u107 107)⟩,⟨(R u85 Z1110 85),(R Z2167 u122 122),(R Z3207 u122 122),(R u85 Z1110 85)⟩⟩,⟨⟨(R Z297 u69 69),(R u85 Z1493 85),Z2477,Z3816⟩,⟨Z720,Z1755,(R u101 (R u85 Z2736 85) 101),Z4026⟩,⟨Z990,(R u101 Z1985 101),(R u57 Z2927 57),(R Z4131 u107 107)⟩,⟨Z1182,(R u37 Z2287 37),(R (R Z3314 u96 96) u127 127),Z1182⟩⟩,⟨⟨Z459,Z1520,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3905⟩,⟨(R u79 Z812 79),(R u36 Z1822 36),Z2792,Z4045⟩,⟨Z1039,Z2026,Z3084,Z4150⟩,⟨Z1220,Z2345,Z3470,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2372,Z3551⟩,⟨(R u76 (R u75 Z594 75) 76),(R u32 Z1609 32),Z2630,Z3955⟩,⟨Z904,Z1905,Z2851,Z4087⟩,⟨(R u21 Z1077 21),(R u57 Z2080 57),Z3168,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u76 Z1434 76),(R Z2404 u15 15),Z3742⟩,⟨Z675,(R u101 (R u65 Z1704 65) 101),Z2686,Z4007⟩,⟨Z943,(R u101 Z1941 101),Z2903,Z4118⟩,⟨(R u21 Z1130 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u63 Z3227 63),(R u21 Z1130 21)⟩⟩,⟨⟨Z336,(R u32 Z1504 32),Z2484,Z3821⟩,⟨(R u79 Z774 79),(R Z1760 u100 100),Z2753,Z4030⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1996 101),(R u121 Z2936 121),Z4136⟩,⟨(R u32 Z1193 32),Z2329,Z3319,(R u32 Z1193 32)⟩⟩,⟨⟨Z476,Z1536,Z2579,Z3910⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2797,(R Z4052 u91 91)⟩,⟨(R u21 Z1046 21),Z2031,(R Z3099 u122 122),Z4155⟩,⟨(R Z1230 u96 96),Z2349,Z3491,(R Z1230 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1248 57),Z2358,Z3505⟩,⟨(R Z481 u12 12),(R Z1547 u96 96),(R Z2589 u122 122),Z3916⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1885 37),(R u63 Z2811 63),(R Z4058 u91 91)⟩,⟨(R u85 Z1060 85),Z2051,Z3105,Z4162⟩⟩,⟨⟨(R u65 Z68 65),Z1331,Z2378,Z3635⟩,⟨(R u76 Z603 76),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2643,Z3982⟩,⟨Z923,(R u37 Z1911 37),Z2869,Z4093⟩,⟨(R u21 Z1085 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1085 21)⟩⟩,⟨⟨Z284,(R u21 Z1449 21),Z2439,Z3756⟩,⟨Z687,(R u36 Z1726 36),(R Z2698 u100 100),Z4017⟩,⟨Z957,(R u37 Z1961 37),Z2909,(R Z4124 u107 107)⟩,⟨(R u21 Z1144 21),(R u76 Z2262 76),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u21 Z1144 21)⟩⟩,⟨⟨Z402,(R u32 Z1513 32),(R u57 Z2490 57),Z3866⟩,⟨(R u32 Z797 32),(R u36 Z1773 36),Z2768,Z4037⟩,⟨Z1022,Z2011,(R u121 Z2941 121),Z4142⟩,⟨(R u32 Z1200 32),Z2336,Z3328,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1268 121),Z2365,Z3521⟩,⟨(R u76 Z499 76),(R u63 (R u32 Z1557 32) 63),Z2594,(R Z3945 u91 91)⟩,⟨Z894,(R u101 Z1891 101),(R u63 Z2815 63),(R Z4062 u91 91)⟩,⟨(R u85 Z1065 85),(R Z2058 u100 100),(R u63 (R u57 Z3117 57) 63),(R u85 Z1065 85)⟩⟩,⟨⟨Z87,(R Z1339 u122 122),Z2383,Z3665⟩,⟨(R u76 Z617 76),(R u37 (R u1 Z1666 1) 37),Z2674,Z3991⟩,⟨Z927,(R u101 Z1933 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4097⟩,⟨(R u85 Z1107 85),Z2161,Z3200,(R u85 Z1107 85)⟩⟩,⟨⟨Z290,(R Z1470 u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810⟩,⟨Z717,Z1730,(R u37 (R u21 Z2716 21) 37),Z4023⟩,⟨(R (R Z983 u67 67) u91 91),(R u37 Z1972 37),(R u57 Z2924 57),(R Z4128 u107 107)⟩,⟨(R u85 Z1168 85),Z2276,Z3307,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z414 1),Z1517,Z2548,Z3900⟩,⟨(R u79 Z807 79),Z1791,Z2777,Z4042⟩,⟨Z1033,(R u36 Z2022 36),(R (R u121 Z2945 121) u122 122),Z4146⟩,⟨Z1214,Z2342,Z3420,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1296,Z2369,Z3545⟩,⟨Z503,(R u63 Z1566 63),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3952⟩,⟨Z899,(R u101 Z1896 101),Z2838,(R Z4084 u107 107)⟩,⟨(R u85 Z1073 85),(R u57 Z2070 57),(R Z3155 u127 127),(R u85 Z1073 85)⟩⟩,⟨⟨Z141,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u63 Z2390 63),Z3689⟩,⟨(R (R Z669 u69 69) u73 73),(R u101 (R u65 Z1692 65) 101),Z2680,Z4000⟩,⟨Z936,(R u101 Z1937 101),Z2893,Z4115⟩,⟨(R u85 Z1111 85),(R Z2168 u122 122),(R Z3209 u122 122),(R u85 Z1111 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1500,Z2478,Z3817⟩,⟨Z721,Z1756,(R u101 (R u85 Z2742 85) 101),Z4027⟩,⟨Z995,(R u101 Z1986 101),(R u57 Z2928 57),Z4133⟩,⟨(R u32 Z1187 32),(R Z2299 u173 173),(R (R Z3315 u96 96) u127 127),(R u32 Z1187 32)⟩⟩,⟨⟨Z465,Z1525,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3907⟩,⟨(R u76 Z814 76),(R u36 Z1825 36),Z2793,Z4046⟩,⟨Z1040,(R u36 Z2028 36),Z3088,Z4151⟩,⟨Z1221,Z2346,Z3471,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2373,Z3557⟩,⟨(R u76 (R u75 Z596 75) 76),(R u32 Z1614 32),Z2636,Z3956⟩,⟨Z906,(R u37 Z1906 37),(R Z2856 u127 127),Z4088⟩,⟨(R u21 Z1078 21),(R u121 Z2096 121),Z3178,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z162 u12 12),Z1435,(R u79 Z2412 79),Z3746⟩,⟨Z681,Z1712,Z2688,Z4008⟩,⟨Z944,Z1957,Z2904,Z4119⟩,⟨(R u21 Z1131 21),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R u63 Z3231 63),(R u21 Z1131 21)⟩⟩,⟨⟨(R u79 Z346 79),Z1506,Z2485,Z3823⟩,⟨Z777,(R Z1761 u100 100),Z2764,Z4031⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1997 101),(R u121 Z2937 121),Z4137⟩,⟨Z1195,Z2330,Z3321,Z1195⟩⟩,⟨⟨Z477,Z1543,Z2580,Z3911⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2802,(R Z4054 u91 91)⟩,⟨(R u21 Z1048 21),Z2035,(R Z3100 u122 122),Z4156⟩,⟨Z1235,Z2351,Z3495,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

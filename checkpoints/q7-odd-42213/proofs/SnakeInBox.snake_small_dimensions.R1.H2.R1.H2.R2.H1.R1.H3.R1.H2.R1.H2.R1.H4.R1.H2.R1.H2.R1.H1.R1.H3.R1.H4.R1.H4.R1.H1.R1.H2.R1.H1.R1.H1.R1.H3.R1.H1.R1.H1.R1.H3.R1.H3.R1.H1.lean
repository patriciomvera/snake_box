import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1753174) (lf 155655) (lf 155655)) (lf 385063) (lf 62128917192781) (lf 811059)) (node (node (lf 2951695233922430500872) (lf 138553766936676) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 32988906012708) (lf 549490837760466970) (lf 2089087)) (node (lf 14698111123) (lf 106115557138605) (lf 141302345474257) (lf 3195173)) (node (lf 127005875314855) (lf 15503777927) (lf 13429734148748914294828) (lf 3293533))) (node (node (node (lf 2617434119) (lf 138549740404776) (lf 2617434119) (lf 2617434119)) (lf 62125695688721) (lf 15101206673) (lf 1728691)) (node (lf 3556974611) (lf 100617327796375) (lf 12839492372788973043788) (lf 141304358904001)) (node (lf 1297071879269580816) (lf 11732696719620588355630) (lf 59930162274341) (lf 3178801)) (node (lf 26391030824968) (lf 1044953874766020744) (lf 62129856897103) (lf 3309933))) (node (node (node (lf 1188963496839159814) (lf 126456051843126) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 106114751783057) (lf 1098999269854716114) (lf 8389615707)) (node (lf 10256777027746147745798) (lf 106115288604825) (lf 69825498701903) (lf 3260675)) (node (lf 55528894341157) (lf 141300197695649) (lf 61029808136231) (lf 3211583)) (node (lf 483373) (lf 7315628109) (lf 132507191861423) (lf 83572547584016))) (node (node (node (lf 147339658526733) (lf 131955623329876) (lf 147339658526733) (lf 147339658526733)) (lf 3959857203) (lf 9076798001593970114710) (lf 68726792364093)) (node (lf 14429905047) (lf 16845856923) (lf 17114587355) (lf 3178773)) (node (lf 1368103) (lf 15369543813) (lf 16175145191) (lf 3293511)) (node (lf 7315234829) (lf 7449862223) (lf 62129789599792) (lf 98966247473176)))) (node (node (node (node (lf 9798992004) (lf 1966192) (lf 9798992004) (lf 9798992004)) (lf 11879702695) (lf 12396644407632502292496) (lf 2007267)) (node (node (lf 7674638256168252850316) (lf 139653412798566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1098981675520925874) (lf 14698569883) (lf 8523735135)) (node (lf 10805764239) (lf 864795044787683500) (lf 9445746397716005126304) (lf 3326245)) (node (lf 127005875298439) (lf 127008023044231) (lf 132507057823949) (lf 3277151))) (node (node (node (lf 11208302727) (lf 116560312827956) (lf 11208302727) (lf 11208302727)) (lf 35737416605713) (lf 14698586323) (lf 16980549813)) (node (lf 151736094490642) (lf 9076626847213796245654) (lf 123709890928845) (lf 141304224555201)) (node (lf 12953329817) (lf 1432213954629124142) (lf 59380406452260) (lf 3309873)) (node (lf 128104984289447) (lf 745551) (lf 69826438291535) (lf 3244399))) (node (node (node (lf 92919001325703) (lf 116561118134336) (lf 92919001325703) (lf 92919001325703)) (lf 132503030833321) (lf 1761367) (lf 8255135803)) (node (lf 118207768879251) (lf 864792845495894168) (lf 12913288357382577635406) (lf 3178761)) (node (lf 99517413531813) (lf 1153027620096835744) (lf 60480052314150) (lf 3326271)) (node (lf 1532077) (lf 15906513101) (lf 140203773255855) (lf 100065222246416))) (node (node (node (lf 1216014783430647814) (lf 125358687682646) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11289668611578937106450) (lf 15101272279) (lf 563017030879117372)) (node (lf 1677910025) (lf 68723839311931) (lf 17114587343) (lf 3293461)) (node (lf 30239321546759) (lf 1630279) (lf 132506789388457) (lf 3244363)) (node (lf 11879686285) (lf 14966989007) (lf 132507192107185) (lf 117657945423896)))) (node (node (node (node (lf 11074117765) (lf 100066832859176) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 14027448465) (lf 2023651)) (node (lf 188435) (lf 1499191) (lf 68725987057755) (lf 1153061709118619870)) (node (lf 122056529363086) (lf 4362559543) (lf 6913040483) (lf 3309863)) (node (lf 1384489) (lf 15638077639) (lf 132507057627309) (lf 3162467))) (node (node (node (lf 13355901063) (lf 131953475846196) (lf 13355901063) (lf 13355901063)) (lf 62125695639569) (lf 14698569875) (lf 17114783975)) (node (lf 30238247673875) (lf 101717107974313) (lf 1008927827197329612) (lf 1157564759124213952)) (node (lf 15101075617) (lf 4362477601) (lf 8707908163813707907236) (lf 3277107)) (node (lf 128104447385737) (lf 14631420108) (lf 13503521126143398363182) (lf 3342703))) (node (node (node (lf 9731907717) (lf 126456722931776) (lf 9731907717) (lf 9731907717)) (lf 106114751733905) (lf 5839044630) (lf 16980598971)) (node (lf 100615582834823) (lf 8254890043) (lf 123710025162959) (lf 3326217)) (node (lf 125906229469349) (lf 55531042086981) (lf 9076870068535266394278) (lf 3227973)) (node (lf 3288703013) (lf 14832738445) (lf 1144045712428351662) (lf 123154966773776))) (node (node (node (lf 113811198713999) (lf 139652339056726) (lf 113811198713999) (lf 113811198713999)) (lf 12550856883) (lf 123709622493337) (lf 141304224653501)) (node (lf 828750302635278472) (lf 68723839311917) (lf 53332689952801) (lf 3227927)) (node (lf 56628540137479) (lf 1468220762757849094) (lf 1941613) (lf 3178833)) (node (lf 15906218149) (lf 16040714439) (lf 9445818464107210014928) (lf 131951596797976)))) (node (node (node (node (lf 1543577607) (lf 123156577386536) (lf 1543577607) (lf 1543577607)) (lf 35737416622121) (lf 16174948557) (lf 2056403)) (node (lf 10403111059) (lf 3691307031) (lf 68725987057741) (lf 141304359002353)) (node (lf 35736342700049) (lf 8523358255) (lf 1876069) (lf 3244331)) (node (lf 26940786647049) (lf 1044953874766020804) (lf 1135039063399170220) (lf 3342691))) (node (node (node (lf 13745036271623) (lf 116560447045686) (lf 13745036271623) (lf 13745036271623)) (lf 91882494649641645491191824) (lf 6174711876) (lf 16577781943)) (node (lf 47832447000599) (lf 101717107875993) (lf 53332690034775) (lf 3187075)) (node (lf 1351717) (lf 106115557105825) (lf 1892455) (lf 3244349)) (node (lf 8560118005452542083208) (lf 7315529805) (lf 132507192058063) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 117661971955796) (lf 92919001391241) (lf 92919001391241)) (lf 8855301943827497320616) (lf 8191327264458147414166) (lf 2072701)) (node (lf 14429642899) (lf 3959840795) (lf 15101321423) (lf 3162383)) (node (lf 125906229436549) (lf 15369609413) (lf 9076870067985174806694) (lf 3162439)) (node (lf 3020201997) (lf 7449747535) (lf 62129856716849) (lf 138548129792016))) (node (node (node (lf 927837190414786694) (lf 138553498501216) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661834789) (lf 1794139) (lf 9445872513900345000124)) (node (lf 7969822190145161576584) (lf 11658900734477227950124) (lf 53332622934048) (lf 3178785)) (node (lf 100617059377319) (lf 15503843527) (lf 68727060930637) (lf 3293521)) (node (lf 1433647) (lf 8781650092566125265038) (lf 9445818464106941382832) (lf 1474612))))) (node (node (node (node (node (lf 17314234374) (lf 1835104) (lf 17314234374) (lf 17314234374)) (lf 7449468967) (lf 53331750395921) (lf 8188084274)) (node (node (lf 2951695242168969052172) (lf 139653278580836) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 103916265447589) (lf 14967087323) (lf 69827243663455)) (node (lf 14698373275) (lf 139101174472885) (lf 9445746397716005191888) (lf 3227941)) (node (lf 127004935774343) (lf 127008023109831) (lf 13429788193594314162220) (lf 3342685))) (node (node (node (lf 4764917767) (lf 139649252048936) (lf 4764917767) (lf 4764917767)) (lf 35737416605737) (lf 16174948497) (lf 9224480056518695862450)) (node (lf 5704458259) (lf 828762948696850582) (lf 123709890978005) (lf 141304358772929)) (node (lf 1297089473536073752) (lf 1432213955031810102) (lf 59380406698052) (lf 3211569)) (node (lf 97318121824421) (lf 1044953874766004360) (lf 62129856897071) (lf 3342701))) (node (node (node (lf 1188972292932182022) (lf 131953610063926) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 132504104607919) (lf 1098997070630109380) (lf 8389615675)) (node (lf 10256777044238822162438) (lf 864792845495992488) (lf 69825364451415) (lf 3293443)) (node (lf 1315079681447624741) (lf 869298094524989600) (lf 60480052543558) (lf 3244351)) (node (lf 483375) (lf 6241755149) (lf 140203773452495) (lf 1179664))) (node (node (node (lf 147339658756109) (lf 138552693194836) (lf 147339658756109) (lf 147339658756109)) (lf 3557187603) (lf 123709622509781) (lf 68727664902236)) (node (lf 118209782145159) (lf 1126003273486450842) (lf 140202699579599) (lf 3195157)) (node (lf 30239724216359) (lf 125908377247941) (lf 132506789404841) (lf 3342663)) (node (lf 3984766962290204639244) (lf 6375989263) (lf 62129655382064) (lf 100065759117336)))) (node (node (node (node (lf 9463472261) (lf 2064508) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 12396716465226540220432) (lf 2007251)) (node (node (lf 7674638256168252850312) (lf 138554572243056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1098979476296319140) (lf 9224371956933029675162) (lf 69827176546398)) (node (lf 14966595735) (lf 1135012671898730676) (lf 9445746397715736690848) (lf 3211559)) (node (lf 819750800968704134) (lf 1035945575865442438) (lf 132507057823917) (lf 3293535))) (node (node (node (lf 13355786375) (lf 123157382692916) (lf 13355786375) (lf 13355786375)) (lf 62126769446957) (lf 14295916691) (lf 16443547861)) (node (lf 151738241974290) (lf 1107986675685179542) (lf 139103322218709) (lf 141303419248833)) (node (lf 15100813465) (lf 1581121) (lf 130307497681061) (lf 3326257)) (node (lf 101716705222821) (lf 181425459019852) (lf 69826438291503) (lf 3260783))) (node (node (node (lf 10268778631) (lf 117660629778496) (lf 10268778631) (lf 10268778631)) (lf 106114751766673) (lf 52232641372183) (lf 13946306041455445753914)) (node (lf 10268893319) (lf 864792845361676440) (lf 123710025195735) (lf 3211529)) (node (lf 95119098552453) (lf 1153027619828400288) (lf 131407277777063) (lf 3350935)) (node (lf 1532079) (lf 14832738501) (lf 1144046262788341966) (lf 105562780467216))) (node (node (node (lf 9731956871) (lf 126458199326806) (lf 9731956871) (lf 9731956871)) (lf 12282405043) (lf 123709622509721) (lf 68726725247036)) (node (lf 2214797321) (lf 68723570860085) (lf 1843297) (lf 3326229)) (node (lf 56628540153895) (lf 56630687948871) (lf 15638241449) (lf 3260747)) (node (lf 15906250925) (lf 16040730831) (lf 141303419363561) (lf 123155503644696)))) (node (node (node (node (lf 13221798021) (lf 105564391079976) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 132506252353743) (lf 2023635)) (node (lf 221203) (lf 3691405351) (lf 68725718605909) (lf 1153061709118554334)) (node (lf 122056529330318) (lf 8523358267) (lf 194620404039779) (lf 3326247)) (node (lf 26940786663461) (lf 14564253833) (lf 139104127590605) (lf 3195235))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (lf 62126769446929) (lf 981902380739747986) (lf 17114783959)) (node (lf 47830433718291) (lf 101717107974297) (lf 1135030266232520908) (lf 1157564758318907584)) (node (lf 106113677861009) (lf 35738221944865) (lf 9003056068993060733092) (lf 3309875)) (node (lf 6789194545579406164104) (lf 1679437) (lf 13503584177088541343790) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 131954281152576) (lf 92919001325701) (lf 92919001325701)) (lf 132504104607913) (lf 51682885550102) (lf 17114816731)) (node (lf 118207768879239) (lf 483379) (lf 140202833862871) (lf 3178765)) (node (lf 125905424130181) (lf 178126521466949) (lf 8781695141208057757862) (lf 3260741)) (node (lf 4094042157) (lf 1695823) (lf 1974385) (lf 125353990062096))) (node (node (node (lf 11745222791) (lf 125359358771296) (lf 11745222791) (lf 11745222791)) (lf 12282388627) (lf 14564368537) (lf 139104127525053)) (node (lf 972865490711134344) (lf 68723570810925) (lf 53332555735073) (lf 3277079)) (node (lf 10846928735012546469894) (lf 1468229558850871302) (lf 68727060930661) (lf 3211601)) (node (lf 12684992653) (lf 13893165199) (lf 9445818464107210014896) (lf 138548666662936)))) (node (node (node (node (lf 2617319431) (lf 125355600674856) (lf 2617319431) (lf 2617319431)) (lf 26941189333009) (lf 14027432081) (lf 2056371)) (node (lf 14161207443) (lf 30239925518358) (lf 68725718556749) (lf 141304359002337)) (node (lf 53328528744465) (lf 8523309111) (lf 59930162520133) (lf 3260715)) (node (lf 26391030841380) (lf 972891882010476680) (lf 1135037413527748780) (lf 3178861))) (node (node (node (lf 22541129293831) (lf 117659958689846) (lf 22541129293831) (lf 22541129293831)) (lf 106114751783081) (lf 121510599237843) (lf 16577650871)) (node (lf 47832446984211) (lf 106115288703145) (lf 69825498701915) (lf 3195139)) (node (lf 29140078370853) (lf 141300197728433) (lf 61029808365639) (lf 3277117)) (node (lf 8560118009301034123400) (lf 6241755205) (lf 132507192058031) (lf 3277179))) (node (node (node (lf 10268844169) (lf 123159530176596) (lf 10268844169) (lf 10268844169)) (lf 8855234388183685070992) (lf 9076798002144061571222) (lf 68727732019293)) (node (lf 118209782145171) (lf 12685107355) (lf 17114603743) (lf 3211535)) (node (lf 810742502202318980) (lf 13758931077) (lf 132506789404901) (lf 3211591)) (node (lf 7315234853) (lf 6375989319) (lf 62129722499121) (lf 139647641436176))) (node (node (node (lf 44532435656713) (lf 139653010145376) (lf 44532435656713) (lf 44532435656713)) (lf 4094074931) (lf 6376104027) (lf 9445872513899808129212)) (node (lf 972878685320454280) (lf 106115557187765) (lf 436900847076114464) (lf 3244321)) (node (lf 96218610196615) (lf 13893165191) (lf 68727060930605) (lf 3342673)) (node (lf 3288719399) (lf 1712209) (lf 9445818463007429755056) (lf 1490998))))) (node (node (node (node (node (lf 1106053) (lf 1867876) (lf 1106053) (lf 1106053)) (lf 385039) (lf 62128917192721) (lf 2023669)) (node (node (lf 7674566190327676371080) (lf 131956831289446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846777897163571364) (lf 16846135515) (lf 8523833455)) (node (lf 119859250946194) (lf 139101174472877) (lf 8302034753247350751392) (lf 3260709)) (node (lf 127005875364007) (lf 118211393151111) (lf 13429788191944442740780) (lf 3162463))) (node (node (node (lf 4765048839) (lf 100067638165556) (lf 4765048839) (lf 4765048839)) (lf 26941055115281) (lf 132506252353681) (lf 16980549861)) (node (lf 5704687635) (lf 1107986675685277862) (lf 139103322218715) (lf 141304224686305)) (node (lf 1297089473536073744) (lf 1432213955031810094) (lf 59380406698020) (lf 3244337)) (node (lf 101716168335525) (lf 647245) (lf 69826572574799) (lf 3162479))) (node (node (node (lf 1188972293469052934) (lf 138550679928886) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 132503030849681) (lf 1098999269653364932) (lf 8523833435)) (node (lf 10268893331) (lf 864792845495992472) (lf 69825364418639) (lf 3326211)) (node (lf 1315106069726691365) (lf 1153027620096901296) (lf 60480052543526) (lf 3277119)) (node (lf 163831125229612) (lf 14027432133) (lf 140203773452463) (lf 92368640737296))) (node (node (node (lf 112161729912964) (lf 139652204838996) (lf 112161729912964) (lf 112161729912964)) (lf 3959873587) (lf 14564384981) (lf 68727664902204)) (node (lf 1253401) (lf 1548349) (lf 14967038159) (lf 3227925)) (node (lf 25841275035655) (lf 125908377182341) (lf 15638257833) (lf 3162443)) (node (lf 11879686309) (lf 4058707078566841466894) (lf 141303419363565) (lf 105563317338136)))) (node (node (node (node (lf 11074084997) (lf 2080894) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 15101206735) (lf 2007219)) (node (node (lf 7674638256168252833928) (lf 139654083887216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1098981675319574692) (lf 1810525) (lf 9445881521099734106334)) (node (lf 87971266216078) (lf 1135012671898730668) (lf 9445746396616225063072) (lf 3227943)) (node (lf 1035923583082487942) (lf 14027382981) (lf 139104396091597) (lf 3318163))) (node (node (node (lf 11208351879) (lf 125356405981236) (lf 11208351879) (lf 11208351879)) (lf 35737416572945) (lf 14698602707) (lf 16443547829)) (node (lf 151738242203666) (lf 1107986125593821334) (lf 139103322218701) (lf 1157564759124345056)) (node (lf 12953329809) (lf 4362575921) (lf 9003074085041039229124) (lf 3162419)) (node (lf 97318121808009) (lf 1695949) (lf 13503584177088541540430) (lf 3285391))) (node (node (node (lf 11342520455) (lf 123158187999296) (lf 11342520455) (lf 11342520455)) (lf 132504104607917) (lf 6308945990) (lf 17114833147)) (node (lf 12282175639) (lf 499771) (lf 140202833862875) (lf 3227913)) (node (lf 125905692598437) (lf 9445602263833815416992) (lf 131407143297191) (lf 3178821)) (node (lf 12483674284) (lf 15906480325) (lf 1080995317645164718) (lf 116557896908816))) (node (node (node (lf 11745239183) (lf 131955757547606) (lf 11745239183) (lf 11745239183)) (lf 12550840499) (lf 14564384921) (lf 141304224768189)) (node (lf 17593863946248) (lf 35738221977645) (lf 53332690051153) (lf 3162391)) (node (lf 56627600613383) (lf 56630151012359) (lf 16175145129) (lf 3293515)) (node (lf 12684992677) (lf 14027448463) (lf 141303419363537) (lf 125354526933016)))) (node (node (node (node (lf 882795696314450053) (lf 116559507521576) (lf 882795696314450053) (lf 882795696314450053)) (lf 1071953480082833550) (lf 132505178595473) (lf 2023603)) (node (lf 417811) (lf 3691405335) (lf 53332555767885) (lf 1153061708850118878)) (node (lf 122056126677134) (lf 4362526767) (lf 15504023779) (lf 3162411)) (node (lf 22542605918217) (lf 14027366537) (lf 139104127590573) (lf 3228003))) (node (node (node (lf 7305658333200028598407) (lf 139650057355316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 91880723694654925561987088) (lf 1744981) (lf 17114783927)) (node (lf 30238247673863) (lf 106115288719529) (lf 1135028616763703500) (lf 1157563658807279808)) (node (lf 123708011454617) (lf 35738154827808) (lf 9003074083391570215076) (lf 3178813)) (node (lf 8560118009301034123428) (lf 5436448837) (lf 13503584176538181550126) (lf 3187075))) (node (node (node (lf 10268778629) (lf 138551351017536) (lf 10268778629) (lf 10268778629)) (lf 132503030800529) (lf 51682885550102) (lf 17114816699)) (node (lf 118209782161559) (lf 483355) (lf 15101321431) (lf 3244301)) (node (lf 125906229502117) (lf 178127595208773) (lf 9076843046387410583718) (lf 3293509)) (node (lf 7315267629) (lf 5436465223) (lf 62129856946257) (lf 126453501706256))) (node (node (node (lf 13892706439) (lf 126458870415456) (lf 13892706439) (lf 13892706439)) (lf 12550824083) (lf 15101272217) (lf 9445872513900345131228)) (node (lf 972878685320454294) (lf 11658630518499585720364) (lf 53332622934096) (lf 3244315)) (node (lf 10847144907794660253702) (lf 1468229559387742214) (lf 62129722662989) (lf 3244369)) (node (lf 15906349229) (lf 16040845519) (lf 8892402629997261095088) (lf 139648178307096)))) (node (node (node (node (lf 4764803079) (lf 126455112319016) (lf 4764803079) (lf 4764803079)) (lf 62125695688745) (lf 132506252353741) (lf 1859795)) (node (lf 14161240211) (lf 101717107957927) (lf 12839366271999406669900) (lf 141304359002305)) (node (lf 53330676293657) (lf 8523276335) (lf 59930162520101) (lf 3309867)) (node (lf 22542538801160) (lf 1044949476048404616) (lf 1957999) (lf 3195245))) (node (node (node (lf 22541666164743) (lf 123157516910646) (lf 22541666164743) (lf 22541666164743)) (lf 97318524493969) (lf 9003002018649834406084) (lf 2056315)) (node (lf 47832446984199) (lf 106115288703129) (lf 53332690001999) (lf 3227907)) (node (lf 55528357437477) (lf 141300197728417) (lf 61029808365607) (lf 3309885)) (node (lf 8560118009301034107016) (lf 7315497029) (lf 140203907735759) (lf 3309947))) (node (node (node (lf 11342585993) (lf 125358553464916) (lf 11342585993) (lf 11342585993)) (lf 1466419) (lf 9076770979996205891734) (lf 68727732019261)) (node (lf 12282159239) (lf 16845873339) (lf 140202699612375) (lf 3244303)) (node (lf 1026915284316102788) (lf 15369674949) (lf 15638257893) (lf 3227975)) (node (lf 4094009357) (lf 7449731143) (lf 62129789829200) (lf 1245208))) (node (node (node (lf 1771031555610981269512) (lf 126459138850916) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 3557187621) (lf 8255152219) (lf 9335178535360133824700)) (node (lf 155035032051730) (lf 139101174472891) (lf 53332622835744) (lf 3326241)) (node (lf 127005338443943) (lf 15503909063) (lf 68726792429645) (lf 3178845)) (node (lf 401455) (lf 62128917192783) (lf 1007715) (lf 1572928))))) (node (node (node (node (node (lf 1204357) (lf 1884262) (lf 1204357) (lf 1204357)) (lf 909359) (lf 12396716473473078771788) (lf 2056437)) (node (node (lf 7674638247921714299016) (lf 138553901154406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9002857885867424759972) (lf 14832853147) (lf 8523833439)) (node (lf 10805797015) (lf 139100905971885) (lf 9445746397716005191840) (lf 3309861)) (node (lf 127005338427527) (lf 127007486173319) (lf 139104396091621) (lf 3211615))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (lf 62125695672361) (lf 14430150867) (lf 16980549845)) (node (lf 5704687641) (lf 1107986675685277846) (lf 139103053766869) (lf 141304224686273)) (node (lf 10805780625) (lf 1432213955031777326) (lf 55531914428452) (lf 3260721)) (node (lf 92919941079177) (lf 745549) (lf 69826572574767) (lf 3211631))) (node (node (node (lf 9731907719) (lf 139650191573046) (lf 9731907719) (lf 9731907719)) (lf 106114751766697) (lf 1098999269854716100) (lf 8523833403)) (node (lf 100615582834835) (lf 833265998702641304) (lf 12913288357932669026382) (lf 3350935)) (node (lf 1315106070263595045) (lf 1153027620096901280) (lf 56631426072614) (lf 3309887)) (node (lf 1433773) (lf 14832771277) (lf 131407143362735) (lf 98965710602256))) (node (node (node (lf 1215997189231337478) (lf 123159664394326) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 3691405331) (lf 119311441764505) (lf 68727664771132)) (node (lf 2214797335) (lf 35738222026805) (lf 17114587351) (lf 3277077)) (node (lf 56628003282983) (lf 1026937276964839556) (lf 16175145189) (lf 3195211)) (node (lf 12685025453) (lf 14027448519) (lf 132507192107217) (lf 116558433779736)))) (node (node (node (node (lf 13221568645) (lf 98967321215016) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 16174948559) (lf 2056439)) (node (node (lf 1204243) (lf 139654889193596) (lf 1204243) (lf 1204243)) (lf 1098981675520925860) (lf 53332555817045) (lf 1153061709118619886)) (node (lf 122056529363094) (lf 1135012671898681516) (lf 1859683) (lf 3260711)) (node (lf 1035927981531652230) (lf 14564253893) (lf 139104396091565) (lf 3342687))) (node (node (node (lf 11208417415) (lf 126455917625396) (lf 11208417415) (lf 11208417415)) (lf 62126769446953) (lf 14430134419) (lf 16443416757)) (node (lf 1237015) (lf 106115288719541) (lf 139103053717709) (lf 1157564759124345024)) (node (lf 15100813457) (lf 4362575905) (lf 9003074085041039229092) (lf 3227955)) (node (lf 101716168319113) (lf 1794255) (lf 13503584177088541540398) (lf 3309935))) (node (node (node (lf 84122371432581) (lf 125357211287616) (lf 84122371432581) (lf 84122371432581)) (lf 132503030833297) (lf 6308945942) (lf 16980599003)) (node (lf 14429659287) (lf 4094124083) (lf 15101321435) (lf 3293449)) (node (lf 99517145063557) (lf 1613893) (lf 9076870068535266394310) (lf 3195205)) (node (lf 1417261) (lf 15906611405) (lf 1144046262788145326) (lf 117657408552976))) (node (node (node (lf 13892722831) (lf 138552827412566) (lf 13892722831) (lf 13892722831)) (lf 12148170899) (lf 15101272277) (lf 141304224653533)) (node (lf 101715631349911) (lf 68723839311925) (lf 53332690051105) (lf 3211543)) (node (lf 56628540203047) (lf 56630687883271) (lf 1080992019110461608) (lf 3342667)) (node (lf 11611185293) (lf 14966972615) (lf 141303419347121) (lf 126454038577176)))) (node (node (node (node (lf 1105927) (lf 117659019165736) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 15101206733) (lf 2056419)) (node (lf 3422740499) (lf 30239992635415) (lf 68725987057749) (lf 1148555360443678942)) (node (lf 1318945) (lf 8523358263) (lf 15436906723) (lf 3195179)) (node (lf 26940786663433) (lf 14564237449) (lf 1080994217999302828) (lf 3309923))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (lf 91882494582086001678942224) (lf 6241820741) (lf 16577781975)) (node (lf 47830433718279) (lf 106115288719513) (lf 1826911) (lf 3162371)) (node (lf 123708011454609) (lf 141300197728441) (lf 9003074085041038983332) (lf 3195197)) (node (lf 8560081976655523119240) (lf 6241787981) (lf 140203907735783) (lf 3195259))) (node (node (node (lf 11342520453) (lf 139650862661696) (lf 11342520453) (lf 11342520453)) (lf 132504104607889) (lf 9076798002144061571270) (lf 16846119099)) (node (lf 12282159251) (lf 1007675) (lf 140202833862863) (lf 3260685)) (node (lf 125905692565637) (lf 14295867589) (lf 9076870068535266164902) (lf 3342661)) (node (lf 4094009381) (lf 6376005711) (lf 62129856946225) (lf 131951059927056))) (node (node (node (lf 13892968591) (lf 131956428636256) (lf 13892968591) (lf 13892968591)) (lf 1482805) (lf 1008925627905638552) (lf 9445872513900345131196)) (node (lf 972878684850667656) (lf 11658900736126696767532) (lf 436900847076114464) (lf 3293467)) (node (lf 10847144912193109417990) (lf 14430101703) (lf 62129722662957) (lf 3260753)) (node (lf 15906218125) (lf 16040714383) (lf 9445818464107209818288) (lf 1376296)))) (node (node (node (node (lf 1543626759) (lf 131952670539816) (lf 1543626759) (lf 1543626759)) (lf 62126769446959) (lf 16175079633) (lf 1859763)) (node (lf 945853788618670227) (lf 101717107859607) (lf 12839492374438441861196) (lf 141304358904033)) (node (lf 53330676293649) (lf 1432179869768663086) (lf 55531981545509) (lf 3326251)) (node (lf 26391030841352) (lf 1044953874094915720) (lf 69826572574823) (lf 3244397))) (node (node (node (lf 22541666230281) (lf 125356540198966) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849705) (lf 990910679573217476) (lf 8523849851)) (node (lf 10256632912558071889926) (lf 101716973658265) (lf 69825498701911) (lf 3252619)) (node (lf 55528894308389) (lf 141300197695665) (lf 56631493189671) (lf 3326269)) (node (lf 385069) (lf 5167947789) (lf 140203907735727) (lf 3342715))) (node (node (node (lf 11342651529) (lf 126458065109076) (lf 11342651529) (lf 11342651529)) (lf 3691421747) (lf 9076798002144061472918) (lf 68727731888189)) (node (lf 14429642887) (lf 12550824091) (lf 14967070935) (lf 3326223)) (node (lf 1026919682631049348) (lf 14295801989) (lf 128108608659625) (lf 3260743)) (node (lf 7315365933) (lf 5302181903) (lf 62129789829168) (lf 92369177608216))) (node (node (node (lf 2951623176328392572936) (lf 131956697071716) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4094074917) (lf 8255168603) (lf 9445872510601273245884)) (node (lf 12550627475) (lf 139100906021045) (lf 53332488618016) (lf 3178789)) (node (lf 100616656707719) (lf 14430036103) (lf 68726792429613) (lf 3277149)) (node (lf 7449485359) (lf 53331750412305) (lf 1007667) (lf 1736788))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22461b584bd0899 0xa8e15186150555 0xa16142860d051d 0xe72147c26b054d) (w 0x181c33d42ab8aca 0xaf4144467b8cfe 0x18cc27184568cff 0x151c300829a9127)) (q (w 0x14c43048536912b 0x1c6418e81c48a63 0xc35e86bf0a6f 0x22661098078912f) (w 0x226e30a861f0aa1 0x10a444ec6270881 0x228626783b0913f 0x182c21f48a389b2))) (q (q (w 0x1864220443f888e 0x19d2223c6270cea 0x116a452c6270c9a 0x22a606788a78c66) (w 0x22455c63f0ccd 0x117a456c0c50196 0xddc22cc4590c26 0xd7c22148af89a2)) (q (w 0x1c3e3d6870e9163 0x22ce43c813110a9 0x22d615f82bd1025 0x150a45bc12901f1) (w 0x11cc41448b98a22 0x193434e86789053 0x22f63dc87669177 0x22ea45fc64d0cf1)))) (q (q (q (w 0x19e2460c3030c52 0x230e34d864d060e 0x231623a847310b5 0x231e23a846d10cd) (w 0x213a464c635054d 0x2122465c8130ad6 0xae441b48cd88e6 0xb0440848cf9026)) (q (w 0x1f92467c8cf056e 0x233c3f187df056a 0x234e1be855491a3 0x1a2a46ac37d08b9) (w 0x135422d48d78c7e 0x1f7c15d87e491b3 0xd5c21e48db916a 0x237e23a884c91bb))) (q (q (w 0x19da470c47510f5 0xdfc22f48e38c9a 0x110222fc63309ce 0xdfc22c48e58c5e) (w 0x23a6239883891cf 0x732475c69b117d 0x185414448ed8292 0x30637780c091df)) (q (w 0x1fda377c2470399 0xd5c21f48f18582 0x23d6129834c91e7 0x200a47bc41f0a19) (w 0x15c433e48f988ea 0x12dc27d48fb891a 0x23f62c3867a89f7 0x22d441382c1101d))))) (q (q (q (q (w 0x1c743c6876c91ff 0x732480c1c50756 0xbf418289038b7e 0x241e1378288920b) (w 0xd12484c3df0899 0xdfc004490b84a6 0x243e1818678921b 0x4a41a549118c52)) (q (w 0x714363871e9227 0x24560bf82a28e3f 0x149a48bc3030689 0x19440e649198c02) (w 0x22a627388a89237 0x2092378c7b30de1 0x204248ec80f0572 0x247648e82bf0566))) (q (q (w 0x247e3fb82b90ff5 0x24861cf83c50741 0x209a491c1790545 0x149a492c82b026a) (w 0x15c433d49278a22 0x24ae26588e69253 0x17c2496c4d508b1 0x1884154492f8b0e)) (q (w 0x193c24549318c26 0x24d609480f09267 0xaa249bc4ad0a05 0x1c740e249398c6a) (w 0x4ac26d850a8e3b 0x24f61f885d09277 0x144449fc59f0a85 0x250e129834a9283)))) (q (q (q (w 0x25162c782490bf5 0x251e09884db0225 0x224a4c6070d21 0x19aa4a5c0d1018e) (w 0x1214311494d8ae6 0x254602d80f2929f 0xcd24a9c48d0ccd 0xd7429949558466)) (q (w 0xeac45e87a692af 0x193434649598b62 0x25763d986bc92b7 0x16624afc0030e32) (w 0x2586296853303e2 0x258e17f83070399 0xeac001895d0ed1 0x25962b8866492bb))) (q (q (w 0xa024b3c8ed0515 0x1ecc3b4496984be 0x25b62fe852492d7 0x14b24b7c4bf0899) (w 0x194431149718b26 0x1b1c362427584ea 0x1b1e137809e8d8b 0xeac36987b50ec9)) (q (w 0x9c4311497380c6 0x25de09f819a92eb 0x198a4bcc2710399 0x4fc293497b8c7e) (w 0x20fc2b9884292fb 0xf9c2c883b092ff 0x17c24c0c5f90be6 0x17c42cd85f903d6)))))) (q (q (q (q (q (w 0x260e32a81cc8b37 0x114a4c2c2ef0669 0x15ec33249878172 0x262e10b83349313) (w 0x13f24c6c0af01d9 0xfec27f498f880a 0x1afc35e80029323 0x1afe01f80ec8d7b)) (q (w 0x1ec24c9c2ef0ccd 0xef433149958e3e 0x26664bc82a6932f 0x9ac143499b830a) (w 0x267e0be81cc933b 0x7124afc95f0389 0x17f429147198e32 0x1da63b483aa9343))) (q (q (w 0x259a4d1c2fb0399 0x25da4b3c61b05ba 0x7b414449a5845e 0x26a605387f8934f) (w 0x14ba4d5c25d0519 0x4743fe49ad8b2a 0x1ae435b8002935f 0x1ae605784528d6f)) (q (w 0x13e24d8c4e10d2d 0x2d407649b3896e 0x26de13882e2936b 0x1f3a4dcc64d0d1d) (w 0xc4c4ca49bb825a 0x26f634582070b62 0x3b24dfc25f0535 0x123422049c1806e)))) (q (q (q (w 0x27161b285329387 0x199a4e3c5730cc5 0x9cc31149c98bfe 0x60440949cb8856) (w 0x8bc40449cd906e 0xb8416f8622939f 0x15ec179866485bf 0xeac45e878685c3)) (q (w 0x195434b48bd8992 0x274e107807893a3 0x11424eac05f01f5 0x8b419a49d7815e) (w 0x268e18089a293b3 0xc2e18581c9061d 0xc3e24681170a11 0x10fa4edc4d50a09))) (q (q (w 0x180429249dd869e 0x17e41e485f293bf 0xd1c12089a293c3 0x79414349e38696) (w 0x27960f586770c36 0x1a2a4f3c06d0115 0x79c12d49e98b3e 0x96e1a58347041a)) (q (w 0x115a4f5c4d108ad 0x17ea4f6c42d0996 0x1a424f7c5f70a96 0x14442a249f189b6) (w 0x1d3e3dc874e93e7 0xcc15449f58ee6 0x4e414249f78062 0x27ee1f885ce93f3))))) (q (q (q (q (w 0x27f62d485ab1201 0xa9a4ffc5150aa1 0x121c0824a018c42 0x28162cf89f29407) (w 0x12b4503c4170a19 0x282e26a850a9413 0x14a2506c5730cc9 0x123421f4a0f8ae6)) (q (w 0x284e104834a9423 0xa2250ac06d0429 0xa9250bc6790c36 0x16742a14a19830a) (w 0x28762ce868a9437 0xa9250fc3690a8d 0x161c33b4a218c6a 0x289601585549447))) (q (q (w 0x14a2513c59f11ad 0x187c1434a2993f2 0x187c1454a2b8c12 0x1b140014a2d8c12) (w 0x28be26984588d8b 0x268a518c6370aa9 0x284c1524a338486 0x28d60e5830c9427)) (q (w 0x28de31681590515 0x1a3c51cc2110549 0xa3a51dc6350c9a 0x18e450c4a3d8c1e) (w 0x28fe31c828e9433 0xa2a520c3810741 0x134c45349a7934e 0x29160b082a29487)))) (q (q (q (w 0x27e2523c59f0bbd 0x167434b49f985ca 0xa8c10781129493 0x293610482a29497) (w 0x19f2527c5110a8d 0xa3a528c5710c7a 0x1bc1fc4a538c6a 0x9ac51d896294ab)) (q (w 0x295e4c1868e9477 0x222a52cc35d02b9 0x1f5252dc7d90462 0xe8252ec8850462) (w 0xd2a52fc41f0ac2 0x167c2a44a618262 0x2996255844094c7 0x299e2c483590a59))) (q (q (w 0x732534c20d1305 0x26e2535c30505fa 0x153a536ca6b041a 0x29341a54a6f8a2a) (w 0x29c61c08a5e949b 0x260a539c3690735 0x29d634a86910b7e 0x25ae1d5896b0ea1)) (q (w 0x15cc2bc8a7786aa 0x9ac06688c894f3 0x29f63188a7494f7 0x29fe1a58a33068d) (w 0x2a0633a86170a69 0xd1a541c9830d21 0x183c34a4a858606 0x7bc0ae46938d26))))))) (q (q (q (q (q (q (w 0xfdc44c46958022 0x274e01689d29133 0x294a457c469115d 0xacc53d4a87855e) (w 0x230e31488c294f7 0x117a48ac0dd1229 0x18ac4ab445f81be 0x26b631289ac92af)) (q (w 0x110a4e2c62b1389 0x18945404a898c5e 0x279618389e49503 0x259a4cdc6391335) (w 0x4b41a349678c0e 0x2a363098a009517 0x29b2484c4c51211 0x1b0c001433b8676))) (q (q (w 0x1aee35d80028d87 0x712001c6c10005 0x1c5c0e246c18e2a 0x71638d81c48e2b) (w 0x9a238bc72f04d1 0x1ccc134471b8e62 0x9a639682688e5f 0xeaa396c7650755)) (q (w 0x1dac1d547318ece 0x1d963b683aa8e67 0x144a1d5c76f0755 0x1e6428947678f2a) (w 0x1db63c985128ed7 0x144a3b7c7970a25 0x1eec32545138f22 0x1e4e3df864a8f23)))) (q (q (q (w 0x192a3cac7b70c95 0x1ed436c464b8f7a 0x1bb63da86ec8db3 0x1e123acc7b50eb1) (w 0x1ed43d247858f6a 0x1b063da86c08f2f 0x1cb2134c7b504d1 0x1ed4289472d8f6a)) (q (w 0x1b8e3dc86e28a27 0x1cda380c7b90e01 0x1ee43ce47378f72 0x1aee3dc86ba8f33) (w 0x1cc238ac7b90e29 0x1ee43b647318f72 0x1e563dc87948edb 0x1b92366c7b30d99))) (q (q (w 0x1ecc38146e58f66 0x1c363d9870c8e07 0x1d723a8c7b30ea1 0x1ecc38b475d8f66) (w 0x1d9e3d987668e2f 0x1eaa382c7ad0e09 0x1eb43a9479d8f5a 0x1b5e3d686d68ea7)) (q (w 0x1d7a393c7ad0e4d 0x1eb43bb475f8f5a 0xe3d680028eef 0x1cca0e2c7ad0389) (w 0x1e3436747338f5a 0x1ba63c686e88d9f 0x1d5237bc78d0ded 0x1e343b047558f1a))))) (q (q (q (q (w 0x1de63c687788ec3 0x1e2a3c0c78d0f01 0x1e34361478b8f1a 0x1d963c687648d87) (w 0x1b7a3a4c74b0e91 0x1d2c38446df8e96 0x1c4e3a587128e13 0x1baa368c74b0da1)) (q (w 0x1d2c39f46eb8e96 0x1bf63a586fc8e7f 0x2452395c74b0e55 0x18a44f2474b856a) (w 0x1e964cd82a28f1b 0x14d23d5c2bb122d 0x18743d6c66b0ae2 0x18ac21f8443091a))) (q (q (w 0x1ed609f85288f67 0x1ede09f89190501 0x10ac3dcc35f0011 0x189c2558441087e) (w 0x1ef6177880a8f77 0x107c2b3835d0745 0x269c006815c8f7f 0xd841d149178516)) (q (w 0x155248cc567083e 0x29b60c089e58c72 0x17ec32882490611 0x18942c3867b0cea) (w 0x29144f94a8f8ad2 0x7d433c4a918b3e 0x186454ac5971527 0x189c220843f079a)))) (q (q (q (w 0xa22223c4ab088e 0x186c32a89a7061a 0x107c2b683a0952f 0x7541de89009533) (w 0x20ba54dc5250a4e 0xa2a54ec8310b3e 0x18a41358a9f829e 0x2a5e3038a969543)) (q (w 0x19d2551c2ef0ff1 0x10ac0044a95952a 0x158c44d4aa591ca 0x6042a84aa78b6e) (w 0xfc0d04aa98b6e 0x1a4c0f38a689557 0x139c1a583470d22 0x8c455541e78c66))) (q (q (w 0x2aae09f828094d3 0x111219dc33b0695 0xcec1a34aad869e 0x28342ff8aaa8677) (w 0x2ac63a68352955f 0x2ace29285fd0cc5 0x240255ac40109fd 0x7c42cb4ab7859a)) (q (w 0xa1c55dc3cf1573 0x183c30a86770cf2 0x19e40f5891a957b 0x5b44af491b8cf6) (w 0x19343484abf82ce 0x15c42ce85de9583 0x4e40b0819a9587 0x2b16135899d054a)))))) (q (q (q (q (q (w 0x2b1e360873505f1 0x732564c26d0511 0x232565c24b0482 0x4e434a81a1006e) (w 0x2c435e46958322 0x167c0b58544959b 0xdf42ac4acf8a22 0xff420083aa95a3)) (q (w 0x2b56322848095a7 0x2b5e27984f115a6 0x178428e86850c05 0x1b0c0498ad70bc6) (w 0x97418d871f0e3a 0x4f40b48163051a 0x3ac0d0819f0272 0x2b5e322868a8127))) (q (q (w 0x2b6627885d915a6 0x1d9456dc5750bb9 0x13d426084bb0d12 0xc6c38f871d15b2) (w 0x2b4c25d8ad695b3 0x2b6c1d54add8bb2 0x13f426084bb0d12 0x2b6e18d871f15ba)) (q (w 0x30a56fc16b13e5 0x178a570c0030de6 0xca247dc4ff11f6 0x67a571c7150e82) (w 0x2572572c0ed0532 0x12dc3464ae78162 0x12342ef84f90b3a 0x193447186790ae2)))) (q (q (q (w 0x18f433c4ae98c66 0x14942878ad095d7 0x16742eb81610326 0x178434484fc95a3) (w 0x2bbe09e8ac695db 0x2012578c22f0669 0x257a579c6290126 0x2bde0b48af58146)) (q (w 0x2be60d0819f027a 0x2bee1578af30ff5 0x2b1257ecacb0f91 0x2c0657e8aff8c76) (w 0x2bec564834315e6 0x2bee31481170236 0x3f424784bb15a9 0xf435e86f50ed2))) (q (q (w 0xc6c18e8af90146 0x1bd6576840107fa 0x2b245654ad5900a 0x2bec56a4b03867e) (w 0x28c0108ae095ab 0x1fea582c0ed033e 0x2c261a18b07855e 0xcfe19f8ac91601)) (q (w 0x2c241a08aff0ff5 0x18a45768405067e 0xcfe3ff8afb15aa 0x2b4c16a82d70901) (w 0x5a40b186c515f2 0x13c4075819f0146 0x1ebc2da42d589e6 0x2b5634e880c8683))))) (q (q (q (q (w 0x2b1631d82af1589 0x161219fc33f15a9 0x1b1257dc7650f42 0x2bfe07680a3016a) (w 0x28c57f803d0d89 0x125426083aa9603 0x2c0456984ff09fa 0xabc07082a69617)) (q (w 0x180a586c63b04d6 0x58c38c4b0f8a36 0x1bd604986f49623 0x2c4e13582af0511) (w 0x21c443486f51076 0x1a743ff8629067e 0x2c562478438867f 0x1bd4585875706aa))) (q (q (w 0x2bcc57684011602 0x2c1c1a346f58c52 0x12ec27c4b07822e 0x5dc0cd4b17891e) (w 0xf405186bc9633 0x10041fe8769160a 0x2c1c5768b1b962e 0x1bd63ff833f0dea)) (q (w 0x18cc576c4e71581 0x203258fc883163b 0xb542f1857111c6 0x2b0258fc629163e) (w 0x2c8e4068b218c66 0x2b4c24784f9096e 0x24a62468928964b 0x2c92593c4ff0bc6)))) (q (q (q (w 0x2c7c5834b299602 0xc8c0e18326960f 0x2c9459487490647 0xc9e1958b07164e) (w 0x19e4583c64d1019 0xb544d98692963f 0x178c3268679091a 0x238c2b885df0b3a)) (q (w 0xabc4ce4b258c52 0x165c0f88b251076 0x19344718679079e 0x1bd4193886910e2) (w 0xcfc3ff86290ba6 0x19dc1e78596864f 0x1a5c2ce85e0867f 0x67a16ac64d05aa))) (q (q (w 0xab40b086f581d6 0x20dc592c26b01c2 0x213c31984e705aa 0x177a16ac11d1096) (w 0xa242ce825d161e 0x12dc23f83550d2e 0x2b4c24784f90872 0x18542008b010eae)) (q (w 0x39414882c90512 0xdc42a14b2b8322 0x1c443ad820102ee 0x146c36186bb0336) (w 0x123421c80a30a42 0x2cb62ef85710cfa 0x1674597c4e70d2d 0xff4582803d165a)))))))) (q (q (q (q (q (q (q (w 0x18cc314864d11f6 0x13e2598c2d5100a 0x1d0425b8731091e 0x167410383290d2e) (w 0xcd431a8b2d059a 0x2cc4434884b1076 0x10045958b05007a 0x193416a88fb07fa)) (q (w 0x1ffc19386290d02 0x20dc31d8b2485ab 0x474425885715e6 0x2b4c58b880c95e7) (w 0x2c6c5934b259602 0x2bcc5938b25101a 0x174c27582d50d66 0x68216ac3270ffe))) (q (q (w 0x2bce09c8327806e 0x19e258dc5770bbd 0x125455a4b258ca2 0x18a4049880c964f) (w 0x2cae06c80088127 0x24c4024b2d81be 0x24c56287fa8127 0x1a7458e40938c52)) (q (w 0x20044d780931663 0x1a2458d871e8127 0x12ec1d5831d0636 0x13fc55a84f907fa) (w 0x20142328441091a 0x2c6e2138629101a 0x9bc22d80df0011 0x7940ae4b338c2a)))) (q (q (q (w 0x2cde1a98528966b 0x2b244ce8acb0d29 0x2ce63e187fb055e 0x2ce259dc3530a45) (w 0x24c58d83fb080a 0x128259cc62905aa 0x11ec59ec72d0efa 0x178c2f083c107c2)) (q (w 0x10d432c84ff09fa 0x4b456287c8967f 0x2c6c59f84051672 0x2b1631482d50126) (w 0x18a4562869d15d1 0xc5c3fe4ac58126 0x201a58dc80d15d3 0xab41be8161140a))) (q (q (w 0x9ac070846508ba 0x109c3fd88050c76 0x2b1416a8b1b101a 0x2ce60ef8ac6940b) (w 0xc5434b859d0bbe 0x139c3fe83350622 0x193432c82770c66 0x1194070845a967f)) (q (w 0x18cc21384e70ff6 0x5ac2a34b3f967e 0x28125a1c5111683 0xb540498ac5167e) (w 0xf3c33c40939002 0x224e1bb889285ab 0xec2502c4af11b9 0xcd43fe4ac589ba))))) (q (q (q (q (w 0xc0c4d78b3f85ca 0x13cc56c40938126 0x1774528868a968b 0x13bc1d585a514a3) (w 0x1c7c2468495091e 0x2d1e5a2831b15b2 0x2d1a5a4c37d100d 0x2d1e113821d0c52)) (q (w 0xa6a5a5c1690d89 0x2d1c4024b4d82d2 0x2d3e34e8348968f 0x18cc5a8c69d1581) (w 0x2d56444885116a7 0x45c4d78b4f1019 0x22242738b5496af 0x2d561b4837d1686))) (q (q (w 0x2d5a5acc5710bb9 0xc7a5a3cb47042e 0xd0a5adc7490c8e 0xabc1534b5d855e) (w 0x2d8658687fa96bf 0x2d1e5a38b63935e 0x20025b2cb4f10e1 0x2d1e3ff8093168e)) (q (w 0x2d1e5a38303135d 0x1ff4584c2171611 0x2d3c4234b67845e 0x2c343e44b4f96ba) (w 0x2dae1188b69825a 0x12345b6c8bb1019 0x2dac11787fc96df 0x2c5c5854b6796ce)))) (q (q (q (w 0x18a45b784fe9617 0x203434e8b2896d7 0x1772594cb0b16d6 0x2ca43fe4b6b87c2) (w 0x1ffc0498b67045e 0x2d7441d4b29968e 0x2c2c5b24b67842e 0x8bc425821716ce)) (q (w 0x2ca442587cf025a 0x1ffc049822f0462 0xc0c3fe4b29968e 0x24c1178b29168f) (w 0x8741138ad89653 0x2b325b2c21716ae 0x2d9e14d8acd816a 0x17742918ad10c02))) (q (q (w 0x2dbe31b85750776 0x1b945b382670159 0x2b4631b8ad116e3 0x2dbc5688ad70941) (w 0xc6c38c86c10efa 0x2d144038b6509de 0x2d743fd8b57159e 0x45c4d788051002)) (q (w 0x87410b865904ee 0x2ca421a8093044e 0x109c232845a959f 0x1a2c16b871e95a3) (w 0x2b5e27e85d915ba 0x12dc5a2c0e115a1 0x18ec113821d15ae 0x3842738ad095af)))))) (q (q (q (q (q (w 0x11942204b578c76 0x12345b2c42716bb 0x1c7a5b7c62909fe 0x2dbc56ecadd0636) (w 0x2d725b9c227043a 0x2d5422b4b5d891a 0x220a5aac42708ca 0x13e25bacb5516a2)) (q (w 0x18a45ba84b716ba 0x2b7c4444b5d884e 0x2d7431986371106 0x2dbe5b785d916bb) (w 0x2c261178b0916e6 0x20dc56b8b5710ad 0x270c27f4ad7845e 0x2b1422b49c3884e))) (q (q (w 0x176456f885106fa 0x215c31988931386 0x281456b8b7316eb 0x8bc584884f08ca) (w 0x24c4008629084e 0x2b5a584cacf1652 0x2dcc5bbc23116d2 0x2dbe1178b6e96e7)) (q (w 0x2b7c22b837d10a1 0x18cc4e185d909ce 0x2dbc427885708ca 0x18a42138b7316ee) (w 0x26ec4254b6f845e 0x8c45678b0916de 0x26ee5948093045e 0x89c10e8add1385)))) (q (q (q (w 0x2b5c2328a0516ea 0x213c42589af084e 0x18a459489bb0606 0x239a049c093045e) (w 0x125c4bd48e781be 0x20e4422897f1377 0x2b3e2b985229387 0x85c56bc1170691)) (q (w 0x13ac2e986810d5a 0xabc5b4834c95bb 0x2c2610b85d31386 0x2c245858adb10b9) (w 0x89c10e823115ba 0x13ac2e986810d5a 0x2b7624b84fe95b7 0x2da415782170695))) (q (q (w 0x18fc5064b098462 0x2dbe431885d1653 0x270e2e98b091385 0x202c402849715b1) (w 0xb945b789c31616 0x1ab4113821d15b6 0x270e27585d30d02 0x213c42485731375)) (q (w 0x26ee11789c310aa 0x1b044e1c73505e9 0x19ac33182d115b3 0x2c262b9849715b7) (w 0xd0c1578845107e 0x2b4a585c277022e 0x13fc32082d10e3e 0x125c5b7c66b0cc6))))) (q (q (q (q (w 0x2dce422883f0ae6 0x2dd62b984971565 0x2dcc1578b690685 0x8741138b0b0462) (w 0x1ffc0498217045e 0x13fc2ed866a9617 0x2d8c172880b092e 0x2c2e0498b0b0ffe)) (q (w 0x198c2ff80e70535 0x125c5ba85730326 0x190c57b829a96e7 0xb3456c4af78bfe) (w 0x2bde57b866716ef 0x2dce4058b731009 0x176c331864115a5 0x2c04405849709fe))) (q (q (w 0x2dc438c4b7396e6 0x2acc1688b798326 0x28325bdc66b0cc6 0x167434b863d16ee) (w 0x139c5bd84f30bba 0x15cc113821d045e 0x14925bbc63310ba 0x2de62fe864316f2)) (q (w 0x13f42ee83e1156d 0x1c7a5bdc227043a 0x2dec5698b7d859a 0x12642488b79141a) (w 0x21942b98b7716de 0x2c2c5b9886310ba 0x26ec113821d04ee 0x2c2442449bb8126)))) (q (q (q (w 0x89c4dd8855109e 0x24c13b822f043a 0xb4439689c29377 0x198c1fe84010c82) (w 0x15cc09e85e30cd6 0x1d12584c49716ea 0x2dce1928b0b838a 0x2c244024b77859a)) (q (w 0x2dee19582771016 0xeac2f083e109f9 0x24c5bd4b7f95a6 0x25ac59d4b7b9376) (w 0xbd24b5c5fd0c82 0x2e0e09e8b81859a 0xdf42ac81610336 0x143c288885f0c6e))) (q (q (w 0x1cb439f874d1676 0x2834331849115a6 0xff4200859d12d6 0x21742b985e30bbe) (w 0x9dc1958b7b10c6 0x213a5bdc9bb0126 0x2dba584c11d1612 0x15cc09e85df040e)) (q (w 0x2c24402849716ea 0x2dfa584c2771016 0x81c38f8b6f0922 0x177c17482f10802) (w 0x15cc08e83350bc6 0x2c24431885d1092 0x26ee04989bb16f6 0x2c26232842711c9))))))) (q (q (q (q (q (q (w 0x89c2b98adb091a 0x202c13b822f043a 0x199c32088bc96df 0x2dbc4024b7b9156) (w 0x2df25b7c9bb0126 0x1d3459b813d040e 0x12442798b7f0e5a 0x10044b58a0d0cc6)) (q (w 0x15cc2f185df07fa 0x2df6132860292d7 0x199a5bfc4e508b1 0x1b0c3834b858c86) (w 0x2e263198696970f 0x2dbc405896b1009 0x200404989bb086a 0x22c631788b08127))) (q (q (w 0x15124b5c4830965 0x1c524ddc5a302ce 0x2dbe11c87230636 0x1a744714b8b83aa) (w 0x1a9c1818348971b 0x2e3e08b8809135e 0xb225c8c6a71641 0x2e4e142828d04d6)) (q (w 0xf407680210339 0xeac5808b60972b 0x20243538b23162e 0x1dca591c3d7096e) (w 0x1ff25cbc40b0e62 0x2e6e5cb8b99845a 0x20245cec6991641 0x2c8c5cd8b17101a)))) (q (q (q (w 0x13fc27c84b707ae 0x10e41a88217171e 0x1c8a591c80b0126 0x2e6e11c85830f32) (w 0x160a5cfc1d50772 0xee45d0c72d0f36 0x1a9c1a44ba383aa 0x2e9e5c7880a974b)) (q (w 0xd225d4c1d51741 0x16c43454bab8d42 0x2ebe2fe8511175b 0x8e40e081d11536) (w 0x2ec639887230f4e 0x2ece11c86c10e41 0x2e9e10b8093174d 0x2dba5d2cba51085))) (q (q (w 0x2e5c1da852903a2 0x2ede0fe8b9f176b 0x2ee61958217174a 0x2c345dc8bb716d1) (w 0x115a5dbc3030656 0x2eda5dcc63706fa 0x160a5dbc3d70976 0x2d744304bbb83aa)) (q (w 0x18dc5aa4b5d8656 0x2d745d588651112 0x2eec59d85110b5a 0x1dc43a787990f2e) (w 0x2d3c195840b0ee6 0x8e25a7c2170606 0x1e240e881fd0e4e 0xed41dc84c90a52))))) (q (q (q (q (w 0xf5c25b8b4f074e 0x2e443ed4b4f8656 0x12dc5a7812d0fae 0xddc1d847d7976e) (w 0x110422c84a7169f 0x20e42138465140a 0x1b143ab4b558c52 0x2d44ae4b5d86a6)) (q (w 0x2b25dbc4bb0122 0x2d45dec6b70dc2 0x2bc0488b1316aa 0xc0c3eb803f01da) (w 0x13fc27c84b704ee 0x61450a47d78c52 0x217c0e68a158b76 0x18ec56887cd10c2))) (q (q (w 0x2d5418b8b6e8f9b 0x2e4c18382ff0f9a 0x6640fe80ed015e 0x14a4288813903a2) (w 0x2e5c1da83b90a46 0x18a410b819101ca 0x2b4431d8b548f9b 0x3b442480af176e)) (q (w 0x1f3401f822d0806 0x1f361eb84b70976 0x16dc5aac69912b5 0x210c42088470c6e) (w 0x2f0634c8ac0977f 0x384568886110ca 0x14445df8bc38c76 0x1e645dd8b3b178b)))) (q (q (q (w 0x12dc20587730e9e 0x2f142914bc787ae 0x12dc5e383b50772 0x3b40cb829a978b) (w 0x2c405a86ba978f 0x2cec3008bc71793 0x1dcc3a787991776 0x1e1c2644bcb8816)) (q (w 0x2f1c05880b50d76 0xed41dc85230c02 0xf5c5e28bcb074e 0x2f2e3198ad0978b) (w 0x3b44248857015e 0x1f345e2803f045a 0x13fc59180930fae 0x1f365d384f9096e))) (q (q (w 0x1f5e1818b691749 0x2e464238b911085 0x180c4d5c1391355 0x2f1637380ac974b) (w 0x258a5e6c6c50ec5 0x1c5c38c4bcf830a 0x2f3c4444bd185a6 0x2f4e1088962979f)) (q (w 0x16742db8adf10a1 0x215c34c863312b6 0xc4438e4bd590a6 0x2edc0764bd78d86) (w 0xf5c5da803f0806 0x2c3442281fd0976 0xf5c25d8ba30656 0x211431d8b449747)))))) (q (q (q (q (q (w 0x12dc5d18855062e 0xc0453a4b4590c6 0x2e8e35082af068a 0x221c0cb86010a8d) (w 0xda41be80ed178e 0x11945688457015e 0x36c0044bb5884e 0x2b4445880e381c6)) (q (w 0x18cc422842708ca 0x18cc5da84b7111e 0x1f344318b45111e 0x2e9c27f84f9096e) (w 0xeaa3e6c0931646 0x74c2be82390e56 0x12ec260866303fa 0x2bda591c63f1156))) (q (q (w 0x2bde0ea80e703fa 0x19ac0e981fd15b5 0x47413b8b6315ee 0x2d160ea8b7695ef) (w 0x198c0e981fd16f1 0x2d143334b798cd6 0x2d160ea8bb30c86 0x2c8c5b18b7903fa)) (q (w 0x9dc08e811b15ee 0x74c0fe8ab695ef 0x15f425d88ab1647 0x13fc1eb863f0cc6) (w 0x2e9e38b860296f3 0x16c45dac5110c05 0x198c2be840a976f 0x2ecc39486430ef2)))) (q (q (q (w 0x2f661eb87298472 0x15fc5edc1d30cd5 0x1cec3bb840a97bb 0xf5c5efcb7b05ea) (w 0xd4421c4be189fe 0x2f640e18be097c7 0x2f665f184ff17ba 0x1c745f0c7790815)) (q (w 0xf5c5bd82e917cb 0x2fa61748b8497cf 0x2f6410c8be709fd 0x180a5eccbe317ba) (w 0x2e540ce8ae1052e 0x190421c85210a36 0x3b405188bd15b6 0x2f6401f822d0436))) (q (q (w 0x13fc1eb8bdd17c6 0xf5c5ee8728852f 0x2b4441c472989fe 0xf5c13b8bde97b3) (w 0x2f9e0968baa97bf 0x198a5efcbdf09fd 0x2fae2be83b51342 0x2f7439481c317bd)) (q (w 0x1ca657b84ff17d6 0x13fc5f583d717c9 0x27d42054bdf97d2 0x1ca410c8bde93eb) (w 0x2b42394caf717ba 0x1ffc5e588890c6e 0x199c1678bb51797 0x2f7e05784b70c86))))) (q (q (q (q (w 0x1b0439a82f516f5 0x86c076827717be 0x2fac394803f045a 0x13fc1eb8b79052e) (w 0x2f74049827715ee 0xb345d942978f9a 0x215a394c8ab03fa 0x4e45c94af789ce)) (q (w 0x2f745a28ada96f3 0x1ca408d811d03fa 0xa5c27c811d0236 0x24c13b87cd17ba) (w 0x1ca65df8844852f 0x27ca3e6c0230a8d 0x2f1a5a2c1ff03f6 0x1c8c13286bb016a))) (q (q (w 0x21525dfc2391766 0x14442924bd597aa 0xabc4d1828497bb 0x2f961f0854297bf) (w 0x2443624bed87b6 0x202a5f7c19901da 0xc0c5894bf18606 0x1f325fac62917e7)) (q (w 0x2c7442b47cd8042 0x2fc41a44bf790aa 0x8e40e0832497f3 0x2fee0fe87430e4a) (w 0x2ff608b8bf9135d 0x6643008b9f0a49 0x2ffe0768bc703fa 0x2eea600c3b506a5)))) (q (q (q (w 0x30042948c038772 0x1af4362879f0eae 0x301e273888e980b 0x22242b0837d1461) (w 0xb5c1924a31911a 0x302e2db85f89813 0x1e6a606c5110a45 0x258c1464c0f8d6e)) (q (w 0x9ac5ef88550c52 0x18a4181899c97bf 0x2a1c447499d855e 0xe9c2054c11933a) (w 0x16fc4dc4c138752 0x304442a885310ae 0x138c1d84c1197be 0x238c5c88483079e))) (q (q (w 0x211c31483031176 0x210a5c8c845106e 0x305642288370d4e 0x1b8c39884950159) (w 0x7e404882390e46 0x7440cc8bdf01da 0x14a25efc2770272 0x128260bc3bb0782)) (q (w 0x1af43bf8c198146 0xc7a60dc7690e66 0x1cac0fe82390382 0x305c39983ab0e8a) (w 0x130423d84ef17be 0x1fc1e189728e57 0x3b40488ae1003e 0x1304395803f044a))))))))) (q (q (q (q (q (q (q (q (w 0x1cae27784ed08f6 0xab24b9c1d51735 0x2f7e31d8b9b81c2 0x1a2c5e883d9176d) (w 0x1c8432380910f2e 0x66411c8bb301da 0x2ede0fe827703a2 0x1e9c247874f1801)) (q (w 0x1a2c1ec85b11762 0x2f7429285290bfa 0xedc0fe8b9f176e 0xabc5cc4bb189fa) (w 0x3b4057863b051e 0x2d8c5d88b99807e 0x24c14b8c150e56 0x3b45e48722976f))) (q (q (w 0x30760e881990472 0x14943008ae7178d 0x2b9e5ca8c171752 0x1a403f83c300c5) (w 0x1aec35b86db0da6 0x307407680b50162 0x130457381d10332 0x2b9e27784ed08f6)) (q (w 0x180421b8b8b0a45 0x1c940c9829b16e2 0x1c8c5e481d10472 0xd4a5b8c1d10472) (w 0x2e2e2d887a70e9e 0x12843bf875306a5 0x10dc5c583a9183f 0x149429485fd0d16)))) (q (q (q (w 0x2dc460b897317ba 0x16c24b9c1fd0236 0x1af434587a907b2 0x14945ca80b10bfa) (w 0x2e7c60e8bff17ba 0x10dc2914b7183fa 0x300c5d78b3b9676 0x2fbc60787570f62)) (q (w 0xa640ce4b8b876e 0x2c45c5cb8b173f 0xfc1ff80ed016a 0x2b9c4b984fd16e2) (w 0x24c13b8bb703fa 0x25cc5b14baf852e 0xa5c277809304ee 0xc0c5b4834892e7))) (q (q (w 0x85c3958845106e 0x2b9e0fe8ae696d3 0xa3457081391729 0x3b433c80910c36) (w 0x20dc01f86290606 0x2b9c3958b69108a 0x2dc45d8472b891a 0x186c33c4ae789fa)) (q (w 0x18a41818b69851a 0x2e64422883716e3 0x14a421b8c049733 0x1e6c37680c29763) (w 0x4e45ca8bb11806 0x3b4048848d1732 0x2d45c546ed807e 0xffc07680910dda))))) (q (q (q (q (w 0x7f427e8ae7007e 0x2ebc14b80930e56 0xf045d446ed92e6 0x71424a8bc48e57) (w 0x3b404883131202 0x86408e82770332 0x25ce260847b0446 0x305c573c3131201)) (q (w 0x11ec26089731717 0x1bb41118219052e 0x2eec38f87a292e7 0x2ea624780ac9733) (w 0xf6459d85fd0d15 0x1b9c3ab8ba91202 0xc4c5cc81c50e3e 0x9dc0cc80ed0122))) (q (q (w 0x13f41db82230432 0xc4c5cc4b3b823a 0x2f742fe89bc975f 0x14925d7cbaf0a4a) (w 0x1a2c18985fd1732 0x2cec1db8baf07b2 0xa5c049897309fa 0x1bb41118219023a)) (q (w 0x25ce58488628ddb 0x2cee34c869d10a5 0x2cec42b86a71119 0x2ebe23d88bc9677) (w 0xa6a5d8c43716b9 0x8e413287231792 0x1a844474bb79766 0x2cee59d888b10aa)))) (q (q (q (w 0x24c376821717fa 0x2f265f88284978b 0x2c345fb4bef855e 0x30425fbcb3b1722) (w 0x2ff659d8b910c76 0x2ff25ffc3c10a45 0x18a45b4498d931a 0x2ff62db869296d3)) (q (w 0x222c4478887180e 0x2f5657b8bd4980b 0x3014349859d15bd 0x2dc4608c88f180e) (w 0x4e40cc898d17aa 0x218a4c6cb3b091a 0x10dc60f4bd58c5e 0x99c5d88526983b))) (q (q (w 0x305c5ca8bc70c02 0x2efa5cfcb9f1763 0x1d140fe83250382 0x2c45cf803f0006) (w 0x26345fb8b951762 0x24c14b86ed178a 0x2e7e34c8808931b 0x108c2fa4bbf901a)) (q (w 0x1f6444385b70ac2 0x15c45df888b111e 0xdf42a74bc5842e 0x307e2db8561178f) (w 0x222c44788870a1e 0x2efe21b8bbf0a46 0x2f145df8bc312e5 0x25ce24687290c76)))))) (q (q (q (q (q (w 0x1cc25dfc5110f99 0x102c3b986e31752 0x211c34c88428dc7 0x2f3c5e98b2e9753) (w 0x2ea431d826b055a 0xcac3148b930cda 0x211c27387288cdb 0x2f3c5e989b88e53)) (q (w 0x30141358b69055a 0x2b845df87290c76 0x301c4b94729815e 0x2bc5708bbf0cda) (w 0x64407287290122 0x1bb414b848d0126 0x3b40488139045a 0x19b64c6811d0332))) (q (q (w 0x14a2394cc17175d 0x1d3c3cc83531776 0x1b8c20580a30ee6 0x1b8e60b872909fa) (w 0x1e8460787811831 0xea460e85291776 0x1b8e60b8b950dc6 0xe72394cbdd02ed)) (q (w 0x8b437147998846 0x24c3368277023a 0x19b64c686ed052e 0x25ce319869915d9) (w 0x2f5a570c3110e31 0x66407680b1016a 0x19b437182230432 0x1bb414b809304ee)))) (q (q (q (w 0x19b64c6822d023a 0x1994371c51d0c05 0x46c5d982d3059a 0x1bb60e8863f03fa) (w 0x1fc27683ff1759 0x1b5c39380630472 0x2efc37086e70f2e 0x2445de80ad003e)) (q (w 0x7440cc86ed01da 0x18fc0fe8499092e 0x26360488bbc8ddb 0x1a2a576cb9501da) (w 0x2cbe26084fd07b2 0x2ea62bf81d30cc9 0x7f408d8b6f16c5 0x8e401f8aec96df))) (q (q (w 0x2dbc597872d0e42 0x126424b82770dda 0x18fc5d481fd0922 0x2b439686e08ddb) (w 0x2e2c0cc80ed0122 0x9dc376811d165e 0x7f42488499092e 0xf92376c63f1752)) (q (w 0x7f45db437586ea 0x64c0e8811b16c6 0x1fc1ff872c95db 0x1b8e32d86e296df) (w 0x211a4d0c9a10cc9 0x9ac5af4b8b89ce 0xd4c37189a096bf 0x8e40e1826905ea))))) (q (q (q (q (w 0x1c9c39c806316de 0x2d400f87530dae 0x2ef437086e70dca 0x2bb40768091015a) (w 0x125c248849904ee 0x1ffa00fc19903a2 0xb4c3714aed95a2 0xd4c36082e91342)) (q (w 0x1b9c3a984970932 0x3b404880ad0dc2 0x66400f811d0432 0x7e24b827703a2) (w 0xab2056c0130011 0x222435883fb13de 0x13f431d826b111a 0x2f2c25b8b8b09ce))) (q (q (w 0x1d4e195865909d6 0x1d4a4f7cb091071 0x190c07086650ae2 0x1d4e24b8ae305d2) (w 0x2b8c3a986431769 0x9dc5de809513de 0x2e5424684970126 0x26345d84753823a)) (q (w 0x88c5ca87531613 0x85c13b811d0432 0x19b400f84970dda 0x1ff23a9c093052e) (w 0x2e545844b6196c2 0x2ea2584c49704ee 0xdd25b7c57f12da 0x5a40b580670b5e)))) (q (q (q (w 0xa6c39886d90f2e 0x1d7413287230e42 0x7f45fd8bb30472 0x13cc2778b6f01ce) (w 0x1d4c5b08b090236 0x126424886ed003e 0x201404982970cda 0x19e01e89b4803f)) (q (w 0x2f6a14bc3bd0755 0x2cbc194437583aa 0x240438a87410b5f 0x1a5c2db86b48cdb) (w 0x139c57646d98d22 0x38440686ed8c66 0xb344f7866d0632 0x124432f833505e2))) (q (q (w 0x19b619a848d0932 0x77c0cd8b950e51 0x1d1438a870f027a 0xb34563470f8e82) (w 0x1c4c3ab4729866a 0x2e545ee8b3702ee 0x4f40ef819b182e 0x13f2394c3350e52)) (q (w 0x13f23a9c47b1826 0x12841d283b70992 0x1e143bb87810ea6 0xbe439a873b0e7a) (w 0x109c23288d48f2f 0x67c01f8796936b 0x9dc0df83190402 0x19b43948335059a))))))) (q (q (q (q (q (q (w 0x65414d466d84ee 0x1b0c59b82670162 0xbc4360871d0e9a 0x3072394c4990cc2) (w 0x2cdc3a787730ea6 0x4f40ef8529182e 0xc5c01f87290f2e 0x19b40338ae5062a)) (q (w 0x19b619a82cd04ee 0x5dc38585af0e61 0x2f7429285fd172a 0x2b1c09e81df0336) (w 0x125424b82cd0e1e 0x1ada2d7c277091e 0x2c1439a803d0146 0x9dc2d781bf05f2))) (q (q (w 0x19b424b8335059a 0x14a22d7c093003e 0xbe409e81df086e 0x28c03380030e76) (w 0xb3433684970b5e 0x7c0498277066a 0x3b4010898c8b5f 0x18a45ea466d833e)) (q (w 0x1ca62d78b608e1f 0x12343a9cb650ffd 0x263631787fe8f2f 0x2bac59747978f2e) (w 0x6824f7c6a70ed2 0x2da44224aeb96f2 0x2bb65f88bef182a 0x22ec40489ef1019)))) (q (q (q (w 0x19c35e8bf11016 0x18a440549ef8146 0x123c39487fd13de 0x16bc3cb8497092a) (w 0x1d4a2d7c48d0126 0x95c5fc4729931a 0x202c40487c30d4e 0x125c4d781170236)) (q (w 0x16be04985af0f2e 0x11623a9c0af08b1 0x3945754797896e 0x18cc5ec498d8322) (w 0x1aec25d80b1108e 0x27be05784b70e62 0x1dd2575c1390a51 0xfc20580a30d7a))) (q (q (w 0xb945bd4b09807a 0xed421c4b37931a 0x2c2459f898c96c3 0x13fc27c83d716c2) (w 0xda43cb4b3f8126 0x7c59f4797815e 0x198a59fc7290b5e 0x1da421c847f0a42)) (q (w 0x67c05180210d7a 0xf5c58480ed0342 0xb341008aee96df 0x2c2419a81a1033e) (w 0x2d841eb8b6f10aa 0x2cfc31484ff09f2 0x16bc00f809304ee 0x1a403e4aef8e52))))) (q (q (q (q (w 0x1dd40b180630816 0x1af457686d50dba 0x28c09c813d0042 0xcac07681a1033e) (w 0x2d841eb8b6f1612 0x7c04984ff09f2 0x1dd657787290b5e 0x10e2576c24f0bed)) (q (w 0x67c0b18adb0a42 0x2d8c577c1a1027a 0x47413b8b3f81d6 0x1f6c12b888c96df) (w 0x2de418d8af896f3 0x3ac0cf8b6302c6 0x202c3148b8f1176 0x26bc08d8b6f17e2))) (q (q (w 0x7c04987750e52 0x38416447298b5e 0x4e440686ed050a 0x1c5418c82010336) (w 0xcd45f482e505e2 0x7c3fe819101ca 0xf5c5f5840b0ee6 0x24c2d784ff09f2)) (q (w 0x1bc406146ed807e 0x2fa457282010e32 0x3b4048819f0042 0x21243178b368187) (w 0xf5c0d0813d0186 0x1bb427f8beb09f2 0x27d2061c5af003e 0x2ce2376cc01076a)))) (q (q (q (w 0xb340cd85290402 0x132418c8ac68eeb 0x1cec3c287771826 0x1dd409e82f90e6a) (w 0xfc37682cd07ae 0x9dc19a82e5131a 0x1c3c27f84f907ae 0xddc59684588e1f)) (q (w 0x129c23283b11162 0x212442a8427095e 0x24c27c84b70e1e 0x30c2d78729003e) (w 0x199c32084c88187 0x15fc5c0470f9156 0x9dc5c187371566 0x1e1438787370656))) (q (q (w 0xfc20587730ee2 0x13fc5f584f907ae 0x19b613b866c8e1f 0x2c84602470f8e1e) (w 0x143c28881611462 0x2545c886030536 0x27bc25d847f1676 0x1dcc25b86bb0e62)) (q (w 0xa6a3bac3d70816 0x14a4300819501d2 0xf43ba83b90a46 0x6561eb803f0dda) (w 0x210c3e482570fad 0xfc1958195108a 0x13e4387866d161a 0x7c04980c309fe)))))) (q (q (q (q (q (w 0xf2c25940c38b5e 0x97414441958886 0x1a4031807c8cdb 0x6840cf813d02c6) (w 0x102c36d86d3007e 0x28c3bd86bb0d6e 0x2c1203ecb0100ce 0x2d841eb807d1612)) (q (w 0x7c04984ff09f2 0x2bb203ec0c30b5e 0x26bc03e40c38b3a 0x22c422f8b2a8ddb) (w 0x20342738465114e 0x9dc59f87ff084e 0x7c03e811d0b5e 0x304458e880c88bf))) (q (q (w 0x24c22f8b3b17ee 0x2cca22fc07d023a 0x110c14683cb12d6 0x22c434a84270c5e) (w 0x1f0c58184650846 0x1a56213862f0d5a 0x20243e182570691 0x1a5634086590d2a)) (q (w 0x20243e18257171d 0x13ac34a86ad9016 0x2fc234ac11b022e 0x2bba387c2e51156) (w 0x9dc5b187ff01d6 0x46c34a86ad023a 0x1f4376845f0e1e 0x7c04985af0e52)))) (q (q (q (w 0x1f634c88be803f 0x7c40240938c52 0x1d943d08580803f 0x16be178895e88bf) (w 0x240234ac49709f1 0x190433346ad8772 0x15842db85508ddb 0x864111871c8e1f)) (q (w 0x16ec0c285508e53 0x7e00f88008eeb 0x18d45d1824d14e9 0xabc1a247778d42) (w 0x118430e854e8f0b 0x1f5e2b0837d0b6e 0x29d245fc6170d2d 0x90c52b496b8d42))) (q (q (w 0x16c24c6c6a1049a 0x4b41a449ef8f5e 0xf742a349f584ae 0x28c60b5851115be) (w 0x26342b085b713c1 0x2ee252bc6a10b6e 0x21a572c465084e 0x1162046c08d0212)) (q (w 0x2bb6057810986d2 0x19da577c3af0965 0x4f42944af98ca2 0x1a3430b854e9607) (w 0x130425d8764960b 0x130425d87689613 0x137c27283b09643 0x2cde07088c89667))))) (q (q (q (q (w 0x278a59cc5730bc5 0x100c27f49e3825a 0x93412181cc8807 0x2d8e30d828a967f) (w 0x10e214ac2950c05 0x109c4584b6f892e 0x2dee320866296f3 0x11625c0c2f10669)) (q (w 0x3c1cc4b8386fa 0xd9c1cc4b8f8742 0xd6c20d839a86cf 0x10bc0044b9180a2) (w 0x2cde1358b36972b 0x22922cdc5bd0b35 0x1a3a5d1c58d095e 0x8fc0e64ba98b7e))) (q (q (w 0x17d44e88bad8492 0x2ec65f684fc975f 0xdc25d7c5b7175d 0x1d543d04bb7804a) (w 0x2f162c08bc386aa 0x2b345e5c1710535 0x2f3e38e87190d86 0x2f561ec83d50a85)) (q (w 0x158c5d74bb19762 0x2f5e12e8602975f 0x2225ecc1390515 0xcd25edc08b0016) (w 0x5e41524bed8452 0x2fe626e845697ef 0x307a5fdc1db0285 0x158c5544c058c66)))) (q (q (q (w 0x1a5c2ce85449553 0x303e333863d0bfa 0xec2608c2ef0cc9 0x1e6c2c04c138946) (w 0x1bcc05f4c158d82 0x2c0324c198006 0xa8a005c0890116 0x10342854c1d815e)) (q (w 0x133c0874c1f89b2 0x308e1f7838a9843 0x3ea612c04b0011 0x1aa45424c2780aa) (w 0x30ae31a89b89853 0x10fa616c6a50ce9 0x161c33a4c2f8956 0x293453583469863))) (q (q (w 0x18d419d4c33819a 0x30d659f834a8677 0x263261bc34705fa 0x254a4c6c6310b6e) (w 0x33c46c495385ca 0xa451248d988d6 0x30e62c485fa944b 0x30ee154802901ed)) (q (w 0x113a61ec0d508b5 0x17a45c64c3f815e 0x26e42df8a6b068a 0xcee34e833a8bd3) (w 0x30da620c69d1371 0x10142f14c378d4e 0x311620284fe9887 0x27ca623c0c50011)))))))) (q (q (q (q (q (q (q (w 0x45c4d94c4982de 0x3d401380fa9367 0x29661af8a589897 0xd52626ca2d0a65) (w 0x1a5a627c6b70e9a 0x269c0ae48999132 0x314e08b84f898a3 0x226203cc0790225)) (q (w 0x18bc14448998c36 0x315e17288aa98ab 0x31662c581550a5d 0x2262dc5150a5d) (w 0x117262ec0d701ba 0x296421f4c5f884e 0x318e017818c98c3 0x1b12632c2170bbd))) (q (q (w 0xf92633c0b3016e 0x109c21e43e59212 0x1a4451c898298d3 0x26441ce4c6b8d26) (w 0x456082811498db 0x31be237835d0879 0xa2c630c46f18c1 0x31ce104818c98e3)) (q (w 0x19da63ac41f0bf5 0x12e427c4c7792c6 0xdd419a4c798922 0x107c2854c7b85e2) (w 0x31fe05c845098fb 0x188a47ac2bb11e9 0x9bc0564c818a2a 0x1114641c2850512)))) (q (q (q (w 0x321e2df8692990b 0x322634982130225 0x140a645c47111c9 0x1e42646c41f08d2) (w 0x5641464c8f838a 0x324e1bc854e9923 0xa1264ac6310b86 0x1a3264bc2bf02a2)) (q (w 0x2df264cc6310b6e 0x119c4544c9b85a2 0x104c1d84c9d884e 0x2ebe3188bae993f) (w 0x135e2de84d70d25 0x1172650c69f1275 0x7c40ad4ca38c6e 0x329e1298912994b))) (q (q (w 0x2352654c12901f5 0xaec14248d58c6e 0xd742214cab82a2 0x32be26d8692995b) (w 0x16f4658c4e90d25 0xd9e5c783669967 0x189432683050ced 0x1c0c0a24cb58b2a)) (q (w 0x32e628a8956996f 0x299265dc35d0a61 0x47427c4a658c4e 0x25460938950997b) (w 0x32fe093805901e1 0x330622083cb0885 0x142a0cac1950881 0xc422d4cc3825e))))) (q (q (q (q (w 0xf342cb4cc588ae 0x37c1c28458998f 0x3326017845c870b 0x32b2665c0b901d9) (w 0x189c5024cad8c56 0x33362138465140b 0x314a667c2bd1509 0x18946184c53891a)) (q (w 0x1aa409a85069863 0x334e26a88e699a3 0x335620b83590735 0x17ea66bc4db0a11) (w 0x5441454cd984a6 0xd7421f4cdb8c5a 0x22bc49583b099bb 0x2be62c38af89257))) (q (q (w 0x24aa48cc0551231 0x12c069837f19aa 0x33562158cac9257 0x24ca66fc4d90a09) (w 0x1aa448749338996 0x288e3128a22921f 0x338631b837d0aad 0x2622671c1350a15)) (q (w 0x136c661498985e2 0x339611785e09987 0x2352673c2ef0501 0x17c48b4ce9885e) (w 0x33b620785f899d7 0xe82677c6e50e71 0x11cc66e4cf186f2 0x31a61ae8c6899e7)))) (q (q (q (w 0x116a67ac42d08b5 0x14b267bc42d09be 0x32942964cf98c3a 0x3296305861d0a66) (w 0x30ea67dc41f0745 0x1a9447e4c3b81a2 0x33fe15b8c3699fb 0x19342c386990ce9)) (q (w 0x18d434b4d018c4a 0x12ac34d88a49a07 0x341e0c082a89a0b 0xaa2684c62f0515) (w 0x18b41454d0b8c3e 0x17c07c4d0d84d6 0x33ae67580f69a1f 0x56a688c70d02ed))) (q (q (w 0x18d415641ef83de 0x345615882889a27 0x345e15881511a19 0x166a028c0510735) (w 0x166e34f83ad0826 0x116422d83891729 0x2444af4b958c6e 0x346618a829b0622)) (q (w 0xa1a68dc20d0b9d 0x1bba68ec15104da 0x18e415246ef8476 0xfc4015838a9a3f) (w 0x153a690c3990746 0x11ec1d54d238c62 0x18dc4da4d258782 0x25d631c8974936b)))))) (q (q (q (q (q (w 0x349e2db86310aad 0x34a618d831d1201 0x2952695c51514d9 0x4c45d54a558822) (w 0x1a8c09881e69757 0x34b605286c483cf 0x34be0f581f70111 0x24ce252842d1265)) (q (w 0x34c620684170761 0x31a2699c0cd0545 0x10b45fc4c698c56 0xbcc3334bf98c66) (w 0x17c23980fa9a6b 0x34e602d80f09a6f 0x2372695c55f1a55 0x76c60a48dd8952))) (q (q (w 0x199c33283c10dc6 0x2f45a681449a77 0x1c7438c86c30e06 0x34b423f87929a7b) (w 0x34fe29f8603089e 0x126c6a0c1db0cd5 0x34b436183ab0e3a 0xf6c69f8281014a)) (q (w 0x114429f860308fe 0xbbc6474d3f889e 0x180c23f8d3f05da 0x323e22784510a7e) (w 0x84e10983f70b99 0x34fe1798d410501 0x2f414d802508a1 0x35161ea83729a87)))) (q (q (q (w 0x2a7a6a3c3c50be9 0x11945bc4d498c5e 0x352e23988b096f3 0x353634b84b7089d) (w 0xa2a4ffc18513fd 0x165c33b4d4f8c42 0x11946564d51895a 0x18c44dc4d53884e)) (q (w 0xb9433e4d558b6e 0xcd424685711aaf 0x47c6acc4ff0bc6 0x2f1a6adc233080a) (w 0x12dc3494bc78a2a 0x18642304d5d8b3a 0x4d41a54d5f8d2e 0x18fc25f868a9ac3))) (q (q (w 0x35962c086649ac7 0xd0a6b3c6310d21 0xbec68e4d698252 0x3c268ec2bb0c5a) (w 0x17726b5c0d10092 0x39c2294d6d8b3a 0x35c61ae84449adf 0x16f46764d738c56)) (q (w 0x60c1c0855499db 0x35de1e4852c9aeb 0x275247bc47511ed 0x33407849d588ea) (w 0x35ee02f80f09af3 0x2b4a6bec2e50689 0x11126bfc0430da2 0x3fc04f4d818c32))))) (q (q (q (q (w 0x3fe11e89e6813f 0x14324f3c05f01e5 0x12fc27c43e987d2 0x361632286029b07) (w 0x32f26c3c3b70941 0x11bc2864cbd897e 0xf544b74d89883e 0x27fe31c89fe9b17)) (q (w 0x12fc6c6cc3f0545 0x36460f585969b1f 0x24a26c9c11d0669 0x324674492985ca) (w 0x365623688d499d3 0x300a6cbc63d0d21 0x11a46694c038bb6 0x32d634e8cb499a7))) (q (q (w 0x31a26aac6991aa9 0x11cc66a4c6988ca 0x33a62368ce89b33 0x2a823dfc46f0f7d) (w 0x95c5f34aa18562 0x2aa63188aa897cf 0x2be2637c62b18dd 0x11d448c4af98c4a)) (q (w 0x243e314890e9233 0x227a6b5c2b91ad5 0x11bc3dd489f894e 0x2a5e3268a968f77) (w 0x2f8a3ebc6330fad 0x11b44954d9b8936 0x1eae34e87aa9257 0x2af26cec2af14fd)))) (q (q (q (w 0x18d45e04abd8c0a 0x295e3188a569783 0x285a477c60511dd 0x1a8453f4a178c52) (w 0x32163178c8494ff 0x2e02577c3ad15dd 0x18d46354d9f8456 0x1b6631886d898d7)) (q (w 0x31c22f4c6a10bd1 0x18442ab4c71934e 0xedc5b045538aa6 0x2fae1db8bea8aaf) (w 0x17a25b0c49b16c1 0x18bc63845e98c52 0x123c24a83aa98e3 0x25f6288897c9b43))) (q (q (w 0x257a6d1c0e1106d 0x7f416680910f9a 0x97c14d819b0502 0x74c1404da582d6) (w 0x5ac12f8da50336 0x369e5a2819a9b4b 0x4fc6d2c5111b49 0x1c642bb85b29b53)) (q (w 0x1dac3014dab8f52 0x36be34d895a9b5b 0x19ea6d8c16b0535 0x2cc2284db3879a) (w 0x36de20f85089b6b 0x359a6dcc6351581 0x19ea6b3c64d0d3a 0xec26ddc58f060e))))))) (q (q (q (q (q (q (w 0x140a6dec4a5095a 0x223a6dfc41f08de 0x20cc3f9884514f6 0x370e059844e9b83) (w 0x2cc6e2c36b12b9 0x131a6e3c44f089a 0x13fa6e4c7310f0e 0xe3c2204dcb891a)) (q (w 0x10e26e7c4451b9b 0x374e1d58dd18926 0xa6a6eac6c5189e 0x376605d8dd784ce) (w 0x376e24d89970871 0x16d22d7c5af0ccd 0x1b840544ddd8406 0xafc6bd4ddf8d6e))) (q (q (w 0x378e0e881469bc3 0x113a6f2c6ff028d 0x31446844de78172 0x4d407d4c518c5e) (w 0xec26f5c4711bd3 0x37be2748ded89c2 0xaf46a486211a95 0x24d615e89349be3)) (q (w 0x3c26f9c5c50d2d 0x5ec0d94df58196 0x37e64b68a0c9bef 0x37ee19c81ad01f5) (w 0x11cc6fd805f0375 0x37dc0e64dfb857a 0x9bc00480490dde 0xa14145830105f6)))) (q (q (q (w 0xc066f882bd0c5e 0x11cc15e81a71951 0x4a46254df78602 0x18bc144826f0012) (w 0x37c62398df1057a 0x37c46fd81b11951 0xaf423983011bee 0x148c0ed85828363)) (q (w 0xfa428343018a4e 0x2ec05e8dde87d3 0x80c2f04df18172 0x6045104df783f6) (w 0x75457d4dfb856a 0x34526fec5dd0bc2 0xbc43334d1584d6 0x380608c8bec9bff))) (q (q (w 0x380e017803308b1 0x1c26a80d91729 0xef42bb8900800f 0x27b2702c5270a4a) (w 0x1424f6c63706fa 0x130c345405186be 0x1d8c1b94e078c8a 0x130c26289009c13)) (q (w 0x383634d8db89c17 0x383e304861d0889 0x384627e83b709f1 0x384e361871102e9) (w 0x38563f982b91089 0x361e6c387330efd 0x32e64348cb910d5 0x15425e3c55d178d))))) (q (q (q (q (w 0x385e28a81810abe 0x17d270ccd2d0755 0x1b2270dc1f103ca 0x387e0218e1d8d6e) (w 0x5ca5c3cb870289 0x1ca2710c7190e1a 0x242a711c3350622 0x242e19587df11b6)) (q (w 0xa6c712c6010a89 0x116a714c16b1c4f 0x36e217863b01b6 0x31026d9c3cb1b65) (w 0x340da4905920a 0x29c3ff4e2b8376 0x38be159828e9c5b 0x38c6396877d0939))) (q (q (w 0xd225c3cb870501 0x309a719c1f503d6 0xf5c2ee4c27857a 0xc2271ac5a50d16) (w 0xa0271bc1c70396 0x2446ef4e398282 0x12f425c87689c77 0x23240bc89789c7b)) (q (w 0xacc51b49798546 0x341e31c8d069c7f 0x39061af8473087d 0x1112721c2b11a91) (w 0x156c2a84e458c5e 0x39263108a889c8f 0x18bc62582891906 0x1da43ae83729907)))) (q (q (q (w 0x393606a82a89c97 0x3112727c16b033d 0x46c27f4e518236 0x42608485489ca7) (w 0xa9a72ac57b1201 0x67a631c2a518c6 0x1546f54e57807e 0x310e2b98c429cb3)) (q (w 0x44a72dc6310d1d 0x382272ec02d005e 0xda435c4e5f8d8a 0x1ae631c8559055a) (w 0x113a730c6870c05 0x18c46204e638176 0x9ac1598c509883 0x399660c845098a3))) (q (q (w 0x388471cc2ed1c71 0x39a615c8d329ccf 0x39ae0eb81df0a49 0x302736c6bd1641) (w 0x387402040c18d76 0xdbc05e84509c3b 0x39c60eb83349cdf 0x50c739c7030e31)) (q (w 0x190424986629ceb 0x39e606784589cef 0x332273dc0a51831 0x26542d94cc98066) (w 0x6a40d185309cfb 0x6a62d189008347 0x39fe2b9813f17b9 0x27f2740c63f0cc9)))))) (q (q (q (q (q (w 0x15d448049fd8922 0x33c07a4e838aee 0x2f3a743c12b1d0b 0x12fc4c34e898142) (w 0x3a2e24884f4930f 0xa02746c0a112b9 0x16a43454e8f84c2 0x2efc3614e918982)) (q (w 0x4f411181a09d27 0x3a5e1b78a4e9d2b 0x13141d54e9982da 0x2d963138b649d37) (w 0x11324edc46913b5 0x99c3014e9d87aa 0x3a8624d86629d3f 0x1412751c3b71c61))) (q (q (w 0x5a435e4ea58842 0x11ec3314ea78e32 0x39c2274ea98c82 0x13f42488ad29d57) (w 0xbac3324ead89f2 0x14841404eaf8c86 0x3ace1dc85849d63 0x240275ac2b1051d)) (q (w 0x1b3438c4eb783a6 0x1ccc3bf849e9d73 0x3aee00e8c7e8eff 0x178a75ec7150e15) (w 0xedc2ee4ebf876e 0x1772760c5790cc6 0x3af40ba4ec38ae6 0x2b4c2bc85dc9d7b)))) (q (q (q (w 0x3b1e189871c9d8b 0x2efc2284ec98632 0x3b3615b834a9d97 0x244a767c1610a91) (w 0x245c0784ed18d46 0x3b562fe85449da7 0xbda76bc59f13d2 0x376276cc6c10e6a)) (q (w 0x12444804edb82d6 0x3b7e25c89009dbb 0xeaa201c4990805 0x2f435e4ee18972) (w 0x80410385449dc7 0x3b9e27386d89dcb 0x67a774c1df0bc5 0xdcc00e8eeb804a))) (q (q (w 0xf841eb85e09ddb 0x11340118e3a9ddf 0x2442284ef1889e 0x1bac3ae80a91dda) (w 0x3832779c3ab0ed2 0xf6c2284e0d89b6 0x3bde05e86c49deb 0x1c7277cc69b1581)) (q (w 0x1b0c10082cd03ae 0x2dc19a819f0342 0x51a77dc0e701d2 0x67c0cd80eb1ce2) (w 0x3bf662784389ce3 0x1b1477fc36f08a1 0x15e42f14f0198ce 0x11ec21c4f0396c2))))) (q (q (q (q (w 0x3c163ab83ab06aa 0x3c1e0cf801908a1 0x632784c16d06de 0x1cba785c02d041e) (w 0x34942914f0d85a6 0x11fc3b483510872 0x3bec227845107b6 0x1af478686030146)) (q (w 0x3c240518f010d86 0x19745ee4d258a22 0x3c3417c81430c06 0xb3473587070e7a) (w 0x39c5df83350d86 0xb642404f0f8a22 0xd445ff843885b3 0x1fec689880c97ff))) (q (q (w 0x293c1ee85b29e23 0x2eec5ee819313e6 0x3b1c5a287a30f62 0x8641118f010d86) (w 0xb4c3014bbb9d32 0x1b0c38e864305a7 0xd546e94ec78146 0x16cc2a24dd38eae)) (q (w 0x3c5623e86029e27 0xeac6e3836b17c9 0xf7446b4be59e02 0x3c5e262844d1b8f) (w 0xe2a765c36f1d95 0xe7404583f300d6 0xe7420f84769e33 0x18c44ad4f1b873e)))) (q (q (q (w 0xea424f495b8b6e 0x3c7e100819a9e3b 0x2eea790c3db0e59 0x8bc11182191d8e) (w 0x144474c8bff1a4a 0x349605182771777 0x1b14228803d1dd5 0xf6c7764f2398ce)) (q (w 0x1d8c77d844f08a2 0x1a4a792c0a31e46 0x16dc26d8f278d3e 0x35544064f29911e) (w 0x3ca64038f291e57 0x21e443d8d5510e9 0x1af438c83131e52 0x3ca610c82230146))) (q (q (w 0x3cb601e833101d9 0x3ca67928f29016e 0x17f428e82e90cc9 0x5dc7638719033a) (w 0x2dc35e86bb0e16 0x86411180a301d2 0x1bb624986ec9d8f 0x11441ed8f2d1cbd)) (q (w 0x28c7948ec7089e 0x273c7924ec79e4a 0x2eea692cd251d8e 0x123c3b44bbb8146) (w 0x113470884f907aa 0x155c27f4ec789fa 0x12f471e85579b42 0x2dc63386bd1d8e)))))))))) (q (q (q (q (q (w 0xf472f4f25823a 0x113c22880ed097a 0x34945dd811d1e4a 0x19925ddc0a304ee) (w 0x2eec3fb4d258afe 0x3c965f183aa9777 0x3ca60b58dd912b9 0x36ac38c813d17b9)) (q (w 0x1af41888315062e 0x397a6d5ce9915be 0x67a796c0a307b6 0x19c0b4803d0662) (w 0xf6c0518dab1e5a 0x1fdc05c844f18fe 0x2e942934bbb9776 0x1cba5d2c43708fa))) (q (q (w 0x1ff216cc5ff05b2 0x36ae40687fb150e 0x2e9416c86030c8a 0x2bc13b8629168e) (w 0xb643014ba5889e 0x2e9440584930c82 0x14445ff86c317ca 0x2dc0598bbb04ee)) (q (w 0x2d6442942d9889e 0x215c32680930cfa 0x18e45af4ba58c52 0x20dc70688569e5f) (w 0x3cbc42a4f31909a 0x36aa799c887108a 0x7ec0bb4f3591ae 0x1fea79bc19d0342)))) (q (q (q (w 0x18a45a38b93133a 0x3cdc09c8bbb01ca 0x3a405986bb0e16 0x3ce622780b705b2) (w 0x3ccc72f83dd1e69 0x2cc05b82d91e72 0x2eec227844d015e 0x3cd658987fa85b3)) (q (w 0x3ce63148b471e62 0xd1a79dc6ed10a9 0x2fc4459888f0d46 0xabc510880c9e7b) (w 0x3cf679e88789e7f 0x3cec3fd82af0cce 0x180c39782cf1e72 0x12e423d847f0986))) (q (q (w 0x2ffc0518be50d86 0x2eec13b85111d32 0x2bc6d54be585b2 0x940ce4f3988a2) (w 0x2dc01e84511e77 0x1c2c0748f369e83 0x3d0479686bb08a2 0x9a44e14f438146)) (q (w 0x147c3348603059e 0x11ec23f84390a42 0xb3437186649387 0x18fc0fe871d1e1a) (w 0x2eec3fe4f45827a 0x3d265fa87fa9e8f 0x3c8c3be8f45093d 0x13141d5872d0eca))))) (q (q (q (w 0x2fbc4224f458986 0x3d0c0518f4497df 0x10e4290897a9e8b 0x3d166cd8f431e8a) (w 0x3ce66e483db1e71 0x2fbc4e18d9b1e8a 0x3d0c09e81391e92 0xbd27a2c2770146)) (q (w 0x1cfc33586630c86 0x12f421c83ab0a42 0x366c4e18f45092e 0x4f47a38f4917de) (w 0x2f940518f430272 0xb665dd827705b2 0x9944e1c7410649 0xa6c35d82070d12))) (q (w 0x113c0b58e9915be 0x270a5f2c0a30172 0x7f45ff87151c16 0x1804132819f027a) (w 0x5a46a1803d1e82 0x113c63f8be51e5a 0x1fdc5dd82d90172 0x5b3)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,26910801926),(3,1040455223477985427),(5,62871669684270893737582734),(15,8412530502476195242009),(40,7969952820925654245509),(51,247720521641435143),(60,67102983830884593691656326),(62,9408979022454189686972),(70,7674638251220450508936),(73,9408979020803512697013),(79,945858738031607955),(86,108312969494662),(96,387322763637047302),(97,77380144848943668064821359),(109,999917878961954963),(113,118209782145156),(127,7674633757517434462344),(132,67103352950408152362049574),(138,8191336255710456594574),(202,76171329655755786063356114),(209,8707894634869595381927),(212,279808000370424894123485380652),(216,959372835650085017),(226,220455974060076),(243,1148541614467588280),(247,810740302977540228),(265,131957436235919),(301,633897844481704541626427506832),(308,14351828127814722674706),(314,76473634987712128386293907),(322,103366442524836),(327,1107986675685302422),(330,67076786413591),(331,1837528577391312965),(337,101167352037526),(341,8523332619641111781512),(361,8188084283),(362,77380587633871627382005948),(364,6678478014951432298521),(367,9076897086833086128283),(368,563017031214342189),(384,110016824881920225047052356),(389,138551351550132),(391,9445746397715198877729),(401,174830805057590),(403,75319768064036),(413,9408978994412817670304),(415,5192923331761572848961158693486764),(416,14905536726140107472942),(435,70126110225840185393381574),(442,68725651152941),(450,999917878962151559),(469,224306412503116),(498,38387453479846891496267846),(500,9445746396616225054880),(513,563003284902903825),(543,120960776315076),(547,77380587588826834210062549),(556,999917878962077846),(559,33853944789827131569438764),(619,1153061708514468047),(637,1004356049392238624),(649,213861857525859),(664,1062977070777794724),(667,1783495275319844908),(681,1071984270166769830),(683,15052980060045328359456),(717,77078319244940828349309135),(727,309521885453336990341870534662),(756,77078356160951919358443701),(805,14905536733288342437946),(822,1098981675520925747),(829,1153060608667254972),(831,9002880406064584867993),(841,140754603065566),(842,563003286044188704),(854,32946549363266367393218604),(859,26105495558),(860,589329282504676333603024257111),(861,26373931014),(862,26642366470),(863,184665178586136593),(864,213858904293420),(865,27179237382),(866,27447672838),(867,945855437886111891),(870,3252489),(871,3318025),(872,3350793),(875,3285261),(876,77078319285472674971369664),(879,3350799),(881,4612176966318350024741),(882,3252501),(884,3318037),(885,3350805),(886,68725584339004),(887,106115355779241),(888,3252503),(890,216195324652560409),(891,3318043),(894,3350817),(896,3219749),(897,3252517),(898,3285285),(900,3350821),(902,3252519),(903,9408947495606859612326),(905,3350823),(906,216057927548972),(907,14646976032994075500562),(908,217707194990636),(909,14757656497436332810258),(910,222105241501740),(911,224854020571180),(915,3285297),(916,1819489987478298665),(917,37480832969669508069965873),(918,213861052039244),(919,14905230450026009223186),(920,216060075294796),(921,220458121805900),(923,3219773),(927,3350845),(932,3350847),(933,106115154387079),(935,3219781),(936,3252549),(937,999917878962077719),(938,3318085),(940,3187015),(942,3252551),(943,3285319),(944,3318087),(946,222657145061452),(947,218259904036963),(948,217709342736460),(949,224307217989731),(950,216060880781411),(951,222108194734179),(954,74357830281905344559374511),(955,9408924967160811806901),(956,3318097),(959,4575224926977527496780),(960,3318109),(962,9445602263833748349104),(965,3318111),(966,9445872477612233072813),(968,14757962780698666025018),(969,15053110685878018850874),(970,14499708363666732302394),(971,972895723387936791),(972,8892375587506359509128),(974,3285359),(978,1040432681274671254),(981,9408978994412616286377),(982,604183958513249628683049336892),(985,69218973125751846554542140),(986,486444289657053225),(987,454900949786730537),(988,117111210000518),(989,139103322153094),(990,138542827675701),(991,1085493419378909320),(998,56631425687559),(1003,9408924972110560551062),(1044,977380085454241844),(1096,56631359103055),(1097,1148536666665402575),(1098,463909248217432086),(1099,4685734233740136300550),(1100,77078097798414408218697862),(1101,1071984270166614182),(1102,1139531666501050578),(1103,139102919524565),(1104,123710025089228),(1105,15101321420),(1106,9445881522748330311893),(1107,9408839395470833500310),(1108,1148536666665402521),(1109,69827377725500),(1110,10268893316),(1111,123709488226454),(1112,972894631594729605),(1113,1134995625105686592),(1114,833265447134036008),(1115,7969862735735947444360),(1116,60480052568134),(1117,9408979022452780179644),(1118,4649007398023202455628),(1119,1148553160883462366),(1120,1148557007965921461),(1121,9408979012007419617453),(1122,119307280056404),(1123,119307280056406),(1124,1148519072331612310),(1125,1049444273005002792),(1126,977386682524008512),(1127,833250047998476328),(1128,833201119059836952),(1129,9076843046387410722982),(1130,1040450275608510614),(1131,69827377872990),(1132,1108009217821393049),(1133,833265441161150488),(1134,9003024536647971258573),(1135,977386682524106816),(1136,1144033612632408160),(1137,9445881522748867313852),(1138,990910679573217461),(1139,122060287959175),(1140,977381184965869622),(1141,9408979022453115945148),(1142,837769048171552933),(1143,135802304004277),(1144,106115288473640),(1145,120960776315085),(1146,77380144655277889508679840),(1147,9445818456959310102681),(1148,14563876960),(1149,5132068673494926788620288161873952),(1150,9445872508951536042172),(1151,833250047998459944),(1152,3320765255823988736044),(1153,1148550412171165868),(1154,9408979023553701093565),(1155,1098981675520925843),(1156,69824827482127),(1157,633898145016036470853963415576),(1158,118210855846020),(1159,9335178524913699397813),(1160,9445872513898734166197),(1161,1153027619828400281),(1162,101167352062087),(1163,73752887540551840397852809),(1164,1085493419378417797),(1165,77380587606836832189685934),(1166,833250047327371304),(1167,101715093667880),(1168,1044953874564694152),(1169,828762948495548566),(1170,6641553030194527731764),(1171,56631627382820),(1172,1153060600143388733),(1173,1031448024155627655),(1174,1013428677844189334),(1175,77380587593335931865440464),(1176,950360688727212182),(1177,1139534415481462938),(1178,869294244153704584),(1179,77380587521269540660576461),(1180,9408668240540568174742),(1181,9445881507353825247385),(1182,1144045712428294318),(1183,572019281996038214),(1184,572019281996062790),(1185,9445818439364708212896),(1186,77380587593332631719485609),(1187,1148541612990840974),(1188,1153061708850176222),(1189,100615582834820),(1190,563012082607030332),(1191,74357940935342691024781490),(1192,118757524684945),(1193,121508719468666),(1194,508942496047562769),(1195,1044961022799683748),(1196,33854018585810625662386222),(1197,9445881522748665946334),(1198,405366852517249030),(1199,261234070107865094),(1200,623995533130310267332200071364),(1201,139100905971886),(1202,130300517498940),(1203,9261116806498985820329),(1204,32989040255012),(1205,9408947495606255362220),(1206,67627213692964),(1207,69825498636358),(1208,76473561146694288360972484),(1209,140204713058519),(1210,75566866777478066511241399),(1211,454892702644117542),(1212,9408668240540165546134),(1213,69827377856604),(1214,463926291520200745),(1215,8855464076159572877366),(1216,633898146676441616215547707565),(1217,140204578291884),(1218,562985691106377760),(1219,4685909891719534927897),(1220,563017031214440493),(1221,97311141625888),(1222,1148550411634352305),(1223,508960090515308561),(1224,114905475416096),(1225,563017029805154357),(1226,201764276387884),(1227,563017029805252677),(1228,9076626847213527859350),(1229,8523224525002107052182),(1230,1139516820879220900),(1231,1040433780048076967),(1232,563009333827764284),(1233,106115557138606),(1234,4169419059958408093734),(1235,1098979476296319149),(1236,12080291865),(1237,1098981675318534181),(1238,9335097462319832473764),(1239,105559626096665),(1240,1148555360443678939),(1241,122606351818844),(1242,127008023158934),(1243,1126003273486491802),(1244,1153061709319946478),(1245,508963389318750249),(1246,314473646348514927369418973228),(1247,30240126844950),(1248,75318694191126),(1249,1765480327457226798),(1250,8560320698775009263749),(1251,563017031214735452),(1252,68725651243059),(1253,75566940623001156706558099),(1254,8523260544995784310824),(1255,131945757810729),(1256,1148553160883421371),(1257,113260906021007),(1258,1013411082570825881),(1259,10134151238),(1260,292766963879641105),(1261,1013430876867526816),(1262,120960776314949),(1263,59380406312996),(1264,9445818464106941358256),(1265,1153027619828441233),(1266,8560329705973257527462),(1267,972870438983245974),(1268,572024230469492830),(1269,74357239914028594649227462),(1270,1040455223679320279),(1271,14905473675745324285998),(1272,1153061709118619873),(1273,60480052568102),(1274,1153054008711544977),(1275,9076694401758298259591),(1276,101167216959525),(1277,1144046262788087982),(1278,2576175538225075449395465706487852),(1279,8781695141208258961583),(1280,1108001519159402646),(1281,121508518387858),(1282,1139529467276443853),(1283,9445746396616225038496),(1284,9445872500154570481824),(1285,9445746394417134698656),(1286,563017031214735420),(1287,563012082606833700),(1288,118761551593565),(1289,633899656173292975843179880608),(1290,8892371075659052998801),(1291,9445872497403912192181),(1292,1040432681274720431),(1293,131398552535110),(1294,131400163344478),(1295,109408319979558),(1296,1148519072331612326),(1297,9445872513900143747260),(1298,9076843046387410083975),(1299,572025879736934494),(1300,6936804533559278477380),(1301,1022420481855627428),(1302,124806919266468),(1303,9408852906269715513494),(1304,463926292258414633),(1305,1085473625753428145),(1306,1135012671898640556),(1307,1031425481885761669),(1308,9076874545743393079471),(1309,77380661434328480975610037),(1310,1130504673822154902),(1311,1040432681274744982),(1312,8560329700476370092167),(1313,9408852906269715611798),(1314,101167351906343),(1315,572019282331623472),(1316,1148555360443547759),(1317,8191183131675536392342),(1318,77378373727311667563593878),(1319,56631627399206),(1320,5132053810960900509428407213998160),(1321,1148519072331636886),(1322,1071978770998018193),(1323,1148550411634450625),(1324,959375034069352613),(1325,9298239956233342033961),(1326,8855473062466562695209),(1327,8892371098751481725064),(1328,1153045212618490032),(1329,572019281995808806),(1330,1139534415280120018),(1331,9003096603039176081613),(1332,508929300297359377),(1333,139101174472878),(1334,8560329705973257527465),(1335,9076870068535266418886),(1336,8892371098751481217159),(1337,972891881875767367),(1338,9445881518900375175340),(1339,450409445995413573),(1340,4612194985114704920645),(1341,140200014946457),(1342,9445881516150925017260),(1343,9408924951217289207968),(1344,77380587570812985120686244),(1345,9445881518899099713708),(1346,9445872482560236757152),(1347,1148524020133961878),(1348,972894631594852533),(1349,1153027620096901265),(1350,116010826260630),(1351,5192923329040936262423042153939113),(1352,55617339886213690410459237),(1353,77380587633871627382128813),(1354,633901773896676373164203933900),(1355,1148555906575171765),(1356,8892344072204706979976),(1357,250093509938992619872183500836),(1358,8855473082259450224692),(1359,9002839869819446435973),(1360,1139511323186765957),(1361,98964435640381),(1362,8117540287061850898564),(1363,9408924972107674493094),(1364,9408924972110828724393),(1365,454896551270432809),(1366,1098999269653364805),(1367,4612194980714644938793),(1368,213310893555781),(1369,563009333827960868),(1370,508960090381459488),(1371,3320765255824190062636),(1372,1080994217999302821),(1373,1080994217999442085),(1374,633901773785977887723682726069),(1375,3800290512154562715666),(1376,1153061709319946462),(1377,131407545245744),(1378,1148540514956067020),(1379,4575067281746565644332),(1380,1098981675722277045),(1381,106115355779217),(1382,218256749305879),(1383,563012082607079492),(1384,1108007568553975958),(1385,1837530776884428881),(1386,141304224292990),(1387,1153027620096835617),(1388,2361457992901419450412),(1389,37782916774043436552929324),(1390,563003285440167968),(1391,495452590638030889),(1392,1783461190257983532),(1393,567485442510143532),(1394,127008492937429),(1395,38386715538020300755419180),(1396,12885942327),(1397,90716957876292),(1398,999917878961037335),(1399,138553499295951),(1400,508942496047636512),(1401,90718903599145),(1402,3136207726600731697158),(1403,1004420927289540672),(1404,9445872508951535780027),(1405,37480722248671019093557292),(1406,7121280982050014674960),(1407,15089819488501457166344),(1408,15089819488502061203481),(1409,486444289656987689),(1410,633902378211985201893505482950),(1411,16980598910),(1412,1824027674583752780),(1413,175375997321260),(1414,118210453495989),(1415,549499084701474866),(1416,14610082545395875258407),(1417,1098984424568447157),(1418,53332421550148),(1419,572010485097603104),(1420,727939572700668332718904606726),(1421,17047224375),(1422,140754603188439),(1423,9445872510600199241854),(1424,1783495277937418316),(1425,405366852517601329),(1426,9445872510600199241915),(1427,508960089911697440),(1428,572025879736918076),(1429,118207634522244),(1430,14429642884),(1431,572024229395554336),(1432,140204712845505),(1433,14967038156),(1434,1026918033095172228),(1435,1148536114828992693),(1436,563012082606932016),(1437,1157494381789184064),(1438,4575211414528975290444),(1439,132504104681649),(1440,463924642386993193),(1441,463926291654434857),(1442,56631627227183),(1443,139100905971776),(1444,14430036070),(1445,1842002486916079634),(1446,247725470047715335),(1447,119861197504711),(1448,1148557009710989505),(1449,1148557008100319425),(1450,9408979023553701462238),(1451,140202162692279),(1452,130299712094288),(1453,15090008677071349792814),(1454,378344154771636230),(1455,1107991623487627414),(1456,68725181653069),(1457,1130537659238097060),(1458,139102986625237),(1459,1787959291991605273),(1460,9445872497403912167588),(1461,508966137896763471),(1462,9335151500565344125054),(1463,68725986992196),(1464,9445872497404247711908),(1465,567488741313462316),(1466,4612194980717128228900),(1467,567488741514788908),(1468,118211795656837),(1469,68726725247067),(1470,67076786446391),(1471,972895730905170070),(1472,562985690770808864),(1473,1040453574210543766),(1474,68725651243067),(1475,247606143699950350403966746630),(1476,1148555359906676951),(1477,1004420926618452022),(1478,9408979022453853921468),(1479,1044953874766020741),(1480,972890232742617221),(1481,73751559392992931148497048),(1482,8523395679932774531204),(1483,4132476041012858945552),(1484,307042983687456031321362907180),(1485,1108003718115508390),(1486,1148557009375445207),(1487,141304359002224),(1488,37480832969667857997201452),(1489,9445881522748665798861),(1490,5131994381376534317074334536564800),(1491,119990389043690583664001042),(1492,9445881521099734130863),(1493,9408924968810079289520),(1494,132503634845865),(1495,77077913394052658443714729),(1496,463924644199129120),(1497,33852284393686771224117264),(1498,67077122334770),(1499,1468220762757849127),(1500,1040453574210543826),(1502,46182978174982),(1503,56631627014151),(1504,1148557009375445175),(1505,200667583578181),(1506,4132561619851005173804),(1507,1108016365720871127),(1508,869295895300309116),(1509,463901001544548359),(1510,21944745990),(1511,255033179546539802133392465938),(1512,1992482575181888716818),(1513,1139542110049312935),(1514,56631426162767),(1515,12013486178),(1516,1098979476296319013),(1517,7674638256168252850309),(1518,59380540940324),(1519,118209782366374),(1520,14942367147398458343440),(1521,55531511914573),(1523,1148550409084174481),(1524,68725651284027),(1525,68726255394893),(1526,292766964148076561),(1528,106115557138556),(1529,1139544859096834229),(1530,139101174423733),(1531,9076626847213796319401),(1532,1148538315999994054),(1533,1315111018065887269),(1534,1153061708514517214),(1535,55531914567757),(1536,178126521507909),(1537,1639378441399312433),(1538,1148550411634622679),(1539,1135029716073300092),(1540,1432213958991282222),(1541,77380661380308928101482672),(1542,59380540940356),(1543,631423777164367615204283351078),(1544,563017030878896181),(1545,1013431426489106636),(1546,33853944789819433645621292),(1547,55531578957860),(1548,243207575561191430),(1549,37480131907818066909798406),(1550,101167352037399),(1551,1153045214162182304),(1552,1013430323420283030),(1553,1035950524204638342),(1554,84122438541444),(1555,7969862734087149789317),(1556,9335065917328413073568),(1557,1153061709319880887),(1558,76473782561672966145056988),(1559,1139534415280120004),(1560,9445872513900143747292),(1561,77380587377133459648807065),(1562,9445818439364842553504),(1563,1139543209829400736),(1564,77380144830940816776732848),(1565,74356907728502485467472007),(1566,74357129233564152391721113),(1567,10134208599),(1568,1148557009174192321),(1569,4612194980717127925777),(1570,508960090381090833),(1571,84122774061188),(1572,495452590638030895),(1573,972878685320454279),(1574,73753035317174660045906084),(1575,450401748809564166),(1576,68916630855267512113897604),(1577,121506840191070),(1578,959370087072440498),(1579,103912372674652),(1580,73753367372096930460377261),(1581,9003074085041173471396),(1582,12282159236),(1583,9076770979996407218326),(1584,8302025742196852195493),(1585,74357424237336549335089320),(1586,97314363261036),(1587,224855966556183),(1588,125908847091925),(1589,77380661294714143680905388),(1590,70125003331081981381017632),(1591,1031448024491663570),(1592,68010194880083211127767208),(1593,1035925232349929606),(1594,9445818463007429894320),(1595,77380587633871627314700462),(1596,563003285842878496),(1597,563000535318634528),(1598,9445818456959444779168),(1599,47833453879321),(1600,75566940623003906559590578),(1601,65289853418943272866545817),(1602,66498779337639293068157062),(1603,1153061708514443439),(1604,9445881505701805949078),(1605,8302025742199402438809),(1606,9445818456959444811991),(1607,1405087158299679304490704158393970906173194246),(1608,9003042535651170205829),(1609,9076870068535266394319),(1610,1148545463832297679),(1611,1031427680908943513),(1612,9445881521099398504670),(1613,53880163885111),(1614,140202162692249),(1615,1085491219885859020),(1616,9408924968811622957209),(1617,8523368657784919343254),(1618,70126147096801536703266948),(1619,9445818439364708212889),(1620,972883634733392008),(1621,1031430430157873321),(1622,125908578640082),(1623,140754603065569),(1624,140754603065551),(1625,140754603090127),(1626,1148557008569901229),(1627,1787984030600593445),(1628,70125593703468927250366550),(1629,1062977070777933988),(1630,4685909894469454929945),(1631,828755250437603473),(1632,1098997070630109389),(1633,9445881507353825247377),(1634,9076798002144061571207),(1635,1080994217999245484),(1636,9076770979996205637767),(1637,391843406298685448),(1638,139102651064525),(1639,9445872482560035258521),(1640,76472860125378542650794137),(1641,15101255815),(1642,125908578640019),(1643,9445881507354093682848),(1644,77380144848956864553558185),(1645,1031425481885761705),(1646,125908847100117),(1647,8302025743848535875744),(1648,1071984270166909094),(1649,77379554490087314971697305),(1650,508967236401635369),(1651,562985691106394148),(1652,127008022667411),(1653,604183655912805809705442287766),(1654,9445881516150992003248),(1655,2597141),(1656,8560329700476370673800),(1657,125908847075481),(1658,9076798003793396162710),(1659,1108005919353659542),(1660,9003074085041039106244),(1661,8892375602351109079176),(1662,9335137994716412084412),(1663,9335137974922383720601),(1664,1148557009375502556),(1665,1148555359906676919),(1666,1148557009039925461),(1667,8523224525002509721750),(1668,959367887847833764),(1669,9076820502547864535190),(1670,1031425482020004004),(1671,7969822195093433688214),(1672,14647174191377277050886),(1673,1148518522240155798),(1674,1098981675453817001),(1675,125906363785385),(1676,2398324455052490883078),(1677,1144046262788145329),(1678,1031430430090764457),(1679,1040432681274720422),(1680,72241878047170970334658756),(1681,9408911461862038323398),(1682,563017030409093165),(1683,9408924972660920205478),(1684,4685878361574743662636),(1685,1040457421293019305),(1686,224855832567814),(1687,8744693534779314937998),(1688,15101280465),(1689,101167352037529),(1690,563017029805056045),(1691,959367887042379929),(1692,828750302635278481),(1693,309521886191184235292384411685),(1694,2028456379463456450028061749190674),(1695,563000534513369133),(1696,563000534983090213),(1697,47832447205383),(1698,1468229559052197894),(1699,72846562344937562689806512),(1700,7859141737249454235781),(1701,959382181498790021),(1702,9408965512754616786966),(1703,1098994319904645284),(1704,42540427933790804778689814218281549996),(1705,15369691349),(1706,140204713058535),(1707,9335178535360133824573),(1708,5132068673492159704942290835734560),(1709,76473782561602588071436305),(1710,140754602025055),(1711,77078097870495646521802902),(1712,9445746381770670342297),(1713,572025879535558743),(1714,901258132033129809412350246956),(1715,1148557008704356545),(1716,869298094524989593),(1717,824251651280019591),(1718,131399223705680),(1719,423386198426525721),(1720,1099004217925476562),(1721,125908847075538),(1722,9076843046387410346119),(1723,73753035317191154398240964),(1724,828762947488784520),(1725,828755250907390102),(1726,1153027619828400189),(1727,279803768650400343713531371526),(1728,1130537661654278340),(1729,572010485164728352),(1730,69825565777970),(1731,37480131907821365780660300),(1732,9445818456959310536864),(1733,572010484829134927),(1734,828762947890954327),(1735,6789226069124912521303),(1736,1080994217999302833),(1737,436884902009765913),(1738,1040449725516685462),(1739,1153061708849987707),(1740,125908376821907),(1741,68726255427661),(1742,9445818439364641202336),(1743,563012080190726176),(1744,1837521980522930254),(1745,968379483134885942),(1746,3800484172986658922532),(1747,3800484168587807080484),(1748,463926290647785513),(1749,815234004382384182),(1750,1837535725022380082),(1751,9408979023553500029150),(1752,463901001544704022),(1753,1153060606586691772),(1754,47833453633555),(1755,9445818456959444811936),(1756,1153061709319749815),(1757,9445872508950931742893),(1758,139103322218702),(1759,9445818456959444811989),(1760,9297726534876007923736),(1761,51682885181459),(1762,31133160660864922755940358),(1763,572025878461669447),(1764,4649011904371877331020),(1765,121502545084448),(1766,9003002017000365547717),(1767,1098999269653364935),(1768,68725584339012),(1769,15053106169081701711948),(1770,37782621594620758000287750),(1771,30239120080915),(1772,47832447107091),(1773,68727664713805),(1774,13503584176538181550119),(1775,28588913082374),(1776,815244452025278614),(1777,1315106070263636005),(1778,1747451634491162661),(1779,51682885427225),(1780,8302007716804031619208),(1781,8301994206005149507720),(1782,140202699505868),(1783,17114587340),(1784,47832447221783),(1785,9408965512754148130991),(1786,828750302635163783),(1787,62127776063527),(1788,4612194984565687156772),(1789,9408879915220948369577),(1790,307043285955912527111399260236),(1791,563017029805154349),(1792,292766964148019217),(1793,999917878961823879),(1794,279804977871408416812245041188),(1795,69826371084375),(1796,1837524728295251974),(1797,38386900045993434027507756),(1798,140204712927415),(1799,124809335447748),(1800,53332622811168),(1801,3763342978612457521158),(1802,9297992271997732044824),(1803,9076870067985376010409),(1804,3320796782122099974150),(1805,8892402627796626940069),(1806,108096287735357446),(1807,180153881773285382),(1808,17531416839961858464342022),(1809,14905261978522136944672),(1810,60480052158502),(1811,495452587550883862),(1812,495452587550908438),(1813,8560118009301034123397),(1814,14227513369),(1815,1107986125795041430),(1816,3542193746401240399948),(1817,1153051809688166560),(1818,572024230469533775),(1819,105565801316527),(1820,454899300049502253),(1821,28588913123334),(1822,1783478785128718412),(1823,8449433044008532385925),(1824,120960574496901),(1825,7859137233649826865285),(1826,990909030104334517),(1827,74357830308926942525276326),(1828,972894630655205555),(1829,3763541157889266212870),(1830,74356870835014338048475289),(1831,463901001410486280),(1832,508960090381033489),(1833,436899746758729745),(1834,309519165997544756920166334510),(1835,216195324652494865),(1836,8301994206005149507717),(1837,1153061709118554343),(1838,122056999174279),(1839,459410047710150662),(1840,69825565810738),(1841,51682885427219),(1842,3210048750487802626054),(1843,16782821947026167265237107175562993670),(1844,100616656699545),(1845,55531914371117),(1846,4685909896117983789062),(1847,56630687752199),(1848,722987208486463389424352018457),(1849,161082346160172),(1850,2140056525022651809829),(1851,68726725238869),(1852,999917878962077849),(1853,3136189716049170718726),(1854,38085295888475773427105836),(1855,4612194981816908029993),(1856,69827377856572),(1857,34156176249234388490338350),(1858,972895729361354905),(1859,1013428677844074649),(1860,255033179546553315131432206361),(1861,563003286044237904),(1862,3320765255823653019654),(1863,32989308690468),(1864,572024229798355023),(1865,1824014480712065042),(1866,454899299512557576),(1867,463926292795146247),(1868,463926292795170823),(1869,15053115173532513001548),(1870,51682885640271),(1871,67076786413587),(1872,563017030879060045),(1873,3542193746401240424526),(1874,8302034753247350358161),(1875,17531453733450005950554130),(1876,68726725271643),(1877,51682885247001),(1878,15053106176229332729888),(1879,68726724976693),(1880,4021845109568224796722),(1881,13429788191944442781740),(1882,1107986125795172502),(1883,27203708975711765798461486),(1884,145689183371308),(1885,391843405828792327),(1886,30829748429675369062522886),(1887,508966137762521136),(1888,563017031214809165),(1889,563012083211083856),(1890,123315045795677840750624845),(1891,14610258207224705490976),(1892,222109872169004),(1893,56631627538439),(1894,9445602261084499345561),(1895,91816603738182),(1896,9408852893623251239065),(1897,4949472499566187942209211595956374),(1898,67627347927078),(1899,572019281996005414),(1900,4575080794195117850668),(1901,463918594066292755),(1902,309514329703916443748513726508),(1903,240189082819664412155060797484),(1904,15052980065543490486348),(1905,1787976884513071122),(1906,6913015855),(1907,77078319285472674971312320),(1908,508950742452011053),(1909,319781964573900807),(1910,12027736546106338050089),(1911,62128782958640),(1912,51682885402648),(1913,2069028635076556362687946917486616),(1914,52232641437718),(1915,1842020080041517074),(1916,1148557009711014110),(1917,26296534869543090571632658),(1918,3689763192641973010438),(1919,56630687481863),(1920,1842028878282039314),(1921,563012081533165616),(1922,15052993576342238380108),(1923,3210048747190408757255),(1924,463918593596530695),(1925,126455112851599),(1926,1819483939761709074),(1927,17115859130049288206691146244051623954),(1928,801732003204415542),(1929,906210194052750819199025528870),(1930,53882311630898),(1931,69827377684559),(1932,4706088545150464891001834642219144),(1933,596757224529252276527007203464),(1934,12839492374438441771084),(1935,26391433519140),(1936,1751952487889862727),(1937,15089828491853025189906),(1938,15052998078292933910606),(1939,1148550412104376542),(1940,255042852133814457167180537862),(1941,139104396042366),(1943,1040437629077069974),(1944,9334917261701163778102),(1945,76169005032684441536299062),(1946,1098984424568430646),(1947,88859811120683203371794438),(1948,3671428128168577220060632389779510),(1949,319778115947659271),(1950,623980117259845104342062071872),(1951,7121267470701444776062),(1952,391835709985726471),(1956,139101174407222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x285e18186a9142d 0x130c6948e6b1a49 0x19f431e868a9777 0x1fec1358f1097cb) (w 0x3cb61358d1297df 0x5da7a1c6430cc9 0x378c0a3819f037e 0x1ca477d4f459e6e)) (q (w 0x2cc05b86c30626 0x7040df83289df7 0x5845f74f47828e 0x1ff477d8f47033a) (w 0x1aec36187410e0e 0x2bc16c827701d2 0x2fbe05b80b30172 0xabc1514efb889e))) (q (q (w 0x25ec6d54f47908a 0x375424d8439077a 0x3d141b58f491016 0x1aec361870b0e0e) (w 0x2dc77d832b01d2 0x113405780b90166 0x3bee16c8277089e 0x215a7a2c0b3189d)) (q (w 0x36aa796c8371e5a 0xc4c3944f4b8656 0xeac2628daa9e9b 0x10e26d5c32b08f6) (w 0x2e40578dab1e8a 0x3d244054dab816e 0x25ec1de84389e8b 0xe942638f450936)))) (q (q (q (w 0x36ac1d28557074e 0x1aec362878717de 0x2e40518efb05b2 0x3d022abc0e7016e) (w 0x1c2479186c51bc6 0x36ae0ac800897df 0x3c36786853f1cc1 0x1b0c72f8331033e)) (q (w 0xcc47764f2387b6 0x3b4791836f1e93 0x2fbc3b1845107b6 0x3d3e29f86029e47) (w 0x1c1c7a68f0d1ce1 0x3c8c01e86c31cbe 0x1e3c26387fd1ce3 0x9dc16c80a317de))) (q (q (w 0x11ec2ab845107b6 0x11441ed8da11df6 0x28c2ab8bef1df6 0x131c574827705b2) (w 0x3bec22883db08f6 0x28c2ab8bef0f1e 0x2fbc6d0827705b2 0xf6c13b82d90146)) (q (w 0x3c3677d855708a2 0x3c12791c64b0c05 0x3d4e2638f51874e 0x28c22883db1ce1) (w 0x1e3c22883db1ea6 0x3d4a738c0a317de 0xf6c3fe8e71062e 0x2fbc3c78efb08a2))))) (q (q (q (q (w 0x9dc16c80a30aae 0x214c6b686969ce3 0x35b631a8bc10c9a 0xbd40eb81d30341) (w 0x376c3358f538c86 0x12dc13b8d6d10aa 0x35b621c83bd076a 0x3bb27aac0eb09fd)) (q (w 0x1c141b78f411bc6 0x1d8c39a873b0d6e 0x378c0ce473b97de 0x397c383816b1c9e) (w 0x9745ec4f578d86 0xb247ab8d431e82 0x3d5439d8d6d106e 0x215c31683ab076a))) (q (q (w 0x2fbc22883db109e 0x9dc16c80a30aae 0x12e425f8f0d0872 0x2f660728e711df6) (w 0x47427f83b506a9 0x2fbc3ab8e7117b2 0x10e413b82d90146 0x18b479a4bd99e1a)) (q (w 0x39c65f888051adb 0x9dc5f783ab0936 0x26ac7a04f0d88f6 0x1a2471249ab9a86) (w 0x26ac72f816b0536 0x2fc4402862d1c4b 0x131c78683ab0936 0x1e3c22883db08f6)))) (q (q (q (w 0x3c36051827717de 0x18b47128bf11ad9 0x131c4bd8bf1100a 0xf6c1aa83a7077a) (w 0x2fbc3c7875708a2 0xeaa6b6c43904ee 0x3c346b64e258986 0x378c0cf4d6d8146)) (q (w 0xdd456d4f0d833a 0xc9279ac5e3043a 0x9942a28f41840e 0x1d040b5829b0c02) (w 0x18b44d586bb1cbe 0x11445f88e71100a 0x3ac7a949ab8656 0x26ac27f86630cd6))) (q (q (w 0xd5439d83b5077a 0x9dc5f7875708a2 0x12fc6d084390656 0xf6c5f78bd91ada) (w 0x3bec051855708a2 0xb663fb82d904ee 0x1aec3c38317098d 0x15044bb455787b6)) (q (w 0x26ae46488348e77 0x20cc4158e0d1069 0x81c18f4bd9904a 0x2fbe45588d7059a) (w 0x1cba16cc2d91351 0x376c1d54d6d8d86 0x39c626184c50c7e 0x349277dc11d09fd)))))) (q (q (q (q (q (w 0x11d407a4d2585e2 0x3d561598f538256 0x3d5e09586a511ed 0x3d6631885c51371) (w 0x27ca7adc2d90fb9 0x20c27aecbdd0326 0x81c4f94f5f99ca 0xdcc29d86029ec3)) (q (w 0x3d8e1d4847d1c0e 0x3d962c385670bf5 0x24e27b3ca7b1079 0x1bc405f49398566) (w 0x3dae0a3819a9ed3 0x10227b6c2e91e85 0xadc1514f6f8462 0xc0c354834c9ee3))) (q (q (w 0x3dcc768888e9ee7 0x21ea768c2bd026a 0x3dd676888791182 0x24027a5cf4b0ff1) (w 0x1c627bbc36b02ce 0x29ec4214d119a22 0x3dee16b864a9ef3 0x2e9642a8b471749)) (q (w 0x3df63fd8a7b1019 0x3dfe40588c11019 0x1ff2522ca451dad 0x6242aa4f819efe) (w 0x2da42b88aea9f07 0xacc4224aeb8cf6 0x9ac49c4f858fe6 0x24e63ee880d0ff6)))) (q (q (q (w 0x349a7c3c0830081 0xb647784d278ac2 0x3e2e0118c189f13 0x20f415e81351851) (w 0x1c627c6cbf50fc6 0x19141d5421b8436 0x11340118e7a9f1f 0x300c0d04f91889e)) (q (w 0x3e4e25283b09807 0x10e43da89290f6d 0x3e560418e1c9253 0x74c0ee8f978342) (w 0x1a409d82811f33 0xed418e831b0e32 0x34b43ab8355074a 0x97c05286bd0dba))) (q (q (w 0x3e7609d88969f37 0x3cda29bc2f30a6d 0x74c0cd4f378e1a 0x14dc18b829905ee) (w 0x1ce418d8f9d0502 0x3e4412f80bb0d7a 0x113401182d91f12 0x38344414537889e)) (q (w 0xec27cfc83f10e6 0x101c0414fa1883a 0x20e0cf85df0082 0x4d47d1c2b701e9) (w 0x215c43d884711c2 0x87438c48e18fea 0xf042c24fa5844e 0x126c24987689f4f))))) (q (q (q (q (w 0x86e112821a9f53 0x8962c385670a61 0x86c0fd8e1d0339 0x3a3a7d5c6bd0e32) (w 0x28ec1444e8f85d6 0x3c727d6c2b304d6 0x1fc11c4f1d874a 0x17727d8c4071f5f)) (q (w 0x67a7b7cfb11ede 0x3eac0cd4f959f2a 0x14fc0cd4fb1957e 0xbdc3c981d30c06) (w 0x1af439c8fb105e6 0x397c3308f1c9f67 0x10dc3da897d0f6e 0x30627dacd2d0f06))) (q (q (w 0x1134011809105b2 0x24460c4fb7889e 0x1fc2ee82389f73 0x14760cc851d1f77) (w 0x1ff27dec5410bb9 0x2c440cd4f4b9e96 0x3f060b58d189f7f 0x3f0e1d28f1d1df9)) (q (w 0x3efa7e2c1630335 0xa0417682e70e52 0x1e0c7e14fc784be 0x18c0414fc38d8a) (w 0xf0c1db8f948107 0x81410380831f93 0x1af436a86c50ef6 0x20a7e5c6bb0d96)))) (q (q (q (w 0xb5c7e486030a76 0x1dec7e58d3d00d2 0x1af436e86d50d8a 0x397c0b586bb0d96) (w 0x1b2e0318f6e8107 0x1b2c1e183b71f75 0x1a416b86030a76 0x20c0fe81991a7a)) (q (w 0x1b143d1877b1f4e 0x397c39286dd0daa 0x20e35e86fb0246 0x1772102c20500d1) (w 0xb5c11c86030a76 0x7f40cc8d3d00fe 0xed41de83bf1f2a 0x48c0418439189e))) (q (q (w 0x1bec12f813b1f82 0x397c102816b0e4a 0x1fe35e86dd1f86 0x20e0e982cd1f55) (w 0x5ac03f819b0502 0x1fe12f8fc31cbe 0x17747cb81971f5d 0x66616886030a36)) (q (w 0xf7c7cc82cd05ed 0x3f1c72f8d450246 0x1fc09f8da50502 0x1b143b186c304be) (w 0x1fe35e87390df6 0xb5c102c3150e31 0x4ec7e0876f0c06 0x3e5211cc25f1f8e))))))) (q (q (q (q (q (q (w 0x180c03186431622 0x35143b783a507be 0x1b143b186c31cbe 0x19aa1dfc6bd0daa) (w 0x375421c83c3877a 0x1c6236ec6bd1f52 0x180c321872583fa 0x1b741b5876f077e)) (q (w 0x1af412f813b04fe 0x3ec41df4b118d86 0xa0417582f31f56 0x97c11c81231622) (w 0xefe35e86fb0d86 0x48c1ef8fab1f2d 0x397c6a2806305d6 0x366c1408fc71a7e))) (q (q (w 0xefc09f8fb51b4a 0x1d8c36a86fb00fe 0x97c36286bd0d86 0x1fe05e80bb05b2) (w 0x21fc43e84db14f9 0xb5c30143bf9106 0x2c462ff866287bf 0x113c226807f1f11)) (q (w 0xb5c3c9407f9f6e 0x3ee412f87938c06 0x24436188910ede 0x34b46d0844d0046) (w 0x113c2268023091e 0x313c1da84f49edf 0x8c7b784390122 0x14dc03f844f089a)))) (q (q (q (w 0xed46e94f6f85b2 0x10e427a8d2d07aa 0x11340118f6f092e 0x20c27b7c07f089e) (w 0x20d441688331a02 0x3dbe7b78f889f4f 0x3ed641a8bf5108d 0x1b0c35e8fc71831)) (q (w 0x3ede227844d0046 0x17847ddc2310241 0xf740ef858309fa 0x36843da87b707aa) (w 0x34b43d18495086e 0x2947db86bd0df6 0x4fc226844f0046 0x3f2669388068b07))) (q (q (w 0x3f2e0cd82cd0435 0x3f264048fc91019 0x3f227e6cd27110d 0x13dc0908fcb02c2) (w 0x97c6d282811a8a 0x1d8c1b485371f16 0x3edc35e86fb1a5a 0x11342278023014a)) (q (w 0xb6403f8583027e 0x300c5ee44f79ede 0x13d42028d451c3a 0x29409f858309ee) (w 0x3dbc69687a30ec6 0x113401182d900fe 0xbac37644f7889e 0xf546a28fb10756))))) (q (q (q (q (w 0x366c55984f50afe 0x2943b184f7092e 0x113c22680231a5a 0x3dbc03f82d9027e) (w 0x214c693885080ff 0xaf414244f790ae 0x1fe03f8f888a6f 0x210a2c1cfb5111d)) (q (w 0x19346188c039b72 0x1a6c34c88769edf 0x23de34f88f69f13 0x3e2e41f8bc110fd) (w 0x2e7e7c58b9f1edd 0x344c7b7c02d0319 0x1a4c30d85bf0b6e 0x2e7a7dac6350d22))) (q (q (w 0x29d27dbc4b7091a 0x89429681ed0c22 0x288c2c386250ace 0x3f2e34c8fc98c9a) (w 0x3e2c404834f096e 0x3e2e25b8fb70872 0x44a63ec47518f9 0x202a7dac0cd1f6a)) (q (w 0xec27c5c07f1f16 0x3e2c4064fb78c9e 0x3f3e6dc883c9f17 0x3f3c7e8c12b18f9) (w 0x3cee00e8f3a9fa7 0x12dc7e98db90fc5 0x300e25b8f891806 0x3a646dc895b1081)))) (q (q (q (w 0x24a41a88e3d0d7a 0x300c40484b70d32 0x640ce4929814a 0x1fc494880a92b7) (w 0x844ad492985b2 0x20324adcf3b08a2 0x3b22494cf8b1252 0x1a9463e4c038276)) (q (w 0xb643ee88030256 0x1fc25f807f096e 0x24a640588091252 0x30ca79dc6350ff5) (w 0x3eda619c6a9056e 0x178a7c5c41d0826 0x29dc1da8fb7877a 0x1dfc1e08ebe9fa7))) (q (q (w 0x3f3e7e7887a9d7f 0x20347eace0d0ff5 0x440f74fd79f9e 0x200c34d880c83df) (w 0x3afa7ebc4b71fae 0x202a75fceef08f6 0x3edc1d54fd79fae 0xef457d4fb795a6)) (q (w 0x9fc19a84f10bc6 0x3edc696895b0276 0x3f6625c822f1dde 0x34b419a827f12b5) (w 0x3f6421c8da109de 0x33927ecc22f1dde 0x300c4ad4fdb8d12 0xed41d587651a5a)))))) (q (q (q (q (q (w 0x3f5c21c84c31fb6 0x8bc7778fd91d7e 0x2d427ebc92900fe 0x1aa443d4fdb8c6a) (w 0x3cee79d8b509fbb 0x3f7e34e869b1099 0x3f767ef8fdd10ad 0x3cec7efcdb9106d)) (q (w 0x3cec34e87fc9e77 0x1fc40584b7101a 0x130c53b4f3b9fae 0x33469c4fe1898a) (w 0xadc76686a90fa2 0x85c11887fb0252 0xed41de85e31d9b 0x3afa7f0c4bf1fc2))) (q (q (w 0x1f747f084391d9a 0x12fc7eb82d90ffa 0x3b364948f3b00fe 0xdc0278a5b033d) (w 0xa9c139800901e2 0xb4107818d0c72 0xadc151811302c2 0x1fcc42280cd1166)) (q (w 0x3cec25f8ecd10aa 0x1fc25b82d91fae 0x3992107c9290ba6 0x9847d84e6587b6) (w 0x11fc30185771d9b 0x397c1d5851117ba 0xd4460c845107b6 0x4fc4ad8d2d014a)))) (q (q (q (w 0x11ec71e849e9e77 0x1e0c79d8439182e 0x256c0528d2d0d7a 0xb64494820f027e) (w 0x3f0c263420f80fe 0x300c23f89298f1e 0x4ec7e0876b0c06 0x1af43618d2d1f8e)) (q (w 0x300e12f8d43014a 0x3cee14d816b1cbd 0x1e4a7a8c3a91ea1 0x97c2a487938ed6) (w 0x34b47a889289f63 0xc6c44b4fc3814a 0x1a242a448978276 0x1a47cc4fd782d6))) (q (q (w 0x180c16882f7037e 0x3f0a168cfd70ed6 0x1adc37c81231f36 0x34b44944f9b814a) (w 0x1a1c6d64929814a 0xb426d6c29b02d6 0x225c1408dad0896 0x3c741db89290246)) (q (w 0x3e6c21c847b093e 0x1be469687831806 0x1aec36d86b70e6a 0x97c6a1807f014a) (w 0x3ec2168c2d9041e 0xdcc2d684510532 0x3f647e3813b1f82 0x12fc3d887630d86))))) (q (q (q (q (w 0x1af469684bd0972 0xa6612f8d43014a 0x1e4a44bc44b1e75 0x3eec2f1479384be) (w 0x152410385b3164e 0xa6444b879302d6 0x368421c83b5077a 0x12f425f84b91c7a)) (q (w 0x1af43d886f905a2 0xb640528d2d0d6e 0x83c12f8d4300fe 0x3e5c0cb86ca8533) (w 0x1b4c2038f9900c6 0x201a0cbc6b70e42 0x193434882d18c62 0x102411885de8d97))) (q (q (w 0x377403481970bba 0x1b6c09f8da502c6 0x1be409183510d76 0x20c4bb41978d6e) (w 0x146c0cb4083827e 0x1dec1d5847f0c06 0x97c04183510f62 0x18c0cc82f6832f)) (q (w 0xf5c1f183e11f32 0x48c0418163032e 0x34b409f825f06a2 0x1cd439086f90da6) (w 0x127a041c0a50d6e 0x3a6a0cbcc1708f6 0x10e41a880830986 0x34b43c1813f032e)))) (q (q (q (w 0x38f46d08be28107 0x1af47e38083097a 0xa040528d2d0d86 0x97c6a18299027e) (w 0x20e03f82d9041e 0x65e1d58eef0b01 0x313a0ccc1670a91 0x17fc21b8669077a)) (q (w 0x29413e895b04f6 0x1af47328fa8841f 0x10e414cc0a512b6 0x65a107c27d041e) (w 0x1bb469f866b077a 0x1e8c1778be90e52 0xbde23f8602832f 0x18c428a85b71c8d))) (q (q (w 0x1b6e31a8690893f 0x397a3c9c27f0cd5 0x114413f82eb1f66 0xe941d38c190dba) (w 0x1d5c738819706aa 0x83c0528d2d0d86 0x18c442046dd886e 0x19aa44bc6db0d22)) (q (w 0x180c3218fa50b02 0x1d543a885130f42 0x67c2a483550e9a 0xf8422880190042) (w 0x4ec21b8dc907b6 0x1bb41e1895b04fe 0x1b744ad827f1156 0x1fc041820f086e)))))))) (q (q (q (q (q (q (q (w 0xef453b43c385b2 0xf0c25e84b90cd6 0x10dc36e895b04fe 0xf0e16c807f0106) (w 0x1bcc1ed80bf08a1 0x29469680030756 0x1e1c76484c68007 0x11ec24b87650e62)) (q (w 0x1d9c3cf46dd8936 0x3d0c30186f38b02 0x152410c8ae30c86 0x339400c8021033e) (w 0xf5c1f084c508a2 0x1b7624d86dd07b6 0x16040b6836f14c5 0x18fc30186650ece))) (q (q (w 0x1cc43d08787098e 0x11ec24b8fa90eca 0x1bcc332479f8936 0x1a8436d46f38c06) (w 0x225a494c83d109a 0x1bcc31e89290d3e 0x1d0c19146f39012 0x177432d86030ece)) (q (w 0x8447085490de6 0xf842628451015e 0x1b743cf83db07ae 0xa6409d827f0006) (w 0x10e424b847b0936 0x12dc16c820f0786 0x3b32107c08300fe 0x14445ee86030afe)))) (q (q (q (w 0xea423f84511cbe 0x256c05280031832 0xb64107813f1b36 0x1522107c08300fe) (w 0x7f47ca429982d6 0x4ec0318d3d02c6 0xf0e35b86d304be 0x190c1e1865f0501)) (q (w 0x48c14c876b0c06 0xf5c1f183e10472 0x125c24d8fa907b6 0x1be435e86c31a5a) (w 0x97c6a180a50d6e 0x350c6968f508473 0x3f1438e43c384be 0x48413f82eb0436))) (q (q (w 0xef427f8d3f0cd6 0x97c1d584c7076a 0xe941aa46d38f1e 0x10e40cb83c30da6) (w 0x1d5c73886f90472 0x34b435b86c30d7a 0x20c03f82d9014a 0x65e107825f1a86)) (q (w 0x1c740b181fd12ed 0x29417582f30d86 0x350c0cb813f0502 0x20e041820f04be) (w 0x65e3f58db70fe1 0x20f4426899d1055 0x33451e420f90f2 0xf0e1178ebe8473))))) (q (q (q (q (w 0x1b4e41586a51061 0x1b761aa87550e0d 0x114400c80211e1a 0x1be653b86f387b6) (w 0x294a3aac22f1ab1 0x3e141358a371296 0x1fcc4408845111e 0x2f04404479f9066)) (q (w 0x1e7c40687fb112f 0x24a67b387ea91c3 0x2bcc078499d9faa 0xacc09580cd1a1a) (w 0x26743fa884710f6 0x2f647cf88e1045e 0x2092470c79f096e 0x215a4cec8351b72))) (q (q (w 0x3e3441b87e51f5a 0x23847ee899d0c52 0x31f23cfc4b70f3e 0x4ac25b88310da6) (w 0x10e2369c82b0fc2 0x23861178fd31d7e 0x1e7c26284c30da6 0x28f67e888088da7)) (q (w 0x159c531c6170a59 0x1fb43f885871862 0x2bce1a78629147a 0x31da5f1c4b71479) (w 0x17c429685c10c2e 0xec42c38567083e 0x12945f187ed0fe2 0xd3c31484b715e6)))) (q (q (q (w 0x130c2628a770766 0xa3c308852c95e7 0xacc2c380cd0ace 0x2f8e3f5887310ee) (w 0x2bce1a7862915e6 0x1f8c41e8fd11085 0x3d4a579c4b715e6 0x1fc41598c03819a)) (q (w 0xd3c3148be30d4a 0x20f4352884297c7 0x1f02579caf317c6 0x4bc1728335045a) (w 0x1fc46db8cfd022e 0x10e42468a3d0fda 0xacc11c8c3097c7 0x2f8c3f5887310ee))) (q (q (w 0x1fec21c848d096e 0x200c35288088473 0x1b4c3cf8af30472 0x1e7c26284c311c2) (w 0x33423a8fa28473 0x209441389250da7 0x3d23cfc82b0fc2 0xacc066812b11be)) (q (w 0x3e3441b87e5109a 0x300a11cc2390f3e 0x1fcc42288791f0a 0xb6411c88df9066) (w 0x10e211cc08300fe 0x339411784ed1fa6 0x1a64413859d1062 0x18d46dc8b510d2e)))))) (q (q (q (q (q (w 0x12dc41a88250c9a 0x238625c84bf097a 0x2f04492cf790fe1 0x2bcc1178fd295e7) (w 0x12fc25e84b7101a 0x2e7a579c7fb0972 0x13bc406864d0eaa 0x2bcc21c848d09da)) (q (w 0x238431484bf096e 0x1f9453d88568eab 0xd1a5cfcbf515e7 0xaf418181290d3a) (w 0x2e7c3f18837108e 0x1d5625f88e10eaa 0x20d4413869d1339 0x12fc3aa8dc091c3))) (q (q (w 0x20c03f82d90472 0x18c42e28dae8473 0xefc618888512c6 0x193433c867503ea) (w 0x30c443b43bf8c52 0x19347c483bf10e6 0x1d562ad852c877f 0x1b124cec2671cc1)) (q (w 0x82c4d14b9f9bb2 0x3dd415e8947068e 0x222c67288550d46 0xf8422888f7015e) (w 0x223c6e483db07ae 0x333a105c8790256 0x1fd443d8857026a 0x4d41a349479fba)))) (q (q (q (w 0x127c4454be3857a 0x33f600e8f0c98ef 0x33f42284d5982d2 0x1c0435d80bd02d2) (w 0x369604187f899fb 0xdca6d6c22f0bc5 0x2e7c3ac8db782d6 0xd54384874d1ab2)) (q (w 0x1a4a723c3a71e0a 0x1142730c2990b3a 0x1fc7238e659be2 0x36dc2284e9b8106) (w 0x1d7c00080bb1bb2 0x131c3c3878919fa 0x3a6e041807f1d36 0x1bcc2288091189d))) (q (q (w 0x8e474d83a507b6 0x3c4a74dc07f0106 0x5ac14d8601062a 0x3afc1df880c9d7f) (w 0x131c3c4879d0786 0x123425b83db0896 0x33f43c3479d88f6 0x1144048847b098e)) (q (w 0x223275fc4390f3a 0xefc3fa887b1eae 0xf5c1f0829919ca 0x10e4246879d1d7e) (w 0x20c11c84b71d36 0xefe6d282d900fe 0x33f43c38e47098d 0x5842ae85548f3b))))) (q (q (q (q (w 0x18c428a879d1bb2 0x1e761b4888f1102 0xdbc6ec8e470aad 0x1e763ce888702d6) (w 0x1d5c26383a706a9 0x2f467e86c50f0e 0xefc3ce84510122 0x1fc0418239062e)) (q (w 0x1bcc71d84508f3b 0x20c3ce83a507b6 0x222a3cec2d900fe 0x10e424683c311ee) (w 0x21e4447812b0f3a 0x8e418b83bf0fe6 0x20d21dfc2d900fe 0x12dc36543c3928e))) (q (q (w 0x1d521e1c3c31fba 0x7445d946cb8a2a 0x99438181fd0436 0x350c4ad8d591dda) (w 0x86e67e875b1cbe 0x26743b7876106e5 0x1c0c7d247558002 0x350c6ac8eed04ca)) (q (w 0x1e7667e8e5f0eb6 0xefc16c83c300fd 0xf0e0c880830cb2 0x23de6ec8e6f1bbd) (w 0x8e41e1894782d6 0x64416c80830cb2 0x334623a8cd08787 0x8e46d2c0831cc9)))) (q (q (q (w 0x180a74dc1910cb2 0x74438c4ebf8526 0x3bb4132870303fa 0x1d6c6a1895b1ab2) (w 0xf0c2628cfd1cbe 0x20c32c82391d36 0x13143aa819100fe 0x3a6c32c82390786)) (q (w 0x20c4a3819100fe 0x64432c823905b2 0xf7e13283de8787 0x64416c80831bbd) (w 0x11443ce821a8eab 0x8e40418755017a 0x1fc1e184bd0cb2 0x359c417421b8322))) (q (q (w 0x180a3cec827106a 0x1db43a48c099812 0x58c1b9875b0ec6 0x2ec04a8dd908a2) (w 0x196411c821b0002 0x1fc1e184bf097a 0xb6447b421b8322 0x196411c816b0106)) (q (w 0x2a210dc21b0322 0x3d2427f48f79bb2 0x2f437c8451076a 0x20c67e875b1bbe) (w 0x12f432c823905b2 0x86c0c8807f0972 0x180a67ec4370786 0xdca3cac76d0f2a))))))) (q (q (q (q (q (q (w 0x114418887950eb6 0x33f400080bb012a 0x12fc25e86590472 0x64403f83c30972) (w 0x192c75f47958436 0x1dbc71188f71936 0x12546d087650dd6 0x20c3ca843909de)) (q (w 0x86c25c84bd05b2 0x196411c83c3097e 0x8e44a3819100fe 0x64416c80830cb2) (w 0x157453f89608437 0x1454316834f0766 0x58c04a8c088787 0x1dbe3a48b9f0d8a))) (q (q (w 0xeac71e87670df2 0x1e5625c84bf097a 0x223c15e81290785 0x1fcc4408855110e) (w 0x382422843c39066 0x17f46a18df10ede 0x20c1e18ddb0bfe 0x12fc25e821b05b2)) (q (w 0x1fc3ca819100fe 0x2c621e1c1910106 0x6fc1ba879583ae 0x1d8c39b871305ea) (w 0x38ec22883730eb6 0x1b9c38281468e6f 0x256c05481d71633 0x19ac32187370002)))) (q (q (q (w 0x8e453b83bd1bb6 0x12f404182d90786 0x10dc0c8807f0972 0x1fd46bc88468787) (w 0x249653f89248e6f 0x202a604c1db028d 0xf0e10d83c316de 0x144c30182cf0e35)) (q (w 0x1bb460486ff0e0a 0x8e453b847f1d52 0x20c379895b0002 0x180a167c19100fe) (w 0xd5404a874d0a26 0x1fc53b847f1baa 0x144e16781910472 0xb3c2898fb91de9))) (q (q (w 0xb3e0c882d900fe 0x114401080191e19 0x256c6f18eed0a27 0x33f61b984508e37) (w 0x1c043af871b1f72 0x25ec26387870f12 0xb3c1d283a7077a 0x8e4041807f05b2)) (q (w 0x1f8a167c4370322 0xa146acc2af057a 0xf0c1674d679346 0x1c141ed85129c47) (w 0x2a437086e70e5a 0xf6c72545138002 0x144c7dc84511d37 0x3bd60668a3e9d9b))))) (q (q (q (q (w 0x10e423d849b1d99 0xb6404182391c46 0x1142711c19100fe 0x1fc05e86f91c8e) (w 0x199a723c1910106 0x1dac3a48325059a 0x3c4e6e4847f0c06 0x22ac4bd81df1a51)) (q (w 0x37640b18f130986 0xf6c7238ddf012a 0x20c03f8df108a2 0x388c1e1819105b2) (w 0x17144d14e47886e 0x3c4e3518693068e 0x1da436287671339 0x130c26286f90756))) (q (q (w 0x22cc15e8f13111e 0x1fcc42a888710f2 0xb640418e471066 0x86c0c8807f096e) (w 0x1dba37cce230786 0x1c043b6875f0e36 0x131c3c387890f1e 0x312c62380f48e37)) (q (w 0xaf423a8c270ebf 0x1fcc42a88791166 0xef438d897b1066 0x1fc37c83a5074e) (w 0x86c0c882d90106 0x1be621b8e230786 0x2f8c1a5820d1345 0x1c6e35182bd026a)))) (q (q (q (w 0x22cc44782bd1e25 0x20cc42a888710f2 0x12dc6e4849b0fba 0x1d9c75f476d88f6) (w 0x18fc7d486eb11ee 0x1fc16c80831ce2 0xb643b6880b0322 0x86c0c8808300fe)) (q (w 0x388c37c84390786 0xf0c1ed8da48787 0xf0e711819100fe 0x2a237cc64316f9) (w 0x1a847da476d8122 0x267641388351062 0x256c78487051bc5 0x20c0548ddf0dce))) (q (q (w 0x66a382c19105b2 0xa141a18139042e 0x5841358f3e96fb 0x35644928b7d108e) (w 0x267441249258ffa 0x3b6c0c889250fc2 0x19ac08b82e50e0a 0xed41de84ff1e6a)) (q (w 0xb6424b8b6f14ee 0x12f41e184b70106 0x64403f84b9097e 0x24944a38238924b) (w 0xf0c0c882d90106 0x251e5798836924b 0x267609481310fd5 0xf6c3798fb908a1)))))) (q (q (q (q (q (w 0x1ddc43b46f3874a 0x1a7c63e4af3907a 0x2f8e09a880296fb 0x1a8c38dc71b0d25) (w 0x20243558d9c9b4b 0x268c0668a4a9bc7 0x201431687fb1626 0x1ff46ac899d0fba)) (q (w 0x12dc04182d90f3e 0x1e7e492819100fe 0x5ac6ec8e6f0ea9 0x21ea1e1c79f0786) (w 0x3d23aac82b1252 0x3b6c382479f91f2 0x12e425e8a76924b 0x292e197866a9253))) (q (q (w 0x388e1da83bd09fe 0x1fc24b8b6f1252 0x66a494c3c30322 0xbc438a814702ce) (w 0xef438087290cd6 0x131c6e487870f16 0x24a4041807f059e 0x6441e1843917d2)) (q (w 0x256c58c80a88f0f 0x8640cd4b198002 0x14fc384871f1812 0x37fc22886031e0a) (w 0x11fc7548091012a 0xb3c3c38705074e 0x2fa4494808300fe 0x1bcc0c883c30872)))) (q (q (q (w 0x20c03f82d90872 0xf6c6e442cf8322 0x20c71d86f388a2 0x1fc23d892905b2) (w 0x126c289849b0322 0x20c03f82cf08f6 0x131a167c19105b2 0x1c643c4876705ee)) (q (w 0x2546ec8163038a 0x11441ed8b191bbe 0xef46e447879be2 0x1e1c17886ed0cd6) (w 0xf6c4928be91252 0x20c21c8df108a2 0x1fc1e182cf05b2 0x37c437947878322))) (q (q (w 0x11ec16789290106 0x1e1c24d819100fe 0x262469d819a859f 0xc4c764822d05e2) (w 0x14fc78680410632 0x38ec04a84510c06 0x13143b285130e0a 0x130c31f8ddb1d9a)) (q (w 0x39c436887090106 0xf0c03f82d9059e 0xf0c16783170322 0x144e10c8ae2859f) (w 0x10e2382c3150e39 0x1fc25c84bd14ee 0xf0c0c882cf077e 0x15742db8d228f0f))))) (q (q (q (q (w 0xed41de8dad1116 0x221c1b485150f0e 0x10e46f8892508a2 0x223c44082390106) (w 0x1fc1e183bf097e 0x1e1e167821b0322 0x37744438dfd18ed 0x223c440816102d6)) (q (w 0x1bac47b87650f5e 0x1e1c27684951b42 0xefc25e84bf0972 0x86c1e182cf0472) (w 0x64416c808300fe 0x8e64fc866a8437 0x21ea167c5731566 0xefe415884d15e6))) (q (q (w 0xbd21e1c5b71085 0x369c48047879cd6 0x14842bf88f79eee 0x180c32187870cd6) (w 0x2542288e4b0a22 0x1cfc05480010122 0xd4471e83ab0dca 0x20c25e84b916de)) (q (w 0x86c0c8807f05b2 0xf6c47b8e4a924b 0x15fc4ad8e3b08a2 0x199c33586430a42) (w 0xb64041807f0dda 0x86c21c8d9b0322 0x24a6321878691ef 0x256c30180951bbd)))) (q (q (q (w 0x11fc75485210a36 0x1cf4494866293f3 0x256c374851f0a42 0x11440488fb90152) (w 0x23dc4fc8dc907b6 0x64403f808305b2 0x86c21c8d9b124a 0x2a404a8602924b)) (q (w 0x39c44bd86eb0a36 0x1fc21c89250c7e 0x86c0c882d90106 0x24a623d8dc8924b) (w 0x18c09181c31f5d 0x1b5c39386fb04d2 0x1b8437386e50dc6 0x64054895b033e))) (q (q (w 0x11440488fb90042 0x24a41ed83d707c6 0x1fc4d085730afe 0x20c10d84970936) (w 0x249421b819105b2 0x2bce04886f284d3 0x126c03f8b1988f6 0x30260c88925092e)) (q (w 0x14740108019033d 0xbd409184510386 0xf5c1f183e100c6 0x1c9c39e86fb07b6) (w 0x1ba4372872d0dae 0x2a46ef86e10dce 0x148c294813d1812 0x1fc23d82690cc2))))))))) (q (q (q (q (q (q (q (q (w 0x20c10d84970936 0x249421b819105b2 0x180c2888e4a80c7 0x4048809508a2) (w 0x39c437580a90c7e 0x11ec0318269898a 0x20c10d849b00fe 0x18e492819105b2)) (q (w 0x3d821f1c65b161d 0xbc4779871f02ce 0x1d945f488f70e52 0x12f425c84970756) (w 0x366c16c808300fe 0x3c1a28ec1910436 0x1b0439483db02ca 0x377c37086e90e5a))) (q (q (w 0x2c3c4bd41658152 0x59404a8af30c7e 0x2fa447b82f113f2 0x20c03f82d90872) (w 0x14740c8821b1b36 0x16dc2b0889a8cb7 0x20d441788311a26 0x66c0b08939104a)) (q (w 0x3cda373c7290daf 0x86411687190082 0xbc437386cf0dae 0x14942fe866505d2) (w 0x211c5be88428d9f 0x1a7c0cb46d78fc6 0x3ed20cbc7f50fe2 0x3d5441a88310d3e)))) (q (q (q (w 0xcd408b86d7032e 0x180c321865f0a26 0x22e4367813d0a3e 0x1d54057809707c6) (w 0xf5c1f084511d86 0xb64000892907b6 0x366c03f84b70106 0x196c246851d0322)) (q (w 0x144a0cbc21b00c6 0x2e9c38c43e39e86 0x8641f182e90cbe 0x3a540cf851f0a42) (w 0x3064010801912b6 0x65c6e483db08a2 0x86c6cd82d90106 0x18c32d847b0a3a))) (q (q (w 0x377a010c19100fe 0x2f44371419792b6 0x5940e182e91342 0x8458c8197027a) (w 0x86c6cd82d90106 0x18c32d847b0a3a 0x11ec134819100fe 0xb64041807f0cb6)) (q (w 0x644031821b1b36 0x146c16686688043 0x130c3a4876f064a 0x5ac7258e0908fe) (w 0x366c0008dd902c6 0xf6c10d80210872 0x67a031c19100fe 0x74132813d0e4a))))) (q (q (q (q (w 0x1b946a1816912b6 0x114403180a91bbe 0x64416c80831be2 0x3a6a031c21b0042) (w 0x2ec6ec845102d6 0x86c0108d9b0002 0x9a60c8807f08f6 0x64416c8083032d)) (q (w 0x3c84370419784d2 0x9a46f880a908a2 0x20c03f806308f6 0x846cd819105b2) (w 0x3eac7df40638436 0x146c2bf86f907c7 0x1af41f145138d7a 0x147632d806287c7))) (q (q (w 0x144e290895b0a25 0x199417482f107c5 0xf8e4ad85250bfa 0x1bca32dc6bd0409) (w 0x1be432d80bd062e 0x144c1f1813d0a3e 0x86c0108d9b05b2 0x1fc23d849700c6)) (q (w 0xf8e28e82690322 0x5920cbc1970a39 0x15fc0cb86e304ca 0x18c6cd808305b2) (w 0x9a40c8807f08f6 0x8610d80210a3a 0x268417482f102c9 0x11ec13483e30042)))) (q (q (q (w 0x20c03f82d90a3a 0x18c10d8d9b0322 0x23845a388ee8043 0xaf43fe8dc116a2) (w 0x37042c187dd11c2 0x18e3fe84b7097e 0x1ff44058f8d11c1 0x101c7c381a082cb)) (q (w 0x2f747028a9b03c2 0x59c7bb8069027a 0x180c341864713e6 0x1bf43b885110246) (w 0x1cb472586cd0dbe 0x59426187690756 0x24422883db00c6 0xb640418001012a))) (q (q (w 0x840c8807f096e 0xa12031c21b06a2 0x251c6ac81390606 0x370435e88e112b6) (w 0x1a625b84bf1c7a 0x37045ec8f8d1e61 0x334799412380d2 0x5967c687f3108a)) (q (w 0x20920b3c0cd1f45 0x26740b287e10da6 0x21441598ef482cb 0x59441387e5106e) (w 0x256c74c8139041e 0x130c26287690d7a 0xd4403180690246 0x64416c808300fe)))))) (q (q (q (q (q (w 0x18e21c80210436 0x405d8f2919f9 0x3bb40fe871c80d3 0x3a642288265027a) (w 0x1af405e8d4312b6 0x38f43b2875d00d2 0x3cf2034c4bd0972 0x2fc415e83471fba)) (q (w 0x5963ce88328247 0x1ff43ee899d0246 0xf6c72584c30247 0x2ec6ec845102d6) (w 0x3d020cbc4b70002 0x7862888adf07be 0x21e44478f13110d 0x4ac60f83b0841f))) (q (q (w 0x12dc0f0812284d3 0x48a1f1c7430247 0x3bb40fe87150e82 0x1144132813d07b6) (w 0x2f46a1895b1d32 0x65c1f1875d0d7a 0x86c21c835100d2 0x1fc041802100c6)) (q (w 0x382a091c19105b2 0x256c132813d063a 0x13143b486bd1a86 0x1a40cb81230986) (w 0x1fc031843906a2 0x86c0c882d90106 0x3e0447040638042 0x123425b84bf1b82)))) (q (q (q (w 0x33409580f48247 0x44c29c8f0a832f 0x21140668f331e8e 0xf8e4ce8f8d0fe6) (w 0x1f844198c331049 0xf8e4ce83e31056 0xacc066812b1da5 0x20dc426862904d6)) (q (w 0xf8c41387e510aa 0x12dc04182d90246 0x86c28c819100fe 0x23ea091c0630042) (w 0x19342da85ad043a 0x215c5d28629168e 0x7840b28f7f10aa 0x36843b287490f5e))) (q (q (w 0x12fc27684ef092a 0x8425b8083097a 0x1fc031847b091a 0x48e10d81230322) (w 0x202a0b2ccd11065 0x48c40141e18042 0xf2420683b087c7 0x243c284867b0c9e)) (q (w 0x78418183e30d52 0x2674031848d096e 0x64416c812300fe 0x20ac0b287e083c3) (w 0x12dc16c808303c2 0x48c031848d0042 0x18e3fe819100fe 0x13c42b88d570669))))) (q (q (q (q (w 0x8bc2ce8ce50bbe 0x193431a87f10d2e 0x12dc3fa87e31782 0x3dec30141238c52) (w 0x114404a8e4b0a22 0x5963b28fb91bbe 0x1b940b280010151 0x20c21c83511c7a)) (q (w 0x12f4010821b05b2 0x64403f84b9097e 0x48e7be812282cb 0x1a5c34c859d1ebd) (w 0x20d431a864d1b72 0x12342768123104a 0x20c16c8dc102ca 0x12fc0318021096e))) (q (q (w 0x1a2091c19100fe 0x86c03f843906a2 0x1a20b2c1230322 0x1fc0918165092a) (w 0x165a034c1910436 0x140c33a841f082e 0x18a434d864d1186 0x5960668cea8247)) (q (w 0x1294256847504d1 0x28e44b141238246 0x6447ad41e18d2e 0xacc47c816484d3) (w 0x146431487fb04d6 0x84034821b11be 0x9a40c882d90106 0x9ac48b8d7882cb)))) (q (q (q (w 0x5943fc42698566 0x37220b2c1910106 0x86c21c835100d2 0xf8e0c8807f07b6) (w 0x3bb40b4808f1799 0x296c727819f0012 0xdc025805500b6 0x34c449d839b0d3e)) (q (w 0xda41ed83e308f2 0xd3c447816500fe 0xb643f984750872 0x1a401088790322) (w 0x6440b280831cca 0xc440e2878887c7 0x305c09e84c7062a 0x18c010821b0efe))) (q (q (w 0x1fc23d816500d2 0xe9410544078322 0xf8c246847b080e 0x20c03f88330fe6) (w 0x1a40c8802105b2 0x167456f87ee8043 0x1a6c56086930c62 0x12dc16c87eb0fea)) (q (w 0x594034821b00fe 0x377a105c1910042 0xf8e0b58e991bb2 0x3392203c0691005) (w 0x24ec6d783fb0b3a 0x201c47c8a3d0c62 0x20c1f1880d0d36 0x1a403f84b705b2))))))) (q (q (q (q (q (q (w 0x644031802102ca 0xc5c203820b0436 0x359a010c06302ca 0x35c0bc8009029e) (w 0x9ac31a8a87054a 0x23443f287e30e96 0xeaa031cf5b0042 0x10e405183511e02)) (q (w 0x21443bb888480d3 0x9ac6fd407f9082 0x1ff409687c28107 0x82e04187fa82cb) (w 0x1fc10589cd09ed 0x19ac0eb81428417 0x221a10dc57316ea 0x86c42a88450106))) (q (q (w 0x319c22883690416 0xd443b483ab0e06 0x12dc010843900d2 0x18c25c84bd04ee) (w 0x1a444440639eb6 0x215c1358f3f0302 0x3d6c03187f5108e 0x268a031c4b9097a)) (q (w 0x1a84349890b0b7e 0x1da4381821b0fe2 0x1fd43f98b6f06a2 0x1492105c2770fca) (w 0x199c0a185e11742 0x1e1c0df81fd040e 0x1804132832509e2 0x1c0c3a4873f0bfe)))) (q (q (q (w 0x1da41d58d4301da 0x31fc1a88e4b003a 0x82c05c843900d2 0x8425e84b900c6) (w 0xd1a031c277096e 0x9ac31a8a131346 0x1d543f1899d0d46 0x9dc46887e50fea)) (q (w 0xf6c1f088b88417 0xf8e21c83511b92 0x20e04183c30d25 0x83a1e1c26b1a3d) (w 0xd4479c420f9166 0x70c0b944078872 0xdbc3618d6d0e22 0x13de28888b90a8a))) (q (q (w 0x70c1018e971ad9 0x3c043d884f70b66 0x14440108603012a 0x144427b86028387) (w 0x142613b81c289ef 0x1a4c35189c710f1 0x144c4e388548a27 0x180c04a84f70b3a)) (q (w 0x268a27bc5110042 0x1422289c3470476 0x20a27bc27709ee 0xac41e140838d46) (w 0x20c41b89cd0787 0x1fe13b83bf00fe 0x271c42a82bb041d 0xea423f84f700fe))))) (q (q (q (q (w 0x203425b8021080e 0x18c7ad80210416 0x20e289834a80ff 0x1fac4ce820b8d46) (w 0x83e46d87e50fea 0x15fc38e82931ec1 0x99439a87870cd2 0xdbc30186b70d86)) (q (w 0x1a8443b42938a22 0x45c041834b8d46 0xa4c72f8ebb01da 0x2e413b82bb1016) (w 0x20e3fe80a318fe 0x203404189c71015 0xd441ed8dc908fe 0x1fc107843918fe))) (q (q (w 0x18e7ad802100c6 0x86a03fc36908a1 0x26a43ee40838e06 0x3862031c063041f) (w 0x97c1a882939a86 0xefe3f987e116de 0x101e41a80a70fe9 0x29fc71e8083103d)) (q (w 0x20845b7812906a2 0x1c7a041c2770042 0x199c0fc857f0c86 0xa1417289a30cd6) (w 0x3140658009029e 0xd441d581291bc2 0x329c44544f796de 0x8445a84f71676)))) (q (q (q (w 0x240a78bc889ef 0x4a46f080c50196 0xd4471e87030436 0x12f413b84f70872) (w 0x8445a80830972 0x369440c408380c6 0x1c6c53f887689ef 0x1426072899d0696)) (q (w 0x21e476886a30a25 0x267427b8509059e 0x8445a808301ca 0x1fda041c063096e) (w 0x97c6a144f78042 0x3c406688430a13 0x4a471e805f0d7a 0x2dbc4188351014a))) (q (q (w 0x2022289cb3b0d42 0x144e289851d994e 0x15cc5ba87930435 0x33428488448437) (w 0x34b4094805f01e2 0xeac381821b1066 0x144c21c83511c7a 0x20c031802109ee)) (q (w 0xa4a041c4b9097a 0x2344410825f1b36 0x8404182c111fe 0x12e425e806301ca) (w 0xa4e1a5851c8107 0x3aa46e483d716d5 0x275443c434b8ae6 0xa4c21c83510696)))))) (q (q (q (q (q (w 0x20c4ce80210fee 0x207a149c06301ca 0x366c351834b18fa 0x8416088211032) (w 0xa4c072899d096e 0x20e3fe80630106 0x20d4149c5091a59 0x94c2b681bd029e)) (q (w 0x314065888d0012 0x1c0c39b80f10436 0xd4471e83ab00be 0x39425e84b916de) (w 0x4a401088230582 0x1aac1298a608437 0x208c16089d48a27 0x4a410d887b0042))) (q (q (w 0x18c041888f10ae 0x3dc1b489d680c7 0x20e23a805f1532 0x2b6a10dcb2714ed) (w 0x3c0c2ee837503fe 0x86c2788a7714f2 0x2dbc25c84bd04ee 0x160e3168c4c8a3b)) (q (w 0x20142d6c1510ad2 0x2dbc1a7851d1012 0x32aa28ecf5b0576 0x3d6c28e888117e2) (w 0x4c4401451d80c6 0x196c10588028cb7 0x14744068f5b0576 0x3c0c53b420b841e)))) (q (q (q (w 0x197e69f8b868a3b 0x1a8412982c11225 0x19a610584f71012 0xd0c40582170a39) (w 0x10e410d81170582 0x1bf411081208d07 0x190c1de83ab1202 0x1474333866b06ea)) (q (w 0x3eda10dc4390436 0xa046968b8703a2 0x294010825f0a12 0xb9410d880a8443) (w 0x12f425c80e50d06 0x19a4031820b09ee 0xd1c351880280c7 0x2bc3cf421b8582))) (q (q (w 0xef46e483db08a2 0x10e4333866b08fe 0x202c10d82e50582 0x82c27b806317c6) (w 0x5342c5853080c7 0x18c406420b8ad2 0x28b417287ac80c7 0x86e0a8862d050a)) (q (w 0x1a4228ec0cd12f1 0x18d406688c90c36 0x18e03187fc8cd3 0x44a341c63514e9) (w 0x3344648cbf1132 0x131a367c6351ad6 0x19b2369c3a5074e 0x1e746a186290606))))) (q (q (q (q (w 0x2e422880691cbe 0x1a7432686db0ff6 0x1a43ce466d8146 0x3d6c3ee866d0576) (w 0x14246968f248cdb 0x1b6c33680a70fc6 0x12f425c869d0c9a 0x26a2336c4b700c6)) (q (w 0xaec34e865b150a 0x1b5e7ad87dd1352 0x1b5a36fc0a70fb9 0x19b640680630cda) (w 0x26a41818cab1009 0x18c3368f5b0fba 0x1eac13686ee8cdb 0x1b5e31483030512))) (q (q (w 0x244c1a382fd0ddd 0x1b9e160869d0252 0x18e031866d09ee 0x246c68e86511aa1) (w 0x23d411d878d0dde 0x19b631483031ee6 0x18e3fe80631019 0x258a374cba91505)) (q (w 0x1d408946f3990e 0x240c34b40758196 0x1f8a38dc61b04da 0x1c9e4128725814e) (w 0x1cde3f68ecb0fdd 0x348239ec0a71a5a 0x1b642f5c6970bd6 0xcac35a834f0eab)))) (q (q (q (w 0x1dbe21a844908ee 0x1f8441780a31e01 0x3b475d86bc8eff 0x1f843c3c0a3159a) (w 0x1c723c4c7270526 0x181c3aa479d98f6 0x1ad41a7871b0512 0x11241fd88ef0656)) (q (w 0x1d5621c84eb096e 0x174211856d0745 0x3bec27f811f0f82 0x1d543cfc439069e) (w 0xcac35a82850292 0x10d422484771eb6 0x1e241d5475589d6 0x12f41da84f11c7a))) (q (q (w 0x97c32f47898972 0x1f841778509014a 0x1e2477d87f3077e 0x12e425e80210e4e) (w 0x2fdc4c143bf8872 0xfec31a876f0c36 0x2aa439e877e8cbf 0x197c105876f0c2e)) (q (w 0xd3c1fd83b50756 0x1e7c31a832b0d6a 0x12e425e84b7077e 0x3d6c19586b50872) (w 0x13ac21a844908ee 0xe8c63389c08cbf 0x1c9e1a787e30ada 0xc4438e8229172d)))))))) (q (q (q (q (q (w 0xed43b28315066a 0x259c2f542298872 0x112415281790302 0x18d413583fb069e) (w 0x13c41d582290e4e 0x1e7c17283fb076a 0x12f425b865f0eaa 0x1ad42e984390972)) (q (w 0x112423b8f5b0656 0x1c9a114c4eb086a 0x13ac21a844908ee 0xed41d584f107f6) (w 0x1e722f5c4bd0972 0x1e1c3f9465f97d2 0x1d942f583150cbe 0x12f41da84f11c7a))) (q (q (w 0xac43cf84390972 0x10d422484771eb6 0x1cdc00145eb89d6 0x185c554877f014e) (w 0xcac35a84b70ede 0x29da001c6350522 0xed41d580030a32 0x10e425c84bd07f6)) (q (w 0x1ad42f582c51eb6 0x1e7c195822909d6 0x112421a8f5b08ee 0xe19584eb0d6a) (w 0x2044114c3150cbd 0x1db422844779042 0x17c2b6839d06d2 0x9dc23b80e5069e)))) (q (q (q (w 0x38f43b28a7b0dca 0x841fd83b509e2 0x1ad421c84b9097a 0x17ae001832b09d6) (w 0x1c9e02c856d0f31 0x19aa39bc34f0f92 0x180c325873d8afe 0x5d429f871d14ee)) (q (w 0x376418a8311065e 0x1c34054800104ce 0x12f471e87650dca 0x1c9c3e947558972) (w 0x1cda393c34f06a2 0xda4393875514f6 0x16b46f080af08a2 0x13fc08b811f0fee))) (q (q (w 0xd3c01082770bd6 0xcac27586b50872 0x17ae031800301ca 0x34fc38185210289) (w 0xef42ff8e3d0502 0x203c177866b0cce 0x7f419a47379042 0x21143b6c2ef0cbe)) (q (w 0x197c419476f904a 0x197e3b78293062a 0x5840c08c0f105d 0x20cc06682a31546) (w 0x1db4405476f8c6a 0xeac3b2865f0ede 0x12f425b83b509e2 0x8421c87370972))))) (q (q (q (q (w 0x37c43aa84508f0f 0x1fec3c4c2930eab 0x10e425c84bd0756 0xbbc335479981ca) (w 0x1e7e41288450f3b 0x10e41de8a4b1065 0x1eac3ce880a8f57 0x1b3c21c8799077a)) (q (w 0x1cdc3c384ff022e 0x10e425b80210bd6 0x11da2f5c0630006 0x12e425e87650eaa) (w 0x247441084779c46 0x10e413b82bf0566 0x14842c047ad81ca 0x199c2ff8d3f0502))) (q (q (w 0x247470a879f05de 0x197c3c482b901ca 0x12f41d587650f42 0x1cdc15c80e50972) (w 0x8403184390f5a 0x127c4e8899e9133 0x95478c86310b6e 0x15a4105805f0846)) (q (w 0x1eac3ce88810fb2 0xef427f8117023e 0x1cdc44c8351076a 0x174c00185eb0f5a) (w 0x12dc01084490d6a 0x10e41a784eb0656 0x11dc408400380c6 0xb644108f5b0cd2)))) (q (q (w 0x18c21c84b70042 0x7422842d98006 0x319c07686c508ef 0x8a22f5c11d0146) (w 0x1fcc3f1889b8eaa 0x12f41d587650bd6 0x1fb2459c4390972 0xed477d87f30436)) (w 0x45ac34f06a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5213210693725490495024251779342421),(3,1040455223477985427),(5,62871669684270893737582734),(15,8412530502476195242009),(16,5839167529),(40,7969952820925654245509),(49,4649007399122781249600),(51,247720521641435143),(52,255046176864339887379362463769),(58,999912927468396679),(60,67102983830884593691656326),(62,9408979022454189686972),(63,13355376662),(65,8892344054610574647383),(70,7674638251220450508936),(73,9408979020803512697013),(79,945858738031607955),(86,108312969494662),(96,387322763637047302),(97,77380144848943668064821359),(109,999917878961954963),(113,118209782145156),(127,7674633757517434462344),(132,67103352950408152362049574),(138,8191336255710456594574),(145,5192928284427833991825578184319129),(178,10805051408),(179,972883634666340505),(202,76171329655755786063356114),(203,1013428675763691673),(204,495452588557590569),(209,8707894634869595381927),(212,279808000370424894123485380652),(216,959372835650085017),(225,171522585926973627338269522609066845044761),(226,220455974060076),(240,42374274434318294093228196068783988914),(243,1148541614467588280),(247,98967322140813),(258,1783461190459383852),(261,1085493417432424617),(263,12080840789),(265,131957436235919),(269,69218235125376262977069148),(272,153824247165828083992412894149201239662645),(274,1139543212245418148),(276,14905532212092636422176),(284,6789217039384394301477),(301,633897844481704541626427506832),(308,73752887536048240099328153),(314,76473634987712128386293907),(322,103366442524836),(327,1107986675685302422),(329,1842020082055045173),(330,67076786413591),(331,1837528577391312965),(332,495452588557656105),(337,101167352037526),(341,8523332619641111781512),(359,6789217039384729919580),(360,17114783846),(361,8188084283),(362,77380587633871627382005948),(364,347129888673603810592488229385129379405876),(367,9076897086833086128283),(368,563017031214342189),(379,53882445848626),(384,110016824881920225047052356),(389,138551351550132),(391,9445746397715198877729),(401,174830805057590),(403,75319768064036),(413,9408978994412817670304),(415,5192923331761572848961158693486764),(416,14905536726140107472942),(421,38085775512841536064446540),(435,70126110225840185393381574),(442,68725651152941),(450,999917878962151559),(469,224306412503116),(479,41874373711477071503465578518515720257),(481,1040432131384615078),(495,6577152055),(497,311992023466445606662362054741),(498,38387453479846891496267846),(500,9445746396616225054880),(513,563003284902903825),(515,1144013271600185429),(543,120960776315076),(547,77380587588826834210062549),(556,999917878962077846),(559,33853944789827131569438764),(571,47830232276999),(591,1148550411634647206),(619,1153061708514468047),(635,11275001941),(637,1004356049392238624),(644,47832447229959),(649,1085491218207932585),(654,9408668240540165546137),(664,1062977070777794724),(667,869298094323564697),(681,1071984270166769830),(683,237713202851742584802612756486),(705,8560320682280388829348),(717,77078319244940828349309135),(726,8892362075607160758441),(727,309521885453336990341870534662),(756,77078356160951919358443701),(757,15089873549292728754201),(805,14905536733288342437946),(813,12953329760),(815,67964976001960491842924780358577168416),(820,9445881505702410117273),(822,633901772974109455108250345632),(829,1153060608667254972),(831,9002880406064584867993),(833,9445881516150320717996),(841,140754603065566),(842,563003286044188704),(854,32946549363266367393218604),(859,26105495558),(860,589329282504676333603024257111),(861,26373931014),(862,26642366470),(863,184665178586136593),(864,213858904293420),(865,27179237382),(866,27447672838),(867,945855437886111891),(869,9003096605238333579460),(870,3252489),(871,77077212183564285021257881),(872,3350793),(873,1576329145255452749),(875,9408978994412817653929),(876,77078319285472674971369664),(877,1153061709118423223),(878,161085164978245),(879,10201243701),(881,4612176966318350024741),(882,3252501),(883,1148557006153785497),(884,77380661420849022000414892),(885,3350805),(886,68725584339004),(887,106115355779241),(888,3252503),(889,77380661434357070828118197),(890,216195324652560409),(891,3318043),(892,68726053888055),(894,3350817),(896,3219749),(897,3252517),(898,1819489987478347820),(900,3350821),(902,3252519),(903,9408947495606859612326),(905,3350823),(906,216057927548972),(907,14646976032994075500562),(908,217707194990636),(909,77078097884006443122057388),(910,222105241501740),(911,224854020571180),(914,819738700769837109),(915,4888625274986030465095176936792080),(916,1819489987478298665),(917,37480832969669508069965873),(918,213861052039244),(919,14905230450026009223186),(920,216060075294796),(921,220458121805900),(923,41874333116930680453455413031574446120),(925,33551491978487742350098473),(926,563005484933021741),(927,3350845),(932,3350847),(933,106115154387079),(935,3219781),(936,3252549),(937,999917878962077719),(938,11510407109445576532742348448633114324289179623448),(940,3187015),(942,3252551),(943,972878685320454276),(944,3318087),(946,222657145061452),(947,218259904036963),(948,217709342736460),(949,224307217989731),(950,14905532212092636405792),(951,347129889444375006842764259988531090825268),(954,74357830281905344559374511),(955,9408924967160811806901),(956,3318097),(959,123621151368601241157017652),(960,3318109),(962,9445602263833748349104),(963,2843688048014405872137669516578602087661314113),(964,306061645277299163871729998082936502634594595596673048),(965,3318111),(966,9445872477612233072813),(968,14757962780698666025018),(969,563009333223661605),(970,5963280981679716535897700746731526),(971,972895723387936791),(972,2029576086812150882799785126526538503424376865),(974,563009333223759925),(975,76169042061271781012414518),(978,1040432681274671254),(981,623976184856298074728464547873),(982,2810145734043266935589753585923928763578982440),(985,69218973125751846554542140),(986,486444289657053225),(987,454900949786730537),(988,117111210000518),(989,139103322153094),(990,138542827675701),(991,1085493419378909320),(998,56631425687559),(1003,9408924972110560551062),(1044,977380085454241844),(1096,56631359103055),(1097,1148536666665402575),(1098,463909248217432086),(1099,1148557008100057200),(1100,343035367357229161452750040975159885209676),(1101,302320201397945207938054571819512448750780407779491864),(1102,1139531666501050578),(1103,139102919524565),(1104,123710025089228),(1105,15101321420),(1106,9445881522748330311893),(1107,9408839395470833500310),(1108,1148536666665402521),(1109,69827377725500),(1110,10268893316),(1111,123709488226454),(1112,972894631594729605),(1113,23020680362687403644907082046554485668357289181224),(1114,343035201771743632173149425205085613891649),(1115,7969862735735947444360),(1116,60480052568134),(1117,9408979022452780179644),(1118,4649007398023202455628),(1119,1148553160883462366),(1120,1148557007965921461),(1121,9408979012007419617453),(1122,119307280056404),(1123,119307280056406),(1124,1148519072331612310),(1125,1049444273005002792),(1126,977386682524008512),(1127,833250047998476328),(1128,833201119059836952),(1129,9076843046387410722982),(1130,1040450275608510614),(1131,69827377872990),(1132,1108009217821393049),(1133,833265441161150488),(1134,9003024536647971258573),(1137,9445881522748867313852),(1138,990910679573217461),(1139,122060287959175),(1140,977381184965869622),(1141,9408979022453115945148),(1142,837769048171552933),(1143,135802304004277),(1144,106115288473640),(1145,120960776315085),(1149,5132068673494926788620288161873952),(1150,9445872508951536042172),(1151,833250047998459944),(1152,3320765255823988736044),(1153,1148550412171165868),(1154,9408979023553701093565),(1155,1098981675520925843),(1156,69824827482127),(1158,118210855846020),(1159,9335178524913699397813),(1160,9445872513898734166197),(1161,1153027619828400281),(1162,101167352062087),(1164,1085493419378417797),(1165,77380587606836832189685934),(1167,101715093667880),(1168,1044953874564694152),(1169,828762948495548566),(1171,56631627382820),(1173,1031448024155627655),(1174,1013428677844189334),(1175,77380587593335931865440464),(1176,950360688727212182),(1177,1139534415481462938),(1178,869294244153704584),(1179,77380587521269540660576461),(1182,1144045712428294318),(1183,572019281996038214),(1184,572019281996062790),(1185,9445818439364708212896),(1186,77380587593332631719485609),(1187,7084364945110549839896),(1188,1153061708850176222),(1189,100615582834820),(1190,563012082607030332),(1191,74357940935342691024781490),(1192,118757524684945),(1193,121508719468666),(1194,508942496047562769),(1195,1044961022799683748),(1196,33854018585810625662386222),(1197,47831507566599),(1198,405366852517249030),(1199,261234070107865094),(1200,623995533130310267332200071364),(1201,139100905971886),(1202,130300517498940),(1204,32989040255012),(1205,9408947495606255362220),(1206,67627213692964),(1207,69825498636358),(1208,76473561146694288360972484),(1209,140204713058519),(1210,75566866777478066511241399),(1211,454892702644117542),(1213,69827377856604),(1214,463926291520200745),(1215,8855464076159572877366),(1216,633898146676441616215547707565),(1217,140204578291884),(1218,562985691106377760),(1219,4685909891719534927897),(1220,563017031214440493),(1221,97311141625888),(1222,1148550411634352305),(1223,508960090515308561),(1224,114905475416096),(1225,563017029805154357),(1226,201764276387884),(1227,563017029805252677),(1228,9076626847213527859350),(1229,8523224525002107052182),(1230,106113677393944),(1231,1040433780048076967),(1232,563009333827764284),(1233,106115557138606),(1234,4169419059958408093734),(1235,1098979476296319149),(1236,12080291865),(1237,55617340021349719261298740),(1238,9335097462319832473764),(1239,105559626096665),(1240,1148555360443678939),(1241,122606351818844),(1242,127008023158934),(1243,1126003273486491802),(1244,1153061709319946478),(1245,508963389318750249),(1246,314473646348514927369418973228),(1247,30240126844950),(1249,1765480327457226798),(1250,8560320698775009263749),(1251,563017031214735452),(1252,68725651243059),(1253,75566940623001156706558099),(1254,8523260544995784310824),(1255,131945757810729),(1256,1148553160883421371),(1257,113260906021007),(1258,1013411082570825881),(1259,10134151238),(1260,292766963879641105),(1261,1013430876867526816),(1262,120960776314949),(1263,59380406312996),(1264,9445818464106941358256),(1265,1153027619828441233),(1266,8560329705973257527462),(1267,972870438983245974),(1268,572024230469492830),(1269,74357239914028594649227462),(1270,1040455223679320279),(1271,14905473675745324285998),(1272,1153061709118619873),(1273,60480052568102),(1274,1153054008711544977),(1275,9076694401758298259591),(1277,1144046262788087982),(1278,2576175538225075449395465706487852),(1279,8781695141208258961583),(1280,1108001519159402646),(1281,121508518387858),(1282,1139529467276443853),(1283,9445746396616225038496),(1284,9445872500154570481824),(1285,9445746394417134698656),(1286,563017031214735420),(1287,563012082606833700),(1288,118761551593565),(1290,8892371075659052998801),(1291,9335065932172424052917),(1292,1040432681274720431),(1293,131398552535110),(1294,131400163344478),(1295,109408319979558),(1296,1148519072331612326),(1297,9445872513900143747260),(1298,9076843046387410083975),(1299,572025879736934494),(1300,6936804533559278477380),(1301,1022420481855627428),(1302,124806919266468),(1303,9408852906269715513494),(1304,463926292258414633),(1305,1085473625753428145),(1306,1135012671898640556),(1307,1031425481885761669),(1308,9076874545743393079471),(1309,77380661434328480975610037),(1310,1153045214564393072),(1311,1040432681274744982),(1312,8560329700476370092167),(1313,9408852906269715611798),(1314,55617339886213690410459230),(1315,572019282331623472),(1316,1148555360443547759),(1317,563009333223759905),(1318,77378373727311667563593878),(1319,56631627399206),(1320,5132053810960900509428407213998160),(1321,1148519072331636886),(1322,1071978770998018193),(1323,1148550411634450625),(1324,959375034069352613),(1326,8855473062466562695209),(1327,8892371098751481725064),(1328,1153045212618490032),(1329,9261364533069216522436),(1330,1139534415280120018),(1331,9003096603039176081613),(1332,508929300297359377),(1333,139101174472878),(1334,8560329705973257527465),(1335,9076870068535266418886),(1336,8892371098751481217159),(1337,972891881875767367),(1338,9445881518900375175340),(1339,450409445995413573),(1340,4612194985114704920645),(1341,140200014946457),(1342,9445881516150925017260),(1343,9408924951217289207968),(1344,77380587570812985120686244),(1345,9445881518899099713708),(1346,9445872482560236757152),(1347,1148524020133961878),(1348,972894631594852533),(1349,1153027620096901265),(1350,116010826260630),(1351,5192923329040936262423042153939113),(1352,55617339886213690410459237),(1353,77380587633871627382128813),(1354,633901773896676373164203933900),(1355,1148555906575171765),(1358,8855473082259450224692),(1359,9002839869819446435973),(1360,1139511323186765957),(1361,98964435640381),(1362,8117540287061850898564),(1363,9408924972107674493094),(1365,454896551270432809),(1366,1098999269653364805),(1367,4612194980714644938793),(1368,213310893555781),(1369,563009333827960868),(1370,508960090381459488),(1371,3320765255824190062636),(1372,1080994217999302821),(1373,1080994217999442085),(1374,633901773785977887723682726069),(1375,3800290512154562715666),(1376,1153061709319946462),(1377,131407545245744),(1378,1148540514956067020),(1379,4575067281746565644332),(1380,1098981675722277045),(1381,106115355779217),(1382,218256749305879),(1383,563012082607079492),(1384,1108007568553975958),(1385,1837530776884428881),(1386,141304224292990),(1387,1153027620096835617),(1388,2361457992901419450412),(1389,37782916774043436552929324),(1390,563003285440167968),(1391,495452590638030889),(1392,1783461190257983532),(1393,567485442510143532),(1394,127008492937429),(1395,38386715538020300755419180),(1396,12885942327),(1397,77380587498732848476364868),(1398,999917878961037335),(1399,138553499295951),(1400,508942496047636512),(1402,3136207726600731697158),(1403,1004420927289540672),(1404,9445872508951535780027),(1405,37480722248671019093557292),(1406,7121280982050014674960),(1407,15089819488501457166344),(1408,15089819488502061203481),(1409,486444289656987689),(1410,633902378211985201893505482950),(1411,16980598910),(1412,1824027674583752780),(1413,175375997321260),(1414,118210453495989),(1416,68726725247027),(1417,1098984424568447157),(1418,53332421550148),(1419,572010485097603104),(1421,17047224375),(1422,140754603188439),(1423,9445872510600199241854),(1424,1783495277937418316),(1425,405366852517601329),(1426,9445872510600199241915),(1427,508960089911697440),(1428,572025879736918076),(1429,118207634522244),(1430,14429642884),(1431,572024229395554336),(1432,140204712845505),(1433,14967038156),(1434,1026918033095172228),(1435,1148536114828992693),(1436,563012082606932016),(1437,1157494381789184064),(1438,4575211414528975290444),(1439,132504104681649),(1440,463924642386993193),(1441,463926291654434857),(1442,56631627227183),(1443,139100905971776),(1444,14430036070),(1445,1842002486916079634),(1446,247725470047715335),(1447,119861197504711),(1448,1148557009710989505),(1449,1148557008100319425),(1450,9408979023553701462238),(1451,140202162692279),(1452,130299712094288),(1453,15090008677071349792814),(1454,378344154771636230),(1455,1107991623487627414),(1456,68725181653069),(1457,1130537659238097060),(1458,139102986625237),(1459,1787959291991605273),(1460,9445872497403912167588),(1462,9335151500565344125054),(1463,68725986992196),(1464,9445872497404247711908),(1465,567488741313462316),(1466,4612194980717128228900),(1467,567488741514788908),(1468,118211795656837),(1469,68726725247067),(1471,972895730905170070),(1472,562985690770808864),(1473,1040453574210543766),(1474,68725651243067),(1475,247606143699950350403966746630),(1476,1148555359906676951),(1477,1004420926618452022),(1478,9408979022453853921468),(1479,1044953874766020741),(1480,972890232742617221),(1481,73751559392992931148497048),(1482,8523395679932774531204),(1483,4132476041012858945552),(1484,307042983687456031321362907180),(1485,1108003718115508390),(1486,1148557009375445207),(1487,1842020080041639942),(1489,9445881522748665798861),(1492,9445881521099734130863),(1493,9408924968810079289520),(1494,132503634845865),(1495,77077913394052658443714729),(1496,463924644199129120),(1497,33852284393686771224117264),(1498,67077122334770),(1499,1468220762757849127),(1500,1040453574210543826),(1501,21104030036373894519718715196072099895),(1502,46182978174982),(1503,56631627014151),(1505,200667583578181),(1506,4132561619851005173804),(1507,1108016365720871127),(1509,463901001544548359),(1511,255033179546539802133392465938),(1512,1992482575181888716818),(1513,1139542110049312935),(1514,56631426162767),(1515,12013486178),(1516,6641395388264651079732),(1517,7674638256168252850309),(1518,59380540940324),(1519,118209782366374),(1520,14942367147398458343440),(1522,626471413061253009550160543838),(1523,1148550409084174481),(1524,68725651284027),(1525,68726255394893),(1526,292766964148076561),(1527,96114288695359378257608758),(1528,106115557138556),(1529,1139544859096834229),(1530,139101174423733),(1531,9076626847213796319401),(1532,1148538315999994054),(1533,1315111018065887269),(1534,1153061708514517214),(1535,55531914567757),(1536,178126521507909),(1537,123707407655065),(1538,1148550411634622679),(1539,1135029716073300092),(1541,77380661380308928101482672),(1542,59380540940356),(1543,631423777164367615204283351078),(1544,563017030878896181),(1545,1013431426489106636),(1546,33853944789819433645621292),(1547,55531578957860),(1548,243207575561191430),(1549,37480131907818066909798406),(1550,101167352037399),(1551,1153045214162182304),(1552,1013430323420283030),(1553,1035950524204638342),(1554,84122438541444),(1555,7969862734087149789317),(1556,9335065917328413073568),(1557,1153061709319880887),(1558,76473782561672966145056988),(1559,1139534415280120004),(1560,9445872513900143747292),(1562,9445818439364842553504),(1563,1139543209829400736),(1564,77380144830940816776732848),(1565,74356907728502485467472007),(1566,74357129233564152391721113),(1567,10134208599),(1568,1148557009174192321),(1569,4612194980717127925777),(1570,508960090381090833),(1571,84122774061188),(1572,495452590638030895),(1573,972878685320454279),(1575,450401748809564166),(1576,68916630855267512113897604),(1577,121506840191070),(1578,959370087072440498),(1579,103912372674652),(1580,73753367372096930460377261),(1581,9003074085041173471396),(1582,12282159236),(1583,9076770979996407218326),(1584,8302025742196852195493),(1585,74357424237336549335089320),(1586,97314363261036),(1587,224855966556183),(1588,125908847091925),(1589,77380661294714143680905388),(1590,70125003331081981381017632),(1591,1031448024491663570),(1592,68010194880083211127767208),(1593,1035925232349929606),(1594,9445818463007429894320),(1596,563003285842878496),(1597,563000535318634528),(1599,47833453879321),(1600,75566940623003906559590578),(1601,65289853418943272866545817),(1602,66498779337639293068157062),(1603,1153061708514443439),(1604,9445881505701805949078),(1605,8302025742199402438809),(1606,9445818456959444811991),(1607,1405087158299679304490704158393970906173194246),(1608,9003042535651170205829),(1609,9076870068535266394319),(1610,1148545463832297679),(1611,1031427680908943513),(1612,9445881521099398504670),(1613,53880163885111),(1614,140202162692249),(1615,1085491219885859020),(1616,9408924968811622957209),(1617,8523368657784919343254),(1618,70126147096801536703266948),(1620,972883634733392008),(1622,125908578640082),(1623,140754603065569),(1624,140754603065551),(1625,140754603090127),(1626,1148557008569901229),(1627,1787984030600593445),(1628,70125593703468927250366550),(1629,1062977070777933988),(1630,4685909894469454929945),(1631,828755250437603473),(1632,1098997070630109389),(1633,9445881507353825247377),(1634,9076798002144061571207),(1635,1080994217999245484),(1636,9076770979996205637767),(1637,391843406298685448),(1638,139102651064525),(1639,9445872482560035258521),(1641,15101255815),(1642,125908578640019),(1643,9445881507354093682848),(1644,77380144848956864553558185),(1645,1031425481885761705),(1646,125908847100117),(1647,8302025743848535875744),(1648,1071984270166909094),(1649,77379554490087314971697305),(1650,508967236401635369),(1651,562985691106394148),(1652,127008022667411),(1653,604183655912805809705442287766),(1654,9445881516150992003248),(1655,2597141),(1656,8560329700476370673800),(1657,125908847075481),(1658,9076798003793396162710),(1659,1108005919353659542),(1660,9003074085041039106244),(1661,8892375602351109079176),(1663,9335137974922383720601),(1664,1148557009375502556),(1665,1148555359906676919),(1666,1148557009039925461),(1667,8523224525002509721750),(1668,959367887847833764),(1669,9076820502547864535190),(1670,1031425482020004004),(1671,7969822195093433688214),(1672,30829748465705265861550086),(1673,1148518522240155798),(1674,1098981675453817001),(1675,125906363785385),(1676,2398324455052490883078),(1677,1144046262788145329),(1678,1031430430090764457),(1679,1040432681274720422),(1681,9408911461862038323398),(1682,563017030409134125),(1683,1148550411634393254),(1684,4685878361574743662636),(1685,1040457421293019305),(1686,224855832567814),(1687,8744693534779314937998),(1688,15101280465),(1689,101167352037529),(1690,563017029805056045),(1691,959367887042379929),(1692,828750302635278481),(1694,2028456379463456450028061749190674),(1695,563000534513369133),(1696,563000534983090213),(1697,47832447205383),(1698,1468229559052197894),(1699,72846562344937562689806512),(1700,7859141737249454235781),(1701,959382181498790021),(1702,9408965512754616786966),(1703,1098994319904645284),(1705,15369691349),(1706,140204713058535),(1708,869296445055221784),(1709,76473782561602588071436305),(1710,140754602025055),(1711,77078097870495646521802902),(1712,9445746381770670342297),(1713,572025879535558743),(1714,901258132033129809412350246956),(1716,869298094524989593),(1718,2140065535520911015942),(1719,423386198426525721),(1720,1099004217925476562),(1721,125908847075538),(1722,9076843046387410346119),(1723,73753035317191154398240964),(1725,828755250907390102),(1726,1153027619828400189),(1727,279803768650400343713531371526),(1728,1130537661654278340),(1729,572010485164728352),(1730,69825565777970),(1731,37480131907821365780660300),(1732,9445818456959310536864),(1733,572010484829134927),(1734,828762947890954327),(1735,6789226069124912521303),(1736,1080994217999302833),(1737,436884902009765913),(1738,1040449725516685462),(1739,1153061708849987707),(1740,125908376821907),(1741,68726255427661),(1742,9445818439364641202336),(1743,563012080190726176),(1744,1837521980522930254),(1745,968379483134885942),(1748,463926290647785513),(1749,1031423831544316038),(1750,508966136890007593),(1751,9408979023553500029150),(1752,463901001544704022),(1753,1153060606586691772),(1754,47833453633555),(1755,98530332310453589293457414),(1756,1153061709319749815),(1757,9445872508950931742893),(1758,139103322218702),(1759,9445818456959444811989),(1761,51682885181459),(1762,31133160660864922755940358),(1763,572025878461669447),(1764,4649011904371877331020),(1765,121502545084448),(1766,9003002017000365547717),(1767,1098999269653364935),(1768,68725584339012),(1769,15053106169081701711948),(1770,37782621594620758000287750),(1771,30239120080915),(1772,47832447107091),(1773,68727664713805),(1774,13503584176538181550119),(1775,28588913082374),(1776,815244452025278614),(1777,8301904128514842689648),(1778,1747451634491162661),(1779,51682885427225),(1780,8302007716804031619208),(1781,8301994206005149507720),(1782,140202699505868),(1783,17114587340),(1784,47832447221783),(1785,9408965512754148130991),(1786,828750302635163783),(1787,62127776063527),(1788,4612194984565687156772),(1790,307043285955912527111399260236),(1791,563017029805154349),(1792,292766964148019217),(1793,999917878961823879),(1794,279804977871408416812245041188),(1795,69826371084375),(1797,38386900045993434027507756),(1798,140204712927415),(1799,124809335447748),(1800,53332622811168),(1801,3763342978612457521158),(1803,9076870067985376010409),(1805,8892402627796626940069),(1806,108096287735357446),(1807,180153881773285382),(1808,17531416839961858464342022),(1810,15053115173532311601228),(1811,495452587550883862),(1812,495452587550908438),(1813,8560118009301034123397),(1814,14227513369),(1815,1107986125795041430),(1816,3542193746401240399948),(1817,1153051809688166560),(1818,572024230469533775),(1819,105565801316527),(1820,454899300049502253),(1821,28588913123334),(1822,1783478785128718412),(1823,8449433044008532385925),(1824,120960574496901),(1825,7859137233649826865285),(1826,990909030104334517),(1828,972894630655205555),(1829,3763541157889266212870),(1830,74356870835014338048475289),(1831,463901001410486280),(1832,508960090381033489),(1833,436899746758729745),(1834,309519165997544756920166334510),(1835,216195324652494865),(1836,8301994206005149507717),(1837,1153061709118554343),(1838,122056999174279),(1839,459410047710150662),(1840,77380661294669605875671081),(1841,51682885427219),(1842,47833453879348),(1843,16782821947026167265237107175562993670),(1844,100616656699545),(1845,55531914371117),(1846,4685909896117983789062),(1847,56630687752199),(1848,15053115190025522962517),(1849,161082346160172),(1850,2140056525022651809829),(1851,68726725238869),(1852,999917878962077849),(1853,3136189716049170718726),(1854,38085295888475773427105836),(1855,4612194981816908029993),(1856,69827377856572),(1857,34156176249234388490338350),(1858,972895729361354905),(1859,1013428677844074649),(1860,255033179546553315131432206361),(1861,563003286044237904),(1862,3320765255823653019654),(1863,68723436593188),(1864,572024229798355023),(1865,1824014480712065042),(1866,454899299512557576),(1868,463926292795170823),(1869,3763563682484472832006),(1870,51682885640271),(1871,67076786413587),(1872,563017030879060045),(1873,3542193746401240424526),(1874,8302034753247350358161),(1875,17531453733450005950554130),(1876,68726725271643),(1877,51682885247001),(1878,15053106176229332729888),(1879,68726724976693),(1880,4021845109568224796722),(1881,13429788191944442781740),(1882,1107986125795172502),(1883,27203708975711765798461486),(1884,145689183371308),(1885,391843405828792327),(1886,30829748429675369062522886),(1888,563017031214809165),(1889,563012083211083856),(1890,123315045795677840750624845),(1891,14610258207224705490976),(1892,222109872169004),(1893,56631627538439),(1895,91816603738182),(1898,67627347927078),(1899,572019281996005414),(1900,4575080794195117850668),(1902,309514329703916443748513726508),(1903,240189082819664412155060797484),(1904,15052980065543490486348),(1905,1787976884513071122),(1906,6913015855),(1907,77078319285472674971312320),(1908,508950742452011053),(1909,319781964573900807),(1910,12027736546106338050089),(1911,62128782958640),(1912,51682885402648),(1915,1842020080041517074),(1916,1148557009711014110),(1917,436899746759057433),(1918,3689763192641973010438),(1919,56630687481863),(1920,1842028878282039314),(1922,15052993576342238380108),(1926,10773348927599169290248),(1927,17115859130049288206691146244051623954),(1928,801732003204415542),(1930,53882311630898),(1931,69827377684559),(1932,4706088545150464891001834642219144),(1933,596757224529252276527007203464),(1934,1567320846489067599),(1935,26391433519140),(1937,122106156919084357356306482),(1939,1148550412104376542),(1941,139104396042366),(1942,58035117810536893215408182),(1943,1040437629077069974),(1954,106115019800630),(1955,76169447894176891979923510),(1957,675609217633534004),(1958,1819524072808521769),(1959,549495784153169959),(1961,123707407409302),(1964,1153061709319823535),(1965,92369177993301),(1966,4058770141607484596265),(1969,807175292440344976820114178054),(1970,9445872508951535943856),(1972,14646958002100945174534),(1973,88255274414896243519332390),(1974,68726725025851),(1975,1035923583082487951),(1976,869295344537772182),(1979,2089311044680134223620899460161575),(1982,99516071002166),(1985,74357498236005667501957255),(1989,1139548710609101009),(1991,1837538475210555468),(1992,3468379745757845430296),(1993,1139534415615606988),(1998,314454301432251563378183651334),(2000,1085491219885859022),(2001,7969862735186661417110),(2003,66497561474192870334038068),(2004,1783494178157273166),(2011,123314603001751481291939888),(2012,29688424751110),(2014,4169450606048332800039),(2020,77380661434357071298150596),(2021,9408979020804116955332),(2022,77078319244922132490059878),(2023,77380587516765934992490550),(2029,1148557008100139191),(2030,1157564200911634496),(2031,77380661434346623453364278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d46358949134d 0x8445a88b304d6 0xc0318439096e 0x202a45ac27705b2) (w 0x1d947be87550452 0x10e425c84bd0042 0x22d4072827700c6 0x211410d883e8eab)) (q (w 0x10e41de8a4a916b 0x5442b5858291bf 0x13fc46f85839102 0xd3c3aa8351076a) (w 0x9dc16c80630872 0x1d562ff828085b3 0x15cc2bd8667028a 0x21143cf884305de))) (q (q (w 0x323a3c4c789104a 0xa6c72f83150622 0x1f6465f80af08a2 0x294284825f0f3a) (w 0x1e641de879f0f56 0xefc3c384ff023e 0x10e416c8737097a 0x1fca3c3c02100c6)) (q (w 0x1e662f5877f1326 0xed46ed8efb0fe5 0xa940c087990756 0x10e4348861b0c7a) (w 0x1cdc3c386690c6a 0x12f425b802105b2 0xc03184390972 0x13fc46f87f285b3)))) (q (q (q (w 0x1eb445983b51df6 0x18c21c802104ee 0x197c2e987888cd3 0xeac3b288990e06) (w 0x12e425e80211c7a 0x19a41df80e50872 0xccc110465f80c6 0x3c62110c2931f6e)) (q (w 0x95421185f90b6e 0x1642b582211116 0x1eac3ce87d91102 0x13fc3cf8117023e) (w 0x197c1a883b5077a 0x11243348737077e 0xd3c25c84bd0042 0xb6400180630872))) (q (q (w 0xacc1588f5a80b3 0x1fcc4c987e084ab 0x17ac1da83aa877f 0x226a32fc4391df6) (w 0x19a625c84bd0eca 0x19a41a8821b1105 0x10e41a782770f5a 0x86e44787f51046)) (q (w 0x20d414982970f39 0x16444788470436 0x12e432f84390042 0x203202cc063097a) (w 0x86e02c825505b2 0x1db465f811f0fb5 0x1fd44478835019a 0x12f425c865f05b2))))) (q (q (q (q (w 0x10e410d873700b2 0x365a14bc02100c6 0x1fd41df80030c6a 0x12f425c865f096e) (w 0xe10d805900c6 0x20d43b283bd0f39 0xae416c8297111e 0x16410d87370006)) (q (w 0x8425e84b90872 0x37c43fd400380c6 0x9dc6e483db08a2 0x29f442040598006) (w 0x25fc16781c30d3e 0x9dc41e87e3116a 0x5240a88439069e 0x3d6c33382e5050a))) (q (q (w 0x3aec18a85ae8437 0xcbc076429797d2 0x28c14bc29705b3 0x199c10d8df10fba) (w 0xc03184b71d52 0x16423f83a904ee 0xcd4735871c80b3 0x9944458233062a)) (q (w 0x10c1ce86030ada 0x397c3648d310a22 0x3aec35b86c3189e 0x2e41a780ed006e) (w 0x178a10dcc7f06d2 0x994102822b0aee 0x1dec30186bd0812 0x222c78085111d96)))) (q (q (q (w 0xe74155856d110e 0xda41a78d3100ba 0x86c08c87d918fe 0x8421c88790146) (w 0x16602c880a8557 0x22d416780831085 0xd3c0108811107a 0x3d4c40c46698872)) (q (w 0xf6c73247378042 0x1b023c3c2770edb 0x2a43708789862a 0x14fc38f876a8f33) (w 0x376430183150a36 0x11443cc876b812a 0x11fc7548dff1be2 0x19a43c387ab9b92))) (q (q (w 0x9dc001806317d2 0x2752334c0e50872 0x208443c87878256 0xc01080590cd2) (w 0x237c3c5822880b3 0x8a61d383a5098e 0xd441a788b50b06 0x8a440845838872)) (q (w 0x1bb22c1c5831042 0x1eb66e4847f052e 0x28c63f80b907b6 0x223c42386690fea) (w 0x18c010858300b2 0xa5c3cc40598006 0x37fc6f884510ed6 0x372423f8ea90dda)))))) (q (q (q (q (q (w 0x9dc00187fb0eda 0xa5e0318be90872 0x14ca2c1c76d0f55 0x15ac172828d0c3e) (w 0x19ac40881510c5a 0xd441de8229107e 0xc0318021052e 0xe7214bc439069e)) (q (w 0x1f642b58d3100ba 0x86c15581191102 0x18c6e4847908fe 0xc43c8439069e) (w 0x31fc1ed83690146 0x8441082bf0fe6 0x86e14b884500b2 0x1454443836f0aad))) (q (q (w 0x544316856b0a66 0x86c1d383511102 0xafc3f980a318fe 0x16414b8821108a) (w 0x18c0108439069e 0x157c42040598006 0xf6c1f085310a86 0x4e42908dc9107e)) (q (w 0x1bb42ff85fd0502 0x1e7c17785710cce 0xc0108811104a 0x18c02c8439069e) (w 0xa042908b868437 0x97c3ce82ef1a7e 0xa5e21c80a50a12 0x1db405180b90f59)))) (q (q (q (w 0x160a155c0630fc2 0x86c14b82ab01ca 0x2fa421c80030042 0x1e7a10dc06300b2) (w 0xc10d83bd0452 0x16603180590872 0x5d210dc47513cd 0xa6c18a82298a7e)) (q (w 0xbb438e42978896 0x16440542ab85ce 0xa140fa8c7480b3 0x1a7c63581490492) (w 0x1fb416787f10ada 0x345c13587eb0fea 0xf8c464888888f3 0x319c683875706aa))) (q (q (w 0x37241ed8451015e 0x95413584390006 0x177443f43e380b2 0x31ac34b869f0b3a) (w 0x18d417282850292 0x220c439866b0c7a 0xd441da83bd1bb6 0x3d6c68b847907c6)) (q (w 0x9ac21c8003096e 0x208a0a4c05904aa 0x16401083e394f6 0x200c04188088aaf) (w 0xb3c0a485570006 0x220a167c05904aa 0x155c68b82cf14f6 0xb620a4c14900b2))))) (q (q (q (q (w 0x35b405b8451003a 0x10e45f4851b0c06 0xb3e051866704ee 0x232216cc0d70011) (w 0x53c167888318ba 0xa141488f5b08f2 0x199c17282890c5a 0x3aa47be826b04aa)) (q (w 0xc25b814908fe 0x52603180590522 0xb3e3f580a71055 0x17fc3ce82ef1d61) (w 0xab223cc3bf0fc2 0x20c44178181154e 0x114476188b9015e 0x37241ed83d707c2))) (q (q (w 0xc1a88479014e 0x18d47ad80630872 0x11e602c8149080e 0x150c298855f0fdd) (w 0xa041ed83e10272 0x1e741778dc90ae2 0x1f843f685ff0bfa 0x10e41a78003077e)) (q (w 0x11e47ad814900c6 0x114405b8c4e8aaf 0x155c0518dc907b6 0x155e23c84390006) (w 0x1dfc2c1c78f0da5 0x160a334c3691a56 0x20b4334845118ce 0x155c1de879d0fc2)))) (q (q (q (w 0x10e402c800308f2 0x11e67ad814900c6 0x70c20f8baf105d 0xa4425b834b1062) (w 0xb3c2038f5b00b2 0x15c41d383a90006 0x11fc1df80a71d52 0x70e0a4806308f2)) (q (w 0xda4695877f1ba5 0x319c6e9434b905a 0x29c0e1834b08a2 0xea41d3847f077e) (w 0x18c02c8f5b08f2 0x1d5433341c38292 0xbbc1dfc5210697 0x11e640784078f3a))) (q (q (w 0x20c4188aa31299 0x11e415c84071056 0x14c42ae881c8107 0xf6c1f081390a86) (w 0x17fc2fe8dc90502 0x15c41de86670dda 0x203c40d879d05de 0x5240e18083069e)) (q (w 0x18c00180590872 0x1dbc41a44078042 0xae40318149096e 0x101e02c81c3080e) (w 0x34fc14086dd0289 0xbbc1de86670bfe 0x70c04184070f3a 0x18c01084390292))))))) (q (q (q (q (q (q (w 0xe40580590006 0x16625e84b90cbd 0x8ac70084090bc5 0x9941028e6b0aee) (w 0x3b2c3bd86030d7a 0x27c2041cf010a22 0x1f0a0a4c8070c62 0x81402e8e6b1c02)) (q (w 0x2024132856d1e36 0x3b2c04186030d7a 0x200c34d81490a22 0xda41ed8dc908fe) (w 0x10d432687fb18fe 0x28c7ad80030892 0x16421c8351069e 0x20e40680630fba))) (q (q (w 0x36ba0e1c1190f85 0x1774299859d0c22 0x2014404856b02a2 0x37241da83bd1006) (w 0x10e41a78629096e 0x3c040a444078006 0x200c34d8f050293 0x201223cc64d074e)) (q (w 0x11e420386991f92 0x28c02c8003096e 0x101e0318439069e 0x1fec20383db18fd) (w 0x3d6c04187dd101a 0x18d40f08d148107 0x18a43fa81e18c9a 0x101e12a826b1eb6)))) (q (q (q (w 0x200c406869b18d5 0x9542038059134e 0x18c25b808304d6 0x3c8a02cc0030c52) (w 0x25422882970622 0x20e0548df10002 0xc13b86590042 0x1b9425c84bd0eca)) (q (w 0x10e41a88e3d0e1a 0x1fec02c80e500c6 0x20242d68726852f 0x13fc08f83310bc6) (w 0xd3c53b83b5077a 0x37c42288369057e 0x13dc3fd843904ee 0x18c25e84b9052e))) (q (q (w 0x11d4091429780b2 0x8441188190d36 0xa5c02c8003096e 0xafc3c388028247) (w 0x14640918297080f 0x1854560412380b2 0x11e60a886290516 0x18c434982130225)) (q (w 0x19c429a45579506 0x54464b8479145a 0x21ca23cc2bf0c52 0x11e615f84790f0e) (w 0x544516856b0a65 0x13dc15f84791106 0x10e41a78629096e 0x16400182970246))))) (q (q (q (q (w 0xf8c0bc8e688247 0x18a4010828912c6 0x164091825504d6 0x48e10780598006) (w 0x20a14bc6311be5 0xeac372870d0526 0x12e425e8e3d0eca 0x1964010835107c7)) (q (w 0x48c07284390006 0xd463fd880500c6 0x13fc1108fcb1011 0x14643fc83e3076a) (w 0x12f425c87fb06a2 0xc32c84b70042 0x18c02c8439069e 0x1c62110c12301ca))) (q (q (w 0x87c115851b07be 0xf5c1f08eef0bba 0xb9c176820486a3 0x11fc301851f0502) (w 0xd4612f83511b92 0x307c2838a091f25 0x1a6c23a812b07c7 0x28f223cc4b71056)) (q (w 0x200c369869b06a2 0x2943c786bd100a 0x12dc23c82930a12 0x18c02c84390006) (w 0x18e3fd82210246 0x1fe2091cc890aad 0x4ac401435180b2 0x1e3c3698c4e88f3)))) (q (q (q (w 0xd441498509014a 0x8843fd80630a32 0x225a031c80d0872 0x49c3e14221896e) (w 0x45c27f840506a3 0x247c36787f688ff 0x88423f8291096e 0x1b3a110c021041e)) (q (w 0x8440c82b908f2 0x8841078e0d096e 0x203403180590006 0x3b475d8c1a8007) (w 0x21143f980598172 0x20dc02c87e480c7 0x1642f587dc80b3 0x11ec24680631182))) (q (q (w 0x368424a84ef092e 0x1ff202cc003097a 0x20c3fd40639182 0x164072880b00c6) (w 0x1d9424b848d0042 0x1bac389849508f6 0x16625e80031b42 0x20e34c86f30125)) (q (w 0x202c314826b03c1 0xc24b84b71eb6 0x1641488f7d04aa 0x1fec63f87dc80b3) (w 0x126c23d8dc907b6 0x522049c80b0006 0xf6c263878f0146 0x1f744018c7f0d36)))))) (q (q (q (q (q (w 0x1fec326800308f6 0x202a049c0590126 0x101c3fb406380c6 0x24e04980590042) (w 0x200a0a4cde11031 0xf6c4eb41e180b2 0x9ac23d8dc91192 0x164001849b04aa)) (q (w 0x28ec47540598126 0x95440586290d36 0x17c23a80f68443 0x78402c8220880f) (w 0x1660498003091a 0x11ec24b849b1b91 0x24e63f83db0006 0x1fe20f0c9a90fc1))) (q (q (w 0xe4076405980b2 0xc24b88028443 0x160e36f80588aaf 0x12f46d082930ff5) (w 0x222d6c00300b2 0x197e41088550e96 0x37f2334c6e70ff9 0x6042ce880713e6)) (q (w 0xa8c34b880902c2 0x19346dc80cd0d32 0x18d43fb880b123e 0x12546d082930b5a) (w 0x12dc01084bd09da 0x155c02c800308f6 0xebc08a45ad8b06 0x60413982130b9a)))) (q (q (q (w 0x232434b81c70392 0x33428e86990546 0xae431a864d1f9e 0x20642c184b7107a) (w 0x155c2d688790042 0x131c696878e822b 0xa4c3c143af88f6 0xebe28483af1e3a)) (q (w 0xc2ab85ad022a 0x4d43fe411580b2 0x4ac25b86ce898f 0x8448f87f70ff6) (w 0x155e706880a8a3b 0x14762c1851d0229 0xf6c22880af0435 0x126c275847b1b92))) (q (q (w 0x147404987dd098e 0x131e27b81150006 0x24e28e80930fb9 0x160e14882c30e6d) (w 0x7660ec81d10101 0x24c23c821b0b05 0xf6c1958451015e 0x11ec24d8dc9098e)) (q (w 0x45427582770006 0x180a049c0590a3a 0x24c1d742298452 0x147408a84eb0006) (w 0x20da001c80d00b2 0x306202cc2550576 0x113427c80231d56 0x18a049c44f0122))))) (q (q (q (q (w 0x24c3fc8497091a 0x209415a882680c7 0xf546d0405980b2 0x1f7408e85eb09fa) (w 0xc0498063089a 0x379c3ee40638dbe 0x18e00180630127 0x2bc27c81171af5)) (q (w 0x202a08ac2c1089e 0x13dc08a84970dce 0x17da08ac00300c6 0xbfc4b18bad0b7e) (w 0x163433a8677078e 0x1ff21d7c6290c9a 0x8ac0f14115822a 0x1c6417685770282))) (q (q (w 0x144403086030c92 0x97c36a840b062a 0x313c3bd8e5f0756 0xed41ea8f910d7a) (w 0x3bc408f80911a5a 0x8c27c84f50872 0xd2030c44f089a 0x20a039c17b00e6)) (q (w 0x5ee34c83af1bde 0x20246ad83511bc1 0x1fdc3fc862902f6 0x2bc010880b0c9a) (w 0x18424b848d089e 0xc03180e5022a 0xebe19885e083c7 0x45403084971015)))) (q (q (q (w 0x131e03180e50006 0x19ea28ec11f131d 0x3e440f141ed83da 0x160e03180e50006) (w 0x201c6aa83af1011 0x3b1c44883d507ba 0x2ec69686bd1b42 0x1840f184c70b06)) (q (w 0x454227844d0046 0x186001806301ca 0x113c0578a530ff5 0x17f46ed40638006) (w 0xdac4f985451baa 0x60434b882f0b3a 0x186c26d82a302c2 0x2cc5ec89ab089a))) (q (q (w 0x18d422780af016e 0x18c3f0882b104a 0x18e7ad80610006 0x1fe408ac2550ff5) (w 0x18e001809300c6 0x78e27b80af080d 0x200c0f182bf0fed 0x1fe40f1c44f0042)) (q (w 0x18e001806100c6 0xebe057812b0435 0x1844014407889e 0x18e36f8062898f) (w 0x113401180a71cf5 0x86c3fb4583889e 0x17ae18a85b48b5b 0x2bc01084790b59)))))))) (q (q (q (q (q (q (q (w 0x131c0318003089e 0x1782001c80d00c2 0x9ac68340618b46 0x5d6100817480c7) (w 0xf541d544c79bb2 0x13f458b8e1118ce 0x3bc22d6c4bf01ce 0x12fc22785ad097e)) (q (w 0x28a2324c00312de 0x28344e382e5086e 0x144c3f687f10ae6 0x19c63f587e31a2e) (w 0x347a367c56514d9 0x1fec13588070302 0x19c40518e711e02 0xc32484f70c7e))) (q (q (w 0x336c40246718ffa 0x350c12e86011776 0x13dc3ee80a30d8a 0x376c26286711ce2) (w 0x19c63fc80030c7e 0xa3429782e512c9 0x213c31681510a2a 0x97430085651776)) (q (w 0x1b147808d4310a2 0x8446d82bb0146 0x39c431f8ddb098a 0x19c402c87f90006) (w 0x30a4405405989ee 0x19c63fe865b1006 0x19b2369c1311079 0x1fac3f9866d8d52)))) (q (q (q (w 0x20f45fa88788dab 0xa9c06b865e8dbb 0x53c614884504d6 0x197a375c28511de) (w 0xa9406b8605153e 0x21140bc826b1e8e 0x197e37583031346 0x16632480590ce1)) (q (w 0x258c0bc8c5d0545 0x19c63148aa11a2a 0x8a202cc059041d 0x8a614d8687063a) (w 0x1640f082bb0ff9 0x3ea45f7405989ee 0x8c04886bd0e86 0x18fc34583dd089e))) (q (q (w 0x7860498003089a 0x1b7415d865b0cbd 0x267436a465f8042 0x19240f0865f1bce) (w 0x16627b82bb00b2 0x258a0f0c1611dad 0x1643fe46499246 0x3341534059841e)) (q (w 0x378a32fc26b11de 0x199440188050ae6 0x4a468b865f05ca 0x52232fc63f097e) (w 0x22b449a4149915a 0xa140a78d69035a 0x20242bd8d288dab 0xb9433288030a26))))) (q (q (q (q (w 0x130c31f8ddb0daa 0x12fc32f87fb098a 0x19b440545138006 0x84142814f0292) (w 0x144c00184bf0252 0x23fc27b851317e2 0x37d20a4c02100b2 0x5243fe45138092)) (q (w 0x4a402c41498ff2 0x113c0578d7a8cbf 0x8447f81490cbe 0x1663fe84f700b2) (w 0x1b120a4c3170005 0x254397465f8146 0x2fa44bd851b0c06 0x1d9431f843714ee))) (q (q (w 0x1b3e36788068cdb 0x3c04004814f145a 0x13dc1b487dd0146 0x35c00184511ce2) (w 0x1fec12a87fb01ba 0x149c5fd85228dab 0x1b763f687ef0a22 0x1b7432f836f100d)) (q (w 0x131426180210cda 0x39c4384863f1bb6 0x18c68b800300b2 0x1b5422884f704aa) (w 0x19c43f9466d8ff6 0x1b56550880a8ce3 0x35c36ec063100d 0x197c78080170012)))) (q (q (q (w 0x1b3a36ac6d50146 0xeac5ff850f0a22 0x130c33888050daa 0x9541b48003098a) (w 0x19b43fd84f71a2e 0x1a2445c466d88a2 0x18c2258805100e 0x2bc3fd82551a2e)) (q (w 0x52400184f70cda 0x275441e466d80b2 0x1b540668de08dab 0xafc00184bf08f2) (w 0x1640a484f70cda 0x1bc47d485ae8cdb 0xc4c31f80bf0632 0xc227844d0046))) (q (q (w 0x78e33681e2817f 0x35ec08b8f691d8d 0x8c057809103c6 0x394336844f089a) (w 0xeaa0f1c4f7057e 0x376c05f849318ce 0x113c04884390c7e 0x113446b83dd0006)) (q (w 0x1cac29140bf8006 0x3c3c54885111ec6 0x35b4402876306d6 0x19c4031865f100e) (w 0x2bc18980211a2e 0x24421c844d0046 0x13dc3fd8255089e 0x19b405f800303c6)))))) (q (q (q (q (q (w 0x3614034406380b2 0x1b74402836b0a22 0x2bc7dc87fb1a2e 0x113421b81150046) (w 0x2446b68003089e 0x1134011831309ee 0x18c0018059089e 0x1fe402c81490cda)) (q (w 0x34ac4fd8e1680b3 0xae43c340638c72 0x2fe23c80f080d3 0x3b2208ac1db0501) (w 0x200a0f1c63f05c2 0x1fec00184bf00d2 0xf762d385de84ab 0x1fdc02c82550dbd))) (q (q (w 0x2944af42558042 0x9542c180588b5f 0x160e61b880884ab 0x15a42c3862514c5) (w 0x13641d8466d9862 0x1b561008b5a8ce3 0x1b7638a8741063d 0x57e715815f0369)) (q (w 0x1d84301853f06e5 0x8a414d87110d0e 0x9520dac4c50896 0xebc22842298292) (w 0x142412f8021036a 0x101c12a80590006 0x2fa1d7c0590dbe 0x2fe426805f0582)))) (q (q (q (w 0x114411487eb015e 0x8425f81b518fe 0x164001850904be 0x2020dac3af04aa) (w 0xa02040c1dd03a6 0x1c64090808103b2 0x242418e831b09fa 0x113412f8da107aa)) (q (w 0x2fc16740818df6 0x1adc36480450102 0x2bc05d82930d7a 0x6d46f38149089e) (w 0x142413b8021075e 0x8612a80590006 0x83c23c821b017d 0xeac2888d84808b))) (q (q (w 0xf541da8d4506aa 0x113c057804509ea 0x1d8c0da844d0292 0x8421c82930eae) (w 0xc284825f04ee 0xe27b825500b2 0x1132010c0b70d85 0xe6a022c44f0b5a)) (q (w 0x2b6202cc41706b6 0x2fe103808183be 0x3082090c5bb0aa1 0x17042fb41498202) (w 0x7663528c30836b 0xf720eec6bd1c79 0x1854145421b83fa 0xa1413688ec8453))))) (q (q (q (q (w 0x5bc2a242558512 0x15e472a416f8b46 0x178c1ec85de84db 0xb3e2e486968527) (w 0xebe2c483590a61 0xe2a1eac21f07b9 0xf761cf83a307ce 0x101e08982130d2d)) (q (w 0x13de30286110a65 0x222d6c11f0815 0x8240c746eb93ee 0x1bc60de81b9031f) (w 0x124e24d84931201 0x2dda24dc2e50685 0x1bee14d86f38402 0x1432393c11912a9))) (q (q (w 0x10642fd472b883a 0xdc1b4839c8e5f 0xaa606382a88e6f 0xd1a3a5c65b068d) (w 0xdbc6e2476b822e 0x1dbe0b8895e8edb 0x1c123bdce730289 0x4840e647058622)) (q (w 0x18e4156861f04e2 0x7647c58a8e8243 0x1dfe02e8f1883b3 0x6823c1c0b71dfd) (w 0x15c43da4787842e 0x2bc522478f8cf6 0x17143474799889e 0x1e7e326880714d6)))) (q (q (q (w 0x193434783f51581 0x1eb608d86be8f57 0x92c328833f1235 0x92e1a48acb0482) (w 0x307a19fc6d307c5 0x228419f43e38da6 0x844151433f87c6 0x1b4e094834687c7)) (q (w 0x14ca078c04b01e1 0x31023f5c36102b2 0x1a9c40448198b8a 0x4a40668a4c9037) (w 0x20b62c3883e9057 0x29aa44bc3790aa5 0x107c7b248199032 0xad40bc815e9133))) (q (q (w 0x226e57c8b3e82bf 0x732450c35912e1 0x1dd433d88b38b1e 0x22d633c86170ca2) (w 0x10246dc5b91925 0x156c62d48df823e 0x23b62e689b891c3 0x13f247ac4d90a05)) (q (w 0x33407c48f787fe 0x23fe36182aa91f3 0xa02484cdef1b71 0xf4076490b9f3a) (w 0x141c50488a2922f 0xf261e48a949147 0x19d2476c7ab11d9 0x61415643c98792))))))) (q (q (q (q (q (q (w 0x16540f689ac923b 0x247e2e289fe83db 0xa020d4c5a10351 0x15407949258276) (w 0x247631c891c9253 0xb8c04e84890865 0x27b204ec27112ea 0x9ac72142e388d2)) (q (w 0x122631b8bc68867 0xeba49ac26b1c7d 0xaec36b43af8ace 0x1fae31687ea8daf) (w 0x1dd244cc6a51131 0x158446d47758c72 0x24e60ea8b9891b7 0x1e7a49dc6a11285))) (q (q (w 0x18bc6e7479f8d3a 0x1c6e30a871a9287 0x131a114c6050451 0xf5c74e44c78002) (w 0xcfe275833e9293 0x24ea4a6c01d189d 0x11ac743493b856a 0xcfe354833e92cb)) (q (w 0x259e26784a50a05 0x153a4b8c12b183d 0x194445943e787ce 0xe72459c6790cf6) (w 0x36441a6497986f6 0x186c156434d8cee 0x16f434949938c1e 0x154c1f685ce933b)))) (q (q (q (w 0x60c01a80730742 0x167c72f40358702 0x77c2ef40738b4a 0xb5616a88e287db) (w 0x1f722dac9950b69 0xdc1ce4995823a 0x13a416749a981da 0x13e02780f2859f)) (q (w 0x11212ac96304a9 0x259c1d84045897e 0x26ae46d83b092cf 0x20324d6c40d19bd) (w 0x187c15349b98d32 0xe0400449c18c22 0x155430f82ac93ab 0x25bc2278369015e))) (q (q (w 0x17ea4f3c4bf0c72 0x264619a82171322 0x73212ac62904a9 0x27b63148963164a) (w 0x11324f8c05f0fe1 0x113a4fbc7611a8a 0x27fe4fb89f9816e 0x30ba0bbc01b02ed)) (q (w 0xec2504c35d08de 0x22ea509c4a7095e 0x16ec2fc4a299032 0x158445a8a6b0672) (w 0x12ac31c841f1b12 0x90448d45bb8d52 0x158445a491b8692 0x2a4c45248b58c72))))) (q (q (q (q (w 0x25ba51dc6270c9a 0x12fc27e83fd1cbe 0xd2450a8a6a947b 0x28563e1880904ae) (w 0x2f92525c4bf089d 0x3062526c5710baa 0x38344064a5392b6 0xc3ff4a5b9006)) (q (w 0x1364037811294c7 0x14542ae8956951f 0x76c0e885e29523 0x36240858dbe9527) (w 0x2a6e31084409533 0x12344018cbd1019 0x2a861158ec8953f 0x2a8e28a81531389))) (q (q (w 0xcd2553c4ab0ffd 0x18646164aa19542 0x2b022c6c58d140a 0x2aa6318869b09b6) (w 0x3b2455081bf0555 0x2bca587c6c315e7 0xd258cc4bf13ee 0xd62b280dd009a)) (q (w 0xd74592c4210745 0x12fc6f34b5b88de 0xa6c012845296d7 0x6043fd4b7d817a) (w 0x2e8623784469733 0x12ac25b85191b7e 0x1fec71b8062974b 0xfc41d840638cf2)))) (q (q (q (w 0x267c1b185550aa2 0x1864328864f088a 0x157c28a86270c1e 0x14542af81ed00c6) (w 0x12ac3138681100a 0x18c0ec880480c7 0x11bc66e41d98956 0x7665d281d883db)) (q (w 0x183e536838f0889 0x1ae20ecc1d91005 0x185c30d863d143a 0x383c13886b8933f) (w 0xeb41e683090b9e 0x19d454a81f51c6e 0x189c340899f0cf2 0x12ac28c87fb0302))) (q (q (w 0x30fc090406380c6 0x1fec4cf86750b1e 0x12ac03185631732 0x18e0ec88030c4e) (w 0xec20ecca091741 0x624151436386c6 0x12ac3fd87bb1532 0x2c3a2c7c2cb03b2)) (q (w 0x1ae605080eb007a 0x1ffc031858f1005 0x27fc57940638006 0x1ff44d7880909fa) (w 0x279a2c7c539097e 0x158c3fd899f8302 0x29b6031858f143b 0xcd439480211495)))))) (q (q (q (q (q (w 0x2a7c18988b505ca 0x1fec3fb87fd135e 0x163c31384eb0d02 0x1ffc03180a114da) (w 0xd43dd40218006 0x1acc3fd868108de 0x24c201ac0210d02 0x5c0c48e5f13ae)) (q (w 0x1eec1d883d30a72 0x10fc53283570852 0x1acc55380a108de 0x5e16580030d02) (w 0x68409f8a09107d 0x210c408822f0d72 0x1a043598017106e 0x5e53180350042))) (q (q (w 0x8400b86a51005 0x12fc074844e802f 0x13ac50e86b2806b 0x73c76440638d02) (w 0x2bc05b87a50d86 0xd43fe89af01da 0x18c16587fb0142 0x200a00bc021002e)) (q (w 0x16ec401402183b2 0x1fec00b80210c4e 0x2dc0738a3c8043 0x14e44048a4b0142) (w 0x29aa0ecc02100c7 0x158445a89e7030a 0x46c50a458f8c4e 0x163c24684f9022e)))) (q (q (q (w 0x7642e984bf0ff6 0xc3ff80170042 0x8435488028043 0x1a9c03141d9802e) (w 0x1fe400b802103b2 0x8605b8916802f 0x1ffa031cae9002d 0x1aa4553850708de)) (q (w 0x114c08b84b71006 0x6c01280ed130e 0xa6c00181911c26 0x76618e825f0172) (w 0x163e09f813b1a79 0x97c17282810fee 0x13ac354874a8b77 0xb1c2dd8a4b1006))) (q (q (w 0x2e418e831b03b2 0x18c29c80a10522 0xcd200bc7f9002e 0x296c3fd40639e9a) (w 0x2034554880283b3 0x163e12f858e8b77 0x2a6a2ddc0170b75 0x344c30f86210c1e)) (q (w 0x2032307c1810aca 0x1fc36746b9802e 0x374004835f1c1e 0x14e430780af01ae) (w 0xf410088fe80ff 0xcd413f81a10336 0x202405087f7045e 0x384a307c9af0ffa))))) (q (q (q (q (w 0x3b414d83151d76 0x1fc3fd80b904be 0x1ff44d7860f0322 0x189c05085391452) (w 0x170c274869680ff 0x1fc25384af0762 0x1ae42dd86310c9a 0x16ee75d8e1e80ff)) (q (w 0x1fe001807f0ffd 0x1fe403f80171e55 0x183e16d830880ff 0x113a03fc07f0fb9) (w 0x1b8405546b98986 0x3ee452546cf8d6e 0x1e967dc844e8e97 0x113c22884bd06e5))) (q (q (w 0x387436480910eb2 0x66c0d0801b0082 0xec23accd5b045e 0xae40cb48b58766) (w 0x3cc0078008922f 0x11c4532842b185e 0x4ac23880f30096 0xfac1d8493180fe)) (q (w 0x390400443c5878a 0x24c425580c50196 0x2f45a6493180fe 0x144e1608512930f) (w 0x1eda498c9311005 0x227c7d049d785ca 0x11c4255850d07d2 0x2aaa1f4c12b0d4a)))) (q (q (q (w 0x277e09f889f93be 0x28563138aad0f6d 0x33fa50ec9dd0f6d 0xadc3694a3d8252) (w 0xdc46280fa8da7 0x292e12f8aaa918b 0x1d2a52dc1391521 0x8bc0d0819b0036)) (q (w 0x29b631a87aa8e97 0xd742b38cf91959 0xa3254cc6270b0e 0x184c30a8d4b02ba) (w 0x2a7e1318b5c9537 0x189c25384290879 0x2aa612f8db0954f 0x29ac1d884a71175))) (q (q (w 0x2bce31385bf0b7a 0x2bcc587cdef0d25 0x129c1d84af39746 0x19e40818308969b) (w 0x184c253848b1476 0x189c65986910762 0x2e663268ba31bde 0x2e9e13b8ba595e6)) (q (w 0x2eb62d98b9f0f61 0x1ed25d7c0b91551 0xaec1a24bbb955a 0x300427d4bc184a6) (w 0x2e7c2ce87570d26 0x5ac2918e6f15be 0xaec08b881f0a22 0x14642cb8abd1c66))))))))) (q (q (q (q (q (q (q (q (w 0x230424683030006 0x13ee31888850ae2 0x2e409181290fb9 0x207c0b58e27015e) (w 0x21fc65a81cd1a3a 0x16742e4888509f6 0x1eac42186930c62 0x12bc1d8890909d2)) (q (w 0xc0c4608b8d094e 0x13ee3138af31062 0x203255ec0b90f59 0x32cc1d84b9f89f6) (w 0x2f2620287d2978f 0x30c4336864f06c5 0x2a541e6843e86c7 0x19b63268627114a))) (q (q (w 0x10f25e6c34f0f69 0x2cfc0da4bd98c32 0x24220dac2fd14d6 0x16f461549099746) (w 0x13362668c9897c7 0xc0c3138aad15d5 0x31c2488c9110c32 0x2ab62558a650c42)) (q (w 0x122a459ca6b1165 0x11cc502460f8c1e 0x2bae2ce8cb0940b 0x19b625584710cd9) (w 0x171c0c383870ab1 0xb1c3b580ec830f 0x140a1c3c2910172 0x23d220bc46f082e)))) (q (q (q (w 0x36ec4f644138826 0x1dae6aa88068ab3 0x98c394895b0d85 0x23d609f8aab04c2) (w 0x37bc04184a7178d 0x20be5d1882f0107 0x12fc4f6ce630d9d 0x2e7a5e3c25f130e)) (q (w 0x2a125cfc8570ba6 0x244615e891118a6 0x2f960e382450015 0x3092134c12704d1) (w 0x2fbe22080f30856 0x13e45ae848d0f1d 0x20323c7c0031c22 0x15c444f4ba7974e))) (q (q (w 0x189c33c88a505ca 0x275a44fc64d027e 0x256c048878f16ba 0x4fc0018e11089e) (w 0x2e7c27d88268f1f 0x20a4ebc5d3174e 0x9dc5cf80839746 0xe1c42849d793ae)) (q (w 0x2f1c0728017006a 0x97c6d48aab05ca 0x2fba00bc2770006 0x1fea01ac4731c82) (w 0x360433a4387947a 0x27d43e14a3d8c4e 0x1f74509811b036a 0x28f424684f507f6))))) (q (q (q (q (w 0x25f45ee834f0ae2 0x9dc1c3807f100e 0x1ff425f878f027e 0x22b401a4017802e) (w 0x24443fc43879c82 0x5c3fe84bf0126 0x2fcc3fd49118fee 0x5c31387f912fb)) (q (w 0x314200bc9110fee 0x5c3fe49119c82 0x5e401880513ae 0x1fda4fac4290761) (w 0x1dae406876b1b52 0x204641189091021 0x1fea44fc89f1019 0x28f640689099b72))) (q (q (w 0x2e7e509880d09d2 0x1dae3b58811113e 0x20e4118083101d 0x5ac56f8a311759) (w 0xc546aa882f1d32 0xe1c3ee480f8ba6 0x20c407880c913f 0x20346598a128107)) (q (w 0x2f8c6f68db8901f 0x16745874ba7904a 0x2f740c989f3175b 0x15c419a8d55105e) (w 0x189c33c82e5114a 0x1f725f1cba30c9a 0x2e9c5f1811d1efa 0x20444068b9f1746)))) (q (q (q (w 0x20e00b876b0106 0xcd449c827d17b9 0x1dae19988f484fb 0x25dc0d0801b0f49) (w 0x1e3c08e876b1023 0xc5c25f87f7027e 0x14446b686028ed7 0x24743ee88070166)) (q (w 0x1fec2ac891104d6 0x113c01180af0ff2 0x362c6c3864512de 0x13f427c8e11091a) (w 0x12fc18980030cb2 0x1f722acc3170ed6 0x1e3e3fc87fb1222 0x1fe43fd82690fb9))) (q (q (w 0x156408e811f0f86 0x189c04183170ed6 0x391200bc805002e 0x5c401408386be) (w 0x30c430c8d70802f 0xc6c48545598c4e 0x1dae12f89871cc6 0x17da0dac1b51425)) (q (w 0x18f4345859d1136 0x12fc2c381b51446 0x2240f9800a836b 0x43616d810c83e7) (w 0x18f40e680c30d15 0x1ff2061ca2315f2 0x123427a83fb036a 0x5c4eb84bf0ab2)))))) (q (q (q (q (q (w 0xb6e4078558836b 0x1fec18480cd0219 0xb940f9876b049e 0x1bc5f280c304ee) (w 0x1fdc50987dd0f86 0x13e41fd8117023e 0xb6c25f8cbd09ea 0x12bc246832b0b0e)) (q (w 0x9140f940c38ab2 0x1f0c4b18077082a 0x45c08f87f91426 0x436257848d1b06) (w 0x1bc0aa8be50399 0x284c3e1828d082a 0x360c08b811f0ff2 0x4345118af90c36))) (q (q (w 0x123425780c305b6 0x5c31381b50ab2 0x277c40240179006 0x1fdc3fc857105ca) (w 0x6840bb819a8187 0x6d615b882a821b 0x220c4118a151069 0x93e502807e848b)) (q (w 0x207c1d889e9103a 0xb9450a880485b7 0xec41278a9c882b 0x12fc34582db082a) (w 0x186431e864f048a 0x189c06188a50cea 0x167c7ae40c385ca 0x2d1c0614245948e)))) (q (q (q (w 0x10543fc40c3802e 0xeb454a86190fee 0x5c0618b470c4e 0x2b2c038800a8187) (w 0x29ac2e4869280e3 0x9840fc8e04849f 0x4fc5558a6b0c02 0x93c4418835111a)) (q (w 0x3f7a16dc2e50762 0x209c42b8aab04be 0x12f425c82db109e 0xb6e17284b7097e) (w 0x2034127c4e9049d 0x39c52944158762 0x4fc5558263089e 0x1c453545598ed6))) (q (q (w 0x1f1c038c30505fa 0xbf61fd8831080a 0x156443f80711791 0x1ff420a83b105fa) (w 0x13e427a811707f6 0x2c3a038c2e505b6 0x2d1c03842db8b92 0x123425384af0fee)) (q (w 0x246a038c0170186 0x189c5dd40c38266 0xbf63138b6c8267 0x238c20ace330b2d) (w 0x13e440681170c4e 0x207609483488b93 0x20ae40e82c70689 0x238c7ed859703d6))))) (q (q (q (q (w 0x4b412548f5896e 0x23d444684050fb6 0xb1c0f5881c91eb 0x238c7ed834d0b2e) (w 0x13fc40681170c9a 0x189c2e484b711ea 0xb1e17e84af091a 0x1f7408d824b0f85)) (q (w 0x13e408b8a85057a 0x17262468627069b 0x7c45a886150519 0x12bc31388e30b2e) (w 0xbf416385c9096e 0x332c3f242c7901a 0x2240438127006e 0xfec20287cb00de))) (q (q (w 0xb1c3fe408789fe 0x1f4c061807e858f 0x21fc4f4898f10fa 0xbf633c863d097e) (w 0x263c03f80c30f8d 0xbf40998831153a 0x1a2c30c867b0ae2 0x189c33c863d097e)) (q (w 0x165c6d984448187 0x30c08b8e330267 0x189c33c86190cf6 0xbf6096891a8187) (w 0x2dc422281f114b1 0x186406184458c4e 0x1fdc313867b0cf2 0x30e00b8071058e)))) (q (q (q (w 0x68403d8bc715f9 0x1f1a2e4c217027e 0x207641884050496 0x172443f824b1791) (w 0x105433b8651103a 0xc1a48347056e 0x2022125c0e5022e 0x172603f88070b3e)) (q (w 0x19dc31e868b0496 0x13e427a8117082a 0x46c3e1424b897e 0xd3412544158fba) (w 0x189c061848d095e 0x1c416384bf0fee 0x1fda038c7fd002e 0x1c41728335139e))) (q (q (w 0x189c44f40c3802e 0x1c40618117023a 0x92e56f88068187 0x1eac34986310b3a) (w 0x201440684e9147a 0x30e0618a130fee 0x2a842ec8e070ec9 0x38446c58809066a)) (q (w 0x1f0a163c4bf09fa 0x189c3fd87dd04d2 0x20142ac87f8869b 0x47c3fb8317069a) (w 0x30c25f82c7023a 0x30e00b807105ca 0x189c27c848d163d 0x19463138b1e869b))))))) (q (q (q (q (q (q (w 0x2bec48082070bbd 0x238c5618692903b 0x8bc1a684b7101a 0xd363fb86271012) (w 0x165c03783fb1a5d 0xf3c3e18a131b5a 0x193447186790ae2 0x45c08f8809101a)) (q (w 0xd363fb8627069a 0x27dc56387110f29 0x25bc22780231632 0xcb440489e90b2f) (w 0x123433c863d062e 0xb1c18c84f909fa 0xc4c3fb86270cb2 0x1fea163c34d097e))) (q (q (w 0x3cc0668795862e 0x1f0c3ee847300b6 0xb1c08b811d023e 0x5c03880c3069a) (w 0x30e00b880880e3 0x2ebc0b58dd90d9d 0x1e7a163c25f130e 0x1fe21a6c7fd05a2)) (q (w 0xb1c1a6479f968e 0x29b46f642c78006 0xb1c32687fb0db6 0x20343cf88a50b26) (w 0x93e1278a12858f 0x1ff21a6c06f0221 0x1c4163880d049e 0x31941a4424f8fee)))) (q (q (q (w 0x1f14349812d0b3a 0x13fc27c8405096e 0x85c57585de858f 0x284c1638ad7113f) (w 0x238c45d8571091a 0x189c40f88131046 0x177c10b882a858f 0x9dc40fc6930b3a)) (q (w 0x20243fe84f9096e 0x193427c84b70db6 0x22140578db09057 0x18c4274812304be) (w 0xec453687ab1086 0x227c1a448f5822e 0x19e447185711426 0x227e08b86270c9a))) (q (q (w 0xb1c41588f50ffa 0x164c2ca8571002e 0x129c246807111c6 0x93c313864d0cf2) (w 0x5c27d88529057 0x2e471344fb9056 0x4b452e87c902d6 0x177c3ee82170692)) (q (w 0x1854318859d0cfe 0x1b6c40f8ac10d26 0x13e427f84b7080a 0x19e424688e30ae2) (w 0xb1c27d86270c9a 0x2e4a163c017049e 0x19430981591a96 0x12dc12c80871582))))) (q (q (q (q (w 0x29b441b84f905b6 0x165416388270762 0x129c24688e30b26 0x20ac313864d0cf2) (w 0x5c038824f09f6 0x93c44f84fa810f 0x324445642c7810e 0x37bc56081230c2a)) (q (w 0xb1c41389af0fba 0x164c4158087022e 0x5c31388e30b2a 0x21e406824f00e2) (w 0x48e239805b0745 0x2f6c2c9815b1501 0x904036812d03e6 0x27a416b831e849f))) (q (q (w 0x1fc4f48806858f 0x361c0da82d78c8a 0xc0c00186590ff6 0x384427c82e50ed6) (w 0xb6e25f84fd1b16 0xeac76b86d513d1 0x202416d8a6a89f7 0xfec12787c685b7)) (q (w 0x13e427e898f091a 0xb6c4188a6b06ba 0xc0c18287f7097e 0x6160c28d8e849f) (w 0x6d653581b50ff5 0x17f43e680e71f71 0x1fc403868b089e 0xc0c25f81b50b92)))) (q (q (q (w 0x1e7c17284bf0ed6 0x1c4043824f0fee 0x39220dac7fd002e 0x10f2127c67f08e6) (w 0x19e430c835d08e6 0xbf43ea42db8c4e 0x111403f42fd8c4e 0x18f44f482db05fa)) (q (w 0x123433d86790c32 0x189c06184f9131e 0x6d404384bf00e2 0x189c5ec867885b7) (w 0xe6c1b4896e85fb 0x1f1433fc05b060b 0x123427a83fb080a 0x12fc1ae847305fa))) (q (q (w 0x101433f87c88dab 0xbf424684f507f6 0x12fc00188e906ba 0xc36a8bc70da6) (w 0xd7417e46d381ca 0xc1a382bd1052 0x1f1c1ae867e8dab 0x45c0018ccf1052)) (q (w 0x123427a840507f6 0x45c36986d5097e 0x46c48d87d48cff 0x19e431e89e90fde) (w 0x1d2416346d3822e 0x381c100816b15a6 0x13d440385c91dae 0x189c03f86d3091a)))))) (q (q (q (q (q (w 0x61c1d845c9897e 0x19e430c8444830f 0x1fdc2e486270cf6 0x6d400b88090cfe) (w 0x111616d8071010e 0x1e1a369c16b1dad 0x5541ce800b006e 0x2a442ae83790272)) (q (w 0x201c1d8835d00de 0x1fec08b84bf0da6 0x13d454583fb055e 0x123425384af082a) (w 0x19fc3fb85c9088a 0x12fc03880171012 0x21e16d81b5010e 0x1ff20dac9af0fc9))) (q (q (w 0x2df43614087810e 0xb6e3828e6304be 0x38447648d8b17c1 0xcd4111822d09fa) (w 0x2bc43fb4415897e 0x111606182e5010e 0xb6e16d825f1249 0x15c42c98bad0bbd)) (q (w 0x2e7c117880d114a 0x203216dc7f905b6 0x13c4672859d0d26 0xb6e17282db096e) (w 0x393c7378dd91c39 0x3d64403859382d6 0x20343ee81cd1efa 0x47c16d830705fe)))) (q (q (q (w 0x178216dc22f023a 0xc1e2cf8a471d66 0x1e8c1838a5b100d 0x19643a5813b0e3e) (w 0xc6418b83130a32 0x1fdc117807105b6 0x21c0618445023a 0x78440343078ff2)) (q (w 0xacc066891d0546 0xc1c3fd896304d6 0x1c416d8317097e 0x21c06184450fee) (w 0x21c222811d0fba 0x964106869283c3 0x177c6ae84f885b7 0x238c33c8571091a))) (q (q (w 0x2b8a183c80d0c9a 0x189c1834445840e 0xfec0054307845e 0x15c42ca82db1b5a) (w 0x203403788e309d2 0x189c2578a130f86 0x45c08f86510656 0x1c400b87f7060e)) (q (w 0x2e06181e1010e 0x12345268a470b2d 0xc6427c84fd062e 0xc4c117865915e2) (w 0x30fc0794017897e 0x1f74239805b00e3 0x5c08b811d0f86 0x2c25f87f70a3a))))) (q (q (q (q (w 0x189c04381e10186 0x167c714400b9006 0x21e0c28a6a802f 0x30e19a822b0e09) (w 0x113c059831911fd 0x78635387fc830b 0xd216dc4eb0016 0xaf46414035987e)) (q (w 0x2aac54f87b6860f 0x165e1308aaa8a3b 0x29343da847313b9 0x189c27c84fd091a) (w 0x194631380348b93 0x1f0c239805b01f5 0x194424684f5080a 0x201c04385c9022e))) (q (q (w 0x2f1c3fd82b70f32 0x1a7440680e50006 0x4a42398306810f 0x2024043879f0ff2) (w 0x1fdc275800b0ffa 0x2b543fe408785b6 0x21c2e4c4bf060f 0x21e275800b100a)) (q (w 0xeac2278e631ded 0x294236ac5a50cff 0x19fc1fe84f5091a 0xf460d467f8daa) (w 0x22e236acc6701da 0x2a3a5c5a106d6 0x2e5a3b5c4eb15aa 0x2cf427c84f50236)))) (q (q (q (w 0x1ed66c584fc8f0f 0xb1a3dbc2db1011 0x201c6d485111dca 0x25f2163c07f0ff2) (w 0x1d141638b470cfe 0x189c3b587b70e66 0x1df2163c7f7010e 0x87411386470d82)) (q (w 0x13d42f0868b0942 0x196416383fd0b4a 0x1edc3b587f70006 0x201c79787fa858f) (w 0x27a405780b905ae 0x1edc3ee8645089e 0x1ca16bc0870ed6 0x25bc22780230166))) (q (q (w 0xb1c20085750bba 0x1dac3db87dd05ae 0x172440287fd010e 0x2042039c4eb0016) (w 0x9a43fd4087827e 0x2e5a134c7f90f86 0x2cf427c84f5023e 0x174c03980030cb2)) (q (w 0x66c3898176858f 0x16c409e8e950f62 0x35b20bbc317137a 0x5dc2888603012e) (w 0x8c198832f0ab2 0xc6418b844f089a 0xcb439d89f6812f 0x13f418c84150556)))))))) (q (q (q (q (q (q (w 0x13e4246878f02ef 0x19147038317012e 0x113c01189b90626 0x13ac00582c7089a) (w 0x174c07287f700e6 0x17f428889bc858f 0xeec29182d7827a 0x14a2196c3c1182e)) (q (w 0xee41da852305ae 0xb1c4dc832d09ea 0x2c2e987f700e6 0x21c3c742c789d6) (w 0x12843c08729062e 0xc32c84f5091a 0xea41d280e50fee 0x2c34c880d0626))) (q (q (w 0x362c03982c709d6 0x2c34c82c7101a 0x45c328408789d6 0xb1e27a848d09fa) (w 0x269409f85410eb1 0xd0216bc22f0bbe 0x2b1c09e8bdd13ee 0x15c42ef820705ae)) (q (w 0x1134227867d0046 0x13cc57882e5059a 0xb5e1178659091a 0x1f0c2398c3f12a1) (w 0x21c1638809080a 0xb1e2008808810f 0x165a196c4bf1371 0x26946fb8e830556)))) (q (q (q (w 0x1d9438243419b5a 0x36b42bb834104d2 0x1d9427f811f1012 0x189c0018659167a) (w 0x21c19684b9097a 0x1fdc03984eb0016 0xd062ba8dac84d3 0x21c19682691012)) (q (w 0x13ac00580730fee 0x269410082aa84d3 0x128652485de882b 0x73c2bb87f91536) (w 0xb94166841505f2 0x1cd4404822f15e2 0x189c32c872d0eca 0x193425c84bd096e))) (q (q (w 0xcac3fb832d0d66 0x13c4275800b00e6 0x9a4163808704d2 0x13ac0058087065a) (w 0x9a636a83aa810f 0x319c27f87ad0815 0x1cb41d582690ee2 0x19643c387dc84d3)) (q (w 0xb1e2e980870006 0x1fd43458313012d 0x13f427a811d08fa 0x165e04387dc8ab3) (w 0x180c28889ff13dd 0x381c18c81771ada 0x2e4059880d0626 0x8c27c847d0b2e))))) (q (q (q (q (w 0xb1c2ac844d089e 0x174c275800b0d32 0x5de3fb8073010e 0xc4c32280971c0d) (w 0xb1c0bb811d0fea 0x174c04387f700e6 0x25e275800b0d32 0x1a6427e8d8b1019)) (q (w 0x265404b84eb0016 0x384204bc08700e6 0x21c0398097132a 0x5de25f880c812f) (w 0x13ac0058699012e 0x3032163c809012f 0x2cc3ab8e5f1802 0x113c63385710046))) (q (q (w 0xb5c172867d089a 0x13e427e8af1091a 0x189c16389950006 0x193434087f7010e) (w 0x1cc19580970d66 0x13f2163c4eb0016 0xb5e40483fd132a 0xb1a1a0c4010681)) (q (w 0x25c043807305ae 0x1fc408e8268858f 0xbe42bb8b0284d3 0x1d4439a84151802) (w 0x12f471e872d0eca 0x2bc427f82cd0972 0x12f40438269167a 0x12e43fb8073012e)))) (q (q (q (w 0x265432c8003058e 0x2022043c073010e 0x1fdc04b80870682 0x1ed2039c80500e6) (w 0x81c2d84087897e 0x157440340978d16 0x9a61ae84730732 0x157409c83270739)) (q (w 0x1fba163c35d1522 0x1d8c13482c718ce 0x20244f485d906e6 0x113422783690046) (w 0x1ed46c386451c0e 0x13e427e83fb060e 0x1fdc16d80030cb2 0x1724275800b00e6))) (q (q (w 0x3842134c4eb0016 0x13ac00582690b92 0x13ac40d800a84d3 0x224470384fa85af) (w 0xc1216dc59f0da6 0x1f0c509805b0822 0xc16239835d19e6 0x101427a848d19e5)) (q (w 0x1a7440687b7060a 0x12fc03984eb0016 0x13ac005869d101a 0xc1e30e8534860b) (w 0xb6a182c3050ff9 0x100452842db897e 0xc9e25f859f05b6 0x1fec0b083371839)))))) (q (q (q (q (w 0x1b4c76b8327089e 0x1fc5b58f44864f 0x19643ee8327100e 0xb5c3b587f70c4e) (w 0xc9e18284eb0016 0x145419bc55d0a59 0x1fdc20082db100e 0xc9c246866f09ea)) (q (w 0xb5c1ae86270ed6 0x5dc03984eb0016 0x6d4275800b0d3a 0xe6a0dac269060a) (w 0x39042268369184a 0x13e427e848d07f6 0x9a66cc847306ba 0x21400883070885))) (q (q (w 0x1d4037805b0012 0x19bc50987c30822 0x20246ad835119e6 0x12fc406864d0d32) (w 0x11cc6cc8269096e 0x13ac005862706ba 0x26a2008c1b500e6 0x14b203ac3690896)) (q (w 0x161c1ae85671c1e 0x202427c848d0c4e 0x3ae4020426980e6 0x15040cf819b03ae) (w 0x1061b482c70fde 0xca4163c6bb0e81 0x81c02080b30172 0x11342b880230bbe)))) (q (q (q (w 0xb94166867d089e 0x19343fb822f15e2 0x174c20286b30d02 0x13f424683fb04d2) (w 0x13ac005862709f2 0x440da832b00e6 0x10619688088023 0x66c2ef816b1bb9)) (q (w 0x77c3a487af0652 0x2b4c3b281bf03ae 0x23ec20082cd103a 0x2bc435982e50c9a) (w 0x1fdc02085d3045e 0x4425f84bd0972 0x13ac00586270cb2 0x6d419580730a32))) (w 0x1cc2398a988023 0x33cc03940419012 0x4d3 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(3,1040455223477985427),(5,9445872499604613038167),(8,9335011860383150039072),(11,4685981958108659130390),(15,8412530502476195242009),(16,391835709717291015),(26,73752592523239503688351831),(32,76472417160289553123909719),(34,572010484829167641),(39,7969714099905612619909),(40,7969952820925654245509),(44,8302007723402040770693),(48,508963388110798895),(49,14905541204448148529184),(51,247720521641435143),(52,123707340431513),(56,7969714099904672677975),(57,9335079439121337032791),(58,574467049602587974962543591449),(60,67102983830884593691656326),(62,9408979022454189686972),(63,1139537711398584407),(64,4021678471983831351342),(65,990909030104211589),(67,572010484829118496),(70,7674638251220450508936),(73,83569192656951),(75,110621398517234025747955790),(78,5071206585475893846513996258566327),(79,945858738031607955),(86,108312969494662),(95,4095668111911370047540),(96,387322763637047302),(97,14905478154053365456928),(109,999917878961954963),(113,118209782145156),(120,828750302635278471),(127,7674633757517434462344),(132,67103352950408152362049574),(134,88859811120687052333850660),(138,490925348289396781),(144,72846340961463739788607638),(145,8560248631284225745041),(153,348491185511909910698108265256913168990380),(164,1013430323420250259),(175,4706083587042524787242653369860265),(178,10805051408),(179,972883634666340505),(183,508963389318815791),(186,1324114368224616454),(187,139644487065687),(189,9408979020803512639657),(194,314465182945273769949885833222),(195,74357461319995124302078087),(199,1035927981732978822),(202,76171329655755786063356114),(203,1013428675763691673),(204,495452588557590569),(209,8707894634869595381927),(212,34156250045217882449068076),(216,959372835650085017),(218,9335011860383150039104),(225,79169199546393),(226,220455974060076),(236,139096677417014),(238,3579096240098109440006),(240,141304224686144),(241,14905541237437054328885),(243,1148541614467588280),(246,125909182677205),(247,98967322140813),(249,62871669742819887916654734),(258,1783461190459383852),(261,1085493417432424617),(263,12080840789),(265,131957436235919),(269,69826572550191),(272,144128933447737351),(274,1139543212245418148),(276,135802035544228),(284,6789217039384394301477),(290,4685981960860659916841),(293,1035888394213187625),(295,73752334192279422380712089),(298,1139511872942620841),(301,633897844481704541626427506832),(308,76472675617376817377976407),(310,37783101318059662709833774),(314,76473634987712128386293907),(318,1382798665925138372494140036894728691789447200),(322,103366442524836),(327,1107986675685302422),(329,62129655373872),(330,67076786413591),(331,1148555359436914863),(332,495452588557656105),(337,101167352037526),(340,74355727132375418844422291),(341,1819489987679658030),(355,21407875078),(359,1148555360443424943),(360,17114783846),(361,8188084283),(362,77380661434362020106969276),(364,100615448477828),(367,9076897086833086128283),(368,563017031214342189),(369,127008694296791),(379,53882445848626),(382,77380587498748243787415740),(384,110016824881920225047052356),(389,138551351550132),(391,9445746397715198877729),(401,174830805057590),(411,9003074084491283415236),(413,9408978994412817670304),(415,76472860098348147249954870),(421,563000534983155748),(422,999912927468404881),(424,10805780496),(433,633901773564567414846898421929),(435,70126110225840185393381574),(442,68725651152941),(450,999917878962151559),(451,1098999269652955289),(469,224306412503116),(471,132506520756388),(479,37782953708079374922121269),(481,1040432131384615078),(482,131406270963909),(484,633901773896676373164203933905),(490,572019282331312175),(494,70126184012817578937352326),(495,6577152055),(497,1076461478293659798),(498,38387453479846891496267846),(499,74357719601440902302277839),(500,1139543211977121945),(502,508967235126427693),(513,563003284902903825),(515,631424986976148929156377477270),(521,9445818456959310561487),(523,9445746397716005167309),(537,959367338091946117),(543,120960776315076),(546,567514579836780588),(547,77380587588826834210062549),(556,999917878962077846),(559,33853944789827131569438764),(571,47830232276999),(572,10805780576),(575,725163660230271068),(580,130857387729111),(585,37782363340203724858834988),(589,869295894964731965),(591,1148550411634647206),(592,77078245480477026371338288),(611,10847144930335655264275),(614,77380661420846272550281435),(619,1153061708514468047),(635,1112516666678870180),(644,47832447229959),(649,869287647553724551),(654,30528476340580330452099078),(664,1062977070777794724),(667,869298094323564697),(681,1071984270166769830),(683,140202833535100),(705,1139516820946157680),(710,626471413245742985883552489677),(711,215419098289421144135301373970),(713,31133049836269897246769168),(717,77078319244940828349309135),(726,831929559901757939104627564577),(727,3136207730449156767750),(730,38085258954455229361668140),(733,26296165898624022798794761),(756,77078356160951919358443701),(757,110621361574200783258787895),(775,5071152112789361013399244974227628),(804,76471531788648106408878230),(805,14905536733288342437946),(808,76472675617372419331440727),(813,12953329760),(815,224855832338438),(820,1148557004543041600),(822,633902378470248623925267964057),(824,123710025187532),(829,1153060608667254972),(833,9445881516150320717996),(841,140754603065566),(842,563003286044188704),(854,32946549363266367393218604),(859,26105495558),(860,69825095983126),(861,26373931014),(862,26642366470),(863,184665178586136593),(864,213858904293420),(865,27179237382),(866,27447672838),(867,945855437886111891),(869,9003096605238333579460),(870,3252489),(871,46181099126790),(872,3350793),(873,4685981958111276490793),(875,1148557006153883817),(876,77078319285472674971369664),(877,1153061709118423223),(878,288262265613172780),(879,10201243701),(881,4612176966318350024741),(882,3252501),(883,1148557006153785497),(884,77380661420849022000414892),(885,74356280539203979342659716),(886,68725584339004),(887,106115355779241),(888,574473698252265855907775185030),(889,567488741514772519),(890,216195324652560409),(891,3318043),(892,68726053888055),(893,38083524775852071021019158),(894,3350817),(896,3219749),(897,3252517),(898,222105711337516),(900,3350821),(902,3252519),(903,9408947495606859612326),(905,3350823),(906,216057927548972),(907,14646976032994075500562),(908,217707194990636),(909,9408924967160006467756),(910,222105241501740),(911,224854020571180),(914,819738700769837109),(915,508942496047505425),(916,1819489987478298665),(917,77380144799410672119685280),(918,213861052039244),(919,9445818463007429730480),(920,216060075294796),(923,1044949475913162761),(926,563005484933021741),(927,3350845),(932,3350847),(933,508963389520404559),(935,3219781),(936,3252549),(937,999917878962077719),(938,67623992074276),(942,3252551),(943,972878685320454276),(944,3318087),(946,222657145061452),(947,218259904036963),(948,217709342736460),(950,3800434650984487641106),(951,31131979925112522782597138),(954,8892375605650314944687),(955,9408924967160811806901),(956,3318097),(957,3689610048812018368549),(959,4706088545150464891001835246321809),(960,3318109),(961,56630687506439),(962,9445602263833748349104),(964,1751935993067790380),(965,3318111),(966,9445872477612233072813),(968,14757962780698666025018),(969,563009333223661605),(970,12214853697),(971,972895723387936791),(972,55617339782623201728381015),(974,563009333223759925),(975,139100905013300),(978,423386197352710150),(981,1153061709319946447),(982,436871705521209361),(985,69218973125751846554542140),(986,4685909895568966672416),(988,117111210000518),(989,139103322153094),(990,138542827675701),(991,1085493419378909320),(998,56631425687559),(1003,9408924972110560551062),(1013,1044961022799421573),(1031,9445872508950999113854),(1036,1148557008704118973),(1046,9335137999111571931190),(1047,633902378470253128623600746548),(1096,56631359103055),(1097,1148536666665402575),(1098,463909248217432086),(1099,1071984270166843558),(1100,1139543212245655728),(1101,77380587593330981445533873),(1102,1139531666501050578),(1104,9335151507164830122189),(1105,9445872500154839007392),(1106,9445881522748330311893),(1107,9408839395470833500310),(1108,1148536666665402521),(1109,69827377725500),(1110,10268893316),(1111,123709488226454),(1112,972894631594729605),(1113,77380587606848379209392302),(1114,14631419981),(1115,7969862735735947444360),(1116,60480052568134),(1117,9408979022452780179644),(1118,4649007398023202455628),(1119,1148553160883462366),(1120,1148557007965921461),(1121,9408979012007419617453),(1122,6789122479184576937993),(1123,119307280056406),(1124,1148519072331612310),(1125,1049444273005002792),(1126,977386682524008512),(1127,833250047998476328),(1128,833201119059836952),(1129,9076843046387410722982),(1130,1040450275608510614),(1131,69827377872990),(1132,1108009217821393049),(1133,1108018014988288207),(1134,9003024536647971258573),(1135,79792683055667944515248134),(1136,9003096605238333579428),(1138,990910679573217461),(1139,122060287959175),(1141,9408979022453115945148),(1142,77380661434359820815483054),(1143,135802304004277),(1144,106115288473640),(1145,120960776315085),(1147,436900846203306001),(1148,7969822202790015082632),(1150,9445872508951536042172),(1152,3320765255823988736044),(1153,1148550412171165868),(1154,9408979023553701093565),(1155,1098981675520925843),(1156,1153061709319749686),(1158,118210855846020),(1159,9335178524913699397813),(1160,68916889244793633252901017),(1161,1153027619828400281),(1162,101167352062087),(1163,1013428675696468121),(1164,1085493419378417797),(1166,1040432131183337622),(1167,9408884439714383716527),(1168,1044953874564694152),(1169,828762948495548566),(1170,270245118056177705),(1171,56631627382820),(1172,972865490711134341),(1173,1031448024155627655),(1174,1013428677844189334),(1175,77380587593335931865440464),(1176,9335092949921024442455),(1177,1139534415481462938),(1178,1031424932129742981),(1179,77380587521269540660576461),(1181,9408924951217222000800),(1182,1144045712428294318),(1183,572019281996038214),(1184,572019281996062790),(1185,990909030104359093),(1186,77380587593332631719485609),(1187,7084364945110549839896),(1188,5839134799),(1189,100615582834820),(1190,3689691127350883926025),(1191,74357940935342691024781490),(1192,118757524684945),(1193,121508719468666),(1194,508942496047562769),(1195,1044961022799683748),(1196,33854018585810625662386222),(1197,47831507566599),(1198,405366852517249030),(1199,261234070107865094),(1200,623995533130310267332200071364),(1201,139100905971886),(1202,123709488038041),(1203,77380587521266241588805836),(1204,32989040255012),(1205,9408947495606255362220),(1206,67627213692964),(1207,69825498636358),(1208,1153045214162182297),(1209,140204713058519),(1210,75566866777478066511241399),(1211,454892702644117542),(1212,8560226112736332939399),(1213,69827377856604),(1215,8855464076159572877366),(1216,633898146676441616215547707565),(1217,140204578291884),(1218,562985691106377760),(1219,391843407506776071),(1220,563017031214440493),(1221,97311141625888),(1222,1148550411634352305),(1223,508960090515308561),(1224,5192893616968946265236065999093792),(1225,138000991568022),(1226,83569393803297),(1227,563017029805252677),(1228,9076626847213527859350),(1229,8523224525002107052182),(1230,1153061708514443471),(1231,70126220757662195010773079),(1232,563009333827764284),(1233,106115557138606),(1235,1098979476296319149),(1237,9076883578784057082060),(1238,1013430876934627488),(1239,105559626096665),(1240,1148555360443678939),(1241,122606351818844),(1242,127008023158934),(1243,1126003273486491802),(1244,141304224686206),(1245,508963389318750249),(1247,30240126844950),(1248,124806919282838),(1249,1765480327457226798),(1250,8560320698775009263749),(1251,563017031214735452),(1252,68725651243059),(1253,75566940623001156706558099),(1254,8523260544995784310824),(1256,1148553160883421371),(1257,113260906021007),(1258,127006948868228),(1260,292766963879641105),(1261,1013430876867526816),(1264,9445818464106941358256),(1265,1153027619828441233),(1266,8560329705973257527462),(1267,70126220757660545743331415),(1268,572024230469492830),(1269,74357239914028594649227462),(1270,3468379745208156487686),(1272,1080956828496298008),(1273,60480052568102),(1274,117112150016204),(1276,51682885181447),(1277,1144046262788087982),(1278,2576175538225075449395465706487852),(1280,1108001519159402646),(1281,121508518387858),(1283,9445746396616225038496),(1284,139103590686933),(1285,9445746394417134698656),(1286,563017031214735420),(1287,563012082606833700),(1288,118761551593565),(1289,139103053717710),(1291,9335065932172424052917),(1292,1040432681274720431),(1293,131398552535110),(1294,66498890031566697129222185),(1295,109408319979558),(1296,1148519072331612326),(1297,9445872513900143747260),(1298,9076843046387410083975),(1299,572025879736934494),(1300,9408979022453518598337),(1301,1022420481855627428),(1302,124806919266468),(1303,9408852906269715513494),(1304,463926292258414633),(1305,1085473625753428145),(1306,1135012671898640556),(1307,1031425481885761669),(1308,9076874545743393079471),(1309,9445881522747256512685),(1311,1040432681274744982),(1312,8560329700476370092167),(1313,9408852906269715611798),(1314,55617339886213690410459230),(1315,572019282331623472),(1317,454896551404675113),(1319,56631627399206),(1322,1071978770998018193),(1323,1148550411634450625),(1327,8892371098751481725064),(1328,1153045212618490032),(1329,1736791),(1330,1139534415280120018),(1331,9003096603039176081613),(1332,508929300297359377),(1333,139101174472878),(1335,9076870068535266418886),(1336,8892371098751481217159),(1337,972891881875767367),(1338,9445881518900375175340),(1339,450409445995413573),(1340,4612194985114704920645),(1341,140200014946457),(1342,9445881516150925017260),(1343,9408924951217289207968),(1345,9445881518899099713708),(1347,1148524020133961878),(1348,972894631594852533),(1350,116010826260630),(1351,1013423726350483601),(1352,127008962683044),(1353,62127776047141),(1354,633901773896676373164203933900),(1355,1148555906575171765),(1356,1139543212245582037),(1361,8560329707623531487365),(1362,8117540287061850898564),(1363,1139531116745236676),(1364,463901001746030614),(1365,454896551270432809),(1366,76472860098353094448292008),(1367,4612194980714644938793),(1368,213310893555781),(1369,563009333827960868),(1370,508960090381459488),(1371,3320765255824190062636),(1372,1080994217999302821),(1373,1080994217999442085),(1374,3579060193706555678737),(1375,3800290512154562715666),(1376,1153061709319946462),(1378,1148540514956067020),(1379,4575067281746565644332),(1380,1098981675722277045),(1381,106115355779217),(1382,218256749305879),(1383,563012082607079492),(1384,1108007568553975958),(1385,1837530776884428881),(1387,1153027620096835617),(1388,2361457992901419450412),(1389,37782916774043436552929324),(1390,563003285440167968),(1391,495452590638030889),(1392,1783461190257983532),(1393,567485442510143532),(1394,127008492937429),(1395,38386715538020300755419180),(1396,12885942327),(1398,999917878961037335),(1399,138553499295951),(1400,508942496047636512),(1401,9445881522748665798849),(1402,3136207726600731697158),(1403,1004420927289540672),(1404,9445872508951535780027),(1405,37480722248671019093557292),(1407,15089819488501457166344),(1408,15089819488502061203481),(1410,633902378211985201893505482950),(1411,16980598910),(1412,1824027674583752780),(1413,175375997321260),(1414,118210453495989),(1416,68726725247027),(1417,1098984424568447157),(1418,53332421550148),(1419,572010485097603104),(1421,17047224375),(1422,140754603188439),(1424,1783495277937418316),(1425,405366852517601329),(1426,8560302678877800636552),(1427,508960089911697440),(1428,572025879736918076),(1429,118207634522244),(1430,14429642884),(1431,572024229395554336),(1432,140204712845505),(1433,14967038156),(1434,1026918033095172228),(1435,1148536114828992693),(1436,563012082606932016),(1437,1157494381789184064),(1438,4575211414528975290444),(1439,132504104681649),(1440,463924642386993193),(1441,463926291654434857),(1442,56631627227183),(1443,139100905971776),(1444,14430036070),(1445,1842002486916079634),(1446,1139532216055480524),(1447,119861197504711),(1449,1148557008100319425),(1450,9408979023553701462238),(1451,140202162692279),(1452,130299712094288),(1453,8560320698225253294216),(1454,378344154771636230),(1455,1107991623487627414),(1456,68725181653069),(1457,1130537659238097060),(1458,139102986625237),(1459,1787959291991605273),(1460,9445872497403912167588),(1461,572010484828921881),(1463,68725986992196),(1464,9445872497404247711908),(1465,567488741313462316),(1466,4612194980717128228900),(1467,567488741514788908),(1468,118211795656837),(1469,68726725247067),(1470,423386197420032007),(1471,972895730905170070),(1472,562985690770808864),(1473,1040453574210543766),(1474,68725651243067),(1475,247606143699950350403966746630),(1476,1148555359906676951),(1477,1004420926618452022),(1478,9408979022453853921468),(1479,1044953874766020741),(1480,972890232742617221),(1482,8523395679932774531204),(1483,4132476041012858945552),(1484,77380661434357070224162996),(1485,1108003718115508390),(1486,1148557009375445207),(1488,9445872508401713160405),(1489,9445881522748665798861),(1490,9445881522748665798836),(1492,9445881521099734130863),(1493,9408924968810079289520),(1496,463924644199129120),(1497,33852284393686771224117264),(1498,67077122334770),(1499,1468220762757849127),(1500,1040453574210543826),(1502,46182978174982),(1503,56631627014151),(1504,9445818439364976746665),(1505,200667583578181),(1506,4132561619851005173804),(1509,463901001544548359),(1510,887268506998317097),(1511,255033179546539802133392465938),(1512,1992482575181888716818),(1513,1139542110049312935),(1514,56631426162767),(1515,12013486178),(1517,7674638256168252850309),(1518,59380540940324),(1519,118209782366374),(1523,1148550409084174481),(1524,68725651284027),(1525,68726255394893),(1526,292766964148076561),(1531,9076626847213796319401),(1532,1148538315999994054),(1534,1153061708514517214),(1536,178126521507909),(1537,123707407655065),(1538,1148550411634622679),(1539,1135029716073300092),(1541,77380661380308928101482672),(1542,59380540940356),(1543,631423777164367615204283351078),(1544,563017030878896181),(1545,1013431426489106636),(1546,33853944789819433645621292),(1547,55531578957860),(1550,101167352037399),(1551,1153045214162182304),(1553,1035950524204638342),(1554,84122438541444),(1555,7969862734087149789317),(1559,1139534415280120004),(1562,9445818439364842553504),(1564,77380144830940816776732848),(1565,74356907728502485467472007),(1566,74357129233564152391721113),(1569,4612194980717127925777),(1570,508960090381090833),(1571,84122774061188),(1572,495452590638030895),(1573,972878685320454279),(1575,450401748809564166),(1578,959370087072440498),(1579,103912372674652),(1580,73753367372096930460377261),(1582,12282159236),(1583,9076770979996407218326),(1584,8302025742196852195493),(1585,74357424237336549335089320),(1587,224855966556183),(1588,125908847091925),(1590,70125003331081981381017632),(1591,1031448024491663570),(1592,68010194880083211127767208),(1593,1035925232349929606),(1596,563003285842878496),(1597,563000535318634528),(1599,47833453879321),(1600,75566940623003906559590578),(1602,66498779337639293068157062),(1603,1153061708514443439),(1605,8302025742199402438809),(1606,9445818456959444811991),(1610,1148545463832297679),(1612,9445881521099398504670),(1613,53880163885111),(1614,140202162692249),(1615,1085491219885859020),(1616,9408924968811622957209),(1617,8523368657784919343254),(1618,70126147096801536703266948),(1620,972883634733392008),(1622,125908578640082),(1623,140754603065569),(1625,140754603090127),(1627,1787984030600593445),(1628,70125593703468927250366550),(1629,1062977070777933988),(1630,4685909894469454929945),(1632,1098997070630109389),(1633,9445881507353825247377),(1634,9076798002144061571207),(1635,1080994217999245484),(1636,9076770979996205637767),(1638,139102651064525),(1641,15101255815),(1642,125908578640019),(1643,9445881507354093682848),(1644,77380144848956864553558185),(1648,1071984270166909094),(1649,77379554490087314971697305),(1650,508967236401635369),(1651,562985691106394148),(1652,127008022667411),(1653,604183655912805809705442287766),(1654,9445881516150992003248),(1655,2597141),(1656,8560329700476370673800),(1657,125908847075481),(1658,9076798003793396162710),(1659,1108005919353659542),(1661,8892375602351109079176),(1664,1148557009375502556),(1665,1148555359906676919),(1666,1148557009039925461),(1668,959367887847833764),(1669,9076820502547864535190),(1670,1031425482020004004),(1671,7969822195093433688214),(1672,30829748465705265861550086),(1673,1148518522240155798),(1674,1098981675453817001),(1675,125906363785385),(1676,2398324455052490883078),(1677,1144046262788145329),(1679,1040432681274720422),(1681,9408911461862038323398),(1682,563017030409134125),(1683,1148550411634393254),(1684,4685878361574743662636),(1688,15101280465),(1689,101167352037529),(1690,563017029805056045),(1691,959367887042379929),(1692,828750302635278481),(1695,563000534513369133),(1696,563000534983090213),(1697,47832447205383),(1699,72846562344937562689806512),(1700,7859141737249454235781),(1702,9408965512754616786966),(1703,1098994319904645284),(1705,15369691349),(1706,140204713058535),(1708,869296445055221784),(1709,76473782561602588071436305),(1711,77078097870495646521802902),(1712,9445746381770670342297),(1713,572025879535558743),(1714,901258132033129809412350246956),(1719,423386198426525721),(1721,125908847075538),(1722,9076843046387410346119),(1723,73753035317191154398240964),(1725,828755250907390102),(1726,1153027619828400189),(1727,279803768650400343713531371526),(1731,37480131907821365780660300),(1732,9445818456959310536864),(1734,828762947890954327),(1737,436884902009765913),(1738,1040449725516685462),(1740,125908376821907),(1741,68726255427661),(1742,9445818439364641202336),(1743,563012080190726176),(1744,1837521980522930254),(1745,968379483134885942),(1748,463926290647785513),(1749,1031423831544316038),(1750,508966136890007593),(1753,1153060606586691772),(1754,47833453633555),(1755,98530332310453589293457414),(1757,9445872508950931742893),(1758,139103322218702),(1759,9445818456959444811989),(1761,51682885181459),(1763,572025878461669447),(1764,4649011904371877331020),(1765,121502545084448),(1766,9003002017000365547717),(1768,68725584339012),(1770,37782621594620758000287750),(1771,30239120080915),(1772,47832447107091),(1773,68727664713805),(1775,28588913082374),(1778,1747451634491162661),(1779,51682885427225),(1780,8302007716804031619208),(1781,8301994206005149507720),(1782,140202699505868),(1783,17114587340),(1788,4612194984565687156772),(1790,307043285955912527111399260236),(1791,563017029805154349),(1792,292766964148019217),(1793,999917878961823879),(1794,279804977871408416812245041188),(1795,69826371084375),(1797,38386900045993434027507756),(1798,140204712927415),(1799,124809335447748),(1800,53332622811168),(1801,3763342978612457521158),(1805,8892402627796626940069),(1806,108096287735357446),(1808,17531416839961858464342022),(1810,15053115173532311601228),(1811,495452587550883862),(1812,495452587550908438),(1814,14227513369),(1815,1107986125795041430),(1816,3542193746401240399948),(1818,572024230469533775),(1819,105565801316527),(1820,454899300049502253),(1821,28588913123334),(1822,1783478785128718412),(1824,120960574496901),(1829,3763541157889266212870),(1830,74356870835014338048475289),(1831,463901001410486280),(1832,508960090381033489),(1833,436899746758729745),(1835,216195324652494865),(1836,8301994206005149507717),(1837,1153061709118554343),(1838,122056999174279),(1840,77380661294669605875671081),(1841,51682885427219),(1843,16782821947026167265237107175562993670),(1845,55531914371117),(1846,4685909896117983789062),(1847,56630687752199),(1849,161082346160172),(1850,2140056525022651809829),(1851,68726725238869),(1852,999917878962077849),(1854,38085295888475773427105836),(1855,4612194981816908029993),(1856,69827377856572),(1857,34156176249234388490338350),(1858,972895729361354905),(1860,255033179546553315131432206361),(1861,563003286044237904),(1862,3320765255823653019654),(1863,68723436593188),(1864,572024229798355023),(1865,1824014480712065042),(1868,463926292795170823),(1869,3763563682484472832006),(1871,67076786413587),(1872,563017030879060045),(1873,3542193746401240424526),(1874,8302034753247350358161),(1875,17531453733450005950554130),(1876,68726725271643),(1878,15053106176229332729888),(1879,68726724976693),(1882,1107986125795172502),(1883,27203708975711765798461486),(1885,391843405828792327),(1886,30829748429675369062522886),(1888,563017031214809165),(1890,123315045795677840750624845),(1892,222109872169004),(1895,91816603738182),(1898,67627347927078),(1900,4575080794195117850668),(1902,309514329703916443748513726508),(1903,240189082819664412155060797484),(1904,15052980065543490486348),(1905,1787976884513071122),(1906,6913015855),(1907,77078319285472674971312320),(1908,508950742452011053),(1909,319781964573900807),(1910,12027736546106338050089),(1911,62128782958640),(1916,1148557009711014110),(1918,3689763192641973010438),(1920,1842028878282039314),(1926,10773348927599169290248),(1928,801732003204415542),(1930,53882311630898),(1931,69827377684559),(1935,26391433519140),(1939,1148550412104376542),(1942,58035117810536893215408182),(1957,675609217633534004),(1959,549495784153169959),(1973,88255274414896243519332390),(1974,68726725025851),(1975,1035923583082487951),(1976,869295344537772182),(1979,2089311044680134223620899460161575),(1985,74357498236005667501957255),(1991,1837538475210555468),(2001,7969862735186661417110),(2003,66497561474192870334038068),(2014,4169450606048332800039),(2021,9408979020804116955332),(2022,77078319244922132490059878),(2030,1157564200911634496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a412c8613059d 0x11cc0458085195a 0x1f0c037841100b6 0x1acc32682691426) (w 0x13ac00580410ba6 0x47c08b832b00e6 0x4743ee81b50022 0x2bca005c1b50022)) (q (w 0x4a469b40118d4e 0x167c70340418582 0x106020800a80df 0x15b41d083690899) (w 0xfec005847300be 0xafc12a407389fa 0x39400186ce836b 0x1fe415f8d3684d3))) (q (q (w 0x26e4407803485af 0x2ba43138073022e 0x33407b40358082 0x106466883700be) (w 0xae406684731a1d 0x1cc08b82db8ff6 0x20c201ac00b006a 0xd443284073836a)) (q (w 0x13f401a8809080a 0x3da01ac4f9091a 0x390415f8aa50196 0x3944f8883108e6) (w 0xc164a580f6836b 0x17c03843079c82 0xd408b800b08e6 0x1c63538cd8806b)))) (q (q (q (w 0x11cc02f856b0745 0x10441d8432786ba 0x11cc193841b154e 0xd8a194c7c306ba) (w 0x17cc1fd83eb1b96 0x15a4353825300e2 0x1a645cc432d8b0e 0xd8e05d8ee28683)) (q (w 0x2b041d886130c1d 0x2e8c03e8a3b1966 0xcac313864d0d32 0xc4475e407d84ee) (w 0x264220ac29b062a 0x1a64511848d05ca 0x106e2c3864d1a02 0x2422225c69d0d25))) (q (q (w 0x15a420d44fb8d32 0x1a6464c88068837 0x441a045598c9a 0xd06334800a8023) (w 0x131a2cbc41119e1 0x1ec435d85b18e26 0x144428485eb0f4e 0x2cf41dd83c10a46)) (q (w 0x2cf41e085dd100a 0xc32c807d1012 0x12fc25b800b0322 0xd0401a84b9097a) (w 0xca2284c4ff091a 0x142420d88091ab6 0xd04326800b0c4e 0x1f44ce8a128837))))) (q (q (q (q (w 0xd0401a84b70d32 0x1d9415580c280fb 0x1f44048401062a 0xd425c84bd0836) (w 0x38e4402407d8682 0x14fc3018791038a 0x2ec6ec84510622 0x12e425f865904d2)) (q (w 0x12dc2ac83151cde 0xca41a0825f006a 0xd0403e811f0016 0xc4474185e28177) (w 0x20244028331062a 0x13c408f80bb0652 0x12e425e800b00fa 0x3e9a03ec341006a))) (q (q (w 0xe8447283691172 0x2b042ce85e70c26 0x174c32c88a50d26 0xec205dc4730d32) (w 0x2ec2538699133a 0x2e8c417805f0ada 0x2ee32686991932 0xb3c00486151a91)) (q (w 0x3dc1d880c50196 0x1cc15f84a7095e 0x1ce3268831036a 0xb5a0dac2bf0ff1) (w 0x17c0398d5b06a2 0x2c31380bb08e6 0x193401a84bf096e 0x12fc406807d0682)))) (q (q (q (w 0x1b9c0204073806a 0x732020c191119e 0x10a424581031476 0x321c4ce83b1094e) (w 0x1f632686991746 0x20246ad835105b5 0x104326862700fa 0x2c01a84b700e6)) (q (w 0xd425f880d0006 0x2cec5d28808806b 0x10613b86810cb2 0x174039c0ff14d5) (w 0x1f0405dc8bb025a 0xfec202848d0fca 0x113c05c84fd09f2 0x6ec29188ca81ff))) (q (q (w 0xa6c01b81610a7a 0xb1442880b901da 0x85c2ce844b0fca 0xf041dd85e30bba) (w 0xc32c84ff167a 0x71603f82910322 0x2e407680a10b75 0x12e40e284050fba)) (q (w 0x189c07f84b7097a 0x97c13b800b0322 0x3ef207fc0350082 0x1a7445288070ae2) (w 0x17741e08b3c838b 0x24e01a809284d3 0x22c0e284111425 0x84c63f825100ba)))))) (q (q (q (q (q (w 0x7162e9844b0f86 0x1ff215fc0a10d89 0x24c25b84f1038a 0x1f7408d80b90536) (w 0x1fc02080ff022e 0xd4005827704be 0x1ff436b87f88083 0x1f72020c00b0082)) (q (w 0x3d3c22840ff806a 0x1b0c22784b90c96 0xc541888ebb1c26 0x2e4076829b0142) (w 0x2c0c8865901fe 0x2654020825f0d02 0x2ef20e2c0350082 0x284c0bd42cf9cc6))) (q (q (w 0x202434c8cb30ff2 0x1a5a0bdc00b038a 0xb462ce854105a2 0x35fc134c26909fd) (w 0x2ef46ec845105a2 0x12f425c817b1ab6 0x3b475d82cf096e 0xc32c80ff0172)) (q (w 0x193400581910c4e 0x1044ca81c50082 0x1d843884041806a 0x1040bb809282f7) (w 0x22cc4a2815e8083 0xcb435382530ada 0x2f5c68940938c4e 0xe720afc1610a7e)))) (q (q (q (w 0x2f720e2c56b06ba 0x17642ea833504f2 0xac45fb896284f3 0x952167c63504d6) (w 0xb6212ac2b11246 0x10cc1588255122a 0x46008880884ab 0x2ee41b80bb0f91)) (q (w 0xb463fe82b50675 0x4420280bb02ca 0x13f427c83fb091a 0x46020800b0c4e) (w 0x180c13082c7063d 0x81c29d80b70166 0x11f4703844f089a 0x384440687b51b0e))) (q (q (w 0x196400184fd09f2 0x2ee02080ff0022 0x13e41fd848d0125 0x104412800b09fa) (w 0xb1c3cc8830858f 0x209441a8827056a 0x10400580110176 0x2c04988508023)) (q (w 0x13f41fd80411082 0xd403f84f9091a 0x1cc1a140938022 0x1f54128805d025a) (w 0xfec0498885131e 0x210442882b509fa 0x1fc020800b0022 0x37bc03e4011806a))))) (q (q (q (q (w 0x210c039c6991746 0x1eac6f6407d8082 0x18d434c8ba31582 0x1fea03ec07d1012) (w 0x9e430140938082 0x1f0a05dc51113e6 0x2ec40281c500ba 0xda46c3847d02be)) (q (w 0xfec00580030cb2 0xff4313864d1ab6 0x24c708844d015e 0x1f427e84f9089e) (w 0x17d203ec7f90022 0x180c10b827d105a 0xc642ce853b066a 0x11f47038185089a))) (q (q (w 0x21c189856d1b0e 0xfec70888471086 0x13f427c844f016e 0xc0205dc6590006) (w 0x1b143ab87a31802 0x1844685415f8a22 0x14c429681af034e 0x20142c3835d038a)) (q (w 0x2bc1fd86270ada 0xda405b815f0176 0x2c020844f0166 0xc07f84fd1c22) (w 0x203205dc8090cb2 0x2ec6c3847d13d2 0xc32c8891089a 0x1fe427c84fd1c22)))) (q (q (q (w 0x1fc403801100fa 0x12f41344011806a 0x284780407d8972 0x12e4569807c8177) (w 0x10427d407d8176 0x2ee4048011096e 0x2ee05d81770021 0x193425b8d030ff5)) (q (w 0x4405d807d0b3a 0x1964001804101fe 0x201c3fc801102ee 0xa22008c03500fe) (w 0x1f6158826b059e 0x2ee68a82b10c91 0x113c05780930c4e 0x255a0afc0110016))) (q (q (w 0x1f404941858ad6 0x1f600580110c4e 0x211c2198c5d0175 0x189c0af84bf00fa) (w 0x4600880410016 0x47408b82d10015 0x10604980ff0022 0x1ff415a81170b05)) (q (w 0x3fc008811d0016 0x1e64406407d8126 0x10403e87fd056a 0x3fc008811d0016) (w 0x45c16840418126 0x201a03ec4bf101a 0x2c03f807d0082 0x3fc008811d006a))))))) (q (q (q (q (q (q (w 0x2d1c68a40358126 0x4408e8093006a 0x2e005862701fe 0x36641ae89d5073d) (w 0x46551847300be 0x18444e081a50559 0x54403f40358c3e 0x200a008ca910022)) (q (w 0x189c2c640418016 0x259a03ec46f0956 0x11bc20f807d0826 0x10403ec4ab0d4a) (w 0xcd403d81a08127 0x1dcc0ef81db0812 0xee44a4873115f6 0x8bc7038a4719ca))) (q (q (w 0x1a6c336407b8b3e 0x15d43b28ec88177 0xb4a07fc5df0aee 0x15dc2ba8f770c8e) (w 0x9144a089f31c0e 0x57e2888fdd0b3e 0x6960498ba10081 0x1aa4429815f109d)) (q (w 0x1fdc049800b034a 0xac1cc415f8082 0x24c40441a58746 0x167c70380fe834f) (w 0x2e8434d874b101a 0x69c11780410126 0x220a07fc7f702be 0x1a6c0d380ff00f6)))) (q (q (q (w 0x2c32c815f1742 0x1ee02087f70126 0x1ea07fc0dd0559 0x201c02084ab03da) (w 0x57e0988d8880f7 0x180c38582630d75 0x5ce772868702e6 0x1aa423781311145)) (q (w 0x1ff402081a78956 0x9160b08a1e835f 0x2ec131c3171019 0x9a602081af07d2) (w 0x1a6c26d84171529 0x189c18b87f50c9a 0x104134807d0956 0xfa43ee407d835e))) (q (q (w 0x11c40cb42698082 0x1ec05d88470572 0x2ee134807d0082 0x23ac47682cf1c6d) (w 0x1f8c3fa869b0c6a 0xcac03d86270176 0x1f402084ab035e 0x74452340bb84d2)) (q (w 0x3a0c7028e2104f3 0x1d2c4f98e0706de 0x1444421859f1282 0xc4c18c8069058f) (w 0x245c41f40698322 0x1f82034c47100d2 0x9547108e050282 0x1f8c0c883130632))))) (q (q (q (q (w 0x1d2c4f98e0706de 0x9562cf85111282 0x3884741822b148d 0x1d2c4f98e0706de) (w 0xc64189859f1282 0x1fb412a87f0859f 0x1f413480bb00d2 0x1a602081af00f6)) (q (w 0x1a2c1b785ff1ccd 0xc6418989f31172 0x2ee2a0844c80fb 0x27cc45c836f02e5) (w 0xec20b9c5110d12 0x9f212ac40f0832 0x39c2938bdd077a 0x180c76482ab0282))) (q (q (w 0xdbc22780b30d86 0x1f434280bb0a8e 0xc641898511062e 0x114a03ec31702e6) (w 0x372205dc0b706de 0x1adc731826705ee 0x30341d983530e9a 0x341434d8571152a)) (q (w 0x144400586270006 0x20343a58e6f0956 0x24c0208b071012 0x5cc00581d882e7) (w 0xb3c03e4173900a 0x1f60c88659062e 0x20c415889150f75 0xc6416382cf10ee)))) (q (q (q (w 0xc5c0c8800b0626 0x5cc03d880500fa 0x1a60348093035e 0x1a60348a090081) (w 0x8ac1768115148d 0x1f6034880680f7 0x2e03e800b1261 0x187430985651ae9)) (q (w 0x19f455c828c822b 0x1eec0c3896282e7 0xd5c1f4817382e6 0x1864310861d0852) (w 0x11c46458c2f0c26 0x2c255807d0c4e 0x186409941878082 0x2dc4487867b03e2))) (q (q (w 0x12ac31386a90606 0x18841648c708267 0x11bc2558a650266 0x5ca099c0410522) (w 0x188430e842906ae 0x299461786130c32 0x5ce23784ab0c4e 0xbf46d982af067d)) (q (w 0x12ac3548303142e 0x24c09987fd08de 0x24e02081870016 0xb245b4877512c5) (w 0x29945568c610c3a 0x12ac6dd856108de 0x61c005807d0d4a 0x24e049832b0082)))))) (q (q (q (q (q (w 0x5ca07fc18901fd 0x104005807d0126 0x24e0c083c28017 0x11bc53281150f75) (w 0x2e020807d0016 0x14d208ac0910d9d 0x3182099c15906ca 0x442ca80410956)) (q (w 0x2a441ae855d0a5a 0x189c03e800b0a2a 0x4608f87c28017 0x1534020c3f10b99) (w 0x18644c984610422 0x1f631a86910d26 0x115a0b9c0d51b29 0x7320c3c4d308d2))) (q (q (w 0x19543ba854f1302 0x263472d86170ca6 0x3da0c4c6a10b6e 0x125c33341af80aa) (w 0x9a608f89d883b3 0x115a13ec5b914dd 0x2e3c00442c78c16 0x10642e88e1a859f)) (q (w 0x3a9a168c1c7075a 0x128c28242d382c6 0x1efc44042d7899e 0x160216dc87910c6) (w 0x15cc2ef42f7877a 0x2841698b6685fb 0xcc0c5430184be 0x2982194c5510a9e)))) (q (q (q (w 0x1ffa196c3471466 0x21b219dc0030016 0x36ac27b433f92aa 0x11641c6839119ea) (w 0xcfc3e7434199a6 0x107c1e483411096 0x140c09781170676 0xc24083810105ca)) (q (w 0x7d428381310206 0x193c25286790cea 0x40c49988008207 0x116c40041038676) (w 0x1814305848b020e 0x141c327833b0206 0xc4004103894a 0xc2601982ac820f))) (q (q (w 0x1344234837708ad 0xd0655f819e867f 0xb1a081c4cb0205 0x18cc0c342c78c0a) (w 0x170c1c18d22830f 0xd961b78c7e868f 0xdbe63d8be90e31 0xe4631984d31df1)) (q (w 0x19ec33e864d0d65 0x312c02a8c468787 0x24921f4c0fb01ea 0x27b43d2440985e6) (w 0x104e2b8866a8823 0x1c643b38295089d 0x235c4f4831b040e 0x34a214ac57b0c7e))))) (q (q (q (q (w 0xf0414a84c508f6 0x12441d542958af6 0x6c00e85468837 0x115a00dcbbf01da) (w 0x20e2225c6150c42 0x212a23ec83b0006 0x1e8c2c244af8006 0xb9414444fb8e3e)) (q (w 0x190c320826c8a13 0xc005885a8a47 0x14f62718ac48a4f 0x33a42368cc9059d) (w 0x1c522a0c37d0c6e 0xf7e1b8875b07be 0x4f45ee81d50335 0xa6c13287148a9b))) (q (q (w 0xf7c2d987cd0f4e 0xf0471843df8006 0x15d611782fc8ab3 0x148421f848d0cd5) (w 0x1a645114583869e 0xfdc6af458d8c9a 0xfce089863307e6 0x281a2ddc0a50d79)) (q (w 0x307422845c98952 0x15145db85428b9b 0x17ae2488b7a8bcf 0x141a307c1311415) (w 0x130c4fc46458946 0x29c050849d0d86 0x4c466b46478f02 0x10844ed46498d46)))) (q (q (q (w 0x11ac067892c8c97 0x19a605186c28ca3 0x15542a782110b9d 0x19be31f89c68cdb) (w 0x1d5221ec62f0879 0x19d617082f30282 0x152476082011c15 0x19ee2688cc48cf3)) (q (w 0x258233ec4cb1989 0xbc510467f9aee 0x1a1613582af150e 0x3b92343c0a10d75) (w 0x272455546898a22 0x1b3e24c84fe8d67 0x329213ec38304f9 0x66a36accad06ba))) (q (q (w 0x1d441a946d7845e 0x1c2e12f8ce68dcf 0x27aa264c4c909e9 0x39f2388c6370706) (w 0x14442a388b90406 0x1cae254872a8e27 0x1cc60ef81d50669 0x13e2399c51513c9)) (q (w 0x10ac54447359dc2 0x28417582d28e77 0x97c14d89690812 0xe04023839c8e8b) (w 0x2dc1108236808f 0x1c7438a86c30e46 0x102a11bc33503fa 0x102e27f84f907ae)))))))) (q (q (q (q (q (q (q (w 0x13fa391c4cb19e9 0x1cba3a6c49716c2 0x96c347472f8b22 0x137c5a7845c84b7) (w 0x3842138ccd15a2 0x1a3e5968b9488bb 0x2b623acc2311cad 0x30e23b3c31b063a)) (q (w 0x29ac44d476b8832 0xd5c1d842438486 0x9f631b827c8ee3 0x17d23b9c5890d95) (w 0xe5421f4775842e 0x6160a98184872b 0x11b43c3c63b1879 0x1e461e384b28f1f))) (q (q (w 0x12ca3d2c63512d5 0x10361e383b1081a 0x1d9a3d7c6a11931 0x162c3654767862e) (w 0x1ede2888ace8f6b 0x90a3e0c7cd1795 0x18cc3d542438d4e 0x4b403681f28f57)) (q (w 0x1a743d541f38482 0x1f1606789508f57 0x1f1e31082a108c1 0x14542ae82110aa9) (w 0x172c2e7863706fa 0x155602a8c248423 0x16f4271863316a9 0x9f62ad827c8b97)))) (q (q (q (w 0xb3433180bf11ad 0x25aa05fc63f1156 0xe2465145cf8c66 0x1f2608e80be8713) (w 0x716026837b0389 0x18fc0e082cd1ac9 0x1f867358e748f9b 0x13e2294c1d70a51)) (q (w 0xbc418f47c98f92 0x235c10382cd1202 0x1a42407c7650e8e 0x1a845fe48118ca6) (w 0x207634c8ba29037 0xdba40fc9031a05 0x35ea412c6890d7a 0x257a160c2c10252))) (q (q (w 0x209e2888b450036 0x1c3a414c0cf116d 0x1022304c6090c0a 0x2e6a387c9890bfe) (w 0x116431083691d9e 0x222a415c0e108b6 0xe047c142db85b6 0x10c44a743818c72)) (q (w 0x14bc0fa828c905b 0xa7c36341f582aa 0x166214fc26b0512 0x14cc29783cd1356) (w 0x27451f82ff0506 0x72431685150c72 0x26c217842b0c32 0x299c1d8409b8862))))) (q (q (q (q (w 0x27942a883f113f6 0x26c31189830cae 0x18b431c851504d6 0xb7414f81c90396) (w 0x18e404d862305be 0x26e316826b0a2a 0x247204ec62d03e9 0x26c04e81cd01ae)) (q (w 0xe0204dc26b0a2a 0x26e04d80090a2a 0x21c404ec00310c9 0x14543f5809a83eb) (w 0xa0e3168c588137 0x240ac89c50011 0xb7621683b0853f 0x24d415982a90dd5))) (q (q (w 0x18e407f42a984d6 0xb7e2af87f681ff 0x26a1c0c1070ffd 0x1ef43fe409b8aba) (w 0xbda2afc2810863 0x10a422146578f46 0xa8c13582ca8d8f 0x11cc0d746eb855a)) (q (w 0x18ac1ae87b4905f 0x20c609582d68f6b 0xd5c41ac4190745 0x19ac0fe86ac910b) (w 0x1ab663d8be9066a 0x199c040c2cd0101 0xdcc0bd81749137 0x5ee3158c8082eb)))) (q (q (q (w 0x18f42fe8a1b0d2d 0x228e10388d6913f 0x1a2452c6a11965 0x18bc48340698a72) (w 0x22de23a89709167 0x2a3a450c6251141 0x4a428948b9825e 0x105e25484168a27)) (q (w 0x2372099c62d0265 0x10b433e48bb88de 0x192e097864a8cfb 0x24423b5c5670ed5) (w 0x18bc12748cf99e6 0x62631a8188849f 0x5d21f9c4e907e5 0x1aac1964175804a))) (q (q (w 0x1fcc0538832865b 0x23761ac87729067 0x17d42a882090651 0x1a7c32984cc91c7) (w 0x1fd467683b0899b 0x23a61788e0091cb 0x3e3c3d88e25012d 0x3a040ed896891d7)) (q (w 0x12744bd48ed85e6 0x1df6396877d04da 0x199a47ac1c71469 0x183a23dc64108f6) (w 0x74429248fb9a62 0x240e15782a491ff 0x66a257c4af1091 0xd84299490783fa)))))) (q (q (q (q (q (w 0x34c00449098aba 0x14542ae88d29217 0xe3447148d38c6e 0x145431b854f02a2) (w 0x18b42ad86cb11c2 0x31fc74d844e871b 0x2c42f48e18172 0x18ec420485f8006)) (q (w 0x217e42f886a91c7 0x235a487c3db1b8d 0x202a1ecc3d907ae 0x2052034c7ff00d2) (w 0x237a40ac8210016 0x81c2a448df823a 0x133c32249118402 0x22560b588948c8b))) (q (q (w 0x245621484a318dd 0x2e0a48bc11b0fb1 0x2476067891b88da 0x11b43e2492389ce) (w 0x194c27086908f8b 0x2261e8808889c3 0x11da1e8c5610715 0x1a8460544778032)) (q (w 0x24b66988b8e924b 0x24c621484a31915 0x353a499c60716c5 0x10bc52149358c16) (w 0x198a49cc46b0192 0x88c5c049418932 0xeac56986ce928b 0x1b3e75684bd0972)))) (q (q (q (w 0x183a4a7c41f1941 0x183e355841f08d2 0x25562bf8e6b1d01 0x36fa4b3c4bf1145) (w 0x1cb455849718d3e 0x263e08e8adc92fb 0x26462b985eb15a5 0x1874652800d12ad)) (q (w 0x195e38f8656933b 0x1e8c1d585811ced 0x26a63988e80934b 0x226e31f889b12f5) (w 0x25d20afc6ab02bd 0x1f24bac1cd1306 0x193435a407d81c2 0x1ab635684fe9357))) (q (q (w 0x26e60fd81ff0a91 0x126427a83b90cc5 0x27062158d72937b 0x195433386ef1af9) (w 0x10e232ac6db0c7a 0x2c9c1b7875106aa 0x16242fa46db862a 0x273e25e84f49393)) (q (w 0x2b2459f49d587fa 0x24ba4ebc3030c52 0x58c483492f8d4a 0x1fe415e8a7e920f) (w 0x14542ad832893b3 0x1fe2194c6310b6e 0xc0c3fc49dd9346 0x265e1dd899693bf))))) (q (q (q (q (w 0x202a4f2c4a3193d 0x19ec1d849eb8016 0x156c141467b8cfa 0x16dc79342838a2a) (w 0x24de35289368cfb 0x514381831515c1 0x10465be841093db 0x34224f7ca970ff1)) (q (w 0x20424f8c26b0566 0x334c00449f789ba 0x27ee1758b8493f3 0x1aca3a2c13f0e89) (w 0xef45e249ff891a 0x10fa503c521140b 0x19862468661179a 0x1dba46ac0cf11a9))) (q (q (w 0x1dbe12f829b0402 0x282631984dd19e9 0x11d4479c4a911e5 0x285606c88ae9417) (w 0x311a50bc37b0731 0x14dc0a782c10a26 0x144e0948e848583 0xa1250dc2bd08da)) (q (w 0xc0c5c688c11576 0x1176232845c943f 0xe6a519c2af0ff1 0xe02019c0330052) (w 0x12a40af4a358c1e 0x36743fc4a35946a 0x11bc3558c1e9477 0xa401382a2947b)))) (q (q (q (w 0xec40988a3c9487 0x128c0af4a3d8702 0x57e4048381147a 0x57a391c7230761) (w 0x23ca0afc8090c1e 0x1ddc3fc48f388de 0x202451a815e947b 0x28d658687f882bf)) (q (w 0x1a8449d89b30ca9 0x2c344004655856a 0xcac05f493b897e 0x1fe449d87c8817f) (w 0x201c5e88bb49277 0x268c3328a190afe 0x370c4b38b1305ca 0x200440287ff0c5e))) (q (q (w 0x18fc13582af0522 0x1fe4586893b092e 0x1e843e6831e9347 0x259c74887650e8e) (w 0x146404d8801100e 0x18fc148832b1346 0x24ec58684910932 0x12fc40047a18ff2)) (q (w 0x1fe458687a10f9b 0x125c3ff47a19016 0x126e24d88aa9277 0x4a424683871275) (w 0x1f745af8605017e 0x1fe458687cd0ff2 0x1e8440587dd019a 0x1e862468d72817f))))))) (q (q (q (q (q (q (w 0x2fe0af80bf1005 0xd145e0898d18e5 0x1ddc0858a868f9b 0x2fc40682af14fe) (w 0x1e1205fc7f91012 0x2fc353830313ae 0x2fe40487f9055e 0x1172157c52710cd)) (q (w 0x83c3f343038c76 0xcec400420f84ee 0x1dde1de8b5c88bb 0xec23c2c49913f9) (w 0xaac03147e7935a 0x2845c340638632 0x4fc3308ab28557 0xe2606f83888cc3))) (q (q (w 0x28724c6c2f10e3d 0x1b1436749a393fe 0x7e00f87f88d8b 0x7a4d6c5731bf1) (w 0x2d8448049d7814e 0x27fe25c844e93fb 0xe8250ec4c70155 0xf161cf8553078a)) (q (w 0x154e18b83150b69 0x2e52485c90b1729 0x2dfa485c90b0192 0x160c4d64a49819e) (w 0x29022c1c5731342 0x8e45ba4a25944a 0x304211cc4970ae6 0x1b4088496d92da)))) (q (q (q (w 0x9c01783c48223 0x2140f48064805f 0x310c3e140658116 0x9b2042c809100a) (w 0x2fe41d8408b8b4a 0xc06180871883d3 0xc021e2c5db033d 0x70a180c25f0812)) (q (w 0x1b5a520c1171d4a 0xc443c446d782d6 0xf761af83dc8f13 0x2272526c6331021) (w 0x34fc379489d894e 0xa2614487f894a3 0x294e30386190885 0xdde1bb846d1491))) (q (q (w 0x3382524cb2b08b1 0x34a44074a598ac2 0x26a64d48ec894b7 0x24da40ac0031029) (w 0x139c53a4937883a 0x13e093804e94bb 0x13e2093c26f0ff1 0x7f42f0426f8922)) (q (w 0x2ca41554a618b4e 0x18fc17082eb04c2 0xaf615e87f88557 0xcd460881d10ea9) (w 0x26d2398c2ed0e62 0xa1c3fc475581a6 0xa2e14587f8850f 0x1fe2147c28f0ff1))))) (q (q (q (q (w 0xa343fc42fb85f6 0xa1614287f8851b 0x1fe2314c6290ff1 0x18b43fc462f8c5e) (w 0xaee15d87f88c5b 0x1fe20a7c14f0ff1 0xacc3fc42b18562 0x9ae13587f88567)) (q (w 0x1fe217fc2ff0ff1 0x5543fc415182a2 0x5660ac87f882ab 0xb12165c2770595) (w 0x9dc16142c584ee 0x56e13b815a8587 0x1fe2185c2770615 0x2a1c3fc48c39186))) (q (q (w 0x299653d87f8936b 0x1fe23c6c78d0ff1 0x258c3fc49a7934e 0x28de51b87f892c7) (w 0x1fe2515ca2b0ff1 0x22c43fc4a2d945a 0x230646087f89163 0x1fe2533cbd30ff1)) (q (w 0x278c3fc45e98bd2 0x29ae59b87f893c7 0x1fe2536cc850ff1 0x33ac3fc4a6f98e2) (w 0x29fe13b8ca494f7 0x1fe2540cb790ff1 0x34343fc4a859a2e 0x250e4a187f8950f)))) (q (q (q (w 0x1fe20d8c1b10ff1 0x10cc3fc4a89984e 0x2a2e71787f88867 0x1fe2547ceb50ff1) (w 0x35643fc4a959e5a 0x251e4a387f8952f 0x1fe251fca3f0ff1 0x23bc3fc471b8e36)) (q (w 0x8a611487f891df 0x1fe23f5c7eb0ff1 0x24c3fc48cf919e 0x93e12787f88127) (w 0x1fe2099c1330ff1 0xcb43fc45098a12 0x1fe13b807e865b 0x1fe229bc5370ff1))) (q (q (w 0x10f43fc4a9b98aa 0x1cee39d87f8887b 0x7ba459c8b30ff1 0x1a143fc41ef84ee) (w 0x20ce13b88328d0b 0x1fe214fc29f0ff1 0x26c3fc42a98552 0x24c649887f88137)) (q (w 0x1fe2481c9030ff1 0x24cc3fc438d871a 0x267613b899c9267 0x1fe249ac9350ff1) (w 0xb043fc49f193e2 0x286e50d87f88583 0x1fe2041c0830ff1 0x9dc36a47cd8f9a)))))) (q (q (q (q (q (w 0xa0e14187f884ef 0x1fe236aca1f0ff1 0x8c40d042398472 0x242628a89088ff3) (w 0x38d42ef8ea91645 0x18fc76088d71d02 0x1a5c4d58692943f 0xb944d649ab8c62)) (q (w 0x142c5268d30953b 0x18746564a4d89a6 0xe641d1802b053e 0x7cc4ee402b8e76) (w 0x28b6516853283e7 0x39e24c6c2e91319 0x170c34b4a9f89ce 0xdf431b84570c32))) (q (q (w 0x1a5c2a58b8e9543 0x10bc30c8e030012 0x152e1be863708ae 0x224a544c1351511) (w 0x287a449c42708ca 0x1ee421f4aa38ae6 0x109c22086050cf6 0x122a33dc46911e6)) (q (w 0xec42658cf50132 0x1814303833f0cf6 0x109c23488f30882 0x128c50a83b08133) (w 0x27e219fc0990952 0x1344163844306be 0x109c23483b1169e 0xcfc04c84a90946)))) (q (q (q (w 0xcfe0ea88fe8133 0x18cc32984dd0d19 0x288c30d828c8917 0x132e31689df0d4e) (w 0x1222268c09b003d 0x159c296467b8422 0x1e8a346c3590b12 0xf042c0473f8e7e)) (q (w 0x27e6597890091ff 0xe9e1d38bc51ced 0x1dea50ac9ed12d1 0x34fc33586430ae6) (w 0x8a412d477b8cce 0x19cc2cc42299266 0x19ce093828884b7 0x3a3c757813f11fd))) (q (q (w 0x2843bb48ff8382 0x14440538525124e 0xcb6098832c8a4b 0x55c29a81f70029) (w 0x217c44a883a802b 0x5ac40341578016 0x19e23bbc9bf03ef 0x167c31f8e8f1a6a)) (q (w 0x20ec420884508aa 0x12ca22ac4270eee 0x115405780f3026a 0x166429a8139101a) (w 0x187400a848d0852 0x2c40044558c56 0x1fdc40484550cf3 0x1864213869706d2))))) (q (q (q (q (w 0xdec0048cf30c26 0xeb41cd83f107de 0x11cc1d185670aba 0xd746cc8555064e) (w 0x2c0ab881688ab 0x3ec057812b15de 0xda422a82c3105e 0x15741bd800919e6)) (q (w 0xc9c1ae839b0746 0x11cc2138d990aaa 0x205417788aa82af 0x115640b88131046) (w 0xb6c4438601127d 0x14d409c834b0502 0x1464005896f0b32 0x13ea16dc62b086a))) (q (q (w 0x291c18c83b900f6 0x22ac67283130c02 0x212c2cf8543045e 0x146416d886b10da) (w 0x2004005843080f7 0x1154406848d00f6 0xeb41b48567091a 0x187400a869719e6)) (q (w 0xdec1f780090c56 0xe6c1d1855d07e2 0x36642aa832706ba 0x11cc3098619084e) (w 0x39640058aee80f7 0x55c03d82b71002 0xdec0048cf3084e 0x36642aa84730736)))) (q (q (q (w 0x96c146407b86ba 0x5403d81590266 0xeb41bd800919e6 0xe6c30e86210c56) (w 0x155423983a30ace 0x1fea00ac35d1b32 0x1fdc40488070dae 0x13fc2ec819a80f7)) (q (w 0x214c41b816b0532 0x1ec4658851109a 0x14d408b82bd0272 0x12341e780f301ee) (w 0x14641548cf31416 0xc9c30e86130c56 0x10a41d883690ace 0x541c580310066))) (q (q (w 0xe6c1d1855d084e 0x36642aa847306ba 0x3cc09482c280f7 0x1ff2099c47301ee) (w 0x11cc07b8133056e 0xcac15682c28267 0x188430980f70266 0x109c1c580310066)) (q (w 0xd741cd83a30aba 0x5403d855508e6 0x10a420683271b32 0x18610e8060802b) (w 0x19e200ac01519e5 0x32b200ac015084e 0x1f0a00ac01508e6 0x200c03dc7dd1ca6))))))))) (q (q (q (q (q (q (q (q (w 0xe641fd841f0846 0x12342b3801506ba 0x55e2148cac8267 0x2bbc1c588dd0966) (w 0x4cc31584490016 0x354c400413389d6 0x4ce401813304b7 0x32b2154ccd50011)) (q (w 0xaa41ae8057133a 0x4ce2b381330f7e 0xaa61d688dd0715 0x13434687bf0965) (w 0x32b454c82770c3a 0x18ac09980050d8e 0xd7421f856706ba 0x2420781c48267))) (q (q (w 0xd7421583b114fe 0x103c50b41c58ace 0x1cec00442778762 0x69216dc35d0266) (w 0x22c213bc2770832 0xb6a193c7eb0c3a 0x4cc193835d04ee 0x1f72099c1570ace)) (q (w 0x5403d4157802a 0x12342148d7280f7 0xec41fd842300f6 0xd2a03dc40f0832) (w 0x200213bc2ef0f42 0x245c3f9417782ee 0x11bc03d880285b7 0x11bc401407b8266)))) (q (q (q (w 0x1344bc43278266 0x340c16286f086f7 0xdec1ce83ef12d6 0x1a843b5437b8b7a) (w 0x17944d843ad84a6 0x9c156440d89c2 0x732156c39d0052 0x13a41fc89d100ee)) (q (w 0xc418440778b7a 0xc2609386228063 0xfe62c581550a61 0x103e09984651001) (w 0x103c00a8b6b0fb9 0x1cdc2a34431864e 0xd74403816b033a 0x10fe3fb807b0ace))) (q (q (w 0x14fc4708941110d 0x2e463f829b13fe 0x3ada22ac5fd0c02 0x66c24c8491059a) (w 0x224448386630cca 0x1f7c3f787f302d6 0x350c296857108aa 0x10fc30085fd0a1e)) (q (w 0xc9c2b3835d0c56 0x1c5221fc00b002a 0x1a843d387e51eda 0x7f40e885f90b66) (w 0xe7401b819f042e 0x15141b4836b0b3a 0x1fbc3f9816b1682 0x11562e987df0fea))))) (q (q (q (q (w 0x2c4463f84ef00e9 0x13ee05c8de70536 0x37bc37485e50d2d 0x15c427d81f71046) (w 0x15c42c584551016 0x255c29886170a1e 0x10fc09c84f7075e 0x1ec2b3801506ba)) (q (w 0x7de0058431064e 0x18f4241871b0c45 0x198c3f283b119ce 0x123449284fb1622) (w 0x27d46b981610412 0x32541948631093e 0x202c09c880d0ae2 0x2a4446e86cb0f6a))) (q (q (w 0xd7431581f70a2a 0x10c4193807b0ace 0x7de00580150522 0x34042f883f51699) (w 0x161c40e8fcb0d32 0x22fa104c56706ba 0x7dc20743298c22 0x4e4385815083ef)) (q (w 0x16f4274832887eb 0x10fc20683b0887f 0x18442b383af0a62 0x2942206c35d0c2e) (w 0x97c09c828107ea 0x1a444343f582a2 0x54428a89bf07ea 0x383c24687dd0172)))) (q (q (q (w 0x10c400a8435081a 0x103c00581f706ba 0x1034218880c881b 0x71621481c4881b) (w 0x5c417686871385 0x12341fa8887179e 0xb340b0849f1ae6 0x2844df82810402)) (q (w 0x10c440681390016 0x255c0a881c504be 0x1a340fb81850ace 0x103c05c862b081a) (w 0x26da0b8c0150fba 0x121c3d2881f0616 0x14c20c2c6530906 0x9dc17781390826))) (q (q (w 0x10ec246856706ba 0x11943f4800b0fe6 0x23920fbc0150266 0x1a040c286a1075a) (w 0xd741058567002a 0x45c24d430b84a6 0xc2c3fa84bf09f2 0x7dc3f288d104a6)) (q (w 0x1fa43f1800b0fe6 0xc9c0998465002a 0x7de0c8848d02e2 0x17d42ce8d631001) (w 0xc2e129897b0ae2 0x13e408b877f05b5 0x21bc42284bf133e 0x5440682530616)))))) (q (q (q (q (q (w 0x1ec09984650ace 0xb6e1ae8171064e 0xec2185c6550ff5 0x33b41858845030a) (w 0x159c16d86a1075a 0x82c2468171064e 0x1c216dc25306ba 0x1ec2b382db0b0e)) (q (w 0x4cc232867880e3 0x8fc49e839c85b7 0x1ac42fd85f1035a 0x211413b8836835b) (w 0x68c0d582a484ef 0x2e5c01c81dc8347 0x13fc07684f907ae 0x20044d789ff0142))) (q (q (w 0x2bc2de83b10766 0x6140d180350bea 0x187c09c81ad04ee 0x14b436585310c22) (w 0x11942b385d30c56 0x12340b8807b08de 0x7dc1ae820b0876 0x4cc038832705b6)) (q (w 0x68e24284b2806b 0x18ac311825d0abd 0x10ec09c81a30a56 0xb6c03880350b12) (w 0x21520d1c13308de 0x25ec0d5c86f197a 0x9dc0d18635101a 0x10ec246817108ca)))) (q (q (q (w 0xc9c16d81f70266 0x4e401a857100e2 0xdec1c980768347 0x1de30b81850762) (w 0x1dc4d7817709f1 0x20da03bc48d08ca 0x255c03b88450f3a 0x16240d184f71522)) (q (w 0x1c416d80350ae2 0x541ae820b03ee 0xc9c03d81330ace 0x340a01ac48d02e2) (w 0x6141d885bd09d2 0x12344bd880d0c2e 0x15c42c587fb1016 0xebc11289570a62))) (q (q (w 0x1c60b8856706ba 0x1de099846f15dd 0x5ec14e82a11335 0x121440089e70c72) (w 0x203403b83b10716 0xe74154843b064e 0x1ec2b3835d001a 0x56c002813308ca)) (q (w 0x1de315803500e2 0x198c41087ad0fb1 0x15c42f780af011a 0x186c31e852d054e) (w 0x1a0c34b83290596 0xec41f883ef0f4a 0xaa403b8635030a 0x56c002800d073a))))) (q (q (q (q (w 0x11942b3835d0c56 0x54246832700f6 0xd403881ef0266 0xb2c631407782ae) (w 0x2bbc2e8408d8d42 0x184430f808d02ef 0x79470d852d0bf6 0x1dc0e387b50b16)) (q (w 0x11bc2b3835d0c56 0x1c4099801500f6 0x4cc2328679006a 0x1c64de880e806b) (w 0xd60b880350ff5 0x2c25f87c91089 0x5441d87e3108e 0x12340b8832708ca))) (q (q (w 0x5da03bc0350266 0x15c42fd85f1041a 0x1fca046c48d12f6 0x2034246808d0356) (w 0x16743ba408d8d62 0x1bac0b085450336 0x205c308850f18ba 0x217c296813902b2)) (q (w 0x2342c382250016 0x1dc04d80bf150a 0x11942e980150c56 0x4cc193807b08de) (w 0x1de1ae8567006a 0x13e425b8075113d 0x198c3ee89af100e 0x12e422f4075891a)))) (q (q (q (w 0x13e463d83d70772 0x1ff4246899509fe 0x200440585d300ea 0x18d41ae85670a32) (w 0x2fc00a84650136 0x82419380350ba6 0x1fec099807b00ee 0x5c43fd403582e2)) (q (w 0x2401882ac80eb 0x1e140cc871e8063 0x124424c82f30756 0x205c757897b1d02) (w 0x20344b7886f10d6 0xda461183f11a06 0x236c002800d073a 0x54c2b8858707a6))) (q (q (w 0x184c30c89f5038a 0x35cc4ab852d0d1a 0x159c1ae862b1c1e 0xc9c03d813308ca) (w 0xc203bc075006a 0x35cc3f586130856 0x159c01a807b1c1e 0x1d403b826b06ba)) (q (w 0x13f42018e3c8063 0x1b404440358d7a 0x4b44ee81f30482 0x1de25f8a2680eb) (w 0x135a03dc021057d 0x2e418f40898d3e 0x2364758749089e 0x27e2099c98d17d9))))))) (q (q (q (q (q (q (w 0x126424881d50626 0x304408e8319066a 0x56631f82ef1156 0x177a0b8c4bb04dd) (w 0xbb4115828103b6 0x8ac31e84a082ef 0x152a0bdc9890af6 0xb8c26984691a62)) (q (w 0x6661eb89a4830b 0x20aa0d1c46b0f0d 0x34fc50a41ab8c76 0x34fa0d6c2ef04be) (w 0xefc5b741c58bfe 0x71e24b82ef0f3a 0x14a20eac5b30bcd 0xda432841dd83be))) (q (q (w 0x11a408188fa83cb 0x40e0d383810d52 0x83a0d3caed0a91 0xfac1f341ef9c5a) (w 0x4048841483e7 0xacc53d41f784be 0x1b0c031420984d6 0x222c08e89848417)) (q (w 0x83e42987f110ee 0x3b0418983191c15 0x18fc4c4859f144e 0x16a426283e4844b) (w 0x2d435b422b87b2 0x24ec40540b18162 0x9761be81868483 0x2632137c475129d)))) (q (q (q (w 0x1d941d589a90632 0x9de08f840302e2 0x1b52140c4670a25 0x1fda14ec6290bd2) (w 0xf3c5c641bd837a 0xa8631489df1182 0x20220a8c1510fed 0x33a400442a793b2)) (q (w 0xab651a87fa8553 0x200216dc46d1051 0x354545430b9436 0x2406580f0863f) (w 0xd0a078c2bd0252 0x3c4339862d166a 0xb0415e85370252 0xb06531830a81e3))) (q (q (w 0x4c185824f14c5 0x1d7a009c53701e2 0x11d415e81351512 0x93e001830a81e3) (w 0x2cfc1bdc2bd1225 0x1fe21c5c01305f6 0x2121c9c7d1118a 0xaf44048393002a)) (q (w 0x4c07889df1016 0x8a409c87f7042e 0x1bbc565838b0672 0x93c1bd82bd05f6) (w 0x21612787ff0026 0xc6c745808b1d01 0x1fec25f840511ae 0xb94185880d0f86))))) (q (q (q (q (w 0x27740fc89df1016 0x15cc14a86668117 0x21ec41e863f1d02 0x202c172830b0116) (w 0x4c078808513be 0x2022042c2bd13c6 0x4c17d82bd186a 0xe1a042c129010a)) (q (w 0x315c246893b0c5e 0x21419e89df1016 0x2754291408b8026 0xe1a114c6670cd6) (w 0xb940fc8229091a 0x202c40682a70c5e 0x22c042833d13be 0x4c16089dd0616))) (q (q (w 0x3532042c0f11006 0x26d431a80af1472 0x22ac333880d0c7a 0x1234467408b84d6) (w 0x202c18582e50116 0xb044ee81b113be 0x4e04282bd0026 0x20fa024c0490fed)) (q (w 0x6e43fb4085802a 0xd1c30b87ae8117 0x139c40d40f189c6 0x153c1b48c7e8363) (w 0x6e631885b70652 0x2d3a114c13f12d9 0x93e2138ccd113a 0x3dba14aca650fb9)))) (q (q (q (w 0x136c0898a8f00da 0x9ac14881c31e22 0xa5431a8681022e 0xa9e14a811d1006) (w 0xe045ed843304b1 0x274434f85010426 0x136c31a81cd1506 0xec4082834c8427)) (q (w 0x7241c084a90946 0x72c5018110820b 0x44408282128223 0x2902088c00909b6) (w 0x35c088838108de 0x70c26d80e101ba 0xa5408e82a71006 0x20a088c1170656))) (q (q (w 0x7e40e68619020a 0x16742da89d11a06 0x5ec7b685750526 0xe044048573045e) (w 0x45c0e188051016 0x26c29c86350d02 0x19f413580ff0012 0x24c3fb8e0d09b6)) (q (w 0x11142ba40838222 0x20e04187dc8127 0x3fe06680e101ae 0x2994082c9951005) (w 0x23cc1d840ff81fe 0x43c04183810202 0x70c45c84db022e 0x61407f81050fba)))))) (q (q (q (q (q (w 0x3fc1358d13020a 0x300a041ca650222 0x4207fc8030566 0xacc08b80cd1a72) (w 0x22ec1d840ff81fe 0x44c26c84cf0702 0x1814309863b005a 0x45c06e828f0546)) (q (w 0x29b2016c0ff020a 0x18ec0c6838111ea 0x37614782a3151a 0x3740708a6f0701) (w 0x9ac0c888ab091a 0x2206ec6590656 0x38406b83810866 0x2404f830c81af))) (q (q (w 0xe0421989a711de 0xa3c30286130c76 0x23ba04fc26b01ae 0xa3c151818d11ea) (w 0xa2417280dc81af 0x35c07083810c5e 0x196404f87f704d6 0xcc40cd40d78656)) (q (w 0xe04317828b0272 0x28fc68f80e102c2 0x196404f87f701ae 0x3fc082832b04d6) (w 0xb6041880d005a 0x117431d80e1051d 0x192a016c02d1016 0x70c455809f891a)))) (q (q (q (w 0x20c4068105065e 0x16e452a40d781fe 0x23cc1d884d906f2 0x2024212846f05ae) (w 0x4141c081c3022e 0x37607f80d7100e 0x201406e832f1419 0x203431f88070136)) (q (w 0x265c60640dd8106 0x370c35e41118afa 0xc641898e0b0e32 0x18fc74c8d250222) (w 0x5ec193880482f7 0xe0406e82251012 0xac43fb80d71002 0xb4041880d132a))) (q (q (w 0x12b4325402d81fe 0x35e325845c8107 0x35c25288af0761 0x202c22e80e10106) (w 0x3fc08281c3005a 0x24ba016c0ff0fba 0xb52041c41f0ace 0x2c23e40d78c9a)) (q (w 0x5c457340dd9076 0x15b43fb40ff965e 0x5ee00987dc82e3 0x13820c2c4e50709) (w 0x18543e341c38c6a 0x1a600180688393 0x17220e5c63313ed 0x138c55041f988de))))) (q (q (q (q (w 0x9662348a4c8427 0x3a1214ac26b1205 0x18cc52e42a788da 0xb063168a2c857b) (w 0x312216ac2ef0a11 0x5410442fb8b56 0x8ae1b5822a8413 0x268a00dc5110035)) (q (w 0x91c3fb430b8cc2 0x92612487f6848f 0x1fda0a5c14b0fed 0x9443fb423b8476) (w 0x94e12987f684a3 0x1fda186c5690fed 0x158c3fb43278ad6 0xcf62b287f68673))) (q (q (w 0x1fda15ac2b50fed 0x8fc3fb42bb8576 0x8f611e87f6847f 0x1fda02ec05d0fed) (w 0x14c3fb405f80be 0x13602687f680a7 0x1fda0a7c14f0fed 0xac43fb42b98572)) (q (w 0x5e60bc87f68563 0x1fda0bec17d0fed 0x6043fb41838306 0x5360a687f68303) (w 0x1fda0a9c1530fed 0x5fc3fb405780ae 0x6d60da87f682ff 0x1fda0d9c1b30fed)))) (q (q (q (w 0x6dc3fb41bb8376 0x62e0c8818a836f 0x5720c6c1910319 0x6440ad415d8322) (w 0xb260c882c882b7 0xb2a1a3c1910add 0x64416142cb8322 0xb0e09c828c8323)) (q (w 0xd3631681510a65 0xdae236805f073d 0xdee42780151091 0xe1641b817f0011) (w 0xe2e13582b31535 0xe4e0c082b50545 0x14721cec62b0a69 0x8410543ad92b6))) (q (q (w 0x1ca447f836e8417 0x1e8c05086c30d7a 0x1ab21dcc07b0042 0xefe27f83d708f6) (w 0xf662f5897b1179 0x22021f2c01b1049 0x17c0dd43e793e6 0xfd615a8d1e87df)) (q (w 0x103631d82b91c99 0x394165826b17bd 0x17144d5440f908a 0x11841c7845a8827) (w 0xd1615d8344871f 0x8fe124823f0399 0x17a20ac4970f39 0x109607a80f30322)))))))) (q (q (q (q (q (q (q (w 0xf76002847307b9 0x10a602f81710741 0x10ae0c082b51441 0x632218c4d510b1) (w 0x14fc4df406b80d6 0x37aa219c0b918fe 0x31c7d1443b80a6 0x1116707839c887f)) (q (w 0x1fe224807f10bd 0x2222ac1811b19 0x6ca230c8f90092 0x15cc18541b38296) (w 0xfac51282ce8617 0x12242ae85150422 0x268a108c37d0c6e 0x9cc46442cf85de))) (q (q (w 0x3dc02a804b0012 0xddc16e446781aa 0x4e454e42dd9152 0x29c6a9885a88f7) (w 0x121630c84068907 0x30ec47a818d0549 0x18d4159826b0716 0x16745c4418d8026)) (q (w 0x1b6224dc299090f 0x53c4f8410b8216 0x3440bf8f70893f 0x14540a989c481a3) (w 0x254c14444a185be 0x422252c62f0882 0x291415184b702c2 0xb440ad41098b3e)))) (q (q (q (w 0x73413883f482b7 0x6040dd82470476 0x9c411f423b867a 0x9c615c840d0376) (w 0xb461ac85671069 0x24321fac14f0509 0x149c43c440d885e 0x6f40c7808a8953)) (q (w 0x63e1db8dc88117 0x25da1dbc151150d 0x80e10e82fd0406 0x2412380530365) (w 0x187c310827312ea 0x10ac06881810c1a 0x3abc5b940d191e2 0x113a0d9c5730cea))) (q (q (w 0x2572123c45107b6 0xcf42a843db8af2 0x10ac0c085c50c3e 0x1cca068c63101a2) (w 0x2bc2256c18105be 0xb4159826b05aa 0x2ee25f80ba85ab 0x2412259cb31055d)) (q (w 0x94c1a244bb8c66 0x1a143e682a4898b 0xa52267ca3304d6 0x258a14ac9dd02f2) (w 0x18a432680d71752 0x163425d87fc89af 0x1374216878e8977 0xb6e02f82da89b3))))) (q (q (q (q (w 0xaec14244e391e2 0x18a44ef867689d3 0x13ee1168e4e89ef 0x17ea284c1031091) (w 0x144e186858b0492 0x147618681510a61 0x148e48c892b0011 0x136467a80ef0115)) (q (w 0x33ec056835b096a 0x10a402f837f121a 0x11a431984d302e2 0xe12056c939083e) (w 0x330460940ef84e6 0x23c46b0435b8882 0xe162388ce286ff 0xe1439589e50a0d))) (q (q (w 0x1aa1c2c471026a 0x10ec230406b80da 0x11c409a843f056e 0x10a63228670856f) (w 0x4d423883850e56 0x141c2518d30826b 0x136c1c2c46f0a16 0x16540a6852e887f)) (q (w 0x14c004414d8c4a 0x7c40de40498092 0x139c203405383d6 0x29943fd41eb8c6a) (w 0x1f6273807c83e3 0x3ba2203c2b114d5 0x125c0d6444183a6 0x18f40ec41ad838e)))) (q (q (q (w 0x3742230c32f0d22 0xb43f144b586aa 0x17945c444d9823a 0x14741fc8617057a) (w 0xfe618684e7069a 0x1c144f68e930edd 0x141e38587310622 0xc821fcc34f07f1)) (q (w 0xdb42a143219616 0x147620387fa86db 0x68a293c6690e09 0x134c15c80d51402) (w 0x25cc40545298c66 0x202c25d88048a57 0x14c603e87fa8977 0x356a29ac2e51755))) (q (q (w 0xae423345378c16 0x1092233c46d0ff6 0xa4429fc46d019e 0x22a432685368a87) (w 0x20240d6880b06a2 0x119c23687fd0a86 0x92439745379006 0x2a7c15e8a09169e)) (q (w 0x1a640b8846d019e 0x119c3fe81ad1016 0xb720d6c8030a6e 0x6b436f42dd88da) (w 0x119e29487fa835b 0x14fa294c3911015 0x201c1488507022e 0x6b423380a50a52)))))) (q (q (q (q (q (w 0x119e69889da835b 0x1b7a283c5cb1b79 0x142a0d6c7fd035a 0x141c234841f015a) (w 0x2b6269869f191a 0x1ffa283c6b500f9 0x1ec40ea41ad835a 0x6b60d6810683ab)) (q (w 0x142e39884ef1a7d 0x1ffa29bc57d0f39 0x142c20841ad835a 0x142e385825f13da) (w 0x324045814f0011 0x1472064c1b501a6 0x6bc20640d3835a 0x11b40678a9f1152))) (q (q (w 0x14fe0d681af836a 0x19a40618c9b0e39 0xc542888bdd0aee 0x37c1c745438036) (w 0x49c1a687eb0012 0x37e193861f0c42 0x37c0a886290519 0x2e2453381b681bf)) (q (w 0x17406f8963047a 0x20143e1832702a2 0x19346ad863309ce 0x39ac0a140df8c52) (w 0x150c33487070186 0x144408287dd0036 0x34c0d6853f01be 0x37e40388031016)))) (q (q (q (w 0x125c0da847f054d 0xe3e24b86da836f 0x1f8223fc1b7020a 0xdba29fc51102de) (w 0x50c08e8703062a 0x19ac29f82f10fde 0x6dc23f8b750ae6 0x37c401849717d2)) (q (w 0x202206fc0d3035a 0x262a0dbc80b12e6 0xa140de811705ca 0x54402f81b5054e) (w 0xa9e43f87f1064e 0x11b40da80c901ed 0x374223fc29100be 0x13fc1eb88bd07f2))) (q (q (w 0xc340874d09f2 0x11fc3f68105092e 0x3742153c2a702e2 0x31ec1eb88bd074e) (w 0x4744c786950e9a 0x125c0018681054e 0x6be0d787f0854f 0xfd422c840d114d)) (q (w 0x17c23681b50192 0x1c7c3ae81d4874f 0x1fbc288868906de 0xf5c1df82e5074e) (w 0x13e427f8c7b096e 0x1a0424b8be90006 0x75614881af02e2 0x11b40da80c901f1))))) (q (q (q (q (w 0x75408b87dd00be 0xa9c14881af02e2 0x28c1f288068193 0x125c15380c9023a) (w 0xcfc57a40c9836e 0x2bd207cc3350622 0x6c07c82f105d2 0x200a07cc5110d12)) (q (w 0x34c0d680df0192 0xf845ac83c28193 0x34e246848f117a 0x32608380c90ff9) (w 0x3243ee81b512c9 0x27f42f140df835a 0xa320dbce770526 0x15c4316852f0c3e))) (q (q (w 0xb9417481b703ab 0x6de393823311d2 0x1234119c34f0871 0x108402e864b0746) (w 0xc540db42a788d2 0xc9c0a882a70f86 0x19ac04f87c2836f 0x2f747b6853f0e4e)) (q (w 0x6dc40388050ae6 0xe4406f851d1016 0x27e3fe81ad0192 0x6b40d780ad0fb9) (w 0xaf42898804815b 0x202c3fe880701f2 0x96408b84070ff6 0x2b4404841f0d3e)))) (q (q (q (w 0x3240d6809f0722 0xe5c0298598813f 0xc9c1a6852f06b2 0xe02029c62d02a2) (w 0x138c04fc7ff013e 0xec2056c0031002 0x1eac31281cb01ae 0x2b436f40c98d3a)) (q (w 0x37e0018866815b 0x17f462785a106d9 0x19ac333857914f2 0x3e624b8b6f0dda) (w 0x6f2064c9df0191 0x1f0a0d6c25100ba 0x6be12087dd1ca2 0x200a0dbc2e503a9))) (q (q (w 0x54406481ad035e 0xaec0098809064e 0x12c20d6c09f015a 0x1a7415088c10396) (w 0x6f611c8804835f 0x2b415d88091016 0x6b40d78803013e 0xaec0f3809f015a)) (q (w 0x1ffc083809f015a 0x6be24c8ab4835b 0x37a2056c0ad0ffd 0x75602f88f108ea) (w 0x37b20f3c6a10989 0x27742df8c8713c2 0x79c11cc6a119da 0x6b4056817104a6))))))) (q (q (q (q (q (w 0x34c27f409f813e 0xaa2056cb2709fa 0xdf419e836b06c2 0x2422069c8d30306) (w 0x10b413a800902a6 0x18940a683b1039a 0x60c28a833d1142 0xec20a6c8d302fa)) (q (w 0x11b45fc82131242 0x54e1be833d00be 0x41c04f80a70fba 0x10bc01780088307) (w 0xdf412e8a2f125a 0x952017c46905c6 0x12c20d6c54117f2 0x2d4c51480d709ba))) (q (q (w 0x202c34e88190c4a 0x3ec062804881af 0x3c41d841e781ea 0x3c62db86a10916) (w 0x53213ac33d005d 0xcf43188515192a 0x18b41198532829b 0x347a119c51502a2)) (q (w 0x60415242a18302 0x18c43fd826b0562 0x27a153c183013e 0x15c004433f82a6) (w 0x174636434d809a 0xd661a787c3086e 0x1d9406181dd156d 0x104c4b180ad07fa)))) (q (q (q (w 0x2c9c1ac8b1509ce 0x11243408995062a 0x356c402837d067a 0x27c0a686290c9a) (w 0x20240c182a7067e 0x2b640588030ffa 0xa4a0a6c2df0465 0x1bfc39686c1043e)) (q (w 0x39dc3358e6b0286 0x2dd45b785730a3e 0x125c5f487ed1b36 0x1d444c884b48467) (w 0xff41b7871f1202 0x263c18a874d18f6 0x125c5f48233023a 0x27c0a681531012))) (q (q (w 0x1ce20a9c4970306 0x50c119c2f50e06 0x147c33586431cd6 0x2dd45b78573138e) (w 0x54c429814d109e 0xa9c0c1809f092e 0x2c12056c803015a 0x139c194414d8c62)) (q (w 0x27c05685b7180a 0x35c04f40ad820e 0xa7440540d7815a 0x60c15d863101ae) (w 0x7a206bc0ad013e 0x14cc0298c95079a 0x14540a8862d0a5e 0x19640de837d067a))))) (q (q (q (q (w 0x2b415d880901ae 0x3c2029c09f0306 0x1a842db833913c2 0x14c40140d784a6) (w 0x41c04f80ad01ae 0x14c13a809e80a7 0x1b82029c7ff0702 0x51204fc0ab0f12)) (q (w 0x1c7c7b68e8f0ae6 0x1b3c398821f0e12 0x2ae177811d1b26 0x27e0a081f7013d) (w 0x2b638684c70d79 0x35e372870d1439 0x29f40a6823f1301 0x16dc31884db13a2))) (q (q (w 0x3c634f84cd0672 0x5f4036823d0429 0x11dc056406d8b8a 0xc5418880ed0e32) (w 0x2b605c811911d2 0x72208cc3e31a05 0xa8c4648b890082 0x2e242ce81aa8083)) (q (w 0x1fec236864d09ce 0x464020414d900e 0xb2c3fd80e109ce 0x19341958053029a) (w 0x14c2020c0031002 0x2b8a08cc32b0d6a 0x190c001886b1dca 0xd2c333813b0bfa)))) (q (q (q (w 0x464405849705de 0x46602080530d02 0x46441e807d01bd 0x10619580410d6a) (w 0xc4409d80190b5d 0xc5455486d71c9e 0x14c0208807045e 0x2cc43fe40419012)) (q (w 0x1f600188010082 0x212c06fc507106d 0x466001807d0082 0x4a406784851151) (w 0x536273846d0c66 0x44c4c9806b13a5 0x1ae07081eb07e6 0x1ac08b8c4502c9))) (q (w 0x139c029880b092e 0x1f4020814d0e4a 0x44e00188010232 0x303c5bb827f120d) (w 0x126a08cc4970812 0x116c22c861906d2 0x11b4273814d8c66 0xa9caa9015e))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,712789),(3,1040455223477985427),(5,16980287575),(8,79171347292193),(9,12953264180),(10,15369674905),(11,4685981958108659130390),(13,463926289104052231),(15,8412152194057900466201),(16,391835709717291015),(21,70126147119328882568233012),(22,100609676443681),(23,1148545463832289495),(24,16175112405),(25,972891881876021383),(26,309514329482564497871313444870),(32,631421964071232014725897789493),(34,572010484829167641),(35,8560329696077518348423),(36,84122438541352),(38,9195020328),(39,972861642219069573),(40,7969952820925654245509),(41,17114497064),(43,9195003944),(44,8302007723402040770693),(46,9731907624),(47,10268778536),(48,508963388110790697),(49,14905541204447678767136),(50,62871669612198455084646532),(51,247720521641435143),(52,8322342999),(53,631421964071223009182487937065),(54,1148544910317723688),(55,572019281995980887),(56,2576175541549400078894363406999606),(57,140204713058517),(58,8154397735417671721012),(59,4686036006804967399511),(60,67102983830884593691656326),(61,15089828494601804316697),(62,631425893449107671948263596085),(63,1139494275454263349),(64,490927547849539630),(65,1139543212849668321),(66,959366786456518710),(67,572010484829118496),(68,140203907621071),(69,574473698252265853157117050920),(70,172882053656816266858485599610926027620377),(73,2555893129225812757668107198496809),(75,110621398517234025747955790),(76,15101255893),(77,127008962437172),(78,139652204838999),(79,2069055868850246566422063412977688),(85,309519165554809381203885752345),(86,309515840639771474809231450129),(88,213858702794775),(93,4685936918815997894663),(95,106115153920052),(96,387322763637047302),(97,14905478154053365456928),(100,9408979014206107426868),(104,9408879915220948164648),(105,1040457422433624104),(107,119989651124402333099032600),(109,999917878961954963),(110,139102583701558),(111,631425591217625741744061022262),(113,118209782145156),(119,475424290046519946943859703848),(120,1148550411634614312),(124,309519165776228874477889880082),(127,2576175541549399997815824071360544),(129,16980385985),(130,123155503390753),(131,1753173),(132,534855083523314625403381751911),(133,631425591586592153363446767767),(134,88859811120687052333850660),(136,563017030543646797),(137,42374010713469195588812390416886710325),(138,46181099167750),(140,190836126833150887754144557624337485601024140013543462),(144,72846340961463739788607638),(145,8560248631284225745041),(147,12013690932),(153,123617277034373528068292625),(154,9445818456958840610969),(164,1013430323420250259),(165,95118829854760),(166,631416523388494348350445248553),(167,90718635196456),(168,125905154768936),(169,77076953789491676522651689),(170,125905692565556),(171,15369674776),(172,4686035998006323879961),(173,5152328796552643804226143910273065),(174,1026915284114505769),(175,15101075568),(178,10805051408),(179,972883634666340505),(183,508963389318815791),(184,16175145000),(185,1040449725516931225),(186,459410047710330919),(187,4169459592355054501933),(188,100617059360808),(189,12952436760),(191,100616522227752),(192,127005875298344),(194,118761685901447),(195,1148541614467727558),(196,9408924972660920164535),(197,819750800901324841),(198,5172638440232180370413454520385577),(199,38084705520616069168504910),(200,864792845494951977),(202,76171329655755786063356114),(203,1013428675763691673),(204,8275532637153315603952261388664876),(209,8302034750498168823961),(210,1044953874766004359),(211,67103352950386161659199511),(212,34156250045217882449068076),(213,8191327264456334753895),(214,42374031000832675165842042946449629337),(215,563012082338471968),(216,1148550411634532545),(217,38085775512841533916618798),(218,101715093651496),(219,8560320664683168636980),(220,631422266376505425373113540633),(221,8560118009300832550952),(225,140754602909879),(226,563017579560869933),(227,4612140935321771057205),(229,140754602909911),(234,123708011388968),(236,563017030140862524),(238,55529901105197),(240,141304224686144),(241,14905541237437054328885),(242,123709487784007),(243,972878685320454184),(245,631424986754742956026634698902),(246,125909182677205),(247,14228324405),(248,140198000640052),(249,9076843046387410673871),(250,139652339761278),(252,1153045213960839328),(257,4612194980714175127593),(258,1783461190459383852),(260,73752444949299558396117044),(261,314463066513378650913555816466),(263,623994323614014656020375576624),(264,76775645023141755679858834),(265,1148544913069760719),(269,69826572550191),(272,144128933447737351),(274,4686036006804967317569),(276,4612172462716843630633),(277,572025879065714767),(281,10810080291108946346028),(283,18610956671574681050394330355585982482),(284,77077913376017366998450228),(285,8523265057949247143976),(288,138552692973661),(289,1139543212245393585),(290,109412614987874),(291,5839118358),(292,132503030833192),(293,1035888394213187625),(295,1139529467410686151),(296,106114751537192),(297,132504104607784),(298,16175022289),(300,1153061707440644256),(301,15369674838),(302,1148544913673740498),(305,17046183991),(308,436884902009708561),(309,12282388532),(310,37783101318059662709833774),(311,140203907621017),(312,596757224566015142690160705576),(315,4686035998007196393489),(316,4685981960860659458085),(318,1085494519158989007),(320,968391030826533017),(321,1085494519158644788),(322,103366442385460),(323,9002857885867223318580),(324,1098981675520901172),(325,1098979476094877748),(326,1098981675118133300),(327,1107986675685048372),(329,62129655373872),(330,9076667382909312073768),(331,1148555359436914863),(332,495452588557656105),(335,70126147164364874680680500),(336,1040432681274720296),(337,101167352037526),(340,1040449721691324548),(341,314474553079579449162203340806),(342,118210452439092),(343,139103255052384),(344,101717106917416),(345,101717107744820),(346,106115288719400),(347,8301994206005082398760),(348,101717107744808),(349,106115287646248),(350,1153061708514386092),(351,224853684854790),(352,8560320682280388689972),(353,1098981675117215781),(354,864792845495762997),(355,1103503968993730758),(356,864792845495762985),(359,65289853135170858824146985),(360,1085493418774864008),(361,2140070034721820958738),(362,604170053172779642070829006889),(363,8302021240249244057760),(364,100615448477828),(365,968380035106021416),(366,140202162618521),(367,128108608659496),(368,563017031214342189),(369,127008694296791),(379,13429734148748914237484),(381,572013784303329327),(382,563012083211083824),(383,139100906020916),(384,37781071932996831668412441),(385,139102651064503),(386,7969822202789545181316),(387,66498890031612335116984456),(388,75566940623001156504936500),(389,65289853135177458309832745),(390,132506789388328),(391,9445746397715198877729),(399,1108003718115303476),(400,4648867768840420180012),(401,174830805057590),(403,15638241320),(406,1085491218207932468),(411,9003074084491283415236),(412,132506789404712),(413,2072663),(414,15638257704),(416,31131979893586225677877256),(418,9445602263833277530152),(419,1080992019110461481),(421,563000534983155748),(422,9799016488),(424,10805780496),(429,9003024536647971258574),(433,218258897035287),(434,463918594066161671),(435,70126110225840185393381574),(437,8560257632985922347048),(439,14610384306913283522592),(442,68725651152941),(443,14430101657),(445,864775247806234688),(447,9445746381770133282856),(448,1753300),(450,1153045214564884640),(451,1098999269652955289),(452,1040450275608510599),(453,959370087005102132),(454,596759038729724023150615117876),(455,309519165665534892638338474016),(456,140204712927447),(457,1040437629076815912),(458,990910679573209225),(462,8707894651364685938852),(469,224306412503116),(470,250090185171618744657963720740),(471,132506520756388),(475,1031425482018947112),(476,20771459279436133337009946452033798169),(482,4169455097550714748936),(484,633901773896676373164203933905),(488,8892380099902751432838),(490,572019282331312175),(492,309517654397570906560058212428),(493,37783101318059662709506054),(494,70126184003809827041116293),(495,1405099412452937610715205953208171797389082662),(499,9298185902041758228518),(500,118759605141657),(502,508967235126427693),(503,8560118009300832690216),(506,846777893941313576),(513,563003284902903825),(516,562979093835259945),(517,101553901355201108105232400),(519,5111699592372379044828098356125721),(520,3468379745208156700696),(522,4612172460519162650677),(523,1153045214564884685),(525,15053106167432971141196),(530,65289078628657383282491445),(532,77379554494590914934702240),(533,9408879915220948369448),(536,1013432525932642388),(537,3800475183379724541977),(541,68009936535594184767217704),(542,8117540287063797563444),(543,1153061707440627872),(544,62127776178221),(546,8707894648066151055524),(547,77380587588826834210062549),(549,999917878962077875),(554,8523224524996871905320),(556,999917878962077846),(558,2072790),(559,33853944789827131569438764),(560,5192928282311991996142401607966753),(563,1013430877068910752),(571,5838544903),(572,10805780576),(573,851271047671849061),(574,117661972742198),(577,8449617710279448502297),(579,1148555358832877679),(580,130857387729111),(585,37782363340203724858834988),(591,7859137218253643218984),(592,1040457422299242536),(594,534854480019640028914347098164),(596,123153624596567),(598,1040457421293019176),(599,117661972824128),(601,1148557008234356832),(605,9408924963307889918016),(612,866596112242166784197556568142),(613,9335137994714264141876),(615,633902378211998691249024852020),(616,69822218027972258880102425),(619,77380661434359820882386996),(620,5608247083309310836769),(624,140754603131099),(625,118210453250088),(628,869298093181796392),(635,9445872513899807907892),(637,3800322043399268081672),(644,1139534415010627648),(645,20771215915286340538450540156099559448),(657,8892362091552159506578),(658,3800484171886006312966),(659,3136239256745925615622),(660,140202833797244),(661,140203907539068),(666,9408924968810079191101),(667,4612140932572455116853),(670,140202699579596),(678,463926289976598566),(681,33551454981413505302192172),(682,10268852361),(683,140202833535100),(684,4021822604766240997454),(698,4612194985665198825513),(705,7969952775290217078844),(711,215419098289421144135301373970),(713,31133049836269897246769168),(715,8560329700476303057032),(717,77078319244940828349309135),(726,831929559901757939104627564577),(728,15089896067288852135955),(730,38085258954455229361668140),(733,218258762801158),(741,1148557009375387855),(742,828762947890896966),(743,9408924967162288283820),(757,68726725288027),(772,1148552611329007782),(775,132506252402881),(788,16980549684),(790,16443547700),(791,16443416628),(803,1002769818758124531896023425049),(804,1148541614803255489),(808,123709488152729),(811,33853944789815585354924076),(813,12953329760),(815,224855832338438),(820,222656809082886),(822,628947897750361596845895565510),(823,572025879736918108),(828,16980295893),(829,9372026980363983839438),(831,623995533130310267332200112324),(834,1148524020133584948),(836,6913040431),(838,1099010815599329485),(839,1040453574210543748),(841,140754603065566),(842,563003286044188704),(854,309514329667076999896604573728),(857,4612140932571314167849),(860,69825095983126),(861,26373931014),(862,26642366470),(863,184665178586136593),(864,213858904293420),(865,27179237382),(866,37783101264014814826610694),(870,3252489),(871,15053106176229332672544),(872,3350793),(873,4685981958111276490793),(876,77078319285472674971369664),(878,288262265613172780),(879,10201243701),(881,4612176966318350024741),(883,218258695880773),(889,567488741514772519),(890,216195324652560409),(891,3318043),(892,68726053888055),(893,38083524775852071021019158),(894,3350817),(896,3219749),(897,3252517),(898,222105711337516),(900,3350821),(901,562985691240636452),(902,3252519),(903,4612194960922965811241),(904,8523409190731657134287),(905,311994743623349224523654709292),(906,216057927548972),(907,14646976032994075500562),(908,217707194990636),(910,222105241501740),(911,224854020571180),(913,74357239914028594380767382),(915,508942496047505425),(916,1819489987478298665),(919,9445818460806594298029),(920,562985691106353184),(922,123314012683421475182051360),(925,972894630654926900),(926,563005484933021741),(927,2990397),(930,37782658352987170354176022),(933,508963389520404559),(934,563003285440143392),(935,3219781),(937,999917878962077719),(938,1040449725718012039),(940,508929300431577105),(942,3252551),(943,972878685320454276),(944,3318087),(946,222657145061452),(947,571990691472113708),(948,217709342736460),(950,3800434650984487641106),(952,119861063303365),(953,9003096602489420095684),(956,3318097),(957,2535581002712844998079120905928741),(958,21104030014089462360109902238228889646),(960,3318109),(961,56630687506439),(962,314474553005990655443782287404),(964,213859374129196),(965,3318111),(966,9445872477611964604468),(968,1135030266232520913),(969,563009333223661605),(970,12214853697),(971,972895723387936791),(972,55617339782623201728381015),(975,139100905013300),(985,69218973125751846554542140),(987,563012082741321796),(988,117111210000518),(989,139103322153094),(990,138542827675701),(992,463924641380319239),(994,14429659281),(996,38388006895683750760710169),(1003,9408924972110560551062),(1011,8302025744948584349856),(1013,1044961022799028276),(1032,1153061708849987803),(1043,255046175609776619139333562386),(1046,74357940935342691024519315),(1047,959367885968556165),(1048,8302021240249244057753),(1049,1134990677303271477),(1071,139103657705574),(1090,8892375597403105501320),(1096,56631359103055),(1097,140202162692303),(1098,463909248217456662),(1099,1071984270166843558),(1100,1139543212245655728),(1101,4686035995257477693486),(1104,1139538264443338957),(1105,69827377741871),(1106,140203907473601),(1108,1148536666665402521),(1109,69827377725500),(1110,10268893316),(1111,123709488226454),(1113,959370087072161844),(1114,14631419981),(1115,140752589545625),(1118,4649007398023202455628),(1121,9408979012007419551796),(1123,119307280056406),(1124,1148519072331612310),(1126,977386682524008512),(1128,833201119059836952),(1129,127008962699430),(1130,1040450275608510617),(1131,69827377872990),(1132,1108009217821393049),(1135,9740317755818840760326),(1137,1112515566226948150),(1139,122060287959175),(1142,572025875844210733),(1144,106115288473640),(1145,15101239501),(1147,436900846203306001),(1148,7969822202790015082632),(1150,9445872508951536042172),(1152,3320765255823988736044),(1155,30239724216356),(1157,8523395679932774555780),(1158,118210855846020),(1159,69827377619015),(1160,6912786479),(1162,125909182669013),(1164,1085493419378417797),(1165,1040453574142926998),(1166,127008492937369),(1167,9408884439714383716527),(1168,1044953874564694152),(1169,140203236450457),(1172,972865490711134341),(1174,8560302679978654875781),(1176,1013430326977044532),(1178,116010826104884),(1179,9335137992517187469517),(1180,1148541614467260563),(1181,116556621946973),(1185,990909030104358964),(1186,562985690569449504),(1187,7084117213045512896536),(1188,5839134799),(1189,100615582834820),(1190,3689691127350883926025),(1192,118757524684945),(1194,572025878931587117),(1196,33854018585810625662386222),(1199,261234070107865094),(1200,623995533130310267332200071364),(1201,139100905914420),(1203,572025878663061551),(1204,32989040255012),(1205,9408947495606255362220),(1208,9408924968812025708757),(1209,140204713058519),(1211,454892702644117542),(1213,69827377856604),(1214,405370151186825285),(1215,8855464076159572877366),(1217,140204578291884),(1219,391843407506776071),(1220,563017031214440493),(1222,1842040971433844782),(1227,68727664648261),(1228,9076626847213527859350),(1232,563009333827764284),(1234,1010196855121254340687550840876),(1235,1098979476094951476),(1238,563012082606768164),(1241,122606351818844),(1244,56629546852399),(1245,508963389318750249),(1246,563017030140936269),(1247,30240126844950),(1248,125908847075475),(1251,563017031214735452),(1252,72846562326921515114274992),(1253,75566940623001156706558099),(1254,8523260544995784310824),(1255,436899747228942415),(1258,508960090381541455),(1259,8412152194060115058713),(1262,106115557081140),(1263,139101174472756),(1268,572024230469492830),(1269,14295203927),(1271,1148555906575171636),(1273,60480052568102),(1277,68725651234869),(1279,53332421566486),(1282,504463088360661036),(1283,504463086280081445),(1285,123709353992345),(1287,563012082606833700),(1288,118761551593565),(1289,139103053717710),(1292,1040432681274720431),(1295,572025879736991852),(1301,1022420481855488052),(1303,9408852906269715513494),(1304,463926292258414633),(1305,106115288719412),(1306,118210453495860),(1307,1031425481684066356),(1309,9445818439364641030196),(1310,9408924967160811806772),(1313,101167351799943),(1316,8191327264457341583492),(1317,454896551404675113),(1319,56631627399206),(1321,138003206545604),(1323,1148550411634450625),(1324,1085498367583903910),(1325,314474552378742799696000426028),(1327,8892371098751481725064),(1328,69826572320815),(1329,1736791),(1330,140200014716980),(1332,508929300297359377),(1333,1148536114828992564),(1336,8892371098751481217159),(1337,972891881875767367),(1338,9445881518900375175340),(1339,450409445995413573),(1341,604183655912805808054497099828),(1344,118211795263540),(1352,127008962683044),(1353,62127776047141),(1354,58034564336143889590566964),(1355,869296436532379672),(1357,959370087072415796),(1361,572025879736991845),(1364,463901001746030614),(1367,4612194980714644938793),(1369,563009333827960868),(1374,3579060193706555678737),(1375,3800290512154562715666),(1378,1148540514956067020),(1379,4575067281746565644332),(1382,218256749305879),(1383,563012082607079492),(1384,1108007568553975958),(1385,1837530776884428881),(1387,1153027620096835617),(1388,2361457992901419450412),(1389,37782916774043436552929324),(1390,563003285440167968),(1391,495452590638030889),(1393,567485442510143532),(1394,127008492937429),(1396,12885942327),(1399,138553499295951),(1400,508942496047636512),(1403,1004420927289540672),(1404,9445872508951535780027),(1405,37480722248671019093557292),(1407,15089819488501457166344),(1408,15089819488502061203481),(1412,1824027674583752780),(1416,68726725247027),(1418,53332421550148),(1419,572010485097603104),(1421,17047224375),(1422,140754603188439),(1424,1783495277937418316),(1426,8560302678877800636552),(1427,508960089911697440),(1428,572025879736918076),(1431,572024229395554336),(1433,14967038156),(1436,563012082606932016),(1437,1157494381789184064),(1441,463926291654434857),(1444,14430036070),(1445,1842002486916079634),(1447,119861197504711),(1451,140202162692279),(1453,8560320698225253294216),(1456,68725181653069),(1458,139102986625237),(1461,572010484828921881),(1463,68725986992196),(1465,567488741313462316),(1467,567488741514788908),(1470,423386197420032007),(1476,1148555359906676951),(1477,1004420926618452022),(1479,1044953874766020741),(1480,972890232742617221),(1483,4132476041012858945552),(1486,1148557009375445207),(1496,463924644199129120),(1497,33852284393686771224117264),(1498,67077122334770),(1500,1040453574210543826),(1502,46182978174982),(1505,200667583578181),(1511,255033179546539802133392465938),(1514,56631426162767),(1518,59380540940324),(1519,118209782366374),(1523,1148550409084174481),(1524,68725651284027),(1525,68726255394893),(1532,1148538315999994054),(1538,1148550411634622679),(1539,1135029716073300092),(1542,59380540940356),(1543,631423777164367615204283351078),(1544,563017030878896181),(1546,33853944789819433645621292),(1547,55531578957860),(1573,972878685320454279),(1582,12282159236),(1583,9076770979996407218326),(1587,224855966556183),(1588,125908847091925),(1596,563003285842878496),(1597,563000535318634528),(1599,47833453879321),(1606,9445818456959444811991),(1614,140202162692249),(1620,972883634733392008),(1623,140754603065569),(1627,1787984030600593445),(1628,70125593703468927250366550),(1629,1062977070777933988),(1630,4685909894469454929945),(1633,9445881507353825247377),(1634,9076798002144061571207),(1635,1080994217999245484),(1638,139102651064525),(1641,15101255815),(1651,562985691106394148),(1652,127008022667411),(1655,2597141),(1659,1108005919353659542),(1661,8892375602351109079176),(1666,1148557009039925461),(1672,30829748465705265861550086),(1676,2398324455052490883078),(1677,1144046262788145329),(1682,563017030409134125),(1683,1148550411634393254),(1688,15101280465),(1689,101167352037529),(1690,563017029805056045),(1695,563000534513369133),(1696,563000534983090213),(1697,47832447205383),(1699,72846562344937562689806512),(1705,15369691349),(1706,140204713058535),(1709,76473782561602588071436305),(1713,572025879535558743),(1719,423386198426525721),(1737,436884902009765913),(1741,68726255427661),(1743,563012080190726176),(1744,1837521980522930254),(1745,968379483134885942),(1748,463926290647785513),(1750,508966136890007593),(1754,47833453633555),(1755,98530332310453589293457414),(1761,51682885181459),(1766,9003002017000365547717),(1768,68725584339012),(1770,37782621594620758000287750),(1771,30239120080915),(1772,47832447107091),(1773,68727664713805),(1775,28588913082374),(1778,1747451634491162661),(1779,51682885427225),(1790,307043285955912527111399260236),(1791,563017029805154349),(1797,38386900045993434027507756),(1799,124809335447748),(1801,3763342978612457521158),(1806,108096287735357446),(1811,495452587550883862),(1812,495452587550908438),(1814,14227513369),(1816,3542193746401240399948),(1818,572024230469533775),(1820,454899300049502253),(1821,28588913123334),(1822,1783478785128718412),(1824,120960574496901),(1829,3763541157889266212870),(1831,463901001410486280),(1832,508960090381033489),(1838,122056999174279),(1840,77380661294669605875671081),(1841,51682885427219),(1846,4685909896117983789062),(1847,56630687752199),(1849,161082346160172),(1851,68726725238869),(1855,4612194981816908029993),(1856,69827377856572),(1860,255033179546553315131432206361),(1862,3320765255823653019654),(1863,68723436593188),(1864,572024229798355023),(1871,67076786413587),(1872,563017030879060045),(1873,3542193746401240424526),(1879,68726724976693),(1885,391843405828792327),(1888,563017031214809165),(1890,123315045795677840750624845),(1892,222109872169004),(1898,67627347927078),(1900,4575080794195117850668),(1902,309514329703916443748513726508),(1903,240189082819664412155060797484),(1906,6913015855),(1907,77078319285472674971312320),(1909,319781964573900807),(1910,12027736546106338050089),(1911,62128782958640),(1918,3689763192641973010438),(1920,1842028878282039314),(1926,10773348927599169290248),(1930,53882311630898),(1931,69827377684559),(1935,26391433519140),(1957,675609217633534004),(1973,88255274414896243519332390),(1974,68726725025851),(2022,77078319244922132490059878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97c34081191065 0x54c273816b0c66 0x44c029807d0082 0x24445bb4119900e) (w 0xc06080f90046 0x2aa412f84091cfe 0x202c43580a7014a 0x1a0400181130232)) (q (w 0x202403e804100a6 0x1f6259884c8083 0x7aa020c0411005 0x1fec0d180d50c32) (w 0x10426984eb08f2 0x11a40a640f98dbe 0x134c07c8aa9015e 0x532020c0530082))) (q (q (w 0x201a07ccaa9015e 0x66a020c3810082 0x44e3798b77043a 0x139c067891b0081) (w 0x46632181d88083 0x10436f415385d6 0x14542ae88a08083 0xc020880082fb)) (q (w 0x1f520c1c1f10083 0x5342178009009e 0x139c06788a911ce 0x18a43268d5b08da) (w 0x14c02081831016 0x33c463814c837b 0x60c0de887509ce 0x6f649180530892)))) (q (q (q (w 0x1ff20e4c4871c51 0x6f60208013037a 0x84c5fc8b910761 0x7a61be846d1216) (w 0x77c2c2873f05f1 0xb345c4859d0bbe 0x7ae1178af1164e 0x7ac28c801f0fb9)) (q (w 0x14c0de8449020a 0x139c401864d0082 0x16145e18b14820b 0x177c1fe81df15f6) (w 0x301c34941eb8bc2 0x146459381eb0b3a 0x1ad400f811d1b26 0x8bc08288790fe6))) (q (q (w 0x112402086810656 0x1ff2082c1bd00a6 0x1f74224801f0192 0x4140208053037a) (w 0x1f6405810500fa 0x62a064c0eb1c9d 0x122446985c51cba 0x804161819a820b)) (q (w 0x18f44e3838f15c6 0x12dc34886070c36 0x367c57884f905ca 0x2fa411786330d02) (w 0x18cc23041bd892e 0x196419586b5037a 0x139c029804100fa 0x394340894683d7))))) (q (q (q (q (w 0x38ec6eb41f18026 0x175c58841f79bbe 0x74714829b1c9e 0x5ac73081f70046) (w 0x4c42886b503e2 0x1964029804101ca 0x7c60f5807d092e 0x28c6ea806701bd)) (q (w 0x13fc28c83fd0802 0x196422487e5003e 0x2a5c53541f7892e 0xf41e242158fc6) (w 0x22f46ea8e7702da 0x85400f85190146 0x10041fe84490d02 0x5b624b84f909fe))) (q (q (w 0x5b44208a3314d5 0x153432181a882db 0x6a653b89c713e6 0x24401180e91c39) (w 0x176c71482991c9e 0x10e40d48e770baa 0x1014200849702d6 0x28c28c8efc8353)) (q (w 0x6a43f7801f00ce 0x13e427f83d70802 0x125c22481f702da 0x38a42eb8ada82db) (w 0x324073821d044e 0x21443f280df0193 0x37e0b684970cb2 0x37c0fbc0410559)))) (q (q (q (w 0x10403e81eb03e2 0xff40d440df80a6 0xb342208ad88353 0x5ac0d48061181e) (w 0x18624b86330fde 0x18440384970191 0x14c0f8816d01be 0x139c0f5807d0082)) (q (w 0x10140f487ca80c3 0x4c35a81bd09fe 0x125c32c80530082 0xcda064c06100fa) (w 0x15cc3f685150c5a 0x374473b834f0ae2 0x13fc1eb8401117a 0x125c224868109f2))) (q (q (w 0x10403e80610192 0x375403387fa8193 0x14641fe84010146 0x324268801f09fe) (w 0x125c02984490082 0x1fea03ec06100fa 0x247403040c9805a 0x1f94268883681bf)) (q (w 0x37c22484d903ee 0x14c020806100fa 0x37e06f87dc82db 0x5b414881170209) (w 0x37c00f807d00c2 0x139c02080530892 0x2bc4178852680c3 0x184401407d80ce)))))) (q (q (q (q (q (w 0xda430c818680c3 0x2bc26988950392 0x201a06fc4d3029a 0x11ac06784d3029a) (w 0x186414b8078820b 0x2364067804f0706 0x41448580050ca2 0x60c269863300a6)) (q (w 0x184095806108d6 0x134c0358052800b 0x2bc2027c7fb00c2 0xb24172806b805a) (w 0x24006828b051a 0x14141e5839b004e 0x10bc69883b10ffa 0x1a8c2258a2f058e))) (q (q (w 0xdf412e82e30426 0x14c027846904b2 0x1403084d30082 0x11a406f8806809f) (w 0x1e60298061009e 0x9c004800d1269 0xb2428283cb0736 0x11642178d310762)) (q (w 0x97417182130d46 0x1e4234825906fa 0x104029804f0522 0x36002806109a6) (w 0x182013c0050fb9 0x168c0d5404f8a52 0xba4178880715c6 0x13c3fe8af10ff6)))) (q (q (q (w 0x3408b84d30d02 0x13e029806108d2 0xa2402c80e30591 0xb9405780ed006e) (w 0x116422582c70762 0xdf4171821315e2 0x134c020804f0ffa 0x11a40068117000a)) (q (w 0x13e0298061004e 0xe44428807d110d 0x11a406f800d022e 0x13c0298061004e) (w 0x269c02c815c80f3 0x2bc0768037126a 0x112c163855d0762 0x974171821308b2))) (q (q (w 0xb2403c837d005e 0x104013804f0522 0x45c00284d300a6 0x4c40308469001a) (w 0x164048061001a 0x41a006c46901bd 0x3c32002c7ff000a 0x9e05880e90dfe)) (q (w 0x164a017c07b0d9d 0x101401a4041845e 0x39bc0208dd9023e 0x15d47b5403582d6) (w 0x1c244c682070402 0x4746c986cf05e2 0x15e43314041845e 0x1b143b685ff09de))))) (q (q (q (q (w 0x31fc6f38dd90536 0x2e44ff816b1cde 0xa6c1328b72809f 0x19ac0c7844e80b3) (w 0x15ec3208dad0526 0x18611782f11312 0x398c6da8eef06e5 0x8bc0b5816905a6)) (q (w 0x18438287610622 0x11dc36140798172 0x1c1403c8dd9033e 0x18611780b900c2) (w 0x1ae38782f100d5 0xc002852b1001 0x105409d8a0480f3 0x125c21c834b038e))) (q (q (w 0x14c00285d305de 0x5ca03dc80300f2 0x1a3203ecc050c3a 0x11b416e88a90c3a) (w 0xbc439e40af8c5a 0x14447728ae30163 0x1442080af107e 0x1f8c06787d70d02)) (q (w 0x2e2c24b8be9000a 0x1c247b540af8d02 0xf5c57189a50402 0x1a5428c82f10e9a) (w 0x275c6c9811d15ba 0x39da06fc49717d2 0x22f40cd8b15140e 0x13e457183d70402)))) (q (q (q (w 0xb427f8c7b0e9a 0x1a045f480df015e 0x125c02980050ba6 0x2be03c807b0892) (w 0xc06f8a650fd1 0x11f400285d30d02 0x1ec03c80af00a6 0x3b94190407b9006)) (q (w 0x199c1a585fd0276 0x2afc13f819a815f 0x2940a980af05e6 0x4c3f140af892e) (w 0x26cc51d40df906e 0x38e00286a1147a 0x2bc40381b10ff9 0x14c340807b000a))) (q (q (w 0x75c0a340af80f2 0x14640b0819b181e 0x134400f8a9510a2 0x38c4a38da315ee) (w 0x112402986810ff6 0x1d0438080af0c66 0x125c03d86810646 0x1ee401810700f2)) (q (w 0x640cd813b1a31 0x97c7278aa902d6 0x3a64b98886815f 0x2bc0748d551015) (w 0x2be03d800500a6 0x2b12074c0a505a5 0x1a645ce85cb09ae 0x2bc082c80b0c66))))))) (q (q (q (q (q (q (w 0x102432b40af800a 0x97c0e3841516de 0x5763c48de4829b 0x66c0ae82f11a81) (w 0xbdc335415d82d6 0x13fa0b6c49716de 0xcbc3a684f90332 0x1e2438f879b02da)) (q (w 0x5ce24b83150622 0x37fc31e8ee7100d 0x125c195815d02e6 0xc54057814d0cb2) (w 0x142e9807b0622 0x15341ef415d80a6 0x2b7c5188511149e 0x446f418382d6))) (q (q (w 0x19ac29080a90342 0x1b2424b833516de 0x3a7c05440018dc2 0xf6458a86410a36) (w 0x13e427f83d71202 0x1e243708001065e 0x366c24b83150622 0x125c224815d0162)) (q (w 0xc4418a80af029a 0x14c00285d300f6 0x146417881728003 0x1124000801f1b26) (w 0xc4418a80af029a 0x14c00285d300f6 0x12ec4004001820e 0x3a2057c0050006)))) (q (q (q (w 0x2bc5258977059a 0x2be029807b0002 0x5a436187470649 0x6fc09d819b014a) (w 0x1ec02980af0382 0x200408280010d02 0x302057c0050006 0x67c0528019014e)) (q (w 0x29420482d3137e 0x241a00cc25f02a6 0x1e8c3608709028e 0x199c0b686430f36) (w 0x8cc0a340b1892e 0x2c416686f30336 0x14844838b728163 0x199c5b7866b0c86))) (q (q (w 0x24414d40c1892e 0x33bc054409184ce 0xb34379809105ea 0x2c428c801f0182) (w 0x1d3c1aa40198032 0x19ac1de83250e82 0x6fc0e0849716de 0xe945b084c88153)) (q (w 0x1d1c3a7878b06aa 0x39dc21c83250e82 0x70424b80a903be 0x15fc55940a9837e) (w 0x125c00c80a9027a 0x142e986810892 0x2bc000807b00a6 0x1a32000c803020e))))) (q (q (q (q (w 0xa9200cc6170c0e 0x641f38161081e 0x68c1d888870fe6 0x186c329859d0b6e) (w 0x1a4442286930c32 0x1a7c319839109a6 0x4002808900a6 0x155c41d40198656)) (q (w 0x6600080030032 0x1ee19a830f0ccd 0x198c054c48d1919 0x51c38487a30b02) (w 0xba457182010336 0x174c340807b05de 0xecc31e801900a6 0x1a4432983b1083a))) (q (q (w 0x22434f84d30c66 0x201a057c0050002 0xba4571820113e6 0xec4057841d00f6) (w 0x18f4329859d0b6e 0x18cc26986910d26 0x4044869f0d02 0x660838019000a)) (q (w 0x142e9815f10a9 0x57c346884e815f 0x194c1d886170c0e 0x18cc26980890d22) (w 0x142e988010d3e 0x2c600080190006 0x27cc42084cf10a1 0xb34190820112ee)))) (q (q (q (w 0x2c4054866705ca 0x18f42ce80530d02 0x1a4c2db80af0d22 0xe4434f863309a6) (w 0x6400180051002 0x55440240198002 0x140c23582c9050e 0x174c60a8663091a)) (q (w 0xbbc125841d0766 0xcac148807b05ca 0x194c1d8880b083a 0x16dc303861b0c7a) (w 0x29d434986910b3a 0x1a7c319839109a6 0x200402980050112 0x21f203dc311062a))) (q (q (w 0x181c029800d0d1a 0xec434985b70c2e 0x18cc04486910ca6 0x1a7c001880109a6) (w 0x93429a400d800a 0x2b7c05488510cce 0x167431e8a7500a6 0x18cc34886930b6e)) (q (w 0x1a7c001880109a6 0xe44405800d000a 0xc00c807b1002 0x134c53a400d8002) (w 0x73c1c0869f0c66 0x60028001001a 0x1a0459d8b1d1015 0xec2006c0050ba6)))))) (q (q (q (q (q (w 0x185c329801f0d1a 0x1a443f785bd0c0e 0x214435080130d26 0x66319800500a6) (w 0x198a03dc25f0811 0x62054c66703be 0x1440085cf0db2 0x57c3fe40198cb2)) (q (w 0x2c600285d3015f 0x148a060c0130fd9 0x14ac00240e99272 0x2dbc5f486568277) (w 0x174c4018497082a 0x4ec11182190a32 0x4140298001000a 0x1d342054105800a))) (q (q (w 0x1de43cd816d0666 0x125c5f4871d0d82 0x86411188030277 0x8b400285d30a32) (w 0x416082800100a6 0x201c55f803b0339 0x1e6c0b6827f0b76 0x174c38c86c11766)) (q (w 0x41ba80a5000a 0xee24b805313f6 0x125c3338ed5100d 0x9fc4a6819c82bb) (w 0x3b544dc8ddb0872 0x7fc0fd8497014a 0x7ec0ff815d100e 0xee02980010076)))) (q (q (q (w 0xec3fd80e30ff9 0x41400684970a32 0x32420540a59006 0x71c6cd87290ef2) (w 0x8b424b813b17d2 0x200c064c2230432 0x142e9805300f2 0x2ed440341058002)) (q (w 0x2acc1a5865d04f6 0x125c029803b027e 0x1a0407189468077 0x37e00f80df092e) (w 0x200c00180530076 0x20040528105001a 0x5345b9400d8006 0x125c1ba815303fa))) (q (q (w 0x4ec0c188068077 0x125c1ba822d0432 0x14c00285d30002 0x2ddc08c40a58d02) (w 0x125c1ba81fd16e6 0x200c0008681014a 0x4ea006c00d00f2 0x125c1ba822d0432)) (q (w 0x194c3b983b0814b 0xfec4e440e38c0e 0x12dc26e84f50762 0xec42c58d46820b) (w 0x1b64329898301c6 0x19643fd8189123e 0x125c2ad827d020a 0x410b800d0b6e))))) (q (q (q (q (w 0xc03c8801000a 0x20dc03e87e481c7 0x1a842b085f280fb 0x2acc053857100fa) (w 0x16dc10b8805027e 0x3244008497001a 0x174c029800100f2 0x37c0718003000a)) (q (w 0x174c02980c901c6 0x1e40018001000a 0x1de4198840a80fb 0x2945f4871d1b36) (w 0x125c1ba822d0432 0x6431e8662814b 0xa0c1c681050ae2 0x14e410b855b04fa))) (q (q (w 0xa4424b800d0b6e 0x1a0401d80a51002 0x14c000807900fa 0x6600180050ba6) (w 0x6b2060c0c1109d 0x30141be846d0c3a 0x16dc3f2856114b2 0x200400c801f0362)) (q (w 0x1a0403e803b014a 0x400285d300a6 0x200c03c8003001a 0x11a466187c2801b) (w 0x8b4002869f083e 0x41c006800100a6 0x63ff800d0162 0x1618a83110601)))) (q (q (q (w 0x364c006c2190771 0x4fc1d64019823a 0x1d9425e88f68077 0x1c1438c836313fe) (w 0x9a420182e9062a 0x3a22029c11f128a 0x1e618a82ed05ce 0x333429e824f08ad)) (q (w 0x1f623284270c66 0x139c3198a530d21 0x1341cd40a58002 0x1cec3c8890d0012) (w 0x11942138a81087a 0x292026c3b106ae 0x72c1d8835708ca 0x4449807d0d6a))) (q (q (w 0x6cc6a98804814b 0x1a044058b491222 0x294404832b00fa 0x115c1b480010132) (w 0x4319842708ca 0x194c28b8308814b 0x2a040268d53121a 0x1f422b80a50c5e)) (q (w 0x18cc04c84651126 0x2026c001084e 0x136026807d95ca 0x4b403689dd0685) (w 0xd6a036c2bb04a2 0x17b434b40a58e22 0x9540a58653057a 0xd7c02b83a30116)))))))) (q (q (q (q (q (q (q (w 0x327406c82c5121a 0x11945688cc508ae 0x134213863302e2 0x20445a740b18002) (w 0x5c4232872f08ae 0x2c412986a112d6 0x402684270c66 0x20b40ca40b180fa)) (q (w 0x24344a181270193 0xc454084570a2e 0x2e74213863308ca 0x2c4000804d0c5e) (w 0x117c757404d80fa 0x2d5c00040b18382 0x404c804d01bf 0xbbc08e8af0809b))) (q (q (w 0x1fec07c880681c7 0x1f4026800108ca 0x93c405404d81be 0x109c319846508ae) (w 0x145c064407d8002 0x24346a98943024e 0x11945728a8108ae 0x196431784270c66)) (q (w 0x264026800100fa 0x2212026c4e70002 0x1ff203ec17100be 0xf1c1ca40c985de) (w 0x11941be839f0732 0x13440640df86ae 0x4161668ed881f3 0x41e17582f30e31)))) (q (q (q (w 0x33dc1d84119959a 0x4ee28083a2825b 0x52e23488af0e45 0x17442c882490be9) (w 0xae413881791332 0xddc067817100be 0x1540ad414d8c76 0x54e2b382d1075e)) (q (w 0xdc20adc05d1649 0x42440640b5816a 0x228c36e4109819e 0x97c37d415d8986) (w 0xd3411d41698172 0x5b62158273056a 0x14540c082df0aa1 0x60e08d822082e7))) (q (q (w 0x18fc45585590cc9 0x18746e68e0e830f 0x60469386090aa2 0x6260b886350b6e) (w 0x63e15c81810545 0x14457783d10245 0x108c2398e4106be 0x48e351843e80a3)) (q (w 0x65a0cac5c3112d 0x1220cbc4710572 0x12444fd40c7818e 0x114405b86bc8333) (w 0xbc27789fb0e32 0x6a624c8edc8347 0x1db20d5c2d70761 0x6b624c84ef1b86))))) (q (q (q (q (w 0x13d20d8c7931565 0x38d43b241b38b5a 0x15cc38e84990922 0x6f631f82eb0cde) (w 0x2845e781db04f1 0xfb20dfc25f12d2 0x130434541c183a6 0x18e40b941c78b4a)) (q (w 0x72618d830082e7 0x221a0e5c04d1001 0x19e440541d390be 0x77e50889fa83b7) (w 0x97c4fd8d3f16e5 0x7ae02681da83d3 0x212a0f8c63711c5 0x142443141f78206))) (q (q (w 0x7de0fb886e83f7 0x202a0ffc4a118b9 0x2c447407f80fe 0x57405b82aa8427) (w 0x85631f82e10d72 0x1ff210cc6a3195d 0x87e06487c30e4e 0x211a110c0f91001)) (q (w 0x21ba116c83b009a 0x3a02119c88f009a 0x25a11ec2f30afe 0x67a04bc7a91642) (w 0x20f211fc1fd0402 0x7fc439424982b2 0x6040e78d250242 0x21d442d8ec90672)))) (q (q (q (w 0x22ac1e081590c8e 0x92431f8c1105de 0x212a090c0a7062e 0x21ea0e7c857009a) (w 0x3a220ffc867009a 0x23b418e824984be 0x1b8c058424b8636 0x3a3c75789fb0922)) (q (w 0x37442240b184c2 0x7f4100897681bb 0x93e56985e2849b 0x21ea0fbc1f710cd) (w 0x8cc0fb804d0206 0xe84217834c8467 0xb8c69884d508ae 0xdf419e863708d2))) (q (q (w 0x220c026886884b3 0x2b946668b3284bb 0x201c400880b1c5a 0x996256883884c3) (w 0x139426f80df0761 0x99442e40df95ca 0x1fe03f826084cb 0x1fea06fc33d01bd)) (q (w 0x370c10542618606 0x412105c4bf023a 0x167c18d81bf0382 0x416026880d063a) (w 0x14940a0831b0491 0x97c18e85110f82 0x2024018880d100a 0x1fc130804d020a)))))) (q (q (q (q (q (w 0x1fe19d880103de 0x1fc130804d04c5 0x1e203fc45d03de 0xc44124407984be) (w 0x1e419a896903a2 0x7d203cc315023a 0x3e40ed81058002 0xc00581fa8283)) (q (w 0x73a0dfc2af03ee 0x120c43941c18466 0x7de04c87fe83a3 0x13443d809910c9) (w 0x8ce000880c83f7 0x10a203fc07f1015 0x7e6237838503f2 0x7bc40380df1001))) (q (q (w 0x2ca465b8e8e84c3 0x85452d86dd0ed2 0x18fc4de82e1038e 0x21a0e3c967097e) (w 0x21e25f890f1ade 0x21c4ac81990119 0x259c6b189bd038e 0x18fc1308b6b097e)) (q (w 0x23603f815900fe 0x13bc0f441998442 0x384c75d8b7d01da 0x2e405089bf0402) (w 0x5b43fe41c784be 0x201c0e3880d0ff6 0x5b603f808d0332 0x8da0e3c00110c9)))) (q (q (q (w 0xbbc18880a10156 0x20220f4c11d0e62 0x20343fd80ab0312 0x2b8c4fd848d100e) (w 0x7a408e873103fa 0x71c0b682ef1b26 0x1fc04681990006 0x2ae1258220811b)) (q (w 0x317a0b6c3271975 0xad428882a3048a 0x201407084650c76 0xc440087fb0ffa) (w 0x7407641899012 0x298448884f10046 0x1af40a28e8f0dba 0x2c2459085730e0e))) (q (q (w 0x27a41708ec1143e 0x2840c4863f0b3e 0x7bc03f808d0156 0x2ec4058401d8442) (w 0x5b412e85110ae6 0x3abc24c81390ae2 0x2b8c0e389fb1d1e 0x1cc403c81fd02b2)) (q (w 0xbbc08e80a71b26 0x76046807f003a 0xeac08384911155 0x370c4de82bf0d7a) (w 0x2ec7488967097e 0x126420d40ab8c7e 0x12046e180fc8163 0x93a05dc4b90c82))))) (q (q (q (q (w 0x8d405880bb04da 0x1c7436086f70e42 0x3c0436740bb8e3e 0x6b422940fd8142) (w 0x1db20a2c9ff09de 0x1e0c22882bf1d8a 0x3f407389ff0142 0x9b4179866a8313)) (q (w 0x27ec0c485a30176 0x46c07389ff028a 0x74448807f01fa 0x252427e40bb811a) (w 0xc440240fd897a 0x6b65ea89ce8333 0x7a615f8c670305 0x100c0f480b10e69))) (q (q (w 0x28478080b083d3 0x2fac0cc421581fa 0x13e427f84b9172e 0x71c07e81e9042a) (w 0x3f640480030156 0x1c4c0d8857d0ed9 0x27ec05088090332 0x7160e28d3483d3)) (q (w 0x66428881ad03d1 0x39c4ff8145038a 0xc05581c701fa 0x7403f80bb1012) (w 0x47410a40bb811a 0x1e40fe8ae313f6 0xbbc08e8d930e62 0x23400e80ab0176)))) (q (q (q (w 0x4c40fc401d80fe 0x21c4046c6a300f3 0x2ee0fd81c710ce 0x84207ec92d0d1d) (w 0x183c4244199800e 0x219c06f885a835b 0x10c407e40df90ea 0x264171837d08d2)) (q (w 0x37c403833d1002 0x6b206fc0a7003a 0x74207ec8030132 0x15cc0f788010132) (w 0x1fc00e859f143e 0x2ec0e740df81be 0x202407e88008177 0x7405380bb01be))) (q (q (w 0x8ec02b8c5c8177 0x201c3fd82b50726 0x350c70940578ffa 0x2e44df820101bf) (w 0x2ec050805704be 0x3f6057880280af 0x167c76087831d19 0x3f4115863f00de)) (q (w 0x196c091880c80df 0xc0e388030ffa 0x1fc05d805700de 0x2dc1b94057803a) (w 0xea426186b9089a 0x1bc053849c80df 0x78c2bc87610f02 0x2de17788ab1d02))))))) (q (q (q (q (q (q (w 0x654210812f0355 0x201c10f833d0302 0xcac479846f101a 0x200c00181c70ff6) (w 0xc9c5ad40b7816e 0x160c10f880500ba 0x8940e3880308de 0xbbc19580b70006)) (q (w 0xc5412f80de816f 0x3c542d08ea28177 0x10cc12481771526 0x26fc3bd80a10176) (w 0x2e40018311062a 0xbbc05b825f0e16 0x191c6928ec8816f 0x123431f81ed100a))) (q (q (w 0xbbc4558e810782 0x37e00187ff0177 0x2dc06f812110ed 0x201c078880881bf) (w 0x2dc06f8803101a 0x37e03f801d00ae 0x1ae407387311d91 0xf0411581870c8e)) (q (w 0xc17788ab1d02 0xec4251897081e3 0xc4406859b09b6 0x3f6479880902e2) (w 0x200c00181c70cb2 0x7405b80df01e2 0x200202bc07f00ae 0x37e3ff80b78132)))) (q (q (q (w 0x200c02b80f1814e 0x564401401d803a 0x48674786dc80af 0x4fc0acc24d047a) (w 0x4fc126812082ef 0x8f44024121900a 0x15c40480310242 0x2abc10181bc832b)) (q (w 0x11120d5c63f05c2 0x3abc24681390ae2 0x39b20d6c9fb1d1e 0x169c01e88d71d82) (w 0xd740d686dd047e 0xb8443381ab10d2 0x354c09041ab8c7e 0x2840ca82e10356))) (q (q (w 0x292a02bc0570c7e 0xc7440287450232 0xc740e441198062 0x7471680570243) (w 0x56202bc0f100fe 0x213a078c13f059e 0x2ec404803102be 0x3c623784eb01e2)) (q (w 0x3c7a05dc4eb0175 0x25ec136827f043a 0x12340ae83d31156 0x24540f681ad0762) (w 0x23cc05d880506ba 0x18fc07882e10616 0x61a05dc12108de 0x18c07386b91e2e))))) (q (q (q (q (w 0x2ee05d8a6281e3 0x30441e0864701e1 0x3c631f82ef1156 0x1fc00e80bb00ad) (w 0xc40bb88728177 0x29c43b80f110b6 0x25643ae806e81e3 0x2ac04389bd012e)) (q (w 0x18fc4b38d63097e 0x216c08c80f080df 0x1be053806f10ee 0x114c1ed85d71dd5) (w 0x39c0758eaf13fe 0x82c09086dd1b86 0xbc4b38d63097e 0x3c5c31f82e11006))) (q (q (w 0x1fc02b80bb00de 0x2241d84057803a 0x1a7c26d81c3082e 0x21e02b822080df) (w 0x41c0d883bb0dcd 0x4fc1018573141e 0x17fc1704089955e 0xb3c05740978812)) (q (w 0x29e00181c708de 0x2014055c0311011 0x29e00181c7014e 0x8a435983c10075) (w 0x15c0538086815f 0x1bd2053c07f003a 0x145788ae30402 0x77c04b82ef045e)))) (q (q (q (w 0x74185880506ba 0x71c237807f014e 0x29e02b80870006 0x71c406808d0ff9) (w 0x15c04380a70006 0x4e42b8839c814f 0x1f0c09b81228177 0x2ba078c7fd101a)) (q (w 0x6443940af85de 0x474006401985de 0x640188877041e 0x1fc32c832b015e) (w 0x10d40538087003a 0x1acc60b803a801b 0x209c4034019827e 0xfc08d8a570342))) (q (q (w 0x2f9c27087c30762 0x1ff440188a50d42 0x5a43fd8635027e 0x203400c82e505e6) (w 0x1fc09f80a11d1e 0x29c0438057003a 0x20140068809086a 0x272006c8090062)) (q (w 0x21c00680198002 0x804571400d80ae 0xd7407581ad033e 0x1457880e310e6) (w 0x22404b82ef045e 0x15c0538019086a 0x1fc00e800d010e 0x39c277844e800b)))))) (q (q (q (q (q (w 0x175c335403b8696 0xbc0738189028a 0x3ac0d68340807f 0x2a44403803f0142) (w 0xd74017803b0272 0x2244018097100a 0x29c0068019086a 0x1fc00e8057010e)) (q (w 0x940d184528033 0x67410e8abf1a22 0x9fc07380eb0342 0xbac04b802f0142) (w 0x25c401801902d2 0x340438057014e 0x1f74002807f003a 0x13940c28a48800b))) (q (q (w 0x129c509835f169e 0x109c2328b650886 0x18ec0a5400d8c4e 0x7cc336401981c2) (w 0x2ee4347861d171e 0x1ee200ec37d0c6e 0x5c41a68cfb14e2 0xbbc2c1402588de)) (q (w 0xee2348198805f 0x1b4c55487970531 0x36666800c807f 0x15e0c789191295) (w 0x4ac003804901e5 0x1e002846b019e 0x4d2024c0cd031d 0x1c400407f8d56)))) (q (q (q (w 0x12003c803100e 0x11c4418408789c6 0x1f41bc83b10113 0x11c402f841f14be) (w 0x211204bc803000a 0x65c421409d832e 0x25e0028803012e 0x112404b804908f9)) (q (w 0x109204bc007000a 0x4ac2388025018a 0x200c00281d5000a 0x9640480970522) (w 0x12bc12986ab06fd 0x25c0128861062e 0x1440180030892 0x65c4bf4025800e))) (q (q (w 0x1440182ef1d02 0x200c005809d0ba6 0x25e18b8005000e 0x1ff4478843b0ebd) (w 0x1440184710256 0x11241c08025012e 0xd7c09d4025800e 0x3ca04bc4711c82)) (q (w 0x4ac0fc8097115a 0x200c00181c708e2 0xcf4002805f000e 0xbc41f4025804a) (w 0x92017c44901ba 0x1204bc005002a 0x15c002409d81ea 0x15c68d83ee80af))))) (q (q (q (q (w 0xae40c0817307e2 0x1464002847d04ca 0x219202bc00105be 0x15c050c001062e) (w 0x200c0018025012e 0x12ba012c0070892 0x112404b802503aa 0x201c00380051006)) (q (w 0x14024883a800f 0xdac1af82a8804b 0x9419e837d0eaa 0x1ef419a4025800a) (w 0x23e40dd8117042e 0x2c3fd82b90302 0x1402f8473004a 0x3942854025867a))) (q (q (w 0x394385809f000a 0x452024c007000a 0x9202bc00501ca 0x1244054097862e) (w 0x10d429c82210016 0x15a012c097004a 0x3942084049817a 0x27ea02bc25f000a)) (q (w 0x15c71e83250932 0x1d0c02489bf0402 0x1c00280e501ae 0x25e01287fc8093) (w 0x2c40584350091 0x12601285390442 0x23444e68d33106d 0x1407280250092)))) (q (q (q (w 0x1fec068880c813f 0x1260028049013e 0x10d404fc4bf00ad 0x29e29c8049000e) (w 0x12425f84550ff5 0x29c4688539000e 0x1e00280e5004a 0x23c400382811001)) (q (w 0x32a2003c005012e 0x12602f802588e6 0x4257831703e9 0x2352053c007012f) (w 0x24841b38255085a 0xdf4069846d00be 0x1c053833d000a 0x4599801c817b))) (q (q (w 0x248405e800508da 0x11b402f833d06fa 0x760038005014e 0xb6c003c0070701) (w 0x76002801d11e2 0x11b406783770259 0xcf41be8921014f 0x1c0f8846d00be)) (q (w 0x1e0028539003a 0x1c7c3b280b10a6d 0xc4438284bd0972 0xc542858e3900ae) (w 0x1ff412f800501ca 0x160c429401d886a 0x215c239826f0192 0x2f6002843506f6))))))))) (q (q (q (q (q (q (q (q (w 0x11cc07e85831009 0x2f41778005002a 0x202c00e88030016 0x23c4012401d8016) (w 0x1402f801d004b 0x31c04e401d9002 0x200a04ec00511f2 0x20bc07740bd832e)) (q (w 0x23440668d331192 0x7442b883701ca 0x743fd40c5800a 0x1ab42468306803b) (w 0x31e177800508e6 0x12f427e83ff06a1 0x45c02f8c79018e 0x1415c8473013a))) (q (q (w 0x7406280bd013b 0x12200ec9eb000a 0x884002801d11e2 0x8f43c288aa803b) (w 0x20dc04282ef0626 0x146b1809f1082 0x72024c435000e 0x2243f3408595d2)) (q (w 0x1f420f848d0256 0xbc17788431156 0x1244018085106e 0x1400a8473003a) (w 0x27ac002805f004a 0x2f404e87fc804b 0xc12017c005004a 0x1e64404817107ba)))) (q (q (q (w 0x12fc239805f100e 0x1c01782b71006 0x1401282b9003a 0x202a00ec80113d6) (w 0x741c040258676 0x1fec57480f9003b 0x1263ca8220805f 0x7203ec0151009)) (q (w 0x532017c02f010e 0x42405388090832 0xae40268007100e 0xbc002846d0c76) (w 0x2ba43fd4007803a 0x1c0c880f6803b 0xbe00280cf000a 0x8b40e784fb0fb5))) (q (q (w 0x24674801d1112 0xdc02d80550096 0x1342248005005e 0xbe002846d000e) (w 0x9a43e982cf0fb1 0x5418187c50f7a 0x1ff40178005000e 0x1d941ff87c28097)) (q (w 0x2c243ff8b1709fa 0x3544a8801100c6 0x18ec05383b3000e 0x1ff4025802f000a) (w 0x12008c0f91006 0x3ca008c01108da 0x33c06d812b0aaa 0xbc00284d508d6))))) (q (q (q (q (w 0xfc00340118022 0x36a4402402f8b3e 0x43a01fc807000e 0x24a447380090202) (w 0x1c0a983b109be 0x4a4067846d009a 0xfc00283770022 0xbc403403f8ff6)) (q (w 0x1fec404800508da 0x3ca017c0f9007e 0x33c2aa80110252 0xbc002846d19d2) (w 0x14236812902ce 0xbe0ed80118022 0x114201fc0111001 0x2aa44df81931dda))) (q (q (w 0x15c08a8761097a 0x140728ce70e0a 0x1c12f898700f6 0x10d457482210ffa) (w 0x2012025c7fb005e 0x3ec004800f0f66 0x163c04784791896 0xc5418889690272)) (q (w 0x11c400382ef059e 0xfc3fe80051006 0x12c01780070322 0x398c4af400f8ff6) (w 0x1ec18e84bf0636 0x12e003825f130e 0x5640280150009 0x241c08383630df5)))) (q (q (q (w 0x97c00a813f1496 0xfc025800700f6 0x1fc404404b8656 0x1560258803000a) (w 0x11c4003830b00f9 0x12c02a80051006 0x3e3fd802f001e 0x3e00780110701)) (q (w 0xfc00180af000d 0x59a003c02f002a 0x14007812908e6 0xc3ff80070ffa) (w 0xd441f44005807e 0x3e31d831e800f 0x11bc2ae867f0055 0x1428a862d06ba))) (q (q (w 0x31a4577867a8023 0xac41db40158132 0x2c12d402f800a 0x2ec2ef403f9016) (w 0x8042d1850f0336 0x2be2025cae31376 0xcb202ac00505fe 0x34c40154057800a)) (q (w 0xd74193891508de 0x140bd402b800a 0x1400987fc80b7 0xc46a9886c80c7) (w 0x5b42b88a1e80f7 0x140a8803f0b3e 0x354c1938cb880ff 0x1ec0a8851900fe)))))) (q (q (q (q (q (w 0x30a03dc221000a 0x91c3678765131a 0x27fc08e8315035e 0x1fe01f87fd0172) (w 0xaec1ae83270581 0x1ec03f800502a2 0xac40180ab02ae 0x4600888028057)) (q (w 0x37646da82471b6d 0x1ee05c875d0d7a 0xc4401089450e32 0xc5c030407f862a) (w 0xa6c3ad80b480c3 0x15ec48786010e2a 0xc7450f85490a8a 0x21ac0b5859f0636))) (q (q (w 0x88401f80ab1aa6 0x174c3408014810b 0xfc32c80850156 0x560ab802b1002) (w 0x11c043c9c1053d 0x29a402683cf0f9e 0x20344b0852d0cfe 0xd74548855d0272)) (q (w 0x18b40428515002a 0x55c05585d30cb2 0x56002802b007e 0x258402383cf010d) (w 0xd742ae867f0a5a 0x13c40385150f86 0xac32c862d157a 0x174c01f8157002a)))) (q (q (q (w 0x2ef2023c0050156 0x39bc6ec804f800a 0x44403408582d6 0xfc32c8435010a) (w 0x2ac00a80470ba6 0x1400740118056 0x1fea00ac7dd001f 0xd74025402b8022)) (q (w 0x2bc440382e9044a 0xb44a280ab045e 0x1401f802f0136 0x28dc34282d8808f) (w 0x1dc519880d1e96 0x26c01f88070ffa 0x14018880904d6 0x29cc2e64031808e))) (q (q (w 0x28dc00480331486 0x2454519873b1a62 0x200c3fe835d08de 0x11c018800504d6) (w 0x46015825b0022 0x1f72015c1b712f5 0x98a018c005036a 0x1ffa019c0110002)) (q (w 0xcc3fd403f8022 0xae01581d8808f 0x11e3ee804700c5 0x1b4c26084ed1bf9) (w 0x24435d404b8b3e 0x130401183710eb6 0x5ac36980170532 0x4453140238b3e))))) (q (q (q (q (w 0x21e00180a080ef 0x21c41c8045108d 0x11c00880490002 0x1260088240808b) (w 0x21e40584cb0ff9 0x544022803f092e 0x18fc0154089800a 0xc340448087000a)) (q (w 0x14022803f02a2 0x1e7c0f088fc8057 0x14022848d0092 0x21e05487668093) (w 0xfc405863f03b2 0x1ff2044c0050092 0x22d41d5408f808a 0xfec2fb865f0b82))) (q (q (w 0x2c5c27f8067165e 0x1a9c4ef8ad68137 0x18f4327809b000a 0x55402a84f7039a) (w 0x23c26582430d4e 0xac02480890b0e 0x20340028047007e 0xae3fd80110002)) (q (w 0x24ec31f80871155 0x203400280111016 0x1ff2024c0110002 0x140a8879f09d2) (w 0x16741e98dfc810f 0x22628c84890cf6 0x2242798b0115a5 0x2024400804b100e)))) (q (q (q (w 0x428c848f092a 0x12e00186590022 0x1fac03280290315 0x15741fb83eb0b8e) (w 0x122433d88d302fa 0x401188070a2a 0x1400188010022 0x202472887c302ca)) (q (w 0xfc02480870096 0x203402380450056 0x8e3fd80110002 0xa2a014c0050509) (w 0x14519402b800a 0x11e0028126808b 0x18a2024c0050285 0x14317404b800a))) (q (q (w 0x21e002862c80cb 0x51a044c00504d5 0x144ef408f800a 0x27600288c28137) (w 0x299204fc005051d 0x143c640a1800a 0x2ae0028962814f 0x27ba057c0051455)) (q (w 0x1438b40b5800a 0x2f60028ac68177 0xa2200fc005003d 0x1453d40c3800a) (w 0x31e0028a80818b 0x2b62064c0051e19 0x1454d40cd800a 0x3460028766819f))))))) (q (q (q (q (q (q (w 0x1a12069c0051165 0x1404040d5800a 0x35e00287c88103 0x2fa06dc0051135) (w 0x1449840bf800a 0x39e0028a3481c7 0x1d2075c0050565 0x140a84075800a)) (q (w 0x4e002801281df 0xaea079c0050369 0x140a740f5800a 0xb6002802c81f3) (w 0x822080c0050561 0x141c54107800a 0x43e00283f48213 0xb5208ac0050689))) (q (q (w 0x1411c4119800a 0x48e00284a48243 0xa52093c0050319 0x1424f4129800a) (w 0x30600280c0825b 0x102013c005004d 0x140364041800a 0x1b60118802800b)) (q (w 0x3a607480131635 0x3a40088013012d 0x223204bc7dd00da 0x214c0088001062e) (w 0x25e04b87f10026 0x732074c0110701 0x20c44c80a7041a 0x15a02ac6a500aa)))) (q (q (q (w 0x1b401987fd01ea 0x215416480548107 0x143202ac0e50c1e 0x1aac06d848d0cb6) (w 0xc743fe8469083e 0x29c30781ce814f 0xcc036802300aa 0x8e04b80830892)) (q (w 0x3a2019c1031015 0x8e3fd88090046 0x5e0b58027002d 0x15c417280af0a5d) (w 0x9e04386630cce 0x1b418b80330ff9 0xd3406c814880ab 0x334c098808b08ce))) (q (q (w 0x1ff407a8027091a 0x15418b863f00da 0xea013c0ef064e 0x8c2e9806d0d02) (w 0x79414c4027804e 0x4e00988510b3e 0x11a426a81a71c4d 0x1563f7816b0b3e)) (q (w 0x146402a8017100d 0x1b401383170026 0x1b4340803b0046 0x4e07480230ba6) (w 0x4408284490442 0xbc009c7fb0026 0x1f7400780128047 0x32401e8668804f))))) (q (q (q (q (w 0x88c39487190e06 0xbe01f80230a32 0x66c0eb8e73011d 0x2f7c0b0802f066a) (w 0xc6404485190626 0x9c0118013005a 0x9e18980bc8047 0x4601180110465)) (q (w 0x5840cd81d7004d 0x44400402397be 0x39c3fe401180ee 0x4600887fc804f) (w 0x4400980e71001 0x40404f401180ee 0x38431d8015003e 0x3e401540138022))) (q (q (w 0x4c00e401580ca 0x2012009c8031002 0x130447b401d8022 0xee05480d0805f) (w 0x45201ec0eb0fb9 0xfe04d82530d4e 0x33a02ac10f0011 0x3d4044863b0252)) (q (w 0x1ffc006880a80db 0x35c4aa81a8801b 0xc6c28882fb1d22 0x239c1c484b7100e) (w 0x1de00888050c7e 0x1dc00480470245 0x109c31f80c708ca 0x1560698054808f)))) (q (q (q (w 0x1b407a80470ff5 0x4c02d800d0ffe 0x7c02d400d9006 0x340088013008f) (w 0x9441a1400d9006 0x1de02d801280db 0x18fc24b803b03b1 0xe432f403b9016)) (q (w 0x39440178da115fe 0x594036402f8236 0x3d4195802f0f86 0xec04d803f1012) (w 0x3600680770026 0x4c00680e70ff5 0x44023400d9006 0x28c5a5402f9006))) (q (q (w 0x1bf458081250eb2 0xbc00940398756 0x94006c801001a 0x1de40d984f88027) (w 0x25544de8ec90f0a 0x144446b83130b52 0x44402863f097e 0x201c04482a0805f)) (q (w 0xbc3ee80f30ff6 0x4b44a58106805f 0xc25788cd00ca 0xbc3f288370892) (w 0xbe574800d0026 0x13f413b8491172d 0x4744de8b2f197a 0x1ff431f800d097e)))))) (q (q (q (q (q (w 0x32017c013005e 0x251407f403b93d6 0x12fc31f89bd12ce 0xfc01687fa807f) (w 0xbc3fe800d062e 0x2dac02d402f8026 0x11e017800d007f 0xbc02380bf0ff5)) (q (w 0x2ca42f58070805f 0x15cc31f84bf1c6a 0x345748047803a 0x20fa009c013005e) (w 0x4442787ed0232 0x3401f801280db 0xec017800d008e 0x36401800d14c6))) (q (q (w 0xdca009c0bb0c05 0x840598db5048e 0xee033807a805f 0x11c4079812b03cd) (w 0xc5c00787fa807f 0x1f7403187dd1002 0x24dc00c87fa801f 0x3440584d508d2)) (q (w 0x22408080c28033 0x5e405540478096 0x11e044804717be 0x3200cc3170031) (w 0x6c334404b83ee 0x135407084591692 0xb418983190e3a 0x34234804b0ff6)))) (q (q (q (w 0x74007863f1a4a 0x1ff200cc019062e 0x200400680190c1e 0x22408082a08033) (w 0x6600c88088037 0x118c21380650149 0x1c62be8ea080cf 0xe04095847103cd)) (q (w 0x64018800d0892 0xc5c06e40778fba 0x4043ca407b8892 0x74a041c0f50ffa) (w 0x112403d801b00d2 0x370c00940698032 0xc6470587190027 0x349418b85110222))) (q (q (w 0x7400c83130c7e 0x1a43ca801b100e 0x13ac0df880a80d3 0x3402b87fc80f7) (w 0x15e03b808300d2 0x1e52034c0250031 0x4ac1f44077807a 0x3403b87dd08e2)) (q (w 0x1de00c84490702 0x14440888e0b0025 0x1c6400c863f003a 0x1d8c017804e8027) (w 0x4c017c0210e3e 0xc01683190626 0x6400e863f1a4a 0x1dc18b87fb062e))))) (q (q (q (q (w 0x1f72009c05700d2 0x1aac03c405780c6 0x4c3ff800d0ffa 0x4e40480190006) (w 0x2bc200cc0471015 0x6411783190046 0x1e5401680890026 0xf5424980de8033)) (q (w 0x742b9866f1c6a 0x4c00683131312 0x6640080190c7e 0x1bfc02440238ffa) (w 0xcc01140478d82 0x2a8c00e4023801a 0xce01180130b3e 0xcc40382590019))) (q (q (w 0x30400b80128067 0x20200bc0110032 0x1234455897b063a 0x8c171813108ce) (w 0x21f40068019109e 0xcc41f8011002e 0x39dc01c40178022 0x6400684eb00e2)) (q (w 0x8c31f85731c6a 0x5c007804b0026 0x9a007c7fb0066 0x3e400800f0032) (w 0x1d5c1a94017804a 0xc5078c17131a 0x3c00b85730436 0x4e401440198026)))) (q (q (q (w 0x25ec74082e50032 0x4c080801d0ae6 0xa200cc795002e 0x1c340868139007a) (w 0xc641128719005e 0x1ac19a82e505d2 0xa440168019045e 0x3c00180130f2a)) (q (w 0x265c0ee4019802e 0xc275877d019a 0x18fc10d8e35001a 0x4c00780170ae6) (w 0x6405c86b9059a 0x5c00985731d02 0x6400e8057001e 0x114067400d8ff6))) (q (q (w 0x11241c080890ffa 0x2ca4172800d0032 0x4c00b800f003a 0x3e0948054801b) (w 0x343f4804d0fe9 0x5e00682208027 0x25f200cc00d0281 0x4cc4804023876a)) (q (w 0x3b7a012c4910162 0x100c01284f918f6 0x144418886891762 0x11c2008a92804b) (w 0x47c012402792fa 0x3cc2398007004b 0xfc3ee40078fba 0x71c00c80071006)))))))) (q (q (q (q (q (q (w 0x3400e80170006 0x2c41b740078ff6 0x9402186d10d9a 0x4745d8868901da) (w 0x961b280b90a22 0x19ac3208beb1c61 0x11c17889891526 0x3f2014c5731eda)) (q (w 0x5bc014402f801a 0x14442b98bdd0e96 0x94401802f0006 0x71c00387fb0cb2) (w 0x5c00e80190006 0x2d44e54003801a 0x3440640078012 0x18d403280068013))) (q (q (w 0x1c0bf82a4800f 0x540048635000f 0x22429c85170656 0x8cc00880030202) (w 0x540034003801a 0x1e31a81010112 0x2c19584eb0215 0x3ec07b84790002)) (q (w 0x1f7402f8473016a 0xc1958031100e 0x5600480170002 0x660dc84b71bcd) (w 0x36d46ec824702e9 0x4740768477009e 0xb5c3b840258172 0x10842cb812f02b6)))) (q (q (q (w 0x76c05687c300ba 0xcf4012880308de 0x421a804d100e 0x2400b80030ff6) (w 0x1c0004015802a 0x4400685171112 0x224001832b0542 0x25f2001c0150202)) (q (w 0x1ff200ac7b70e96 0x48408a40038006 0xc12986a102e2 0x9a012c8090012) (w 0x30345ee81110c86 0x14440b7874b002a 0x1b1200ac5730bd6 0x46c0c186cf0b62))) (q (q (w 0x5440380050f86 0x16c00e87fb0172 0xc00b800b1016 0x3401281c70012) (w 0x71c001808d1006 0x1bea001c00d0012 0x268456781dd0c02 0x3a002c00d0ae6)) (q (w 0x6c28b800701aa 0x71c00181010c6a 0xe00680110012 0x2400184350001) (w 0x2c039886c8007 0x1e004880b009a 0x162007c00d038d 0xc006816b1dca))))) (q (q (q (q (w 0x22b40658050802b 0x196402987c312a2 0x1ff400184730892 0x5c00788031012) (w 0x16c00780070fba 0x28400440078ff6 0x2022003c7dd000e 0x1f74004800704de)) (q (w 0x7c08e807e800f 0x5ac7e680110006 0x36d4048836902c2 0x7c08e8021009e) (w 0x5200dc0110006 0x38a429d88050a9a 0x1584403816b18fe 0x44001801f0172))) (q (q (w 0x201c2ce8e28802b 0x108c12b80190bf2 0x2af405c87c3002a 0xc00f87fd0d42) (w 0x7c005801b0022 0x4400180070012 0x5640488030ff6 0x2c400ccbeb09fd)) (q (w 0x180c321871f1202 0xc4a285110d12 0x392c24c80188037 0x27ac00f40198036) (w 0x6e0088003000e 0x47401080b3009d 0x440018007003e 0x36d41238018804b)))) (q (q (q (w 0x944ff804f012a 0x474010801b100a 0xc0088007003e 0x200c00a80bf0ffa) (w 0xc4401d8204802b 0x202c4a280030ff6 0x10fc08b80b70016 0x2400380030d3e)) (q (w 0x1afa00cc809002a 0x4bc41b87cb0172 0x1a7c21f811700f2 0x6440488010006) (w 0x5404c8009000e 0x2024004801500de 0x154a003c00d038e 0x20142c1857505e2))) (q (q (w 0xe1c2468be913aa 0xc032847306a2 0xd402987dd0022 0xc401800b1016) (w 0x2400387fb0396 0x19e4020880a802b 0xc008804d003e 0x7fc03084a88033)) (q (w 0x6600680030032 0x20f406e80410459 0x34001804d0032 0x3141ee894a8033) (w 0x4c2aa80eb08e6 0x194326800b1396 0x2402686350112 0x1c2e983470a2e)))))) (q (q (w 0x8a00dc0030022 0x15cc3db8b390bd6 0x4243f680130e96 0x6c405833505ca) (w 0xb4003822f0a72 0x2aa00dc0030022 0x4c07581091432 0x22440581d30016)) (q (w 0x81c2da4013809a 0xba42ef80218526 0x1b457889450ae6 0xcac401801b0026) (w 0xa440328007045e 0x3400a8009005a 0x138006 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,2089172),(1,40),(2,37783101282018770123415574),(3,917588),(4,254),(5,16980287575),(6,127),(7,1736788),(8,229),(9,1008923420157026328),(11,86),(12,77077286101144415538520089),(14,100),(15,1026874047126118425),(16,311995046149983571751026950188),(21,134152768077988),(22,12281454625),(32,37783101264014817041391641),(34,12953526455),(38,2089175),(43,524312),(44,38083524748825525051768854),(48,309519165517915893056600875033),(50,2007253),(51,127008694264021),(53,6752071343057886617641),(58,995409879811727505),(61,123709420437568),(62,14295441508),(66,463918596012564521),(68,1499315),(70,140202833780929),(73,2555893129225812757668107198496809),(76,15101255893),(78,1148557008301686957),(103,117110606332082),(113,123709756711065),(120,1013427022602960912),(132,117110606323865),(137,38085332570285391571394596),(147,631425590848654830372736147497),(210,1044953874766004359),(224,567521729212760128),(227,14228111444),(231,105561572687936),(237,14363041916),(245,17114505340),(253,118205956489300),(255,123153758814294),(265,1144031411797196887),(268,140203706294465),(278,100064014549046),(302,125352782102614),(329,62129655373872),(382,563012083211083824),(419,1080992019110461481),(484,633901773896676373164203933905),(547,77380587588826834210062549),(573,851271047671849061),(678,463926289976598566),(681,33551454981413505302192172),(698,4612194985665198825513),(705,7969952775290217078844),(730,38085258954455229361668140),(804,1148541614803255489),(892,68726053888055),(937,999917878962077719),(940,508929300431577105),(989,139103322153094),(1115,140752589545625),(1186,562985690569449504),(1214,405370151186825285),(1238,563012082606768164),(1269,14295203927),(1279,53332421566486),(1285,123709353992345),(1319,56631627399206),(1332,508929300297359377),(1391,495452590638030889),(1393,567485442510143532),(1400,508942496047636512),(1436,563012082606932016),(1441,463926291654434857),(1635,1080994217999245484),(1666,1148557009039925461),(1688,15101280465),(1831,463901001410486280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2749055 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x71a00ac1270005 0x22da009c00d0026 0x282c00583b10d5e 0x174c3fa887101c6) (w 0x13ac0fd832b000e 0x692005c00d0026 0x193404e83c9198e 0x1a6c2558d050f76)) (q (w 0x6e008846f00ca 0xe841b48a4f00f9 0x8bc0b58e4f006e 0x11bc2e98539068e) (w 0x4400180e31a62 0x1f72011c7dd0ff6 0x11bc00d8023002a 0x174c29c83470016))) (q (q (w 0x440018013000e 0x4434d8446802b 0xbc417485528037 0x742c185750ff6) (w 0x38c50583b107a6 0x202c3ee800308de 0x8e2e9846f0036 0x1fb42b980210ae9)) (q (w 0x1ac17282e90212 0x202c011802d066a 0x8bc2e9846f0036 0x2c00a8013000e) (w 0x3c0088003001a 0x7c02082128017 0x21ec0088003001a 0x3e006800b000e)))) (q (q (q (w 0xc008801f03fd 0x7ac0074013801a 0x1ac0498872802b 0x2bc416682910082) (w 0x340018013005a 0x1c00c80150022 0x76a007c00f0016 0x1fea00ac00f0132)) (q (w 0x1c275801700c2 0x3c00a800b0006 0x81c17e88048017 0x251419a82cd15c6) (w 0x340018011045e 0xb41488007002a 0x2e00681c70016 0x3e006801104b9))) (q (q (w 0x71a00ac00b00ad 0x3400a801313d6 0x6600587fc802f 0x2ce4149840112f9) (w 0x26b200dc0070ae6 0x87402c81930226 0x2c002801b044e 0xc00380b913fe)) (q (w 0x16d200dc015001a 0x58c09e851f0df2 0x29a417e8293000a 0x2e400582310eb2) (w 0xc00680070ae6 0x4c00d8802800b 0x1fec00b801d002a 0x33c23d802a8027))))) (q (q (q (w 0x6e0448065008a 0x66003801d0032 0x4c00b800d038e 0x2c4f581c08027) (w 0x3400984eb038e 0xda43a98058802f 0x2b7c5a185a30a9a 0x1354033888902d6)) (q (w 0x2c003887108c6 0x340078013038e 0x1d4324401f8006 0x8c41fd83490f9e) (w 0x167417e85dd042e 0x7c02686a30432 0x3c11685730262 0x4c0058007039e))) (q (q (w 0x3e0068003002e 0x2c427808d1105 0x340088013038e 0x21400280f08023) (w 0x4c0e3800b0ff6 0x440078017002a 0x72001c003001a 0x1ea002c0070036)) (q (w 0x140e040078032 0x13ac0e3800b039e 0x1600680130006 0x4c0018449000d) (w 0x340e380050016 0x40044003886a 0x6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h10 h14 h15 h28 h31 h36 h41 h44 h52 h58 h59 h60 h64 h78 h79 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u100 := (R (R (R Z3949 u14 14) u36 36) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3951 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u31 (R u21 Z1140 21) 31),Z2025,(R u57 Z2927 57)⟩,⟨⟨(R Z376 u136 136),Z4146,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2299 u41 41) u173 173),Z3211⟩,⟨(R u79 Z657 79),Z1537,Z2475,Z3489⟩,⟨Z971,(R u100 Z1801 100),(R Z2776 u53 53),Z3747⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1192,(R u100 Z2055 100),(R u121 Z2944 121)⟩,⟨(R u10 Z462 10),Z1381,(R Z2354 u14 14),Z3299⟩,⟨(R (R Z798 u14 14) u15 15),(R u31 Z1575 31),Z2560,Z3545⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z1869 100),Z2812,Z3816⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u36 36),Z4058,(R (R Z163 u2 2) u36 36),(R (R Z163 u2 2) u36 36)⟩,Z1216,(R Z2166 u74 74),(R u57 Z3111 57)⟩,⟨(R Z534 u15 15),Z1437,Z2390,Z3323⟩,⟨Z901,Z1651,Z2613,Z3608⟩,⟨(R u21 Z1046 21),(R u37 Z1913 37),Z2842,Z3895⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),Z4120,(R (R (R Z269 u2 2) u5 5) u14 14),(R (R (R Z269 u2 2) u5 5) u14 14)⟩,(R u57 Z1242 57),Z2222,Z3178⟩,⟨(R u79 Z557 79),(R u85 Z1493 85),(R u79 Z2424 79),Z3412⟩,⟨Z936,(R u100 Z1754 100),(R u100 Z2679 100),Z3649⟩,⟨(R u21 Z1086 21),(R u37 Z1972 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3957 u14 14) u78 78),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1156 85),(R Z2033 u36 36),(R u121 Z2932 121)⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,(R Z1337 u74 74),(R u101 Z2320 101),(R u31 Z3231 31)⟩,⟨(R u79 Z755 79),(R Z1547 u78 78),Z2485,Z3496⟩,⟨Z982,Z1811,Z2791,Z3754⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1196,(R u121 Z2096 121),(R u121 Z2979 121)⟩,⟨(R (R u10 (R Z480 u2 2) 10) u14 14),Z1391,Z2366,Z3306⟩,⟨(R u79 Z809 79),(R u31 (R Z1579 u15 15) 31),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3550⟩,⟨Z1022,(R u37 Z1879 37),Z2823,Z3821⟩⟩,⟨⟨⟨Z175,Z4068,Z175,Z175⟩,Z1221,Z2170,(R u57 Z3124 57)⟩,⟨Z542,(R Z1445 u124 124),(R Z2408 u15 15),Z3351⟩,⟨Z920,(R Z1656 u95 95),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3612⟩,⟨(R u85 Z1062 85),(R u101 Z1934 101),Z2852,Z3902⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4125,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R Z1256 u17 17),(R u100 Z2254 100),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u10 Z567 10),Z1504,(R u79 Z2428 79),Z3418⟩,⟨Z944,Z1765,Z2686,Z3665⟩,⟨(R u85 Z1105 85),(R u101 Z1986 101),Z2889,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4018,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),(R u100 Z2044 100),(R u121 Z2936 121)⟩,⟨(R u10 (R u1 Z408 1) 10),Z1341,Z2332,(R Z3260 u95 95)⟩,⟨(R (R u79 Z774 79) u95 95),(R u31 Z1554 31),(R u57 Z2490 57),Z3505⟩,⟨Z989,(R u100 Z1850 100),Z2795,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1201,(R u121 Z2109 121),(R u121 Z3036 121)⟩,⟨Z515,Z1422,(R Z2377 u78 78),(R Z3313 u124 124)⟩,⟨(R u79 Z813 79),(R u31 Z1614 31),Z2590,Z3559⟩,⟨Z1031,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2829 u53 53),Z3825⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4072,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1225,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨Z546,(R u21 Z1456 21),Z2413,Z3359⟩,⟨Z924,Z1729,Z2642,Z3635⟩,⟨(R u21 Z1077 21),(R u101 Z1940 101),(R Z2858 u117 117),Z3909⟩⟩,⟨⟨⟨Z336,Z4132,Z336,Z336⟩,(R u121 Z1274 121),Z2262,Z3199⟩,⟨(R Z612 u74 74),Z1515,Z2444,Z3425⟩,⟨Z956,(R (R Z1787 u33 33) u36 36),Z2753,Z3689⟩,⟨(R u85 Z1109 85),(R u101 Z1996 101),Z2906,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4025,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1187,(R u100 Z2049 100),(R u121 Z2940 121)⟩,⟨(R u65 Z443 65),(R u31 Z1358 31),Z2343,Z3292⟩,⟨Z794,(R u31 Z1562 31),Z2541,Z3521⟩,⟨Z1001,(R u100 Z1865 100),(R Z2803 u117 117),Z3774⟩⟩,⟨⟨⟨Z146,Z4054,Z146,Z146⟩,Z1206,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u121 Z3040 121)⟩,⟨Z522,Z1428,Z2383,Z3318⟩,⟨Z883,Z1646,Z2594,Z3601⟩,⟨Z1039,(R u37 Z1908 37),Z2838,Z3868⟩⟩,⟨⟨⟨Z184,Z4114,Z184,Z184⟩,Z1230,Z2218,Z3158⟩,⟨(R u79 Z551 79),(R u21 Z1464 21),(R u79 Z2417 79),Z3382⟩,⟨Z929,(R u100 Z1750 100),Z2646,Z3642⟩,⟨(R u21 Z1082 21),(R u37 Z1961 37),Z2869,Z3916⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4139,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1293,Z2276,Z3207⟩,⟨Z616,(R Z1525 u14 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3469⟩,⟨Z967,(R u100 Z1797 100),Z2767,Z3694⟩,⟨Z1129,Z2009,Z2910,(R (R Z3944 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R Z3952 u14 14) u78 78),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,(R u21 Z1142 21),Z2026,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z377 u136 136),Z4147,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1325,(R u101 Z2304 101),Z3225⟩,⟨(R u79 Z660 79),Z1539,Z2482,Z3491⟩,⟨Z972,Z1808,(R Z2777 u53 53),Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4033,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1193,(R u100 Z2056 100),(R u121 Z2945 121)⟩,⟨(R u10 Z463 10),(R Z1388 u95 95),Z2356,Z3300⟩,⟨(R (R Z800 u14 14) u15 15),(R u31 (R Z1576 u15 15) 31),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3546⟩,⟨Z1016,(R u100 Z1870 100),Z2813,Z3817⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u36 36),Z4061,(R (R Z164 u2 2) u36 36),(R (R Z164 u2 2) u36 36)⟩,Z1217,(R Z2167 u74 74),(R u57 Z3112 57)⟩,⟨(R Z538 u15 15),(R Z1442 u124 124),Z2394,Z3325⟩,⟨(R (R Z904 u2 2) u17 17),(R Z1653 u95 95),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3609⟩,⟨(R u21 Z1050 21),(R u37 Z1914 37),Z2849,(R (R Z3896 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u14 14),Z4122,(R (R (R Z272 u2 2) u5 5) u14 14),(R (R (R Z272 u2 2) u5 5) u14 14)⟩,(R u57 Z1245 57),Z2250,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z558,(R Z1496 u95 95),Z2425,Z3413⟩,⟨Z941,Z1755,Z2680,Z3651⟩,⟨(R Z1102 u150 150),(R u37 Z1973 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z3959 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),(R Z2034 u36 36),(R u121 Z2933 121)⟩,⟨⟨Z404,Z4163,Z404,Z404⟩,(R Z1338 u74 74),Z2325,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z757 79),(R Z1549 u78 78),Z2486,Z3500⟩,⟨(R Z983 u81 81),(R Z1817 u97 97),Z2792,Z3755⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1197,(R u121 Z2100 121),(R u121 Z2980 121)⟩,⟨(R (R u10 (R Z481 u2 2) 10) u14 14),(R Z1392 u95 95),Z2367,Z3310⟩,⟨(R u79 Z810 79),Z1606,Z2574,Z3551⟩,⟨Z1026,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824,Z3822⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4069,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1222,Z2188,(R Z3129 u53 53)⟩,⟨(R u79 Z543 79),(R Z1446 u124 124),Z2409,Z3352⟩,⟨Z921,(R Z1657 u95 95),Z2627,Z3613⟩,⟨(R u85 Z1066 85),(R u101 Z1936 101),(R Z2853 u117 117),Z3903⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4126,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1265 121),Z2256,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z576 10),Z1507,Z2435,Z3420⟩,⟨Z945,Z1782,(R u100 Z2689 100),Z3666⟩,⟨(R u85 Z1106 85),(R u101 Z1987 101),Z2890,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4019,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),Z2045,(R u121 Z2937 121)⟩,⟨(R u10 (R u1 Z411 1) 10),(R u31 Z1352 31),Z2335,(R Z3261 u95 95)⟩,⟨(R (R u79 Z775 79) u95 95),(R u31 Z1557 31),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3506⟩,⟨Z990,(R u100 Z1853 100),Z2796,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1202,(R Z2112 u97 97),(R u121 Z3037 121)⟩,⟨Z516,Z1423,(R Z2379 u78 78),(R Z3315 u124 124)⟩,⟨Z820,Z1620,Z2591,Z3560⟩,⟨Z1036,Z1905,(R Z2830 u53 53),Z3854⟩⟩,⟨⟨⟨Z181,Z4075,Z181,Z181⟩,Z1226,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z547,(R u31 (R u21 Z1458 21) 31),Z2414,Z3372⟩,⟨Z925,(R (R (R Z1734 u2 2) u33 33) u36 36),Z2643,Z3637⟩,⟨(R u21 Z1078 21),Z1958,Z2859,Z3910⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4133,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1277 121),(R u100 Z2264 100),Z3204⟩,⟨(R Z613 u74 74),Z1518,Z2450,Z3427⟩,⟨(R Z957 u17 17),(R (R Z1788 u33 33) u36 36),Z2764,Z3690⟩,⟨(R u85 Z1110 85),(R u101 Z1997 101),Z2907,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4026,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1188,(R u100 Z2050 100),(R u121 Z2941 121)⟩,⟨(R u65 Z447 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2346,Z3293⟩,⟨Z795,(R u31 Z1566 31),Z2547,Z3522⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1866 100),(R Z2804 u117 117),Z3810⟩⟩,⟨⟨⟨Z147,Z4055,Z147,Z147⟩,Z1213,Z2144,(R u121 Z3041 121)⟩,⟨Z528,Z1431,Z2385,Z3319⟩,⟨Z894,Z1647,Z2606,Z3602⟩,⟨Z1040,(R u37 Z1910 37),Z2839,Z3870⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4115,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1231,Z2219,Z3166⟩,⟨Z554,(R u85 Z1481 85),(R u79 Z2418 79),Z3384⟩,⟨(R Z930 u81 81),(R u100 Z1751 100),Z2674,Z3644⟩,⟨(R u21 Z1083 21),(R u37 Z1969 37),Z2875,Z3917⟩⟩,⟨⟨⟨Z371,Z4140,Z371,Z371⟩,(R u10 Z1294 10),(R u37 Z2278 37),Z3208⟩,⟨(R Z617 u74 74),Z1527,(R (R Z2459 u64 64) u176 176),Z3471⟩,⟨Z968,(R u100 Z1798 100),Z2768,Z3696⟩,⟨(R u21 Z1130 21),Z2011,Z2911,(R (R Z3945 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3953 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u31 (R u21 Z1143 21) 31),Z2031,(R u121 Z2930 121)⟩,⟨⟨Z401,Z4150,Z401,Z401⟩,(R Z1335 u74 74),(R u101 Z2310 101),(R u31 Z3226 31)⟩,⟨(R (R Z669 u69 69) u78 78),Z1541,Z2483,Z3493⟩,⟨Z980,Z1809,(R Z2778 u53 53),Z3750⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1194,Z2057,(R u121 Z2977 121)⟩,⟨(R u10 Z469 10),(R Z1389 u95 95),Z2358,Z3304⟩,⟨(R (R Z801 u14 14) u15 15),(R u31 (R Z1577 u15 15) 31),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3547⟩,⟨Z1017,(R u37 Z1873 37),Z2814,Z3818⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z4063,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,Z1218,(R Z2168 u74 74),(R u57 Z3117 57)⟩,⟨(R u79 Z539 79),(R Z1443 u124 124),Z2399,Z3327⟩,⟨(R (R Z906 u2 2) u17 17),(R Z1654 u95 95),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3610⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1932 101),Z2850,Z3900⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4123,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1248 57),(R u100 Z2251 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z565,Z1500,(R u79 Z2426 79),Z3415⟩,⟨Z942,Z1758,(R u100 Z2683 100),Z3661⟩,⟨(R u85 Z1103 85),(R Z1983 u167 167),Z2887,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z3960 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),(R u100 Z2042 100),(R u121 Z2934 121)⟩,⟨⟨Z405,Z4164,Z405,Z405⟩,(R Z1339 u74 74),Z2329,Z3258⟩,⟨(R (R u79 Z771 79) u95 95),(R Z1550 u78 78),Z2487,Z3501⟩,⟨(R Z985 u81 81),(R u100 Z1845 100),Z2793,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1199,(R u121 Z2102 121),(R u121 Z2981 121)⟩,⟨(R (R u10 (R Z484 u2 2) 10) u14 14),(R Z1393 u95 95),Z2369,(R Z3311 u124 124)⟩,⟨(R u79 Z811 79),(R u31 Z1608 31),Z2588,Z3553⟩,⟨Z1027,(R u101 Z1889 101),(R Z2827 u53 53),Z3823⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4070,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1223,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨(R u79 Z544 79),(R u31 (R u21 Z1449 21) 31),Z2411,Z3353⟩,⟨Z922,Z1658,Z2639,Z3632⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1937 101),(R Z2855 u117 117),Z3907⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4129,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1268 121),(R u100 Z2258 100),Z3188⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1511,Z2437,Z3422⟩,⟨Z946,Z1784,(R u100 Z2692 100),Z3668⟩,⟨(R u85 Z1107 85),(R u101 Z1988 101),Z2893,Z3932⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4023,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z1180 u95 95),Z2047,(R u121 Z2938 121)⟩,⟨(R u10 (R u1 Z414 1) 10),(R u31 Z1353 31),Z2340,(R Z3262 u95 95)⟩,⟨(R (R u79 Z776 79) u95 95),(R u31 Z1558 31),(R u121 Z2516 121),Z3517⟩,⟨Z992,(R u100 Z1857 100),Z2797,Z3769⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,Z1203,Z2117,(R u121 Z3038 121)⟩,⟨Z520,Z1425,(R Z2380 u78 78),(R Z3316 u124 124)⟩,⟨Z822,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2592,Z3598⟩,⟨Z1037,(R u37 Z1906 37),(R Z2832 u53 53),Z3866⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4077,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1227,(R (R (R Z2196 u41 41) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨Z548,(R u31 (R u21 Z1461 21) 31),(R u79 Z2415 79),Z3375⟩,⟨Z927,(R (R (R Z1735 u2 2) u33 33) u36 36),Z2644,Z3639⟩,⟨(R u21 Z1080 21),(R u37 Z1959 37),Z2862,Z3911⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4134,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1280 121),(R u100 Z2267 100),Z3205⟩,⟨(R Z614 u74 74),(R Z1521 u14 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3445⟩,⟨(R Z959 u17 17),(R (R Z1789 u33 33) u36 36),Z2765,Z3691⟩,⟨(R u85 Z1111 85),(R u101 Z1998 101),Z2908,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4027,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1189,Z2051,(R u121 Z2942 121)⟩,⟨(R u65 Z450 65),Z1369,(R Z2351 u14 14),Z3294⟩,⟨Z796,(R u31 Z1571 31),Z2548,Z3524⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z1867 100),Z2806,Z3811⟩⟩,⟨⟨⟨Z149,Z4056,Z149,Z149⟩,Z1214,Z2164,Z3105⟩,⟨Z532,Z1432,Z2387,Z3321⟩,⟨Z896,Z1648,Z2607,Z3603⟩,⟨Z1041,(R u37 Z1911 37),Z2840,Z3871⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4116,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1235,Z2220,Z3167⟩,⟨(R u79 Z555 79),(R u85 Z1482 85),Z2420,Z3385⟩,⟨(R Z932 u81 81),(R u100 Z1752 100),(R u100 Z2676 100),Z3645⟩,⟨(R u21 Z1084 21),(R u37 Z1970 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R Z3918 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z374 u136 136),Z4141,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u10 Z1296 10),(R u37 Z2284 37),Z3209⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1530,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3475⟩,⟨Z969,(R u100 Z1799 100),Z2770,Z3742⟩,⟨(R u31 (R u21 Z1131 21) 31),Z2019,(R u57 Z2923 57),(R (R Z3946 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3954 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u31 (R u21 Z1144 21) 31),(R Z2032 u36 36),(R u121 Z2931 121)⟩,⟨⟨Z402,Z4152,Z402,Z402⟩,Z1336,(R u101 Z2311 101),(R u31 Z3227 31)⟩,⟨(R u79 Z751 79),Z1544,Z2484,Z3495⟩,⟨Z981,Z1810,Z2790,Z3752⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1195,(R u121 Z2093 121),(R u121 Z2978 121)⟩,⟨(R u10 Z475 10),(R Z1390 u95 95),Z2361,Z3305⟩,⟨(R u79 Z808 79),(R u31 (R Z1578 u15 15) 31),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3548⟩,⟨Z1018,(R u37 Z1875 37),Z2815,Z3820⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4064,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1219,(R Z2169 u74 74),(R u57 Z3118 57)⟩,⟨Z541,(R Z1444 u124 124),(R Z2406 u15 15),Z3328⟩,⟨(R (R Z908 u2 2) u17 17),(R Z1655 u95 95),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3611⟩,⟨(R u85 Z1060 85),(R u101 Z1933 101),Z2851,Z3901⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u15 15),Z4124,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u57 Z1251 57),Z2253,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z566 10),Z1501,(R u79 Z2427 79),Z3417⟩,⟨Z943,(R Z1763 u97 97),(R u100 Z2685 100),Z3663⟩,⟨(R u85 Z1104 85),(R u101 Z1985 101),Z2888,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4017,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R u100 Z2043 100),(R u121 Z2935 121)⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,(R Z1340 u74 74),Z2330,(R Z3259 u95 95)⟩,⟨(R (R u79 Z773 79) u95 95),(R Z1552 u78 78),Z2488,Z3503⟩,⟨(R Z988 u81 81),(R u100 Z1846 100),Z2794,Z3757⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1200,(R u121 Z2106 121),(R u121 Z2982 121)⟩,⟨Z512,Z1421,Z2372,(R Z3312 u124 124)⟩,⟨(R u79 Z812 79),(R u31 Z1609 31),Z2589,Z3557⟩,⟨Z1029,(R u101 Z1895 101),(R Z2828 u53 53),Z3824⟩⟩,⟨⟨⟨Z178,Z4071,Z178,Z178⟩,Z1224,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R u79 Z545 79),(R u21 Z1452 21),(R u79 Z2412 79),Z3357⟩,⟨Z923,Z1712,Z2641,Z3633⟩,⟨Z1076,(R u101 Z1939 101),(R Z2856 u117 117),Z3908⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4131,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1271 121),(R u100 Z2260 100),Z3198⟩,⟨Z597,Z1513,Z2439,Z3424⟩,⟨Z954,Z1785,(R Z2695 u124 124),Z3670⟩,⟨(R u85 Z1108 85),(R u101 Z1995 101),Z2900,Z3933⟩⟩⟩,⟨⟨⟨⟨Z88,Z4024,Z88,Z88⟩,Z1182,(R u100 Z2048 100),(R u121 Z2939 121)⟩,⟨(R u1 Z420 1),Z1355,Z2341,(R Z3263 u95 95)⟩,⟨Z777,(R u31 Z1560 31),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3519⟩,⟨Z995,(R u100 Z1859 100),(R Z2802 u117 117),Z3773⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,Z1205,(R u10 Z2135 10),(R u121 Z3039 121)⟩,⟨Z521,Z1426,Z2382,Z3317⟩,⟨Z823,Z1645,Z2593,Z3599⟩,⟨Z1038,(R u37 Z1907 37),Z2837,Z3867⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4078,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1228,Z2217,(R u121 Z3150 121)⟩,⟨(R u79 Z550 79),(R u31 (R u21 Z1462 21) 31),Z2416,Z3376⟩,⟨Z928,(R u100 Z1749 100),Z2645,Z3641⟩,⟨(R u21 Z1081 21),(R u37 Z1960 37),Z2863,Z3914⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4137,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1288,(R Z2272 u124 124),Z3206⟩,⟨(R Z615 u74 74),(R Z1524 u14 14),(R (R Z2457 u44 44) u176 176),Z3447⟩,⟨(R Z962 u17 17),(R u100 Z1796 100),Z2766,Z3692⟩,⟨(R u85 Z1112 85),(R u101 Z2000 101),Z2909,(R (R Z3943 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4030,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1191,(R u100 Z2054 100),(R u121 Z2943 121)⟩,⟨(R Z455 u74 74),Z1375,(R Z2353 u14 14),Z3298⟩,⟨Z797,(R u31 (R Z1574 u15 15) 31),Z2551,Z3525⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u100 Z1868 100),Z2811,Z3813⟩⟩,⟨⟨⟨Z158,Z4057,Z158,Z158⟩,Z1215,(R Z2165 u74 74),(R u57 Z3106 57)⟩,⟨(R Z533 u15 15),Z1434,Z2388,Z3322⟩,⟨Z898,Z1650,Z2610,Z3604⟩,⟨(R u21 Z1044 21),(R u37 Z1912 37),Z2841,Z3872⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4117,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u57 Z1239 57),Z2221,Z3168⟩,⟨(R u79 Z556 79),(R u85 Z1490 85),(R u79 Z2421 79),Z3390⟩,⟨(R Z934 u81 81),(R u100 Z1753 100),Z2677,Z3647⟩,⟨(R u21 Z1085 21),(R u37 Z1971 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z3922⟩⟩,⟨⟨⟨(R Z375 u136 136),Z4144,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u10 Z1305 10),(R u37 Z2290 37),Z3210⟩,⟨(R u79 Z656 79),Z1533,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3488⟩,⟨Z970,(R u100 Z1800 100),Z2771,Z3746⟩,⟨(R u21 Z1133 21),Z2020,(R u57 Z2925 57),(R (R Z3950 u14 14) u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
